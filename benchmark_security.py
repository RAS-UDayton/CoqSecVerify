import argparse,csv,itertools,pathlib,subprocess,shutil,re,time,json,platform,statistics,ast,os,tempfile
from collections import defaultdict
import psutil
p=argparse.ArgumentParser(); p.add_argument('--rocq',default='rocq'); p.add_argument('--repeats',type=int,default=10); p.add_argument('--batch',type=int,default=100); p.add_argument('--output',default='security_results'); p.add_argument('--pilot',action='store_true'); p.add_argument('--validate-only',action='store_true'); a=p.parse_args()
assert a.repeats>0 and a.batch>0
root=pathlib.Path(__file__).resolve().parent/'code'; out=pathlib.Path(a.output).resolve(); out.mkdir(parents=True,exist_ok=True)
exe=shutil.which(a.rocq)
if not exe: p.error('Rocq not found')
(out/'environment.json').write_text(json.dumps({'platform':platform.platform(),'processor':platform.processor(),'rocq':subprocess.check_output([exe,'--version'],text=True),'repeats':a.repeats,'batch':a.batch,'pilot':a.pilot,'validate_only':a.validate_only,'memory_metric':'peak_wset when available; otherwise sampled process RSS'},indent=2))
def compile_file(path,log):
    start=time.perf_counter(); peak=0
    with log.open('w',encoding='utf-8') as fp:
        proc=subprocess.Popen([exe,'compile','-R','.','code',str(path)],cwd=root,stdout=fp,stderr=subprocess.STDOUT)
        while proc.poll() is None:
            try:
                info=psutil.Process(proc.pid).memory_info(); peak=max(peak,getattr(info,'peak_wset',info.rss))
            except (psutil.NoSuchProcess,psutil.AccessDenied): pass
            time.sleep(.005)
    if proc.returncode: raise RuntimeError(f'Compilation failed: {log}')
    return time.perf_counter()-start,peak,log.read_text(encoding='utf-8')
for name in ['Prelude','ProgramGraph','TransitionSystem','Monitor','ParallelComp','SafetyFormula','FormulaCorrectness','Examples/HTTP','Examples/HTTPSecurityExtended']:
    compile_file('theories/'+name+'.v',out/('build_'+name.replace('/','_')+'.log'))
# Independent reference simulator: mirrors documented transition effects, not formula progression.
def expected(c):
    fuel,f,v,a,t,d,mask=c; q='start'; k=h=z=0; V=A=T=0; bad=[False]*6; rows=[]; parsed=processed=False; waiting=False
    for _ in range(fuel):
        old=k; event=''; source=q
        if q=='start': q='received'; event='init'
        elif q=='received' and f!=2: q='parsed'; event='parse'; V,A,T=v,a,t
        elif q=='parsed' or (q=='received' and f==2):
            q='evaluated'; event='process'
            if k+1>=5: h,z=429,0
            elif V and d: h,k,z=200,0,1
            elif not V and d: h,k,z=400,k+1,1
            else: h,z=500,0
            if f==1 and h==400: k=old
            if f==4 and not (V and (not A or T)): h,z=403,0
        elif q=='evaluated' and h==400 and k<5: q='received'; event='retry'; V,A,T=v,a,t
        elif q=='evaluated' and h!=0: q='terminated'; event='complete'
        else: break
        if f==3 and event in ('parse','retry'): k=5
        P=event=='process'; B=event=='parse'; R=event=='retry'; C=event=='complete'
        fail=[P and h>=500,P and A==1 and h==200 and T!=1,(B or R) and k>=5,P and ((z==1 and not(V==1 and (A==0 or T==1))) or (h==200 and z!=1)),P and ((h==400 and k!=old+1) or (h==200 and k!=0)),(P and not parsed) or (C and not processed) or (waiting and (P or C) and not B)]
        if B: parsed=True; waiting=False
        if P: processed=True
        if R: waiting=True
        bad=[x or y for x,y in zip(bad,fail)]; rows.append([x for i,x in enumerate(bad) if mask>>i&1])
    return rows
inputs=list(itertools.product(range(2),repeat=4)); cases=[(32,0,*x,m) for x in inputs for m in range(1,64)]
cases += [(32,f,*x,63) for f in range(1,5) for x in inputs]
cases += [(b,f,*x,63) for b in [0,1,2,3,4,8,16] for f,x in [(0,(0,0,0,1)),(0,(1,1,0,1)),(0,(1,0,0,0)),(1,(0,0,0,1)),(2,(1,0,0,1)),(3,(0,0,0,1))]]
cases=list(dict.fromkeys(cases))
if a.pilot: cases=[(32,0,0,0,0,1,63),(32,1,0,0,0,1,63),(32,2,1,0,0,1,63),(32,3,0,0,0,1,63),(32,4,1,1,0,1,63),(32,0,1,1,0,1,63),(32,0,1,0,0,0,63),(0,0,0,0,0,1,63)]
header='Require Import code.theories.Examples.HTTPSecurityExtended.\nSet Printing Width 100000.\n'
def expr(c): return 'experiment '+' '.join(map(str,c))
def parse_trace(s):
    # Accept both Rocq cons notation and bracket notation, without eval.
    s = s.strip()
    pattern = r"\s+|%list|::|\[|\]|\(|\)|;|true\b|false\b|nil\b"
    tokens = []
    pos = 0
    while pos < len(s):
        m = re.match(pattern, s[pos:])
        if not m:
            raise ValueError(f"Unexpected Rocq trace token: {s[pos:pos+80]}")
        token = m.group(); pos += len(token)
        if not token.isspace() and token != '%list': tokens.append(token)
    i = 0
    def peek(): return tokens[i] if i < len(tokens) else None
    def take(t):
        nonlocal i
        if peek() != t: raise ValueError(f"Expected {t}, got {peek()}")
        i += 1
    def atom():
        nonlocal i
        t = peek()
        if t in ('true', 'false', 'nil'):
            i += 1
            return [] if t == 'nil' else t == 'true'
        if t == '(':
            take('('); value = term(); take(')'); return value
        if t == '[':
            take('['); values = []
            if peek() != ']':
                values.append(term())
                while peek() == ';':
                    take(';'); values.append(term())
            take(']'); return values
        raise ValueError(f"Unexpected token: {t}")
    def term():
        heads = [atom()]
        while peek() == '::':
            take('::'); heads.append(atom())
        if len(heads) == 1: return heads[0]
        if not isinstance(heads[-1], list): raise ValueError('Invalid cons tail')
        return heads[:-1] + heads[-1]
    result = term()
    if i != len(tokens) or not isinstance(result, list) or any(
        not isinstance(row, list) or any(type(x) is not bool for x in row)
        for row in result):
        raise ValueError('Expected a complete list of Boolean lists')
    return result

# Generate only temporary Rocq sources; preserve the committed example file.
# A valid Rocq module directory name is required under the mapped code root.
temporary = tempfile.TemporaryDirectory(prefix='bench_', dir=root)
path = pathlib.Path(temporary.name) / 'SecurityBench.v'
relative_path = path.relative_to(root)
rows=[]
matched = violations = 0
with (out/'validation.csv').open('w',newline='') as fp:
    w=csv.writer(fp); w.writerow(['fuel','fault','v','a','t','d','mask','trace','expected','match','first_violation_indices'])
    for offset in range(0,len(cases),50):
        chunk=cases[offset:offset+50]; path.write_text(header+''.join('Eval vm_compute in ('+expr(c)+').\n' for c in chunk))
        _,_,log=compile_file(relative_path,out/f'validate_{offset}.log'); traces=re.findall(r'=\s*(.*?)\s*:\s*list \(list bool\)',log,re.S)
        if len(traces)!=len(chunk): raise RuntimeError('Unexpected trace output')
        for c,tr in zip(chunk,traces):
            got=parse_trace(tr); want=expected(c); first=[next((j for j,r in enumerate(got) if r[i]),None) for i in range(c[-1].bit_count())]; w.writerow([*c,json.dumps(got),json.dumps(want),got==want,json.dumps(first)]); fp.flush()
            if got!=want: raise RuntimeError(f'Oracle mismatch: {c}; inspect validation.csv')
            matched += 1
            violations += any(any(row) for row in got)
print(f'Validation: {matched}/{len(cases)} match; {violations} with violations; {matched-violations} without violations.', flush=True)
if a.validate_only:
    temporary.cleanup()
    print('Results:',out)
    raise SystemExit(0)
# Separate timing runs, one process per configuration, repeated evaluations within a single vm_compute.
# Vary fuel argument through a recursive loop; aggregate all flags to force evaluation.
header+='Require Import code.theories.Prelude.\nFixpoint bench (n fuel fault v a t d mask : nat) : nat := match n with 0 => 0 | S m => length (experiment fuel fault v a t d mask) + bench m fuel fault v a t d mask end.\n'
with (out/'timing.csv').open('w',newline='') as fp:
    w=csv.writer(fp); w.writerow(['fuel','fault','v','a','t','d','mask','repeat','batch','rocq_seconds','ms_per_execution','process_wall_seconds','peak_process_bytes'])
    for rep in range(1 if a.pilot else a.repeats):
        for j,c in enumerate(cases):
            path.write_text(header+'Time Eval vm_compute in (bench '+str(a.batch)+' '+' '.join(map(str,c))+').\n')
            wall,peak,log=compile_file(relative_path,out/f'time_{rep}_{j}.log'); ts=re.findall(r'Finished transaction in\s+([\d.]+)\s*secs',log)
            if len(ts)!=1: raise RuntimeError('Unexpected timing output')
            ms=float(ts[0])*1000/a.batch; w.writerow([*c,rep,a.batch,ts[0],ms,wall,peak]); fp.flush(); rows.append((c,ms,peak))
            if j%50==0: print(f'Repeat {rep+1}, configuration {j+1}/{len(cases)}',flush=True)
groups=defaultdict(list)
for c,ms,peak in rows: groups[c].append((ms,peak))
with (out/'summary.csv').open('w',newline='') as fp:
    w=csv.writer(fp); w.writerow(['fuel','fault','v','a','t','d','mask','median_ms','median_peak_bytes','zero_timing_runs'])
    for c,vals in groups.items(): w.writerow([*c,statistics.median(x[0] for x in vals),statistics.median(x[1] for x in vals),sum(x[0]==0 for x in vals)])
print('Results:',out)
temporary.cleanup()
