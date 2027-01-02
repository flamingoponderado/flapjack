#!/usr/bin/env python3
"""Derive layout hints for `x64main --layout` from a branch profile.

  x64main [--colours C] < p.pnk > p.S               # without hints; link to BIN
  x64main [--colours C] --labels LABELS < p.pnk     # the conditionals, in code order
  perf record -b -o DATA BIN ...                    # last-branch records, any number of runs
  layout-hints.py [-i] BIN LABELS HINTS DATA..      # writes HINTS
  x64main [--colours C] --layout HINTS < p.pnk > p.S

The hints give the fewest taken branches, with -i the fewest executed instructions: then a branch goes
behind its function only where that saves executed jumps.

Nothing here is trusted: the compiler is correct for every hint file."""
import subprocess,sys,re,collections,bisect
fewest=sys.argv[1]=='-i'
if fewest: del sys.argv[1]
b,lab,out=sys.argv[1:4]; data=sys.argv[4:]
A=[];ins={};order=[];J=collections.defaultdict(list);cur=None
for l in subprocess.run(['objdump','-d','--no-show-raw-insn',b],capture_output=True,text=True).stdout.split('\n'):
    m=re.match(r'^([0-9a-f]+) <(.+)>:$',l)
    if m: cur=m[2]; order.append(cur); continue
    m=re.match(r'^ +([0-9a-f]+):\t(\S+)\s*(.*)$',l)
    if m: a=int(m[1],16); A.append(a); ins[a]=(m[2],m[3],cur)
IX={a:i for i,a in enumerate(A)}
for a in A:
    if ins[a][0][0]=='j' and ins[a][0]!='jmp' and ins[a][2] not in('',): J[ins[a][2]].append(a)
S=collections.OrderedDict()
for l in open(lab):
    s,x,side,g=l.split(); S.setdefault(int(s),[]).append((x,int(side),int(g)))
# the sections with conditional jumps follow the functions with conditional jumps, in order
fn=[f for f in order if f.startswith('cml_') and J[f]]; sec=list(S.items())
print('functions',len(fn),'sections',len(sec))
bad=0; key={}
import difflib
fc=[len(J[f]) for f in fn]; sc=[len(v) for _,v in sec]
if fc!=sc:
    for op in difflib.SequenceMatcher(None,fc,sc,autojunk=False).get_opcodes():
        if op[0]!='equal': print(op,fn[op[1]:op[2]][:5],fc[op[1]:op[2]][:5],sec[op[3]][0] if op[3]<len(sec) else None,sc[op[3]:op[4]][:5])
for t,i1,i2,j1,j2 in difflib.SequenceMatcher(None,fc,sc,autojunk=False).get_opcodes():
    if t!='equal': bad+=1; continue
    for f,(s,v) in zip(fn[i1:i2],sec[j1:j2]):
        for a,(x,side,g) in zip(J[f],v):
            if x!='-': key[a]=(s,int(x),side,g)
T=collections.Counter(); R=collections.Counter()
for d in data:
    P=subprocess.Popen(['perf','script','-i',d,'-F','brstack'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    t0=collections.Counter(); r0=collections.Counter(); n=0
    for l in P.stdout:
        e=[]
        for t in l.split():
            p=t.split('/')
            try: e.append((int(p[0],16),int(p[1],16)))
            except: pass
        n+=len(e)
        for f,t in e: t0[f]+=1
        for k in range(len(e)-1): r0[(e[k+1][1],e[k][0])]+=1
    for k,v in t0.items(): T[k]+=v*1e6/n
    for k,v in r0.items(): R[k]+=v*1e6/n
N=collections.Counter()
for (s,f),n in R.items():
    i,j=IX.get(s),IX.get(f)
    if i is None or j is None or j<i or j-i>3000: continue
    for k in range(i,j):
        if A[k] in key: N[A[k]]+=n
h=[0,0,0]; save=0; o=open(out,'w'); tot=sum(T.values()); alln=0
TI=sum(R[(s0,f)]*(IX[f]-IX[s0]+1) for (s0,f) in R if s0 in IX and f in IX and 0<=IX[f]-IX[s0]<3000)
for a,(s,x,side,g) in key.items():
    t,n=T[a],N[a]
    if t+n<5: continue
    if fewest:
        # where both branches are there and reach the end, the one that falls through executes a jump over the
        # other; with the other one behind the function, that one executes a jump back instead
        if not g: continue
        alln+=n
        if t<0.97*n: k=2 if side else 1; h[k]+=1; save+=n-t; o.write(f'{s} {x} {k}\n')
        else: h[0]+=1
        continue
    m=re.match(r'([0-9a-f]+) ',ins[a][1]); tg=int(m[1],16)
    nr=ins[A[IX[tg]-1]][0]=='jmp' and not g
    now=t+(n if g else 0)
    fcold=(1 if nr else 2)*n           # the branch that falls through now goes behind
    jcold=2*t if g else 1e99           # the branch jumped to now goes behind
    c=min(now*0.97,fcold,jcold)
    if c==now*0.97: h[0]+=1; continue
    # hint 1: else behind, 2: then behind; side 1: the jump goes to `then` now
    if c==fcold: k=1 if side else 2
    else: k=2 if side else 1
    h[k]+=1; save+=now-c; o.write(f'{s} {x} {k}\n')
if fewest: print('kept, else, then',h,'jumps over a branch: %.2f%% of all instructions, saved %.2f%%'%(100*alln/TI,100*save/TI))
else: print('kept, else, then',h,'saved %.1f%% of taken branches'%(100*save/tot))
