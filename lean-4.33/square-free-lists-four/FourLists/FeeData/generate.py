#!/usr/bin/env python3
"""Writes Rows.lean and CtxBase.lean: upper bounds for the fees, in units of 1/D of W i, for i = 0, ..., 44 letters after S.
usage: generate.py DIR   (DIR holds q4relaxed.json and q4relaxed.py; output goes to the directory of this script)
The bounds follow FeeBound.lean; where the gap is larger than the fee, a row lies in the middle between the two."""
import sys,os,json,re,textwrap
sys.path.insert(0,sys.argv[1])
import q4relaxed as c,lean_module
OUT=os.path.dirname(os.path.abspath(__file__));TOP=44
c.setup(json.load(open(os.path.join(sys.argv[1],'q4relaxed.json'))))
from q4relaxed import D,PB,XYZ,S7,HALF,T102,can,liv,tern,own,rec,fits,gap,ctxo,contexts,cost7,rhi,rlo,H,L,cl,fl,low1,UNK,sf
Z=(3,)
def cost(w,e,i): return cl(rhi(i,e),H(w,i-e)) if fits(e,i) else 0
def table():
    R=None;res=[]
    for l in open(os.path.join(OUT,'../Split/Data.lean')).read().split('def table')[1].splitlines():
        a=re.match(r'\s*\(\[([\d, ]*)\], \[',l)
        if a: R=tuple(int(x) for x in a.group(1).split(',') if x.strip())
        res+=[(R,int(p)) for _,p in re.findall(r'\((\d+), (\d+)\)',l)]
    return res
TABLE=table()
def cells(m,s): return [(r,d) for r in range(m+1) for d in range(s+1) if m<=r+d<=s]
def new(U,m): return m>=len(U) or U[-1-m] not in U[:-1-m]      # can z be followed by m letters at the end of U?
def suf3(w):
    k=len(w)
    while k and len(set(w[k-1:]))<=3:k-=1
    return w[k:]
def kept(S,i):
    if S==HALF: return own(S+Z,i,1)+(cost(S+Z,2,i)+1)//2
    return own(S+Z,i,0 if len(S)<=4 else 1)
def received(S,i):
    n=len(S);o=[0]
    if S==XYZ: o+=[cost(S7+Z+Y,3+len(Y),i) for Y in((),(2,),(2,3))]
    if new(S,0): o.append(cost(XYZ,6-n,i))
    o+=[sum(cost(XYZ,11+d+2*r-m-n,i) for r,d in cells(m,1)) for m in(0,1) if new(S,m)]
    o+=[sum(cost(XYZ,12+d+2*r-m-n,i) for r,d in cells(m,4)) for m in range(5) if new(S,m)]
    if S==T102: o+=[(cost(HALF+Z,1,i)+1)//2,cost(XYZ,8,i)]
    for R,p in TABLE:
        if can(suf3(S7+Z+R))==S:
            o.append(sum(cost(S7+Z+R[:r],8+d+2*r-len(R)-n,i)*min(64,p//128**(5*r+d)%128)//64+1 for r,d in cells(len(R),4)))
    return max(o)
def slack(fee,g):
    assert fee<=g,(fee,g)
    return (g-fee)//2
SMALL={}
def put(name,i,fee,g):
    if g-fee<SMALL.get(name,(10*D,0))[0]: SMALL[name]=(g-fee,i)
    return slack(fee,g)
I=range(TOP+1);types=[S for n in range(3,9) for S in tern(n) if len(set(S))==3 and liv(S)]
K={};V={}
for S in types:
    K[S]=[];V[S]=[]
    for i in I:
        a,b=kept(S,i),received(S,i);s=put(S,i,a+b,gap(S,i))
        t=s//2 if b else 0
        K[S].append(a+s-t);V[S].append(b+t)
nine=[S for S in tern(9) if len(set(S))==3 and liv(S)]
def one(i): return fl(rlo(i,2),max(min(L(U+Z,i-2) for U in tern(c.UL))-UNK(c.UL+1,0),0)) if i>=2 else 0
# lower bounds for the gap that are proved in Lean, slightly weaker than those of q4relaxed.py
DEAD=[0,0,0,0,5665436,6446875,10068591,10588540,12140931,12357018,12742502,12638799,12715585,12701578,12710364,12706131,12706135]
def dead(i):
    g=DEAD[min(i,16)]
    for U in tern(c.UD):
        v={Y:fl(rlo(i,2*len(Y)+2),max(0,low1(U+Z+Y,i-2*len(Y)-2,c.MD,True)-UNK(c.UD+1,len(Y)-1))) for Y in c.DY if U[-len(Y):]!=Y and fits(2*len(Y)+2,i)}
        g=min([g]+[sum(x for Y,x in v.items() if Y[0]!=f) for f in range(3)])
    return g
def deadall(i): return min(L(U+Z,i+s) for U in tern(8) for s in range(3))-UNK(9,0)-rec(XYZ,i,[6,7,8,9]) if i>=5 else None
long=[[],[],[],[]]
for i in I:
    a=own(XYZ,i,1);long[0].append(a+put('live',i,a,min([2*one(i)]+[gap(S,i) for S in nine])))
    a=own(XYZ,i,2);long[1].append(a+(put('one letter',i,a,one(i)) if i>=2 else 0))
    a=own(XYZ,i,5)+rec(XYZ,i,[8]);long[2].append(a+(put('dead, r = 3',i,a,dead(i)) if a else 0))
    a+=rec(XYZ,i,[5,6,7]);long[3].append(a+(put('dead',i,a,deadall(i)) if a else 0))
groups={}
for C in contexts(): groups.setdefault(ctxo(C),[]).append(C)
X={}
for k,Cs in groups.items():
    X[k]=[]
    for i in I:
        a=max(cost7(C,i) for C in Cs);X[k].append(a+put(('ctx',)+k,i,a,gap(S7,i,k)))
L2=lambda x:str(list(x)).replace(' ','')
def num(v,ind): return textwrap.fill(', '.join(map(str,v)),98,initial_indent=ind+'[',subsequent_indent=ind+' ').lstrip()+']'
name=lambda S:[x+1 for x in S]
def rows(d): return ',\n    '.join('(%s,\n      %s)'%(L2(k),num(v,' '*6)) for k,v in d)
text='''/-!
# Upper bounds for the fees

Written by `generate.py`. A list has one number for each `i = 0, …, 44`; the last one serves all
larger `i`. The number bounds `D * fee / W i` for an edge with the word `S` before it, if
`i = j - |S|` and `j` letters follow the edge. The letters of `S` are 1, 2, 3 in order of
appearance, and 0 is the new letter.
-/

namespace LargeLists.Check.Data

/-- Not dead, 3 to 8 letters: what the edge keeps. -/
def keptRows : List (List Nat × List Nat) :=
  [ %s ]

/-- Not dead, 3 to 8 letters: what the edge receives. -/
def recvRows : List (List Nat × List Nat) :=
  [ %s ]

/-- `S = 1213121`, by the letters 0, 1, 2, 3 that stand before `0 S 0`. -/
def ctxRows : List (List Nat × List Nat) :=
  [ %s ]

/-- Not dead, at least nine letters. -/
def liveRow : List Nat :=
  %s

/-- Not dead, at least ten letters, only one letter can follow. -/
def oneRow : List Nat :=
  %s

/-- Dead, at least eleven letters, and only `r = 3` occurs. -/
def deadRow : List Nat :=
  %s

/-- Dead, at least eleven letters. -/
def deadAllRow : List Nat :=
  %s

def rowAt (l : List (List Nat × List Nat)) (S : List Nat) (i : Nat) : Nat :=
  match l.find? fun x => x.1 == S with
  | none => 0
  | some x => x.2.getD (min i 44) 0

/-- Bound for the whole fee, 3 to 8 letters, not dead. -/
def feeRow (S : List Nat) (i : Nat) : Nat := rowAt keptRows S i + rowAt recvRows S i

end LargeLists.Check.Data
'''%(rows((name(S),K[S]) for S in types),rows((name(S),V[S]) for S in types),
     rows(([(x+1)%4 for x in k],v) for k,v in sorted(X.items(),key=lambda x:(len(x[0]),x[0]))),*(num(l,'  ') for l in long))
lean_module.write(os.path.join(OUT,'Rows.lean'),text)
wide=[int(a) for a,_ in re.findall(r'\((\d+),(\d+)\)',open(os.path.join(OUT,'../Data/Wide.lean')).read().split('def wide')[1].split('theorem')[0])]
fld=lambda r,j:r>>(40*j)&(1<<40)-1
base=[sum(64*(k+6)*fld(wide[i],k+7)*H(S7+Z,i-k-7) for k in range(15) if k+7<=i)+(1700000000000 if i>=22 else 0) for i in I]
lean_module.write(os.path.join(OUT,'CtxBase.lean'),'''/-!
# What every edge after `0102010` keeps from squares with `r + δ ≥ 5`

Written by `generate.py`: upper bounds for `64 D² keep / W i`, for `i = 0, …, 44` letters after `S`.
-/

namespace LargeLists.Check.Data

def ctxBase : List Nat :=
  %s

end LargeLists.Check.Data
'''%num(base,'  '))
print(len(types),'types,',len(X),'contexts; smallest gap - fee:')
for k,(v,i) in sorted(SMALL.items(),key=lambda x:x[1])[:12]:print(v,'at i =',i,k)
