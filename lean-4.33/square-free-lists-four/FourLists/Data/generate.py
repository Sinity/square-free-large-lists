#!/usr/bin/env python3
"""Writes the Lean files of this folder from the certificate q4relaxed.json, with the help of its checker q4relaxed.py.
usage: generate.py DIR   (DIR holds the two files; output goes to the directory of this script)
Words are numbers in base 4, last letter lowest, named so that the last letter is 0."""
import sys,os,json,glob
sys.path.insert(0,sys.argv[1])
import q4relaxed as c,lean_module
OUT=os.path.dirname(os.path.abspath(__file__));LEN=22;MODULES=int(sys.argv[2]) if len(sys.argv)>2 else 10
c.setup(json.load(open(os.path.join(sys.argv[1],'q4relaxed.json'))));D=c.D
row=lambda l:sum(x<<(40*j) for j,x in enumerate(l))
num=lambda w:sum(x*4**(len(w)-1-i) for i,x in enumerate(w))
def back(w):                                    # letters from the last one on, named in that order
    return c.can(tuple(w)[::-1])
R=[[D]+[c.cl(D,c.rhi(i,n)) if n<=i else 0 for n in range(1,13)] for i in range(1,LEN+1)]
two=row([-(-D*D//(3*R[i-1][1])) for i in range(1,LEN+1)]);top=row([D]*LEN)
upper={back(w):row([c.H(w,i) for i in range(10)]+[v]*(LEN-10)) for w,v in c.HI.items()}
def trie(rows,pre=(),fill=None,depth=7):
    ch=[trie(rows,pre+(x,),fill,depth) if len(pre)<depth and x<=len(set(pre)) else '.nil' for x in range(4)]
    if pre not in rows and all(x=='.nil' for x in ch):return '.nil'
    return '(.node %s %s)'%(rows[pre] if pre in rows and len(pre)>2 else fill,' '.join(ch))
E=[[()]]
for _ in range(5):E.append([w+(x,) for w in E[-1] for x in range(4) if c.sf((0,)+w+(x,))])
L=lambda x:str(x).replace(' ','')
Ms=sorted({M for _,M in c.LO.values()})
up='''/-!
# Shared data for the lower entries

Written by `generate.py` from the certificate. All numbers are fractions with denominator `D`. `upper` has the upper
entries (a row has fields for the lengths 0 to 21), `after0` the words that can follow the letter 0 by length, and
`ratios` the bounds for `W (k-n) / W k`, one row for each `k = 1, …, 22`.
-/
import FourLists.Check

namespace LargeLists.Check.Data

def D : Nat := %d

def top : Nat := %d

def two : Nat := %d

def upper : Trie :=
  %s

def after0 : List (List Nat) :=
  %s

def ratios : List Nat :=
  %s

/-- What is lost beyond the list of kills of at most `M` letters, for a word of length `n`. -/
def beyond (n : Nat) : Nat → Nat
%s  | _ => D

/-- Entries are `(word, length, value, M)`. -/
def lowerOk : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (h, n, v, M) :: l => match loOk D upper after0 ratios top two h n v M (beyond n M) with
    | true => lowerOk l
    | false => false

end LargeLists.Check.Data
'''%(D,top,two,trie(upper,fill='top'),L([[num(w) for w in e] for e in E]),L([row(r) for r in R]),
     ''.join('  | %d => Nat.add %d (Nat.mul n %d)\n'%(M,c.tail(M),c.PB[M+1]) for M in Ms))
i=up.index('import FourLists.Check\n');up='import FourLists.Check\n\n'+up[:i].rstrip()+'\n'+up[i+len('import FourLists.Check\n'):]
lean_module.write(OUT+'/Upper.lean',up)
ent=[]
for w,(v,M) in c.LO.items():
    b=back(w);a=c.NT[0];k=c.kills(w,M);ent.append((b,(num(b[::-1]),len(w),v,M),(c.NT[0]-a)*(1+len(w)/20)+3*len(k)))
ent.sort();tot=sum(x[2] for x in ent)
for f in glob.glob(OUT+'/Lower*.lean'):os.remove(f)
PARTS=5                                         # theorems for each file; a smaller number needs more memory
def divide(l,n):
    parts=[[] for _ in range(n)];acc=0;tot=sum(x[2] for x in l)
    for x in l:parts[min(int(acc/tot*n),n-1)].append(x);acc+=x[2]
    return [p for p in parts if p]
parts=divide(ent,MODULES)
lean_module.write(OUT+'/Parts.lean','''import FourLists.Data.Upper

/-! Lists of lower entries can be checked in parts. Written by `generate.py`. -/

namespace LargeLists.Check.Data

theorem lowerOk_append : ∀ l m : List (Nat × Nat × Nat × Nat),
    lowerOk (l ++ m) = (lowerOk l && lowerOk m)
  | [], _ => rfl
  | (h, n, v, M) :: l, m => by
    simp only [List.cons_append, lowerOk]
    cases loOk D upper after0 ratios top two h n v M (beyond n M)
    · rfl
    · exact lowerOk_append l m

end LargeLists.Check.Data
''')
for k,p in enumerate(parts,1):
    q=['lower%d_%d'%(k,a) for a in range(1,len(divide(p,PARTS))+1)]
    lean_module.write(OUT+'/Lower%d.lean'%k,'''import FourLists.Data.Parts

/-! Lower entries, file %d of %d. Written by `generate.py`. -/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000
set_option Elab.async false -- one computation at a time, to save memory

%sdef lower%d : List (Nat × Nat × Nat × Nat) :=
  %s

theorem lower%d_ok : lowerOk lower%d = true := by
  simp only [lower%d, lowerOk_append, Bool.and_self,
    %s]

end LargeLists.Check.Data
'''%(k,len(parts),''.join('def %s : List (Nat × Nat × Nat × Nat) :=\n  [%s]\n\ntheorem %s_ok : lowerOk %s = true := by decide +kernel\n\n'%(
      x,',\n   '.join(L(y[1]) for y in l),x,x) for x,l in zip(q,divide(p,PARTS))),k,' ++ '.join(q),k,k,k,', '.join(x+'_ok' for x in q)))
print(len(ent),[len(p) for p in parts])

# ---- counts for the lengths 0 to 9, lower entries as a trie, kill lists, growth
from functools import lru_cache
SW=9                                            # letters that the count recursion remembers
@lru_cache(None)
def N(w,k): return 1 if k==0 else sum(N(c.can((w+(x,))[-SW:]),k-1) for x in range(4) if c.live(w+(x,)))
cn={};lev={()}
for n in range(SW+1):                           # all square-free words, backwards and named from the last letter on
    nxt=set()
    for b in lev:
        cn[b]=row([N(c.can(b[::-1]),j) for j in range(10)])
        nxt|={b+(x,) for x in range(min(4,len(set(b))+1)) if c.sf((b+(x,))[::-1])}
    lev=nxt
def fulltrie(rows):
    pres={k[:i] for k in rows for i in range(len(k)+1)}
    f=lambda p:'.nil' if p not in pres else '(.node %d %s)'%(rows.get(p,0),' '.join(f(p+(x,)) for x in range(4)))
    return f(())
low={back(w):v for w,(v,M) in c.LO.items()}
K=[]
for w,ps in c.KH.items():
    if len(w)>=3:                               # one renaming for w and all its kills; the last letter of w becomes 0
        m={}
        for x in w[::-1]+(0,1,2,3):m.setdefault(x,len(m))
        f=lambda v:num(tuple(m[x] for x in v))
        K.append((f(w),len(w),[(len(p),f(p)) for p in ps]))
def lower_ratio(i,n): return c.rlo(i,n) if n<=i else 0
def upper_ratio(i,n): return c.cl(D,c.rhi(i,n)) if n<=i else 0
Rlo=[row([0]+[lower_ratio(i,n) for n in range(1,13)]) for i in range(10,LEN+1)]
G=[(row([0]+[upper_ratio(i,n) for n in range(1,17)]),row([0]+[lower_ratio(i,n) for n in range(1,17)])) for i in range(10,27)]
E8=list(E)
while len(E8)<9:E8.append([w+(x,) for w in E8[-1] for x in range(4) if c.sf((0,)+w+(x,))])
beyond=c.cl(c.PB[9],c.G1)+1
lean_module.write(OUT+'/Rest.lean',"""import FourLists.CheckUpper
import FourLists.Data.Upper

/-!
# Data for the exact counts, the upper entries and the growth

Written by `generate.py` from the certificate. `counts` bounds the number of continuations by 0 to 9
letters, `lower` has the lower entries, `kills` the words used for each upper entry, `firstW` the
numbers `W 0, …, W 10`.
-/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def A : Nat := %d

def B : Nat := %d

def counts : Trie :=
  %s

def lower : Trie :=
  %s

def kills : List (Nat × Nat × Words) :=
  %s

def firstW : List Nat := %s

/-- Lower bounds for `W (k-n) / W k`, one row for each `k = 10, …, 22`. -/
def ratiosLow : List Nat :=
  %s

/-- Upper and lower rows for `k = 10, …, 26` and `n` up to 16. -/
def ratiosGrow : List (Nat × Nat) :=
  %s

/-- The words that can follow the letter 0, up to 8 letters. -/
def after0Long : List (List Nat) :=
  %s

/-- What is lost through periods above 9. -/
def beyondGrow : Nat := %d

end LargeLists.Check.Data
"""%(c.A,c.B,fulltrie(cn),fulltrie(low),L(K),L(c.W[:11]),L(Rlo),L(G),L([[num(w) for w in e] for e in E8]),beyond))
def module(name,doc,thms):
    lean_module.write(OUT+'/%s.lean'%name,"import FourLists.%s\n\n/-! %s Written by `generate.py`. -/\n\nnamespace LargeLists.Check.Data\n\nset_option maxRecDepth 100000\n\n"%("Data.Rest",doc)
      +''.join('theorem %s :\n    %s = true := by decide +kernel\n\n'%t for t in thms)+'end LargeLists.Check.Data\n')
module('CountsOk','The exact numbers `W k` and the bounds for the counts.',[
  ('firstW_ok','(Nat.beq (firstW.headD 0) 1 && countsOk 0 firstW.tail)'),('counts_ok','counts.all (countNode counts) 0 0')])
module('WordsOk','The words after 0, and the words with a lower entry.',[
  ('lower_good','lower.all (fun x n v => match Nat.beq v 0 with | true => true | false => isGood x n) 0 0'),
  ('after0_ok','levelsOk 0 after0'),
  ('after0Long_ok','levelsOk 0 after0Long'),('after0Long_sorted','sortedOk 0 after0Long')])
module('ShapeOk','All rows of the upper trie are nonzero and stable.',[('upper_shape','upper.ok')])
module('UpperOk','The upper entries.',[('upper_ok','upper.all (upperNode D (Nat.div (Nat.mul D D) 3) counts lower firstW ratiosLow kills top) 0 0')])
module('GrowthOk','The growth.',[('growth_ok','growOk D A B beyondGrow (allPatterns upper lower top two 2 after0Long.tail) 10 ratiosGrow')])
print(len(cn),'count rows',len(low),'lower',sum(map(len,E8)),'words after 0')
ls=range(1,MODULES+1)
lean_module.write(OUT+'/LinkOk.lean',"import FourLists.Data.Rest\n"+''.join('import FourLists.Data.Lower%d\n'%k for k in ls)+"""
/-! Every node of the trie `lower` is a checked entry. Written by `generate.py`. -/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def lowerAll : List (List (Nat × Nat × Nat × Nat)) :=
  [%s]

theorem lowerAll_ok : ∀ l ∈ lowerAll, lowerOk l = true := by
  intro l hl
  simp only [lowerAll, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with %s
%s

theorem link_ok : linkOk D (lower.flat 0 0 []) lowerAll.flatten = true := by decide +kernel

end LargeLists.Check.Data
"""%(', '.join('lower%d'%k for k in ls),' | '.join(['rfl']*MODULES),'\n'.join('  · exact lower%d_ok'%k for k in ls)))

# ---- the exchange: for each word S over 1,2,3 (named from the last letter on) and each y in S with S y square-free
MX=c.MY;EXCHANGE=int(sys.argv[3]) if len(sys.argv)>3 else 2
F40=lambda r,j:(r>>(40*j))&((1<<40)-1)
def swap(p,y):return tuple(y if x==0 else 0 if x==y else x for x in p)
def lost(S,y):                                  # words after S y that are lost after S 0 only, with |p|
    r=[(len(k)-1,S+(y,)+swap(k[1:],y)) for k in c.kills(S+(0,),MX)]
    return [(m,w) for m,w in r if c.sf(w)]
def gained(S,y,P0):
    r=[(len(k)-1,swap(k[1:],y)) for k in c.kills(S+(y,),P0)]
    r=[(m,p,low.get(back(S+(0,)+p),0)) for m,p in r if c.sf(S+(0,)+p)]
    return [x for x in r if x[2]]
p0={}
for (S,y),v in c.P0Y.items():
    m={}
    for x in S[::-1]:m.setdefault(x,len(m)+1)
    p0[tuple(m[x] for x in S),m[y]]=v
def tailx(r):                                   # words longer than MX, r letters after the last y
    return sum(c.PB[m+a] for m in range(60) for a in range(r+2,60) if 2*m+a>MX)+4*c.cl(c.PB[58],c.G2)
def entry(S,y):
    r=S[::-1].index(y);t=tailx(r);K=gained(S,y,p0[S,y]);U=lost(S,y);gs=[]
    for i,(Rh,Rl) in enumerate(G,10):
        lo=sum(F40(Rl,m)*v for m,_,v in K if m<=i)
        up=sum(F40(Rh,m)*c.H(w,min(i-m,10)) for m,w in U if m<=i)
        gs.append((lo-up)//D-t)
    assert min(gs)>=0,(S,y,gs)
    return (len(S),num(S),y,[(m,num(p)) for m,p,_ in K],gs),len(U)+len(K)
lev=[((1,),2)];ents=[]
for n in range(1,10):
    for S,m in lev:
        ents+=[entry(S,y) for y in range(1,m) if c.sf(S+(y,))]
    lev=[((a,)+S,max(m,a+1)) for S,m in lev for a in range(1,min(m,3)+1) if c.sf((a,)+S)]
tot=sum(20+x for _,x in ents);acc=0;parts=[[] for _ in range(EXCHANGE)]
for e,x in ents:parts[min(int(acc/tot*EXCHANGE),EXCHANGE-1)].append(e);acc+=20+x
lean_module.write(OUT+'/ExchangeTail.lean',"""import FourLists.CheckExchange
import FourLists.Data.Rest

/-! What is lost through words of more than %d letters in the exchange. Written by `generate.py`. -/

namespace LargeLists.Check.Data

/-- `r` is the number of letters after the last `y`. -/
def exchangeTail : Nat → Nat
%s  | _ => D

/-- One part of the exchange table. -/
abbrev exchangeOkFor := entriesOk D upper lower after0Long ratiosGrow top %d exchangeTail

end LargeLists.Check.Data
"""%(MX,''.join('  | %d => %d\n'%(r,tailx(r)) for r in range(9)),MX))
for k,p in enumerate(parts,1):
    lean_module.write(OUT+'/Exchange%d.lean'%k,"""import FourLists.Data.ExchangeTail

/-! Exchange, part %d of %d. Written by `generate.py`. -/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def exchange%d : List Entry :=
  [%s]

theorem exchange%d_ok : exchangeOkFor exchange%d = true := by decide +kernel

end LargeLists.Check.Data
"""%(k,EXCHANGE,k,',\n   '.join(L(x) for x in p),k,k))
ls=range(1,EXCHANGE+1)
lean_module.write(OUT+'/ExchangeKeys.lean',''.join('import FourLists.Data.Exchange%d\n'%k for k in ls)+"""
/-! The parts of the exchange table contain all pairs. Written by `generate.py`. -/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def exchangeAll : List (List Entry) :=
  [%s]

theorem exchangeAll_ok : ∀ l ∈ exchangeAll, exchangeOkFor l = true := by
  intro l hl
  simp only [exchangeAll, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with %s
%s

theorem exchange_keys : keysOk 8 1 [(1, 2)] exchangeAll.flatten = true := by decide +kernel

/-- All margins are at least 0.004. -/
theorem exchange_margins : ∀ e ∈ exchangeAll.flatten, ∀ k < 17, 4000000 ≤ e.2.2.2.2.getD k 0 := by decide +kernel

/-- Square-free words of nine letters over 1, 2, 3 use all three. -/
theorem nine_letters : ∀ z ∈ longer 8 (longer 7 (longer 6 (longer 5 (longer 4 (longer 3 (longer 2 (longer 1
    [(1, 2)]))))))), z.2 = 4 := by decide +kernel

end LargeLists.Check.Data
"""%(', '.join('exchange%d'%k for k in ls),' | '.join(['rfl']*EXCHANGE),'\n'.join('  · exact exchange%d_ok'%k for k in ls)))
print(len(ents),'pairs',[len(p) for p in parts],'terms',sum(x for _,x in ents),'smallest margins',sorted((min(e[4])/D,e[:3]) for e,_ in ents)[:4])

# ---- ratio rows for the comparison of fees and gaps
WR=[(row([D]+[upper_ratio(i,n) for n in range(1,35)]),row([D]+[lower_ratio(i,n) for n in range(1,35)])) for i in range(45)]
lean_module.write(OUT+'/Wide.lean',"""import FourLists.Data.Numbers

/-!
# Ratio rows for the comparison of fees and gaps

Written by `generate.py`. Row `i` (`i = 0, …, 44`) bounds `D W (i-n) / W i` from above and from below for `n ≤ 34`;
row 44 serves all larger `i`.
-/

namespace LargeLists.Check.Data

set_option maxRecDepth 100000

def wide : List (Nat × Nat) :=
  %s

theorem wide_length : wide.length = 45 := by decide +kernel

theorem wide_ok : ∀ k < 45, ∀ n < 35, n ≤ k →
    num B k n * D ≤ fld (wide.getD k (0, 0)).1 n * den k n ∧
      fld (wide.getD k (0, 0)).2 n * den k n ≤ num A k n * D := by decide +kernel

end LargeLists.Check.Data
"""%L(WR))
