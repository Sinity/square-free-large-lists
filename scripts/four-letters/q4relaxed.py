#!/usr/bin/env python3
"""Reduced checker for the finite part of the q = 4 proof: constants valid for all lengths. Standard library only.
Section 7 of the paper describes the proof. Reads q4relaxed.json: constants hi(w), lo(w), gap terms, and the shares of the
payment rule. Exact W_k are used only for k <= 10, and F_i(w) for i < 10 is bounded above by a recursion that keeps the last
9 letters.
Checks, in integers over D with directed rounding:
 T1  F_i(h)/W_i <= hi(w) for every h ending in w and all i>=I0        (one application of the kill identity)
 T2  F_i(w)/W_i >= lo(w) for all i>=0                                 (one application)
 T3  A <= W_(i-1)/W_i for i>=KA, W_(i-1)/W_i <= B for all i>=1
 T4  the fee is at most the gap at every fresh edge
 at i = 0..TOP; at i = TOP no value depends on i any more. usage: q4relaxed.py [certificate]"""
import sys,json,itertools
from functools import lru_cache
from collections import Counter
q=4;O=3;KX=10;I0=10;SH=7;TOP=44;MO=20;ONE=64
XYZ=(0,1,2);S7=(0,1,0,2,0,1,0);Kd=4;HALF=(0,1,2,1);T102=(0,1,0,2)
fl=lambda a,b:a*b//D
cl=lambda a,b:-((-a*b)//D)
def live(w):
    n=len(w)
    return not any(w[n-p:]==w[n-2*p:n-p] for p in range(1,n//2+1))
def sf(w): return all(live(w[:i]) for i in range(1,len(w)+1))
def can(w):
    m={};return tuple(m.setdefault(c,len(m)) for c in w)
def red(w):
    n=len(w);best=1
    for p in range(1,(KX+1)//2+1):
        m=0
        while m<n-p and m<p-1 and w[n-1-m]==w[n-1-m-p]: m+=1
        best=max(best,min(n,2*p-max(1,p-m)))
    return can(w[n-best:])
def exactW():
    lev={(0,):1};W=[1];nxt={}
    for k in range(KX):
        new=Counter()
        for s,c in lev.items():
            if s not in nxt:
                seen=len(set(s))
                nxt[s]=[(red(s+(x,)),q-seen if x==seen else 1) for x in range(min(q,seen+1)) if live(s+(x,))]
            for t,m in nxt[s]: new[t]+=c*m
        lev=new;W.append(sum(lev.values()))
    return W
@lru_cache(None)
def cnt(w,k): return 1 if k==0 else sum(cnt(can(w+(x,)),k-1) for x in range(q) if live(w+(x,)))
# ---- ratios, tables. REC counts every place where a value still depends on i
REC=[0]
def dep(b):
    if b:REC[0]+=1
    return b
def rlo(i,n):                               # <= W_(i-n)/W_i
    k=i-n
    if dep(k<0):return 0
    if n<0: return W[k]*D//W[i] if dep(k<=KX) else D*D//PB[-n]
    if dep(i<=KX):return W[k]*D//W[i]
    if dep(k<KA-1):return fl(PA[i-KA+1],W[k]*D//W[KA-1])
    return PA[n]
def rhi(i,n):                               # >= W_(i-n)/W_i, n>=0
    if dep(i-n<0):return 0
    return -(-W[i-n]*D//W[i]) if dep(i<=KX) else PB[n]
def H(w,i):                                 # >= F_i(h)/W_i for h ending in w
    if dep(i<0):return 0
    w=can(tuple(w)[-SH:])
    if dep(i<I0):return -(-cntup(w,i)*D//W[i])
    return HI[w]
@lru_cache(None)
def cntup(w,k): return 1 if k==0 else sum(cntup(can((w+(x,))[-9:]),k-1) for x in range(q) if live(w+(x,)))
def L(w,i):                                 # <= F_i(w)/W_i
    if dep(i<0):return 0
    return D if dep(i==0) else LO[can(w)][0]
def fits(n,i): return not dep(n>i)
NT=[0,0]
@lru_cache(None)
def ext(l,m):
    r=[()]
    for _ in range(m): r=[c+(x,) for c in r for x in range(q) if live((l,)+c+(x,))]
    return r
@lru_cache(None)
def kills(h,M):
    """all words l+p, l = last letter of h, p minimal with l p square-free and h p not, |p|<=M"""
    l=h[-1];n=len(h);cand=set()
    for a in range(2,n+1):
        g=h[n-a:]
        for t in range(1,M+1):
            if (a+t)%2:continue
            P=(a+t)//2
            if P<=a:
                if g[P:]==g[:a-P]:cand.add(g[a-P:P])
            else:
                for c in ext(l,P-a): cand.add(c+g+c)
    NT[0]+=len(cand);seen=set();res=[]
    for p in sorted(cand,key=lambda p:(len(p),p)):
        w=(l,)
        for i,x in enumerate(p):
            if p[:i] in seen:break
            w+=(x,)
            if not live(w):break
        else: seen.add(p);res.append((l,)+p)
    NT[1]+=len(res)
    return tuple(res)
@lru_cache(None)
def tail(M): return sum(cl(PB[m+max(1,M-2*m)+1],G1) for m in range(M//2+1))+cl(PB[M//2+2],G2)
def tl(M,n): return tail(M)+n*PB[M+1]
THI=lambda:D//3+1
def low1(w,i,M,no_o=False):                 # one application of the identity; no_o: continuations not starting with o
    if dep(i==0):return D
    v=D-(0 if dep(i<=M) else tl(M,len(w)))-(THI() if no_o else 0)   # for i<=M no kill is longer than M
    for k in kills(w,M):
        n=len(k)-1
        if no_o and k[1]==O:continue
        if fits(n,i):v-=THI() if n==1 else cl(rhi(i,n),H(k,i-n))
    return v
def up1(w,i,ps):                            # upper bound from the supplied kills ps
    v=D
    for p in ps:
        n=len(p)
        if fits(n,i):v-=D//3 if n==1 else fl(rlo(i,n),L(w[-1:]+p,i-n))
    return v
def valid_kills(h,ps):                      # distinct, prefix-free, l p square-free, h p not
    return all(sf(h[-1:]+p) and not sf(h+p) for p in ps) and not any(a==b[:len(a)] for a,b in itertools.permutations(ps,2))
# ---- growth
def patterns():
    R={}
    def pat(w,P):
        if len(w)==2*P-1: yield w;return
        i=len(w)
        for x in ([w[i-P]] if i>=P else range(q)):
            if live(w+(x,)): yield from pat(w+(x,),P)
    for P in range(2,10): R[P]=Counter(can(w[::-1]) for w in pat((0,),P))
    return R
def window(i):                              # bounds for W_i/W_(i+1)
    up=dn=3*D
    for P,C in PATS.items():
        n=2*P-2
        if not fits(n,i):continue
        for r,c in C.items():
            dn-=c*cl(rhi(i,n),H(r,i-n))
            if r in LO:up-=c*fl(rlo(i,n),L(r,i-n))
    dn-=cl(PB[9],G1)
    return D*D//up,-((-D*D)//dn)
# ---- words, rule
def tern(n):
    lev=[()]
    for _ in range(n): lev=[w+(x,) for w in lev for x in range(min(3,len(set(w))+1)) if live(w+(x,))]
    return lev
def liv(S): return [y for y in sorted(set(S)) if live(S+(y,))]
def add(w,c):
    for x in c:
        w+=(x,)
        if not live(w):return None
    return w
def gap(S,i,ctx=()):                        # <= [F_j(S'o)-F_j(ctx o S'o)]/W_i from the supplied terms, i=j-|S'|
    t=0
    for p in GAP[S,ctx]:
        n=len(p)-len(S)
        if fits(n,i):t+=fl(rlo(i,n),L(S+(O,)+p,i-n))
    return t
def own(z,i,rem):                           # cost at t of all charges with r+delta>=rem
    t=0
    for m in range(rem,MO):
        if not fits(2+m,i):return t
        t+=(m+1)*cl(rhi(i,2+m),H(z,i-2-m))
    return t+cl(PB[MO+2],(MO+1)*G1+G2)
def rec(z,i,Es): return sum(cl(rhi(i,E),H(z,i-E)) for E in Es if fits(E,i))
def relief(S,i): return fl(rlo(i,2),L(S+(O,),i-2))//2 if S==HALF else 0
def Edead(m,extra): return [8+de+2-2*(m+1-r)+extra for r in range(m+1) for de in range(m-r,5-r)]
def ordinary(c,i):
    """largest amount received at an edge with S''=c from ordinary edges t"""
    best=0
    for m in range(len(c),5): best=max(best,rec(XYZ,i,Edead(m,2+m+1-len(c))))
    for a in range(0,4):                    # S'' = T' z R
        T,z,R=c[:a],c[a:a+1],c[a+1:]
        if not z or z[0] in T: continue
        m=len(R)
        if m>4: continue
        ts=[len(T)] if len(T)==3 else [len(T),3] if len(T)==2 else [2,3]
        for tt in ts:
            ex=tt+m+1-len(c)
            if ex<0 or (tt!=len(T) and ex==0): continue
            if m==0: best=max(best,rec(XYZ,i,[max(5-tt,1)+ex]))
            if m<=1:
                d=10-tt
                best=max(best,rec(XYZ,i,[e+ex for e in ([d,d,d+1] if m==0 else [d,d-1])]))
            best=max(best,rec(XYZ,i,Edead(m,ex)))
    if c==T102: best=max(best,(rec(XYZ,i,[1])+1)//2,rec(XYZ,i,[8]))   # half of (0,0) of 0121; one charge at the edge after t' (dead S')
    return best
def rem_of(S): return 0 if len(S)<5 else 1
@lru_cache(None)
def room(c,i): return gap(c,i)-own(c+(O,),i,rem_of(c))+relief(c,i) if liv(c) else -D
def budget2(i): return rec(XYZ,i,[3,4,5,4,5])
def gapy(V,y,i,unk,P0):                # <= [F_j(V o)-F_j(V y)]/W_j; positive terms with at most P0 letters only
    s={y:O,O:y};sg=lambda p:tuple(s.get(x,x) for x in p)
    if not live(V+(y,)):return L(V+(O,),i)-unk
    t=0
    for k in kills(V+(y,),P0):
        w=add(V+(O,),sg(k[1:]));n=len(k)-1
        if w and (n<=9 or not unk) and fits(n,i):t+=fl(rlo(i,n),max(0,L(w,i-n)-unk))
    for k in kills(V+(O,),MY):
        w=add(V+(y,),sg(k[1:]));n=len(k)-1
        if w and fits(n,i):t-=cl(rhi(i,n),H(w,i-n))
    a=V[::-1].index(y)+1;M=MY
    return t-sum(PB[m+s_+1] for m in range(40) for s_ in range(a,41) if 2*m+s_+1>M)-2*cl(PB[40],G2)
UNK=lambda n,k:cl(PB[n+1],G2)+PB[max(n-3-k,0)]
# ---- 0102010
def Spp(w):
    last={c:max(i for i,x in enumerate(w) if x==c) for c in set(w)};o2=min(last,key=last.get);return w[last[o2]+1:]
def ywords(m,pre):
    if m==0: yield ();return
    for x in range(4):
        w=pre+(x,)
        if live(w):
            for r in ywords(m-1,w): yield (x,)+r
@lru_cache(None)
def contexts():                             # letters 0,1,2; 3=z; 4=o; 5,6,.. others in order of appearance
    res=[]
    for n in range(Kd+1):
        for C in itertools.product(range(5+Kd),repeat=n):
            e=[x for x in C if x>4]
            if list(dict.fromkeys(e))==list(range(5,5+len(set(e)))) and sf(C+(4,)+S7+(3,)):res.append(C)
    return res
@lru_cache(None)
def groups(C):
    full=C+(4,)+S7+(3,);G={}
    for r in range(Kd+1):
        for Y in ywords(r,S7+(3,)):
            for de in range(min(len(C),Kd-r)+1):
                X=C[len(C)-de:]+(4,)+S7+(3,)+Y
                h=next(i for i,x in enumerate(X) if x>3)+1
                R=Y+X[:h-1]
                if not sf(full+R):continue
                E=len(X)-h-len(Spp(S7+(3,)+R))
                if R==(2,3) and X[h-1]==4 and de==h-1: G.setdefault('t2',[]).append((Y,2*r+de+2,len(X)-(h+2)-3))
                else: G.setdefault((R,X[h-1]),[]).append((Y,2*r+de+2,E))
    return {k:tuple(v) for k,v in G.items()}
def ctxo(C):
    c=()
    for x in reversed(C):
        if x==3 or x>4:break
        c=(x,)+c
    return tuple(3 if x==4 else x for x in c)
def recd(i,gr,sh): return sum(cl(rhi(i,E),H(S7+(3,)+Y,i-E))*s//ONE+1 for (Y,_,E),s in zip(gr,sh) if s and fits(E,i))
def left(i,gr,sh): return sum(cl(rhi(i,e),H(S7+(3,)+Y,i-e))*(ONE-s)//ONE+1 for (Y,e,_),s in zip(gr,sh) if s<ONE and fits(e,i))
def cost7(C,i):
    return own(S7+(O,),i,Kd+1)+sum(left(i,gr,SEL[k[0],gr]) for k,gr in groups(C).items() if k!='t2')
@lru_cache(None)
def special(c,i): return max([recd(i,gr,sh) for (R,gr),sh in SEL.items() if any(sh) and can(Spp(S7+(3,)+R))==c],default=0)
def duty(S,i):                              # fee of an edge with 3 <= |S'| <= 8, S' != 0102010
    return own(S+(O,),i,rem_of(S))-relief(S,i)+max(ordinary(S,i),special(S,i))+(budget2(i) if S==XYZ else 0)
def feey(S,i):
    k=i-len(S)
    if len(set(S))<3 or k<0:return 0
    if len(S)==9:f=2*D//5
    elif S==S7:f=max(max(cost7(C,k) for C in contexts()),0)
    else:f=duty(S,k)
    return cl(f,rhi(i,len(S)))
def ypairs():
    for n in range(1,10):
        for S in tern(n):
            if n<=3 or len(set(S))==3:
                for y in sorted(set(S)):yield S,y
def check(i):
    for f in (room,special):f.cache_clear()
    m={};st=lambda S:''.join(map(str,S))
    def put(n,v,info=''):
        if n not in m or v<m[n][0]:m[n]=(v,info)
    if i>=I0:
        for w,ps in KH.items():put('T1 hi',HI[w]-up1(w,i,ps),st(w))
    if i>=1:
        for w,(v,M) in LO.items():
            if v:put('T2 lo',low1(w,i,M)-v,st(w))     # lo = 0 is trivial
    if i>=KX:
        a,b=window(i);put('T3 growth',min(a-A,B-b))
    for n in range(3,10):
        for S in tern(n):
            if len(set(S))==3 and liv(S):put('live |S|<=9',gap(S,i)-(duty(S,i) if n<9 else own(XYZ,i,1)),st(S))
    if i>=2:
        lu=min(L(U+(O,),i-2) for U in tern(UL))-UNK(UL+1,0);one=fl(rlo(i,2),max(lu,0))
        put('live |S|>=10, one letter',one-own(XYZ,i,2));put('live |S|>=10, two letters',2*one-own(XYZ,i,1))
    need=own(XYZ,i,5)+rec(XYZ,i,[8]);zc=sum(PB[e] for e in (5,6,7) if fits(e,i))
    put('hi(010) <= hi(012)',H(XYZ,i)-H((0,1,0),i))
    amt=lambda E:cl(rhi(i,E),H(XYZ,i-E)) if fits(E,i) else 0
    put('larger exponent, smaller amount',min(amt(E)-amt(E+1) for E in range(20)))
    put('fee <= 0.4, |S|>=9',2*D//5-max(own(XYZ,i,1),need+sum(PB[e] for e in (5,6,7,8,9))))
    if need:
        for U in tern(UD):
            val={Y:fl(rlo(i,2*len(Y)+2),max(0,low1(U+(O,)+Y,i-2*len(Y)-2,MD,True)-UNK(UD+1,len(Y)-1))) for Y in DY if U[-len(Y):]!=Y and fits(2*len(Y)+2,i)}
            put('dead |S|>=11',min(sum(v for Y,v in val.items() if Y[0]!=f) for f in range(3))-need,st(U))
    if i>=5:put('dead, Z before o',min(L(U+(O,),i+s) for U in tern(8) for s in range(3))-UNK(9,0)-need-zc-rec(XYZ,i,[6,7,8,9]))
    if i<=9:                                # exchange without fee, exact; longer S' reduce to these
        for n in range(1,max(i,3)+1):
            for S in tern(n):
                for y in set(S):put('exchange, exact',(cnt(can(S+(O,)),i)-(cnt(can(S+(y,)),i) if live(S+(y,)) else 0))*D,st(S)+' '+str(y))
    fy={}
    for S,y in ypairs():
        if S not in fy:fy[S]=feey(S,i)
        if not fy[S] and i<=9:continue
        u=UNK(8,0) if len(S)==9 else 0
        put('y!=o' if fy[S] else 'exchange, no fee',gapy(S,y,i,u,P0Y[S,y])-fy[S]-(cl(PB[10],G2) if len(S)==9 else 0),st(S)+' '+str(y))
    for C in contexts():
        put('0102010 own',gap(S7,i,ctxo(C))-cost7(C,i),st(C))
        if 't2' in groups(C):put('0102010 second edge',budget2(i)-sum(cl(rhi(i,E),H(S7+(3,)+Y,i-E)) for Y,_,E in groups(C)['t2'] if fits(E,i)),st(C))
    for (R,gr),sh in SEL.items():
        if any(sh):put('0102010 received',room(can(Spp(S7+(3,)+R)),i)-recd(i,gr,sh),st(R))
    return m
def setup(d):
    global MD,MY,UD,UL,D,A,B,PA,PB,G1,G2,W,KA,PATS,HI,LO,KH,GAP,SEL,P0Y,DY
    t=lambda s:tuple(map(int,s))
    D=d['D'];A=d['A'];B=d['B'];W=exactW();PATS=patterns()
    def powr(x,f):
        r=[D]
        for _ in range(129):r.append(f(r[-1],x))
        return r
    PA=powr(A,fl);PB=powr(B,cl);G1=-((-D*D)//(D-B));G2=cl(G1,G1)
    assert all(W[k-1]*D<=B*W[k] for k in range(1,KX+1))
    KA=next(k for k in range(1,KX) if all(W[j-1]*D>=A*W[j] for j in range(k,KX+1)))
    HI={t(w):v for w,(v,_) in d['hi'].items()};KH={t(w):[t(p) for p in ps] for w,(_,ps) in d['hi'].items()}
    LO={t(w):(v,M) for w,(v,M) in d['lo'].items()}
    GAP={(t(S),t(c)):[t(p) for p in ps] for S,c,ps in d['gap']}
    SEL={(t(R),tuple((t(Y),e,E) for Y,e,E in g)):tuple(sh) for R,g,sh in d['sel']}
    P0Y={(t(S),y):p for S,y,p in d['p0']};DY=[Y for k in range(1,d['dy']+1) for Y in itertools.product(range(3),repeat=k) if sf(Y)]
    MD,MY,UD,UL=d['md'],d['my'],d['ud'],d['ul']
def structure():                            # what does not depend on i
    assert all(w==can(w) and sf(w) and len(w)<=SH and valid_kills(w,ps) for w,ps in KH.items())
    assert all(w==can(w) and sf(w) for w in LO)
    for (S,ctx),ps in GAP.items():
        h=ctx+(O,)+S+(O,)
        assert sf(S+(O,)) and all(sf(S+(O,)+p) and not sf(h+p) for p in ps)
        assert not any(a==b[:len(a)] for a,b in itertools.permutations(ps,2))
    assert all(0<=s<=ONE for sh in SEL.values() for s in sh)
    for C in contexts():
        for k,gr in groups(C).items():assert k=='t2' or (k[0],gr) in SEL
    dw=[w for n in range(1,12) for w in tern(n) if len(set(w))==3 and not liv(w)];assert [len(w) for w in dw]==[7,11] and dw[0]==S7
if __name__=="__main__":
    import resource;resource.setrlimit(resource.RLIMIT_AS,(3<<30,3<<30))
    f=sys.argv[1] if len(sys.argv)>1 else __file__.rsplit('.',1)[0]+'.json'
    setup(json.load(open(f)));structure()
    print("D",D,"A",A,"B",B,"| hi",len(HI),"lo",len(LO),"gap lists",len(GAP),"terms",sum(map(len,GAP.values())),"rule entries",len(SEL),"| ratio >= A from",KA)
    tot={};bad=0;const=TOP+1
    for i in range(TOP,-1,-1):
        REC[0]=0;m=check(i)
        if REC[0]==0 and const==i+1:const=i
        for n,(v,inf) in m.items():
            if v<0:bad+=1;print("FAIL i=%d %s %.6f %s"%(i,n,v/D,inf),flush=True)
            if n not in tot or v<tot[n][0]:tot[n]=(v,i,inf)
        if i==TOP:
            stat=REC[0]==0;print("i=%d margins"%i,{n:round(v/D,5) for n,(v,_) in m.items()},"\nstationary:",stat,"| candidates",NT[0],"kills",NT[1],flush=True)
    for n,(v,i,inf) in tot.items():print("%-28s smallest margin %.6f at i=%d %s"%(n,v/D,i,inf))
    print("peak memory %d MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024))
    print("no value depends on i from i =",const)
    print("ALL OK" if stat and not bad else "FAILED %d"%bad)
