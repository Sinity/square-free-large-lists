"""Exact constants of the paper, and the payment rule on random squares for q=5,6."""
from fractions import Fraction as Q
import random, itertools
l=Q(5,18);mu=Q(10,9);r=l*mu;g=1/((1-l)*(1-r));A=l**2*g;s=lambda e:l**e/(1-l);q4=Q(1,4)
def f(n,a,b):
    print(f'{n:28}{float(a):.6f} <= {float(b):.6f}',a<=b); assert a<=b
assert r==Q(25,81) and g==Q(729,364)
f('growth 1/b',1/Q(18,5),l); f('growth sum',Q(18,13),Q(7,5)); f('(q-1)/b',4/Q(18,5),mu); f('l^2 g',A,Q(155,1000)); f('l g',l*g,Q(5564,10000))
f('F(So)',Q(21,25),1-A); f('F(SoRy)',Q(369,500),1-A-s(2)); f('Lemma 5',Q(9,50),Q(369,500)-Q(5564,10000))
f('6a',Q(23,100),1-A-2*q4-s(2)); f('6b',Q(113,200),1-A-q4-s(3)); f('6b other',s(2),q4+s(3))
f('6c',Q(557,1000),1-A-q4-s(3)-s(4)); f('6d',Q(4,5),1-A-l**3); f('6e',Q(12,25),1-A-q4-s(2))
P=[(a,d,i) for a in range(4) for d in range(4-a) for i in range(d+1)]
ex=lambda a,d,i: 4 if d==0 and a<=1 else 8+d-2*i
print('triples',len(P),sorted(ex(*p) for p in P))
R=sum(l**ex(*p) for p in P); f('received',R,Q(2,125)); f('row 1',Q(155,1000)+Q(2,125),Q(9,50))
R3=sum(l**(ex(*p)-1) for p in P if p[0]+p[2]==3); print([ex(*p) for p in P if p[0]+p[2]==3]); f('received xyx',R3,Q(82,10000)); f('row 2',Q(5564,10000)+Q(82,10000),Q(113,200))
f('row 3',Q(5564,10000),Q(557,1000)); f('row 4',(s(1)+r**2)/(1-r),Q(7,10))
f('row 5',((1+mu+mu**2+mu**3)*l**2+mu**2*r**2/(1-r))/(1-l),Q(3,4)); f('row 5 gap',Q(3,4),Q(24,25))
def ends(w): return [p for p in range(1,len(w)//2+1) if w[-p:]==w[-2*p:-p]]
def sf(w): return all(not ends(w[:i]) for i in range(1,len(w)+1))
def suf(m,u):
    seen=set()
    for i in range(len(u)-1,-1,-1):
        if u[i] not in seen and len(seen)==m: return u[i+1:]
        seen.add(u[i])
    return u
dead=lambda S: all(ends(S+(y,)) for y in set(S))
# doubling lemma, exhaustively on square-free words over 5 letters up to renaming, length <= 11; Zimin words
lev=[(0,)];cnt=0
for n in range(1,12):
    for w in lev:
        ps=sorted(p for y in set(w) for p in ends(w+(y,))); cnt+=1
        assert all(b>=2*a for a,b in zip(ps,ps[1:]))
    lev=[w+(x,) for w in lev for x in range(min(max(w)+2,5)) if not ends(w+(x,))]
Z=(0,)
for m in range(1,5): Z=Z+(m,)+Z if m<4 else Z
print('doubling ok on',cnt,'words; Zimin',Z,len(Z),dead(Z),sf(Z))
random.seed(1)
def rs(alpha,n):
    w=()
    for _ in range(n):
        c=[x for x in range(alpha) if not ends(w+(x,))]
        if not c: return w
        w+=(random.choice(c),)
    return w
def check(q,w,m):
    """w = pre X X with |X|=m; returns the class of the payment"""
    n=len(w); a=n-2*m
    for t in range(a+m-1,a-1,-1):
        u=w[:t]; Sq=suf(q,u)
        if len(set(Sq))==q and w[t] not in Sq: break
    else: raise SystemExit('no first payer')
    S=suf(q-1,u);S1=suf(q-2,u);L=len(S);D=L-len(S1)-1;B=w[a:t];Y=w[t+1:a+m];z=w[t];de=len(B)-L-1;rr=len(Y)
    assert de>=0 and set(Y)<=set(S)|{z} and Sq[-L-1:]==B[-L-1:]
    dd=dead(S); assert not dd or L>=15
    if not (D>=len(S1) and ((de==0 and rr<=1) or (dd and rr+de<=3))): return 'first'
    i=next(k for k,c in enumerate(B) if c not in set(S)|{z}); v=u+(z,)+Y+B[:i]; Sv=suf(q-1,v);Lp=len(Sv);E=rr+i
    assert i<=de and E<=3 and B[i] not in suf(q,v) and len(set(suf(q,v)))==q and v[-E-1]==z and Lp>=E+1 and z not in Sv[:Lp-E-1]
    assert n-len(v)-1-Lp>=ex(rr,de,i)
    return 'second dead' if dd else 'second'
for q in (5,6):
    C={}
    while sum(C.values())<40000:
        X=rs(random.randint(q+1,q+2),random.randint(q+1,18))
        if len(set(X))<=q: continue
        w=rs(q+2,random.randint(0,5))+X+X
        if sf(w[:-1]): k=check(q,w,len(X)); C[k]=C.get(k,0)+1
    # planted squares: X = pad o S z Y with S balanced to the left, or dead
    N=0
    while N<4000:
        if random.random()<.5 and q==5: S=Z
        else:
            S=rs(q-1,random.randint(2*q-3,22))
        pm=list(range(q+2));random.shuffle(pm); S=tuple(pm[c] for c in S)
        if len(set(S))!=q-1: continue
        o,z=random.sample([c for c in range(q+2) if c not in S],2)
        X=tuple(random.randrange(q+2) for _ in range(random.randint(0,3)))+(o,)+S+(z,)+tuple(random.choice(S+(z,)) for _ in range(random.randint(0,3)))
        w=X+X
        if sf(w[:-1]): N+=1; k=check(q,w,len(X)); C[k]=C.get(k,0)+1
    print(q,C)
