"""Numbers in Section 1 (continuations of 01230 and 01210; 96 and 115) and W_12 for q=4, exactly.
V(q,u,k): least number of square-free continuations of u by k letters over all adaptive q-letter lists.
C(q,u,k): the same number when the lists are one constant alphabet containing the letters of u."""
from functools import lru_cache
def ok(w): return all(w[-p:]!=w[-2*p:-p] for p in range(1,len(w)//2+1))
def canon(w):
    m={}; return tuple(m.setdefault(c,len(m)) for c in w)
@lru_cache(None)
def V(q,w,k):
    if k==0: return 1
    b=len(set(w)); old=[V(q,canon(w+(x,)),k-1) if ok(w+(x,)) else 0 for x in range(b)]
    return sum(sorted(old+[V(q,w+(b,),k-1)]*q)[:q])   # all unused letters are equivalent
@lru_cache(None)
def C(q,w,k):
    if k==0: return 1
    b=len(set(w)); t=sum(C(q,canon(w+(x,)),k-1) for x in range(b) if ok(w+(x,)))
    return t+(q-b)*C(q,w+(b,),k-1) if b<q else t
W=lambda s: canon(tuple(map(int,s)))
for q in (4,5,6):
    for s in ('01230','01210'): print('q=%d, %s, k=4: one alphabet'%(q,s), C(q,W(s),4), ' least', V(q,W(s),4))
print('010 constant, q=6, k=3:', C(6,W('010'),3), '  012 least:', V(6,W('012'),3))
print('W_12, q=4:', C(4,(0,),12))
