from functools import lru_cache
def ok(v): return all(v[-p:]!=v[-2*p:-p] for p in range(1,len(v)//2+1))
def canon(w):
    m={};return tuple(m.setdefault(c,len(m)) for c in w)
def F(q,s,k):
    @lru_cache(None)
    def g(w,k):
        if k==0:return 1
        b=max(w)+1; t=0
        for x in range(min(b+1,q)):
            v=w+(x,)
            if ok(v): t+=(q-b if x==b else 1)*g(canon(v),k-1)
        return t
    return g(canon(s),k)
X=tuple(map(int,"0123412351")); w=X+X
print(all(ok(w[:i]) for i in range(1,20)), ok(w), len(set(X)))
for j in (5,6,7):
    print(j,[F(6,(0,1,2,3,4,5,y),j) if y!=5 else 0 for y in range(6)],'new',F(6,(1,2,3,4,5,0),j),'W',F(6,(0,),j))
