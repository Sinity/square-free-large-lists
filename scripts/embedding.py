# exact: families of simultaneously achievable embed-sets (one tree must defeat several source shapes at once)
import sys
from functools import lru_cache
from itertools import combinations_with_replacement as cwr, product
def run(q,N):
    def live(w): return not any(w[len(w)-p:]==w[len(w)-2*p:len(w)-p] for p in range(1,len(w)//2+1))
    def canon(w):
        m={};return tuple(m.setdefault(c,len(m)) for c in w)
    lev=[[()]]
    for d in range(N): lev.append(sorted({canon(w+(x,)) for w in lev[-1] for x in range(q) if live(w+(x,))}))
    def minimal(F):
        F=sorted(set(F),key=len);o=[]
        for f in F:
            if not any(g<=f for g in o):o.append(f)
        return o
    def match(cw,sets):
        mt=[-1]*len(sets)
        def aug(i,vis):
            for t,s in enumerate(sets):
                if t not in vis and cw[i] in s:
                    vis.add(t)
                    if mt[t]<0 or aug(mt[t],vis): mt[t]=i;return True
            return False
        return len(cw)<=len(sets) and all(aug(i,set()) for i in range(len(cw)))
    @lru_cache(None)
    def G(v,k):
        W=lev[N-k]
        if k==0:return [frozenset(W)]
        b=len(set(v));old=[canon(v+(x,)) for x in range(b) if live(v+(x,))];dead=b-len(old);r=max(0,q-dead)
        opts=[G(o,k-1) for o in old]; fr=G(canon(v+(b,)),k-1); out=set()
        ch={w:[canon(w+(x,)) for x in range(q) if live(w+(x,))] for w in W}
        for mask in product(*[[None]+o for o in opts]):
            pick=[m for m in mask if m is not None]
            if len(pick)>r:continue
            for f in cwr(fr,r-len(pick)):
                out.add(frozenset(w for w in W if match(ch[w],pick+list(f))))
        return minimal(out)
    g=G((),N); g3=G((0,1,2),N-3) if N>3 else None
    print('q',q,'N',N,'always embeds:',all(() in s for s in g),'below 012:',[sorted(s) for s in g3] if g3 else '',flush=True)
for q in (3,4,5,6):
    for N in (4,5,6): run(q,N)
