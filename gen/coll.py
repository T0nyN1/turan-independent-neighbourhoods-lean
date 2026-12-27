"""Number of equal low 64 bits among the packed forms that the kernel meets (its cache hashes only these bits)."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from emit_leaf import *
from collections import Counter
I5={p:i for i,p in enumerate(P5)}
C2=lambda n:n*(n-1)//2
def forms(c):  # F_k[t] = coefficient for sorted t of length 5
    return {p:c[i] for p,i in I5.items()}
PT=[list(cwr(range(4),n)) for n in range(6)]
def score(V,c,mod=1<<64):
    tot=0; cur=[(0,forms(c))]; cnt=Counter()
    for lev in range(1,5):
        nx=[]
        for i,F in cur:
            for j in range(i,len(V)):
                v=V[j]; G={t:sum(v[a]*F[tuple(sorted(t+(a,)))] for a in range(4)) for t in (PT[5-lev] if lev<4 else [(0,)])}
                cnt[G[(0,)*(5-lev)]%mod]+=1; nx.append((j,G))
        cur=nx
    # equal T are the same term: only different T with equal low bits hurt
    return max(cnt.values()),sum(C2(x) for x in cnt.values()),sum(cnt.values())
if __name__=='__main__':
    for i,j in ((0,7),(11,300),(14,400),(5,100)):
        _,lo,hi,st,o=boxes('high',i)[j]; d=setup('high',lo,hi,st)
        p0=[Om+R+x for x in o[218:]]; p1=[Om+R-x for x in o[218:]]
        print(i,j,score(d[0],coeffs(o[:109],p0,d[2])),score(d[1],coeffs(o[109:218],p1,d[2])),flush=True)
        w=list(o[109:218]); q=4+35+I4[(0,0,0,0)]
        for dx in (1,3): 
            w2=w[:]; w2[q]+=dx; print('   +%d'%dx,score(d[1],coeffs(w2,p1,d[2])),flush=True)
