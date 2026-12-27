import json,itertools,numpy as np
from fractions import Fraction as Fr
from cert_adm import tri,adm,perm,P
import os
AN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../certificates/three_graphs/')
Tj=json.load(open(AN+'convex_tight.json')); Sj=json.load(open(AN+'convex_strict.json'))
bit=lambda x,y,z: x+y*(y-1)//2+z*(z-1)*(z-2)//6
S5=list(itertools.permutations(range(5)))
def tl(s):
    T=[]
    for i,j in itertools.combinations(range(5),2):
        if (i<s)==(j<s):
            p=list(range(5));p[i],p[j]=j,i;T.append(p)
    return T
SV=[(s,m) for s in range(6) for m in range(1024) if adm(s,m) and all(perm(m,p)>=m for p in tl(s))]
# split masks
SPL={s:sum(1<<tri[t] for t in P if sum(v<s for v in t)==2) for s in range(6)}
def raw(s,m):
    K=[0 if i<s else 1 for i in range(5)]
    B=lambda i,j,k: m>>tri[i,j,k]&1
    I1=[];I3=[];IL=[];IO=[]
    for i,j,k,l,p in S5:
        I1.append(K[i]*64+8*(K[j]+2*K[k]+4*B(i,j,k))+K[l]+2*K[p]+4*B(i,l,p))
        sg=K[i]+2*K[j]+4*K[k]+8*B(i,j,k)
        I3.append(sg*256+16*(K[l]+2*B(i,j,l)+4*B(i,k,l)+8*B(j,k,l))+K[p]+2*B(i,j,p)+4*B(i,k,p)+8*B(j,k,p))
        IL.append(sum(x<<n for n,x in enumerate([K[i],K[j],K[k],K[l],B(i,j,k),B(i,j,l),B(i,k,l),B(j,k,l),B(i,j,p)])))
        IO.append(sum(x<<n for n,x in enumerate([K[i],K[j],K[k],B(i,j,k),B(i,j,l),B(i,j,p)])))
    return I1,I3,IL,IO
def cnt(I,n): return np.bincount(I,minlength=n)
RAW=[raw(s,m) for s,m in SV]
C1=np.array([cnt(r[0],128) for r in RAW]);C3=np.array([cnt(r[1],4096) for r in RAW])
CL=np.array([cnt(r[2],512) for r in RAW]);CO=np.array([cnt(r[3],64) for r in RAW])
ISPL=[SV.index((s,min(perm(SPL[s],p) for p in tl(s)+[list(range(5))]))) for s in range(6)]
# raw flag index maps: for type t, flag f -> list of raw idx
def flagraw(t):
    k,col,mask=t['k'],t['col'],t['mask']; out=[]
    for fc,fm in t['flags']:
        if k==1:
            e=fm&1
            out.append(sorted({col[0]*8+fc[1]+2*fc[2]+4*e, col[0]*8+fc[2]+2*fc[1]+4*e}))
        else:
            B=lambda i,j,k: fm>>bit(*sorted((i,j,k)))&1
            sg=col[0]+2*col[1]+4*col[2]+8*mask
            out.append([sg*16+fc[3]+2*B(0,1,3)+4*B(0,2,3)+8*B(1,2,3)])
    return out
def degraw(F):
    c,m=F; r=set()
    for a,b in ((2,3),(3,2)):
        q=[0,1,a,b]; B=lambda i,j,k: m>>bit(*sorted((q[i],q[j],q[k])))&1
        r.add(sum(x<<n for n,x in enumerate([c[q[0]],c[q[1]],c[q[2]],c[q[3]],B(0,1,2),B(0,1,3),B(0,2,3),B(1,2,3)])))
    return sorted(r)
def sym(v,n):
    M=np.zeros((n,n));k=0
    v=[x for r in v for x in r] if isinstance(v[0],list) else v
    for i in range(n):
        for j in range(i+1): M[i,j]=M[j,i]=v[k];k+=1
    return M
