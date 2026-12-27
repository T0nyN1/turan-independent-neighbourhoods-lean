import json,itertools,numpy as np
from fractions import Fraction as Fr
P=list(itertools.combinations(range(5),3)); 
bit=lambda x,y,z: x+y*(y-1)//2+z*(z-1)*(z-2)//6
tri={}
for i,j,k in itertools.product(range(5),repeat=3):
    if len({i,j,k})==3: tri[i,j,k]=bit(*sorted((i,j,k)))
def adm(s,m):
    B=lambda i,j,k: m>>tri[i,j,k]&1
    for t in P:
        if B(*t):
            if t[2]<s: return False
            i,j=[v for v in range(5) if v not in t]
            if all(B(i,j,v) for v in t): return False
    return True
def perm(m,p): # mask of beta∘p
    r=0
    for (i,j,k) in P:
        r|=(m>>tri[p[i],p[j],p[k]]&1)<<tri[i,j,k]
    return r
if __name__=="__main__":
  tot=0;surv=0
  for s in range(6):
      T=[]
      for i,j in itertools.combinations(range(5),2):
          if (i<s)==(j<s):
              p=list(range(5));p[i],p[j]=j,i;T.append(p)
      ms=[m for m in range(1024) if adm(s,m)]
      sv=[m for m in ms if all(perm(m,p)>=m for p in T)]
      sa=[m for m in ms if all(perm(m,p)>=m for p in T if sum(abs(p[i]-i) for i in range(5))==2)]
      print(s,len(ms),len(sa),len(sv)); tot+=len(ms);surv+=len(sv)
  print(tot,surv)
