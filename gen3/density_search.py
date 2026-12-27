import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'flags_src'))
import numpy as np
from math import comb
from flags import graphs, all_types, products
from math import factorial
from ipm import solve
for N in (5,6):
    gs=graphs(N); types=all_types(N); P=[p/factorial(N) for p in products(N,gs,types)]
    obj=np.array([bin(int(g)).count('1')/comb(N,3) for g in gs])
    print(N,len(gs),[(t.k,t.sigma,len(t)) for t in types],flush=True)
    c,Q,s,y,info=solve(obj,P); print('  all types: bound - 4/9 = %.3e'%(c-4/9),info,flush=True)
    for i in range(len(types)):
        for j in range(i,len(types)):
            sub=[P[i]] if i==j else [P[i],P[j]]
            try: c2,*_,inf2=solve(obj,sub)
            except Exception as e: continue
            if c2-4/9<1e-5: print('  types',i,j,'%.2e'%(c2-4/9))
