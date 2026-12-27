"""Floating-point exploration only (guides the search; proves nothing).
For each k: aB(p) = least a at which (B) holds with eta=0; aU(p) = least a at which U = lambda.
Condition holds for all a iff aB(p) < aU(p)  (monotonicity: Lemma 3.2 of the paper)."""
import math, sys
from scipy.optimize import brentq
def F(k,p,a):
    b=1-a; s=0.0
    for j in range(k):
        if j==k-1 and j%2==0: continue
        g=a if j%2 else b
        s+=math.comb(k-1,j)*a**(k-1-j)*b**j*g**p
    return s          # (k-1)! F
def U(k,p,a):
    b=1-a; t=a**(k-1); return t*min(a,b)**p+(1-t)*a**p   # (k-1)! U
def lam(k,p):
    n=2000; i=max(range(1,n),key=lambda i:F(k,p,i/n)); lo,hi=(i-1)/n,(i+1)/n
    for _ in range(80):
        m1=lo+(hi-lo)*.382; m2=lo+(hi-lo)*.618
        if F(k,p,m1)<F(k,p,m2): lo=m1
        else: hi=m2
    a=(lo+hi)/2; return F(k,p,a),a
def th1(k,p,a,x):
    b=1-a; return (1-(a-b)**(k-2))/2/(x**(k-2)*(1-((1-x)/a)**p))
def th2(k,p,a,x):
    b=1-a; return (k-2)*b/(2*(a-b))/(1-((x+b)/a)**p)
def th3(k,a): return k*((1-a)/a)**(k-1) if k%2 else 0.0
def best_xi(k,p,a):
    b=1-a; lo,hi=b,a-b
    if hi<=lo: return None,9.0
    f=lambda x: th1(k,p,a,x)-th2(k,p,a,x)     # decreasing in x
    l,h=lo,hi
    for _ in range(70):
        m=(l+h)/2
        if m<=lo or m>=hi: break
        if f(m)>0: l=m
        else: h=m
    x=(l+h)/2; return x,max(th1(k,p,a,x),th2(k,p,a,x),th3(k,a))
def aB(k,p):
    lo,hi=2/3+1e-9,1-1e-9
    for _ in range(60):
        m=(lo+hi)/2
        if best_xi(k,p,m)[1]>=1: lo=m
        else: hi=m
    return hi
def aU(k,p):
    L,_=lam(k,p); n=4000; prev=0
    for i in range(1,n):
        if U(k,p,i/n)>L:
            lo,hi=(i-1)/n,i/n
            for _ in range(60):
                m=(lo+hi)/2
                if U(k,p,m)>L: hi=m
                else: lo=m
            return lo
    return 1.0
if __name__=="__main__":
    spec={3:(None,40),4:(6.25,20),5:(9,30),6:(12,40),7:(14.5,50),8:(17,60)}
    for k,(pl,ph) in spec.items():
        g=lambda p:aU(k,p)-aB(k,p)
        ps=[1+0.25*i for i in range(4*(ph-1)+1)]
        gs=[g(p) for p in ps]
        ok=[p for p,v in zip(ps,gs) if v>0]
        first=min(p for i,p in enumerate(ps) if all(v>0 for v in gs[i:]))
        root=brentq(g,first-0.25,first,xtol=1e-9)
        print(f"k={k} smallest OK grid p={min(ok)} OK-to-top from {first}; threshold p*={root:.6f} stated lower end={pl}")
        for p in ([pl] if pl else [first,first+.05,first+.25,8,10])+[(root+ph)/2,ph]:
            x,t=best_xi(k,p,aU(k,p)); L,a0=lam(k,p)
            print(f"   p={p:.4f} lambda(k-1)!={L:.6g} a0={a0:.5f} aB={aB(k,p):.6f} aU={aU(k,p):.6f} theta(aU)={t:.5f} xi={x} U/lam(aB)={U(k,p,aB(k,p))/L:.5f}")
