"""Corner a near 2/3, q -> 0: certificates with polynomial bounds (Bernoulli).  One formula code `conds` for the LP (values are linear forms in the unknowns)
and for the exact check (values are polynomials over QQ).  Parameters of a region: (q, d, s, t, l), see `Region.point`.
Unit g=(2/3)^q for regions 1-4 (B=2^-q=1-q lam), unit a^q for regions 5,6 (r1=(b/a)^q=1-q Lam).
Per type tau one line (VA,VB) with cof*s^p/g <= VA x + VB y on the region {y<=b, x+y<=a, k x+y<=k a+h'}; conditions at (0,b), (e,b), (a-r,r) and VA>=VB."""
import sys, os, math, json, itertools, numpy as np
from fractions import Fraction as Fr
from math import factorial
P4=[t for t in itertools.product(range(5),repeat=4) if sum(t)==4]; P5=[t for t in itertools.product(range(6),repeat=4) if sum(t)==5]
def mult(t):
    r=factorial(sum(t))
    for x in t: r//=factorial(x)
    return r
inA=lambda t:t[2]+t[3]==0
inN=lambda t:t[1]+t[3]==0
OCC=[e for e in P5 if not inA(e) and not inN(e)]; Z0=[e for e in OCC if e[1]==e[2]==0]; EDGE=[(4,0,0,1),(2,0,0,3)]
pred=lambda e,i:tuple(e[j]-(j==i) for j in range(4))
ext=lambda t:t[1]==t[2]==0        # types present at S=A
SIDE=lambda k:(k,k,1,1)
class Region:
    """kind 1..6 (rows of the table); Q,W: ranges of q and d (resp. d''), zc: cone constants, z1: end of ze in the even kinds"""
    def __init__(s,kind,Q,W,k,z1=Fr(5,256),strip=Fr(1,20)):
        s.kind,s.Q,s.W,s.k,s.z1=kind,Fr(Q),Fr(W),Fr(k),Fr(z1); s.strip=Fr(strip); s.E=kind>=5; s.wide=kind%2==0
        e0=1-1/(3*s.k); s.rho=e0*Fr(3,2); r=float(s.rho); s.c=Fr(math.floor((1-r**float(s.Q))/float(s.Q)*10000)-1,10000)     # rho^q <= 1-c q on [0,Q]
        ln2=math.log(2)
        if s.E: s.lb=(Fr(math.floor((ln2-.28*float(s.Q))*10000)-1,10000),Fr(6932,10000)+Fr(math.ceil(float(s.W+s.Q*s.strip)*.12*10000)+1,10000))     # Lam-4.5 d'
        else: s.lb=(Fr(math.floor((ln2-.2403*float(s.Q))*10000)-1,10000),Fr(6932,10000))
    def dims(s): return (s.Q,s.W if s.kind in (1,2,5,6) else 1,1 if not s.wide else 1,1,1)
    def point(s,q,d,sg,t,l,F=float):
        """q in [0,Q]; d: d in [0,W] (1,2), u in [0,1] with d'=.05 q u (3,4), d'' in [0,W] with d'=.05 q+d'' (5,6); sg, t, l in [0,1]"""
        k=F(s.k); th=1+t*F(1/s.k-1); lam=F(s.lb[0])+l*F(s.lb[1]-s.lb[0]); d_={1:lambda:d,2:lambda:d,3:lambda:-F(s.strip)*q*d,4:lambda:-F(s.strip)*q*d}.get(s.kind,lambda:-(F(s.strip)*q+d))()
        dp=-d_; low={1:lambda:F(Fr(4,5))*d_+F(Fr(1,10))*q,2:lambda:F(Fr(4,5))*d_+F(Fr(1,10))*q,3:lambda:F(Fr(1,10))*q,4:lambda:F(Fr(1,10))*q}.get(s.kind,lambda:F(Fr(1,5))*(q+dp))()
        ze=low+sg*F(s.z1) if s.wide else sg*low      # even kinds: ze' in [0,z1]; the box is a little larger than needed
        return dict(q=q,u=(d if s.kind==3 else 0),d=d_,ze=ze,th=th,lam=lam,k=k,low=low)
    # ---- unknowns
    def names(s):
        N=[]; add=lambda *n:N.append(tuple(n))
        parts={1:('q',),3:('v','u'),2:('1','q'),4:('1','q'),5:('q','d'),6:('1','q','d')}[s.kind]
        for p in parts:
            for i in range(4):
                if s.kind in (5,) and i in (0,3): continue
                add('mu',i,p)
            add('nu',1,p); 
            if s.kind!=5: add('nu',0,p)
            for t in P4:
                if ext(t) and t[0]%2==0: continue
                add('x',t,p); add('y',t,p)
        if s.kind==3: add('kap','1'); add('kap','w')
        for t in P4:
            for side in 'AB':
                if side=='A' and inA(t): continue
                st=s.struct(t)==side
                for m in (('q','qd','qz','qq','u') if s.kind==3 else ('q','qd','qz','qq') if s.kind in (1,2,4) else ('q','qd','qz','qq')):
                    if st and s.kind in (1,3) and m in ('q','u'): continue
                    if st and s.kind==5 and m!='qz': continue
                    add('V',t,side,m)
        for e in OCC:
            if e in Z0: continue
            for m in {1:('q','qd','qz','qq'),3:('q','qd','qz','qq','u'),2:('1','q','d','z'),4:('1','q','d','z'),5:('q','d','z'),6:('1','q','d','z')}[s.kind]:
                if e in Z0 and m=='1': continue
                if e in Z0 and s.kind in (1,3) and m in ('q','u'): continue
                if e in Z0 and s.kind==5: continue
                add('s',e,m)
        return N
    def struct(s,t): return None if not ext(t) else ('B' if t[0]%2==0 else 'A')
    def bounds(s,n,C1=25.,C0=3.):
        if n[0]=='kap': return (.02,.98)
        if n[0] in ('x','y','mu'): return (0.,C0) if n[2]=='1' else (0.,C1) if s.kind in (1,3,5) else (-C1,C1)
        if n[0]=='nu': return (0.,C0) if n[2]=='1' else (0.,C1) if s.kind==1 and n[1]==1 else (-C1,C1)
        return (-C1,C1)
    def scale(s,lb,pt):
        """(divisor, margin factor): the condition divided by the divisor must be >= eta * factor"""
        q,d,ze=pt['q'],abs(pt['d']),pt['ze']; w=q+d+ze; K=s.kind; st=lb!='main' and lb[0] in ('line0b','linear') and s.struct(lb[1])==('B' if lb[0]=='line0b' else 'A')
        if lb=='main': return weight(s,pt),0.
        if lb[0] in ('mu','x','y'): return (1. if K in (2,4,6) else q if K in (1,3) else q+d),0.
        if lb[0]=='nu': return 1.,(0. if K==1 and lb[1]==1 else 1. if K in (1,3) else 0.)
        if lb[0] in ('line0b','lineeb','linear','order','clA','clB'):
            if st and K==5: return q*ze,1.
            return q,(w if st and K in (1,3) else 1.)
        if lb[0] in ('edge','noedge'): return (q if K in (1,3) else q+d if K==5 else w),1.
        return (q if K in (1,3) else q+d if K==5 else 1.),1.
def conds(R,pt,G,F=float,one=1.):
    """G(name) -> value of the unknown (0 if absent).  Returns list of (label, value) with all values >= 0 required; the last one is the main inequality."""
    q,d,ze,th,lam,k=(pt[x] for x in ('q','d','ze','th','lam','k')); K=R.kind; a=F(Fr(2,3))-d; b=F(Fr(1,3))+d; Z=ze*b; X=a-th*Z; u=(X,a-X,Z,b-Z); h=k*X+Z; psi=1-k*th
    dp=-d; mv={'1':1,'q':q,'u':q*pt['u'],'v':q*(1-pt['u']),'d':dp if R.E else d,'z':ze,'qd':q*(dp if R.E else d),'qz':q*ze,'qq':q*q}
    if R.E: A=1; B=1-q*(lam+F(Fr(9,2))*dp); T=(4*a*a*a*b+4*a*b*b*b)*a+(a*a*a*a+6*a*a*b*b)*b*B
    else: A=1-F(Fr(3,2))*q*d; B=(1-q*lam)*(1+3*q*d); T=F(Fr(40,81))*(1-q*lam*F(Fr(1,3)))+F(Fr(33,2000))*q*q
    Gc=B*(1+q*ze*(th-1)); Vc=B*(1-q*ze); ein=1-b*(1-ze*psi)*F(1/R.k); e=ein-b; r=ze*b*psi*F(1/(1-R.k)); L=[]
    parts=('1','q','d','u','v'); gs=lambda *n:sum(((mv[p])*G(n+(p,)) for p in parts),0*one*0)
    mu=[gs('mu',i) for i in range(4)]; nu=[gs('nu',0),gs('nu',1)]
    if K!=5 and K%2==1: nu[0]=nu[0]+one
    if K==5: nu[1]=nu[1]+one
    if K==3: kap=G(('kap','1'))+pt['u']*G(('kap','w')); nu[0]=nu[0]-kap; nu[1]=nu[1]+kap
    if K!=5: L+=[(('mu',i),mu[i]) for i in range(4)]+[(('nu',i),nu[i]) for i in (0,1)]
    else: L+=[(('mu',i),mu[i]) for i in (1,2)]+[(('nu',1),nu[1])]
    V={};x={};y={};C={}
    for t in P4:
        cof=one+sum(mu[i]*t[i] for i in range(4)); st=R.struct(t); C[t]=Vc if inA(t) and inN(t) else B if inA(t) else Gc if inN(t) else A
        x[t]=gs('x',t); y[t]=gs('y',t)
        if not(ext(t) and t[0]%2==0): L+=[(('x',t),x[t]),(('y',t),y[t])]
        tail=lambda sd:sum((mv[m]*G(('V',t,sd,m)) for m in ('q','qd','qz','qq','d','u')),0*one*0)
        if K==5: VA=cof+tail('A'); VB=(cof*B if st=='B' else cof)+tail('B')
        elif K in (1,3): VA=cof+tail('A'); VB=cof+tail('B')-(q*lam*one if st=='B' else 0*one)
        else: VA=cof+tail('A'); VB=cof+tail('B')
        V[t]=(VA,VB)
        if inA(t): L.append((('line0b',t),VB-cof*C[t])); continue
        if inN(t): L+=[(('clA',t),VA-cof*Gc),(('clB',t),VB-cof*Gc)]; continue
        L.append((('line0b',t),VB-cof*B))
        ir=F(1/R.rho)
        if R.E: L.append((('lineeb',t),(VA*e+VB*b)*a-cof*(1-q*F(R.c))*(a+q*(ein*ir-a))*ein))
        else: L.append((('lineeb',t),VA*e+VB*b-cof*(1-q*F(R.c))*(1+q*(ein*F(1/(R.rho*Fr(2,3)))-1))*ein))
        L.append((('linear',t),VA*(a-r)+VB*r-cof*A*a)); L.append((('order',t),VA-VB))
    om=((1,1,1,1),(3*b,3*b,F(Fr(3,2))*a,F(Fr(3,2))*a)); sd=(k,k,1,1); val=T*(one+(5+q)*sum(mu[i]*u[i] for i in range(4)))
    pw=[[1]+[None]*5 for _ in u]
    for i in range(4):
        for n in range(1,6): pw[i][n]=pw[i][n-1]*u[i]
    mon=lambda t:mult(t)*pw[0][t[0]]*pw[1][t[1]]*pw[2][t[2]]*pw[3][t[3]]
    for t in P4: val=val-(x[t]*a+y[t]*h)*mon(t)
    for l in (0,1):
        w=sum(om[l][i]*u[i] for i in range(4)); val=val-nu[l]*(F(Fr(40,81))*w*w*w*w*w)
    wA,wB=om[1][0],om[1][2]
    for ep in OCC:
        i1=ep[0]+ep[1]; w=1
        for _ in range(i1): w=w*wA
        for _ in range(5-i1): w=w*wB
        cf=-nu[0]-nu[1]*w
        for i in range(4):
            if ep[i]:
                t=pred(ep,i); cf=cf+(V[t][0 if i<2 else 1]+(1+q)*C[t]*mu[i]-x[t]-y[t]*sd[i])*F(Fr(ep[i],5))
        if ep in EDGE: L.append((('edge',ep),cf)); se=cf
        elif ep in Z0: L.append((('noedge',ep),-cf)); continue
        else:
            se=sum((mv[m]*G(('s',ep,m)) for m in ('1','q','d','z','qd','qz','qq','u')),0*one*0); L.append((('s',ep),se)); L.append((('cf',ep),se-cf))
        val=val-se*mon(ep)
    L.append(('main',val)); return L
def weight(R,pt):
    q,d,ze=pt['q'],abs(pt['d']),pt['ze']
    return {1:q*(q+d+ze),3:q*(q+d+ze),2:q+d+ze,4:q+d+ze,5:ze*(q+d),6:q+d+ze}[R.kind]
def rand(R,rng,n,edge=True):
    P=[]; r=lambda: rng.choice([rng.random(),10**(-3*rng.random()),0.,1.],p=[.45,.25,.15,.15])
    for _ in range(n): P.append((float(R.Q)*max(rng.choice([rng.random(),10**(-2*rng.random()),1.]),1e-2),(float(R.W) if R.kind in (1,2,5,6) else 1.)*r(),r(),r(),float(rng.integers(0,2))))
    return P

# ---------------- exact check
def ringpoint(R):
    from sympy.polys.rings import ring
    from sympy import QQ
    K,q,d,sg,t,l=ring('q,d,s,t,l',QQ); cv=lambda x:QQ(Fr(x).numerator,Fr(x).denominator); D=R.dims(); W=R.W if R.kind in (1,2,5,6) else 1
    return K,cv,R.point(q*cv(R.Q),d*cv(W),sg,t,l,F=cv)
def bern(P,low=(0,)*5):
    """least Bernstein coefficient on [0,1]^5 (exact) and the shape"""
    if not P: return Fr(0),()
    deg=[max(low[i],max(m[i] for m in P.itermonoms())) for i in range(5)]; A=np.empty([n+1 for n in deg],dtype=object); A.fill(Fr(0))
    for m,c in P.iterterms(): A[m]=Fr(int(c.numerator),int(c.denominator))
    for i,n in enumerate(deg):
        T=np.array([[Fr(math.comb(j,r),math.comb(n,r)) if r<=j else Fr(0) for r in range(n+1)] for j in range(n+1)],dtype=object); A=np.moveaxis(np.tensordot(T,np.moveaxis(A,i,0),axes=(1,0)),0,i)
    return min(A.flat),A.shape
def exact(R,val,low=(0,)*5):
    """val: name -> Fraction.  Checks all conditions with exact arithmetic.  Kinds 1,3: all are divided by q; kind 5: the main one by s."""
    K,cv,pt=ringpoint(R); G=lambda n:cv(val.get(n,0)); L=conds(R,pt,G,F=cv,one=K(1)); q,d,s,t,l=K.gens; bad=[]; info={}
    for lb,P in L:
        P=K(P) if not hasattr(P,'itermonoms') else P
        f=q if (R.kind in (1,3) and not(lb!='main' and lb[0]=='nu')) or (lb!='main' and lb[0] in ('line0b','lineeb','linear','order','clA','clB')) else s if R.kind==5 and lb=='main' else None
        if f is not None and P:
            Q_,r=P.div(f)
            if r: bad.append((lb,'not divisible')); continue
            P=Q_
        m,sh=bern(P,low if lb!='main' else (0,)*5); 
        if m<0: bad.append((lb,float(m)))
        if lb=='main': info['main']=(float(m),sh,len(P) if P else 0)
    return bad,info
