"""Certificates for a q-box [q0,q1], a near 2/3 (corner format with free polynomial bases).  Same formula code for the LP and for the exact check.
Box variables (x,y,s,t,l) in [0,1]^5: q=q0+(q1-q0)x, d=a-2/3=d0+dq*q+W*y, ze=z0+zq*q+s*(w0+wq*q) (+ dependence on |d| if wanted), th=1+(1/k-1)(t0+(t1-t0)t), lam(q,l).
types: 'S' unit (2/3)^q, T=40/81(1-q lam/3)+tau q^2; 'E' unit a^q, T=F_p(a), exact at ze=0; 'A' unit a^q, T=F_p(a), nothing exact."""
import sys, os, math, json, itertools, time, numpy as np
from fractions import Fraction as Fr
from math import factorial
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
P4=[t for t in itertools.product(range(5),repeat=4) if sum(t)==4]; P5=[t for t in itertools.product(range(6),repeat=4) if sum(t)==5]
def mult(t):
    r=factorial(sum(t))
    for x in t: r//=factorial(x)
    return r
inA=lambda t:t[2]+t[3]==0
inN=lambda t:t[1]+t[3]==0
OCC=[e for e in P5 if not inA(e) and not inN(e)]; Z0=[e for e in OCC if e[1]==e[2]==0]; EDGE=[(4,0,0,1),(2,0,0,3)]
pred=lambda e,i:tuple(e[j]-(j==i) for j in range(4))
ext=lambda t:t[1]==t[2]==0
struct=lambda t:None if not ext(t) else ('B' if t[0]%2==0 else 'A')
LN2=(Fr(693147,10**6),Fr(693148,10**6))
up=lambda x,D=10**5:Fr(math.ceil(x*D),D)
dn=lambda x,D=10**5:Fr(math.floor(x*D),D)
class Reg:
    def __init__(s,typ,q0,q1,k,d0,dq,W,z,w,Wq=0,tau=(Fr(21,1250),Fr(3,125)),th=(0,1),bases=None,ex=None,sc=None):
        """z=(z0,zq), w=(w0,wq)"""
        F=lambda x:Fr(str(x)) if isinstance(x,float) else Fr(x)
        s.typ,s.q0,s.q1,s.k,s.d0,s.dq,s.W=typ,*map(F,(q0,q1,k,d0,dq,W)); s.z=tuple(map(F,z)); s.w=tuple(map(F,w)); s.tau=tuple(map(F,tau)); s.Wq=F(Wq); s.th=tuple(map(F,th)); s.unitA=typ in 'EA'
        ds=[s.d0+s.dq*q+W_ for q in (s.q0,s.q1) for W_ in (0,s.W+s.Wq*q)]; s.dr=(min(ds),max(ds)); s.D=max(abs(x) for x in ds) or Fr(1); s.Zm=max(s.z[0]+s.z[1]*q+s.w[0]+s.w[1]*q for q in (s.q0,s.q1))
        s.rho=Fr(3,2)-1/(2*s.k); L=-math.log(float(s.rho)); s.c1=dn(L); s.c2=up(L*L/2)          # rho^q <= 1-c1 q+c2 q^2
        if not s.unitA: s.l1,s.l2=Fr(240227,10**6),Fr(5551,10**5)   # ln2-l1 q <= lam <= ln2-l1 q+l2 q^2
        else:
            v=[]
            for q in np.linspace(float(s.q0),float(s.q1),9):
                for d in np.linspace(float(s.dr[0]),float(s.dr[1]),9): M=math.log((2/3+d)/(1/3-d)); v.append((1-math.exp(-q*M))/q-4.5*d)
            s.lb=(dn(min(v)-2e-6),up(max(v)+2e-6))
        s.bas=bases or {}; s.exact=ex; s.sc=F(sc) if sc else s.q1
    def point(s,x,y,sg,t,l,F=float):
        q=F(s.q0)+F(s.q1-s.q0)*x; d=F(s.d0)+F(s.dq)*q+(F(s.W)+F(s.Wq)*q)*y; w=F(s.w[0])+F(s.w[1])*q; ze=F(s.z[0])+F(s.z[1])*q+sg*w; th=1+F(1/s.k-1)*(F(s.th[0])+F(s.th[1]-s.th[0])*t)
        if s.unitA: lam=F(s.lb[0])+F(s.lb[1]-s.lb[0])*l
        else: lam=F(LN2[0])-F(s.l1)*q+l*(F(LN2[1]-LN2[0])+F(s.l2)*q*q)
        return dict(q=q,d=d,ze=ze,th=th,lam=lam,k=F(s.k),w=w)
    def basis(s,fam):
        """list of monomials (i,j,k,m): q^^i d^^j z^^k with the prefactor q^m; hats are normalised to [0,1] resp. [-1,1]"""
        A1=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
        return s.bas.get(fam,A1)
    def mon(s,pt,F=float):
        q,d,z=pt['q']*F(1/s.q1),pt['d']*F(1/s.D),pt['ze']*F(1/s.Zm)
        def f(m):
            r=1
            for v,n in zip((q,d,z),m):
                for _ in range(n): r=r*v
            return r
        return f
    def names(s):
        N=[]; add=lambda f,key,L:N.extend((f,)+key+(m,) for m in L); E=s.typ=='E'
        for i in range(4):
            if E and i in (0,3): continue
            add('mu',(i,),s.basis('mu'))
        if E: add('nu',(1,),s.basis('nu'))
        else: add('kap',(),s.basis('kap')); add('nu',(0,),s.basis('nu'))
        for t in P4:
            if E and ext(t) and t[0]%2==0: continue
            add('x',(t,),s.basis('x')); add('y',(t,),s.basis('x'))
        for t in P4:
            for sd in 'AB':
                if sd=='A' and inA(t): continue
                if E and struct(t)==sd: add('V',(t,sd),[m for m in s.basis('VE')])
                else: add('V',(t,sd),s.basis('V'))
        for e in OCC:
            if e in Z0: continue
            add('s',(e,),s.basis('s'))
        return N
    C1=30.; big=False
    def bounds(s,n):
        if n[0]=='kap': return (-3.,3.)
        return (-s.C1,s.C1)
def conds(R,pt,G,F=float,one=1.,only=False):
    q,d,ze,th,lam,k=(pt[x] for x in ('q','d','ze','th','lam','k')); a=F(Fr(2,3))+d; b=F(Fr(1,3))-d; Z=ze*b; X=a-th*Z; u=(X,a-X,Z,b-Z); h=k*X+Z; psi=1-k*th; E=R.typ=='E'
    if R.unitA: A=1; B=1-q*(lam+F(Fr(9,2))*d); T=4*a*a*b*(a*a+b*b)+a*a*(a*a+6*b*b)*(b*B)
    else: A=1+F(Fr(3,2))*(q*d); B=(1-q*lam)*(1-3*(q*d)); T=F(Fr(40,81))*(1-q*lam*F(Fr(1,3)))+(F(R.tau[0])+F(R.tau[1])*q)*(q*q)
    Gc=B*(1+q*ze*(th-1)); Vc=B*(1-q*ze); ein=1-b*(1-ze*psi)*F(1/R.k); e=ein-b; r=ze*b*psi*F(1/(1-R.k)); L=[]; mo=R.mon(pt,F); cache={}; q1=F(R.sc)
    def M(m):
        if m not in cache: cache[m]=mo(m)
        return cache[m]
    zero=0*one
    gs=lambda fam,*key:sum((M(m)*G((fam,)+key+(m,)) for m in R.basis('x' if fam=='y' else fam)),zero)
    mu=[q1*gs('mu',i) if not (E and i in (0,3)) else zero for i in range(4)]
    if E: nu=[zero,one+q1*gs('nu',1)]
    else: kp=gs('kap'); nu=[one-kp+q1*gs('nu',0),kp]
    for i in range(4):
        if not (E and i in (0,3)): L.append((('mu',i),mu[i]))
    if not E: L.append((('nu',0),nu[0]))
    L.append((('nu',1),nu[1]))
    V={};x={};y={};C={}
    for t in P4:
        cof=one+sum(mu[i]*t[i] for i in range(4)); st=struct(t); C[t]=Vc if inA(t) and inN(t) else B if inA(t) else Gc if inN(t) else A
        if E and st=='B': x[t]=y[t]=zero
        else: x[t]=q1*gs('x',t); y[t]=q1*gs('y',t); L+=[(('x',t),x[t]),(('y',t),y[t])]
        def tail(sd):
            if E and st==sd: return q1*ze*sum((M(m)*G(('V',t,sd,m)) for m in R.basis('VE')),zero)
            return q1*sum((M(m)*G(('V',t,sd,m)) for m in R.basis('V')),zero)
        VA=(cof*A if st=='A' else cof)+tail('A'); VB=(cof*B if st=='B' else cof)+tail('B'); V[t]=(VA,VB)
        if only: continue
        if inA(t): L.append((('line0b',t),VB-cof*C[t])); continue
        if inN(t): L+=[(('clA',t),VA-cof*Gc),(('clB',t),VB-cof*Gc)]; continue
        L.append((('line0b',t),VB-cof*B)); cc=1-q*(F(R.c1)-F(R.c2)*q)
        if R.unitA: L.append((('lineeb',t),(VA*e+VB*b)*a-cof*(cc*(a+q*(ein*F(1/R.rho)-a))*ein)))
        else: L.append((('lineeb',t),VA*e+VB*b-cof*(cc*(1+q*(ein*F(1/(R.rho*Fr(2,3)))-1))*ein)))
        L.append((('linear',t),VA*(a-r)+VB*r-cof*(A*a))); L.append((('order',t),VA-VB))
    om=((1,1,1,1),(3*b,3*b,F(Fr(3,2))*a,F(Fr(3,2))*a)); sd=(k,k,1,1); val=T*(one+(5+q)*sum(mu[i]*u[i] for i in range(4)))
    pw=[[1]+[None]*5 for _ in u]
    for i in range(4):
        for n in range(1,6): pw[i][n]=pw[i][n-1]*u[i]
    mon=lambda t:mult(t)*pw[0][t[0]]*pw[1][t[1]]*pw[2][t[2]]*pw[3][t[3]]
    for t in P4:
        if not (E and struct(t)=='B'): val=val-(x[t]*a+y[t]*h)*mon(t)
    w=F(Fr(9,2))*a*b; val=val-nu[0]*F(Fr(40,81))-nu[1]*(F(Fr(40,81))*w*w*w*w*w); wA,wB=om[1][0],om[1][2]
    for ep in OCC:
        i1=ep[0]+ep[1]; w=1
        for _ in range(i1): w=w*wA
        for _ in range(5-i1): w=w*wB
        cf=-nu[0]-nu[1]*w
        for i in range(4):
            if ep[i]: t=pred(ep,i); cf=cf+(V[t][0 if i<2 else 1]+(1+q)*C[t]*mu[i]-x[t]-y[t]*sd[i])*F(Fr(ep[i],5))
        if ep in EDGE: L.append((('edge',ep),cf)); se=cf
        elif ep in Z0: L.append((('noedge',ep),-cf)); continue
        else: se=q1*gs('s',ep); L.append((('s',ep),se)); L.append((('cf',ep),se-cf))
        val=val-se*mon(ep)
    L.append(('main',val)); return L
def weight(R,pt):
    q,d,ze=pt['q'],abs(pt['d']),pt['ze']
    return {'S':q*(q+max(-pt['d'],0)+ze),'A':q*(q+d+ze),'E':q*ze}[R.typ]
def div(R,lb,pt):
    """divisor for a side condition, factor of eta (the exact lines of type E vanish at ze=0)"""
    q1=float(R.sc)
    if R.typ=='E' and lb[0] in ('line0b','linear') and struct(lb[1])==('B' if lb[0]=='line0b' else 'A'): return q1,pt['ze']
    return q1,1.
# ---------- LP
def bmat(n,x): return np.array([[math.comb(n,r)*t**r*(1-t)**(n-r) for r in range(n+1)] for t in x])
def ringpoint(R):
    from sympy.polys.rings import ring
    from sympy import QQ
    K,*g=ring('x,y,s,t,l',QQ); cv=lambda x:QQ(Fr(x).numerator,Fr(x).denominator); return K,cv,R.point(*g,F=cv)
def degs(R,names,main=False):
    rng=np.random.default_rng(1); K,cv,pt=ringpoint(R); v={n:Fr(int(rng.integers(1,99)),97) for n in names}; D=[0]*5
    for lb,P in conds(R,pt,lambda n:cv(v.get(n,0)),F=cv,one=K(1)):
        if (lb=='main')==main and hasattr(P,'itermonoms'): D=[max(x,max((m[i] for m in P.itermonoms()),default=0)) for i,x in enumerate(D)]
    return D
def tensors(R,names,ix,N,eta):
    one=np.zeros(N+1); one[-1]=1.; unit=np.eye(N+1); zero=np.zeros(N+1); G=lambda n:unit[ix[n]] if n in ix else zero
    D=degs(R,names); nod=[(np.arange(n+1)+1)/(n+2) if n else np.array([.5]) for n in D]; T=[np.linalg.inv(bmat(n,x)) for n,x in zip(D,nod)]; val={}
    for I in itertools.product(*[range(n+1) for n in D]):
        pt=R.point(*[nod[i][j] for i,j in enumerate(I)])
        for lb,v in conds(R,pt,G,one=one):
            if lb=='main': continue
            dv,mf=div(R,lb,pt); v=np.array(v,float)
            v=v/dv if dv!=1. else v          # all conditions except nu are divisible by q? if not: harmless for sampling of the polynomial after multiplication
            v[-1]-=eta*mf; val.setdefault(lb,[]).append((v,dv))
    out={}
    for lb,LL in val.items():
        A=np.array([v*dv for v,dv in LL]); c=np.flatnonzero(np.abs(A).max(axis=0)>0); A=A[:,c].reshape([n+1 for n in D]+[len(c)])
        for i in range(5): A=np.moveaxis(np.tensordot(T[i],A,axes=(1,i)),0,i)
        A=A.reshape(-1,len(c)); A[np.abs(A)<1e-10]=0; out[lb]=(c,A)
    return D,out
def main_tensor(R,names,ix,N,chunk=300):
    """Bernstein coefficients of main (columns: unknowns, constant) and of the weight"""
    D=degs(R,names,main=True); one=np.zeros(N+1); one[-1]=1.; unit=np.eye(N+1); zero=np.zeros(N+1); G=lambda n:unit[ix[n]] if n in ix else zero
    nod=[.5-.5*np.cos((np.arange(n+1)+.5)*np.pi/(n+1)) for n in D]; T=[np.linalg.inv(bmat(n,x)) for n,x in zip(D,nod)]
    P=np.array(list(itertools.product(*nod))); A=np.empty((len(P),N+1)); W=np.empty(len(P))
    for i in range(0,len(P),chunk):
        pt=R.point(*[P[i:i+chunk,j][:,None] for j in range(5)]); pt={k:(v if isinstance(v,np.ndarray) else np.float64(v)) for k,v in pt.items()}
        A[i:i+chunk]=conds(R,pt,G,one=one)[-1][1]; w=weightP(R,pt); W[i:i+chunk]=np.broadcast_to(w,(len(P[i:i+chunk]),1))[:,0]
    sh=[n+1 for n in D]; A=A.reshape(sh+[N+1]); W=W.reshape(sh)
    for i in range(5): A=np.moveaxis(np.tensordot(T[i],A,axes=(1,i)),0,i); W=np.moveaxis(np.tensordot(T[i],W,axes=(1,i)),0,i)
    return D,A.reshape(-1,N+1),W.reshape(-1)
def weightP(R,pt):
    q,d,ze=pt['q'],pt['d'],pt['ze']; d=-d if R.dr[1]<=0 else d
    return {'S':q*(q+d+ze),'A':q*(q+d+ze),'E':q*ze}[R.typ]
def rand(rng,n):
    r=lambda: rng.choice([rng.random(),10**(-2*rng.random()),0.,1.],p=[.5,.1,.2,.2]); return [(r(),r(),r(),r(),float(rng.integers(0,2))) for _ in range(n)]
TL=300.
class LP:
    """max t = last variable; rows  A x <= b are added, the dual simplex starts from the last basis"""
    def __init__(s,bounds,tol):
        from scipy.optimize._highspy import _core as hc
        s.hc=hc; s.h=hc._Highs(); s.inf=hc.kHighsInf; n=len(bounds); s.n=n
        for k,v in (('output_flag',False),('primal_feasibility_tolerance',tol),('dual_feasibility_tolerance',1e-7),('threads',1),('random_seed',1)): s.h.setOptionValue(k,v)
        lo=np.array([-s.inf if x[0] is None else x[0] for x in bounds],float); hi=np.array([s.inf if x[1] is None else x[1] for x in bounds],float)
        s.h.addVars(n,lo,hi); s.h.changeColCost(n-1,-1.); s.m=0; s.age=[]
    def add(s,rows):
        if not rows: return
        st=np.r_[0,np.cumsum([len(r[0]) for r in rows])][:-1].astype(np.int32); ix=np.concatenate([r[0] for r in rows]).astype(np.int32); v=np.concatenate([r[1] for r in rows]).astype(float)
        s.h.addRows(len(rows),np.full(len(rows),-s.inf),np.array([r[2] for r in rows],float),len(ix),st,ix,v); s.m+=len(rows); s.age+=[0]*len(rows)
    def solve(s,tl=300.):
        """(x, duals) or (None, 'infeasible') if two cold solves with different settings say so, or (None, 'solver: ...') if the solver failed"""
        S=s.hc.HighsModelStatus; seen=[]
        for cfg in (None,dict(presolve='on',solver='simplex'),dict(presolve='off',solver='simplex',simplex_strategy=4),dict(presolve='on',solver='ipm')):
            if cfg is not None:
                s.h.clearSolver()
                for k,v in cfg.items(): s.h.setOptionValue(k,v)
            s.h.setOptionValue('time_limit',s.h.getRunTime()+tl); s.h.run(); st=s.h.getModelStatus(); seen.append(str(st).split('.')[-1])
            s.h.setOptionValue('solver','choose'); s.h.setOptionValue('simplex_strategy',1); s.h.setOptionValue('presolve','choose')
            if st==S.kOptimal: s.log=seen; so=s.h.getSolution(); return np.array(so.col_value),np.array(so.row_dual)
            if seen[1:].count('kInfeasible')>=2: return None,'infeasible'
        return None,'solver: '+','.join(seen)
def solve(R,eta=1e-6,rounds=200,seed=0,verbose=True,cap=5.,tol=1e-9,stop=None,nper=40,tmax=600.,keep=False,mb=False):
    names=R.names(); ix={n:i for i,n in enumerate(names)}; N=len(names); t0=time.time(); D,TB=tensors(R,names,ix,N,eta)
    if verbose: print('  %d unknowns, side degrees %s, tensors %.0fs'%(N,D,time.time()-t0),flush=True)
    one=np.zeros(N+1); one[-1]=1.; unit=np.eye(N+1); zero=np.zeros(N+1); G=lambda n:unit[ix[n]] if n in ix else zero; rng=np.random.default_rng(seed)
    if mb:
        DM,MA,MW=__import__('lpoly').main_tensor2(R,names,ix,N); ok=MW>1e-9*MW.max(); MA=MA[ok]/MW[ok][:,None]; MA[np.abs(MA)<1e-11]=0
        if verbose: print('  main degrees %s, %d coefficients %.0fs'%(DM,len(MA),time.time()-t0),flush=True)
    fixp=(lambda p:(p[0],p[1],max(p[2],.02),p[3],p[4])) if R.typ=='E' else (lambda p:p)
    new=[]; have=set(); lp=LP([R.bounds(n) for n in names]+[(None,cap)],tol)
    def main(p):
        pt=R.point(*fixp(p)); v=np.asarray(conds(R,pt,G,one=one)[-1][1],float)/weight(R,pt); new.append((np.arange(N+1),np.r_[-v[:N],1.],v[N]))
    for p in rand(rng,60)+list(itertools.product((0.,1.),repeat=5)): main(p)
    def side(lb,j):
        if (lb,j) in have: return
        have.add((lb,j)); c,A=TB[lb]; m=c<N; v=A[j]; nr=np.abs(v[m]).max() if m.any() else 0.
        if nr<1e-10: return
        new.append((c[m],-v[m]/nr,(v[~m].sum())/nr))
    nrm={lb:np.maximum(np.abs(A).max(axis=1),1e-9) for lb,(c,A) in TB.items()}
    for lb,(c,A) in TB.items():
        for j in (0,len(A)-1): side(lb,j)
    cold=0
    for it in range(rounds):
        t1=time.time(); lp.add(new); new.clear(); x,st=lp.solve(TL)
        if x is None:
            if verbose: print('  LP',st,'after %d rounds, %d rows %.0fs'%(it,lp.m,time.time()-t0),flush=True)
            return st
        m=x[-1]; X=np.r_[x[:N],1.]; nv=0; wv=0.; tl=time.time()-t1; rs=0.
        for lb,(c,A) in TB.items():
            s=A@X[c]/nrm[lb]; rs=min(rs,min((s[j] for j in np.flatnonzero(s<-1e-6) if (lb,int(j)) in have and nrm[lb][j]>1e-7),default=0.)); o=[j for j in np.argsort(s) if s[j]<-2e-8 and (lb,int(j)) not in have][:nper]
            for j in o: nv+=1; wv=min(wv,s[j]); side(lb,int(j))
        if mb:
            z=MA@X; o=[j for j in np.argsort(z)[:8*nper] if z[j]<m-2e-3*abs(m)-1e-9 and ('mb',int(j)) not in have][:4*nper]
            for j in o: nv+=1; have.add(('mb',int(j))); new.append((np.arange(N+1),np.r_[-MA[j,:N],1.],MA[j,N]))
        if rs<-1e-5:
            if verbose: print('  residual %.1e: cold start'%rs)
            lp.h.clearSolver(); cold+=1; lp.h.setOptionValue('simplex_scale_strategy',[0,4,2][cold%3]); nv+=1
            if cold>8: return 'solver: residual %.1e'%rs
        g=dict(zip(names,x)); gg=lambda n:g.get(n,0.); C=[]
        for p in rand(rng,300): p=fixp(p); pt=R.point(*p); C.append((conds(R,pt,gg)[-1][1]/weight(R,pt),p))
        C.sort(key=lambda z:z[0])
        for v,p in C[:15]:
            if v<m-.2*abs(m)-1e-7: main(p); nv+=1
        if len(lp.log)>1 and verbose: print('  (retries: %s)'%lp.log)
        if verbose: print('  round %d rows %d margin %+.6f, %d violated, worst side %+.1e, least main %+.6f %s  LP %.1fs total %.0fs'%(it,lp.m,m,nv,wv,C[0][0],np.round(C[0][1],2),tl,time.time()-t0),flush=True)
        if m<(0 if stop is None else stop) or not nv or time.time()-t0>tmax: break
    return m,g,C[0],D,not nv
def bern(P,low=(0,)*5):
    if not P: return Fr(0),()
    deg=[max(low[i],max(m[i] for m in P.itermonoms())) for i in range(5)]; A=np.empty([n+1 for n in deg],dtype=object); A.fill(Fr(0))
    for m,c in P.iterterms(): A[m]=Fr(int(c.numerator),int(c.denominator))
    for i,n in enumerate(deg):
        T=np.array([[Fr(math.comb(j,r),math.comb(n,r)) if r<=j else Fr(0) for r in range(n+1)] for j in range(n+1)],dtype=object); A=np.moveaxis(np.tensordot(T,np.moveaxis(A,i,0),axes=(1,0)),0,i)
    return min(A.flat),A.shape
def rnd_(v,D=10**8): return {n:Fr(int(round(x*D)),D) for n,x in v.items() if abs(x)>1e-8}
def exact(R,val,low=(0,)*5,lowm=(0,)*5):
    K,cv,pt=ringpoint(R); L=conds(R,pt,lambda n:cv(val.get(n,0)),F=cv,one=K(1)); bad=[]; info=None
    for lb,P in L:
        P=K(P) if not hasattr(P,'itermonoms') else P
        if lb=='main' and R.typ=='E':
            P,r=P.div(K.gens[2])
            if r: bad.append((lb,'not divisible')); continue
        m,sh=bern(P,low if lb!='main' else tuple(x-(i==2 and R.typ=='E') for i,x in enumerate(lowm)))
        if m<0: bad.append((lb,float(m)))
        if lb=='main': info=(float(m),sh,len(P) if P else 0)
    return bad,info
