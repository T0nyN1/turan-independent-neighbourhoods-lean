"""Writes PowersFive/Low/Band/<Name>.lean: the data of a band region and the kernel checks.  Input: solutions of the LP in gen5/band/fin_<n>.txt (written by gen5/band/fb.py).
Usage: python gen5/band_files.py a2 a3 ..."""
import sys, os, ast, math
H=os.path.dirname(os.path.abspath(__file__)); BD=os.path.join(H,'band'); sys.path.insert(0,BD); os.chdir(BD)
from fb import *
TXT=dict(S='type S, unit `(2/3) ^ q`',A='type S, unit `a ^ q`',E='type E, unit `a ^ q`')
def pr(x): x=Fr(x); return '(%d, %d)'%(x.numerator,x.denominator)
def wrap(s,n=150):
    out=[];cur=''
    for tok in s.split(' '):
        if cur and len(cur)+len(tok)+1>n: out.append(cur); cur='  '+tok
        else: cur=cur+(' ' if cur else '')+tok
    return '\n'.join(out+[cur])
DEN=10**9
class Reg2:
    """integers for the multipliers (denominator DEN, monomials 1,q,d,ze without normalisation)"""
    def __init__(s,n):
        s.n=n; a,_=J[n]; s.R=R=reg(*a); _,r=ast.literal_eval(open('fin_%s.txt'%n).read()); s.g=r[1]; s.E=R.typ=='E'; s.D=r[3]
        nm=[Fr(1),1/R.q1,1/R.D,1/R.Zm]; ms=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]; q1=R.sc
        def li(fam,*key,pre=q1): return [int(round(float(Fr(s.g.get((fam,)+key+(m,),0.))*pre*c)*DEN)) for m,c in zip(ms,nm)]
        one=[DEN,0,0,0]; z=[0]*4; add=lambda x,y,sg=1:[a+sg*b for a,b in zip(x,y)]
        s.mu=[li('mu',i) if not (s.E and i in (0,3)) else z for i in range(4)]
        if s.E: s.nu=[z,add(one,li('nu',1))]
        else: kp=li('kap',pre=1); s.nu=[add(add(one,kp,-1),li('nu',0)),kp]
        s.x=[li('x',t) for t in P4]; s.y=[li('y',t) for t in P4]; s.va=[li('V',t,'A') for t in P4]; s.vb=[li('V',t,'B') for t in P4]
        s.ss=[li('s',e) if e not in Z0 and e not in EDGE else z for e in OCC]
    def repair(s,bad):
        """type E: raise the constant term of an exact line (its tail is ze times a linear polynomial) by the deficit"""
        for (nm,*key),m in bad:
            if s.E and nm=='line0b' and struct(key[0])=='B': s.vb[P4.index(key[0])][0]+=int(-m*DEN*1.2)+10
            elif s.E and nm=='linear' and struct(key[0])=='A': s.va[P4.index(key[0])][0]+=int(-m*DEN*2)+10
            else: return False
        return True
    def par(s):
        """the unknowns in the normalisation of band.py, exactly as the integers say"""
        R=s.R; nm=[Fr(1),1/R.q1,1/R.D,1/R.Zm]; ms=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]; v={}
        def put(l,fam,*key,pre=R.sc):
            for x,m,c in zip(l,ms,nm):
                if x: v[(fam,)+key+(m,)]=Fr(x,DEN)/(pre*c)
        sub=lambda x,y:[a-b for a,b in zip(x,y)]; one=[DEN,0,0,0]
        for i in range(4): put(s.mu[i],'mu',i)
        if s.E: put(sub(s.nu[1],one),'nu',1)
        else: put(s.nu[1],'kap',pre=1); put(sub([a+b for a,b in zip(*s.nu)],one),'nu',0)
        for L,f in ((s.x,'x'),(s.y,'y')):
            for t,l in zip(P4,L): put(l,f,t)
        for L,f in ((s.va,'A'),(s.vb,'B')):
            for t,l in zip(P4,L): put(l,'V',t,f)
        for e,l in zip(OCC,s.ss): put(l,'s',e)
        return v
    def check(s):
        """exact check; returns the bad conditions, the least Bernstein coefficient of main - wt, the boxes"""
        R=s.R; v=s.par(); DM=degs(R,R.names(),main=True); K,cv,pt=ringpoint(R); L=conds(R,pt,lambda n:cv(v.get(n,0)),F=cv,one=K(1)); bad=[]
        for lb,P in L:
            P=K(P) if not hasattr(P,'itermonoms') else P
            if lb=='main':
                if s.E:
                    a=cv(T)+pt['d']; b=cv(Fr(1,3))-pt['d']; X=a-pt['th']*(pt['ze']*b); w=a**4*b-X**4*(b*(1-pt['ze']))
                    lo,g=Fr(0),Fr(1,10)
                    while True:
                        m=bern(P-cv(g)*w,DM)[0]
                        if m>=0: break
                        g/=2
                        assert g>Fr(1,10**9),'main %g'%float(m)
                    s.wt=Fr(1,2**0)*g
                else:
                    m=bern(P,DM)[0]; s.wt=dn(m*Fr(3,4),10**9)
                    if m<=0: bad.append((lb,float(m)))
                s.m=float(m)
            else:
                m=bern(P,s.D)[0]
                if m<0: bad.append((lb,float(m)))
                if s.E and lb==('edge',(4,0,0,1)): s.gain=m
        if s.E: s.wt=min(s.wt,s.gain*5)      # se = cf >= wt/5
        s.wt=dn(s.wt,10**9)
        b=box(R,v); f=lambda b,D:(b[0]+sum(max(0,y-x) for x,y in zip(b[1:],D))+(12 if b[1]>8 else 10),)+tuple(map(max,b[1:],D)); s.bm,s.bs=f(b[0],DM),f(b[1],s.D)
        return bad
def lean(s):
    R=s.R; li=lambda L:'['+', '.join('(%d, %d, %d, %d)'%tuple(l) for l in L)+']'; N=s.n.capitalize(); f=lambda x:'⟨'+', '.join(map(str,x))+'⟩'
    if R.unitA: lam=(R.lb[0],Fr(0),R.lb[1]-R.lb[0],Fr(0))
    else: lam=(R.l0,-R.l1,R.lc[0],R.lc[1])
    k=R.k; rg={'S':'regS par dat','A':'regA par false dat','E':'regA par true dat'}[R.typ]
    par='⟨'+', '.join(map(pr,(R.q0,R.q1-R.q0,R.d0,R.dq,R.W,R.Wq,R.z[0],R.z[1],R.w[0],R.w[1])))+', %d, %d, '%(k.numerator,k.denominator)+', '.join(map(pr,(R.c1,R.c2)+lam+(s.wt,)))+'⟩'
    o=f'''import PowersFive.Low.Band.Base

/-!
# Band region {N}: {TXT[R.typ]}

`q ∈ [{R.q0}, {R.q1}]`, slope `{k}`. Written by `gen5/band_files.py`. The kernel checks that all Bernstein coefficients of the conditions are nonnegative.
-/

set_option maxRecDepth 100000

namespace PowersFive.Low.Band.{N}

def par : Par := {par}

'''
    o+=wrap(f'def dat : Dat := ⟨{DEN}, {li(s.mu)}, {li(s.nu)}, {li(s.x)}, {li(s.y)}, {li(s.va)}, {li(s.vb)}, {li(s.ss)}⟩')+f'''

theorem main_ok : chkL {f(s.bm)} [({rg}).main tyL eyL] = true := by decide +kernel

theorem side_ok : chkL {f(s.bs)} (({rg}).side tyL eyL) = true := by decide +kernel

theorem good : AllGood ({rg}) := allGood main_ok side_ok
'''
    if s.E: o+=f'''
theorem gain_ok : chkL {f(s.bs)} [gainE par dat] = true := by decide +kernel
'''
    return o.replace('open','open')+f'''
end PowersFive.Low.Band.{N}
'''
if __name__=='__main__':
    for n in sys.argv[1:]:
        t0=time.time(); s=Reg2(n); bad=s.check()
        if bad and s.repair(bad): print('repair',bad,flush=True); bad=s.check()
        print(n,'bad',bad[:5],'least main %.2e'%s.m,'wt',s.wt,'boxes',s.bm,s.bs,'%.0fs'%(time.time()-t0),flush=True)
        if not bad: open(os.path.join(H,'..','PowersFive','Low','Band',n.capitalize()+'.lean'),'w').write(lean(s).replace('namespace PowersFive.Low.Band.%s\n'%n.capitalize(),'namespace PowersFive.Low.Band.%s\n\nopen PowersFive.Low.Corner\n'%n.capitalize()))
