"""Certificate for Powers/Band: cells [r0,r1] x [a0,a1] (r = p-1 in 1/100, the rest in 1/10^6).
Exact integer model of the Lean checker `Powers/Band/Check.lean`; the floating point part only chooses the numbers.
usage: python band_gen.py [directory for Cert1.lean, Cert2.lean]"""
import sys, os
from math import comb, floor, ceil
import numpy as np
S=10**6
# ---------- exact polynomials: value = sum c[i][j][k] al^i th^j z^k / 10^k0
def norm(d): return {m:c for m,c in d.items() if c}
class D:
    def __init__(s,k,d): s.k=k; s.d=norm(d)
    def lift(s,k): f=10**(k-s.k); return {m:c*f for m,c in s.d.items()}
    def __add__(s,o):
        o=C(o); k=max(s.k,o.k); a=s.lift(k); 
        for m,c in o.lift(k).items(): a[m]=a.get(m,0)+c
        return D(k,a)
    __radd__=__add__
    def __neg__(s): return D(s.k,{m:-c for m,c in s.d.items()})
    def __sub__(s,o): return s+(-C(o))
    def __rsub__(s,o): return C(o)+(-s)
    def __mul__(s,o):
        o=C(o); a={}
        for m,c in s.d.items():
            for n,e in o.d.items():
                q=(m[0]+n[0],m[1]+n[1],m[2]+n[2]); a[q]=a.get(q,0)+c*e
        return D(s.k+o.k,a)
    __rmul__=__mul__
    def ev(s,x,y,z): return sum(c*x**i*y**j*z**k for (i,j,k),c in s.d.items())/10**s.k
def C(x,k=0): return x if isinstance(x,D) else D(k,{(0,0,0):x})
def lin(ax,x,y,k=6):
    m=[0,0,0]; m[ax]=1; return D(k,{(0,0,0):x,tuple(m):y-x})
def bil(x00,x01,x10,x11,k=6):   # x_{theta,alpha}
    return D(k,{(0,0,0):x00,(0,1,0):x10-x00,(1,0,0):x01-x00,(1,1,0):x11-x10-x01+x00})
def bernmin(P):
    """smallest coefficient of the homogenised polynomial (sign is what matters)"""
    if not P.d: return 0
    n=[max(m[i] for m in P.d) for i in range(3)]; A={}
    for (i,j,k),c in P.d.items():
        for x in range(n[0]-i+1):
            for y in range(n[1]-j+1):
                for z in range(n[2]-k+1):
                    q=(i+x,j+y,k+z); A[q]=A.get(q,0)+c*comb(n[0]-i,x)*comb(n[1]-j,y)*comb(n[2]-k,z)
    return min(A.get((i,j,k),0) for i in range(n[0]+1) for j in range(n[1]+1) for k in range(n[2]+1))/10**P.k
# ---------- the checker
def powers_ok(X,Y,R,lo,hi):
    """lo/S <= (X/Y)^(R/100) <= hi/S"""
    return lo**100*Y**R<=X**R*S**100 and X**R*S**100<=hi**100*Y**R
def polys(c,which=None):
    """dict name -> list of polynomials that must have nonnegative Bernstein coefficients"""
    g=c; out={}
    a=lin(0,g['a0'],g['a1']); b=C(1)-a; cc=C(2)*a-1; R=lin(1,g['r0'],g['r1'],2)
    d=bil(g['d00'],g['d01'],g['d10'],g['d11']); La=bil(g['L00'],g['L01'],g['L10'],g['L11'])
    U=lin(0,g['u0'],g['u1']); V=lin(0,g['v0'],g['v1']); W=lin(0,g['w0'],g['w1']); th=lin(1,0,1,0)
    au=C(g['au'],6); am=C(g['am'],6); ac=C(g['ac'],6); bc=C(1)-ac
    def up(r,K,U):
        n=0 if r<=100 else 1; rho=C(r-100*n,2); K=C(K,6)
        x=K*((C(1)-rho)*a*(C(1)-au)+rho*b*au)
        return U*a*(C(1)-au)-x if n==0 else U*a*a*(C(1)-au)-x*b
    out['upU']=[up(g['r0'],g['K0'],U)]; out['upV']=[up(g['r1'],g['K1'],V)]
    r1=C(g['r1'],2)
    out['lowW']=[C(g['k1'],6)*((C(1)+r1)*b*am-r1*(C(1)-am)*a)-W*b*am]
    out['delta']=[C(1)-(C(1)-th)*U-th*V-(C(4)+R)*d]
    r2=C(g['r1']+5,2)
    po=C(3)*ac*ac*bc+bc*bc*bc; pe=ac*ac*ac+C(3)*ac*bc*bc
    br=po*ac*((r2-R)*C(g['p1'],6)-(r1-R)*C(g['p2'],6))+pe*bc*((r2-R)*C(g['q1'],6)-(r1-R)*C(g['q2'],6))
    out['Lam']=[br*(am-R*(a-am))-am*C(5,2)*La]
    f0=C(g['f0'],2); f1=C(g['f1'],2); y0=f0*b; y1=f1*b; eta=C(1,3); M=La-eta
    out['small']=[cc-d*(a-y0)]
    l=[]; w=1000//g['n1']
    for i in range(g['n1']):
        z=lin(2,i*w,i*w+w,3); Z=y0+(b-y0)*z; X=a-Z; T=cc+d*(a-C(2)*X)
        V0=C(3)*a*b*(a-d*X)-C(3)*X*Z*T+b*b*b-Z*Z*Z; V1=C(3)*Z*T+C(6)*X*Z*(C(1)-d)-C(3)*a*b*(C(1)-d)
        l+=[M-V0,(C(1)-d)*(M-V0)-d*(Z-y0)*V1]
    out['one']=l; l=[]; w=1000//g['n2']
    for i in range(g['n2']):
        u=lin(2,i*w,i*w+w,3); Z=b-u*(b-y1); X=u*(a-y1); m=a-d*(a-y0)
        l.append(M-(C(3)*a*b*m-C(3)*X*Z*(m-(C(1)-d)*(C(1)-X-Z)-d*(b-Z))+b*b*b-Z*Z*Z))
    out['two']=l
    co=[];th3=[]; wv=1000//g['nv']; wz=1000//g['nz']
    for B in (U,W):
        q=a-b*B; l1=C(33,2)*B; De=a-y1; DK=De*(q+l1*a)-q*b; co.append(DK)
        for i in range(g['nv']):
            for j in range(g['nz']):
                v=lin(1,i*wv,i*wv+wv,3); z=lin(2,j*wz,j*wz+wz,3); Z=z*(y1+v*(b-y1)); X=a-Z-cc*v
                DG=q*Z-De*(l1*(Z+cc*v)+q*v)
                th3.append(C(3)*(X*X*Z*(DK+C(2)*DG)-a*a*b*DG)+q*Z*Z*Z*(C(1)-v)*De)
    out['corner']=co; out['three']=th3
    return out
# ---------- floating point choice of the numbers
def alpha(p):
    F=lambda a:(3*a*a*(1-a)+(1-a)**3)*a**p+(a**3+3*a*(1-a)**2)*(1-a)**p
    lo,hi=.6,.9
    for _ in range(100):
        x=lo+(hi-lo)/3;y=hi-(hi-lo)/3
        if F(x)<F(y): lo=x
        else: hi=y
    return .5*(lo+hi)
def data(r0,r1,a0,a1,f0,f1,n1=1,n2=4,nv=1,nz=1):
    g=dict(r0=r0,r1=r1,a0=a0,a1=a1,f0=f0,f1=f1,n1=n1,n2=n2,nv=nv,nz=nz)
    first=a0==500000
    am=(a0+a1)//2; au=a0 if first else am; ac=round(alpha(1+(r0+r1)/200)*1000)*1000
    up=lambda x,y,r:ceil((x/y)**(r/100)*S+1e-4); dn=lambda x,y,r:floor((x/y)**(r/100)*S-1e-4)
    g.update(am=am,au=au,ac=ac)
    ups=[]
    for r in (r0,r1):
        n=0 if r<=100 else 1; rho=(r-100*n)/100; xm=(S-au)/au
        K=S if first else up(S-au,au,r-100*n)
        f=lambda a:(K/S)*((S-a)/a)**n*(1-rho+rho*((S-a)/a)/xm)
        ups.append((K,)+tuple(S if a==500000 else ceil(f(a)*S+1) for a in (a0,a1)))
    g['K0'],g['u0'],g['u1']=ups[0]; g['K1'],g['v0'],g['v1']=ups[1]
    k1=dn(S-am,am,r1); xm=(S-am)/am; f=lambda a:(k1/S)*(1+r1/100-r1/100*xm*a/(S-a)); g['k1']=k1
    g['w0'],g['w1']=[floor(f(a)*S-1) for a in (a0,a1)]
    for i,(r,u) in enumerate(((r0,ups[0]),(r1,ups[1]))):
        for j in (0,1): g['d%d%d'%(i,j)]=max(floor((S-u[1+j])/(4+r/100)-2),0) if not(first and j==0) else 0
    bc=S-ac
    g['p1'],g['p2']=dn(ac,am,r1),up(ac,am,r1+5); g['q1'],g['q2']=dn(bc,am,r1),up(bc,am,r1+5)
    A=ac/S;Bc=1-A; po=3*A*A*Bc+Bc**3; pe=A**3+3*A*Bc*Bc
    br=lambda r:(po*A*((r1+5-r)*g['p1']-(r1-r)*g['p2'])+pe*Bc*((r1+5-r)*g['q1']-(r1-r)*g['q2']))/5/S
    lam=lambda r,a:br(r)*(1-r/100*(a-am)/am)
    # bilinear lower bound: the exact function is quadratic in theta; subtract the largest deviation
    dev=max(max((1-t)*lam(r0,a)+t*lam(r1,a)-lam(r0+t*(r1-r0),a) for t in np.linspace(0,1,41)) for a in (a0,a1)); dev=max(dev,0)
    for i,r in enumerate((r0,r1)):
        for j,a in enumerate((a0,a1)): g['L%d%d'%(i,j)]=floor((lam(r,a)-dev)*S-100)
    return g
def pows_ok(g):
    S_=S; ok=True
    for r,K in ((g['r0'],g['K0']),(g['r1'],g['K1'])):
        R=r if r<=100 else r-100
        ok&=(S-g['au'])**R*S**100<=K**100*g['au']**R
    ok&=g['k1']**100*g['am']**g['r1']<=(S-g['am'])**g['r1']*S**100
    for X,l,h in ((g['ac'],'p1','p2'),(S-g['ac'],'q1','q2')):
        ok&=g[l]**100*g['am']**g['r1']<=X**g['r1']*S**100 and X**(g['r1']+5)*S**100<=g[h]**100*g['am']**(g['r1']+5)
    return ok
def check(g):
    P=polys(g); return pows_ok(g) and all(bernmin(q)>=0 for l in P.values() for q in l), {k:min(bernmin(q) for q in l) for k,l in P.items()}
CELLS=[(60,77,500,560,50,38,1),(60,77,560,620,16,35,1),(60,77,620,680,20,38,2),(60,77,680,722,16,65,1),
 (77,94,500,560,36,32,1),(77,94,560,620,28,29,2),(77,94,620,680,16,32,2),(77,94,680,722,16,59,2),
 (94,111,500,560,32,29,1),(94,111,560,620,24,23,2),(94,111,620,670,16,26,2),(94,111,670,700,16,47,4),(94,111,700,722,12,65,4),
 (111,128,500,560,28,23,1),(111,128,560,620,16,17,1),(111,128,620,670,16,20,2),(111,128,670,700,16,41,4),(111,128,700,722,12,62,4),
 (128,145,500,560,24,20,1),(128,145,560,620,12,11,1),(128,145,620,670,16,14,2),(128,145,670,700,16,38,4),(128,145,700,712,12,58,4),(128,145,712,722,12,68,4)]
NAMES=['r0','r1','a0','a1','f0','f1','n2','au','am','ac','K0','u0','u1','K1','v0','v1','k1','w0','w1','d00','d01','d10','d11','p1','p2','q1','q2','L00','L01','L10','L11']
def direct_test(g,rng,N=4000):
    """High's inequalities at random points, floating point; returns the smallest slack of one, two, three"""
    e=1e-3; res=[9,9,9]
    for _ in range(N):
        r=(g['r0']+rng.random()*(g['r1']-g['r0']))/100; al=rng.random(); a=(g['a0']+al*(g['a1']-g['a0']))/S; b=1-a;c=2*a-1
        if c<1e-9: continue
        t=(100*r-g['r0'])/(g['r1']-g['r0']); bl=lambda k:((1-t)*((1-al)*g[k+'00']+al*g[k+'01'])+t*((1-al)*g[k+'10']+al*g[k+'11']))/S
        d=bl('d');La=bl('L');B=(b/a)**r; p=1+r; al_=alpha(p); L=(3*al_**2*(1-al_)+(1-al_)**3)*al_**p+(al_**3+3*al_*(1-al_)**2)*(1-al_)**p
        assert d*(3+p)<=1-B+1e-12 and La*a**r<=L+1e-12
        y0=g['f0']/100*b;y1=g['f1']/100*b;m=(a-b*B)/c;l1=.33*B;l2=m*c/(a-y1)
        vee=lambda M,X,Z:3*a*b*M-3*X*Z*(M-(1-d)*(1-X-Z)-d*(b-Z))+b**3-Z**3
        Z=y0+(b-y0)*rng.random()**2; X=a-Z-rng.random()*d*(Z-y0)/(1-d)
        if X>=0: res[0]=min(res[0],La-e-vee(X+Z-d*X,X,Z))
        Z=y1+(b-y1)*rng.random(); lo=(b-Z)*(a-y1)/(b-y1); X=lo+(a-Z-lo)*rng.random()**2; res[1]=min(res[1],La-e-vee(a-d*(a-y0),X,Z))
        v=rng.random()**2; Z=(y1+v*(b-y1))*rng.random(); X=a-Z-c*v; G=l2*Z-l1*(a-X)-m*c*v
        if G>=0: res[2]=min(res[2],X*X*Z*(m*c+l1*a-l2*b+2*G)+m/3*Z**3*(X+Z-b)-a*a*b*G)
    return res
if __name__=="__main__":
    rng=np.random.default_rng(1); G=[]; npol=0
    for (r0,r1,a0,a1,f0,f1,n2) in CELLS:
        g=data(r0,r1,a0*1000,a1*1000,f0,f1,1,n2); ok,ms=check(g); G.append(g); npol+=sum(len(l) for l in polys(g).values())
        print((r0,r1,a0,a1,f0,f1,n2),ok,'one %.5f two %.5f'%(ms['one'],ms['two']),'direct',['%.5f'%x for x in direct_test(g,rng)]); assert ok
    print(len(G),'cells',npol,'polynomials')
    if len(sys.argv)>1:
        rows=[]; 
        for g in G:
            t='⟨'+', '.join(str(g[k]) for k in NAMES)+'⟩'
            if rows and rows[-1][0]==g['r0']: rows[-1][1].append(t)
            else: rows.append((g['r0'],[t]))
        files=[(0,3),(3,5)]
        for k,(lo,hi) in enumerate(files,1):
            o=['import Powers.Band.Check','','/-!','# The certificate for `8/5 ≤ p ≤ 49/20`, part %d of 2'%k,'','24 cells in 5 rows. Made by `gen4/band_gen.py`.','-/','','namespace Powers.Band','']
            for i,(r,l) in list(enumerate(rows))[lo:hi]:
                r1=[g['r1'] for g in G if g['r0']==r][0]
                o+=['/-- The cells with `p - 1` from `%d/100` to `%d/100`. -/'%(r,r1),'def row%d : List Cell :='%i,'  ['+',\n   '.join(l)+']','','theorem row%d_ok : rowOK %d %d row%d = true := by decide +kernel'%(i,r,r1,i),'']
            o+=['end Powers.Band','']
            open(os.path.join(sys.argv[1],'Cert%d.lean'%k),'w').write('\n'.join(o))
