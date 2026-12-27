"""leafx with Bernstein coefficients in place of collocation: slack polynomial for theta in {0,1}, degree (DA,DZ,DT) in (alpha,ze,th) on the box"""
from low_leafx import *
import low_leafx as leafx
DEG=[6,5,5]
def tr(n):
    x=np.linspace(0,1,n+1); V=np.array([[comb(n,i)*t**i*(1-t)**(n-i) for i in range(n+1)] for t in x]); return x,np.linalg.inv(V)
class BLeaf(Leaf):
    def mats(s,deg=None):
        deg=deg or DEG; T=[tr(n) for n in deg]
        Z=np.array(list(itertools.product(T[0][0],s.z0+(s.z1-s.z0)*T[1][0],s.t0+(s.t1-s.t0)*T[2][0])))
        W=lambda M:np.einsum('ai,bj,ck,ijkn->abcn',T[0][1],T[1][1],T[2][1],M.reshape([n+1 for n in deg]+[-1]),optimize=True).reshape(M.shape)
        return [tuple(W(M) for M in s.rows(Z,th)) for th in (0,1)]
    def solve(s,deg=None,mode='hi'):
        BM=s.mats(deg); s.BM=BM; K=len(BM[0][0]); ny=s.ny; n=ny+4*NE+1; qm=(s.q0+s.q1)/2; A=[];B=[]
        for th in (0,1):
            for al in (0,1):
                M=np.zeros((NE,n)); M[:,:ny]=s.c[th,al]; o=ny+(2*th+al)*NE; M[np.arange(NE),o+np.arange(NE)]=-1; A.append(M); B.append(np.zeros(NE))
        M=np.zeros((35,n)); M[:,:ny]=s.J; A.append(M); B.append(np.zeros(35))
        for th in (0,1):
            R,P0,P1,nr=BM[th]; M=np.zeros((K,n)); M[:,:ny]=(R-s.T[th]*nr)/qm; o=ny+2*th*NE; M[:,o:o+NE]=P0/qm; M[:,o+NE:o+2*NE]=P1/qm; M[:,-1]=1; A.append(M); B.append(np.zeros(K))
        eq=np.zeros((1,n)); eq[0,:ny]=s.rows(np.array([[.5,(s.z0+s.z1)/2,(s.t0+s.t1)/2]]),0)[3][0]
        c=np.zeros(n); c[-1]=-1; A=np.concatenate(A); A[abs(A)<1e-13]=0
        r=linprog(c,A_ub=csr_matrix(A),b_ub=np.concatenate(B),A_eq=csr_matrix(eq),b_eq=[1.],bounds=[(0,None)]*(n-1)+[(None,.05)],method='highs')
        if r.status: return None
        s.t=-r.fun; s.y=r.x[:ny]; s.full=r.x; return s.t
if __name__=='__main__':
    import json,gx
    if sys.argv[1]=='t':
        rng=np.random.default_rng(0)
        for rec in json.load(open('f_26.json'))[1:6:2]:
            ch=rec['chain']
            for st in (0,1):
                LV,bad,n,t=gx.grow([rec['cell'][:2],rec['cell'][2:],(0.,1.),(1.,1/ch[st][1])],ch[st][1],[(c[1],c[2]) for c in ch[:st]],ch[st][2],rng)
                for bx,v,m,y in LV[:6]:
                    L=BLeaf(bx,ch[st][1],[(c[1],c[2]) for c in ch[:st]]); t=time.time(); b=L.solve(); t=time.time()-t; b2=L.solve([8,7,7]); print(np.round(bx,3).tolist(),'colloc %.4f random %.4f bernstein %.4f (%.2fs) elevated %.4f'%(v,m,b,t,b2),flush=True)
    else:
        gx.Leaf=BLeaf; rng=np.random.default_rng(0)
        for rec in json.load(open(sys.argv[1])):
            q0,q1,a0,a1=rec['cell']; ch=rec['chain']; o=[]
            for st in range(len(ch)):
                k=ch[st][1]; caps=[(c[1],c[2]) for c in ch[:st]]; LV,bad,n,t=gx.grow([(q0,q1),(a0,a1),(0.,1.),(1.,1/k)],k,caps,ch[st][2],rng); o.append('%d(%s, %.0fs)'%(len(LV),'ok' if not bad else bad[:2],t))
            print(rec['cell'],[(c[0],c[2]) for c in ch],o,flush=True)
