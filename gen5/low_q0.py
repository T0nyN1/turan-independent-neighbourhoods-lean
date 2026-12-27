"""leaf for q in [0,q1]: multipliers affine in theta, degree 2 in theta"""
from low_bern import *
class QLeaf(BLeaf):
    grid=None
    def solve(s,deg=None,fix=False):
        if s.grid is None: BM=s.mats(deg)
        else:
            g=[0.5-0.5*np.cos(np.pi*np.arange(n)/(n-1)) for n in s.grid]; Z=np.array(list(itertools.product(g[0],s.z0+(s.z1-s.z0)*g[1],s.t0+(s.t1-s.t0)*g[2]))); BM=[s.rows(Z,th) for th in (0,1)]
        s.BM=BM; K=len(BM[0][0]); fix=fix or s.q0==0; ny=s.ny; q1=s.q1; n=2*ny+6*NE+1; A=[];B=[]; Y=(0,ny)
        # c(theta)=sum: coefficients b0=c0 y0, 2 b1=c0 y1+c1 y0, b2=c1 y1
        for al in (0,1):
            for j,pr in enumerate((((0,0),),((0,1),(1,0)),((1,1),))):
                M=np.zeros((NE,n))
                for d,v in pr: M[:,Y[v]:Y[v]+ny]+=s.c[d,al]
                M[np.arange(NE),2*ny+(2*j+al)*NE+np.arange(NE)]=-1; A.append(M); B.append(np.zeros(NE))
        for v in (0,1): M=np.zeros((35,n)); M[:,Y[v]:Y[v]+ny]=s.J; A.append(M); B.append(np.zeros(35))
        G=[BM[d][0]-s.T[d]*BM[d][3] for d in (0,1)]; P0,P1=BM[0][1],BM[0][2]
        for j,pr in enumerate((((0,0),),((0,1),(1,0)),((1,1),))):
            M=np.zeros((K,n))
            for d,v in pr: M[:,Y[v]:Y[v]+ny]+=G[d]
            o=2*ny+2*j*NE; M[:,o:o+NE]=P0; M[:,o+NE:o+2*NE]=P1
            qq=(2*s.q0,s.q0+q1,2*q1)[j]/(2 if j!=1 else 1)
            if s.q0>0 or j: M/=q1; M[:,-1]=qq/q1
            A.append(M); B.append(np.full(K,0. if j or s.q0>0 else 1e-11))
        b=[(0,None)]*(n-1)+[(None,.05)]
        if s.q0==0:
            for i in range(4): b[s.im+i]=(0,0)          # mu(0)=0
        b[s.iw]=(1,1); b[ny+s.iw]=(1,1)
        if fix:
            for i in range(ny):
                if i<s.io and s.C[i][1] in('x','cap','sel'): b[i]=(0,0)
            b[s.io]=(1,1); b[s.io+1]=(0,0)
        M=np.zeros((2,n)); M[0,s.im:s.im+4]=1; M[0,ny+s.im:ny+s.im+4]=1; M[1,:s.io]=1; M[1,ny:ny+s.io]=1; A.append(M); B.append(np.array([900.,16200.]))      # size limits of the kernel check
        c=np.zeros(n); c[-1]=-1; A=np.concatenate(A); A[abs(A)<1e-13]=0
        r=linprog(c,A_ub=csr_matrix(A),b_ub=np.concatenate(B),bounds=b,method='highs',options={'time_limit':2.5})
        if r.status==1: r=linprog(c,A_ub=csr_matrix(A),b_ub=np.concatenate(B),bounds=b,method='highs-ipm',options={'time_limit':5.})      # HiGHS simplex may cycle
        if r.status and not fix and s.q0==0: return s.solve(deg,True)
        if r.status: s.msg=r.message; return None
        s.t=-r.fun; s.full=r.x; s.y=r.x[ny:2*ny]; s.y0=r.x[:ny]
        if s.q0==0: s.y0=np.where(abs(s.y0)<1e-7,0,s.y0)
        return s.t
class QLeafC(QLeaf): grid=(3,4,3)
if __name__=='__main__':
    for a,k,caps,bx in [(.6,.8,[],(.3,.35,1.05,1.1)),(.6,.8,[(.85,.02)],(.0,.02,1.05,1.1)),(.57,.85,[],(.5,.52,1.,1.05)),(.57,.82,[(.88,.015)],(.98,1.,1.15,1.2))]:
        for q1 in (.0005,.005,.02):
            for w in (1e-4,1e-3):
                L=QLeaf([(0.,q1),(a,a+w),(bx[0],bx[0]+(bx[1]-bx[0])*w*100 if w<1e-3 else bx[1]),(bx[2],bx[2]+(bx[3]-bx[2])*w*100 if w<1e-3 else bx[3])],k,caps); t=time.time(); v=L.solve(); t=time.time()-t
                X=a-bx[2]*bx[0]*(1-a); Z=bx[0]*(1-a); import el2; el2.OPT.update(G=False,eq=(0,1,2,3)); V=(LD(1+q1)[0]-el2.solve2(1+q1,a,X,Z,[(c[0],c[0]*a+(1-c[0])*c[1]) for c in caps]+[(k,k*X+Z)]))/q1
                print(a,k,caps,bx,'q1',q1,'w',w,'leaf',v,'%.2fs'%t,'point LP at q1 %.4f'%V,getattr(L,'msg',''),flush=True)
