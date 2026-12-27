"""Writes the Horner form of a quintic form in four variables for PowersFive/Low/Check.lean."""
from low_const import F5
IX={e:i for i,e in enumerate(F5)}
def mono(i,j):
    n=('p%d'%i if i>1 else 'u2') if i else ''; m=('q%d'%j if j>1 else 'u3') if j else ''
    return (n,m)
def ev(nat=True):
    A=(lambda x,y:'(Nat.add %s %s)'%(x,y)) if nat else (lambda x,y:'(%s + %s)'%(x,y)); M=(lambda x,y:'(Nat.mul %s %s)'%(x,y)) if nat else (lambda x,y:'(%s * %s)'%(x,y))
    c=lambda e:'(c (nat_lit %d))'%IX[e] if nat else '(c %d)'%IX[e]
    def R(e0,e1):
        n=5-e0-e1; s=None
        for i in range(n+1):
            j=n-i; t=c((e0,e1,i,j)); t=t if n==0 else M(t,'m%d%d'%(i,j)); s=t if s is None else A(s,t)
        return s
    def Q(e0):
        s=R(e0,5-e0)
        for e1 in range(4-e0,-1,-1): s=A(R(e0,e1),M('u1',s))
        return s
    s=Q(5)
    for e0 in range(4,-1,-1): s=A(Q(e0),M('u0',s))
    lets=[]
    for d in range(1,6):
        for i in range(d+1):
            j=d-i; nm='m%d%d'%(i,j)
            if d==1: ex='u2' if i else 'u3'
            else: ex=M('m%d%d'%(i-1,j),'u2') if i else M('m%d%d'%(i,j-1),'u3')
            lets.append((nm,ex))
    return lets,s
if __name__=='__main__':
    lets,s=ev(); print('noncomputable def ev (c : Nat → Nat) (u0 u1 u2 u3 : Nat) (k : Nat → Bool) : Bool :='); print('\n'.join('  force %s fun %s =>'%(e,n) for n,e in lets)); print('  force %s k'%s); print()
    lets,s=ev(False); print('/-- The same form in any semiring. -/\ndef evG {R : Type*} [CommSemiring R] (c : ℕ → R) (u0 u1 u2 u3 : R) : R :='); print('\n'.join('  let %s := %s'%(n,e) for n,e in lets)); print('  '+s)
