# Proposition 5.3(ii), second program: (c) p = k/6 for k = 9..28, and the uniform statement for k >= 29;
# (d) the limits in the proof of Theorem 5.1 and in the remark on the constant.   Interval arithmetic (mpmath.iv, 120 bits).
import sys
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from lib import *
t = Fr(31, 10)
print('--- k = 9..28, p = k/6 (the paper needs k >= 13)')
for k in range(9, 29):
    p = Fr(k, 6)
    lam, nb = lam_upper(k, p)
    ve, re_ = kr_value(k, p, [Fr(1, 4)]*4)
    y = [1-3*t/k, t/k, t/k, t/k]
    vt, rt = kr_value(k, p, y) if 3*t < k else (mp.mpf(0), -1)   # t=3.1 needs k>9.3
    used = ve if k <= 10 else vt
    assert used > lam, k
    print(f'k={k:2d} lambda<= {float(lam):.6f}  equal4 (r={re_}): {float(ve):.6f}  t=3.1 (r={rt}): {float(vt):.6f}  margin (equal parts for k <= 10, else t=3.1) {float(used-lam):+.6f}')
print('--- uniform statement, u = 1/k in [0,1/29]')
def phi(x):   # enclosure of -log(1-x)/x at a point x>=0 (Fraction); phi(0)=1; phi increasing on [0,1)
    if x == 0: return iv.mpf(1)
    X = to_iv(x); return -iv.log(1-X)/X
def Epow(c, u1, u2):   # enclosure of (1-c u)^(1/u-1)=exp(-c(1-u)phi(cu)) for u in [u1,u2]
    lo = iv.exp(-c_iv(c)*to_iv(1-u1)*phi(c*u2)); hi = iv.exp(-c_iv(c)*to_iv(1-u2)*phi(c*u1))
    return LO(lo), HI(hi)
def c_iv(c): return to_iv(c)
N = 4000; U = Fr(1, 29); worst = None
for i in range(N):
    u1, u2 = U*i/N, U*(i+1)/N
    e1 = Epow(t, u1, u2); e2 = Epow(2*t, u1, u2); e3 = Epow(3*t, u1, u2)
    # P(big part missed) = (3tu)^(1/u-1), increasing in u, 0 at u=0
    big = HI(to_iv(3*t*u2)**(to_iv(1/u2-1)))
    pi_lo = 1-3*iv.mpf(e1[1])+3*iv.mpf(e2[0])-iv.mpf(e3[1])-iv.mpf(big)
    last = iv.exp(-to_iv(t/6)*phi(t*u2))          # (1-tu)^(1/(6u)) = exp(-(t/6)phi(tu)), decreasing in u
    v = LO(iv.mpf(3)/4*iv.mpf(LO(pi_lo))*iv.mpf(LO(last)))
    if worst is None or v < worst[0]: worst = (v, i)
print('lower bound of the right side of (KRlow) on [0,1/29]: ', mp.nstr(worst[0], 10), ' (box', worst[1], 'of', N, ')')
# upper bound: G(k,s)=1/2(1-(1-2s/k)^k)e^{-s/6}+(s/k)^{k/6}, 0<=s<=k/2.  For fixed s<=14.5 both terms are nonincreasing
# in k>=29 (checked by hand: (1-2s/k)^k increases, (k/6)log(s/k) has derivative (log(s/k)-1)/6<0).  So sup over k>=29 = k=29.
# For s>=14.5: G <= e^{-14.5/6}/2 + 2^{-29/6}.
tail = HI(iv.exp(-iv.mpf(145)/60)/2+iv.mpf(2)**(-iv.mpf(29)/6))
M = 0; K = 29; n = 3000
for i in range(n):
    s1, s2 = Fr(145, 10)*i/n, Fr(145, 10)*(i+1)/n
    g = (1-(1-2*to_iv(s2)/K)**K)/2*iv.exp(-to_iv(s1)/6)+ipow(to_iv(s2/K), Fr(K, 6))
    M = max(M, HI(g))
print('upper bound of (k-1)! lambda_{k,k/6} for all k>=29:', mp.nstr(max(M, tail), 10), '  (tail s>=14.5:', mp.nstr(tail, 6), ')')
print('uniform margin >=', mp.nstr(worst[0]-max(M, tail), 6))
print('--- (d) limits')
c1 = iv.mpf(3)/4*(1-3*iv.exp(-to_iv(t)))*iv.exp(-to_iv(t)/6); print('3/4(1-3e^-t)e^(-t/6) in', c1, ' >0.3869:', LO(c1) > mp.mpf('0.3869'))
V6 = iv.mpf(6)/13*iv.mpf(13)**(-iv.mpf(1)/12); print('6/13*13^(-1/12) in', V6, ' <0.3728:', HI(V6) < mp.mpf('0.3728'))
c5 = iv.mpf(4)/5*(1-iv.exp(-3))**4*iv.exp(-iv.mpf(3)/5); print('4/5(1-e^-3)^4 e^(-3/5) in', c5, ' >0.3579:', LO(c5) > mp.mpf('0.3579'))
V5 = iv.mpf(5)/11*iv.mpf(11)**(-iv.mpf(1)/10); print('5/11*11^(-1/10) in', V5, ' <0.3577:', HI(V5) < mp.mpf('0.3577'))
# max_s 1/2(1-e^{-2s})e^{-s/c}: grid check of the closed forms (non-rigorous sanity)
import mpmath
for c, V in ((6, V6), (5, V5)):
    g = max(0.5*(1-mpmath.e**(-2*s))*mpmath.e**(-s/c) for s in mpmath.linspace(0, 20, 200001)); print(' grid max c=%d:' % c, mpmath.nstr(g, 10))
# k/5: exact lower bound of the h=5 construction and B&B upper bound of lambda for some large k
print('--- k/5 for some finite k (h=5, four small parts 3/k, exact inclusion-exclusion over full sets only)')
for k in (200, 500, 1000, 2000, 5000):
    y = Fr(3, k)
    full = sum((-1)**i*__import__('math').comb(4, i)*(1-i*y)**(k-1) for i in range(5))-(4*y)**(k-1)
    low = LO(iv.mpf(4)/5*to_iv(full)*ipow(to_iv(1-y), Fr(k, 5)))
    # upper bound as in the proof: max_s 1/2(1-(1-2s/k)^k)e^{-s/5}+(s/k)^{k/5}
    M = 0; n = 2000; S = 20
    for i in range(n):
        s1, s2 = Fr(S*i, n), Fr(S*(i+1), n)
        g = (1-(1-2*to_iv(s2)/k)**k)/2*iv.exp(-to_iv(s1)/5)+ipow(to_iv(s2/k), Fr(k, 5))
        M = max(M, HI(g))
    M = max(M, HI(iv.exp(-iv.mpf(S)/5)/2+iv.mpf(2)**(-iv.mpf(k)/5)))
    print(f' k={k}: construction >= {mp.nstr(low,8)}  lambda <= {mp.nstr(M,8)}  diff {mp.nstr(low-M,3)}')
