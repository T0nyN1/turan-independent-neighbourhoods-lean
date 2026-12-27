"""Writes PowersFive/Low/Band/Outer.lean: ordinary leaves for ze >= 1/16 in the band (uses gen5/low_cell.py)."""
import sys, os
HR=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HR]
from low_cell import *
B=[(10,30,662,667,570),(10,30,666,680,560),(30,61,662,667,570),(30,61,666,683,560)]
o='''import PowersFive.Low.Cell

/-!
# The leaves for `ze ≥ 1/16` in the band

Four trees: `q ∈ [.01, .03)` and `[.03, .061)`, slope `57/100` for `a ∈ [.662, .667)` and slope `14/25` for `a ∈ [.666, .68)` or `[.666, .683)`. Written by `gen5/band_outer.py`.
-/

set_option maxRecDepth 100000

namespace PowersFive.Low.Band.Outer

/-- A tree for `ze ≥ 1/16` with one slope gives certificates of type S with the slack `sig`. -/
theorem leaf {E : Env} {t : Tr} {g : Tg} {q0 q1 a0 a1 t1 : ℕ} (h0 : E.kc = 0) (h1 : E.d1 = 1000) (h2 : E.d0 = 0) (hu : E.u = true) (hk : 500 ≤ E.k) (ht1 : 2048000 ≤ t1 * E.k)
    (ha0 : 662 ≤ a0) (ha1 : a1 ≤ 1000) (hg : tgB q0 q1 g = true) (h : t.ok E g.T0 g.T1 q0 q1 a0 a1 64 1024 2048 t1 = true) {p a ze th : ℝ} (i0 : (q0 : ℝ) ≤ 1000 * (p - 1))
    (i1 : 1000 * (p - 1) < q1) (i2 : (a0 : ℝ) ≤ 1000 * a) (i3 : 1000 * a < a1) (hz : 1 / 16 ≤ ze) (hz1 : ze ≤ 1) (ht : 1 ≤ th) (htk : th * (E.k / 1000) ≤ 1)
    (X0 : 0 ≤ a - th * (ze * (1 - a))) :
    PowersFive.Dual.CertS 1024 sig p a (E.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have k0 : (500 : ℝ) ≤ E.k := by exact_mod_cast hk
  have b0 : (662 : ℝ) ≤ a0 := by exact_mod_cast ha0
  have b1 : (a1 : ℝ) ≤ 1000 := by exact_mod_cast ha1
  have c1 : (2048000 : ℝ) ≤ t1 * E.k := by exact_mod_cast ht1
  have a0' : 662 / 1000 ≤ a := by linarith
  have a1' : 0 ≤ 1 - a := by linarith
  have hz0 : 0 ≤ ze * (1 - a) := mul_nonneg (by linarith) a1'
  have hz2 : ze * (1 - a) ≤ 1 - a := mul_le_of_le_one_left a1' hz1
  have hX : 0 ≤ th * (ze * (1 - a)) := mul_nonneg (by linarith) hz0
  have t2 : 2048 * th ≤ t1 := by
    have e1 : th * E.k ≤ 1000 := by linarith
    by_contra hh
    have := mul_lt_mul_of_pos_right (not_le.1 hh) (show (0 : ℝ) < E.k by linarith)
    linarith
  have := t.ok_cert (H := []) h (tok hg) (p := p) (a := a) (ze := ze) (th := th) (X := a - th * (ze * (1 - a))) (Z := ze * (1 - a))
    ⟨i0, i1, i2, i3, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, t2, by linarith, hz1, ht, htk, rfl, rfl, X0, by rw [h2]; push_cast; linarith,
      by rw [h0, h1]; push_cast; linarith⟩
    (fun τ _ c hc => by
      have u2 := hc.le 2
      have u3 := hc.le 3
      simp only [PowersFive.Dual.atoms, Matrix.cons_val] at u2 u3
      rw [h0, h1]; push_cast; linarith)
  simpa [Env.sl, hu] using this

'''
for n,(q0,q1,a0,a1,k) in enumerate(B):
    E=(k,0,1000,0,True); tg=target(q0,q1); t1=cd(2048000,k); G=Grow(E,tmax=100); b=(q0,q1,a0,a1,64,1024,2048,t1); t=G.grow(b,tg); assert full(t); print(b,'leaves',G.n,'least LP value %.4f'%min(G.val or [0]),flush=True)
    o+='def g%d : Tg := %s\n\ntheorem g%d_ok : tgB %d %d g%d = true := by decide +kernel\n\n'%(n,tgl(tg),n,q0,q1,n)
    o+='def e%d : Env := %s\n\ndef t%d : Tr := %s\n\ntheorem t%d_ok : t%d.ok e%d g%d.T0 g%d.T1 %s = true := by decide +kernel\n\n'%(n,envl(E),n,lean(t),n,n,n,n,n,' '.join(map(str,b)))
open(os.path.join(HR,'..','PowersFive','Low','Band','Outer.lean'),'w').write(o+'end PowersFive.Low.Band.Outer\n')
