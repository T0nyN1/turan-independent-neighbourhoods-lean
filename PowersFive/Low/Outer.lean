import PowersFive.Low.Cell

/-!
# The two leaves for `ze ≥ 1/16` next to the corner (`gen5/low_cell.py`)
-/

set_option maxRecDepth 100000

namespace PowersFive.Low.Outer

def tg : Tg := ⟨0x1a11, 0x2710, 5, 0x3fdee544, 0x3fa617ed, 0xffff30e3a9f6, 0x10000cf1cfd9a, 0xfffdcc8bd6b2, 0x1000233790182, 0x9fffb32cb, 0x9ee238c25⟩

theorem tg_ok : tgB 0 11 tg = true := by decide +kernel

def e0 : Env := ⟨560, 0, 1000, 0, true⟩

def t0 : Tr := .lf (let r : Rw := .cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0x12584a38 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0xfb04ee9 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0x4c1f77 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0x2685e169 0 0x1ed17c14 0 0 0 (.cons 0 0 0x2685e13a 0 0 0x1ed17c14 0 0 (.cons 0x2685e150 0 0 0x1ed17c14 0 0 0 0 (.cons 0x8cc2c5 0 0x2b9f8761 0 0x1ed17c14 0 0 0 (.cons 0x95adba6 0 0x1aae1ed0 0 0 0x1ed17c14 0 0 (.cons 0 0 0x2ae95ed5 0 0x1ed17c14 0 0 0 (.cons 0x12019735 0 0x220f97e9 0 0 0x1ed17c14 0 0 (.cons 0x30bf47cf 0 0x452c3ec 0 0 0x1ed17c14 0 0 (.cons 0 0 0x2d4b5e0f 0 0 0x3da2f828 0 0 (.cons 0 0 0x732d3aee 0x3da2f828 0 0 0 0 (.cons 0x746e3dff 0 0 0x3da2f828 0 0 0 0 (.cons 0x433fa3a9 0 0x3ea82d31 0x3da2f828 0 0 0 0 (.cons 0 0 0xc1172ca8 0 0x5c74743c 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0x1ed17c14 0 0 0 0 (.cons 0 0 0 0x3da2f828 0 0 0 0 (.cons 0 0 0 0x5c74743c 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0x1ed17c14 0 0 0 0 (.cons 0 0 0 0x3da2f828 0 0 0 0 (.cons 0 0 0 0x5c74743c 0 0 0 0 (.cons 0 0 0 0x7b45f050 0 0 0 0 (.nil))))))))))))))))))))))))))))))))))); ⟨r, r, 0, 0, 0x1ed17c14, 0x1ed17c14, 0, 0, 0, 0, 0, 0, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, ⟨0x40003469, 0x40692b18, 0x40003344, 0x406acd8c⟩, ⟨0x40000000, 0x3f3e3440, 0x40000000, 0x3f3b0631⟩, ⟨0x4000886f, 0x3ff0d44d, 0x40008aac, 0x3fed9f86⟩, ⟨0x40000000, 0x3fa5d658, 0x40000000, 0x3fa2a313⟩, ⟨0x40003f7a, 0x40595144, 0x400041bb, 0x4056173d⟩, ⟨0x40000000, 0x3f32b6e1, 0x40000000, 0x3f2f8966⟩, ⟨0x40009086, 0x3fe53ea9, 0x400092c3, 0x3fe20a78⟩, ⟨0x40000003, 0x40333999, 0x40000003, 0x4032f95e⟩, ⟨0x40000002, 0x3f3e3447, 0x40000002, 0x3f3b0633⟩, ⟨0x40000002, 0x3fb58efa, 0x40000002, 0x3fb72e03⟩, ⟨0x40000002, 0x3fb58efa, 0x40000002, 0x3fb72e03⟩, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, 0x230, 0, 0x3e8, 0x10, 0x10, 0x10, 0x10, 0, 0, 0, 0, ⟨0x9fffb32cb, 0x9ee238c25, 0x9fffb32cb, 0x9ee238c25⟩, ⟨0x31ffe7fdf7, 0x31c2a86674, 0x31ffe7fdf7, 0x31c2a86674⟩, 0x295, 0x29b, 0x40, 0x400, 0x800, 0xe4a, 1, 1⟩) ⟨0, 0xb, 0x40000000, 0x3fb65e7b, 0x40000000, 0x3f3c9d38, 0x40000000, 0x3fa43cb5, 0x40000000, 0x3f312023, ⟨0x40000000, 0x3fb58ef8, 0x40000000, 0x3fb72dff⟩, 0x40000000, 0x3fb65e7b, ⟨1, 1, 1, 1⟩, 1, 1, 1, 1, 0, 0⟩

theorem t0_ok : t0.ok e0 tg.T0 tg.T1 0 11 661 667 64 1024 2048 3658 = true := by decide +kernel

def e1 : Env := ⟨540, 0, 1000, 0, true⟩

def t1 : Tr := .lf (let r : Rw := .cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0x129a4646 0 0 0 0 0 (.cons 0x723bfc 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0x189231f 0 0 0 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0x4a77376c 0 0x1e292129 0 0 0 (.cons 0x19419599 0 0 0 0 0x1e292129 0 0 (.cons 0 0 0x32254970 0x1e292129 0 0 0 0 (.cons 0xd61826e 0 0x177bb13f 0 0x1e292129 0 0 0 (.cons 0xc0b5b7 0 0x26481157 0 0 0x1e292129 0 0 (.cons 0 0 0x2ca40b94 0 0x1e292129 0 0 0 (.cons 0 0 0x3165b7f2 0 0 0x1e292129 0 0 (.cons 0x3094d0bc 0 0x2c59506 0 0 0x1e292129 0 0 (.cons 0 0 0x460dd64 0 0 0x3c524253 0 0 (.cons 0 0 0x7b5bb9c7 0x3c524253 0 0 0 0 (.cons 0x7b8f47f7 0 0 0x3c524253 0 0 0 0 (.cons 0x45293a23 0 0x3965fc59 0x3c524253 0 0 0 0 (.cons 0x43daaac4 0 0x999c3499 0 0x5a7b637d 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0x1e292129 0 0 0 0 (.cons 0 0 0 0x3c524253 0 0 0 0 (.cons 0 0 0 0x5a7b637d 0 0 0 0 (.cons 0 0 0 0 0 0 0 0 (.cons 0 0 0 0x1e292129 0 0 0 0 (.cons 0 0 0 0x3c524253 0 0 0 0 (.cons 0 0 0 0x5a7b637d 0 0 0 0 (.cons 0 0 0 0x78a484a7 0 0 0 0 (.nil))))))))))))))))))))))))))))))))))); ⟨r, r, 0, 0, 0x1e292129, 0x1e292129, 0, 0, 0, 0, 0, 0, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, ⟨0x40003374, 0x406a89c1, 0x40003103, 0x406e0911⟩, ⟨0x40000000, 0x3f3b95d5, 0x40000000, 0x3f3484c6⟩, ⟨0x40008a47, 0x3fee305a, 0x40008f41, 0x3fe7105e⟩, ⟨0x40000000, 0x3fa9b28b, 0x40000000, 0x3fa2952e⟩, ⟨0x40003cc2, 0x405d359e, 0x400041c5, 0x4056093a⟩, ⟨0x40000000, 0x3f3018ef, 0x40000000, 0x3f29092a⟩, ⟨0x4000925e, 0x3fe29b30, 0x40009756, 0x3fdb7c81⟩, ⟨0x40000002, 0x40330b90, 0x40000003, 0x40327811⟩, ⟨0x40000002, 0x3f3b9614, 0x40000002, 0x3f3484c8⟩, ⟨0x40000002, 0x3fb6eac4, 0x40000002, 0x3fba62c9⟩, ⟨0x40000002, 0x3fb6eac4, 0x40000002, 0x3fba62c9⟩, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, 0x21c, 0, 0x3e8, 0x10, 0x10, 0x10, 0x10, 0, 0, 0, 0, ⟨0x9fffb32cb, 0x9ee238c25, 0x9fffb32cb, 0x9ee238c25⟩, ⟨0x31ffe7fdf7, 0x31c2a86674, 0x31ffe7fdf7, 0x31c2a86674⟩, 0x29a, 0x2a7, 0x40, 0x400, 0x800, 0xed1, 1, 1⟩) ⟨0, 0xb, 0x40000000, 0x3fb8a6c0, 0x40000000, 0x3f380d4d, 0x40000000, 0x3fa623dc, 0x40000000, 0x3f2c910c, ⟨0x40000000, 0x3fb6eac2, 0x40000000, 0x3fba62bf⟩, 0x40000000, 0x3fb8a6c0, ⟨1, 1, 1, 1⟩, 1, 1, 1, 1, 0, 0⟩

theorem t1_ok : t1.ok e1 tg.T0 tg.T1 0 11 666 679 64 1024 2048 3793 = true := by decide +kernel

/-- Certificates with a uniform slack for `ze ≥ 1/16`; `p = 1` is included. -/
theorem outer {p a k ze th X Z : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ 101 / 100)
    (hk : 661 / 1000 ≤ a ∧ a ≤ 2 / 3 ∧ k = 14 / 25 ∨ 2 / 3 ≤ a ∧ a ≤ 678 / 1000 ∧ k = 27 / 50) (hz : 1 / 16 ≤ ze) (hz1 : ze ≤ 1) (ht : 1 ≤ th) (htk : th * k ≤ 1)
    (eZ : Z = ze * (1 - a)) (eX : X = a - th * Z) : PowersFive.Dual.CertS 1024 sig p a k X Z [] := by
  have hT := tok tg_ok
  have cap : ∀ τ ∈ PowersFive.Dual.tys, ∀ c : Fin 4 → ℝ, ∀ k' : ℝ, 0 ≤ a → PowersFive.Dual.Point a k' X Z [] τ c → c 2 + c 3 ≤ 1 := fun τ _ c k' ha hc => by
    have u2 := hc.le 2
    have u3 := hc.le 3
    simp only [PowersFive.Dual.atoms, Matrix.cons_val] at u2 u3
    linarith
  have hZ1 : ∀ {l : ℝ}, 0 ≤ l → l ≤ a → a ≤ 1 → ze * (1 - a) ≤ 1 - l := fun hl h h' => by
    have := mul_le_mul_of_nonneg_right hz1 (sub_nonneg.2 h'); linarith
  rcases hk with ⟨a1, a2, ek⟩ | ⟨a1, a2, ek⟩
  · have e : k = (e0.k : ℕ) / 1000 := by rw [ek]; norm_num [e0]
    have hz' := hZ1 (l := 661 / 1000) (by norm_num) a1 (by linarith)
    have t1 : th ≤ 25 / 14 := by rw [ek] at htk; linarith
    have hz0 : 0 ≤ ze * (1 - a) := mul_nonneg (by linarith) (by linarith)
    have X0 : 0 ≤ X := by
      have := mul_le_mul t1 hz' hz0 (by norm_num)
      rw [eX, eZ]; linarith
    have hX : X ≤ a := by rw [eX, eZ]; have := mul_nonneg (show 0 ≤ th by linarith) hz0; linarith
    have := t0.ok_cert (H := []) t0_ok hT (p := p) (a := a) (ze := ze) (th := th) (X := X) (Z := Z)
      ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by linarith, hz1, ht, by rw [← e]; exact htk, eZ, eX, X0, by simp only [e0]; push_cast; linarith, by simp only [e0]; rw [eZ]; push_cast; linarith⟩
      (fun τ hτ c hc => by have := cap τ hτ c _ (by linarith) hc; simp only [e0]; push_cast; linarith)
    rw [← e] at this
    simpa [Env.sl, e0] using this
  · have e : k = (e1.k : ℕ) / 1000 := by rw [ek]; norm_num [e1]
    have hz' := hZ1 (l := 2 / 3) (by norm_num) a1 (by linarith)
    have t2 : th ≤ 50 / 27 := by rw [ek] at htk; linarith
    have hz0 : 0 ≤ ze * (1 - a) := mul_nonneg (by linarith) (by linarith)
    have X0 : 0 ≤ X := by
      have := mul_le_mul t2 hz' hz0 (by norm_num)
      rw [eX, eZ]; linarith
    have hX : X ≤ a := by rw [eX, eZ]; have := mul_nonneg (show 0 ≤ th by linarith) hz0; linarith
    have := t1.ok_cert (H := []) t1_ok hT (p := p) (a := a) (ze := ze) (th := th) (X := X) (Z := Z)
      ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith,
        by push_cast; linarith, by linarith, hz1, ht, by rw [← e]; exact htk, eZ, eX, X0, by simp only [e1]; push_cast; linarith, by simp only [e1]; rw [eZ]; push_cast; linarith⟩
      (fun τ hτ c hc => by have := cap τ hτ c _ (by linarith) hc; simp only [e1]; push_cast; linarith)
    rw [← e] at this
    simpa [Env.sl, e1] using this

/-- `PowersFive.Low.Corner.OuterCorner`, written out. -/
theorem outer_corner : ∀ P₀ : ℝ, 1 < P₀ → ∃ K σ : ℝ, 0 < σ ∧ ∀ p a k ze th X Z : ℝ, P₀ ≤ p → p ≤ 101 / 100 →
    (661 / 1000 ≤ a ∧ a ≤ 2 / 3 ∧ k = 14 / 25 ∨ 2 / 3 ≤ a ∧ a ≤ 678 / 1000 ∧ k = 27 / 50) →
    1 / 16 ≤ ze → ze ≤ 1 → 1 ≤ th → th * k ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → PowersFive.Dual.CertS K σ p a k X Z [] :=
  fun _ h => ⟨1024, sig, sig_pos, fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => outer (h.le.trans h1) h2 h3 h4 h5 h6 h7 h8 h9⟩

end PowersFive.Low.Outer
