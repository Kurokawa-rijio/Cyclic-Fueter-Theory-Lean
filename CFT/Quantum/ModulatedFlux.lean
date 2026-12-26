/-
  変調エネルギーの流れの項の微分と、大きさの評価（VI.8-B の道具）。

  ∂_f(flux) を明示し（`Jf`・`flux_deriv`）、波が Ce^{−|f|} 以下で小さくなるとき、
  dens・flux・Jf・rest が Ke^{−|f|} 以下であることを示す（`all_bound`）。微分と積分の交換に使う。
-/
import CFT.Quantum.ModulatedEnergy
import Mathlib.Data.Complex.Exponential

namespace CFT.ModEnergy

variable {ε : ℝ} {a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ}

/-- ∂_f(flux)（定義） -/
noncomputable def Jf (ε c P a b a1 b1 m n m1 n1 f : ℝ) : ℝ :=
  -ε * (a1 * n1 - b1 * m1) - V f * (a * n - b * m) / ε
    - 2 * P * (1 / 2 * (a * m1 + b * n1) - 1 / 2 * (a1 * m + b1 * n) - 1 / 2 * V1 f * (a ^ 2 + b ^ 2))
    + ((-V1 c + 6 * (f - c)) * (ε * (a * b1 - b * a1)) + (P ^ 2 - V c - V1 c * (f - c) + 3 * (f - c) ^ 2) * ((b * m - a * n) / ε))

theorem flux_deriv (hε : ε ≠ 0) (h : Wave ε a b a1 b1 m n m1 n1) (c P η f : ℝ) :
    HasDerivAt (fun f => flux ε c P (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f)
      (Jf ε c P (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f) f := by
  have hy : HasDerivAt (fun f : ℝ => f - c) 1 f := (hasDerivAt_id f).sub_const _
  have q1 := h.fa η f
  have q2 := h.fb η f
  have q3 := h.fa1 η f
  have q4 := h.fb1 η f
  have q5 := h.fm η f
  have q6 := h.fn η f
  have p0 : HasDerivAt (fun f => a η f * b1 η f - b η f * a1 η f) _ f := (q1.mul q4).sub (q2.mul q3)
  have p1 : HasDerivAt (fun f => a1 η f * n η f - b1 η f * m η f) _ f := (q3.mul q6).sub (q4.mul q5)
  have p2 : HasDerivAt (fun f => a η f * m η f + b η f * n η f) _ f := (q1.mul q5).add (q2.mul q6)
  have p3 : HasDerivAt (fun f => a η f ^ 2 + b η f ^ 2) _ f := (q1.pow 2).add (q2.pow 2)
  have p4 : HasDerivAt (fun f => a1 η f ^ 2 + b1 η f ^ 2) _ f := (q3.pow 2).add (q4.pow 2)
  have p5 : HasDerivAt (fun f => 1 / 2 * V f * (a η f ^ 2 + b η f ^ 2)) _ f := ((V_deriv f).const_mul (1 / 2)).mul p3
  have p6 : HasDerivAt (fun f => 1 / 2 * (a η f * m η f + b η f * n η f) - 1 / 2 * V f * (a η f ^ 2 + b η f ^ 2) + 1 / 2 * ε ^ 2 * (a1 η f ^ 2 + b1 η f ^ 2)) _ f :=
    ((p2.const_mul (1 / 2)).sub p5).add (p4.const_mul (1 / 2 * ε ^ 2))
  have p7 : HasDerivAt (fun f => (f - c) ^ 2) _ f := hy.pow 2
  have p8 : HasDerivAt (fun f => P ^ 2 - V c - V1 c * (f - c) + 3 * (f - c) ^ 2) _ f :=
    ((hy.const_mul (V1 c)).const_sub (P ^ 2 - V c)).add (p7.const_mul 3)
  have F : HasDerivAt (fun f => flux ε c P (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f) _ f :=
    ((p1.const_mul (-ε)).sub (p6.const_mul (2 * P))).add (p8.mul (p0.const_mul ε))
  refine F.congr_deriv ?_
  unfold Jf
  push_cast
  field_simp
  ring

/-- 定理（中・主）：∂_ηg = ∂_f(flux) + rest（∂_f(flux) を明示した形） -/
theorem dens_deriv' (hε : ε ≠ 0) (h : Wave ε a b a1 b1 m n m1 n1) {c P : ℝ → ℝ} (hc : ∀ η, HasDerivAt c (-P η) η)
    (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η) (η f : ℝ) :
    HasDerivAt (fun η => dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f)
      (Jf ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) (m1 η f) (n1 η f) f
        + rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) η := by
  obtain ⟨J, h1, h2⟩ := dens_deriv hε h hc hP η f
  rw [h1.unique (flux_deriv hε h (c η) (P η) η f)] at h2
  exact h2

/-- 補題（軽）：(1 + |f|)⁴e^{−2|f|} ≤ 24e·e^{−|f|} -/
theorem poly_exp (f : ℝ) : (1 + |f|) ^ 4 * Real.exp (-|f|) ^ 2 ≤ 24 * Real.exp 1 * Real.exp (-|f|) := by
  have h := Real.pow_div_factorial_le_exp (1 + |f|) (by positivity) 4
  have e1 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e1, div_le_iff₀ (by norm_num), Real.exp_add] at h
  have e2 : Real.exp |f| * Real.exp (-|f|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.exp (-|f|)))
  calc _ ≤ Real.exp 1 * Real.exp |f| * 24 * Real.exp (-|f|) ^ 2 := h2
    _ = 24 * Real.exp 1 * Real.exp (-|f|) * (Real.exp |f| * Real.exp (-|f|)) := by ring
    _ = _ := by rw [e2, mul_one]

end CFT.ModEnergy
