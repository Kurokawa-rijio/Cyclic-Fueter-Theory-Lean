/-
  II.3 の小命題 (c)：相が決まった区間の上での大域の形（`s3_global`・`flat_global` の区間の版）。

  * S³ 相：区間 (p, q) で r″ = −r/ℓ² なら、u = r cos(s/ℓ) − ℓ r′ sin(s/ℓ) と v = r sin(s/ℓ) + ℓ r′ cos(s/ℓ) は
    微分が 0 なので区間で一定（連結な開集合での平均値の定理）。r = u cos(s/ℓ) + v sin(s/ℓ) から
    r(s) = U cos(s/ℓ) + V sin(s/ℓ)（U, V は区間内の一点 s₀ での値で決まる定数）。
  * 平坦相：区間で r″ = 0 なら r′ は一定で、r(s) = r(s₀) + r′(s₀)(s − s₀)。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace CFT.SliceInterval

open Set Real

/-- 補題（定理・軽）：開区間で微分が 0 なら一定。仮定：各点で微分 0 -/
theorem const_on_Ioo (p q : ℝ) (f : ℝ → ℝ) (hf : ∀ s ∈ Ioo p q, HasDerivAt f 0 s) :
    ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, f x = f y := by
  have key : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, x < y → f x = f y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Ioo p q := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hxy
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    have h0 : (f y - f x) / (y - x) = 0 := hc.symm
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 (sub_ne_zero.mpr (ne_of_gt hxy))
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact key x hx y hy h
  · rw [h]
  · exact (key y hy x hx h).symm

/-- II.3 (c1)（定理・中）：S³ 相の区間の版。区間 (p, q) で r′ = r_d、r_d′ = −r/ℓ² なら、区間内の任意の s₀ について
    r(s) = (r(s₀)cos(s₀/ℓ) − ℓ r′(s₀) sin(s₀/ℓ)) cos(s/ℓ) + (r(s₀) sin(s₀/ℓ) + ℓ r′(s₀) cos(s₀/ℓ)) sin(s/ℓ)。
    仮定：ℓ ≠ 0、区間での二つの微分の式 -/
theorem s3_interval (l p q : ℝ) (hl : l ≠ 0) (r rd : ℝ → ℝ)
    (hr : ∀ s ∈ Ioo p q, HasDerivAt r (rd s) s)
    (hrd : ∀ s ∈ Ioo p q, HasDerivAt rd (-(r s / l ^ 2)) s) (s0 : ℝ) (hs0 : s0 ∈ Ioo p q) :
    ∀ s ∈ Ioo p q, r s = (r s0 * cos (s0 / l) - l * rd s0 * sin (s0 / l)) * cos (s / l)
      + (r s0 * sin (s0 / l) + l * rd s0 * cos (s0 / l)) * sin (s / l) := by
  have hc : ∀ s, HasDerivAt (fun x => cos (x / l)) (-sin (s / l) * (1 / l)) s := fun s => by
    have := (Real.hasDerivAt_cos (s / l)).comp s ((hasDerivAt_id' s).div_const l)
    exact this.congr_deriv (by ring1)
  have hs : ∀ s, HasDerivAt (fun x => sin (x / l)) (cos (s / l) * (1 / l)) s := fun s => by
    have := (Real.hasDerivAt_sin (s / l)).comp s ((hasDerivAt_id' s).div_const l)
    exact this.congr_deriv (by ring1)
  let u : ℝ → ℝ := fun s => r s * cos (s / l) - l * rd s * sin (s / l)
  let v : ℝ → ℝ := fun s => r s * sin (s / l) + l * rd s * cos (s / l)
  have hu : ∀ s ∈ Ioo p q, HasDerivAt u 0 s := by
    intro s hsI
    have h := ((hr s hsI).mul (hc s)).sub (((hrd s hsI).const_mul l).mul (hs s))
    refine h.congr_deriv ?_
    first | (field_simp; ring1) | (field_simp; done) | ring1
  have hv : ∀ s ∈ Ioo p q, HasDerivAt v 0 s := by
    intro s hsI
    have h := ((hr s hsI).mul (hs s)).add (((hrd s hsI).const_mul l).mul (hc s))
    refine h.congr_deriv ?_
    first | (field_simp; ring1) | (field_simp; done) | ring1
  intro s hsI
  have hu0 := const_on_Ioo p q u hu s hsI s0 hs0
  have hv0 := const_on_Ioo p q v hv s hsI s0 hs0
  have hrs : r s = u s * cos (s / l) + v s * sin (s / l) := by
    show r s = (r s * cos (s / l) - l * rd s * sin (s / l)) * cos (s / l)
      + (r s * sin (s / l) + l * rd s * cos (s / l)) * sin (s / l)
    have h1 := sin_sq_add_cos_sq (s / l)
    linear_combination (-(r s)) * h1
  (rw [hrs, hu0, hv0]) <;> rfl

/-- II.3 (c2)（定理・軽）：平坦相の区間の版。区間で r′ = r_d、r_d′ = 0 なら r(s) = r(s₀) + r′(s₀)(s − s₀)。
    仮定：区間での二つの微分の式 -/
theorem flat_interval (p q : ℝ) (r rd : ℝ → ℝ) (hr : ∀ s ∈ Ioo p q, HasDerivAt r (rd s) s)
    (hrd : ∀ s ∈ Ioo p q, HasDerivAt rd 0 s) (s0 : ℝ) (hs0 : s0 ∈ Ioo p q) :
    ∀ s ∈ Ioo p q, r s = r s0 + rd s0 * (s - s0) := by
  have hconst := const_on_Ioo p q rd hrd
  let F : ℝ → ℝ := fun s => r s - rd s0 * s
  have hF : ∀ s ∈ Ioo p q, HasDerivAt F 0 s := by
    intro s hsI
    have h := (hr s hsI).sub ((hasDerivAt_id' s).const_mul (rd s0))
    refine h.congr_deriv ?_
    rw [hconst s hsI s0 hs0]
    ring1
  intro s hsI
  have h1 : r s - rd s0 * s = r s0 - rd s0 * s0 := const_on_Ioo p q F hF s hsI s0 hs0
  linarith

end CFT.SliceInterval
