/-
  楕円体の面積と、その 2 次の展開（VII.4 の道具）。

  面積 V(m) = (Πm_j)⁻¹∫w dσ（`area`）。規格化した最低固有値 Λ(m) = V^{1/(N−1)}μ（`Lam`）は、相似の拡大で変わらない。
  定理（`area_expand`）：V = V₀(1 + v₂t²) + O(t³)、v₂ = T(N + 1)/(N(N + 2))、T = Σb_j²（Σb_j = 0）
-/
import CFT.Quantum.EllipsoidMuExpand
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- 楕円体 Σm_j²y_j² = 1 の面積（定義。y = M⁻¹x での面積要素は (Πm_j)⁻¹|Mx|dσ） -/
noncomputable def area (m : Fin N → ℝ) : ℝ := (∏ j, m j)⁻¹ * ∫ w, wF m (w : Eu N) ∂sg N

/-- 面積で規格化した最低固有値 Λ = V^{1/(N−1)}μ（定義） -/
noncomputable def Lam (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : ℝ := area m ^ (((N : ℝ) - 1)⁻¹) * mu (S := S) γ m hm

/-- 2 次の係数 κ（定義） -/
noncomputable def kap (N : ℕ) (T : ℝ) : ℝ := lam2 N T + T * (N + 1) / (2 * N * (N + 2))

theorem prod_mt (hb : ∑ j, b j = 0) (t : ℝ) : ∏ j, mt b t j = 1 := by
  unfold mt
  rw [← Real.exp_sum, ← mul_sum, sum_neg_distrib, hb, neg_zero, mul_zero, Real.exp_zero]

/-- 補題（中）：面積の展開 V = V₀(1 + v₂t²) + O(t³)、v₂ = T(N + 1)/(N(N + 2)) -/
theorem area_expand (hb : ∑ j, b j = 0) (hN : N ≠ 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ →
    |area (mt b t) - vol0 N * (1 + (∑ j, b j ^ 2) * (N + 1) / (N * (N + 2)) * t ^ 2)| ≤ C * |t| ^ 3 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have s2 : Sm (fun x : Eu N => pF b x - qF b x ^ 2 / 2) := ((pF_sm b).add ((Sm.const (-1 / 2 : ℝ)).mul ((qF_sm b).mul (qF_sm b)))).congr fun x _ => by ring
  have s1 : Sm (fun x : Eu N => -qF b x) := ((Sm.const (-1 : ℝ)).mul (qF_sm b)).congr fun x _ => by ring
  obtain ⟨C, τ, hτ, -, hC⟩ := ((ex_w b).integral (sg N) (fun t => (wF_sm (mt_pos b t)).int) (Sm.const (1 : ℝ)).int s1.int s2.int).err
  refine ⟨|C|, τ, abs_nonneg _, hτ, fun t ht => ?_⟩
  have h := hC t ht ()
  have p1 := int_p (N := N) b
  have q1 : ∫ w, pF b w ∂sg N = (∑ j, b j ^ 2) * vol0 N / N := by rw [eq_div_iff hN0, mul_comm]; exact p1
  have q2 : ∫ w, qF b w * qF b w ∂sg N = 2 * ((∑ j, b j ^ 2) * vol0 N / N) / (N + 2) := by rw [eq_div_iff hN2, mul_comm, int_qq hb, q1]
  have e1 : ∫ w, -qF b (w : Eu N) ∂sg N = 0 := by rw [MeasureTheory.integral_neg, int_q hb, neg_zero]
  have e2 : ∫ w, (pF b (w : Eu N) - qF b w ^ 2 / 2) ∂sg N = (∑ j, b j ^ 2) * vol0 N / N - 1 / 2 * (2 * ((∑ j, b j ^ 2) * vol0 N / N) / (N + 2)) := by
    have q4 : 2 * ((∑ j, b j ^ 2) * vol0 N / N) / (N + 2) = ∫ w, qF b (w : Eu N) * qF b w ∂sg N := q2.symm
    rw [q4, ← q1, ← MeasureTheory.integral_mul_left, ← MeasureTheory.integral_sub (pF_sm b).int ((Sm.const (1 / 2 : ℝ)).mul ((qF_sm b).mul (qF_sm b))).int]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
  have e3 : ∫ _w : sphere (0 : Eu N) 1, (1 : ℝ) ∂sg N = vol0 N := rfl
  rw [e1, e2, e3] at h
  have e4 : area (mt b t) = ∫ w, wF (mt b t) (w : Eu N) ∂sg N := by unfold area; rw [prod_mt hb, inv_one, one_mul]
  have e5 : vol0 N * (1 + (∑ j, b j ^ 2) * (N + 1) / (N * (N + 2)) * t ^ 2)
      = vol0 N + t * 0 + t ^ 2 * ((∑ j, b j ^ 2) * vol0 N / N - 1 / 2 * (2 * ((∑ j, b j ^ 2) * vol0 N / N) / (N + 2))) := by
    field_simp
    ring
  rw [e4, e5]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end CFT.EllipsoidSphere
