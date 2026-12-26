/-
  面積で規格化した最低固有値は、相似の拡大で変わらない（VII.4 の道具、`Lam_scale`）。
  半軸を 1/c 倍（m → cm）にすると、μ は c 倍、面積は c^{−(N−1)} 倍になる。
-/
import CFT.Quantum.EllipsoidLamExpand
import Mathlib.Data.Real.Pointwise

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

open scoped Pointwise

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m : Fin N → ℝ}

/-- m を c 倍したもの -/
def cm (c : ℝ) (m : Fin N → ℝ) : Fin N → ℝ := fun j => c * m j

omit [Nontrivial (Eu N)] in
theorem cm_pos {c : ℝ} (hc : 0 < c) (hm : ∀ j, 0 < m j) (j : Fin N) : 0 < cm c m j := mul_pos hc (hm j)

omit [Nontrivial (Eu N)] in
theorem aF_cm (c : ℝ) (m : Fin N → ℝ) (x : Eu N) : aF (cm c m) x = c ^ 2 * aF m x := by
  unfold aF cm
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [Nontrivial (Eu N)] in
theorem wF_cm {c : ℝ} (hc : 0 < c) (m : Fin N → ℝ) (x : Eu N) : wF (cm c m) x = c * wF m x := by
  unfold wF
  rw [aF_cm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

omit [Nontrivial (Eu N)] in
theorem hF_cm {c : ℝ} (hc : 0 < c) (m : Fin N → ℝ) (x : Eu N) : hF (cm c m) x = c ^ 2 * hF m x := by
  have h1 : cF (cm c m) x = c ^ 4 * cF m x := by
    unfold cF cm
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, cm c m j ^ 2 = c ^ 2 * ∑ j, m j ^ 2 := by
    unfold cm
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold hF
  have k : c ^ 4 * (c ^ 2)⁻¹ = c ^ 2 := by
    rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), mul_one]
  rw [h1, h2, aF_cm, mul_inv]
  linear_combination -(cF m x * (aF m x)⁻¹) * k

theorem Kt_cm {c : ℝ} (hc : 0 < c) (hm : ∀ j, 0 < m j) (f : SV N S) : Kt γ (cm c m) (cm_pos hc hm) f = c • Kt γ m hm f := by
  have h1 : rs γ (fun k j => cm c m k * cm c m j / 2) f = (c ^ 2) • rs γ (fun k j => m k * m j / 2) f := by
    rw [rs_apply, rs_apply, smul_neg, smul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold cm
    rw [smul_smul]
    congr 1
    ring
  refine ext' fun w => ?_
  have p := wF_pos hm (sph_ne w)
  have hc' := hc.ne'
  rw [smul_at, Kt_apply, Kt_apply, mulF_at, mulF_at, wF_cm hc]
  show _ • (KW γ _ _ _ f).at' w = _ • _ • (KW γ _ _ _ f).at' w
  rw [KW_apply, KW_apply, h1, add_at, add_at, smul_at, smul_at, smul_at, mulF_at, mulF_at, hF_cm hc, smul_add, smul_add, smul_add]
  simp only [smul_smul]
  congr 1 <;> · congr 1; field_simp; ring

theorem Bt_cm {c : ℝ} (hc : 0 < c) (hm : ∀ j, 0 < m j) (f g : SV N S) : Bt (cm c m) (cm_pos hc hm) f g = c * Bt m hm f g := by
  rw [Bt_apply, Bt_apply, ← real_inner_smul_left]
  congr 1
  refine ext' fun w => ?_
  rw [smul_at, mulF_at, mulF_at, wF_cm hc, smul_smul]

/-- 定理（中）：最低固有値は c 倍 -/
theorem mu_cm {c : ℝ} (hc : 0 < c) (hm : ∀ j, 0 < m j) : mu (S := S) γ (cm c m) (cm_pos hc hm) = c * mu (S := S) γ m hm := by
  have h : RQ (S := S) γ (cm c m) (cm_pos hc hm) = c ^ 2 • RQ (S := S) γ m hm := by
    ext r
    rw [Set.mem_smul_set]
    have e : ∀ φ : SV N S, Bt (cm c m) (cm_pos hc hm) (Kt γ (cm c m) (cm_pos hc hm) φ) (Kt γ (cm c m) (cm_pos hc hm) φ) / Bt (cm c m) (cm_pos hc hm) φ φ
        = c ^ 2 * (Bt m hm (Kt γ m hm φ) (Kt γ m hm φ) / Bt m hm φ φ) := fun φ => by
      have hc' := hc.ne'
      rw [Kt_cm hc hm, Bt_cm hc hm, Bt_cm hc hm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc']
      ring
    constructor
    · rintro ⟨φ, h0, rfl⟩
      exact ⟨_, ⟨φ, h0, rfl⟩, (e φ).symm⟩
    · rintro ⟨_, ⟨φ, h0, rfl⟩, rfl⟩
      exact ⟨φ, h0, (e φ).symm⟩
  unfold mu
  rw [h, Real.sInf_smul_of_nonneg (sq_nonneg c), smul_eq_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem area_cm {c : ℝ} (hc : 0 < c) (m : Fin N → ℝ) : area (cm c m) = (c ^ N)⁻¹ * c * area m := by
  have h1 : ∏ j, cm c m j = c ^ N * ∏ j, m j := by
    unfold cm
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∫ w, wF (cm c m) (w : Eu N) ∂sg N = c * ∫ w, wF m (w : Eu N) ∂sg N := by
    rw [← MeasureTheory.integral_mul_left]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => wF_cm hc m w)
  unfold area
  rw [h1, h2, mul_inv]
  ring

/-- 定理（中・主）：規格化した最低固有値は、相似の拡大で変わらない -/
theorem Lam_cm (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (hm : ∀ j, 0 < m j) : Lam (S := S) γ (cm c m) (cm_pos hc hm) = Lam (S := S) γ m hm := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hn : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hA : 0 ≤ area m :=
    mul_nonneg (inv_nonneg.mpr (prod_nonneg fun j _ => (hm j).le)) (MeasureTheory.integral_nonneg fun w => Real.sqrt_nonneg _)
  have h1 : (c ^ (n + 2))⁻¹ * c = c⁻¹ ^ (n + 1) := by
    rw [inv_pow, pow_succ c (n + 1), mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  unfold Lam
  rw [area_cm hc, mu_cm hc hm, h1, hn, Real.mul_rpow (by positivity) hA, Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero n)]
  have hc' := hc.ne'
  field_simp
  ring

end CFT.EllipsoidSphere
