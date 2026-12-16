/-
  F2-1.1a / F2-2.2b の共通基盤：
  MvPolynomial (Fin 4) ℚ 上のラプラシアン Δ = Σᵢ ∂ᵢ² の定義と具体的な計算。

  - Δ の積公式 Δ(fg) = fΔg + 2Σᵢ ∂ᵢf ∂ᵢg + gΔf（F2-1.1a の一般形の土台）
  - Δ(r²q) = r²Δq + 4Σᵢ xᵢ∂ᵢq + 8q（F2-1.1b-a の恒等式の形。q が d 次斉次なら
    Σᵢ xᵢ∂ᵢq = d q なので Δ(r²q) = r²Δq + 4(d+2)q。葉の c_m = 4(m−2)+2N
    は N = 4 で 4m で、q ∈ P_{m−2}（d = m−2）と置けば 4((m−2)+2) = 4m と一致する）
  - k = 2 の調和ベクトル h = x₀² − x₁² の調和性 Δh = 0 と Casimir = −8h
    （F2-2.2b の k = 2 の場合。p₂ = (x₀+ix₁)² の実部）
  - H₂ の基底 9 個すべてで Δ = 0 かつ Casimir = −8 であることは sympy で厳密照合済み
    （スクリプト 検証記録）。
    本モジュールはそのうち h = x₀² − x₁² と x₀x₁ を Lean 化する。

  F2-1.1（一般の全射性・次元公式）と F2-2.3（一般の k への Lean 化）は引き続き OPEN。
  残る段は MvPolynomial 上の斉次性（Euler の定理）と後退鎖の Lean 化である。
-/
import Mathlib
import CFT.Quantum.F3VectorSpectrum

namespace CFT.F2Laplacian

open MvPolynomial
open CFT.F3Spec

/-- ラプラシアン Δ = Σᵢ ∂ᵢ²（ℝ⁴ 上の多項式の上） -/
noncomputable def lap : P4 →ₗ[ℚ] P4 :=
  ∑ i : Fin 4, (pderiv (R := ℚ) i : P4 →ₗ[ℚ] P4) ∘ₗ (pderiv (R := ℚ) i : P4 →ₗ[ℚ] P4)

/-- 【F2L-1】lap の適用形 -/
theorem lap_apply (f : P4) : lap f = ∑ i : Fin 4, pderiv i (pderiv i f) := by
  simp [lap, Derivation.coeFn_coe]

/-- 【F2L-2】∂ᵢ(xⱼ²) の計算 -/
theorem pderiv_X_sq_self (i : Fin 4) : pderiv i (X i ^ 2 : P4) = 2 * X i := by
  rw [pderiv_pow]
  simp

/-- 【F2L-2b】定数 2 の偏微分は 0（`pderiv j (2 * X j)` の計算に要る） -/
theorem pderiv_two (i : Fin 4) : pderiv i (2 : P4) = 0 :=
  (pderiv i).map_algebraMap 2

/-- 【F2L-3】∂ᵢ(xⱼ²) = 0（i ≠ j） -/
theorem pderiv_X_sq_of_ne {i j : Fin 4} (h : i ≠ j) :
    pderiv i (X j ^ 2 : P4) = 0 := by
  rw [pderiv_pow, pderiv_X_of_ne (Ne.symm h)]
  simp

/-- 【F2L-4】Δ(xⱼ) = 0 -/
theorem lap_X (j : Fin 4) : lap (X j : P4) = 0 := by
  rw [lap_apply, Fin.sum_univ_four]
  fin_cases j <;> simp

/-- 【F2L-5a】∂ᵢ²(xⱼ²) の点ごとの値 -/
theorem pderiv_pderiv_X_sq (i j : Fin 4) :
    pderiv i (pderiv i (X j ^ 2 : P4)) = if i = j then (2 : P4) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, pderiv_X_sq_self]
    rw [Derivation.leibniz, pderiv_X_self, pderiv_two]
    simp
  · rw [if_neg hij, pderiv_X_sq_of_ne hij, map_zero]

/-- 【F2L-5】Δ(xⱼ²) = 2 -/
theorem lap_X_sq (j : Fin 4) : lap (X j ^ 2 : P4) = 2 := by
  rw [lap_apply]
  rw [show (∑ i : Fin 4, pderiv i (pderiv i (X j ^ 2 : P4)))
      = ∑ i : Fin 4, (if i = j then (2 : P4) else 0) from
    Finset.sum_congr rfl fun i _ => pderiv_pderiv_X_sq i j]
  rw [Finset.sum_ite_eq']
  simp

/-- 【F2L-6】Δ(xᵢxⱼ) = 0（i ≠ j） -/
theorem lap_X_mul_X {i j : Fin 4} (h : i ≠ j) : lap (X i * X j : P4) = 0 := by
  rw [lap_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k = i
  · subst hki
    simp [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (Ne.symm h)]
  · by_cases hkj : k = j
    · subst hkj
      simp [pderiv_mul, pderiv_X_self, pderiv_X_of_ne h]
    · simp [pderiv_mul, pderiv_X_of_ne (Ne.symm hki), pderiv_X_of_ne (Ne.symm hkj)]

/-- 【F2L-7】∂ᵢ(r²) = 2xᵢ -/
theorem pderiv_rsq (i : Fin 4) : pderiv i rsq = 2 * X i := by
  fin_cases i <;> simp [rsq, pderiv_X_sq_self, pderiv_X_sq_of_ne]

/-- 【F2L-8】Δ(r²) = 8（N = 4） -/
theorem lap_rsq : lap rsq = 8 := by
  show lap (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : P4) = 8
  simp only [map_add, lap_X_sq]
  norm_num

/-- 【F2L-9】Δ の積公式：Δ(fg) = fΔg + 2Σᵢ ∂ᵢf ∂ᵢg + gΔf -/
theorem lap_mul (f g : P4) :
    lap (f * g) = f * lap g + 2 * (∑ i : Fin 4, pderiv i f * pderiv i g)
      + g * lap f := by
  rw [lap_apply (f * g), lap_apply f, lap_apply g, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul, map_add]
  ring

/-- 【F2L-10】Δ(r²q) = r²Δq + 4Σᵢ xᵢ∂ᵢq + 8q（F2-1.1b-a の恒等式の形） -/
theorem lap_rsq_mul (q : P4) :
    lap (rsq * q) = rsq * lap q + 4 * (∑ i : Fin 4, X i * pderiv i q) + 8 * q := by
  rw [lap_mul, lap_rsq]
  have hsum : (∑ i : Fin 4, pderiv i rsq * pderiv i q)
      = 2 * ∑ i : Fin 4, X i * pderiv i q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_rsq]
    ring
  rw [hsum]
  ring

/-- 【F2L-11】h = x₀² − x₁² は調和（k = 2） -/
theorem lap_harm_k2 : lap (X 0 ^ 2 - X 1 ^ 2 : P4) = 0 := by
  rw [map_sub, lap_X_sq, lap_X_sq, sub_self]

/-- 【F2L-12】x₀x₁ は調和（k = 2） -/
theorem lap_harm_k2' : lap (X 0 * X 1 : P4) = 0 :=
  lap_X_mul_X (by decide)

/-- 【F2L-12b】任意の微分で定数 2 は 0（Casimir の計算で現れる `D 2` の項を消す） -/
theorem deriv_two (D : Derivation ℚ P4 P4) : D (2 : P4) = 0 :=
  D.map_algebraMap 2

/-- 【F2L-13】k = 2 の Casimir：Σ D_a² h = −8h（h = x₀² − x₁²） -/
theorem casimir_harm_k2 :
    D1 (D1 (X 0 ^ 2 - X 1 ^ 2 : P4)) + D2 (D2 (X 0 ^ 2 - X 1 ^ 2 : P4))
      + D3 (D3 (X 0 ^ 2 - X 1 ^ 2 : P4)) = -8 * (X 0 ^ 2 - X 1 ^ 2 : P4) := by
  simp [D1, D2, D3, V1, V2, V3, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, mkDerivation_X, nsmul_eq_mul, smul_eq_mul,
    deriv_two]
  ring

end CFT.F2Laplacian
