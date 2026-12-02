/-
  QG7b 't Hooft 型の YM 場・第1段 (2026-11-22): 調和関数の動径ラプラシアン

  命題帳 QG7b: YM 場を調和関数から作る形 ('t Hooft 型の半分) で書き、
  U_β の族が解になるか。QG7a の ℝ⁴ の絵では g = U²δ、U は調和関数で、
  U_T = (ℓ/2)(1 + 1/r²) (点の源)、U_BR = ℓ/ρ (直線の源)。
  't Hooft アンザッツ A^a_μ = η̄^a_{μν} ∂_ν ln U が (反) 自己双対な
  F を与えるのは U が調和 (ΔU = 0) のときであり、その条件がこの段の内容。

  【点検 2026-11-25】QG7b の問い（U_β の族が EYM の解になるか）の答えは否定的。
  計量 U_β²δ に 't Hooft 型の YM 場（u = U_β）を置くと、F は自己双対で
  エネルギー運動量は 0 だが、計量のトレースのないリッチ曲率は 0 でない。
  半分の 't Hooft 型（u = S_β）でも R_μν = 2ℓ²T_μν は成り立たない
  （トールマン宇宙 U_T² δ ＋ メロンで κ = 2.0000 と校正したうえでの数値）。
  したがって U_β は鞍点ではない。このファイルの数学（調和性・スカラー平坦性・
  自己双対性）はそのまま正しいが、「二つの解をつなぐ橋（鞍点）」としての
  解釈は成り立たない。
  次段 QG7b-2: 恒等式 F - *F = -η̄·(ΔU/U) の形式化
  (sympy で全 48 成分を照合済み。曲率の符号は F^a = dA^a - ε^{abc}A^b∧A^c、
  すなわちエルミート生成子の規約。ρ = 1 + 1/r² での数値確認も済み:
  F - *F = 0)。第3段 QG7b-3: U_β の鎖の和と β → 0 / ∞ の極限
  (Poisson の公式 Σ_k 1/(ρ²+(z-kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))
  を数値で確認済み。β = π/2 で係数が U_BR と一致)。
  定理 18 件。
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open Real

namespace CFT.QG7b

/-- 4次元の動径ラプラシアン Δ₄f(r) = f''(r) + (3/r) f'(r)。
    一階・二階微分の値で与える (f2 = f''、f1 = f')。 -/
noncomputable def qg7bRadLap4 (f2 f1 r : ℝ) : ℝ := f2 + 3 / r * f1

/-- 3次元の動径ラプラシアン Δ₃f(ρ) = f''(ρ) + (2/ρ) f'(ρ)。 -/
noncomputable def qg7bRadLap3 (f2 f1 ρ : ℝ) : ℝ := f2 + 2 / ρ * f1

/-- r⁻² の一階微分は -2 r⁻³ (r ≠ 0) -/
theorem qg7b_deriv_inv_sq {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 := h1.pow 2
  convert h2 using 1
  field_simp
  ring

/-- -2 r⁻³ の一階微分は 6 r⁻⁴ (r ≠ 0)。すなわち r⁻² の二階微分 -/
theorem qg7b_deriv_neg_two_inv_cube {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => -2 * x⁻¹ ^ 3) (6 * r⁻¹ ^ 4) r := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h2 := h1.pow 3
  have h3 := h2.const_mul (-2)
  convert h3 using 1
  field_simp
  ring

/-- 4次元で r⁻² は調和: Δ₄(r⁻²) = 6r⁻⁴ + (3/r)(-2r⁻³) = 0 -/
theorem qg7b_radlap4_inv_sq {r : ℝ} (hr : r ≠ 0) :
    qg7bRadLap4 (6 * r⁻¹ ^ 4) (-2 * r⁻¹ ^ 3) r = 0 := by
  simp only [qg7bRadLap4]
  field_simp
  ring

/-- ρ⁻¹ の一階微分は -ρ⁻² (ρ ≠ 0) -/
theorem qg7b_deriv_inv {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹) (-ρ⁻¹ ^ 2) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ
  convert h1 using 1
  rw [inv_pow]

/-- -ρ⁻² の一階微分は 2ρ⁻³ (ρ ≠ 0)。すなわち ρ⁻¹ の二階微分 -/
theorem qg7b_deriv_neg_inv_sq {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun x : ℝ => -x⁻¹ ^ 2) (2 * ρ⁻¹ ^ 3) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(ρ ^ 2)⁻¹) ρ := hasDerivAt_inv hρ
  have h2 := h1.pow 2
  have h3 := h2.const_mul (-1)
  convert h3 using 1
  field_simp
  ring

/-- 3次元で ρ⁻¹ は調和: Δ₃(ρ⁻¹) = 2ρ⁻³ + (2/ρ)(-ρ⁻²) = 0 -/
theorem qg7b_radlap3_inv {ρ : ℝ} (hρ : ρ ≠ 0) :
    qg7bRadLap3 (2 * ρ⁻¹ ^ 3) (-ρ⁻¹ ^ 2) ρ = 0 := by
  simp only [qg7bRadLap3]
  field_simp
  ring

/-- U_T = (ℓ/2)(1 + r⁻²) の一階微分 -/
theorem qg7b_ut_deriv {l r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (l / 2) * (1 + x⁻¹ ^ 2))
      ((l / 2) * (-2 * r⁻¹ ^ 3)) r :=
  ((qg7b_deriv_inv_sq hr).const_add 1).const_mul (l / 2)

/-- U_T の二階微分 -/
theorem qg7b_ut_deriv2 {l r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (l / 2) * (-2 * x⁻¹ ^ 3))
      ((l / 2) * (6 * r⁻¹ ^ 4)) r :=
  (qg7b_deriv_neg_two_inv_cube hr).const_mul (l / 2)

/-- U_T は 4次元で調和 (原点を除く): Δ₄U_T = 0 -/
theorem qg7b_radlap4_ut {l r : ℝ} (hr : r ≠ 0) :
    qg7bRadLap4 ((l / 2) * (6 * r⁻¹ ^ 4)) ((l / 2) * (-2 * r⁻¹ ^ 3)) r = 0 := by
  simp only [qg7bRadLap4]
  field_simp
  ring

/-- U_BR = ℓρ⁻¹ の一階微分 -/
theorem qg7b_ubr_deriv {l ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun x : ℝ => l * x⁻¹) (l * (-ρ⁻¹ ^ 2)) ρ :=
  (qg7b_deriv_inv hρ).const_mul l

/-- U_BR の二階微分 -/
theorem qg7b_ubr_deriv2 {l ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun x : ℝ => l * (-x⁻¹ ^ 2)) (l * (2 * ρ⁻¹ ^ 3)) ρ :=
  (qg7b_deriv_neg_inv_sq hρ).const_mul l

/-- U_BR は横断 3次元で調和 (直線の源を除く): Δ₃U_BR = 0 -/
theorem qg7b_radlap3_ubr {l ρ : ℝ} (hρ : ρ ≠ 0) :
    qg7bRadLap3 (l * (2 * ρ⁻¹ ^ 3)) (l * (-ρ⁻¹ ^ 2)) ρ = 0 := by
  simp only [qg7bRadLap3]
  field_simp
  ring

/-- 鎖の各項 (r - a)⁻² の一階微分は -2(r - a)⁻³ (r ≠ a) -/
theorem qg7b_deriv_shift_inv_sq {r a : ℝ} (h : r ≠ a) :
    HasDerivAt (fun x : ℝ => (x - a)⁻¹ ^ 2) (-2 * (r - a)⁻¹ ^ 3) r := by
  have hsub : HasDerivAt (fun x : ℝ => x - a) 1 r := (hasDerivAt_id r).sub_const a
  have h1 : HasDerivAt (fun x : ℝ => (x - a)⁻¹) (-1 / (r - a) ^ 2) r :=
    hsub.inv (sub_ne_zero.mpr h)
  have h2 := h1.pow 2
  convert h2 using 1
  field_simp
  ring

/-- 鎖の各項の二階微分は 6(r - a)⁻⁴ -/
theorem qg7b_deriv_shift_neg_two_inv_cube {r a : ℝ} (h : r ≠ a) :
    HasDerivAt (fun x : ℝ => -2 * (x - a)⁻¹ ^ 3) (6 * (r - a)⁻¹ ^ 4) r := by
  have hsub : HasDerivAt (fun x : ℝ => x - a) 1 r := (hasDerivAt_id r).sub_const a
  have h1 : HasDerivAt (fun x : ℝ => (x - a)⁻¹) (-1 / (r - a) ^ 2) r :=
    hsub.inv (sub_ne_zero.mpr h)
  have h2 := h1.pow 3
  have h3 := h2.const_mul (-2)
  convert h3 using 1
  field_simp
  ring

/-- 鎖の各項は 4次元で調和 (自分の中心を除く) -/
theorem qg7b_radlap4_shift_inv_sq {r a : ℝ} (h : r ≠ a) :
    qg7bRadLap4 (6 * (r - a)⁻¹ ^ 4) (-2 * (r - a)⁻¹ ^ 3) (r - a) = 0 := by
  have h' : r - a ≠ 0 := sub_ne_zero.mpr h
  simp only [qg7bRadLap4]
  field_simp
  ring

/-- 有限の鎖の和の一階微分は各項の微分の和 -/
theorem qg7b_chain_sum_deriv {ι : Type*} (s : Finset ι) (a : ι → ℝ) {r : ℝ}
    (h : ∀ k ∈ s, r ≠ a k) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ s, (x - a k)⁻¹ ^ 2)
      (∑ k ∈ s, -2 * (r - a k)⁻¹ ^ 3) r :=
  HasDerivAt.sum (fun k hk => qg7b_deriv_shift_inv_sq (h k hk))

/-- 有限の鎖の和の二階微分は各項の二階微分の和 -/
theorem qg7b_chain_sum_deriv2 {ι : Type*} (s : Finset ι) (a : ι → ℝ) {r : ℝ}
    (h : ∀ k ∈ s, r ≠ a k) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ s, -2 * (x - a k)⁻¹ ^ 3)
      (∑ k ∈ s, 6 * (r - a k)⁻¹ ^ 4) r :=
  HasDerivAt.sum (fun k hk => qg7b_deriv_shift_neg_two_inv_cube (h k hk))

/-- 有限の鎖の和は調和: 各項の動径ラプラシアンが 0 なので、その和も 0。
    すなわち有限部分和は ℝ⁴ から中心を除いたところで調和。 -/
theorem qg7b_radlap4_chain_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {r : ℝ}
    (h : ∀ k ∈ s, r ≠ a k) :
    ∑ k ∈ s, (6 * (r - a k)⁻¹ ^ 4
      + 3 / (r - a k) * (-2 * (r - a k)⁻¹ ^ 3)) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact qg7b_radlap4_shift_inv_sq (h k hk)

end CFT.QG7b
