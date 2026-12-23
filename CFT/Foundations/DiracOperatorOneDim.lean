import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
  1 次元 Dirac 作用素の構成。

  超ポテンシャル `W : ℝ → ℝ` に対し、相方となる一階作用素
  `D⁺ = d/dx + W` と `D⁻ = -d/dx + W` を定義し、次を証明する。

  * 部分積分による随伴関係。区間 `[a, b]` 上で
    `∫ (D⁺u) v = ∫ u (D⁻v) + (u b * v b - u a * v a)` であり、
    境界で消える関数に対しては境界項が落ちる。`D⁻` についても同様。
  * 二乗の因数分解。`D⁻D⁺u = -u'' + (W² - W')u`、
    `D⁺D⁻u = -u'' + (W² + W')u`。微分の存在は仮定として明示する。
  * エネルギー恒等式 `∫ (D⁺u)² = ∫ u (D⁻D⁺u) + 境界項` と、
    境界項が消える場合の非負性。
  * ゼロモードの明示形と一意性。`W` が連続なら `D⁺u = 0` の解は
    `u(x) = u(a) exp(-∫ₐˣ W)` に限られ、`D⁻u = 0` の解は
    `u(x) = u(a) exp(∫ₐˣ W)` に限られる。積分因子による証明であり、
    各核は定数 `c` で一意にパラメータ付けされる。
  * グレーディングとの反交換と、次数付き作用素の二乗が相方
    Schrödinger 作用素の対角形になること。

  `L²` 空間上の閉作用素としての随伴、自己随伴性、スペクトルや
  指数の解析的な定義はここでは扱わない。ここで証明するのは
  微分可能な関数に対する点ごと・区間上の恒等式と、常微分方程式
  としてのゼロモードの分類である。
-/

open MeasureTheory intervalIntegral Topology

namespace CFT.DiracOneDim

/-- 超ポテンシャル `W` に対する一階作用素 `D⁺ = d/dx + W`。 -/
noncomputable def diracPlus (W u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => deriv u x + W x * u x

/-- 超ポテンシャル `W` に対する相方作用素 `D⁻ = -d/dx + W`。
    形式随伴の形であり、部分積分で `D⁺` と対になる。 -/
noncomputable def diracMinus (W u : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -deriv u x + W x * u x

/-- `D⁻D⁺` のポテンシャル `W² - W'`。 -/
noncomputable def partnerPotentialPlus (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x ^ 2 - deriv W x

/-- `D⁺D⁻` のポテンシャル `W² + W'`。 -/
noncomputable def partnerPotentialMinus (W : ℝ → ℝ) : ℝ → ℝ :=
  fun x => W x ^ 2 + deriv W x

/-- 超ポテンシャルの原始関数 `Φ(x) = ∫ₐˣ W`。 -/
noncomputable def superpotentialPrimitive (W : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t in a..x, W t

/-- `D⁺` のゼロモードの候補 `c * exp(-∫ₐˣ W)`。 -/
noncomputable def zeroModePlus (W : ℝ → ℝ) (a c : ℝ) : ℝ → ℝ :=
  fun x => c * Real.exp (-superpotentialPrimitive W a x)

/-- `D⁻` のゼロモードの候補 `c * exp(∫ₐˣ W)`。 -/
noncomputable def zeroModeMinus (W : ℝ → ℝ) (a c : ℝ) : ℝ → ℝ :=
  fun x => c * Real.exp (superpotentialPrimitive W a x)

/-- 次数付け作用素 `Γ(u, v) = (u, -v)`。 -/
def grading (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (p.1, fun x => -p.2 x)

/-- 次数付き Dirac 作用素 `D(u, v) = (D⁻v, D⁺u)`。
    行列形では `[[0, D⁻], [D⁺, 0]]` である。 -/
noncomputable def gradedDirac (W : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (diracMinus W p.2, diracPlus W p.1)

section Basic

/-- 微分が関数 `u₁` で与えられれば、`D⁺u` は `u₁ + W u` と書ける。 -/
theorem diracPlus_eq_of_hasDerivAt {W u u₁ : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x) :
    diracPlus W u = fun x => u₁ x + W x * u x := by
  funext x
  simp only [diracPlus, (hu x).deriv]

/-- 微分が関数 `u₁` で与えられれば、`D⁻u` は `-u₁ + W u` と書ける。 -/
theorem diracMinus_eq_of_hasDerivAt {W u u₁ : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x) :
    diracMinus W u = fun x => -u₁ x + W x * u x := by
  funext x
  simp only [diracMinus, (hu x).deriv]

/-- `D⁺` は定数倍と可換である。 -/
theorem diracPlus_const_mul (W : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    diracPlus W (fun x => c * u x) = fun x => c * diracPlus W u x := by
  funext x
  simp only [diracPlus, deriv_const_mul_field]
  ring

/-- `D⁻` は定数倍と可換である。 -/
theorem diracMinus_const_mul (W : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    diracMinus W (fun x => c * u x) = fun x => c * diracMinus W u x := by
  funext x
  simp only [diracMinus, deriv_const_mul_field]
  ring

/-- `D⁺` は符号反転と可換である。 -/
theorem diracPlus_neg (W u : ℝ → ℝ) :
    diracPlus W (fun x => -u x) = fun x => -diracPlus W u x := by
  funext x
  simp only [diracPlus, deriv.neg]
  ring

/-- `D⁻` は符号反転と可換である。 -/
theorem diracMinus_neg (W u : ℝ → ℝ) :
    diracMinus W (fun x => -u x) = fun x => -diracMinus W u x := by
  funext x
  simp only [diracMinus, deriv.neg]
  ring

end Basic

section Adjoint

/-- 部分積分による随伴関係:
    `∫ₐᵇ (D⁺u) v = ∫ₐᵇ u (D⁻v) + (u b * v b - u a * v a)`。
    `u, v` の微分が関数 `u₁, v₁` で与えられ、現れる積がすべて
    区間可積分であることを仮定する。 -/
theorem integral_diracPlus_mul {W u v u₁ v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hv : ∀ x, HasDerivAt v (v₁ x) x)
    (hu₁ : IntervalIntegrable u₁ volume a b)
    (hv₁ : IntervalIntegrable v₁ volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * v x) volume a b)
    (h₂ : IntervalIntegrable (fun x => u x * v₁ x) volume a b)
    (hW : IntervalIntegrable (fun x => W x * u x * v x) volume a b) :
    ∫ x in a..b, diracPlus W u x * v x
      = (∫ x in a..b, u x * diracMinus W v x) + (u b * v b - u a * v a) := by
  have hIBP := integral_deriv_mul_eq_sub (u := u) (v := v) (u' := u₁) (v' := v₁)
    (fun x _ => hu x) (fun x _ => hv x) hu₁ hv₁
  rw [integral_add h₁ h₂] at hIBP
  have e₁ : (fun x => diracPlus W u x * v x)
      = fun x => u₁ x * v x + W x * u x * v x := by
    funext x
    simp only [diracPlus, (hu x).deriv]
    ring
  have e₂ : (fun x => u x * diracMinus W v x)
      = fun x => -(u x * v₁ x) + W x * u x * v x := by
    funext x
    simp only [diracMinus, (hv x).deriv]
    ring
  rw [e₁, e₂, integral_add h₁ hW, integral_add (by simpa using h₂.neg) hW, intervalIntegral.integral_neg]
  linarith

/-- 部分積分による随伴関係の相方:
    `∫ₐᵇ (D⁻u) v = ∫ₐᵇ u (D⁺v) - (u b * v b - u a * v a)`。 -/
theorem integral_diracMinus_mul {W u v u₁ v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hv : ∀ x, HasDerivAt v (v₁ x) x)
    (hu₁ : IntervalIntegrable u₁ volume a b)
    (hv₁ : IntervalIntegrable v₁ volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * v x) volume a b)
    (h₂ : IntervalIntegrable (fun x => u x * v₁ x) volume a b)
    (hW : IntervalIntegrable (fun x => W x * u x * v x) volume a b) :
    ∫ x in a..b, diracMinus W u x * v x
      = (∫ x in a..b, u x * diracPlus W v x) - (u b * v b - u a * v a) := by
  have hIBP := integral_deriv_mul_eq_sub (u := u) (v := v) (u' := u₁) (v' := v₁)
    (fun x _ => hu x) (fun x _ => hv x) hu₁ hv₁
  rw [integral_add h₁ h₂] at hIBP
  have e₁ : (fun x => diracMinus W u x * v x)
      = fun x => -(u₁ x * v x) + W x * u x * v x := by
    funext x
    simp only [diracMinus, (hu x).deriv]
    ring
  have e₂ : (fun x => u x * diracPlus W v x)
      = fun x => u x * v₁ x + W x * u x * v x := by
    funext x
    simp only [diracPlus, (hv x).deriv]
    ring
  rw [e₁, e₂, integral_add (by simpa using h₁.neg) hW, integral_add h₂ hW, intervalIntegral.integral_neg]
  linarith

/-- 境界の各端で `u` か `v` の少なくとも一方が消えれば、
    随伴関係の境界項は落ちる。台が区間の内部にある場合を含む。 -/
theorem integral_diracPlus_mul_of_boundary_zero {W u v u₁ v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hv : ∀ x, HasDerivAt v (v₁ x) x)
    (hu₁ : IntervalIntegrable u₁ volume a b)
    (hv₁ : IntervalIntegrable v₁ volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * v x) volume a b)
    (h₂ : IntervalIntegrable (fun x => u x * v₁ x) volume a b)
    (hW : IntervalIntegrable (fun x => W x * u x * v x) volume a b)
    (ha : u a = 0 ∨ v a = 0) (hb : u b = 0 ∨ v b = 0) :
    ∫ x in a..b, diracPlus W u x * v x
      = ∫ x in a..b, u x * diracMinus W v x := by
  rw [integral_diracPlus_mul hu hv hu₁ hv₁ h₁ h₂ hW]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- 境界の各端で `u` か `v` の少なくとも一方が消えれば、
    相方の随伴関係でも境界項は落ちる。 -/
theorem integral_diracMinus_mul_of_boundary_zero {W u v u₁ v₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hv : ∀ x, HasDerivAt v (v₁ x) x)
    (hu₁ : IntervalIntegrable u₁ volume a b)
    (hv₁ : IntervalIntegrable v₁ volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * v x) volume a b)
    (h₂ : IntervalIntegrable (fun x => u x * v₁ x) volume a b)
    (hW : IntervalIntegrable (fun x => W x * u x * v x) volume a b)
    (ha : u a = 0 ∨ v a = 0) (hb : u b = 0 ∨ v b = 0) :
    ∫ x in a..b, diracMinus W u x * v x
      = ∫ x in a..b, u x * diracPlus W v x := by
  rw [integral_diracMinus_mul hu hv hu₁ hv₁ h₁ h₂ hW]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- エネルギー恒等式:
    `∫ₐᵇ (D⁺u)² = ∫ₐᵇ u (D⁻D⁺u) + (u b * D⁺u b - u a * D⁺u a)`。
    `w₁` は `D⁺u` の微分 `u₂ + W₁ u + W u₁` である。 -/
theorem integral_diracPlus_mul_self {W u u₁ u₂ W₁ : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, HasDerivAt u₁ (u₂ x) x)
    (hW : ∀ x, HasDerivAt W (W₁ x) x)
    (hu₁int : IntervalIntegrable u₁ volume a b)
    (hw₁int : IntervalIntegrable
      (fun x => u₂ x + (W₁ x * u x + W x * u₁ x)) volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * diracPlus W u x) volume a b)
    (h₂ : IntervalIntegrable
      (fun x => u x * (u₂ x + (W₁ x * u x + W x * u₁ x))) volume a b)
    (hWint : IntervalIntegrable (fun x => W x * u x * diracPlus W u x) volume a b) :
    ∫ x in a..b, diracPlus W u x * diracPlus W u x
      = (∫ x in a..b, u x * diracMinus W (diracPlus W u) x)
        + (u b * diracPlus W u b - u a * diracPlus W u a) := by
  have hw : ∀ x, HasDerivAt (diracPlus W u)
      (u₂ x + (W₁ x * u x + W x * u₁ x)) x := by
    intro x
    rw [diracPlus_eq_of_hasDerivAt hu]
    exact (hu₁ x).add ((hW x).mul (hu x))
  exact integral_diracPlus_mul hu hw hu₁int hw₁int h₁ h₂ hWint

/-- 境界で `u` が消えれば `∫ₐᵇ u (D⁻D⁺u) = ∫ₐᵇ (D⁺u)² ≥ 0`
    （ただし `a ≤ b`）。相方 Schrödinger 作用素の非負性の
    区間上の形である。 -/
theorem integral_mul_diracMinus_diracPlus_nonneg {W u u₁ u₂ W₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, HasDerivAt u₁ (u₂ x) x)
    (hW : ∀ x, HasDerivAt W (W₁ x) x)
    (hu₁int : IntervalIntegrable u₁ volume a b)
    (hw₁int : IntervalIntegrable
      (fun x => u₂ x + (W₁ x * u x + W x * u₁ x)) volume a b)
    (h₁ : IntervalIntegrable (fun x => u₁ x * diracPlus W u x) volume a b)
    (h₂ : IntervalIntegrable
      (fun x => u x * (u₂ x + (W₁ x * u x + W x * u₁ x))) volume a b)
    (hWint : IntervalIntegrable (fun x => W x * u x * diracPlus W u x) volume a b)
    (ha : u a = 0) (hb : u b = 0) :
    0 ≤ ∫ x in a..b, u x * diracMinus W (diracPlus W u) x := by
  have h := integral_diracPlus_mul_self hu hu₁ hW hu₁int hw₁int h₁ h₂ hWint
  rw [ha, hb] at h
  simp only [zero_mul, sub_zero, add_zero] at h
  rw [← h]
  exact integral_nonneg_of_forall hab (fun x => mul_self_nonneg _)

end Adjoint

section Square

/-- 二乗の因数分解（点ごと）:
    `D⁻D⁺u = -u'' + (W² - W')u`。`u₁` は `u` の微分関数、
    `u₂` は点 `x` での `u₁` の微分、`W₁` は点 `x` での `W` の微分。 -/
theorem diracMinus_diracPlus_apply {W u u₁ : ℝ → ℝ} {u₂ W₁ x : ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t)
    (hu₁ : HasDerivAt u₁ u₂ x)
    (hW : HasDerivAt W W₁ x) :
    diracMinus W (diracPlus W u) x = -u₂ + (W x ^ 2 - W₁) * u x := by
  have hderiv : deriv (diracPlus W u) x
      = u₂ + (W₁ * u x + W x * u₁ x) := by
    rw [diracPlus_eq_of_hasDerivAt hu]
    exact (hu₁.add (hW.mul (hu x))).deriv
  have hval : diracPlus W u x = u₁ x + W x * u x := by
    simp only [diracPlus, (hu x).deriv]
  simp only [diracMinus, hderiv, hval]
  ring

/-- 二乗の因数分解（点ごと、相方）:
    `D⁺D⁻u = -u'' + (W² + W')u`。 -/
theorem diracPlus_diracMinus_apply {W u u₁ : ℝ → ℝ} {u₂ W₁ x : ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t)
    (hu₁ : HasDerivAt u₁ u₂ x)
    (hW : HasDerivAt W W₁ x) :
    diracPlus W (diracMinus W u) x = -u₂ + (W x ^ 2 + W₁) * u x := by
  have hderiv : deriv (diracMinus W u) x
      = -u₂ + (W₁ * u x + W x * u₁ x) := by
    rw [diracMinus_eq_of_hasDerivAt hu]
    have h := (hu₁.neg).add (hW.mul (hu x))
    rw [h.deriv]
  have hval : diracMinus W u x = -u₁ x + W x * u x := by
    simp only [diracMinus, (hu x).deriv]
  simp only [diracPlus, hderiv, hval]
  ring

/-- 二乗の因数分解（関数として）:
    `D⁻D⁺u = -u₂ + (W² - W₁) u`。 -/
theorem diracMinus_diracPlus {W u u₁ u₂ W₁ : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, HasDerivAt u₁ (u₂ x) x)
    (hW : ∀ x, HasDerivAt W (W₁ x) x) :
    diracMinus W (diracPlus W u)
      = fun x => -u₂ x + (W x ^ 2 - W₁ x) * u x :=
  funext fun x => diracMinus_diracPlus_apply hu (hu₁ x) (hW x)

/-- 二乗の因数分解（関数として、相方）:
    `D⁺D⁻u = -u₂ + (W² + W₁) u`。 -/
theorem diracPlus_diracMinus {W u u₁ u₂ W₁ : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x, HasDerivAt u₁ (u₂ x) x)
    (hW : ∀ x, HasDerivAt W (W₁ x) x) :
    diracPlus W (diracMinus W u)
      = fun x => -u₂ x + (W x ^ 2 + W₁ x) * u x :=
  funext fun x => diracPlus_diracMinus_apply hu (hu₁ x) (hW x)

/-- `W` が点 `x` で微分可能なら、ポテンシャルは
    `partnerPotentialPlus W = W² - deriv W` で書ける。 -/
theorem diracMinus_diracPlus_apply_partnerPotential {W u u₁ : ℝ → ℝ} {u₂ x : ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t)
    (hu₁ : HasDerivAt u₁ u₂ x)
    (hW : DifferentiableAt ℝ W x) :
    diracMinus W (diracPlus W u) x
      = -u₂ + partnerPotentialPlus W x * u x :=
  diracMinus_diracPlus_apply hu hu₁ hW.hasDerivAt

/-- `W` が点 `x` で微分可能なら、相方のポテンシャルは
    `partnerPotentialMinus W = W² + deriv W` で書ける。 -/
theorem diracPlus_diracMinus_apply_partnerPotential {W u u₁ : ℝ → ℝ} {u₂ x : ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t)
    (hu₁ : HasDerivAt u₁ u₂ x)
    (hW : DifferentiableAt ℝ W x) :
    diracPlus W (diracMinus W u) x
      = -u₂ + partnerPotentialMinus W x * u x :=
  diracPlus_diracMinus_apply hu hu₁ hW.hasDerivAt

end Square

section ZeroModes

/-- 原始関数の微分は `W` 自身である（`W` が連続な場合）。 -/
theorem hasDerivAt_superpotentialPrimitive {W : ℝ → ℝ} (hW : Continuous W)
    (a x : ℝ) :
    HasDerivAt (superpotentialPrimitive W a) (W x) x := by
  unfold superpotentialPrimitive
  exact integral_hasDerivAt_right (hW.intervalIntegrable a x)
    (hW.stronglyMeasurableAtFilter volume (𝓝 x)) hW.continuousAt

/-- 原始関数は基点で消える。 -/
theorem superpotentialPrimitive_self (W : ℝ → ℝ) (a : ℝ) :
    superpotentialPrimitive W a a = 0 := by
  simp [superpotentialPrimitive]

/-- `D⁺` のゼロモード候補の微分は `-W` 倍である。 -/
theorem hasDerivAt_zeroModePlus {W : ℝ → ℝ} (hW : Continuous W) (a c x : ℝ) :
    HasDerivAt (zeroModePlus W a c) (-W x * zeroModePlus W a c x) x := by
  have h₁ := ((hasDerivAt_superpotentialPrimitive hW a x).neg).exp
  have h₂ : HasDerivAt (zeroModePlus W a c)
      (c * (Real.exp (-superpotentialPrimitive W a x) * -W x)) x :=
    h₁.const_mul c
  apply h₂.congr_deriv
  unfold zeroModePlus
  ring

/-- `D⁻` のゼロモード候補の微分は `W` 倍である。 -/
theorem hasDerivAt_zeroModeMinus {W : ℝ → ℝ} (hW : Continuous W) (a c x : ℝ) :
    HasDerivAt (zeroModeMinus W a c) (W x * zeroModeMinus W a c x) x := by
  have h₁ := (hasDerivAt_superpotentialPrimitive hW a x).exp
  have h₂ : HasDerivAt (zeroModeMinus W a c)
      (c * (Real.exp (superpotentialPrimitive W a x) * W x)) x :=
    h₁.const_mul c
  apply h₂.congr_deriv
  unfold zeroModeMinus
  ring

/-- ゼロモード候補は基点で定数 `c` の値を取る。 -/
theorem zeroModePlus_apply_self (W : ℝ → ℝ) (a c : ℝ) :
    zeroModePlus W a c a = c := by
  simp [zeroModePlus, superpotentialPrimitive_self]

/-- 相方のゼロモード候補は基点で定数 `c` の値を取る。 -/
theorem zeroModeMinus_apply_self (W : ℝ → ℝ) (a c : ℝ) :
    zeroModeMinus W a c a = c := by
  simp [zeroModeMinus, superpotentialPrimitive_self]

/-- `c * exp(-∫ₐˣ W)` は実際に `D⁺` のゼロモードである。 -/
theorem diracPlus_zeroModePlus {W : ℝ → ℝ} (hW : Continuous W) (a c : ℝ) :
    diracPlus W (zeroModePlus W a c) = 0 := by
  funext x
  simp only [diracPlus, Pi.zero_apply, (hasDerivAt_zeroModePlus hW a c x).deriv]
  ring

/-- `c * exp(∫ₐˣ W)` は実際に `D⁻` のゼロモードである。 -/
theorem diracMinus_zeroModeMinus {W : ℝ → ℝ} (hW : Continuous W) (a c : ℝ) :
    diracMinus W (zeroModeMinus W a c) = 0 := by
  funext x
  simp only [diracMinus, Pi.zero_apply, (hasDerivAt_zeroModeMinus hW a c x).deriv]
  ring

/-- 積分因子による一意性: `u₁ + W u = 0` を満たす微分可能な `u` は
    `u(x) = u(a) exp(-∫ₐˣ W)` の形に限る。 -/
theorem eq_zeroModePlus_of_deriv_add_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : ∀ x, u₁ x + W x * u x = 0)
    (a x : ℝ) :
    u x = zeroModePlus W a (u a) x := by
  set g : ℝ → ℝ := fun t => u t * Real.exp (superpotentialPrimitive W a t) with hg
  have hgderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hmul := (hu t).mul (hasDerivAt_superpotentialPrimitive hW a t).exp
    apply hmul.congr_deriv
    have h := h₀ t
    calc u₁ t * Real.exp (superpotentialPrimitive W a t)
          + u t * (Real.exp (superpotentialPrimitive W a t) * W t)
        = Real.exp (superpotentialPrimitive W a t) * (u₁ t + W t * u t) := by ring
      _ = 0 := by rw [h]; simp
  have hconst : g x = g a :=
    is_const_of_deriv_eq_zero (fun t => (hgderiv t).differentiableAt)
      (fun t => (hgderiv t).deriv) x a
  simp only [hg, superpotentialPrimitive_self, Real.exp_zero, mul_one] at hconst
  calc u x = (u x * Real.exp (superpotentialPrimitive W a x))
        * Real.exp (-superpotentialPrimitive W a x) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = u a * Real.exp (-superpotentialPrimitive W a x) := by rw [hconst]
    _ = zeroModePlus W a (u a) x := rfl

/-- 積分因子による一意性（相方）: `-u₁ + W u = 0` を満たす
    微分可能な `u` は `u(x) = u(a) exp(∫ₐˣ W)` の形に限る。 -/
theorem eq_zeroModeMinus_of_neg_deriv_add_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : ∀ x, -u₁ x + W x * u x = 0)
    (a x : ℝ) :
    u x = zeroModeMinus W a (u a) x := by
  set g : ℝ → ℝ := fun t => u t * Real.exp (-superpotentialPrimitive W a t) with hg
  have hgderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hmul := (hu t).mul ((hasDerivAt_superpotentialPrimitive hW a t).neg).exp
    apply hmul.congr_deriv
    have h := h₀ t
    calc u₁ t * Real.exp (-superpotentialPrimitive W a t)
          + u t * (Real.exp (-superpotentialPrimitive W a t) * (-W t))
        = Real.exp (-superpotentialPrimitive W a t) * (-(-u₁ t + W t * u t)) := by
          ring
      _ = 0 := by rw [h]; simp
  have hconst : g x = g a :=
    is_const_of_deriv_eq_zero (fun t => (hgderiv t).differentiableAt)
      (fun t => (hgderiv t).deriv) x a
  simp only [hg, superpotentialPrimitive_self, neg_zero, Real.exp_zero,
    mul_one] at hconst
  calc u x = (u x * Real.exp (-superpotentialPrimitive W a x))
        * Real.exp (superpotentialPrimitive W a x) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = u a * Real.exp (superpotentialPrimitive W a x) := by rw [hconst]
    _ = zeroModeMinus W a (u a) x := rfl

/-- `D⁺u = 0` の微分可能な解は明示形に限る。 -/
theorem eq_zeroModePlus_of_diracPlus_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracPlus W u = 0)
    (a x : ℝ) :
    u x = zeroModePlus W a (u a) x := by
  apply eq_zeroModePlus_of_deriv_add_eq_zero hW hu _ a x
  intro t
  have h := congrFun h₀ t
  simp only [diracPlus, Pi.zero_apply, (hu t).deriv] at h
  exact h

/-- `D⁻u = 0` の微分可能な解は明示形に限る。 -/
theorem eq_zeroModeMinus_of_diracMinus_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracMinus W u = 0)
    (a x : ℝ) :
    u x = zeroModeMinus W a (u a) x := by
  apply eq_zeroModeMinus_of_neg_deriv_add_eq_zero hW hu _ a x
  intro t
  have h := congrFun h₀ t
  simp only [diracMinus, Pi.zero_apply, (hu t).deriv] at h
  exact h

/-- `D⁺` の核は定数 `c` で一意にパラメータ付けされる:
    微分可能なゼロモード `u` に対し `u = c * exp(-∫ₐˣ W)` となる
    `c` がちょうど一つ存在する。核の次元が高々 1 であることの
    パラメータ付けの形。 -/
theorem existsUnique_eq_zeroModePlus {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracPlus W u = 0)
    (a : ℝ) :
    ∃! c : ℝ, u = zeroModePlus W a c := by
  refine ⟨u a, funext fun x => eq_zeroModePlus_of_diracPlus_eq_zero hW hu h₀ a x, ?_⟩
  intro c hc
  have h := congrFun hc a
  rw [zeroModePlus_apply_self] at h
  exact h.symm

/-- `D⁻` の核は定数 `c` で一意にパラメータ付けされる。 -/
theorem existsUnique_eq_zeroModeMinus {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracMinus W u = 0)
    (a : ℝ) :
    ∃! c : ℝ, u = zeroModeMinus W a c := by
  refine ⟨u a, funext fun x => eq_zeroModeMinus_of_diracMinus_eq_zero hW hu h₀ a x, ?_⟩
  intro c hc
  have h := congrFun hc a
  rw [zeroModeMinus_apply_self] at h
  exact h.symm

/-- 基点で消える `D⁺` のゼロモードは恒等的に消える。 -/
theorem eq_zero_of_diracPlus_eq_zero_of_apply_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracPlus W u = 0)
    {a : ℝ} (ha : u a = 0) :
    u = 0 := by
  funext x
  rw [eq_zeroModePlus_of_diracPlus_eq_zero hW hu h₀ a x, ha]
  simp [zeroModePlus]

/-- 基点で消える `D⁻` のゼロモードは恒等的に消える。 -/
theorem eq_zero_of_diracMinus_eq_zero_of_apply_eq_zero {W u u₁ : ℝ → ℝ}
    (hW : Continuous W)
    (hu : ∀ x, HasDerivAt u (u₁ x) x)
    (h₀ : diracMinus W u = 0)
    {a : ℝ} (ha : u a = 0) :
    u = 0 := by
  funext x
  rw [eq_zeroModeMinus_of_diracMinus_eq_zero hW hu h₀ a x, ha]
  simp [zeroModeMinus]

end ZeroModes

section Grading

/-- グレーディングを二度適用すると元に戻る。 -/
theorem grading_grading (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    grading (grading p) = p := by
  apply Prod.ext <;> funext x <;> simp [grading]

/-- `ΓD` の明示形。 -/
theorem grading_gradedDirac (W : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    grading (gradedDirac W p)
      = (diracMinus W p.2, fun x => -diracPlus W p.1 x) :=
  rfl

/-- `DΓ` の明示形。 -/
theorem gradedDirac_grading (W : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    gradedDirac W (grading p)
      = (fun x => -diracMinus W p.2 x, diracPlus W p.1) := by
  apply Prod.ext <;> funext x <;>
    simp [gradedDirac, grading, diracMinus, diracPlus, deriv.neg] <;> ring

/-- グレーディングとの反交換: `ΓD = -DΓ`（成分ごとの符号反転の形）。 -/
theorem grading_anticommutes_gradedDirac (W : ℝ → ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    grading (gradedDirac W p)
      = (fun x => -(gradedDirac W (grading p)).1 x,
         fun x => -(gradedDirac W (grading p)).2 x) := by
  rw [grading_gradedDirac, gradedDirac_grading]
  apply Prod.ext <;> funext x <;> simp

/-- 次数付き作用素の二乗は相方 Schrödinger 作用素の対角形である:
    `D²(u, v) = (D⁻D⁺u, D⁺D⁻v)`。 -/
theorem gradedDirac_sq (W : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    gradedDirac W (gradedDirac W p)
      = (diracMinus W (diracPlus W p.1), diracPlus W (diracMinus W p.2)) :=
  rfl

/-- 次数付き作用素のゼロモードは、偶成分が `D⁺` のゼロモードで
    奇成分が `D⁻` のゼロモードであることと同値である。
    指数 `dim ker D⁺ - dim ker D⁻` への接続点。 -/
theorem gradedDirac_eq_zero_iff (W : ℝ → ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    gradedDirac W p = 0
      ↔ diracPlus W p.1 = 0 ∧ diracMinus W p.2 = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [gradedDirac] at h₁ h₂
    exact ⟨h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext <;> simp [gradedDirac, h₁, h₂]

end Grading

end CFT.DiracOneDim
