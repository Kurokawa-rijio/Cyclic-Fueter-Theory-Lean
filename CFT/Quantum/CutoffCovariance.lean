/-
  XV.13 の部品：短い波の切断を「x = r²/4 について等間隔」とすることの根拠と、帽子の側の質量の式。

  1. `cutoff_unique`：切断の長さ κ が、δ = exp(−∫ v(s) A ds) の重み v だけから各点で決まり（κ = Φ(v)）、
     座標の付け替え s ↦ φ(s) で長さとして変わる（Φ(c v) = c Φ(v)、c = φ′ > 0）なら、Φ(v) = Φ(1)·v。
  2. `cutoff_uniform`：v = 2/s なら、x = s²/4 で測った切断 (dx/ds)·κ は場所によらない定数 Φ(1)
  3. `cutoff_other`：s について等間隔な切断（κ = 定数）は、この二つの条件をみたさない
  4. `cap_identity`：帽子 W² = 1 − r²/ℓ²、M = r³/2ℓ² では A = r²/(ℓ² − r²)、V = r²/2ℓ² で、質量の式が 0 < r < ℓ で成り立つ
  5. `cap_meets_neck`：r = ℓ で W = 0、M = ℓ/2。首の側の境界の値と同じ（値の一致だけ。r についての F と W の傾きは一致しない）
  6. `cap_integral`：帽子では ½ − V = (ℓ² − r²)/2ℓ² で、∫₀^{r₁} δ(½ − V) dr = r₁(ℓ² − r₁²)/2ℓ² = r₁/2 − M(r₁)（r₁ → ℓ での極限は定理にしていない）

  `cutoff_other` が除くのは、重みによらない定数の Φ だけ。r について等間隔な切断も、別の長さ ds/dr を使えば座標の付け替えと両立する形に書けるので、
  それを除くのは「v だけから決まる」という条件のほうである。Φ(1) > 0 は仮定していない。

  断り：1 の二つの条件（v だけから各点で決まること、座標の付け替えで変わらないこと）は、切断に課す要請（仮定）で、物理から導いたのではない。
  4〜6 は古典の式。帽子の側の量子の演算子と、極 r = 0 の扱いは含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.CutoffCovariance

open Set Filter Topology

/-! ### 切断 -/

/-- 重みだけから決まり、座標の付け替えと両立する切断は、重みに比例する -/
theorem cutoff_unique {Φ : ℝ → ℝ} (h : ∀ c v, 0 < c → 0 < v → Φ (c * v) = c * Φ v) {v : ℝ} (hv : 0 < v) : Φ v = Φ 1 * v := by
  have := h v 1 hv one_pos
  rw [mul_one] at this
  rw [this, mul_comm]

/-- 重み 2/s では、x = s²/4 で測った切断は場所によらない -/
theorem cutoff_uniform {Φ : ℝ → ℝ} (h : ∀ c v, 0 < c → 0 < v → Φ (c * v) = c * Φ v) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => s ^ 2 / 4) (s / 2) s ∧ s / 2 * Φ (2 / s) = Φ 1 := by
  constructor
  · have := (hasDerivAt_pow 2 s).div_const 4
    convert this using 1
    norm_num
    ring
  · rw [cutoff_unique h (by positivity : (0 : ℝ) < 2 / s)]
    field_simp
    ring

/-- 場所によらない切断の長さ κ₀ > 0 は、座標の付け替えと両立しない -/
theorem cutoff_other {κ₀ : ℝ} (h0 : 0 < κ₀) : ¬ ∀ c v : ℝ, 0 < c → 0 < v → (fun _ : ℝ => κ₀) (c * v) = c * (fun _ : ℝ => κ₀) v := by
  intro h
  have := h 2 1 two_pos one_pos
  simp only at this
  linarith

/-! ### 帽子の側（古典） -/

/-- 帽子の質量の式 -/
theorem cap_identity {l : ℝ} (hl : 0 < l) {r : ℝ} (h0 : 0 < r) (h1 : r < l) {W : ℝ} (hW : W ^ 2 = 1 - r ^ 2 / l ^ 2) :
    HasDerivAt (fun r : ℝ => r ^ 3 / (2 * l ^ 2))
      (r ^ 2 / (l ^ 2 - r ^ 2) + l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) - 2 * (r ^ 2 / (l ^ 2 - r ^ 2)) / r * (r ^ 3 / (2 * l ^ 2))) r := by
  have hd : l ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  have hl0 : l ≠ 0 := hl.ne'
  have hr0 : r ≠ 0 := h0.ne'
  have := (hasDerivAt_pow 3 r).div_const (2 * l ^ 2)
  convert this using 1
  rw [hW]
  field_simp
  ring

/-- 帽子の W の傾き：ℓ²W′² = r²/(ℓ² − r²) -/
theorem cap_slope {l : ℝ} (hl : 0 < l) {r : ℝ} (h0 : 0 < r) (h1 : r < l) :
    ∃ w1 : ℝ, HasDerivAt (fun r : ℝ => √(1 - r ^ 2 / l ^ 2)) w1 r ∧ l ^ 2 * w1 ^ 2 = r ^ 2 / (l ^ 2 - r ^ 2) := by
  have hl0 : l ≠ 0 := hl.ne'
  have hp : 0 < l ^ 2 - r ^ 2 := by nlinarith
  have e : 1 - r ^ 2 / l ^ 2 = (l ^ 2 - r ^ 2) / l ^ 2 := by field_simp
  have hq : 0 < 1 - r ^ 2 / l ^ 2 := by rw [e]; positivity
  have h := (((hasDerivAt_pow 2 r).div_const (l ^ 2)).const_sub 1).sqrt hq.ne'
  refine ⟨_, h, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hq.le, e]
  have := hp.ne'
  field_simp
  ring

/-- r = ℓ での値は、首の側の境界の値と同じ -/
theorem cap_meets_neck {l : ℝ} (hl : 0 < l) : √(1 - l ^ 2 / l ^ 2) = 0 ∧ l ^ 3 / (2 * l ^ 2) = l / 2 := by
  have hl0 : l ≠ 0 := hl.ne'
  constructor
  · rw [div_self (pow_ne_zero 2 hl0), sub_self, Real.sqrt_zero]
  · field_simp
    ring

/-- 帽子での積分。δ = (ℓ² − r₁²)/(ℓ² − r²) -/
theorem cap_integral {l : ℝ} (hl : 0 < l) {r₁ : ℝ} (h0 : 0 ≤ r₁) (h1 : r₁ < l) :
    (∀ r ∈ Ioo 0 l, HasDerivAt (fun r : ℝ => (l ^ 2 - r₁ ^ 2) / (l ^ 2 - r ^ 2))
      (2 * (r ^ 2 / (l ^ 2 - r ^ 2)) / r * ((l ^ 2 - r₁ ^ 2) / (l ^ 2 - r ^ 2))) r) ∧
    ∫ r in (0 : ℝ)..r₁, (l ^ 2 - r₁ ^ 2) / (l ^ 2 - r ^ 2) * ((l ^ 2 - r ^ 2) / (2 * l ^ 2)) = r₁ / 2 - r₁ ^ 3 / (2 * l ^ 2) := by
  have hl0 : l ≠ 0 := hl.ne'
  constructor
  · intro r hr
    have hd : l ^ 2 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hr0 : r ≠ 0 := hr.1.ne'
    have := (hasDerivAt_const r (l ^ 2 - r₁ ^ 2)).div ((hasDerivAt_pow 2 r).const_sub (l ^ 2)) hd
    convert this using 1
    field_simp
    ring
  · have e : ∀ r ∈ uIcc 0 r₁, (l ^ 2 - r₁ ^ 2) / (l ^ 2 - r ^ 2) * ((l ^ 2 - r ^ 2) / (2 * l ^ 2)) = (l ^ 2 - r₁ ^ 2) / (2 * l ^ 2) := fun r hr => by
      rw [uIcc_of_le h0] at hr
      have hd : l ^ 2 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
      field_simp
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring

end CFT.CutoffCovariance
