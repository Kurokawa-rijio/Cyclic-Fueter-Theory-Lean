/-
  H3 BR 側の W モードの不安定性・第2段 (a) (H3-2a)
  (2026-11-23 夜間): 二重井戸ポテンシャルとキンク

  命題帳 H3: BR の W モードの不安定性（BF 限界の破れ）の行き先：
  W が凝縮した解と JT の関係。H3-1 では BF 違反（μ_W = −1、実の Δ なし、
  振動モード）と、凝縮先の候補としてトールマン宇宙の W = cos χ が静的な
  YM 方程式を解くことを形式化した。
  この段では、静的な YM 方程式
    W'' + W(1 − W²)/sin²χ = 0
  の「ポテンシャル」V(W) = (1 − W²)²/4（力の項は −V'(W)、
  V'(W) = −W(1 − W²)）の二重井戸構造と、定数解の分類と、キンク
  W = cos χ が二つの真空 W = ±1 をつなぐことを形式化する。
  * V ≥ 0、V = 0 ⟺ W = ±1（安定な真空）、V(0) = 1/4 は極大
    （V''(0) = −1 < 0：BR 真空 W = 0 の不安定性と対応）、
    V''(±1) = 2 > 0（極小、安定な真空）。
  * 定数解は W ≡ 0, ±1 のみ。W ≡ 0 は BR 解（不安定）、W ≡ ±1 は真空。
  * キンク W = cos χ（H3-1 の h3_tolman_W_solves）は χ = 0 で 1、
    χ = π で −1 をとり、[0, π] で真に単調減少：二つの真空をつなぐ
    ヘテロクリニック軌道（キンク）。反キンク W = −cos χ も同様。
  すなわち凝縮の終点は「二つの真空の間のキンク」＝トールマン宇宙の
  W = cos χ で、BR 側の JT 記述（QG6）の鞍点から、QG7 の橋のもう一端の
  鞍点へ移る。JT との関係の定量化（作用の差 ΔS、振幅 e^{−ΔS}）は
  QG7c-2c/3 の仕事で、この段では「読む」レベルの結論として記録する。
  規約：静的エネルギー密度のポテンシャル項は (1−W²)²/sin²χ の形
  （樹の RealFunctionClosings のハミルトニアン
  Wp² + (1−W²)²/(2ℓ²) と同じ (1−W²)² の形）で、正の全体因子は
  定常点の構造に影響しない。V の 1/4 は V'(W) = −W(1−W²) となる
  規格化。
-/
import CFT.Quantum.H3WModeCondensation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.H3

/-- 二重井戸ポテンシャル V(W) = (1 − W²)²/4 -/
noncomputable def h3Potential (W : ℝ) : ℝ := (1 - W ^ 2) ^ 2 / 4

/-- ポテンシャルは非負 -/
theorem h3_pot_nonneg (W : ℝ) : 0 ≤ h3Potential W := by
  unfold h3Potential
  exact div_nonneg (sq_nonneg _) (by norm_num)

/-- ポテンシャルが 0 になるのは二つの真空 W = ±1 のみ -/
theorem h3_pot_eq_zero_iff (W : ℝ) :
    h3Potential W = 0 ↔ W = 1 ∨ W = -1 := by
  unfold h3Potential
  constructor
  · intro h
    have h1 : (1 - W ^ 2) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h with h2 | h2
      · exact h2
      · norm_num at h2
    have h2 : 1 - W ^ 2 = 0 := sq_eq_zero_iff.mp h1
    have h3 : W ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr h4
  · rintro (rfl | rfl) <;> norm_num

/-- BR 真空 W = 0 でのポテンシャルは 1/4（極大値） -/
theorem h3_pot_at_zero : h3Potential 0 = 1 / 4 := by
  unfold h3Potential; norm_num

/-- 真空 W = 1 でのポテンシャルは 0 -/
theorem h3_pot_at_one : h3Potential 1 = 0 := by
  unfold h3Potential; norm_num

/-- 真空 W = −1 でのポテンシャルは 0 -/
theorem h3_pot_at_neg_one : h3Potential (-1) = 0 := by
  unfold h3Potential; norm_num

/-- ポテンシャルの微分は V'(W) = −W(1 − W²)（力の項の符号反転） -/
theorem h3_pot_hasDerivAt (W : ℝ) :
    HasDerivAt h3Potential (-(W * (1 - W ^ 2))) W := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * W) W := by
    simpa using hasDerivAt_pow 2 W
  have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * W) W := by
    have h' := (hasDerivAt_const W (1 : ℝ)).sub hsq
    convert h' using 1
    ring
  have h4 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2)
      (2 * (1 - W ^ 2) * (-2 * W)) W := by
    have h := h2.pow 2
    convert h using 1
    simp
  have h5 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2 / 4)
      (-(W * (1 - W ^ 2))) W := by
    have h := h4.div_const 4
    convert h using 1
    ring
  exact h5

/-- ポテンシャルの二階微分：V''(W) = 3W² − 1 -/
theorem h3_pot_second_deriv (W : ℝ) :
    HasDerivAt (fun x : ℝ => -(x * (1 - x ^ 2))) (3 * W ^ 2 - 1) W := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * W ^ 2) W := by
    simpa using hasDerivAt_pow 3 W
  have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) W := hasDerivAt_id W
  have h := h3.sub hid
  have hfun : (fun x : ℝ => x ^ 3 - x) = (fun x : ℝ => -(x * (1 - x ^ 2))) := by
    funext x; ring
  rw [hfun] at h
  exact h

/-- V''(0) = −1 < 0：BR 真空は極大（不安定） -/
theorem h3_pot_second_deriv_at_zero :
    HasDerivAt (fun W : ℝ => -(W * (1 - W ^ 2))) (-1) 0 := by
  simpa using h3_pot_second_deriv 0

/-- V''(1) = 2 > 0：真空 W = 1 は極小（安定） -/
theorem h3_pot_second_deriv_at_one :
    HasDerivAt (fun W : ℝ => -(W * (1 - W ^ 2))) 2 1 := by
  convert h3_pot_second_deriv 1 using 1
  norm_num

/-- V''(−1) = 2 > 0：真空 W = −1 は極小（安定） -/
theorem h3_pot_second_deriv_at_neg_one :
    HasDerivAt (fun W : ℝ => -(W * (1 - W ^ 2))) 2 (-1) := by
  convert h3_pot_second_deriv (-1) using 1
  norm_num

/-- 力 f(W) = W(1 − W²) の BR 真空での微分は f'(0) = 1 > 0：
    χ 方向の流れでは BR 真空は反発する不動点（不安定性と対応） -/
theorem h3_force_deriv_at_zero :
    HasDerivAt (fun W : ℝ => W * (1 - W ^ 2)) 1 0 := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) 0 := hasDerivAt_id 0
  have h := hid.sub h3
  have hfun : (fun x : ℝ => x - x ^ 3) = (fun x : ℝ => x * (1 - x ^ 2)) := by
    funext x; ring
  rw [hfun] at h
  convert h using 1
  norm_num

/-- 定数解の分類：c(1 − c²) = 0 ⟺ c ∈ {0, 1, −1} -/
theorem h3_const_static_classify (c : ℝ) :
    c * (1 - c ^ 2) = 0 ↔ c = 0 ∨ c = 1 ∨ c = -1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hc | hc
    · exact Or.inl hc
    · have h2 : c ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp h2 with h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- 定数 W ≡ c は c(1 − c²) = 0 なら静的な YM 方程式を解く
    （W_ηη = W_χχ = 0、H3-1 の方程式の形） -/
theorem h3_const_static_solves (c : ℝ) (hc : c * (1 - c ^ 2) = 0) (χ : ℝ)
    (hS : Real.sin χ ≠ 0) :
    -0 + -0 + c * (1 - c ^ 2) / Real.sin χ ^ 2 = 0 := by
  rw [hc]; simp

/-- 定数 W ≡ c が静的な YM 方程式を解くのは c(1 − c²) = 0 のときに限る -/
theorem h3_const_static_iff (c : ℝ) (χ : ℝ) (hS : Real.sin χ ≠ 0) :
    (-0 + -0 + c * (1 - c ^ 2) / Real.sin χ ^ 2 = 0) ↔ c * (1 - c ^ 2) = 0 := by
  constructor
  · intro h
    simp only [neg_zero, zero_add] at h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero 2 hS)
  · intro h
    exact h3_const_static_solves c h χ hS

/-- キンクの端点：cos 0 = 1、cos π = −1 -/
theorem h3_kink_endpoints : Real.cos 0 = 1 ∧ Real.cos Real.pi = -1 :=
  ⟨Real.cos_zero, Real.cos_pi⟩

/-- 反キンク W = −cos χ も静的な YM 方程式を解く -/
theorem h3_kink_neg_solves (χ : ℝ) (hS : Real.sin χ ≠ 0) :
    -0 + Real.cos χ + (-Real.cos χ) * (1 - (-Real.cos χ) ^ 2) / Real.sin χ ^ 2 = 0 := by
  rw [show 1 - (-Real.cos χ) ^ 2 = Real.sin χ ^ 2 by
    rw [neg_sq]; linarith [Real.sin_sq_add_cos_sq χ]]
  field_simp

/-- キンク W = cos χ は [0, π] で真に単調減少：二つの真空 1 → −1 をつなぐ -/
theorem h3_kink_strictAntiOn :
    StrictAntiOn Real.cos (Set.Icc 0 Real.pi) :=
  Real.strictAntiOn_cos

/-- H3-2a のまとめ：二重井戸とキンク -/
theorem h3_condensation_endpoint_summary :
    h3Potential 0 = 1 / 4 ∧ (h3Potential 1 = 0 ∧ h3Potential (-1) = 0) ∧
    (∀ c : ℝ, c * (1 - c ^ 2) = 0 ↔ c = 0 ∨ c = 1 ∨ c = -1) ∧
    (∀ χ : ℝ, Real.sin χ ≠ 0 →
      -0 + -Real.cos χ + Real.cos χ * (1 - Real.cos χ ^ 2) / Real.sin χ ^ 2 = 0) ∧
    Real.cos 0 = 1 ∧ Real.cos Real.pi = -1 :=
  ⟨h3_pot_at_zero, ⟨h3_pot_at_one, h3_pot_at_neg_one⟩, h3_const_static_classify,
    h3_tolman_W_solves, h3_kink_endpoints.1, h3_kink_endpoints.2⟩

end CFT.H3
