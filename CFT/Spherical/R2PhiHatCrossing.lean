import CFT.Spherical.R2WuvMono
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
  帽子 (v = 0) での厳密値は (log Ω)_vv(u, 0) = -1 + sin²θ/cos⁴θ、
  θ = u/√2 で、u ≈ 0.9422 で 0 を横切るため主張は [0,1]² 全域では
  偽である（R2LogOmConcavity の数値診断）。このモジュールは帽子側の
  横断を厳密に確定する：横断点は閉形式
    u* = √2 · arcsin √((3-√5)/2)
  を持ち、帽子値は u* の前後で符号が変わる（下の三択）。

  50桁区間演算による定量化:
  - u* ∈ [0.94220484121866887595, 0.94220484121866943106]
    （幅 5.6e-16）。H(u*) の区間は 0 を含み幅 ≈ 2.6e-15。
  - H(u* - 0.001) < 0、H(u* + 0.001) > 0 を区間として確認。
  - 格子スキャン：[0,a]² 上の max (log Ω)_vv は a = 0.94 で -0.0088、
    a = 0.945 で +0.0113 と初めて正になり、argmax は常に帽子行
    (v = 0)。内側が先に束縛することはない（各 u 行で max_v は
    v = 0 で達成）。よって到達上限は a* = u*（格子分解能 0.005）。
  - Φ の v プロファイル：u = 0.94 で margin sech² - ∫₀^u Φ ds は
    v = 0 で最小 0.0088、v = 0.7 で最大 0.1784。∫₀^u Φ ds 自体は
    u = 0.8 で v ≈ 0.2 に弱い内側の山を持つが、margin は常に
    v = 0 で最小——帽子が束縛する。
  注意：格子上の評価は Picard 解の誤差を囲っていないため診断の
  まま（「済」にはしない）。Lean で証明するのは帽子側の厳密な
  閉形式と符号三択のみ。内側が帽子を上回らないことの証明は残る葉。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiHatCrossing

/-- 帽子値の横断を決める数 x* = √((3-√5)/2)。 -/
noncomputable def xStar : ℝ := Real.sqrt ((3 - Real.sqrt 5) / 2)

/-- (log Ω)_vv ≤ 0 の到達上限 u* = √2 · arcsin x*。 -/
noncomputable def uStar : ℝ := Real.sqrt 2 * Real.arcsin xStar

/-- 帽子値 H(u) = (log Ω)_vv(u, 0) = -1 + sin²θ/cos⁴θ、θ = u/√2。 -/
noncomputable def hatVal (u : ℝ) : ℝ :=
  -1 + Real.sin (u / Real.sqrt 2) ^ 2 / Real.cos (u / Real.sqrt 2) ^ 4

theorem sqrt5_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]
    norm_num

theorem xStar_pos : 0 < xStar := by
  unfold xStar
  rw [Real.sqrt_pos]
  have h := sqrt5_bounds.2
  linarith

theorem xStar_lt_one : xStar < 1 := by
  unfold xStar
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1), one_pow]
  have h := sqrt5_bounds.1
  linarith

theorem xStar_sq : xStar ^ 2 = (3 - Real.sqrt 5) / 2 := by
  unfold xStar
  apply Real.sq_sqrt
  have h := sqrt5_bounds.2
  linarith

theorem thetaStar_mem : Real.arcsin xStar ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · rw [Real.arcsin_pos]
    exact xStar_pos
  · rw [Real.arcsin_lt_pi_div_two]
    exact xStar_lt_one

theorem sin_arcsin_xStar : Real.sin (Real.arcsin xStar) = xStar :=
  Real.sin_arcsin (by linarith [xStar_pos]) (le_of_lt xStar_lt_one)

theorem cos_arcsin_xStar_sq :
    Real.cos (Real.arcsin xStar) ^ 2 = (Real.sqrt 5 - 1) / 2 := by
  have h1 : (0:ℝ) ≤ 1 - xStar ^ 2 := by
    rw [xStar_sq]
    have h := sqrt5_bounds.1
    linarith
  rw [Real.cos_arcsin, Real.sq_sqrt h1, xStar_sq]
  ring

theorem cos_arcsin_xStar_pow_four :
    Real.cos (Real.arcsin xStar) ^ 4 = (3 - Real.sqrt 5) / 2 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hstep : Real.cos (Real.arcsin xStar) ^ 4
      = (Real.cos (Real.arcsin xStar) ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [hstep, cos_arcsin_xStar_sq]
  have halg : ((Real.sqrt 5 - 1) / 2) ^ 2
      = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
  rw [halg, h5]
  ring

/-- 横断点での比：sin²θ*/cos⁴θ* = 1。 -/
theorem hat_ratio_at_thetaStar :
    Real.sin (Real.arcsin xStar) ^ 2 / Real.cos (Real.arcsin xStar) ^ 4 = 1 := by
  rw [sin_arcsin_xStar, cos_arcsin_xStar_pow_four, xStar_sq]
  exact div_self (by
    have h := sqrt5_bounds.2
    have hpos : (0:ℝ) < (3 - Real.sqrt 5) / 2 := by linarith
    exact ne_of_gt hpos)

theorem uStar_div_sqrt2 : uStar / Real.sqrt 2 = Real.arcsin xStar := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold uStar
  rw [mul_comm (Real.sqrt 2) (Real.arcsin xStar), mul_div_assoc,
    div_self h2, mul_one]

/-- 帽子値の横断：H(u*) = 0（閉形式）。 -/
theorem hatVal_uStar : hatVal uStar = 0 := by
  unfold hatVal
  rw [uStar_div_sqrt2, hat_ratio_at_thetaStar]
  norm_num

/-- 比の tan 表示：sin²θ/cos⁴θ = tan²θ (1 + tan²θ)。 -/
theorem hat_ratio_tan {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.sin θ ^ 2 / Real.cos θ ^ 4
      = Real.tan θ ^ 2 * (1 + Real.tan θ ^ 2) := by
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have key : (1 : ℝ) + Real.sin θ ^ 2 / Real.cos θ ^ 2
      = 1 / Real.cos θ ^ 2 := by
    conv_lhs => rw [← div_self h2]
    rw [← add_div]
    have hsum : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
      rw [add_comm]
      exact h1
    rw [hsum]
  rw [Real.tan_eq_sin_div_cos, div_pow, key, div_mul_div_comm, mul_one,
    ← pow_add]

/-- 比は (0, π/2) で狭義単調増加（tan 経由）。 -/
theorem hat_ratio_strictMonoOn :
    StrictMonoOn (fun θ => Real.sin θ ^ 2 / Real.cos θ ^ 4)
      (Set.Ioo 0 (Real.pi / 2)) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  rw [Set.mem_Ioo] at h₁ h₂
  have hcos₁ : Real.cos θ₁ ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩)
  have hcos₂ : Real.cos θ₂ ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩)
  have htan : Real.tan θ₁ < Real.tan θ₂ :=
    Real.strictMonoOn_tan ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
      ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩ hlt
  have htan₁ : 0 < Real.tan θ₁ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two h₁.1 h₁.2
  show Real.sin θ₁ ^ 2 / Real.cos θ₁ ^ 4 < Real.sin θ₂ ^ 2 / Real.cos θ₂ ^ 4
  rw [hat_ratio_tan hcos₁, hat_ratio_tan hcos₂]
  have h2 : Real.tan θ₁ ^ 2 < Real.tan θ₂ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htan)
      (add_pos htan₁ (lt_trans htan₁ htan))]
  have h4 : Real.tan θ₁ ^ 4 < Real.tan θ₂ ^ 4 := by
    have hsq : 0 < Real.tan θ₂ ^ 2 - Real.tan θ₁ ^ 2 := by linarith
    have hsqsum : 0 < Real.tan θ₂ ^ 2 + Real.tan θ₁ ^ 2 :=
      add_pos (pow_pos (lt_trans htan₁ htan) 2) (pow_pos htan₁ 2)
    nlinarith [mul_pos hsq hsqsum]
  nlinarith [h2, h4]

theorem sqrt2_div_sqrt2 : (Real.pi / Real.sqrt 2) / Real.sqrt 2 = Real.pi / 2 := by
  rw [div_div, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem uStar_lt_pi_div_sqrt2 : uStar < Real.pi / Real.sqrt 2 := by
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : uStar / Real.sqrt 2 < Real.pi / 2 := by
    rw [uStar_div_sqrt2]
    exact thetaStar_mem.2
  have h2 : uStar / Real.sqrt 2 < (Real.pi / Real.sqrt 2) / Real.sqrt 2 := by
    rw [sqrt2_div_sqrt2]
    exact hlt
  exact (div_lt_div_iff_of_pos_right h2pos).mp h2

/-- 符号三択（前）：0 < u < u* なら H(u) < 0。 -/
theorem hatVal_neg_of_lt {u : ℝ} (hu : 0 < u) (h : u < uStar) :
    hatVal u < 0 := by
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hθ : u / Real.sqrt 2 ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨div_pos hu h2pos, ?_⟩
    have hu2 : u < Real.pi / Real.sqrt 2 := lt_trans h uStar_lt_pi_div_sqrt2
    have hlt := (div_lt_div_iff_of_pos_right h2pos).mpr hu2
    rwa [sqrt2_div_sqrt2] at hlt
  have hθlt : u / Real.sqrt 2 < Real.arcsin xStar := by
    have hlt := (div_lt_div_iff_of_pos_right h2pos).mpr h
    rwa [uStar_div_sqrt2] at hlt
  have h1 : Real.sin (u / Real.sqrt 2) ^ 2 / Real.cos (u / Real.sqrt 2) ^ 4
      < Real.sin (Real.arcsin xStar) ^ 2 / Real.cos (Real.arcsin xStar) ^ 4 :=
    hat_ratio_strictMonoOn hθ thetaStar_mem hθlt
  rw [hat_ratio_at_thetaStar] at h1
  unfold hatVal
  linarith [h1]

/-- 符号三択（後）：u* < u < π/√2 なら H(u) > 0。 -/
theorem hatVal_pos_of_gt {u : ℝ} (h1 : uStar < u)
    (h2 : u < Real.pi / Real.sqrt 2) :
    0 < hatVal u := by
  have h2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hstar_pos : 0 < uStar := by
    unfold uStar
    exact mul_pos h2pos thetaStar_mem.1
  have hu : 0 < u := lt_trans hstar_pos h1
  have hθ : u / Real.sqrt 2 ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨div_pos hu h2pos, ?_⟩
    have hlt := (div_lt_div_iff_of_pos_right h2pos).mpr h2
    rwa [sqrt2_div_sqrt2] at hlt
  have hθgt : Real.arcsin xStar < u / Real.sqrt 2 := by
    have hgt := (div_lt_div_iff_of_pos_right h2pos).mpr h1
    rwa [uStar_div_sqrt2] at hgt
  have h1' : Real.sin (Real.arcsin xStar) ^ 2 / Real.cos (Real.arcsin xStar) ^ 4
      < Real.sin (u / Real.sqrt 2) ^ 2 / Real.cos (u / Real.sqrt 2) ^ 4 :=
    hat_ratio_strictMonoOn thetaStar_mem hθ hθgt
  rw [hat_ratio_at_thetaStar] at h1'
  unfold hatVal
  linarith [h1']

/-- 符号三択（＝）：(0, π/√2) で H(u) = 0 ⟺ u = u*。 -/
theorem hatVal_eq_zero_iff {u : ℝ} (hu : 0 < u)
    (h2 : u < Real.pi / Real.sqrt 2) :
    hatVal u = 0 ↔ u = uStar := by
  constructor
  · intro h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h0 (ne_of_lt (hatVal_neg_of_lt hu hlt))
    · exact absurd h0 (ne_of_gt (hatVal_pos_of_gt hgt h2))
  · intro h
    rw [h]
    exact hatVal_uStar

end CFT.R2PhiHatCrossing
