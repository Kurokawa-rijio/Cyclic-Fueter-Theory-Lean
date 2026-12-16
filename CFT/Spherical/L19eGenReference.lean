/-
  命題帳 R2（地平線の分類）: R2-D3.4 —— L19e-gen の必要範囲の確定

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解に対する S ≡ 0 の排除（L19f-int）で使う
  判別式軌跡は、参照 RN のパラメータ (M₀, Q₀²) ごとに決まる。
  参照 (5/4, 1) では軌跡は因数分解して明示済み（L19e）だが、一般パラメータの
  軌跡（R2-D3.1）は爆発のため未実施だった。本モジュールは R2-D3.4 の判定を
  形式化する：実際の解に内在する (M₀, Q₀²) は存在せず、参照は欠陥の定義の
  自由な選択である。したがって一般形は不要で、固定参照 (5/4, 1) の軌跡で足りる。

  判定の内容（代数は sympy で厳密照合、検証スクリプト C1〜C10；
  帽子での値は Picard 数値解 `検証記録` で照合、診断）:
  - 帽子 (v = 0) では m = r/2、q² = (1−W²)² = r²（下の `cap_mass_eq_half`、
    `cap_charge_sq`）。参照プロファイル m₀(r) = M₀ − Q₀²/(2r) が r/2 に
    等しいのはちょうど r が地平面 r₊, r₋ のときだけで（`rn_mass_profile_eq_half_iff_horizon`）、
    区間上での一致はあり得ない。q² = Q₀² も帽子では r = Q₀ の 1 点だけ。
  - 角 (r = 1) で m・q² を合わせる参照は (M₀, Q₀²) = (1, 1) に限られ、
    これは極限的で（`corner_match_extremal`）、その対数微分は r = 1 で特異
    （`extremal_logderiv`）——角合わせの参照は帽子上で使えない。
  - 参照 (5/4, 1) の地平面 {2, 1/2} は帽子の r 値域の外にある
    （`capR_ne_horizons_of_mem_Ioo`：u ∈ (0,1) なら 1/2 < capR u ≤ 1 < 2）。
    すなわち (5/4, 1) は、g = rnLogDeriv が帽子全体で正則になるように
    選ばれた許容できる参照であり、L19f の箱定理の側条件
    capR u₀ ∉ {rp, rm} はこの評価で落ちる。
  - S(u, 0) = −1/r が任意の g, g' に対して成り立つこと
    （`CFT.WedgeDefectCapSlice.defectSource_cap_slice_eq`）と合わせると、
    帽子データは参照について何も語らない——参照は自由な選択である。
-/
import CFT.Spherical.WedgeHorizonDefectCapSlice
import CFT.Quantum.RNLogDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeDefectTransport CFT.WedgeDefectSource

namespace CFT.L19eGenRef

/-- RN 質量プロファイルと帽子質量 r/2 の差は二次式
    m₀(r) − r/2 = −(r² − 2M₀r + Q₀²)/(2r)。 -/
theorem rn_mass_profile_sub_half (M0 Q2 r : ℝ) (hr : r ≠ 0) :
    M0 - Q2 / (2 * r) - r / 2 = -(r ^ 2 - 2 * M0 * r + Q2) / (2 * r) := by
  field_simp
  ring

/-- m₀(r) = r/2 ⟺ r² − 2M₀r + Q₀² = 0（r ≠ 0）。 -/
theorem rn_mass_profile_eq_half_iff (M0 Q2 r : ℝ) (hr : r ≠ 0) :
    M0 - Q2 / (2 * r) = r / 2 ↔ r ^ 2 - 2 * M0 * r + Q2 = 0 := by
  constructor
  · intro h
    have h2 := rn_mass_profile_sub_half M0 Q2 r hr
    rw [h] at h2
    simp only [sub_self] at h2
    have hne : (2 : ℝ) * r ≠ 0 := mul_ne_zero two_ne_zero hr
    rcases div_eq_zero_iff.mp h2.symm with h6 | h6
    · exact neg_eq_zero.mp h6
    · exact absurd h6 hne
  · intro h
    have h2 := rn_mass_profile_sub_half M0 Q2 r hr
    rw [h] at h2
    simp only [neg_zero, zero_div] at h2
    exact sub_eq_zero.mp h2

/-- 二次式の地平面による因数分解。 -/
theorem quad_factor_horizons (rp rm r : ℝ) :
    r ^ 2 - 2 * ((rp + rm) / 2) * r + rp * rm = (r - rp) * (r - rm) := by
  ring

/-- m₀(r) = r/2 ⟺ r は地平面 r₊, r₋ のいずれか。したがって区間上での一致はない。 -/
theorem rn_mass_profile_eq_half_iff_horizon {rp rm r : ℝ} (hr : r ≠ 0) :
    (rp + rm) / 2 - (rp * rm) / (2 * r) = r / 2 ↔ r = rp ∨ r = rm := by
  rw [rn_mass_profile_eq_half_iff _ _ _ hr, quad_factor_horizons]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · left; exact sub_eq_zero.mp h1
    · right; exact sub_eq_zero.mp h1
  · rintro (rfl | rfl) <;> simp

/-- RN 関数 f の因数分解形（`CFT.RNExtremalZero.rnF` の表示）。 -/
theorem rn_f_factor {rp rm r : ℝ} (hr : r ≠ 0) :
    1 - 2 * ((rp + rm) / 2) / r + (rp * rm) / r ^ 2
      = (r - rp) * (r - rm) / r ^ 2 := by
  field_simp
  ring

/-- 帽子での実効電荷の二乗：q² = (1−W²)² = r²（sin² + cos² = 1）。 -/
theorem cap_charge_sq (u : ℝ) :
    (1 - CFT.Wedge.capW u ^ 2) ^ 2 = CFT.Wedge.capR u ^ 2 := by
  rw [CFT.WedgeDefectCapSlice.one_sub_capW_sq]

/-- 帽子電荷が参照電荷 Q₀² = 1 に等しければ capR = 1（帽子では r = 1 の角だけ）。 -/
theorem capR_eq_one_of_cap_charge_eq_one (u : ℝ)
    (h : (1 - CFT.Wedge.capW u ^ 2) ^ 2 = 1) : CFT.Wedge.capR u = 1 := by
  rw [cap_charge_sq] at h
  have hnn : 0 ≤ CFT.Wedge.capR u := by
    simp only [CFT.Wedge.capR]
    exact sq_nonneg _
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact h1
  · linarith

/-- capR ≤ 1（cos² ≤ 1）。 -/
theorem capR_le_one (u : ℝ) : CFT.Wedge.capR u ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
  simp only [CFT.Wedge.capR]
  linarith [sq_nonneg (Real.sin (u / Real.sqrt 2))]

/-- 帽子の r 値域の下界：u ∈ (0, 1) なら 1/2 < capR u。
    cos は [0, π] で狭義単調減少で、1/√2 < π/4 かつ cos(π/4) = 1/√2。 -/
theorem capR_gt_half_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    1 / 2 < CFT.Wedge.capR u := by
  have hsqrt2pos : (0 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_pos.mpr (by norm_num)
  have h43 : (4 : ℝ) / 3 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by linarith
  have h1s : (1 : ℝ) / Real.sqrt 2 < 3 / 4 := by
    rw [div_lt_iff₀ hsqrt2pos]
    linarith
  have hpi4 : (1 : ℝ) / Real.sqrt 2 < Real.pi / 4 := by
    have hpi := Real.pi_gt_three
    linarith
  have hsqrt : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hsqrt2pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
      show Real.sqrt 2 * Real.sqrt 2 = Real.sqrt 2 ^ 2 by ring,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hmem1 : (1 : ℝ) / Real.sqrt 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [h1s, Real.pi_gt_three]⟩
  have hmem2 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos : Real.cos (Real.pi / 4) < Real.cos (1 / Real.sqrt 2) :=
    Real.strictAntiOn_cos hmem1 hmem2 hpi4
  rw [Real.cos_pi_div_four, ← hsqrt] at hcos
  -- hcos : 1/√2 < cos(1/√2)
  have hcospos : (0 : ℝ) < Real.cos (1 / Real.sqrt 2) := by
    have hp : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  have hu0 : (0 : ℝ) ≤ u / Real.sqrt 2 :=
    div_nonneg hu.1.le (Real.sqrt_nonneg 2)
  have hu1 : u / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := by
    rw [div_le_div_iff_of_pos_right hsqrt2pos]
    exact hu.2.le
  have hmemU : u / Real.sqrt 2 ∈ Set.Icc 0 Real.pi :=
    ⟨hu0, by linarith [hu1, h1s, Real.pi_gt_three]⟩
  have hmono : Real.cos (1 / Real.sqrt 2) ≤ Real.cos (u / Real.sqrt 2) :=
    Real.strictAntiOn_cos.antitoneOn hmemU hmem1 hu1
  have hsq : (1 / Real.sqrt 2) ^ 2 < Real.cos (1 / Real.sqrt 2) ^ 2 := by
    have h1 : (0 : ℝ) < Real.cos (1 / Real.sqrt 2) - 1 / Real.sqrt 2 :=
      sub_pos.mpr hcos
    have h2 : (0 : ℝ) < Real.cos (1 / Real.sqrt 2) + 1 / Real.sqrt 2 := by
      have hp : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      linarith
    have h3 := mul_pos h1 h2
    nlinarith [h3]
  have hsq2 : Real.cos (1 / Real.sqrt 2) ^ 2 ≤ Real.cos (u / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ hcospos.le hmono 2
  have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [CFT.Wedge.capR]
  rw [← hhalf]
  exact lt_of_lt_of_le hsq hsq2

/-- 参照 (5/4, 1) は地平面 r₊ = 2、r₋ = 1/2 に対応する。 -/
theorem ref541_horizons :
    (2 + 1 / 2 : ℝ) / 2 = 5 / 4 ∧ (2 : ℝ) * (1 / 2) = 1 := by
  norm_num

/-- 参照 (5/4, 1) の地平面は帽子の r 値域の外：u ∈ (0, 1) なら capR u ≠ 2 かつ ≠ 1/2。 -/
theorem capR_ne_horizons_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    CFT.Wedge.capR u ≠ 2 ∧ CFT.Wedge.capR u ≠ 1 / 2 := by
  have hgt := capR_gt_half_of_mem_Ioo hu
  have hle := capR_le_one u
  exact ⟨ne_of_lt (by linarith), ne_of_gt hgt⟩

/-- 角で質量・電荷を合わせる参照は極限的：m₀(1) = 1/2 かつ Q₀² = 1 なら
    M₀ = 1 で M₀² − Q₀² = 0（地平面は重根 r₊ = r₋ = 1）。 -/
theorem corner_match_extremal {M0 Q2 : ℝ} (hm : M0 - Q2 / 2 = 1 / 2) (hq : Q2 = 1) :
    M0 = 1 ∧ M0 ^ 2 - Q2 = 0 := by
  subst hq
  have hM : M0 = 1 := by linarith
  exact ⟨hM, by rw [hM]; norm_num⟩

/-- 極限 RN の対数微分は r = 1 で特異：g(r) = 2/(r(r−1))。 -/
theorem extremal_logderiv {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    CFT.RNLogDeriv.rnLogDeriv 1 1 r = 2 / (r * (r - 1)) := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  simp only [CFT.RNLogDeriv.rnLogDeriv]
  field_simp
  ring

/-- 帽子でのミスナー–シャープ質量：Dv r = 0（光線 ODE の一意性）より m = r/2。
    ここでの表示は `検証記録` §1.1 の m = (r/2)(1 + 2 r_u r_v/Ω)。 -/
theorem cap_mass_eq_half {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    F.r u 0 / 2 * (1 + 2 * CFT.Wedge.Du F.r u 0 * CFT.Wedge.Dv F.r u 0 / F.Om u 0)
      = F.r u 0 / 2 := by
  have hrv : CFT.Wedge.Dv F.r u 0 = 0 :=
    CFT.E2.e2_ray_rv_eq_zero hEv hData hRv u hu
  rw [hrv]
  ring

end CFT.L19eGenRef
