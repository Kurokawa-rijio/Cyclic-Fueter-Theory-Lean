/-
  命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段：

  **m の定量的な評価の実際のくさび解への適用（第一段：特性データ面での
  定数の切り出し）**。前段（`WedgeHorizonRProductQuant`）では
  r_u·r_v ≥ (4·c·c'/M²)·(u₀·v₀)·ω² という m の明示式を、W の微分の二乗の
  下界 c・c'、r·Ω の上界 M、Ω の下界 ω を仮定した形で得た。ここでは
  その三つの定数のうち c'・M・ω を、特性データから明示値で切り出す。

  帽子（v = 0）では、u ∈ [0, a]、0 < a < π/√2 のもとで
    (Du W(u, 0))² ≥ cos²(a/√2)/2 （c' = cos²(a/√2)/2）、
    r(u, 0)·Ω(u, 0) = cos⁴(u/√2) ≤ 1 （M = 1）、
    Ω(u, 0) = cos²(u/√2) ≥ cos²(a/√2) （ω = cos²(a/√2)）
  が成り立つ。鍵は capW(u) = sin(u/√2) の微分公式
  Du W(u, 0) = cos(u/√2)/√2 と、cos の [0, π/2] 上での単調減少である。

  首（u = 0）では r·Ω = neckOm v = sech²(v/√2) ≤ 1（M = 1）であり、
  Ω(0, v) ≥ sech²(b/√2)（v ∈ [0, b]）も成り立つ。ただし首面では
  W ≡ 0 なので Dv W(0, v) = 0 であり、(Dv W)² の正の下界 c は
  データ面からは出ない。c は内部での Dv W の成長から出す必要があり、
  それが次の段以降の課題である（この段ではその障害を明示する）。

  残りは、これらのデータ面での定数を角から離れた部分長方形上の
  一様な評価へ広げること（連続性による拡張と、c については内部成長の
  評価）と、ρ そのものの構成である。
-/
import CFT.Spherical.WedgeCornerConditions

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeCorner

namespace CFT.WedgeRProductDataBounds

/-- a/√2 < π/2 の言い換え（a < π/√2 から）。 -/
theorem div_sqrt_two_lt_pi_div_two {a : ℝ} (ha2 : a < Real.pi / Real.sqrt 2) :
    a / Real.sqrt 2 < Real.pi / 2 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_lt_iff₀ hsqrt]
  have hEq : Real.pi / 2 * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    rw [eq_div_iff (ne_of_gt hsqrt)]
    calc Real.pi / 2 * Real.sqrt 2 * Real.sqrt 2
        = Real.pi / 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = Real.pi / 2 * 2 := by rw [hsq]
      _ = Real.pi := by ring
  rw [hEq]
  exact ha2

/-- cos² は [0, π/2] 上で単調減少する（cos の単調減少と非負性による）。 -/
theorem cos_sq_antitone {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi / 2) (hxy : x ≤ y) :
    (Real.cos y) ^ 2 ≤ (Real.cos x) ^ 2 := by
  have hcos : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]) hxy
  have hnonneg : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy⟩
  exact pow_le_pow_left₀ hnonneg hcos 2

/-- capW の微分公式：deriv capW u = cos(u/√2)/√2。 -/
theorem deriv_capW (u : ℝ) :
    deriv capW u = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have h := (hasDerivAt_sin (u / Real.sqrt 2)).comp u hlin
  have hderiv := h.deriv
  simpa only [capW, Function.comp_def, mul_one_div] using hderiv

/-- 帽子面での W の u 微分の明示形。 -/
theorem Du_W_cap {F : WedgeFields} (hdata : HasWedgeData F) (u : ℝ) :
    Du F.W u 0 = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  show deriv (fun u' => F.W u' 0) u = _
  rw [slice_W_cap hdata]
  exact deriv_capW u

/-- 帽子面での (Du W)² の下界：c' = cos²(a/√2)/2。 -/
theorem DuW_sq_cap_ge {F : WedgeFields} (hdata : HasWedgeData F) {a u : ℝ}
    (ha : 0 < a) (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Icc (0:ℝ) a) :
    (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 ≤ (Du F.W u 0) ^ 2 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle : (Real.cos (a / Real.sqrt 2)) ^ 2 ≤ (Real.cos (u / Real.sqrt 2)) ^ 2 := by
    apply cos_sq_antitone
    · exact div_nonneg hu.1 hsqrt.le
    · exact (div_sqrt_two_lt_pi_div_two ha2).le
    · exact (div_le_div_iff_of_pos_right hsqrt).mpr hu.2
  rw [Du_W_cap hdata]
  have hEq : (Real.cos (u / Real.sqrt 2) / Real.sqrt 2) ^ 2
      = (Real.cos (u / Real.sqrt 2)) ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hEq]
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr hle

/-- 帽子面での r·Ω の明示形：cos⁴(u/√2)。 -/
theorem rOm_cap_eq {F : WedgeFields} (hdata : HasWedgeData F) (u : ℝ) :
    F.r u 0 * F.Om u 0 = (Real.cos (u / Real.sqrt 2)) ^ 4 := by
  have hr := (hdata.1 u).1
  have hOm := (hdata.1 u).2.1
  rw [hr, hOm]
  simp only [capR, capOm]
  ring

/-- 帽子面での r·Ω の上界：M = 1。 -/
theorem rOm_cap_le_one {F : WedgeFields} (hdata : HasWedgeData F) (u : ℝ) :
    F.r u 0 * F.Om u 0 ≤ 1 := by
  rw [rOm_cap_eq hdata]
  have hcos2 : (Real.cos (u / Real.sqrt 2)) ^ 2 ≤ 1 := by
    have h1 := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
    have h2 : (0:ℝ) ≤ Real.sin (u / Real.sqrt 2) ^ 2 := sq_nonneg _
    linarith
  have h4 : (Real.cos (u / Real.sqrt 2)) ^ 4
      = ((Real.cos (u / Real.sqrt 2)) ^ 2) ^ 2 := by ring
  rw [h4]
  have hle := pow_le_pow_left₀ (sq_nonneg _) hcos2 2
  simpa using hle

/-- 帽子面での Ω の下界：ω = cos²(a/√2)。 -/
theorem Om_cap_ge {F : WedgeFields} (hdata : HasWedgeData F) {a u : ℝ}
    (ha : 0 < a) (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Icc (0:ℝ) a) :
    (Real.cos (a / Real.sqrt 2)) ^ 2 ≤ F.Om u 0 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hOm := (hdata.1 u).2.1
  rw [hOm]
  simp only [capOm]
  apply cos_sq_antitone
  · exact div_nonneg hu.1 hsqrt.le
  · exact (div_sqrt_two_lt_pi_div_two ha2).le
  · exact (div_le_div_iff_of_pos_right hsqrt).mpr hu.2

/-- 帽子面での Ω の正値性（下界が正であることによる）。 -/
theorem Om_cap_pos {F : WedgeFields} (hdata : HasWedgeData F) {a u : ℝ}
    (ha : 0 < a) (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Icc (0:ℝ) a) :
    0 < F.Om u 0 := by
  have hge := Om_cap_ge hdata ha ha2 hu
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : 0 < Real.cos (a / Real.sqrt 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hpos : (0:ℝ) < a / Real.sqrt 2 := div_pos ha hsqrt
      linarith [Real.pi_pos]
    · exact div_sqrt_two_lt_pi_div_two ha2
  have hsq : (0:ℝ) < (Real.cos (a / Real.sqrt 2)) ^ 2 := by positivity
  linarith

/-- 首面での W の v 微分は 0（W ≡ 0 による）。 -/
theorem Dv_W_neck {F : WedgeFields} (hdata : HasWedgeData F) (v : ℝ) :
    Dv F.W 0 v = 0 := by
  show deriv (fun v' => F.W 0 v') v = 0
  rw [slice_W_neck hdata]
  simp

/-- 首面での (Dv W)² は 0：c の正の下界は首のデータからは出ない。 -/
theorem DvW_sq_neck_eq_zero {F : WedgeFields} (hdata : HasWedgeData F) (v : ℝ) :
    (Dv F.W 0 v) ^ 2 = 0 := by
  rw [Dv_W_neck hdata]
  simp

/-- 首面では (Dv W)² の正の下界は存在しない（c の障害の明示）。 -/
theorem no_pos_lower_bound_DvW_neck {F : WedgeFields} (hdata : HasWedgeData F)
    (v : ℝ) {c : ℝ} (hc : 0 < c) : ¬ c ≤ (Dv F.W 0 v) ^ 2 := by
  rw [DvW_sq_neck_eq_zero hdata]
  exact not_le.mpr hc

/-- 首面での r·Ω の明示形：sech²(v/√2)。 -/
theorem rOm_neck_eq {F : WedgeFields} (hdata : HasWedgeData F) (v : ℝ) :
    F.r 0 v * F.Om 0 v = ((Real.cosh (v / Real.sqrt 2)) ^ 2)⁻¹ := by
  have hr := (hdata.2 v).1
  have hOm := (hdata.2 v).2.1
  rw [hr, hOm]
  simp [neckOm]

/-- 首面での r·Ω の上界：M = 1。 -/
theorem rOm_neck_le_one {F : WedgeFields} (hdata : HasWedgeData F) (v : ℝ) :
    F.r 0 v * F.Om 0 v ≤ 1 := by
  rw [rOm_neck_eq hdata]
  have h1 : (1:ℝ) ≤ (Real.cosh (v / Real.sqrt 2)) ^ 2 := by
    have hcosh := Real.one_le_cosh (v / Real.sqrt 2)
    calc (1:ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (Real.cosh (v / Real.sqrt 2)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hcosh 2
  exact inv_le_one_of_one_le₀ h1

/-- 首面での Ω の下界：ω = sech²(b/√2)（v ∈ [0, b]）。 -/
theorem Om_neck_ge {F : WedgeFields} (hdata : HasWedgeData F) {b v : ℝ}
    (hb : 0 ≤ b) (hv : v ∈ Icc (0:ℝ) b) :
    ((Real.cosh (b / Real.sqrt 2)) ^ 2)⁻¹ ≤ F.Om 0 v := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hOm := (hdata.2 v).2.1
  rw [hOm]
  simp only [neckOm]
  have hle : Real.cosh (v / Real.sqrt 2) ≤ Real.cosh (b / Real.sqrt 2) := by
    apply Real.cosh_strictMonoOn.monotoneOn
    · exact Set.mem_Ici.mpr (div_nonneg hv.1 hsqrt.le)
    · exact Set.mem_Ici.mpr (div_nonneg hb hsqrt.le)
    · exact (div_le_div_iff_of_pos_right hsqrt).mpr hv.2
  have hpos : (0:ℝ) < (Real.cosh (v / Real.sqrt 2)) ^ 2 := by positivity
  have hle2 : (Real.cosh (v / Real.sqrt 2)) ^ 2 ≤ (Real.cosh (b / Real.sqrt 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hle 2
  exact inv_anti₀ hpos hle2

/-- まとめ：帽子面での三つの定数 c'・M・ω の明示値。 -/
theorem cap_constants {F : WedgeFields} (hdata : HasWedgeData F) {a u : ℝ}
    (ha : 0 < a) (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Icc (0:ℝ) a) :
    (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 ≤ (Du F.W u 0) ^ 2
      ∧ F.r u 0 * F.Om u 0 ≤ 1
      ∧ (Real.cos (a / Real.sqrt 2)) ^ 2 ≤ F.Om u 0 := by
  exact ⟨DuW_sq_cap_ge hdata ha ha2 hu, rOm_cap_le_one hdata u,
    Om_cap_ge hdata ha ha2 hu⟩

end CFT.WedgeRProductDataBounds
