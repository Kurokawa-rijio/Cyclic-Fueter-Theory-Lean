/-
  命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段：

  **c の内部成長の評価（第一段：帽子面での Dv W の明示形と下界）**。
  前段までで、m の明示式 `rProduct_ge_of_DW_sq_ge` に入る定数のうち
  c'・M・ω は特性データ面とその帯の上で切り出したが、c = (Dv W)² の
  正の下界は首面で Dv W = 0 のため出なかった。ここでは c の内部成長の
  第一段として、帽子面での Dv W の明示形を証明する。

  帽子（v = 0）では Ω = cos²(u/√2)、W = sin(u/√2)、r = cos²(u/√2) なので、
  W の発展方程式の右辺は
    Duv W(u, 0) = rhsW(Ω, W, r) = (1/2)·sin(u/√2)
  になる（(1−W²) = cos² と r² = cos⁴ の相殺による）。したがって
  s(u) := Dv W(u, 0) は s′ = (1/2)·sin(u/√2) をみたし、角での初期値
  s(0) = 0（首面で W ≡ 0）と微積分の基本定理から
    Dv W(u, 0) = (√2/2)·(1 − cos(u/√2))
  が従う。u ∈ (0, a) ではこれは正であり、[u₀, a] 上では u₀ での値で
  下から抑えられる。すなわち c は帽子面では
    c = ((√2/2)·(1 − cos(u₀/√2)))² > 0
  と取れる。内部の帯への拡張は次の段（連続性による）で行う。

  残りは、c の内部の帯への拡張と、ρ そのものの構成である。
  恒等式の定数は sympy による明示計算（`/tmp/check_dvW.py`）でも照合済み。
-/
import CFT.Spherical.WedgeCornerConditions
import CFT.Spherical.WedgeUniqueness

open Real Set Filter Topology
open MeasureTheory intervalIntegral
open scoped Interval Topology
open CFT.Wedge CFT.WedgeUniq CFT.WedgeCorner

namespace CFT.WedgeDvWGrowth

/-- √2 の正値性（繰り返し使う）。 -/
theorem sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

/-- √2 の二乗は 2。 -/
theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- a < π/√2 なら a/√2 < π/2。 -/
theorem div_sqrt_two_lt_pi_div_two {a : ℝ} (ha2 : a < Real.pi / Real.sqrt 2) :
    a / Real.sqrt 2 < Real.pi / 2 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := sqrt_two_sq
  rw [div_lt_iff₀ hsqrt]
  have hEq : Real.pi / 2 * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    rw [eq_div_iff (ne_of_gt hsqrt)]
    calc Real.pi / 2 * Real.sqrt 2 * Real.sqrt 2
        = Real.pi / 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = Real.pi / 2 * 2 := by rw [hsq]
      _ = Real.pi := by ring
  rw [hEq]
  exact ha2

/-- 帽子データは a < π/√2 の範囲で cos(u/√2) > 0。 -/
theorem cos_pos_of_mem_Icc {a u : ℝ} (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Icc (0 : ℝ) a) : 0 < Real.cos (u / Real.sqrt 2) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have harg : u / Real.sqrt 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have h0 : (0 : ℝ) ≤ u / Real.sqrt 2 := div_nonneg hu.1 hsqrt.le
      linarith [Real.pi_pos]
    · have h1 : u / Real.sqrt 2 ≤ a / Real.sqrt 2 :=
        (div_le_div_iff_of_pos_right hsqrt).mpr hu.2
      exact lt_of_le_of_lt h1 (div_sqrt_two_lt_pi_div_two ha2)
  exact Real.cos_pos_of_mem_Ioo harg

/-- 帽子の内部では sin(u/√2) > 0。 -/
theorem sin_pos_of_mem_Ioo {a u : ℝ} (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Ioo (0 : ℝ) a) : 0 < Real.sin (u / Real.sqrt 2) := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos hu.1 hsqrt
  · have h1 : u / Real.sqrt 2 < Real.pi / 2 := by
      have hle : u / Real.sqrt 2 ≤ a / Real.sqrt 2 :=
        (div_le_div_iff_of_pos_right hsqrt).mpr hu.2.le
      exact lt_of_le_of_lt hle (div_sqrt_two_lt_pi_div_two ha2)
    linarith [Real.pi_pos]

/-- 帽子の内部では cos(u/√2) < 1。 -/
theorem cos_lt_one_of_mem_Ioo {a u : ℝ} (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Ioo (0 : ℝ) a) : Real.cos (u / Real.sqrt 2) < 1 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hy : u / Real.sqrt 2 ∈ Icc (0 : ℝ) Real.pi := by
    constructor
    · exact div_nonneg hu.1.le hsqrt.le
    · have h1 : u / Real.sqrt 2 < Real.pi / 2 := by
        have hle : u / Real.sqrt 2 ≤ a / Real.sqrt 2 :=
          (div_le_div_iff_of_pos_right hsqrt).mpr hu.2.le
        exact lt_of_le_of_lt hle (div_sqrt_two_lt_pi_div_two ha2)
      linarith [Real.pi_pos]
  have h := Real.strictAntiOn_cos hx hy (div_pos hu.1 hsqrt)
  rwa [Real.cos_zero] at h

/-- 帽子面での W の発展方程式の右辺は (1/2)·sin(u/√2)（相殺による）。 -/
theorem rhsW_cap_eq {F : WedgeFields} {a u : ℝ}
    (hdata : HasWedgeData F) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Icc (0 : ℝ) a) :
    rhsW (F.Om u 0) (F.W u 0) (F.r u 0)
      = (1 / 2 : ℝ) * Real.sin (u / Real.sqrt 2) := by
  have hcos : (0 : ℝ) < Real.cos (u / Real.sqrt 2) := cos_pos_of_mem_Icc ha2 hu
  have h1 : 1 - (Real.sin (u / Real.sqrt 2)) ^ 2
      = (Real.cos (u / Real.sqrt 2)) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
    linarith [h]
  unfold rhsW
  rw [(hdata.1 u).2.1, (hdata.1 u).2.2, (hdata.1 u).1]
  simp only [capOm, capW, capR]
  rw [h1]
  field_simp [pow_ne_zero 2 hcos.ne']
  ring

/-- 帽子面での Duv W の明示形。 -/
theorem Duv_W_cap_eq {F : WedgeFields} {a u : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Icc (0 : ℝ) a) :
    Duv F.W u 0 = (1 / 2 : ℝ) * Real.sin (u / Real.sqrt 2) := by
  rw [(heq u 0).2.2, rhsW_cap_eq hdata ha2 hu]

/-- 帽子の内部では Duv W > 0。 -/
theorem Duv_W_cap_pos {F : WedgeFields} {a u : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (ha2 : a < Real.pi / Real.sqrt 2) (hu : u ∈ Ioo (0 : ℝ) a) :
    0 < Duv F.W u 0 := by
  rw [Duv_W_cap_eq heq hdata ha2 ⟨hu.1.le, hu.2.le⟩]
  exact mul_pos (by norm_num) (sin_pos_of_mem_Ioo ha2 hu)

/-- (1/2)·sin(s/√2) の原始関数 −(√2/2)·cos(s/√2) の微分公式。 -/
theorem hasDerivAt_antideriv_DuvW (s : ℝ) :
    HasDerivAt (fun t => -(Real.sqrt 2 / 2) * Real.cos (t / Real.sqrt 2))
      ((1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2)) s := by
  have hlin : HasDerivAt (fun t => t / Real.sqrt 2) (1 / Real.sqrt 2) s := by
    simpa using (hasDerivAt_id s).div_const (Real.sqrt 2)
  have hcos : HasDerivAt (fun t => Real.cos (t / Real.sqrt 2))
      (-Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2)) s := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (s / Real.sqrt 2)).comp s hlin
  have hmul := hcos.const_mul (-(Real.sqrt 2 / 2))
  have h1d : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt sqrt_two_pos
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := sqrt_two_sq
    rw [div_eq_iff hne, div_mul_eq_mul_div,
      eq_div_iff (show (2 : ℝ) ≠ 0 by norm_num), hsq]
    norm_num
  have hval : -(Real.sqrt 2 / 2) * (-Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2))
      = (1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2) := by
    rw [h1d]
    linear_combination (Real.sin (s / Real.sqrt 2) / 4) * sqrt_two_sq
  rw [hval] at hmul
  exact hmul

/-- 帽子面での Dv W の明示形：Dv W(u, 0) = (√2/2)·(1 − cos(u/√2))。 -/
theorem Dv_W_cap_eq {F : WedgeFields} {a b u : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hC2W : C2On a b F.W) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Icc (0 : ℝ) a) (hv0 : (0 : ℝ) ∈ Icc (0 : ℝ) b) :
    Dv F.W u 0 = (Real.sqrt 2 / 2) * (1 - Real.cos (u / Real.sqrt 2)) := by
  have hu0 : (0 : ℝ) ≤ u := hu.1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun t => Dv F.W t 0)
        ((1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2)) s := by
    intro s hs
    rw [Set.uIcc_of_le hu0] at hs
    have hs' : s ∈ Icc (0 : ℝ) a := ⟨hs.1, hs.2.trans hu.2⟩
    have h1 : HasDerivAt (fun t => Dv F.W t 0) (Duv F.W s 0) s :=
      hC2W.deriv_uv_u s hs' 0 hv0
    rw [Duv_W_cap_eq heq hdata ha2 hs'] at h1
    exact h1
  have hint : IntervalIntegrable (fun s => (1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2))
      volume 0 u :=
    ((continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.div_const _)))).intervalIntegrable 0 u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG : ∫ s in (0 : ℝ)..u, (1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2)
      = (Real.sqrt 2 / 2) * (1 - Real.cos (u / Real.sqrt 2)) := by
    have hderivG : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun t => -(Real.sqrt 2 / 2) * Real.cos (t / Real.sqrt 2))
          ((1 / 2 : ℝ) * Real.sin (s / Real.sqrt 2)) s :=
      fun s _ => hasDerivAt_antideriv_DuvW s
    have hFTCG := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG hint
    rw [hFTCG]
    simp only [zero_div, Real.cos_zero]
    ring
  rw [hG, data_W_v hdata] at hFTC
  linarith [hFTC]

/-- 帽子の内部では Dv W > 0。 -/
theorem Dv_W_cap_pos {F : WedgeFields} {a b u : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hC2W : C2On a b F.W) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Ioo (0 : ℝ) a) (hv0 : (0 : ℝ) ∈ Icc (0 : ℝ) b) :
    0 < Dv F.W u 0 := by
  rw [Dv_W_cap_eq heq hdata hC2W ha2 ⟨hu.1.le, hu.2.le⟩ hv0]
  have hcos1 : Real.cos (u / Real.sqrt 2) < 1 := cos_lt_one_of_mem_Ioo ha2 hu
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := div_pos sqrt_two_pos (by norm_num)
  exact mul_pos hpos (by linarith)

/-- 帽子面での Dv W の下界：[u₀, a] 上では u₀ での値で下から抑えられる。 -/
theorem Dv_W_cap_ge {F : WedgeFields} {a b u u₀ : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hC2W : C2On a b F.W) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) a) (hu : u ∈ Icc u₀ a)
    (hv0 : (0 : ℝ) ∈ Icc (0 : ℝ) b) :
    (Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2)) ≤ Dv F.W u 0 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := sqrt_two_pos
  rw [Dv_W_cap_eq heq hdata hC2W ha2 ⟨hu₀.1.trans hu.1, hu.2⟩ hv0]
  have hcos : Real.cos (u / Real.sqrt 2) ≤ Real.cos (u₀ / Real.sqrt 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg hu₀.1 hsqrt.le)
      (by
        have hle : u / Real.sqrt 2 ≤ a / Real.sqrt 2 :=
          (div_le_div_iff_of_pos_right hsqrt).mpr hu.2
        have hlt := div_sqrt_two_lt_pi_div_two ha2
        linarith [Real.pi_pos])
      ((div_le_div_iff_of_pos_right hsqrt).mpr hu.1)
  have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := div_nonneg hsqrt.le (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) hpos

/-- 帽子面での (Dv W)² の下界：c = ((√2/2)·(1 − cos(u₀/√2)))²。 -/
theorem DvW_sq_cap_ge {F : WedgeFields} {a b u u₀ : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hC2W : C2On a b F.W) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) a) (hu : u ∈ Icc u₀ a)
    (hv0 : (0 : ℝ) ∈ Icc (0 : ℝ) b) :
    ((Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2))) ^ 2
      ≤ (Dv F.W u 0) ^ 2 := by
  have hge := Dv_W_cap_ge heq hdata hC2W ha2 hu₀ hu hv0
  have hnn : (0 : ℝ) ≤ (Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2)) := by
    have hle : Real.cos (u₀ / Real.sqrt 2) ≤ 1 := Real.cos_le_one _
    have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 :=
      div_nonneg sqrt_two_pos.le (by norm_num)
    exact mul_nonneg hpos (by linarith)
  exact pow_le_pow_left₀ hnn hge 2

/-- 帽子面での定数 c は u₀ > 0 なら正。 -/
theorem DvW_sq_cap_pos_const {a u₀ : ℝ} (ha2 : a < Real.pi / Real.sqrt 2)
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) a) :
    0 < ((Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2))) ^ 2 := by
  have hcos1 : Real.cos (u₀ / Real.sqrt 2) < 1 := cos_lt_one_of_mem_Ioo ha2 hu₀
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := div_pos sqrt_two_pos (by norm_num)
  have h : (0 : ℝ) < (Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2)) :=
    mul_pos hpos (by linarith)
  exact pow_pos h 2

/-- まとめ：帽子面での (Dv W)² の正の下界 c の明示値。 -/
theorem cap_DvW_constants {F : WedgeFields} {a b u₀ : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hC2W : C2On a b F.W) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) a) (hv0 : (0 : ℝ) ∈ Icc (0 : ℝ) b) :
    0 < ((Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2))) ^ 2
      ∧ ∀ u ∈ Icc u₀ a,
        ((Real.sqrt 2 / 2) * (1 - Real.cos (u₀ / Real.sqrt 2))) ^ 2
          ≤ (Dv F.W u 0) ^ 2 :=
  ⟨DvW_sq_cap_pos_const ha2 hu₀,
   fun u hu => DvW_sq_cap_ge heq hdata hC2W ha2 ⟨hu₀.1.le, hu₀.2.le⟩ hu hv0⟩

end CFT.WedgeDvWGrowth
