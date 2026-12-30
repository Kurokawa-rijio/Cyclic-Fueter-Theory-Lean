/-
  XI.7-B の 1 段目:Prasad–Sommerfield 解の動径関数 W = x/sinh x、h = coth x − 1/x の、中心と遠方

  E_k(s) = Σ_n sⁿ/(2n + k)!、T = E_1 とおく。T(x²) = sinh x / x なので
    W(x) = 1/T(x²)、h(x) = 2x T'(x²)/T(x²)
  と書ける。T はどこでも滑らかで s ≥ 0 で T ≥ 1 だから、W と h は x = 0 も含めて ℝ 全体で滑らかである。

  定理:
    * serE_contDiff, serE_shift:E_k は滑らか、E_1(s) = 1 + s E_3(s)
    * psW_eq, psh_eq:x ≠ 0 で W = x/sinh x、h = coth x − 1/x
    * psW_contDiff, psh_contDiff:ℝ 全体で C^∞
    * psW_deriv, psh_deriv:Bogomolny の方程式 W' = −W h(すべての x)、x² h' = 1 − W²(すべての x)
      (2 本目は x = 0 では h'(0) について何も言わない。x ≠ 0 での形 h' = (1 − W²)/x² が psh_hasDerivAt)
    * ps_centre:W(0) = 1、h(0) = 0。psh_deriv_zero:h'(0) = 1/3
    * psW_tendsto, psh_tendsto:x → ∞ で W → 0、h → 1
    * ps_bounds:x > 0 で 0 < W < 1、0 < h < 1、1 − 1/x < h

  断り:平坦な空間で Higgs のポテンシャルが 0 のとき(BPS の極限)の動径関数だけを扱う。3 次元の場としての滑らかさと
  1 階の Bogomolny の方程式は次の段(MonopoleField)。重力は入っていない。
-/
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.PsMonopole

open Filter Topology Set
open scoped Nat ContDiff

/-! ### 級数 E_k -/

/-- 係数 1/(2n + k)! -/
noncomputable def coE (k n : ℕ) : ℝ := (((2 * n + k)! : ℕ) : ℝ)⁻¹

theorem coE_pos (k n : ℕ) : 0 < coE k n := by unfold coE; positivity

/-- E_k(s) = Σ_n sⁿ/(2n + k)! -/
noncomputable def serE (k : ℕ) (s : ℝ) : ℝ := (FormalMultilinearSeries.ofScalars ℝ (coE k)).sum s

theorem coE_radius (k : ℕ) : (FormalMultilinearSeries.ofScalars ℝ (coE k)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ _
    (Eventually.of_forall fun n => (coE_pos k n).ne') ?_
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have e : ((2 * (n + 1) + k)! : ℝ) = (2 * n + k + 2) * (2 * n + k + 1) * ((2 * n + k)! : ℝ) := by
    rw [show 2 * (n + 1) + k = (2 * n + k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf : (0 : ℝ) < ((2 * n + k)! : ℝ) := by positivity
  rw [Real.norm_of_nonneg (coE_pos k _).le, Real.norm_of_nonneg (coE_pos k _).le]
  unfold coE
  rw [Nat.succ_eq_add_one, e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : ((2 * (n : ℝ) + k + 2) * (2 * n + k + 1) * ((2 * n + k)! : ℝ))⁻¹
      = ((2 * (n : ℝ) + k + 2) * (2 * n + k + 1))⁻¹ * ((2 * n + k)! : ℝ)⁻¹ := by
    rw [mul_inv]
  rw [h3, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem serE_ball (k : ℕ) :
    HasFPowerSeriesOnBall (serE k) (FormalMultilinearSeries.ofScalars ℝ (coE k)) 0 ⊤ := by
  have h := (FormalMultilinearSeries.ofScalars ℝ (coE k)).hasFPowerSeriesOnBall
    (by rw [coE_radius]; exact ENNReal.zero_lt_top)
  rwa [coE_radius] at h

theorem serE_hasSum (k : ℕ) (s : ℝ) : HasSum (fun n => coE k n * s ^ n) (serE k s) := by
  have h := (serE_ball k).hasSum (y := s) (by simp)
  rw [zero_add] at h
  have e : (fun n => coE k n * s ^ n)
      = fun n => (FormalMultilinearSeries.ofScalars ℝ (coE k)) n fun _ => s := by
    funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [e]; exact h

/-- E_k は滑らか -/
theorem serE_contDiff (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (serE k) := by
  refine AnalyticOnNhd.contDiff fun s _ => (serE_ball k).analyticOnNhd s (by simp)

theorem serE_zero (k : ℕ) : serE k 0 = coE k 0 := by
  have h := (serE_hasSum k 0).unique (hasSum_single 0 fun n hn => by simp [hn])
  simpa using h

/-- E_k(s) = 1/k! + s E_{k+2}(s) -/
theorem serE_shift (k : ℕ) (s : ℝ) : serE k s = coE k 0 + s * serE (k + 2) s := by
  have h1 := serE_hasSum k s
  have h2 := (serE_hasSum (k + 2) s).mul_left s
  have h3 : HasSum (fun n => coE k (n + 1) * s ^ (n + 1)) (s * serE (k + 2) s) := by
    have e : (fun n => coE k (n + 1) * s ^ (n + 1)) = fun n => s * (coE (k + 2) n * s ^ n) := by
      funext n
      rw [show coE k (n + 1) = coE (k + 2) n by
        unfold coE; rw [show 2 * (n + 1) + k = 2 * n + (k + 2) by ring]]
      ring
    rw [e]; exact h2
  have h4 := (hasSum_nat_add_iff' (f := fun n => coE k n * s ^ n) 1).mpr h1
  have h5 := h3.unique h4
  simp at h5
  linarith

/-- s ≥ 0 では E_k(s) は最初の項以上 -/
theorem serE_ge (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : coE k 0 ≤ serE k s := by
  have h := le_hasSum (serE_hasSum k s) 0 fun n _ => mul_nonneg (coE_pos k n).le (pow_nonneg hs n)
  simpa using h

/-- sinh x = x T(x²) -/
theorem sinh_eq (x : ℝ) : Real.sinh x = x * serE 1 (x ^ 2) := by
  have h1 := Real.hasSum_sinh x
  have h2 := (serE_hasSum 1 (x ^ 2)).mul_left x
  have e : (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
      = fun n => x * (coE 1 n * (x ^ 2) ^ n) := by
    funext n
    unfold coE
    rw [← pow_mul, pow_succ]; ring
  rw [← e] at h2
  exact h1.unique h2

theorem T_ge {s : ℝ} (hs : 0 ≤ s) : 1 + s / 6 ≤ serE 1 s := by
  have h1 := serE_shift 1 s
  have h3 := serE_ge 3 hs
  have e1 : coE 1 0 = 1 := by simp [coE]
  have e3 : coE 3 0 = 1 / 6 := by simp [coE, Nat.factorial]
  rw [e1] at h1
  rw [e3] at h3
  nlinarith

theorem T_pos {s : ℝ} (hs : 0 ≤ s) : 0 < serE 1 s := by
  have := T_ge hs
  linarith [div_nonneg hs (by norm_num : (0 : ℝ) ≤ 6)]

theorem T_sq_ne (x : ℝ) : serE 1 (x ^ 2) ≠ 0 := (T_pos (sq_nonneg x)).ne'

theorem T_hasDerivAt (s : ℝ) : HasDerivAt (serE 1) (deriv (serE 1) s) s :=
  ((serE_contDiff 1 (n := 1)).differentiable le_rfl s).hasDerivAt

theorem T_deriv_contDiff : ContDiff ℝ ∞ (deriv (serE 1)) :=
  ((contDiff_succ_iff_deriv (n := ∞)).mp (serE_contDiff 1)).2.2

/-! ### 動径関数 -/

/-- W = 1/T(x²)。x ≠ 0 では x/sinh x(psW_eq)、x = 0 では 1 -/
noncomputable def psW (x : ℝ) : ℝ := (serE 1 (x ^ 2))⁻¹

/-- h = 2x T'(x²)/T(x²)。x ≠ 0 では coth x − 1/x(psh_eq)、x = 0 では 0 -/
noncomputable def psh (x : ℝ) : ℝ := 2 * x * deriv (serE 1) (x ^ 2) / serE 1 (x ^ 2)

/-- W は ℝ 全体で滑らか -/
theorem psW_contDiff : ContDiff ℝ ∞ psW :=
  ((serE_contDiff 1).comp (contDiff_id.pow 2)).inv T_sq_ne

/-- h は ℝ 全体で滑らか -/
theorem psh_contDiff : ContDiff ℝ ∞ psh :=
  ((contDiff_const.mul contDiff_id).mul (T_deriv_contDiff.comp (contDiff_id.pow 2))).div
    ((serE_contDiff 1).comp (contDiff_id.pow 2)) T_sq_ne

theorem sinh_ne {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := fun h => hx (Real.sinh_eq_zero.mp h)

theorem psW_eq {x : ℝ} (hx : x ≠ 0) : psW x = x / Real.sinh x := by
  have h := T_sq_ne x
  rw [psW, sinh_eq]; field_simp

theorem T_comp (x : ℝ) :
    HasDerivAt (fun y => serE 1 (y ^ 2)) (2 * x * deriv (serE 1) (x ^ 2)) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 := (T_hasDerivAt (x ^ 2)).comp x h
  rw [mul_comm] at h2
  exact h2

/-- cosh x = T(x²) + 2x² T'(x²) -/
theorem T_deriv_eq (x : ℝ) :
    Real.cosh x = serE 1 (x ^ 2) + x * (2 * x * deriv (serE 1) (x ^ 2)) := by
  have h1 : HasDerivAt Real.sinh (1 * serE 1 (x ^ 2) + x * (2 * x * deriv (serE 1) (x ^ 2))) x := by
    have h := (hasDerivAt_id' x).mul (T_comp x)
    exact h.congr_of_eventuallyEq (Eventually.of_forall sinh_eq)
  rw [(Real.hasDerivAt_sinh x).unique h1, one_mul]

theorem psh_eq {x : ℝ} (hx : x ≠ 0) : psh x = Real.cosh x / Real.sinh x - 1 / x := by
  have h := T_sq_ne x
  rw [psh, sinh_eq, T_deriv_eq]; field_simp; ring

/-- 中心の値 -/
theorem ps_centre : psW 0 = 1 ∧ psh 0 = 0 := by
  constructor
  · rw [psW]; simp [serE_zero, coE]
  · simp [psh]

/-- T' = E_3 + s E_3' -/
theorem T_deriv_E3 (s : ℝ) : deriv (serE 1) s = serE 3 s + s * deriv (serE 3) s := by
  have h3 : HasDerivAt (serE 3) (deriv (serE 3) s) s :=
    ((serE_contDiff 3 (n := 1)).differentiable le_rfl s).hasDerivAt
  have h : HasDerivAt (fun y => coE 1 0 + y * serE 3 y) (1 * serE 3 s + s * deriv (serE 3) s) s :=
    ((hasDerivAt_id' s).mul h3).const_add _
  have e : serE 1 = fun y => coE 1 0 + y * serE 3 y := funext (serE_shift 1)
  rw [← e] at h
  rw [h.deriv, one_mul]

/-- 中心での傾き h'(0) = 1/3 -/
theorem psh_deriv_zero : HasDerivAt psh (1 / 3) 0 := by
  have hc : ContinuousAt (fun x : ℝ => 2 * deriv (serE 1) (x ^ 2) / serE 1 (x ^ 2)) 0 := by
    refine ContinuousAt.div ?_ ?_ (T_sq_ne 0)
    · exact (continuous_const.mul
        (T_deriv_contDiff.continuous.comp (continuous_pow 2))).continuousAt
    · exact ((serE_contDiff 1 (n := 1)).continuous.comp (continuous_pow 2)).continuousAt
  have h1 : HasDerivAt psh (2 * deriv (serE 1) ((0 : ℝ) ^ 2) / serE 1 ((0 : ℝ) ^ 2)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    rw [slope_def_field, ps_centre.2, psh, sub_zero, sub_zero, eq_div_iff hy']
    ring
  convert h1 using 1
  have e1 : coE 1 0 = 1 := by simp [coE]
  have e3 : coE 3 0 = 1 / 6 := by simp [coE, Nat.factorial]
  rw [T_deriv_E3]
  norm_num [serE_zero, e1, e3]

/-- W' = −W h(すべての x) -/
theorem psW_deriv (x : ℝ) : HasDerivAt psW (-(psW x * psh x)) x := by
  have h := T_sq_ne x
  have h1 := (T_comp x).inv h
  convert h1 using 1
  rw [psW, psh]; ring

/-- x² h' = 1 − W²(すべての x) -/
theorem psh_deriv (x : ℝ) : x ^ 2 * deriv psh x = 1 - psW x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; rw [ps_centre.1]; norm_num
  · have hs := sinh_ne hx
    have h1 : HasDerivAt (fun y => Real.cosh y / Real.sinh y - 1 / y)
        ((Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / Real.sinh x ^ 2 + 1 / x ^ 2) x := by
      have h2 := ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs).sub (hasDerivAt_inv hx)
      simp only [one_div]
      convert h2 using 1
      ring
    have h3 : psh =ᶠ[𝓝 x] fun y => Real.cosh y / Real.sinh y - 1 / y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact psh_eq hy
    rw [h3.deriv_eq, h1.deriv, psW_eq hx]
    have h4 : Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x = -1 := by
      have := Real.cosh_sq x
      nlinarith
    rw [h4, mul_add, mul_one_div_cancel (pow_ne_zero 2 hx), div_pow]
    ring

/-- x ≠ 0 での形 h' = (1 − W²)/x² -/
theorem psh_hasDerivAt {x : ℝ} (hx : x ≠ 0) : HasDerivAt psh ((1 - psW x ^ 2) / x ^ 2) x := by
  have h1 : HasDerivAt psh (deriv psh x) x :=
    ((psh_contDiff.differentiable (by simp)) x).hasDerivAt
  have h2 := psh_deriv x
  have e : deriv psh x = (1 - psW x ^ 2) / x ^ 2 := by
    rw [← h2]; field_simp
  rwa [e] at h1

/-- x > 0 での範囲 -/
theorem ps_bounds {x : ℝ} (hx : 0 < x) :
    (0 < psW x ∧ psW x < 1) ∧ 1 - 1 / x < psh x ∧ 0 < psh x ∧ psh x < 1 := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have h1 : x < Real.sinh x := Real.self_lt_sinh_iff.mpr hx
  have h2 : Real.sinh x < Real.cosh x := Real.sinh_lt_cosh x
  have hW : psW x < 1 := by rw [psW_eq hx.ne', div_lt_one hs]; exact h1
  have hW0 : 0 < psW x := by rw [psW_eq hx.ne']; positivity
  refine ⟨⟨hW0, hW⟩, ?_, ?_, ?_⟩
  · rw [psh_eq hx.ne']
    have : 1 < Real.cosh x / Real.sinh x := (one_lt_div hs).mpr h2
    linarith
  · -- h(0) = 0 で h' > 0
    have hm : StrictMonoOn psh (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) psh_contDiff.continuous.continuousOn ?_
      intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 < y := hy
      rw [(psh_hasDerivAt hy'.ne').deriv]
      have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy'
      have a1 : psW y < 1 := by
        rw [psW_eq hy'.ne', div_lt_one hsy]; exact Real.self_lt_sinh_iff.mpr hy'
      have a2 : 0 < psW y := by rw [psW_eq hy'.ne']; positivity
      have a3 : 0 < 1 - psW y ^ 2 := by nlinarith
      positivity
    have h3 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
    rwa [ps_centre.2] at h3
  · rw [psh_eq hx.ne']
    have h3 : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
    have h4 : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hs]
    have h5 : (1 + 1 / x) * Real.sinh x = Real.sinh x + Real.sinh x / x := by ring
    rw [h5]
    have h6 : 1 < Real.sinh x / x := (one_lt_div hx).mpr h1
    linarith

/-- 遠方で W → 0 -/
theorem psW_tendsto : Tendsto psW atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => serE 1 (x ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) (tendsto_pow_atTop (n := 2) two_ne_zero |>.atTop_div_const
      (by norm_num : (0 : ℝ) < 6))
    have := T_ge (sq_nonneg x)
    linarith
  exact tendsto_inv_atTop_zero.comp h

/-- 遠方で h → 1 -/
theorem psh_tendsto : Tendsto psh atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using (ps_bounds hx).2.1.le
  · filter_upwards [eventually_gt_atTop 0] with x hx using (ps_bounds hx).2.2.2.le

end CFT.PsMonopole
