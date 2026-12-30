/-
  XI.7-B の重力の部分、2 段目:線形化した方程式を解く積分の式と、その重みつきの評価

  MonopoleGravityLinear の基本解から、源 (s, t)、(f, g) に対する解を積分で作る(r > 0)。
    (A)  a = −∫_r^∞ (wC s + kC t)、b = ∫_0^r (wL s + kL t)、  P = a pL + b pC、Q = a qL + b qC
    (L)  a = −∫_r^∞ (pC f + qC g)、b = ∫_0^r (pL f + qL g)、  w = a wL + b wC、k = a kL + b kC
  ρ = 1 + r、y = √(rρ) として、
    |s| ≤ M √r e^{−r/2}、|t| ≤ M r²/(yρ³)  ⇒  |P| ≤ C_A M r e^{−r/2}、|Q| ≤ C_A M r²/ρ²
    |f| ≤ M r e^{−r/2}、|g| ≤ M/ρ²          ⇒  |w| ≤ C_L M r√r e^{−r/2}、|k| ≤ C_L M r/(yρ)
  で、P、Q は (A) の、w、k は (L) の解になる(solA, solL)。定数 C_A = 600000、C_L = 400 は最良ではない。

  断り:線形化した方程式だけ。重力を入れた解の存在はまだ示していない。
-/
import CFT.Quantum.MonopoleBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.FundThmCalculus

namespace CFT.PsMonopole

open Real Set Filter Topology MeasureTheory

/-! ### 積分の道具 -/

/-- 遠方からの積分:|φ| ≤ ψ、Ψ' = −ψ、Ψ → 0 なら |∫_r^∞ φ| ≤ Ψ(r) -/
theorem tail_int {φ ψ Ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (hd : ∀ x, 0 < x → HasDerivAt Ψ (-ψ x) x) (hb : ∀ x, 0 < x → |φ x| ≤ ψ x)
    (h0 : Tendsto Ψ atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn φ (Ioi r) ∧ |∫ x in Ioi r, φ x| ≤ Ψ r := by
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hr.le
  have hd' : ∀ x ∈ Ici r, HasDerivAt (fun x => -Ψ x) (ψ x) x := by
    intro x hx
    have h := (hd x (lt_of_lt_of_le hr hx)).neg
    rwa [neg_neg] at h
  have hpos : ∀ x ∈ Ioi r, 0 ≤ ψ x := fun x hx => (abs_nonneg _).trans (hb x (hsub hx))
  have h0' : Tendsto (fun x => -Ψ x) atTop (𝓝 0) := by simpa using h0.neg
  have hi : IntegrableOn ψ (Ioi r) := integrableOn_Ioi_deriv_of_nonneg' hd' hpos h0'
  have hv : ∫ x in Ioi r, ψ x = Ψ r := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd' hpos h0']; ring
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi r)), ‖φ x‖ ≤ ψ x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hb x (hsub hx))
  refine ⟨Integrable.mono' hi ((hφ.mono hsub).aestronglyMeasurable measurableSet_Ioi) hae, ?_⟩
  rw [← hv, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi hae

theorem sm_at {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    StronglyMeasurableAtFilter φ (𝓝 r) :=
  hφ.stronglyMeasurableAtFilter isOpen_Ioi r hr

/-- その微分 -/
theorem tail_deriv {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (hi : ∀ r, 0 < r → IntegrableOn φ (Ioi r)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => -∫ x in Ioi r, φ x) (φ r) r := by
  have hc : 0 < r / 2 := by linarith
  have hii : IntervalIntegrable φ volume (r / 2) r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hi _ hc).mono_set Ioc_subset_Ioi_self
  have h1 := intervalIntegral.integral_hasDerivAt_right hii (sm_at hφ hr)
    (hφ.continuousAt (Ioi_mem_nhds hr))
  have h2 := h1.sub_const (∫ x in Ioi (r / 2), φ x)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show r / 2 < r by linarith)] with t ht
  have ht' : r / 2 ≤ t := le_of_lt ht
  have hu : ∫ x in Ioi (r / 2), φ x = (∫ x in Ioc (r / 2) t, φ x) + ∫ x in Ioi t, φ x := by
    rw [← Ioc_union_Ioi_eq_Ioi ht']
    exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2)
      measurableSet_Ioi ((hi _ hc).mono_set Ioc_subset_Ioi_self) (hi t (hc.trans ht))
  rw [intervalIntegral.integral_of_le ht', hu]
  ring

/-- 原点からの積分:|φ| ≤ ψ、Ψ' = ψ、Ψ(0) = 0 なら |∫_0^r φ| ≤ Ψ(r) -/
theorem head_int {φ ψ Ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) (hc : ContinuousOn Ψ (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt Ψ (ψ x) x) (hb : ∀ x, 0 < x → |φ x| ≤ ψ x)
    (h0 : Ψ 0 = 0) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable φ volume 0 r ∧ |∫ x in (0 : ℝ)..r, φ x| ≤ Ψ r := by
  have hc' : ContinuousOn Ψ (Icc 0 r) := hc.mono Icc_subset_Ici_self
  have hd' : ∀ x ∈ Ioo 0 r, HasDerivAt Ψ (ψ x) x := fun x hx => hd x hx.1
  have hi : IntegrableOn ψ (Ioc 0 r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc' hd'
      fun x hx => (abs_nonneg _).trans (hb x hx.1)
  have hi' : IntervalIntegrable ψ volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr hi
  have hv : ∫ x in (0 : ℝ)..r, ψ x = Ψ r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc' hd' hi', h0, sub_zero]
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc 0 r)), ‖φ x‖ ≤ ψ x :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => hb x hx.1)
  have hsub : Ioc 0 r ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact Integrable.mono' hi ((hφ.mono hsub).aestronglyMeasurable measurableSet_Ioc) hae
  · rw [← hv, intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
      ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi hae

theorem head_deriv {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    (hi : ∀ r, 0 < r → IntervalIntegrable φ volume 0 r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, φ x) (φ r) r :=
  intervalIntegral.integral_hasDerivAt_right (hi r hr) (sm_at hφ hr)
    (hφ.continuousAt (Ioi_mem_nhds hr))

/-! ### 重みの性質 -/

variable {r : ℝ}

/-- e = e^{−r/2} -/
noncomputable def ee (r : ℝ) : ℝ := exp (-r / 2)

/-- y = √(r(1 + r)) -/
noncomputable def yy (r : ℝ) : ℝ := √(r * (1 + r))

theorem ee_pos (r : ℝ) : 0 < ee r := exp_pos _

theorem ee_sq (r : ℝ) : exp (-r) = ee r ^ 2 := by
  rw [ee, ← exp_nat_mul]; congr 1; push_cast; ring

theorem ee_inv (r : ℝ) : exp r = 1 / ee r ^ 2 := by
  rw [← ee_sq, exp_neg]; simp

theorem ee_le (hr : 0 < r) : ee r ≤ 1 := by
  rw [ee, exp_le_one_iff]; linarith

/-- (1 + r)² e^{−r/2} ≤ 16 -/
theorem rho_ee (hr : 0 < r) : (1 + r) ^ 2 * ee r ≤ 16 := by
  have h1 : 1 + r ≤ 4 * exp (r / 4) := by linarith [add_one_le_exp (r / 4)]
  have h2 : (1 + r) ^ 2 ≤ (4 * exp (r / 4)) ^ 2 := by gcongr
  have h3 : exp (r / 4) ^ 2 * ee r = 1 := by
    rw [ee, ← exp_nat_mul, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
  calc (1 + r) ^ 2 * ee r ≤ (4 * exp (r / 4)) ^ 2 * ee r :=
        mul_le_mul_of_nonneg_right h2 (ee_pos r).le
    _ = 16 * (exp (r / 4) ^ 2 * ee r) := by ring
    _ = 16 := by rw [h3, mul_one]

/-- (1 + r) e^{−r} ≤ 1 -/
theorem rho_ee2 (r : ℝ) : (1 + r) * ee r ^ 2 ≤ 1 := by
  rw [← ee_sq]
  have h : 1 + r ≤ exp r := by linarith [add_one_le_exp r]
  calc (1 + r) * exp (-r) ≤ exp r * exp (-r) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- (1 + r)⁶ e^{−3r/2} ≤ 4096 -/
theorem rho_ee6 (hr : 0 < r) : (1 + r) ^ 6 * ee r ^ 3 ≤ 4096 := by
  have h := rho_ee hr
  have h0 : 0 ≤ (1 + r) ^ 2 * ee r := mul_nonneg (sq_nonneg _) (ee_pos r).le
  calc (1 + r) ^ 6 * ee r ^ 3 = ((1 + r) ^ 2 * ee r) ^ 3 := by ring
    _ ≤ 16 ^ 3 := by gcongr
    _ = 4096 := by norm_num

theorem yy_pos (hr : 0 < r) : 0 < yy r := Real.sqrt_pos.mpr (by positivity)

theorem yy_sq (hr : 0 < r) : yy r ^ 2 = r * (1 + r) := Real.sq_sqrt (by positivity)

theorem yy_ge (hr : 0 < r) : r ≤ yy r := by
  refine le_sqrt_of_sq_le ?_
  nlinarith

theorem yy_le (hr : 0 < r) : yy r ≤ 1 + r := by
  rw [yy, sqrt_le_left (by linarith)]; nlinarith

theorem yy_le2 (hr : 0 < r) : 2 * yy r ≤ 1 + 2 * r := by
  have h : yy r ≤ (1 + 2 * r) / 2 := by
    rw [yy, sqrt_le_left (by linarith)]; nlinarith
  linarith

theorem sqrt_le_yy (hr : 0 < r) : √r ≤ yy r := sqrt_le_sqrt (by nlinarith)

theorem sqrt_le_rho (hr : 0 < r) : √r ≤ 1 + r := (sqrt_le_yy hr).trans (yy_le hr)

theorem yy_hasDerivAt (hr : 0 < r) : HasDerivAt yy ((1 + 2 * r) / (2 * yy r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x * (1 + x)) (1 * (1 + r) + r * 1) r :=
    (hasDerivAt_id' r).mul ((hasDerivAt_id' r).const_add 1)
  have h2 := h1.sqrt (by positivity)
  convert h2 using 1
  rw [yy]; congr 1; ring

theorem ee_hasDerivAt (r : ℝ) : HasDerivAt ee (-(ee r) / 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) r := ((hasDerivAt_id' r).neg).div_const 2
  have h2 := h1.exp
  convert h2 using 1
  rw [ee]; ring

theorem ee_tendsto : Tendsto ee atTop (𝓝 0) := by
  refine tendsto_exp_atBot.comp ?_
  have h : Tendsto (fun x : ℝ => x / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  refine (tendsto_neg_atTop_atBot.comp h).congr fun x => ?_
  simp [neg_div]

/-! ### 比較関数 -/

/-- (A) の遠方側の比較関数 -/
noncomputable def cmpA (r : ℝ) : ℝ := ee r ^ 3 * (8 * ((1 + r) ^ 2 + 2) - 4 * √r)

noncomputable def cmpA' (r : ℝ) : ℝ :=
  ee r ^ 3 * (12 * ((1 + r) ^ 2 + 2) - 6 * √r - 16 * (1 + r) + 2 / √r)

theorem cmpA_deriv (hr : 0 < r) : HasDerivAt cmpA (-cmpA' r) r := by
  have hx : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have h1 := (ee_hasDerivAt r).pow 3
  have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + r)) r := by
    simpa using ((hasDerivAt_id' r).const_add 1).pow 2
  have h3 := ((h2.add_const 2).const_mul 8).sub ((hasDerivAt_sqrt hr.ne').const_mul 4)
  have h := h1.mul h3
  convert h using 1
  rw [cmpA']; push_cast; field_simp; ring

theorem cmpA_ge (hr : 0 < r) : 2 * ((1 + r) ^ 2 * ee r ^ 3 / √r) ≤ cmpA' r := by
  have hx : 0 < √r := sqrt_pos.mpr hr
  have hr2 : r = √r ^ 2 := (sq_sqrt hr.le).symm
  have he := pow_pos (ee_pos r) 3
  rw [cmpA']
  generalize √r = x at *
  subst hr2
  have e : 12 * ((1 + x ^ 2) ^ 2 + 2) - 6 * x - 16 * (1 + x ^ 2) + 2 / x - 2 * ((1 + x ^ 2) ^ 2 / x)
      = x ^ 2 * (12 * x ^ 2 - 2 * x + 1) + (7 * x ^ 2 - 10 * x + 20) := by
    field_simp; ring
  have h1 : 0 ≤ x ^ 2 * (12 * x ^ 2 - 2 * x + 1) :=
    mul_nonneg (sq_nonneg x) (by nlinarith [sq_nonneg (x - 1)])
  have h2 : 0 ≤ 7 * x ^ 2 - 10 * x + 20 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : 2 * ((1 + x ^ 2) ^ 2 / x) ≤ 12 * ((1 + x ^ 2) ^ 2 + 2) - 6 * x - 16 * (1 + x ^ 2) + 2 / x := by
    linarith
  calc 2 * ((1 + x ^ 2) ^ 2 * ee (x ^ 2) ^ 3 / x) = ee (x ^ 2) ^ 3 * (2 * ((1 + x ^ 2) ^ 2 / x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 he.le

theorem cmpA_le (hr : 0 < r) : cmpA r ≤ 24 * (1 + r) ^ 2 * ee r ^ 3 := by
  have hx : 0 ≤ √r := sqrt_nonneg r
  have he := pow_pos (ee_pos r) 3
  have h : 8 * ((1 + r) ^ 2 + 2) - 4 * √r ≤ 24 * (1 + r) ^ 2 := by nlinarith
  calc cmpA r ≤ ee r ^ 3 * (24 * (1 + r) ^ 2) := mul_le_mul_of_nonneg_left h he.le
    _ = _ := by ring

theorem cmpA_tendsto : Tendsto cmpA atTop (𝓝 0) := by
  have h : Tendsto (fun x => 384 * ee x ^ 2) atTop (𝓝 0) := by
    simpa using (ee_tendsto.pow 2).const_mul 384
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 := sqrt_le_rho hx
    exact mul_nonneg (pow_pos (ee_pos x) 3).le (by nlinarith)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine (cmpA_le hx).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (rho_ee hx) (sq_nonneg (ee x))
    nlinarith

/-- r³/ρ³ の微分 -/
theorem cube_deriv (hr : 0 ≤ r) :
    HasDerivAt (fun x : ℝ => x ^ 3 / (1 + x) ^ 3) (3 * r ^ 2 / (1 + r) ^ 4) r := by
  have h0 : (1 + r) ≠ 0 := by linarith
  have h := (hasDerivAt_pow 3 r).div (((hasDerivAt_id' r).const_add 1).pow 3) (pow_ne_zero 3 h0)
  convert h using 1
  push_cast; field_simp; ring

/-- (L) の原点側の比較関数 r³/(ρ³e) -/
noncomputable def cmpL (r : ℝ) : ℝ := r ^ 3 / (1 + r) ^ 3 * (1 / ee r)

noncomputable def cmpL' (r : ℝ) : ℝ :=
  (3 * r ^ 2 / (1 + r) ^ 4 + r ^ 3 / (1 + r) ^ 3 / 2) * (1 / ee r)

theorem cmpL_deriv (hr : 0 ≤ r) : HasDerivAt cmpL (cmpL' r) r := by
  have he := (ee_pos r).ne'
  have h1 : HasDerivAt (fun x => 1 / ee x) (1 / ee r / 2) r := by
    have h := (ee_hasDerivAt r).inv he
    simp only [one_div]
    convert h using 1
    field_simp; ring
  have h := (cube_deriv hr).mul h1
  convert h using 1
  rw [cmpL']; ring

theorem cmpL_ge (hr : 0 < r) : r ^ 2 / (1 + r) ^ 2 * (1 / ee r) ≤ 4 * cmpL' r := by
  have he := ee_pos r
  have e : 4 * (3 * r ^ 2 / (1 + r) ^ 4 + r ^ 3 / (1 + r) ^ 3 / 2) - r ^ 2 / (1 + r) ^ 2
      = r ^ 2 * (11 + r ^ 2) / (1 + r) ^ 4 := by
    field_simp; ring
  have h1 : 0 ≤ r ^ 2 * (11 + r ^ 2) / (1 + r) ^ 4 := by positivity
  have h2 : r ^ 2 / (1 + r) ^ 2 ≤ 4 * (3 * r ^ 2 / (1 + r) ^ 4 + r ^ 3 / (1 + r) ^ 3 / 2) := by linarith
  calc r ^ 2 / (1 + r) ^ 2 * (1 / ee r)
      ≤ 4 * (3 * r ^ 2 / (1 + r) ^ 4 + r ^ 3 / (1 + r) ^ 3 / 2) * (1 / ee r) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 4 * cmpL' r := by rw [cmpL']; ring

/-- (L) の遠方側の比較関数 1/y -/
theorem cmpY_deriv (hr : 0 < r) :
    HasDerivAt (fun x => 1 / yy x) (-((1 + 2 * r) / (2 * yy r ^ 3))) r := by
  have hy := (yy_pos hr).ne'
  have h := (yy_hasDerivAt hr).inv hy
  simp only [one_div]
  convert h using 1
  field_simp; ring

theorem cmpY_ge (hr : 0 < r) : 1 / (r * (1 + r)) ≤ (1 + 2 * r) / (2 * yy r ^ 3) := by
  have hy := yy_pos hr
  rw [← yy_sq hr, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right (yy_le2 hr) (sq_nonneg (yy r))
  nlinarith

theorem cmpY_tendsto : Tendsto (fun x => 1 / yy x) atTop (𝓝 0) := by
  have h : Tendsto yy atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 0] with x hx using yy_ge hx
  simpa using tendsto_inv_atTop_zero.comp h

end CFT.PsMonopole
