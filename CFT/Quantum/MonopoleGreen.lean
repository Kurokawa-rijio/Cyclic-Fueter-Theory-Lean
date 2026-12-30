/-
  XI.7-B の重力の部分、2 段目:線形化した方程式を解く積分の式と、その重みつきの評価

  MonopoleGravityLinear の基本解から、源 (s, t)、(f, g) に対する解を積分で作る(r > 0)。
    (A)  a = −∫_r^∞ (wC s + kC t)、b = ∫_0^r (wL s + kL t)、  P = a pL + b pC、Q = a qL + b qC
    (L)  a = −∫_r^∞ (pC f + qC g)、b = ∫_0^r (pL f + qL g)、  w = a wL + b wC、k = a kL + b kC
  源は r > 0 で連続とする。ρ = 1 + r、y = √(rρ)、M ≥ 0 として、
    |s| ≤ M √r e^{−r/2}、|t| ≤ M r²/(yρ³)  ⇒  |P| ≤ C_A M r e^{−r/2}、|Q| ≤ C_A M r²/ρ²
    |f| ≤ M r e^{−r/2}、|g| ≤ M/ρ²          ⇒  |w| ≤ C_L M r√r e^{−r/2}、|k| ≤ C_L M r/(yρ)
  で、P、Q は (A) の、w、k は (L) の解になる(solA, solL)。定数 C_A = 600000、C_L = 400 は最良ではない。

  断り:線形化した方程式の r > 0 での一つの解。一意性や r → 0 での境界の値は、ここでは述べていない。重力を入れた解の存在はこのファイルでは示していない(`MonopoleGravity`)。
-/
import CFT.Quantum.MonopoleBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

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
  ring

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

/-! ### 源の積分 -/

theorem cont_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f' x) x) : ContinuousOn f (Ioi 0) :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

theorem cwL : ContinuousOn wL (Ioi 0) := cont_of_deriv fun _ hx => wL_deriv (ne_of_gt hx)
theorem ckL : ContinuousOn kL (Ioi 0) := cont_of_deriv fun _ hx => kL_deriv (ne_of_gt hx)
theorem cwC : ContinuousOn wC (Ioi 0) := cont_of_deriv fun _ hx => wC_deriv (ne_of_gt hx)
theorem ckC : ContinuousOn kC (Ioi 0) := cont_of_deriv fun _ hx => kC_deriv (ne_of_gt hx)
theorem cpL : ContinuousOn pL (Ioi 0) := cont_of_deriv fun _ hx => pL_deriv (ne_of_gt hx)
theorem cqL : ContinuousOn qL (Ioi 0) := cont_of_deriv fun _ hx => qL_deriv (ne_of_gt hx)
theorem cpC : ContinuousOn pC (Ioi 0) := cont_of_deriv fun _ hx => pC_deriv (ne_of_gt hx)
theorem cqC : ContinuousOn qC (Ioi 0) := cont_of_deriv fun _ hx => qC_deriv (ne_of_gt hx)

/-- |a s + b t| の評価 -/
theorem abs_pair {a b s t A B S T : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hs : |s| ≤ S) (ht : |t| ≤ T) :
    |a * s + b * t| ≤ A * S + B * T := by
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  gcongr

/-- (A) の遠方側の被積分関数 -/
theorem ptA_tail (hr : 0 < r) {M s t : ℝ} (hM : 0 ≤ M) (hs : |s| ≤ M * (√r * ee r))
    (ht : |t| ≤ M * (r ^ 2 / (yy r * (1 + r) ^ 3))) :
    |wC r * s + kC r * t| ≤ 3 * M * cmpA' r := by
  have h := abs_pair (bd_wC hr) (bd_kC hr) hs ht
  rw [ee_sq] at h
  have hx : 0 < √r := sqrt_pos.mpr hr
  have hy := yy_pos hr
  have he := ee_pos r
  have hxy := sqrt_le_yy hr
  have h1 : 2 * (1 + r) ^ 2 * ee r ^ 2 / r * (M * (√r * ee r)) = M * (2 * ((1 + r) ^ 2 * ee r ^ 3 / √r)) := by
    have hr2 : √r * √r = r := mul_self_sqrt hr.le
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', div_eq_div_iff hr.ne' hx.ne']
    linear_combination (2 * (1 + r) ^ 2 * ee r ^ 3 * M) * hr2
  have h2 : 4 * (1 + r) ^ 2 * (ee r ^ 2) ^ 2 / r ^ 2 * (M * (r ^ 2 / (yy r * (1 + r) ^ 3)))
      ≤ M * (4 * ((1 + r) ^ 2 * ee r ^ 3 / √r)) := by
    have e1 : 4 * (1 + r) ^ 2 * (ee r ^ 2) ^ 2 / r ^ 2 * (M * (r ^ 2 / (yy r * (1 + r) ^ 3)))
        = M * (4 * (ee r ^ 4 / (yy r * (1 + r)))) := by field_simp; ring
    rw [e1]
    have e2 : ee r ^ 4 ≤ (1 + r) ^ 2 * ee r ^ 3 := by
      have e3 : ee r ^ 4 ≤ ee r ^ 3 := pow_le_pow_of_le_one he.le (ee_le hr) (by norm_num)
      have e4 : (1 : ℝ) ≤ (1 + r) ^ 2 := by nlinarith
      nlinarith [pow_pos he 3]
    have e5 : √r ≤ yy r * (1 + r) := by nlinarith
    gcongr
  have h3 := mul_le_mul_of_nonneg_left (cmpA_ge hr) (show 0 ≤ 3 * M by positivity)
  calc _ ≤ _ := h
    _ ≤ M * (2 * ((1 + r) ^ 2 * ee r ^ 3 / √r)) + M * (4 * ((1 + r) ^ 2 * ee r ^ 3 / √r)) :=
        add_le_add h1.le h2
    _ = 3 * M * (2 * ((1 + r) ^ 2 * ee r ^ 3 / √r)) := by ring
    _ ≤ _ := h3

/-- (A) の原点側の被積分関数 -/
theorem ptA_head (hr : 0 < r) {M s t : ℝ} (hM : 0 ≤ M) (hs : |s| ≤ M * (√r * ee r))
    (ht : |t| ≤ M * (r ^ 2 / (yy r * (1 + r) ^ 3))) :
    |wL r * s + kL r * t| ≤ 6000 * M * (3 * r ^ 2 / (1 + r) ^ 4) := by
  have h := abs_pair (bd_wL hr) (bd_kL hr) hs ht
  rw [ee_sq] at h
  have hx : 0 < √r := sqrt_pos.mpr hr
  have hy := yy_pos hr
  have he := ee_pos r
  have h1 : 4 * r ^ 2 * ee r ^ 2 * (M * (√r * ee r)) ≤ M * (16384 * (r ^ 2 / (1 + r) ^ 4)) := by
    have e1 : √r * ee r ^ 3 ≤ 4096 * (1 / (1 + r) ^ 4) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have e2 := rho_ee6 hr
      have e3 : √r * ee r ^ 3 * (1 + r) ^ 4 ≤ (1 + r) ^ 2 * ee r ^ 3 * (1 + r) ^ 4 := by
        have e4 : √r ≤ (1 + r) ^ 2 := by nlinarith [sqrt_le_rho hr]
        gcongr
      nlinarith
    calc 4 * r ^ 2 * ee r ^ 2 * (M * (√r * ee r)) = 4 * r ^ 2 * M * (√r * ee r ^ 3) := by ring
      _ ≤ 4 * r ^ 2 * M * (4096 * (1 / (1 + r) ^ 4)) := by gcongr
      _ = _ := by ring
  have h2 : 2 * r / (1 + r) * (M * (r ^ 2 / (yy r * (1 + r) ^ 3))) ≤ M * (2 * (r ^ 2 / (1 + r) ^ 4)) := by
    have e1 : 2 * r / (1 + r) * (M * (r ^ 2 / (yy r * (1 + r) ^ 3)))
        = M * (2 * (r ^ 2 / (1 + r) ^ 4)) * (r / yy r) := by field_simp; ring
    rw [e1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr (yy_ge hr))
  calc _ ≤ _ := h
    _ ≤ M * (16384 * (r ^ 2 / (1 + r) ^ 4)) + M * (2 * (r ^ 2 / (1 + r) ^ 4)) := add_le_add h1 h2
    _ = 16386 * (M * (r ^ 2 / (1 + r) ^ 4)) := by ring
    _ ≤ 18000 * (M * (r ^ 2 / (1 + r) ^ 4)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- (L) の遠方側の被積分関数 -/
theorem ptL_tail (hr : 0 < r) {M f g : ℝ} (hM : 0 ≤ M) (hf : |f| ≤ M * (r * ee r))
    (hg : |g| ≤ M * (1 / (1 + r) ^ 2)) :
    |pC r * f + qC r * g| ≤ 33 * M * ((1 + 2 * r) / (2 * yy r ^ 3)) := by
  have h := abs_pair (bd_pC hr) (bd_qC hr) hf hg
  rw [ee_sq] at h
  have he := ee_pos r
  have h1 : 2 * (1 + r) * ee r ^ 2 / r ^ 2 * (M * (r * ee r)) ≤ M * (32 * (1 / (r * (1 + r)))) := by
    have e1 : 2 * (1 + r) * ee r ^ 2 / r ^ 2 * (M * (r * ee r))
        = M * (2 * ((1 + r) ^ 2 * ee r * ee r ^ 2) * (1 / (r * (1 + r)))) := by field_simp; ring
    have e2 : (1 + r) ^ 2 * ee r * ee r ^ 2 ≤ 16 * 1 := by
      have e3 := rho_ee hr
      have e4 : ee r ^ 2 ≤ 1 := pow_le_one₀ he.le (ee_le hr)
      gcongr
    rw [e1]
    have e5 : 2 * ((1 + r) ^ 2 * ee r * ee r ^ 2) ≤ 32 := by linarith
    gcongr
  have h2 : (1 + r) / r * (M * (1 / (1 + r) ^ 2)) = M * (1 / (r * (1 + r))) := by field_simp; ring
  calc _ ≤ _ := h
    _ ≤ M * (32 * (1 / (r * (1 + r)))) + M * (1 / (r * (1 + r))) := add_le_add h1 h2.le
    _ = 33 * M * (1 / (r * (1 + r))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cmpY_ge hr) (by positivity)

/-- (L) の原点側の被積分関数 -/
theorem ptL_head (hr : 0 < r) {M f g : ℝ} (hM : 0 ≤ M) (hf : |f| ≤ M * (r * ee r))
    (hg : |g| ≤ M * (1 / (1 + r) ^ 2)) :
    |pL r * f + qL r * g| ≤ 24 * M * cmpL' r := by
  have h := abs_pair (bd_pL hr) (bd_qL hr) hf hg
  rw [ee_inv] at h
  have he := ee_pos r
  have h1 : 4 * r * (1 / ee r ^ 2) / (1 + r) ^ 2 * (M * (r * ee r))
      = M * (4 * (r ^ 2 / (1 + r) ^ 2 * (1 / ee r))) := by field_simp; ring
  have h2 : 2 * r ^ 2 / (1 + r) * (M * (1 / (1 + r) ^ 2)) ≤ M * (2 * (r ^ 2 / (1 + r) ^ 2 * (1 / ee r))) := by
    have e1 : 2 * r ^ 2 / (1 + r) * (M * (1 / (1 + r) ^ 2))
        = M * (2 * (r ^ 2 / (1 + r) ^ 2 * (1 / (1 + r)))) := by field_simp; ring
    have e2 : 1 / (1 + r) ≤ 1 / ee r :=
      one_div_le_one_div_of_le he ((ee_le hr).trans (by linarith))
    rw [e1]; gcongr
  have h3 := mul_le_mul_of_nonneg_left (cmpL_ge hr) (show 0 ≤ 6 * M by positivity)
  calc _ ≤ _ := h
    _ ≤ M * (4 * (r ^ 2 / (1 + r) ^ 2 * (1 / ee r))) + M * (2 * (r ^ 2 / (1 + r) ^ 2 * (1 / ee r))) :=
        add_le_add h1.le h2
    _ = 6 * M * (r ^ 2 / (1 + r) ^ 2 * (1 / ee r)) := by ring
    _ ≤ 6 * M * (4 * cmpL' r) := h3
    _ = _ := by ring

/-! ### 積分の式 -/

/-- (A) の遠方側の係数 -/
noncomputable def aA (s t : ℝ → ℝ) (r : ℝ) : ℝ := -∫ x in Ioi r, (wC x * s x + kC x * t x)
/-- (A) の原点側の係数 -/
noncomputable def bA (s t : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, (wL x * s x + kL x * t x)
/-- (L) の遠方側の係数 -/
noncomputable def aL (f g : ℝ → ℝ) (r : ℝ) : ℝ := -∫ x in Ioi r, (pC x * f x + qC x * g x)
/-- (L) の原点側の係数 -/
noncomputable def bL (f g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, (pL x * f x + qL x * g x)

/-- (A) の解 -/
noncomputable def opP (s t : ℝ → ℝ) (r : ℝ) : ℝ := aA s t r * pL r + bA s t r * pC r
noncomputable def opQ (s t : ℝ → ℝ) (r : ℝ) : ℝ := aA s t r * qL r + bA s t r * qC r
/-- (L) の解 -/
noncomputable def opW (f g : ℝ → ℝ) (r : ℝ) : ℝ := aL f g r * wL r + bL f g r * wC r
noncomputable def opK (f g : ℝ → ℝ) (r : ℝ) : ℝ := aL f g r * kL r + bL f g r * kC r

/-- (A) の源の条件 -/
structure SrcA (M : ℝ) (s t : ℝ → ℝ) : Prop where
  M0 : 0 ≤ M
  cs : ContinuousOn s (Ioi 0)
  ct : ContinuousOn t (Ioi 0)
  bs : ∀ r, 0 < r → |s r| ≤ M * (√r * ee r)
  bt : ∀ r, 0 < r → |t r| ≤ M * (r ^ 2 / (yy r * (1 + r) ^ 3))

/-- (L) の源の条件 -/
structure SrcL (M : ℝ) (f g : ℝ → ℝ) : Prop where
  M0 : 0 ≤ M
  cf : ContinuousOn f (Ioi 0)
  cg : ContinuousOn g (Ioi 0)
  bf : ∀ r, 0 < r → |f r| ≤ M * (r * ee r)
  bg : ∀ r, 0 < r → |g r| ≤ M * (1 / (1 + r) ^ 2)

variable {M : ℝ} {s t f g : ℝ → ℝ}

theorem SrcA.tail (H : SrcA M s t) (hr : 0 < r) :
    IntegrableOn (fun x => wC x * s x + kC x * t x) (Ioi r) ∧ |aA s t r| ≤ 3 * M * cmpA r := by
  have h := tail_int (φ := fun x => wC x * s x + kC x * t x) (ψ := fun x => 3 * M * cmpA' x)
    (Ψ := fun x => 3 * M * cmpA x) ((cwC.mul H.cs).add (ckC.mul H.ct))
    (fun x hx => by simpa using (cmpA_deriv hx).const_mul (3 * M))
    (fun x hx => ptA_tail hx H.M0 (H.bs x hx) (H.bt x hx))
    (by simpa using cmpA_tendsto.const_mul (3 * M)) hr
  refine ⟨h.1, ?_⟩
  rw [aA, abs_neg]; exact h.2

theorem SrcA.head (H : SrcA M s t) (hr : 0 < r) :
    IntervalIntegrable (fun x => wL x * s x + kL x * t x) volume 0 r ∧
      |bA s t r| ≤ 6000 * M * (r ^ 3 / (1 + r) ^ 3) :=
  head_int (φ := fun x => wL x * s x + kL x * t x) (ψ := fun x => 6000 * M * (3 * x ^ 2 / (1 + x) ^ 4))
    (Ψ := fun x => 6000 * M * (x ^ 3 / (1 + x) ^ 3)) ((cwL.mul H.cs).add (ckL.mul H.ct))
    (fun x hx => ((cube_deriv hx).const_mul (6000 * M)).continuousAt.continuousWithinAt)
    (fun x hx => (cube_deriv hx.le).const_mul (6000 * M))
    (fun x hx => ptA_head hx H.M0 (H.bs x hx) (H.bt x hx)) (by simp) hr

theorem SrcL.tail (H : SrcL M f g) (hr : 0 < r) :
    IntegrableOn (fun x => pC x * f x + qC x * g x) (Ioi r) ∧ |aL f g r| ≤ 33 * M * (1 / yy r) := by
  have h := tail_int (φ := fun x => pC x * f x + qC x * g x)
    (ψ := fun x => 33 * M * ((1 + 2 * x) / (2 * yy x ^ 3)))
    (Ψ := fun x => 33 * M * (1 / yy x)) ((cpC.mul H.cf).add (cqC.mul H.cg))
    (fun x hx => by
      have h := (cmpY_deriv hx).const_mul (33 * M)
      rwa [mul_neg] at h)
    (fun x hx => ptL_tail hx H.M0 (H.bf x hx) (H.bg x hx))
    (by simpa using cmpY_tendsto.const_mul (33 * M)) hr
  refine ⟨h.1, ?_⟩
  rw [aL, abs_neg]; exact h.2

theorem SrcL.head (H : SrcL M f g) (hr : 0 < r) :
    IntervalIntegrable (fun x => pL x * f x + qL x * g x) volume 0 r ∧
      |bL f g r| ≤ 24 * M * cmpL r :=
  head_int (φ := fun x => pL x * f x + qL x * g x) (ψ := fun x => 24 * M * cmpL' x)
    (Ψ := fun x => 24 * M * cmpL x) ((cpL.mul H.cf).add (cqL.mul H.cg))
    (fun x hx => ((cmpL_deriv hx).const_mul (24 * M)).continuousAt.continuousWithinAt)
    (fun x hx => (cmpL_deriv hx.le).const_mul (24 * M))
    (fun x hx => ptL_head hx H.M0 (H.bf x hx) (H.bg x hx)) (by simp [cmpL]) hr

/-- opP、opQ は (A) の解 -/
theorem solA (H : SrcA M s t) (hr : 0 < r) :
    HasDerivAt (opP s t) (psh r * opP s t r + 2 * psW r / r ^ 2 * opQ s t r + s r) r ∧
    HasDerivAt (opQ s t) (psW r * opP s t r + t r) r :=
  solve_A hr.ne'
    (tail_deriv ((cwC.mul H.cs).add (ckC.mul H.ct)) (fun _ hx => (H.tail hx).1) hr)
    (head_deriv ((cwL.mul H.cs).add (ckL.mul H.ct)) (fun _ hx => (H.head hx).1) hr)

/-- opW、opK は (L) の解 -/
theorem solL (H : SrcL M f g) (hr : 0 < r) :
    HasDerivAt (opW f g) (-(psh r * opW f g r) - psW r * opK f g r + f r) r ∧
    HasDerivAt (opK f g) (-(2 * psW r / r ^ 2 * opW f g r) + g r) r :=
  solve_L hr.ne'
    (tail_deriv ((cpC.mul H.cf).add (cqC.mul H.cg)) (fun _ hx => (H.tail hx).1) hr)
    (head_deriv ((cpL.mul H.cf).add (cqL.mul H.cg)) (fun _ hx => (H.head hx).1) hr)

/-- |P| ≤ C M r e^{−r/2} -/
theorem bdP (H : SrcA M s t) (hr : 0 < r) : |opP s t r| ≤ 600000 * M * (r * ee r) := by
  have hM := H.M0
  have he := ee_pos r
  have ha : |aA s t r| ≤ 72 * M * ((1 + r) ^ 2 * ee r ^ 3) := (H.tail hr).2.trans <| by
    have h := mul_le_mul_of_nonneg_left (cmpA_le hr) (show 0 ≤ 3 * M by positivity)
    linarith
  have h := abs_pair ha (H.head hr).2 (bd_pL hr) (bd_pC hr)
  rw [ee_inv, ee_sq] at h
  have h1 : 72 * M * ((1 + r) ^ 2 * ee r ^ 3) * (4 * r * (1 / ee r ^ 2) / (1 + r) ^ 2)
      = 288 * (M * (r * ee r)) := by field_simp; ring
  have h2 : 6000 * M * (r ^ 3 / (1 + r) ^ 3) * (2 * (1 + r) * ee r ^ 2 / r ^ 2)
      ≤ 12000 * (M * (r * ee r)) := by
    have e1 : 6000 * M * (r ^ 3 / (1 + r) ^ 3) * (2 * (1 + r) * ee r ^ 2 / r ^ 2)
        = 12000 * (M * (r * ee r)) * (ee r / (1 + r) ^ 2) := by field_simp; ring
    rw [e1]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
    exact (ee_le hr).trans (by nlinarith)
  have h3 : 0 ≤ M * (r * ee r) := by positivity
  calc _ ≤ _ := h
    _ ≤ 288 * (M * (r * ee r)) + 12000 * (M * (r * ee r)) := add_le_add h1.le h2
    _ ≤ _ := by linarith

/-- |Q| ≤ C M r²/ρ² -/
theorem bdQ (H : SrcA M s t) (hr : 0 < r) : |opQ s t r| ≤ 600000 * M * (r ^ 2 / (1 + r) ^ 2) := by
  have hM := H.M0
  have he := ee_pos r
  have ha : |aA s t r| ≤ 72 * M * ((1 + r) ^ 2 * ee r ^ 3) := (H.tail hr).2.trans <| by
    have h := mul_le_mul_of_nonneg_left (cmpA_le hr) (show 0 ≤ 3 * M by positivity)
    linarith
  have h := abs_pair ha (H.head hr).2 (bd_qL hr) (bd_qC hr)
  have h1 : 72 * M * ((1 + r) ^ 2 * ee r ^ 3) * (2 * r ^ 2 / (1 + r))
      ≤ 589824 * (M * (r ^ 2 / (1 + r) ^ 2)) := by
    have e1 : 72 * M * ((1 + r) ^ 2 * ee r ^ 3) * (2 * r ^ 2 / (1 + r))
        = 144 * (M * (r ^ 2 / (1 + r) ^ 2)) * ((1 + r) ^ 3 * ee r ^ 3) := by field_simp; ring
    have e2 : (1 + r) ^ 3 * ee r ^ 3 ≤ 4096 := by
      refine le_trans ?_ (rho_ee6 hr)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num)) (pow_pos he 3).le
    calc _ = _ := e1
      _ ≤ 144 * (M * (r ^ 2 / (1 + r) ^ 2)) * 4096 := by gcongr
      _ = _ := by ring
  have h2 : 6000 * M * (r ^ 3 / (1 + r) ^ 3) * ((1 + r) / r) = 6000 * (M * (r ^ 2 / (1 + r) ^ 2)) := by
    field_simp; ring
  have h3 : 0 ≤ M * (r ^ 2 / (1 + r) ^ 2) := by positivity
  calc _ ≤ _ := h
    _ ≤ 589824 * (M * (r ^ 2 / (1 + r) ^ 2)) + 6000 * (M * (r ^ 2 / (1 + r) ^ 2)) := add_le_add h1 h2.le
    _ ≤ _ := by linarith

/-- |w| ≤ C M r√r e^{−r/2} -/
theorem bdW (H : SrcL M f g) (hr : 0 < r) : |opW f g r| ≤ 400 * M * (r * √r * ee r) := by
  have hM := H.M0
  have he := ee_pos r
  have hy := yy_pos hr
  have hx : 0 < √r := sqrt_pos.mpr hr
  have hr2 : √r * √r = r := mul_self_sqrt hr.le
  have h := abs_pair (H.tail hr).2 (H.head hr).2 (bd_wL hr) (bd_wC hr)
  rw [ee_sq] at h
  have h1 : 33 * M * (1 / yy r) * (4 * r ^ 2 * ee r ^ 2) ≤ 132 * (M * (r * √r * ee r)) := by
    have e1 : r / yy r ≤ √r := by
      rw [div_le_iff₀ hy]
      calc r = √r * √r := hr2.symm
        _ ≤ √r * yy r := mul_le_mul_of_nonneg_left (sqrt_le_yy hr) hx.le
    have e2 : ee r ^ 2 ≤ ee r := by nlinarith [ee_le hr]
    calc 33 * M * (1 / yy r) * (4 * r ^ 2 * ee r ^ 2) = 132 * (M * (r * (r / yy r) * ee r ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have h2 : 24 * M * cmpL r * (2 * (1 + r) ^ 2 * ee r ^ 2 / r) ≤ 48 * (M * (r * √r * ee r)) := by
    have e1 : 24 * M * cmpL r * (2 * (1 + r) ^ 2 * ee r ^ 2 / r) = 48 * (M * (r * (r / (1 + r)) * ee r)) := by
      rw [cmpL]; field_simp; ring
    have e2 : r / (1 + r) ≤ √r := by
      rw [div_le_iff₀ (by linarith)]
      calc r = √r * √r := hr2.symm
        _ ≤ √r * (1 + r) := mul_le_mul_of_nonneg_left (sqrt_le_rho hr) hx.le
    rw [e1]; gcongr
  have h3 : 0 ≤ M * (r * √r * ee r) := by positivity
  calc _ ≤ _ := h
    _ ≤ 132 * (M * (r * √r * ee r)) + 48 * (M * (r * √r * ee r)) := add_le_add h1 h2
    _ ≤ _ := by linarith

/-- |k| ≤ C M r/(yρ) -/
theorem bdK (H : SrcL M f g) (hr : 0 < r) : |opK f g r| ≤ 400 * M * (r / (yy r * (1 + r))) := by
  have hM := H.M0
  have he := ee_pos r
  have hy := yy_pos hr
  have h := abs_pair (H.tail hr).2 (H.head hr).2 (bd_kL hr) (bd_kC hr)
  rw [ee_sq] at h
  have h1 : 33 * M * (1 / yy r) * (2 * r / (1 + r)) = 66 * (M * (r / (yy r * (1 + r)))) := by
    field_simp; ring
  have h2 : 24 * M * cmpL r * (4 * (1 + r) ^ 2 * (ee r ^ 2) ^ 2 / r ^ 2)
      ≤ 96 * (M * (r / (yy r * (1 + r)))) := by
    have e1 : 24 * M * cmpL r * (4 * (1 + r) ^ 2 * (ee r ^ 2) ^ 2 / r ^ 2)
        = 96 * (M * (r / (yy r * (1 + r)))) * (yy r * ee r ^ 3) := by
      rw [cmpL]; field_simp; ring
    have e2 : yy r * ee r ^ 3 ≤ 1 := by
      have e3 : ee r ^ 3 ≤ ee r ^ 2 := pow_le_pow_of_le_one he.le (ee_le hr) (by norm_num)
      have e4 := yy_le hr
      calc yy r * ee r ^ 3 ≤ (1 + r) * ee r ^ 2 := by gcongr
        _ ≤ 1 := rho_ee2 r
    rw [e1]
    exact mul_le_of_le_one_right (by positivity) e2
  have h3 : 0 ≤ M * (r / (yy r * (1 + r))) := by positivity
  calc _ ≤ _ := h
    _ ≤ 66 * (M * (r / (yy r * (1 + r)))) + 96 * (M * (r / (yy r * (1 + r)))) := add_le_add h1.le h2
    _ ≤ _ := by linarith

end CFT.PsMonopole
