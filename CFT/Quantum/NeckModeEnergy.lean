/-
  鍵 K1（XI.4 の解析の部分）：首の上の揺らぎ ψ_ηη = ψ_χχ − μψ/sin²χ（端で 0）のエネルギー保存と、
  μ ≥ −1/4 のときの Hardy の不等式による全時刻の評価 ∫ψ² ≤ 4E。首の長さによらない。
  方程式の由来は `HiggsLinearized`、見出しは `HiggsNeckStability`。
-/
import CFT.Quantum.CapLinearizedEquations
import CFT.Spherical.HiggsSupportedNeck
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Data.Real.Pi.Bounds

namespace CFT.HiggsConf -- 首の揺らぎのエネルギーの評価

open Real Set Filter Topology MeasureTheory CFT.DAlembert CFT.ReducedAction CFT.NeckIsometry CFT.TraceKey
  CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.CapLinear

/-! ### 2. エネルギーの保存 -/

/-- 補題（重）：帯の上で C¹ 級の e について、∫_a^b e(η, χ) dχ は η で微分でき、微分は中に入る。
    仮定：0 < a ≤ b < π -/
theorem slice_integral_deriv {e : ℝ × ℝ → ℝ} (he : ContDiffOn ℝ 1 e strip) {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (hb : b < π) (η₀ : ℝ) :
    HasDerivAt (fun η => ∫ χ in a..b, e (η, χ)) (∫ χ in a..b, pE e (η₀, χ)) η₀ := by
  have hsub : ∀ η : ℝ, ∀ χ ∈ Icc a b, ((η, χ) : ℝ × ℝ) ∈ strip := fun η χ h =>
    ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
  have hin : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have sl : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f strip → ∀ η : ℝ, ContinuousOn (fun χ => f (η, χ)) (Icc a b) :=
    fun hf η => hf.comp (continuous_const.prod_mk continuous_id).continuousOn fun χ hχ => hsub η χ hχ
  have cE := pE_cont isOpen_strip he
  obtain ⟨C, hC⟩ := ((isCompact_closedBall η₀ 1).prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (cE.mono fun z hz => hsub z.1 z.2 hz.2)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun η χ => e (η, χ))
    (F' := fun η χ => pE e (η, χ)) (bound := fun _ => C) (ε := 1) one_pos ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun η => ((sl he.continuousOn η).mono hin).aestronglyMeasurable measurableSet_uIoc
  · exact (sl he.continuousOn η₀).intervalIntegrable_of_Icc hab
  · exact ((sl cE η₀).mono hin).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun χ hχ η hη => hC (η, χ) ⟨Metric.ball_subset_closedBall hη, hin hχ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun χ hχ η _ => line_pE (diff_of_C1 isOpen_strip he (hsub η χ (hin hχ)))

/-- エネルギー密度 ψ_η² + ψ_χ² + μψ²/sin²χ（定義） -/
noncomputable def eDen (μ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pE w p * pE w p + (pC w p * pC w p + μ * ((sin p.2)⁻¹ * (sin p.2)⁻¹) * (w p * w p))

/-- 補題（中）：エネルギー密度は帯の上で C¹ 級。仮定：ψ は C² 級 -/
theorem eDen_C1 (μ : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) : ContDiffOn ℝ 1 (eDen μ w) strip := by
  have A := pE_C1 isOpen_strip hw
  have B := pC_C1 isOpen_strip hw
  have D : ContDiffOn ℝ 1 w strip := hw.of_le one_le_two
  have S : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (sin p.2)⁻¹) strip :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn.inv fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  exact (A.mul A).add ((B.mul B).add ((contDiffOn_const.mul (S.mul S)).mul (D.mul D)))

/-- 定理（重）：エネルギーの保存。ψ_ηη = ψ_χχ − μψ/sin²χ（a ≤ χ ≤ b）、ψ(η, a) = ψ(η, b) = 0 なら
    ∫_a^b (ψ_η² + ψ_χ² + μψ²/sin²χ) dχ は η によらない。仮定：ψ は C² 級、0 < a ≤ b < π -/
theorem energy_conserved (μ : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (hb : b < π)
    (heq : ∀ η : ℝ, ∀ χ ∈ Icc a b, pE (pE w) (η, χ) = pC (pC w) (η, χ) - μ * (sin χ)⁻¹ ^ 2 * w (η, χ))
    (hwa : ∀ η : ℝ, w (η, a) = 0) (hwb : ∀ η : ℝ, w (η, b) = 0) (s t : ℝ) :
    ∫ χ in a..b, eDen μ w (s, χ) = ∫ χ in a..b, eDen μ w (t, χ) := by
  have hsub : ∀ η : ℝ, ∀ χ ∈ Icc a b, ((η, χ) : ℝ × ℝ) ∈ strip := fun η χ h =>
    ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
  have dA := pE_C1 isOpen_strip hw
  have dB := pC_C1 isOpen_strip hw
  have hE := eDen_C1 μ hw
  -- 境界では ψ_η = 0
  have za : ∀ η : ℝ, pE w (η, a) = 0 := fun η => by
    have k := line_pE (diff_of_C2 isOpen_strip hw (hsub η a ⟨le_rfl, hab⟩))
    rw [show (fun s : ℝ => w (s, a)) = fun _ => 0 from funext hwa] at k
    exact k.unique (hasDerivAt_const η 0)
  have zb : ∀ η : ℝ, pE w (η, b) = 0 := fun η => by
    have k := line_pE (diff_of_C2 isOpen_strip hw (hsub η b ⟨hab, le_rfl⟩))
    rw [show (fun s : ℝ => w (s, b)) = fun _ => 0 from funext hwb] at k
    exact k.unique (hasDerivAt_const η 0)
  have D : ∀ η : ℝ, HasDerivAt (fun η => ∫ χ in a..b, eDen μ w (η, χ)) 0 η := by
    intro η
    refine (slice_integral_deriv hE hab ha hb η).congr_deriv ?_
    -- 密度の微分は流れの χ 微分
    have pt : ∀ χ ∈ Icc a b, pE (eDen μ w) (η, χ)
        = 2 * (pC (pE w) (η, χ) * pC w (η, χ) + pE w (η, χ) * pC (pC w) (η, χ)) := by
      intro χ hχ
      have hp := hsub η χ hχ
      have k1 := line_pE (diff_of_C1 isOpen_strip dA hp)
      have k2 := line_pE (diff_of_C1 isOpen_strip dB hp)
      have k3 := line_pE (diff_of_C2 isOpen_strip hw hp)
      have k : HasDerivAt (fun s : ℝ => eDen μ w (s, χ))
          (pE (pE w) (η, χ) * pE w (η, χ) + pE w (η, χ) * pE (pE w) (η, χ)
            + (pE (pC w) (η, χ) * pC w (η, χ) + pC w (η, χ) * pE (pC w) (η, χ)
              + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (pE w (η, χ) * w (η, χ) + w (η, χ) * pE w (η, χ)))) η :=
        (k1.mul k1).add ((k2.mul k2).add ((k3.mul k3).const_mul (μ * ((sin χ)⁻¹ * (sin χ)⁻¹))))
      rw [(line_pE (diff_of_C1 isOpen_strip hE hp)).unique k, mixed_symm_open isOpen_strip hw hp, heq η χ hχ]
      ring1
    have cg : ∫ χ in a..b, pE (eDen μ w) (η, χ)
        = ∫ χ in a..b, 2 * (pC (pE w) (η, χ) * pC w (η, χ) + pE w (η, χ) * pC (pC w) (η, χ)) := by
      refine intervalIntegral.integral_congr fun χ hχ => ?_
      rw [uIcc_of_le hab] at hχ
      exact pt χ hχ
    have sl : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f strip → ContinuousOn (fun χ => f (η, χ)) (Icc a b) :=
      fun hf => hf.comp (continuous_const.prod_mk continuous_id).continuousOn fun χ hχ => hsub η χ hχ
    have cc : ContinuousOn (fun χ => 2 * (pC (pE w) (η, χ) * pC w (η, χ) + pE w (η, χ) * pC (pC w) (η, χ))) (Icc a b) :=
      continuousOn_const.mul (((sl (pC_cont isOpen_strip dA)).mul (sl dB.continuousOn)).add
        ((sl dA.continuousOn).mul (sl (pC_cont isOpen_strip dB))))
    have F : ∀ χ ∈ uIcc a b, HasDerivAt (fun x : ℝ => 2 * (pE w (η, x) * pC w (η, x)))
        (2 * (pC (pE w) (η, χ) * pC w (η, χ) + pE w (η, χ) * pC (pC w) (η, χ))) χ := by
      intro χ hχ
      rw [uIcc_of_le hab] at hχ
      have hp := hsub η χ hχ
      exact ((line_pC (diff_of_C1 isOpen_strip dA hp)).mul (line_pC (diff_of_C1 isOpen_strip dB hp))).const_mul 2
    rw [cg, intervalIntegral.integral_eq_sub_of_hasDerivAt F (cc.intervalIntegrable_of_Icc hab), za η, zb η]
    ring1
  exact is_const_of_deriv_eq_zero (fun η => (D η).differentiableAt) (fun η => (D η).deriv) s t

/-! ### 3. Hardy の不等式と安定性 -/

/-- 定理（重）：Hardy の不等式（余りつき）。f(a) = f(b) = 0、μ ≥ −1/4 なら ∫(f′² + μf²/sin²χ) ≥ ¼∫f²。
    仮定：[a, b] の各点で f′ = f1、f1 は連続、0 < a ≤ b < π -/
theorem hardy_coercive {μ a b : ℝ} (hμ : -1 / 4 ≤ μ) (hab : a ≤ b) (ha : 0 < a) (hb : b < π) {f f1 : ℝ → ℝ}
    (hf : ∀ χ ∈ Icc a b, HasDerivAt f (f1 χ) χ) (hc : ContinuousOn f1 (Icc a b)) (fa : f a = 0) (fb : f b = 0) :
    1 / 4 * ∫ χ in a..b, f χ * f χ
      ≤ ∫ χ in a..b, (f1 χ * f1 χ + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (f χ * f χ)) := by
  have hs : ∀ χ ∈ Icc a b, sin χ ≠ 0 := fun χ h =>
    (sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha h.1) (lt_of_le_of_lt h.2 hb)).ne'
  have cf : ContinuousOn f (Icc a b) := fun χ h => (hf χ h).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun χ => (sin χ)⁻¹) (Icc a b) := Real.continuous_sin.continuousOn.inv₀ hs
  have cI : ContinuousOn (fun χ => f1 χ * f1 χ + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (f χ * f χ)) (Icc a b) :=
    (hc.mul hc).add ((continuousOn_const.mul (cs.mul cs)).mul (cf.mul cf))
  have cP : ContinuousOn (fun χ => 1 / 2 * ((-sin χ * (sin χ)⁻¹ + cos χ * (-(cos χ * ((sin χ)⁻¹ * (sin χ)⁻¹)))) * (f χ * f χ)
      + cos χ * (sin χ)⁻¹ * (f1 χ * f χ + f χ * f1 χ))) (Icc a b) :=
    continuousOn_const.mul ((((Real.continuous_sin.continuousOn.neg.mul cs).add (Real.continuous_cos.continuousOn.mul
      (Real.continuous_cos.continuousOn.mul (cs.mul cs)).neg)).mul (cf.mul cf)).add
      ((Real.continuous_cos.continuousOn.mul cs).mul ((hc.mul cf).add (cf.mul hc))))
  have F : ∀ χ ∈ uIcc a b, HasDerivAt (fun x : ℝ => 1 / 2 * (cos x * (sin x)⁻¹ * (f x * f x)))
      (1 / 2 * ((-sin χ * (sin χ)⁻¹ + cos χ * (-(cos χ * ((sin χ)⁻¹ * (sin χ)⁻¹)))) * (f χ * f χ)
        + cos χ * (sin χ)⁻¹ * (f1 χ * f χ + f χ * f1 χ))) χ := by
    intro χ hχ
    rw [uIcc_of_le hab] at hχ
    have k := hf χ hχ
    refine ((((Real.hasDerivAt_cos χ).mul ((Real.hasDerivAt_sin χ).inv (hs χ hχ))).mul (k.mul k)).const_mul
      (1 / 2)).congr_deriv ?_
    try beta_reduce
    ring1
  have hP := intervalIntegral.integral_eq_sub_of_hasDerivAt F (cP.intervalIntegrable_of_Icc hab)
  rw [fa, fb] at hP
  have hP0 : ∫ χ in a..b, 1 / 2 * ((-sin χ * (sin χ)⁻¹ + cos χ * (-(cos χ * ((sin χ)⁻¹ * (sin χ)⁻¹)))) * (f χ * f χ)
      + cos χ * (sin χ)⁻¹ * (f1 χ * f χ + f χ * f1 χ)) = 0 := hP.trans (by ring1)
  have iI := cI.intervalIntegrable_of_Icc (μ := volume) hab
  have iP := cP.intervalIntegrable_of_Icc (μ := volume) hab
  have i4 : IntervalIntegrable (fun χ => 1 / 4 * (f χ * f χ)) volume a b :=
    (continuousOn_const.mul (cf.mul cf)).intervalIntegrable_of_Icc hab
  have m := intervalIntegral.integral_mono_on hab i4 (iI.sub iP) fun χ hχ => by
    have hsi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ (hs χ hχ)
    have hsc := sin_sq_add_cos_sq χ
    have e1 : 0 ≤ (f1 χ - 1 / 2 * cos χ * (sin χ)⁻¹ * f χ) ^ 2 := sq_nonneg _
    have e2 : 0 ≤ (μ + 1 / 4) * ((sin χ)⁻¹ * (sin χ)⁻¹ * (f χ * f χ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have e3 : f1 χ * f1 χ + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (f χ * f χ)
        - 1 / 2 * ((-sin χ * (sin χ)⁻¹ + cos χ * (-(cos χ * ((sin χ)⁻¹ * (sin χ)⁻¹)))) * (f χ * f χ)
          + cos χ * (sin χ)⁻¹ * (f1 χ * f χ + f χ * f1 χ)) - 1 / 4 * (f χ * f χ)
        = (f1 χ - 1 / 2 * cos χ * (sin χ)⁻¹ * f χ) ^ 2 + (μ + 1 / 4) * ((sin χ)⁻¹ * (sin χ)⁻¹ * (f χ * f χ)) := by
      linear_combination (-(sin χ * f χ ^ 2 * (sin χ)⁻¹) / 4 + f χ ^ 2 / 4) * hsi + (f χ ^ 2 * (sin χ)⁻¹ ^ 2 / 4) * hsc
    linarith
  rw [intervalIntegral.integral_sub iI iP, hP0, sub_zero, intervalIntegral.integral_const_mul] at m
  exact m

/-- 首の揺らぎの安定性（定理・重）。μ ≥ −1/4、どの 0 < a ≤ b < π でも、端で 0 の解は
    ∫ψ(η, ·)² ≤ 4E、∫ψ_η(η, ·)² ≤ E をすべての時刻でみたす（E は時刻 0 のエネルギー）。
    仮定：ψ は帯の上で C² 級、[a, b] で ψ_ηη = ψ_χχ − μψ/sin²χ -/
theorem neck_mode_bounded {μ : ℝ} (hμ : -1 / 4 ≤ μ) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w strip) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < π)
    (heq : ∀ η : ℝ, ∀ χ ∈ Icc a b, pE (pE w) (η, χ) = pC (pC w) (η, χ) - μ * (sin χ)⁻¹ ^ 2 * w (η, χ))
    (hwa : ∀ η : ℝ, w (η, a) = 0) (hwb : ∀ η : ℝ, w (η, b) = 0) (η : ℝ) :
    ∫ χ in a..b, w (η, χ) * w (η, χ) ≤ 4 * ∫ χ in a..b, eDen μ w (0, χ) ∧
    ∫ χ in a..b, pE w (η, χ) * pE w (η, χ) ≤ ∫ χ in a..b, eDen μ w (0, χ) := by
  have hsub : ∀ χ ∈ Icc a b, ((η, χ) : ℝ × ℝ) ∈ strip := fun χ h =>
    ⟨lt_of_lt_of_le ha h.1, lt_of_le_of_lt h.2 hb⟩
  have sl : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f strip → ContinuousOn (fun χ => f (η, χ)) (Icc a b) :=
    fun hf => hf.comp (continuous_const.prod_mk continuous_id).continuousOn fun χ hχ => hsub χ hχ
  have cA := sl (pE_C1 isOpen_strip hw).continuousOn
  have cB := sl (pC_C1 isOpen_strip hw).continuousOn
  have cw := sl hw.continuousOn
  have cs : ContinuousOn (fun χ => (sin χ)⁻¹) (Icc a b) := Real.continuous_sin.continuousOn.inv₀ fun χ h =>
    (sin_pos_of_pos_of_lt_pi (hsub χ h).1 (hsub χ h).2).ne'
  have H := hardy_coercive hμ hab ha hb (f := fun χ => w (η, χ)) (f1 := fun χ => pC w (η, χ))
    (fun χ h => line_pC (diff_of_C2 isOpen_strip hw (hsub χ h))) cB (hwa η) (hwb η)
  have i1 : IntervalIntegrable (fun χ => pE w (η, χ) * pE w (η, χ)) volume a b :=
    (cA.mul cA).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun χ => pC w (η, χ) * pC w (η, χ)
      + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (w (η, χ) * w (η, χ))) volume a b :=
    ((cB.mul cB).add ((continuousOn_const.mul (cs.mul cs)).mul (cw.mul cw))).intervalIntegrable_of_Icc hab
  have E : ∫ χ in a..b, eDen μ w (0, χ) = (∫ χ in a..b, pE w (η, χ) * pE w (η, χ))
      + ∫ χ in a..b, (pC w (η, χ) * pC w (η, χ) + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (w (η, χ) * w (η, χ))) :=
    (energy_conserved μ hw hab ha hb heq hwa hwb 0 η).trans (intervalIntegral.integral_add i1 i2)
  have n1 : 0 ≤ ∫ χ in a..b, pE w (η, χ) * pE w (η, χ) :=
    intervalIntegral.integral_nonneg_of_forall hab fun χ => mul_self_nonneg _
  have n2 : 0 ≤ ∫ χ in a..b, w (η, χ) * w (η, χ) :=
    intervalIntegral.integral_nonneg_of_forall hab fun χ => mul_self_nonneg _
  constructor <;> linarith

/-- 定理（重）：指数で成長するモードはない。μ ≥ −1/4 で u″ = (σ² + μ/sin²χ)u、u(a) = u(b) = 0 なら [a, b] で u = 0
    （ψ = e^{ση}u(χ) の形の解がない。σ は任意の実数）。仮定：[a, b] の各点で u′ = u1、u1′ = 右辺 -/
theorem no_exponential_mode {μ σ a b : ℝ} (hμ : -1 / 4 ≤ μ) (hab : a < b) (ha : 0 < a) (hb : b < π) {u u1 : ℝ → ℝ}
    (h1 : ∀ χ ∈ Icc a b, HasDerivAt u (u1 χ) χ)
    (h2 : ∀ χ ∈ Icc a b, HasDerivAt u1 ((σ ^ 2 + μ * ((sin χ)⁻¹ * (sin χ)⁻¹)) * u χ) χ) (ua : u a = 0) (ub : u b = 0) :
    ∀ χ ∈ Icc a b, u χ = 0 := by
  have cu : ContinuousOn u (Icc a b) := fun χ h => (h1 χ h).continuousAt.continuousWithinAt
  have cv : ContinuousOn u1 (Icc a b) := fun χ h => (h2 χ h).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun χ => (sin χ)⁻¹) (Icc a b) := Real.continuous_sin.continuousOn.inv₀ fun χ h =>
    (sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha h.1) (lt_of_le_of_lt h.2 hb)).ne'
  have H := hardy_coercive hμ hab.le ha hb h1 cv ua ub
  have cI : ContinuousOn (fun χ => u1 χ * u1 χ + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (u χ * u χ)) (Icc a b) :=
    (cv.mul cv).add ((continuousOn_const.mul (cs.mul cs)).mul (cu.mul cu))
  have c2 : ContinuousOn (fun χ => σ ^ 2 * (u χ * u χ)) (Icc a b) := continuousOn_const.mul (cu.mul cu)
  -- (u u′)′ = u′² + u u″
  have F : ∀ χ ∈ uIcc a b, HasDerivAt (fun x => u x * u1 x)
      (u1 χ * u1 χ + μ * ((sin χ)⁻¹ * (sin χ)⁻¹) * (u χ * u χ) + σ ^ 2 * (u χ * u χ)) χ := by
    intro χ hχ
    rw [uIcc_of_le hab.le] at hχ
    exact ((h1 χ hχ).mul (h2 χ hχ)).congr_deriv (by ring1)
  have K := intervalIntegral.integral_eq_sub_of_hasDerivAt F ((cI.add c2).intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_add (cI.intervalIntegrable_of_Icc hab.le) (c2.intervalIntegrable_of_Icc hab.le),
    intervalIntegral.integral_const_mul, ua, ub, zero_mul, zero_mul, sub_zero] at K
  have n2 : 0 ≤ ∫ χ in a..b, u χ * u χ := intervalIntegral.integral_nonneg_of_forall hab.le fun χ => mul_self_nonneg _
  have n3 : 0 ≤ σ ^ 2 * ∫ χ in a..b, u χ * u χ := mul_nonneg (sq_nonneg σ) n2
  intro χ hχ
  by_contra hne
  have pos : (∫ _x in a..b, (0 : ℝ)) < ∫ x in a..b, u x * u x :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab continuousOn_const (cu.mul cu)
      (fun x _ => mul_self_nonneg _) ⟨χ, hχ, mul_self_pos.mpr hne⟩
  rw [intervalIntegral.integral_zero] at pos
  linarith

/-- 定理（中）：空虚でないこと。m_W²ℓ² = 1（μ = 0）では、ψ = cos(kη) sin(k(χ − a))、k(b − a) = π は、
    [a, b] で方程式と境界条件をみたす 0 でない解 -/
theorem standing_wave {a b k : ℝ} (hk : k * (b - a) = π) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a))) strip ∧
    (∀ η χ : ℝ, pE (pE fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a))) (η, χ)
      = pC (pC fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a))) (η, χ)) ∧
    (∀ η : ℝ, cos (k * η) * sin (k * (a - a)) = 0 ∧ cos (k * η) * sin (k * (b - a)) = 0) := by
  have l1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => k * s) k x := fun x => by simpa using (hasDerivAt_id' x).const_mul k
  have l2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => k * (s - a)) k x := fun x => by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul k
  have dc : ∀ x : ℝ, HasDerivAt (fun s => cos (k * s)) (-sin (k * x) * k) x := fun x => (l1 x).cos
  have ds : ∀ x : ℝ, HasDerivAt (fun s => sin (k * s)) (cos (k * x) * k) x := fun x => (l1 x).sin
  have dS : ∀ x : ℝ, HasDerivAt (fun s => sin (k * (s - a))) (cos (k * (x - a)) * k) x := fun x => (l2 x).sin
  have dC : ∀ x : ℝ, HasDerivAt (fun s => cos (k * (s - a))) (-sin (k * (x - a)) * k) x := fun x => (l2 x).cos
  have g1 : ContDiff ℝ 2 fun p : ℝ × ℝ => cos (k * p.1) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have g2 : ContDiff ℝ 2 fun p : ℝ × ℝ => sin (k * p.1) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have g3 : ContDiff ℝ 2 fun p : ℝ × ℝ => sin (k * (p.2 - a)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have g4 : ContDiff ℝ 2 fun p : ℝ × ℝ => cos (k * (p.2 - a)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have d1 : Differentiable ℝ fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a)) := (g1.mul g3).differentiable (by norm_num)
  have d2 : Differentiable ℝ fun p : ℝ × ℝ => -sin (k * p.1) * k * sin (k * (p.2 - a)) :=
    ((g2.neg.mul contDiff_const).mul g3).differentiable (by norm_num)
  have d3 : Differentiable ℝ fun p : ℝ × ℝ => cos (k * p.1) * (cos (k * (p.2 - a)) * k) :=
    (g1.mul (g4.mul contDiff_const)).differentiable (by norm_num)
  have e1 : (pE fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a)))
      = fun p : ℝ × ℝ => -sin (k * p.1) * k * sin (k * (p.2 - a)) := funext fun p =>
    (line_pE (t := p.1) (x := p.2) (d1 _)).unique ((dc p.1).mul_const (sin (k * (p.2 - a))))
  have e2 : (pC fun p : ℝ × ℝ => cos (k * p.1) * sin (k * (p.2 - a)))
      = fun p : ℝ × ℝ => cos (k * p.1) * (cos (k * (p.2 - a)) * k) := funext fun p =>
    (line_pC (t := p.1) (x := p.2) (d1 _)).unique ((dS p.2).const_mul (cos (k * p.1)))
  refine ⟨(g1.mul g3).contDiffOn, fun η χ => ?_, fun η => ⟨?_, ?_⟩⟩
  · rw [e1, e2]
    have a1 := (line_pE (d2 (η, χ))).unique ((((ds η).neg).mul_const k).mul_const (sin (k * (χ - a))))
    have a2 := (line_pC (d3 (η, χ))).unique (((dC χ).mul_const k).const_mul (cos (k * η)))
    rw [a1, a2]
    ring1
  · rw [sub_self, mul_zero, sin_zero, mul_zero]
  · rw [hk, sin_pi, mul_zero]

/-! ### 4. 条件の読みかえと見出し -/

/-- 定理（中）：m_W²ℓ² ≥ 3/4 ⇔ |v| ≥ √(3/(16π)) M_Pl。0.244 < √(3/(16π)) < 0.245。
    仮定：g ≠ 0、M > 0、G = 1/M²、ℓ² = 4πG/g² -/
theorem planck_threshold {G g v l M : ℝ} (hg : g ≠ 0) (hM : 0 < M) (hG : G = 1 / M ^ 2) (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    (3 / 4 ≤ (g * v) ^ 2 * l ^ 2 ↔ √(3 / (16 * π)) * M ≤ |v|) ∧ 0.244 < √(3 / (16 * π)) ∧ √(3 / (16 * π)) < 0.245 := by
  have hp := Real.pi_pos
  have p1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have p2 : π < (3.1416 : ℝ) := Real.pi_lt_d4
  obtain ⟨-, q2, -⟩ := CFT.HiggsNeck.planck_condition g v M hg hM
  obtain ⟨q1, -, -⟩ := CFT.HiggsNeck.planck_condition g v M hg hM
  have e : (g * v) ^ 2 * l ^ 2 = 4 * π * v ^ 2 / M ^ 2 := by
    rw [hl, hG]
    exact q1
  have h0 : 0 ≤ 3 / (16 * π) := by positivity
  have sq0 : (√(3 / (16 * π)) * M) ^ 2 = 3 * M ^ 2 / (16 * π) := by
    rw [mul_pow, Real.sq_sqrt h0]
    ring1
  refine ⟨?_, ?_, ?_⟩
  · rw [e, q2, ← sq0]
    constructor
    · intro h
      exact le_of_sq_le_sq (h.trans_eq (sq_abs v).symm) (abs_nonneg v)
    · intro h
      have k := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hM.le) h 2
      rwa [sq_abs] at k
  · refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end CFT.HiggsConf
