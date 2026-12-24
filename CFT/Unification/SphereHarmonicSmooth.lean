/-
  C² の調和関数は滑らか（X.10-B で `Harm` に C³ を仮定しないため）。

  * 平均値の性質：Δf = 0 なら ∫_S f(x + rω)dσ = Vol(S) f(x)（`mean_value`、球面の発散定理から）
  * 回転対称で台がコンパクトな滑らかな関数 φ との合成積は f の定数倍なので、f は滑らか（`harmonic_smooth`）
  外部の定理は入力に使わない。
-/
import CFT.Unification.SphereDivergence
import CFT.Unification.SphereYamabe
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.SphereVar -- 調和関数の滑らかさ（X.10-B）。監査ずみの組。

open Finset MeasureTheory Metric Filter Topology

variable {n : ℕ} {f : V (n + 1) → ℝ}

/-- 補題（中）：f(x + rω) の r についての微分 -/
theorem hasDerivAt_radial (hf : Differentiable ℝ f) (x w : V (n + 1)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • w)) (fderiv ℝ f (x + r • w) w) r := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • w) w r := by
    have := ((hasDerivAt_id r).smul_const w).const_add x
    rwa [one_smul] at this
  exact (hf _).hasFDerivAt.comp_hasDerivAt r h1

/-- 補題（中）：Df(x + rω)ω の r についての微分 -/
theorem hasDerivAt_radial2 (hf : ContDiff ℝ 2 f) (x w : V (n + 1)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • w) w) (D2 f (x + r • w) w w) r := by
  have h := hasDerivAt_radial (f := fun y => fderiv ℝ f y w) ((contDiff_partial hf w).differentiable le_rfl) x w r
  rwa [fderiv_partial hf] at h

/-- 補題（重）：調和関数では n∫Df(x+rω)ω dσ + r∫D²f(x+rω)(ω,ω)dσ = 0 -/
theorem radial_identity (hf : ContDiff ℝ 2 f) (hh : ∀ x, lapE f x = 0) (x : V (n + 1)) (r : ℝ) :
    (n : ℝ) * sint (fun w => fderiv ℝ f (x + r • w) w) + r * sint (fun w => D2 f (x + r • w) w w) = 0 := by
  have ha : ContDiff ℝ 1 fun y : V (n + 1) => x + r • y := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hd := sint_div (g := fun b y => fderiv ℝ f (x + r • y) (e b)) fun b => (contDiff_partial hf (e b)).comp ha
  have c1 : Continuous fun y : V (n + 1) => x + r • y := ha.continuous
  have k1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have k2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
  have q1 : CS fun w : V (n + 1) => fderiv ℝ f (x + r • w) w := CS.of ((k1.comp c1).clm_apply continuous_id)
  have q2 : CS fun w : V (n + 1) => D2 f (x + r • w) w w :=
    CS.of (((k2.comp c1).clm_apply continuous_id).clm_apply continuous_id)
  have h : sint (fun w : V (n + 1) => -(n : ℝ) * fderiv ℝ f (x + r • w) w + -r * D2 f (x + r • w) w w) = 0 := by
    refine Eq.trans (sint_congr fun y _ => ?_) hd
    have hD : ∀ b w, fderiv ℝ (fun y : V (n + 1) => fderiv ℝ f (x + r • y) (e b)) y w
        = r * D2 f (x + r • y) w (e b) := by
      intro b w
      have h1 : HasFDerivAt (fun y : V (n + 1) => x + r • y) (r • ContinuousLinearMap.id ℝ (V (n + 1))) y :=
        ((hasFDerivAt_id y).const_smul r).const_add x
      have h2 := (((contDiff_partial hf (e b)).differentiable le_rfl) (x + r • y)).hasFDerivAt.comp y h1
      have h3 : fderiv ℝ (fun y : V (n + 1) => fderiv ℝ f (x + r • y) (e b)) y = _ := h2.fderiv
      rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        _root_.map_smul, smul_eq_mul, fderiv_partial hf]
    have s1 : ∑ b, y b * fderiv ℝ f (x + r • y) (e b) = fderiv ℝ f (x + r • y) y := clm_sum _ y
    have s2 : ∑ b, y b * D2 f (x + r • y) y (e b) = D2 f (x + r • y) y y :=
      clm_sum (fderiv ℝ (fderiv ℝ f) (x + r • y) y) y
    have s3 : ∑ b, D2 f (x + r • y) (e b) (e b) = 0 := hh _
    have hR : ∀ b, fderiv ℝ (fun y : V (n + 1) => fderiv ℝ f (x + r • y) (e b)) y (e b)
          - (((n + 1 : ℕ) : ℝ) - 1) * (y b * fderiv ℝ f (x + r • y) (e b))
          - y b * fderiv ℝ (fun y : V (n + 1) => fderiv ℝ f (x + r • y) (e b)) y y
        = r * D2 f (x + r • y) (e b) (e b) - (n : ℝ) * (y b * fderiv ℝ f (x + r • y) (e b))
          - r * (y b * D2 f (x + r • y) y (e b)) := by
      intro b
      rw [hD, hD]
      push_cast
      ring
    rw [sum_congr rfl fun b _ => hR b, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, s1, s2, s3]
    ring
  have q3 : CS fun w : V (n + 1) => -(n : ℝ) * fderiv ℝ f (x + r • w) w := Continuous.mul continuous_const q1
  have q4 : CS fun w : V (n + 1) => -r * D2 f (x + r • w) w w := Continuous.mul continuous_const q2
  rw [sint_add q3 q4, sint_cmul, sint_cmul] at h
  linarith

/-- 定理（重）：平均値の性質 -/
theorem mean_value (hn : 1 ≤ n) (hf : ContDiff ℝ 2 f) (hh : ∀ x, lapE f x = 0) (x : V (n + 1)) (r : ℝ) :
    sint (fun w => f (x + r • w)) = vol (n + 1) * f x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have k1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have k2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
  have cp : Continuous fun p : ℝ × Sph (n + 1) => x + p.1 • (p.2 : V (n + 1)) :=
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have cs : ∀ t : ℝ, Continuous fun w : Sph (n + 1) => x + t • (w : V (n + 1)) := fun t =>
    continuous_const.add (continuous_const.smul continuous_subtype_val)
  have cw : Continuous fun p : ℝ × Sph (n + 1) => (p.2 : V (n + 1)) := continuous_subtype_val.comp continuous_snd
  have d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => sint fun w => f (x + s • w))
      (sint fun w => fderiv ℝ f (x + t • w) w) t := fun t =>
    hasDerivAt_param (sig (n + 1)) (F := fun s (w : Sph (n + 1)) => f (x + s • (w : V (n + 1))))
      (F' := fun s (w : Sph (n + 1)) => fderiv ℝ f (x + s • (w : V (n + 1))) w) one_pos
      (fun s _ => hf.continuous.comp (cs s)) ((k1.comp cp).clm_apply cw).continuousOn
      (fun s _ w => hasDerivAt_radial hdf x w s)
  have d2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => sint fun w => fderiv ℝ f (x + s • w) w)
      (sint fun w => D2 f (x + t • w) w w) t := fun t =>
    hasDerivAt_param (sig (n + 1)) (F := fun s (w : Sph (n + 1)) => fderiv ℝ f (x + s • (w : V (n + 1))) w)
      (F' := fun s (w : Sph (n + 1)) => D2 f (x + s • (w : V (n + 1))) w w) one_pos
      (fun s _ => (k1.comp (cs s)).clm_apply continuous_subtype_val)
      (((k2.comp cp).clm_apply cw).clm_apply cw).continuousOn (fun s _ w => hasDerivAt_radial2 hf x w s)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set M1 : ℝ → ℝ := fun t => sint fun w : V (m + 1 + 1) => fderiv ℝ f (x + t • w) w with hM1
  have d3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ (m + 1) * M1 s) 0 t := by
    intro t
    refine ((hasDerivAt_pow (m + 1) t).mul (d2 t)).congr_deriv ?_
    have h := radial_identity hf hh x t
    rw [Nat.add_sub_cancel]
    push_cast at h ⊢
    show ((m : ℝ) + 1) * t ^ m * M1 t + t ^ (m + 1) * _ = 0
    linear_combination t ^ m * h
  have hM : ∀ t : ℝ, M1 t = 0 := by
    intro t
    by_cases ht : t = 0
    · have h := radial_identity hf hh x t
      rw [ht, zero_mul, add_zero] at h
      rw [ht]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp h).resolve_left hm
    · have h := is_const_of_deriv_eq_zero (fun t => (d3 t).differentiableAt) (fun t => (d3 t).deriv) t 0
      rw [zero_pow (Nat.succ_ne_zero m), zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  have h := is_const_of_deriv_eq_zero (fun t => (d1 t).differentiableAt)
    (fun t => (d1 t).deriv.trans (hM t)) r 0
  refine h.trans ?_
  show sint (fun w : V (m + 1 + 1) => f (x + (0 : ℝ) • w)) = _
  unfold vol
  rw [mul_comm, ← sint_cmul]
  refine sint_congr fun w _ => ?_
  rw [zero_smul, add_zero, mul_one]

/-- 定理（重）：極座標での積分（動径の測度は Mathlib の `volumeIoiPow`） -/
theorem integral_polar {g : V (n + 1) → ℝ} (hg : Integrable g volume) :
    ∫ y, g y = ∫ r : Set.Ioi (0 : ℝ), sint (fun w => g ((r : ℝ) • w))
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (V (n + 1)) - 1)) := by
  have hp := (volume : Measure (V (n + 1))).measurePreserving_homeomorphUnitSphereProd
  have he := (homeomorphUnitSphereProd (V (n + 1))).measurableEmbedding
  let F : Sph (n + 1) × Set.Ioi (0 : ℝ) → ℝ := fun p => g ((p.2 : ℝ) • (p.1 : V (n + 1)))
  have hF : ∀ y : ({0}ᶜ : Set (V (n + 1))), F (homeomorphUnitSphereProd (V (n + 1)) y) = g y := by
    intro y
    show g (‖(y : V (n + 1))‖ • (‖(y : V (n + 1))‖⁻¹ • (y : V (n + 1)))) = g y
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 y.2), one_smul]
  have h1 : ∫ y, g y = ∫ y : ({0}ᶜ : Set (V (n + 1))), g y ∂((volume : Measure (V (n + 1))).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have h2 : ∫ y : ({0}ᶜ : Set (V (n + 1))), g y ∂((volume : Measure (V (n + 1))).comap Subtype.val)
      = ∫ p, F p ∂((sig (n + 1)).prod (Measure.volumeIoiPow (Module.finrank ℝ (V (n + 1)) - 1))) := by
    rw [← hp.integral_comp he F]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hF y).symm)
  have hi : Integrable F ((sig (n + 1)).prod (Measure.volumeIoiPow (Module.finrank ℝ (V (n + 1)) - 1))) := by
    rw [← hp.integrable_comp_emb he]
    have h3 : F ∘ homeomorphUnitSphereProd (V (n + 1)) = g ∘ Subtype.val := funext hF
    rw [h3, ← (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : V (n + 1))).compl).integrable_map_iff,
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : V (n + 1))).compl).map_comap]
    exact hg.mono_measure Measure.restrict_le_self
  rw [h1, h2, integral_prod_symm F hi]
  rfl

/-- 回転対称な滑らかな関数 φ(y) = s(1 − |y|²)（定義、s は `Real.smoothTransition`） -/
noncomputable def rbump (y : V (n + 1)) : ℝ := Real.smoothTransition (1 - ip y y)

/-- 補題（中）：滑らか -/
theorem contDiff_rbump {m : ℕ∞} : ContDiff ℝ m (rbump (n := n)) := by
  have h : ContDiff ℝ m fun y : V (n + 1) => 1 - ip y y := contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  exact Real.smoothTransition.contDiff.comp h

/-- 補題（中）：台はコンパクト -/
theorem rbump_compact : HasCompactSupport (rbump (n := n)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V (n + 1)) 1) fun y hy => ?_
  rw [mem_closedBall_zero_iff, not_le] at hy
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [ip_self]
  nlinarith

/-- 定理（重）：C² の調和関数は滑らか（空間の次元 n + 1 ≥ 2） -/
theorem harmonic_smooth (hn : 1 ≤ n) (hf : ContDiff ℝ 2 f) (hh : ∀ x, lapE f x = 0) {m : ℕ∞} : ContDiff ℝ m f := by
  have cφ : Continuous (rbump (n := n)) := (contDiff_rbump (m := 0)).continuous
  have hC : 0 < ∫ y, rbump (n := n) y := by
    have hi : Integrable (rbump (n := n)) volume := cφ.integrable_of_hasCompactSupport rbump_compact
    refine (integral_pos_iff_support_of_nonneg (f := rbump (n := n)) (fun y => Real.smoothTransition.nonneg _) hi).2 ?_
    refine IsOpen.measure_pos volume (isOpen_ne_fun cφ continuous_const) ⟨0, ?_⟩
    show rbump (0 : V (n + 1)) ≠ 0
    unfold rbump
    rw [ip_self, norm_zero]
    exact (Real.smoothTransition.pos_of_pos (by norm_num)).ne'
  -- 合成積は f の定数倍
  have key : ∀ x, ∫ y, rbump y * f (x - y) = (∫ y, rbump (n := n) y) * f x := by
    intro x
    have i1 : Integrable (fun y : V (n + 1) => rbump y * f (x - y)) volume :=
      (cφ.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        rbump_compact.mul_right
    have i2 : Integrable (fun y : V (n + 1) => rbump y * f x) volume :=
      (cφ.mul continuous_const).integrable_of_hasCompactSupport rbump_compact.mul_right
    rw [← integral_mul_right, integral_polar i1, integral_polar i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hb : ∀ w : V (n + 1), ‖w‖ = 1 → rbump ((r : ℝ) • w) = Real.smoothTransition (1 - (r : ℝ) ^ 2) := by
      intro w hw
      unfold rbump
      rw [ip_self, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
    have h1 : sint (fun w : V (n + 1) => rbump ((r : ℝ) • w) * f (x - (r : ℝ) • w))
        = Real.smoothTransition (1 - (r : ℝ) ^ 2) * (vol (n + 1) * f x) := by
      rw [← mean_value hn hf hh x (-(r : ℝ)), ← sint_cmul]
      refine sint_congr fun w hw => ?_
      rw [hb w hw, neg_smul, ← sub_eq_add_neg]
    have h2 : sint (fun w : V (n + 1) => rbump ((r : ℝ) • w) * f x)
        = Real.smoothTransition (1 - (r : ℝ) ^ 2) * (vol (n + 1) * f x) := by
      unfold vol
      rw [mul_comm (sint _) (f x), ← sint_cmul, ← sint_cmul]
      refine sint_congr fun w hw => ?_
      rw [hb w hw, mul_one]
    exact h1.trans h2.symm
  have hconv : ContDiff ℝ m (convolution (rbump (n := n)) f (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    rbump_compact.contDiff_convolution_left _ contDiff_rbump hf.continuous.locallyIntegrable
  have h : f = fun x => (∫ y, rbump (n := n) y)⁻¹
      * convolution (rbump (n := n)) f (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    funext x
    have h1 : convolution (rbump (n := n)) f (ContinuousLinearMap.mul ℝ ℝ) volume x
        = ∫ y, rbump y * f (x - y) := rfl
    rw [h1, key, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  rw [h]
  exact contDiff_const.mul hconv

end CFT.SphereVar
