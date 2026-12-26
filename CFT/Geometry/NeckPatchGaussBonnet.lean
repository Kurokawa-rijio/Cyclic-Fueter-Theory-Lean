/-
  XIII.4-E（1）：首のユークリッド化 ds² = ℓ²(dx² + dy²)/sin²y（0 < y < π、曲率 −1/ℓ²）の中の、曲がった四辺形の Gauss–Bonnet の定理。

  四辺形は、正方形 [0, 1]² から ℂ = {x + iy} への C³ 級の写像 Φ の像（Jacobian > 0、0 < Im Φ < π）。辺は C³ 級の正則な曲線。
  * 面積 A = ∬ ℓ² J/sin²y、曲線 c の測地的曲率の積分 ∫k ds = ∫ (Im(c″/c′) + cot y·x′) dt（`kgd`。Christoffel 記号からの式は `kgd_eq`）
  * 内角は、角での二つの辺の接ベクトルの間の角（共形な計量なので ℂ の角と同じ）
  * −A/ℓ² + ∮k ds + Σ(π − θ_i) = 2π（`patch_gauss_bonnet`）
  証明：1 形式 Im(dΦ_s/Φ_s) + cot y dx の外微分は J/sin²y ds dt。Φ_s と Φ_t の間の角 β = arg(Φ_t/Φ_s) の変化が、二種類の辺の差を埋める。
  外部の Gauss–Bonnet の定理や回転数の定理は使わない。
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace CFT.NeckPatch

open Real Set MeasureTheory intervalIntegral Complex

set_option maxHeartbeats 1000000

/-- 接続の 1 形式 cot y dx の、速度 v での値を足した測地的曲率の密度（定義）：点 z、速度 v、加速度 a -/
noncomputable def kgd (z v a : ℂ) : ℝ := (a / v).im + Real.cos z.im / Real.sin z.im * v.re

/-- 定理（中）：計量 ℓ²(dx² + dy²)/sin²y の Christoffel 記号（Γ^x_xy = −cot y、Γ^y_xx = cot y、Γ^y_yy = −cot y）による共変加速度 D から、
    測地的曲率の密度 ⟨D, Jv⟩/|v|²（J は 90 度の回転）は `kgd` になる -/
theorem kgd_eq (z v a : ℂ) (hv : v ≠ 0) :
    (-(v.im) * (a.re + 2 * (-(Real.cos z.im / Real.sin z.im)) * (v.re * v.im))
      + v.re * (a.im + Real.cos z.im / Real.sin z.im * v.re ^ 2 + -(Real.cos z.im / Real.sin z.im) * v.im ^ 2)) / (v.re ^ 2 + v.im ^ 2)
      = kgd z v a := by
  have h : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h
    refine hv (Complex.ext ?_ ?_)
    · show v.re = 0
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    · show v.im = 0
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  unfold kgd
  rw [Complex.div_im, Complex.normSq_apply]
  have h' : v.re * v.re + v.im * v.im ≠ 0 := by
    intro k
    exact h (by linarith)
  generalize Real.cos z.im / Real.sin z.im = k
  field_simp
  ring

/-- ∂_s、∂_t（定義） -/
noncomputable def ds (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (1, 0)
noncomputable def dt (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (0, 1)

/-- 閉じた正方形（定義） -/
def Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- 首の中の曲がった四辺形（定義） -/
structure Patch (Φ : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 3 Φ
  strip : ∀ p ∈ Q, 0 < (Φ p).im ∧ (Φ p).im < π
  jac : ∀ p ∈ Q, 0 < (ds Φ p).re * (dt Φ p).im - (dt Φ p).re * (ds Φ p).im

variable {Φ : ℝ × ℝ → ℂ}

theorem smooth_ds {f : ℝ × ℝ → ℂ} {n : ℕ} (h : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (ds f) ∧ ContDiff ℝ n (dt f) := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := h.fderiv_right (by exact_mod_cast le_rfl)
  exact ⟨h1.clm_apply contDiff_const, h1.clm_apply contDiff_const⟩

/-- 補題（中）：偏微分の交換 -/
theorem ds_dt {f : ℝ × ℝ → ℂ} (h : ContDiff ℝ 2 f) (p : ℝ × ℝ) : ds (dt f) p = dt (ds f) p := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := (h1.differentiable le_rfl p).hasFDerivAt
  have a : ∀ v w, fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := fun v w => by
    have := (h2.clm_apply (hasFDerivAt_const v p)).fderiv
    rw [this]
    simp
  have s := second_derivative_symmetric (f := f) (f' := fderiv ℝ f) (fun y => (h.differentiable (by norm_num) y).hasFDerivAt) h2
  show fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [a, a]
  exact s _ _

/-- 補題（軽）：s、t の線に沿う微分 -/
theorem line_ds {f : ℝ × ℝ → ℂ} (h : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun s => f (s, t)) (ds f (s, t)) s ∧ HasDerivAt (fun t => f (s, t)) (dt f (s, t)) t := by
  have h1 := (h (s, t)).hasFDerivAt
  exact ⟨h1.comp_hasDerivAt s ((hasDerivAt_id' s).prod (hasDerivAt_const s t)), h1.comp_hasDerivAt t ((hasDerivAt_const t s).prod (hasDerivAt_id' t))⟩

/-- Φ_s、Φ_t の間の角（定義） -/
noncomputable def bet (Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := (Complex.log (dt Φ p / ds Φ p)).im

theorem im_div (a b : ℂ) : (a / b).im = (b.re * a.im - a.re * b.im) / Complex.normSq b := by
  rw [Complex.div_im]
  ring

section patch

variable (H : Patch Φ)
include H

theorem ds_ne {p : ℝ × ℝ} (hp : p ∈ Q) : ds Φ p ≠ 0 ∧ dt Φ p ≠ 0 := by
  have h := H.jac p hp
  constructor <;> intro k <;> rw [k] at h <;> simp at h

theorem quot_im {p : ℝ × ℝ} (hp : p ∈ Q) : 0 < (dt Φ p / ds Φ p).im := by
  rw [im_div]
  exact div_pos (H.jac p hp) (Complex.normSq_pos.2 (ds_ne H hp).1)

/-- 補題（中）：角 β は辺の間の角で、0 と π の間 -/
theorem bet_eq {p : ℝ × ℝ} (hp : p ∈ Q) : bet Φ p = InnerProductGeometry.angle (ds Φ p) (dt Φ p) := by
  obtain ⟨h1, h2⟩ := ds_ne H hp
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg h2 h1]
  unfold bet
  rw [Complex.log_im, abs_of_pos]
  exact (Complex.arg_nonneg_iff.2 (quot_im H hp).le).lt_of_ne fun h => (quot_im H hp).ne' (Complex.arg_eq_zero_iff.1 h.symm).2

/-- 補題（重）：β の t についての微分 -/
theorem bet_deriv {s t : ℝ} (hp : ((s, t) : ℝ × ℝ) ∈ Q) :
    HasDerivAt (fun t => bet Φ (s, t)) ((dt (dt Φ) (s, t) / dt Φ (s, t)).im - (dt (ds Φ) (s, t) / ds Φ (s, t)).im) t := by
  obtain ⟨h1, h2⟩ := ds_ne H hp
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) H.smooth
  have d1 := (line_ds (c1.differentiable (by norm_num)) s t).2
  have d2 := (line_ds (c2.differentiable (by norm_num)) s t).2
  have hz : dt Φ (s, t) / ds Φ (s, t) ∈ Complex.slitPlane := Or.inr (quot_im H hp).ne'
  have h := (d2.div d1 h1).clog_real hz
  have k := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)
  refine HasDerivAt.congr_deriv (f := fun t => bet Φ (s, t)) k ?_
  rw [← Complex.sub_im]
  show Complex.im _ = _
  congr 1
  field_simp
  ring

/-- 1 形式 Im(dΦ_s/Φ_s) + cot y dx の二つの成分（定義） -/
noncomputable def fP (Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := (ds (ds Φ) p / ds Φ p).im + Real.cos (Φ p).im / Real.sin (Φ p).im * (ds Φ p).re
noncomputable def fR (Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := (dt (ds Φ) p / ds Φ p).im + Real.cos (Φ p).im / Real.sin (Φ p).im * (dt Φ p).re

/-- 計算（重）：外微分 R_s − P_t = J/sin²y -/
theorem form_deriv {p : ℝ × ℝ} (hp : p ∈ Q) :
    ∃ A B : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fR Φ) A p ∧ HasFDerivAt (fun q => -fP Φ q) B p ∧
      A (1, 0) + B (0, 1) = ((ds Φ p).re * (dt Φ p).im - (dt Φ p).re * (ds Φ p).im) / Real.sin (Φ p).im ^ 2 := by
  obtain ⟨h1, -⟩ := ds_ne H hp
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) H.smooth
  obtain ⟨c11, c12⟩ := smooth_ds (n := 1) c1
  have hs := (Real.sin_pos_of_pos_of_lt_pi (H.strip p hp).1 (H.strip p hp).2).ne'
  have e0 : HasFDerivAt Φ (fderiv ℝ Φ p) p := (H.smooth.differentiable (by norm_num) p).hasFDerivAt
  have eS : HasFDerivAt (ds Φ) (fderiv ℝ (ds Φ) p) p := (c1.differentiable (by norm_num) p).hasFDerivAt
  have eT : HasFDerivAt (dt Φ) (fderiv ℝ (dt Φ) p) p := (c2.differentiable (by norm_num) p).hasFDerivAt
  have eSS : HasFDerivAt (ds (ds Φ)) (fderiv ℝ (ds (ds Φ)) p) p := (c11.differentiable (by norm_num) p).hasFDerivAt
  have eST : HasFDerivAt (dt (ds Φ)) (fderiv ℝ (dt (ds Φ)) p) p := (c12.differentiable (by norm_num) p).hasFDerivAt
  have im : ∀ {f : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ}, HasFDerivAt f L p → HasFDerivAt (fun q => (f q).im) (Complex.imCLM.comp L) p :=
    fun h => Complex.imCLM.hasFDerivAt.comp p h
  have re : ∀ {f : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ}, HasFDerivAt f L p → HasFDerivAt (fun q => (f q).re) (Complex.reCLM.comp L) p :=
    fun h => Complex.reCLM.hasFDerivAt.comp p h
  -- cot y の微分
  have ct : HasFDerivAt (fun q => Real.cos (Φ q).im / Real.sin (Φ q).im) ((-(1 / Real.sin (Φ p).im ^ 2)) • Complex.imCLM.comp (fderiv ℝ Φ p)) p := by
    have k : HasDerivAt (fun y => Real.cos y / Real.sin y) (-(1 / Real.sin (Φ p).im ^ 2)) (Φ p).im := by
      refine ((Real.hasDerivAt_cos _).div (Real.hasDerivAt_sin _) hs).congr_deriv ?_
      have sc := Real.sin_sq_add_cos_sq (Φ p).im
      rw [← neg_div]
      congr 1
      linear_combination -sc
    have k2 := k.comp_hasFDerivAt p (im e0)
    exact k2
  -- 商の微分
  have dv : ∀ {f : ℝ × ℝ → ℂ}, HasFDerivAt f (fderiv ℝ f p) p →
      ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (fun q => f q / ds Φ q) L p ∧
        ∀ v, L v = (fderiv ℝ f p v * ds Φ p - f p * fderiv ℝ (ds Φ) p v) / ds Φ p ^ 2 := by
    intro f hf
    have k1 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ds Φ p ^ 2)⁻¹) (ds Φ p) := hasDerivAt_inv h1
    have k2 : HasFDerivAt (fun q => (ds Φ q)⁻¹) _ p := (k1.hasFDerivAt.restrictScalars ℝ).comp p eS
    have k3 := hf.mul k2
    refine ⟨_, k3, fun v => ?_⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨L1, k1, l1⟩ := dv eST
  obtain ⟨L2, k2, l2⟩ := dv eSS
  have A := (im k1).add (ct.mul (re eT))
  have B := ((im k2).add (ct.mul (re eS))).neg
  refine ⟨_, _, A, B, ?_⟩
  have s1 : fderiv ℝ (dt (ds Φ)) p (1, 0) = fderiv ℝ (ds (ds Φ)) p (0, 1) := ds_dt c1 p
  have s2 : fderiv ℝ (dt Φ) p (1, 0) = fderiv ℝ (ds Φ) p (0, 1) := ds_dt (H.smooth.of_le (by norm_num)) p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, l1, l2, s1, s2]
  have t1 : dt (ds Φ) p = fderiv ℝ (ds Φ) p (0, 1) := rfl
  have t2 : ds (ds Φ) p = fderiv ℝ (ds Φ) p (1, 0) := rfl
  have t3 : fderiv ℝ Φ p (1, 0) = ds Φ p := rfl
  have t4 : fderiv ℝ Φ p (0, 1) = dt Φ p := rfl
  rw [t1, t2, t3, t4]
  have e : (fderiv ℝ (ds (ds Φ)) p (0, 1) * ds Φ p - fderiv ℝ (ds Φ) p (0, 1) * fderiv ℝ (ds Φ) p (1, 0)) / ds Φ p ^ 2
      = (fderiv ℝ (ds (ds Φ)) p (0, 1) * ds Φ p - fderiv ℝ (ds Φ) p (1, 0) * fderiv ℝ (ds Φ) p (0, 1)) / ds Φ p ^ 2 := by
    congr 1
    ring
  rw [e]
  field_simp
  ring

/-- 補題（中）：正方形の上での連続性 -/
theorem form_cont : ContinuousOn (fR Φ) Q ∧ ContinuousOn (fun q => -fP Φ q) Q ∧
    ContinuousOn (fun p => ((ds Φ p).re * (dt Φ p).im - (dt Φ p).re * (ds Φ p).im) / Real.sin (Φ p).im ^ 2) Q := by
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) H.smooth
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨A, -, h, -⟩ := form_deriv H hp
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨-, B, -, h, -⟩ := form_deriv H hp
    exact h.continuousAt.continuousWithinAt
  · have a1 := Complex.continuous_re.comp c1.continuous
    have a2 := Complex.continuous_im.comp c1.continuous
    have b1 := Complex.continuous_re.comp c2.continuous
    have b2 := Complex.continuous_im.comp c2.continuous
    refine ((a1.mul b2).sub (b1.mul a2)).continuousOn.div
      ((Real.continuous_sin.comp (Complex.continuous_im.comp H.smooth.continuous)).pow 2).continuousOn fun p hp => ?_
    exact pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi (H.strip p hp).1 (H.strip p hp).2).ne'

/-- 定理（重）：正方形の上の Green の定理 -/
theorem green : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      ((ds Φ (s, t)).re * (dt Φ (s, t)).im - (dt Φ (s, t)).re * (ds Φ (s, t)).im) / Real.sin (Φ (s, t)).im ^ 2
    = (∫ s in (0 : ℝ)..1, fP Φ (s, 0)) + (∫ t in (0 : ℝ)..1, fR Φ (1, t)) - (∫ s in (0 : ℝ)..1, fP Φ (s, 1)) - ∫ t in (0 : ℝ)..1, fR Φ (0, t) := by
  obtain ⟨cR, cP, cJ⟩ := form_cont H
  have hQ : uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1 = Q := by rw [uIcc_of_le zero_le_one]; rfl
  have hin : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min (0 : ℝ) 1) (max 0 1) \ (∅ : Set (ℝ × ℝ)), x ∈ Q := fun x hx => by
    have h := hx.1
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at h
    exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have fd : ∀ x ∈ Q, HasFDerivAt (fR Φ) (fderiv ℝ (fR Φ) x) x ∧ HasFDerivAt (fun q => -fP Φ q) (fderiv ℝ (fun q => -fP Φ q) x) x ∧
      fderiv ℝ (fR Φ) x (1, 0) + fderiv ℝ (fun q => -fP Φ q) x (0, 1)
        = ((ds Φ x).re * (dt Φ x).im - (dt Φ x).re * (ds Φ x).im) / Real.sin (Φ x).im ^ 2 := fun x hx => by
    obtain ⟨A, B, h1, h2, h3⟩ := form_deriv H hx
    rw [h1.fderiv, h2.fderiv]
    exact ⟨h1, h2, h3⟩
  have key := integral2_divergence_prod_of_hasFDerivWithinAt_off_countable (fR Φ) (fun q => -fP Φ q) (fderiv ℝ (fR Φ)) (fderiv ℝ fun q => -fP Φ q)
    0 0 1 1 ∅ countable_empty (by rw [hQ]; exact cR) (by rw [hQ]; exact cP) (fun x hx => (fd x (hin x hx)).1)
    (fun x hx => (fd x (hin x hx)).2.1)
    (by
      rw [hQ]
      exact (cJ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).congr_fun (fun x hx => (fd x hx).2.2.symm)
        (measurableSet_Icc.prod measurableSet_Icc))
  have e1 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (fderiv ℝ (fR Φ) (s, t) (1, 0) + fderiv ℝ (fun q => -fP Φ q) (s, t) (0, 1))
      = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ((ds Φ (s, t)).re * (dt Φ (s, t)).im - (dt Φ (s, t)).re * (ds Φ (s, t)).im) / Real.sin (Φ (s, t)).im ^ 2 :=
    integral_congr fun s hs => integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at hs ht
      exact (fd (s, t) ⟨hs, ht⟩).2.2
  rw [← e1, key]
  simp only [intervalIntegral.integral_neg]
  ring

/-- 面積（定義）：A = ∬ ℓ² J/sin²y ds dt -/
noncomputable def area (l : ℝ) (Φ : ℝ × ℝ → ℂ) : ℝ := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
  l ^ 2 * (((ds Φ (s, t)).re * (dt Φ (s, t)).im - (dt Φ (s, t)).re * (ds Φ (s, t)).im) / Real.sin (Φ (s, t)).im ^ 2)

/-- 四つの辺の測地的曲率の積分（定義）。s が増える向き・t が増える向きに測ったもの -/
noncomputable def kS (Φ : ℝ × ℝ → ℂ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, kgd (Φ (s, t)) (ds Φ (s, t)) (ds (ds Φ) (s, t))
noncomputable def kT (Φ : ℝ × ℝ → ℂ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, kgd (Φ (s, t)) (dt Φ (s, t)) (dt (dt Φ) (s, t))

/-- 補題（重）：t の向きの辺の曲率と 1 形式の差は、角 β の変化 -/
theorem kT_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : kT Φ s = (∫ t in (0 : ℝ)..1, fR Φ (s, t)) + (bet Φ (s, 1) - bet Φ (s, 0)) := by
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) H.smooth
  obtain ⟨-, c12⟩ := smooth_ds (n := 1) c1
  obtain ⟨-, c22⟩ := smooth_ds (n := 1) c2
  have hl : Continuous fun t : ℝ => ((s, t) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have m : ∀ t ∈ Icc (0 : ℝ) 1, ((s, t) : ℝ × ℝ) ∈ Q := fun t ht => ⟨hs, ht⟩
  have q : ∀ {f g : ℝ × ℝ → ℂ}, Continuous f → Continuous g → (∀ t ∈ Icc (0 : ℝ) 1, g (s, t) ≠ 0) →
      ContinuousOn (fun t => (f (s, t) / g (s, t)).im) (Icc 0 1) := fun hf hg h =>
    Complex.continuous_im.comp_continuousOn ((hf.comp hl).continuousOn.div (hg.comp hl).continuousOn h)
  have k1 := q c22.continuous c2.continuous fun t ht => (ds_ne H (m t ht)).2
  have k2 := q c12.continuous c1.continuous fun t ht => (ds_ne H (m t ht)).1
  have cd : ContinuousOn (fun t => (dt (dt Φ) (s, t) / dt Φ (s, t)).im - (dt (ds Φ) (s, t) / ds Φ (s, t)).im) (uIcc 0 1) := by
    rw [hu]
    exact k1.sub k2
  have cR : ContinuousOn (fun t => fR Φ (s, t)) (uIcc 0 1) := by
    rw [hu]
    exact (form_cont H).1.comp hl.continuousOn m
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => bet_deriv H (s := s) (t := t) (m t (by rwa [hu] at ht))) cd.intervalIntegrable
  rw [← h, ← intervalIntegral.integral_add cR.intervalIntegrable cd.intervalIntegrable]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show kgd (Φ (s, t)) (dt Φ (s, t)) (dt (dt Φ) (s, t)) = _
  unfold kgd fR
  ring

open InnerProductGeometry in
/-- 定理（重）：首の中の曲がった四辺形の Gauss–Bonnet。辺は反時計回りに、下（s 増）、右（t 増）、上（s 減）、左（t 減）。
    内角は、角での二つの辺の（その角から出る向きの）接ベクトルの間の角 -/
theorem patch_gauss_bonnet {l : ℝ} (hl : l ≠ 0) :
    -(area l Φ) / l ^ 2 + (kS Φ 0 + kT Φ 1 - kS Φ 1 - kT Φ 0)
      + ((π - angle (ds Φ (0, 0)) (dt Φ (0, 0))) + (π - angle (-ds Φ (1, 0)) (dt Φ (1, 0)))
        + (π - angle (-ds Φ (1, 1)) (-dt Φ (1, 1))) + (π - angle (ds Φ (0, 1)) (-dt Φ (0, 1)))) = 2 * π := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA : area l Φ = l ^ 2 * ((∫ s in (0 : ℝ)..1, fP Φ (s, 0)) + (∫ t in (0 : ℝ)..1, fR Φ (1, t)) - (∫ s in (0 : ℝ)..1, fP Φ (s, 1))
      - ∫ t in (0 : ℝ)..1, fR Φ (0, t)) := by
    rw [← green H]
    unfold area
    simp only [intervalIntegral.integral_const_mul]
  have hS : ∀ t, kS Φ t = ∫ s in (0 : ℝ)..1, fP Φ (s, t) := fun t => rfl
  simp only [angle_neg_neg, angle_neg_left, angle_neg_right]
  rw [hA, hS, hS, kT_eq H i0, kT_eq H i1, ← bet_eq H ⟨i0, i0⟩, ← bet_eq H ⟨i1, i0⟩,
    ← bet_eq H ⟨i1, i1⟩, ← bet_eq H ⟨i0, i1⟩]
  field_simp
  ring

end patch

end CFT.NeckPatch

