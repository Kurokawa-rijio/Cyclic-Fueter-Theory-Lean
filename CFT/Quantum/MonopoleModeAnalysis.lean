/-
  鍵 K2（VII.7）：成分の方程式の L² の解の完全性（部品 4）。

  g : ℝ × ℝ → ℂ が帯 0 < θ < π で微分可能で、成分の方程式 opc ε q = 0 と g(θ, φ + 2π) = e^{2πi(q+1/2)}g(θ, φ) をみたすとする。
  1. m ∈ q + 1/2 + ℤ について F = e^{−imφ}g/prof は ∂_θF + ∂_φ(iε F/sin θ) = 0 をみたすので、長方形の上の発散定理
     （Mathlib の `integral2_divergence_prod_of_hasFDerivWithinAt_off_countable`）と φ の周期性から ∫₀^{2π}F dφ は θ によらない
     （`coef_const`）。積分の下の微分は使わない。よって φ についての Fourier 係数は明示形 tan(θ/2)^{εm}(sin θ)^{εq−1/2} の定数倍（`fourier_eq`）。
  2. ∫|g|² sin θ dθdφ < ∞ なら、Cauchy–Schwarz と Fubini から、係数が 0 でない m は |m| < εq + 1/2 をみたす
     （`coef_zero`。判定は既存の `ZeroModeL2.zero_mode_L2`）。
  3. すべての Fourier 係数が 0 の連続な周期関数は 0（Mathlib の Fourier 級数の収束）なので、g は許される m の有限和（`mode_expansion`）。
  微分の仮定は開区間 0 < θ < π の上だけで、極 θ = 0, π での微分可能性・有界性は仮定しない。
-/
import CFT.Quantum.MonopoleDiracBase
import CFT.Quantum.ZeroModeL2Condition
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace CFT.MonopoleDirac -- VII.7 部品 4

open Real Set MeasureTheory

/-! ### 1. 成分の方程式をみたす関数 -/

/-- 成分の仮定：帯で微分可能、成分の方程式、切断の条件（定義） -/
structure ModeEq (ε q : ℝ) (g : ℝ × ℝ → ℂ) : Prop where
  diff : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ g x
  eqn : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → opc ε q x (fderiv ℝ g x (1, 0)) (fderiv ℝ g x (0, 1)) (g x) = 0
  sect : ∀ t p : ℝ, t ∈ Ioo 0 π → g (t, p + 2 * π) = em (q + 1 / 2) (2 * π) * g (t, p)

/-- 重み：1/prof(εm, εq)（複素数として、定義） -/
noncomputable def wt (ε q m t : ℝ) : ℂ := ((prof (-(ε * m)) (1 - ε * q) t : ℝ) : ℂ)

/-- F = e^{−imφ} g / prof（定義） -/
noncomputable def Fw (ε q m : ℝ) (g : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ := em (-m) y.2 * wt ε q m y.1 * g y

/-- 補題（中）：F の偏微分 -/
theorem Fw_deriv {ε q m : ℝ} {g : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) (hg : DifferentiableAt ℝ g x) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (Fw ε q m g) L x ∧
      L (1, 0) = em (-m) x.2 * wt ε q m x.1 * fderiv ℝ g x (1, 0)
        + g x * (em (-m) x.2 * ((((-(ε * m) : ℝ) : ℂ) + (((1 - ε * q : ℝ) : ℂ) - 1 / 2) * cC x.1) * iS x.1 * wt ε q m x.1)) ∧
      L (0, 1) = em (-m) x.2 * wt ε q m x.1 * fderiv ℝ g x (0, 1)
        + g x * (Complex.I * ((-m : ℝ) : ℂ) * (em (-m) x.2 * wt ε q m x.1)) := by
  have hW : HasDerivAt (wt ε q m)
      ((((-(ε * m) : ℝ) : ℂ) + (((1 - ε * q : ℝ) : ℂ) - 1 / 2) * cC x.1) * iS x.1 * wt ε q m x.1) x.1 :=
    prof_hasDerivAt (-(ε * m)) (1 - ε * q) hx
  have hS := sep_hasFDerivAt (-m) hW
  have h := hS.mul hg.hasFDerivAt
  refine ⟨_, h, ?_, ?_⟩
  · show em (-m) x.2 * wt ε q m x.1 * fderiv ℝ g x (1, 0) + g x * (sepL (-m) (wt ε q m) _ x (1, 0)) = _
    rw [sepL_fst]
  · show em (-m) x.2 * wt ε q m x.1 * fderiv ℝ g x (0, 1) + g x * (sepL (-m) (wt ε q m) _ x (0, 1)) = _
    rw [sepL_snd]

/-- 流れの φ 成分 iεF/sin θ（定義） -/
noncomputable def Gw (ε q m : ℝ) (g : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  (ε : ℂ) * Complex.I * iS y.1 * Fw ε q m g y

/-- 定理（重）：∂_θF + ∂_φ(iεF/sin θ) = 0。仮定：0 < θ < π、g は成分の方程式をみたす -/
theorem flux_div {ε q m : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) :
    DifferentiableAt ℝ (Fw ε q m g) x ∧ DifferentiableAt ℝ (Gw ε q m g) x ∧
      fderiv ℝ (Fw ε q m g) x (1, 0) + fderiv ℝ (Gw ε q m g) x (0, 1) = 0 := by
  obtain ⟨L, hL, h1, h2⟩ := Fw_deriv (ε := ε) (q := q) (m := m) hx (h.diff x hx)
  have hs : sin x.1 ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
  have hi : HasDerivAt iS ((-cos x.1 / sin x.1 ^ 2 : ℝ) : ℂ) x.1 :=
    ((Real.hasDerivAt_sin x.1).inv hs).ofReal_comp
  have hG := (fst_comp_hasFDerivAt (hi.const_mul ((ε : ℂ) * Complex.I))).mul hL
  have hG' : HasFDerivAt (Gw ε q m g) _ x := hG
  refine ⟨hL.differentiableAt, hG'.differentiableAt, ?_⟩
  have e : fderiv ℝ (Gw ε q m g) x (0, 1) = (ε : ℂ) * Complex.I * iS x.1 * L (0, 1) := by
    rw [hG'.fderiv]
    show (ε : ℂ) * Complex.I * iS x.1 * L (0, 1)
      + Fw ε q m g x * ((0 : ℝ) • ((ε : ℂ) * Complex.I * ((-cos x.1 / sin x.1 ^ 2 : ℝ) : ℂ))) = _
    rw [zero_smul, mul_zero, add_zero]
  have hE := h.eqn x hx
  unfold opc opb at hE
  rw [e, hL.fderiv, h1, h2, Complex.ofReal_neg, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_one]
  linear_combination (em (-m) x.2 * wt ε q m x.1) * hE
    - (em (-m) x.2 * wt ε q m x.1 * g x * iS x.1 * (ε : ℂ) * ((m : ℂ) + (q : ℂ) * cC x.1)) * Complex.I_mul_I

/-! ### 2. Fourier 係数 -/

/-- ∫₀^{2π} F(θ, φ) dφ（定義） -/
noncomputable def coef (ε q m : ℝ) (g : ℝ × ℝ → ℂ) (t : ℝ) : ℂ := ∫ p in (0 : ℝ)..(2 * π), Fw ε q m g (t, p)

/-- 補題（軽）：m ∈ q + 1/2 + ℤ なら e^{2πim} = e^{2πi(q+1/2)} -/
theorem em_class (κ : ℝ) (k : ℤ) : em (κ + k) (2 * π) = em κ (2 * π) := by
  rw [em_add_left, em_int, mul_one]

/-- 補題（中）：m ∈ q + 1/2 + ℤ なら F は φ = 0 と φ = 2π で等しい -/
theorem Fw_periodic {ε q : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g) (k : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Fw ε q (q + 1 / 2 + k) g (t, 2 * π) = Fw ε q (q + 1 / 2 + k) g (t, 0) := by
  have h1 := h.sect t 0 ht
  rw [zero_add] at h1
  have h2 := em_neg_mul (q + 1 / 2 + k) (2 * π)
  rw [em_class] at h2
  show em (-(q + 1 / 2 + k)) (2 * π) * wt ε q (q + 1 / 2 + k) t * g (t, 2 * π)
    = em (-(q + 1 / 2 + k)) 0 * wt ε q (q + 1 / 2 + k) t * g (t, 0)
  rw [h1, em_zero_right]
  linear_combination (wt ε q (q + 1 / 2 + k) t * g (t, 0)) * h2

/-- 定理（重）：∫₀^{2π}F dφ は θ ∈ (0, π) によらない（長方形の上の発散定理） -/
theorem coef_const {ε q : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g) (k : ℤ) {t₁ t₂ : ℝ} (h1 : t₁ ∈ Ioo 0 π)
    (h2 : t₂ ∈ Ioo 0 π) : coef ε q (q + 1 / 2 + k) g t₁ = coef ε q (q + 1 / 2 + k) g t₂ := by
  have sub : ∀ a ∈ uIcc t₁ t₂, a ∈ Ioo 0 π := fun a ha => ordConnected_Ioo.uIcc_subset h1 h2 ha
  have fd := fun (x : ℝ × ℝ) (hx : x.1 ∈ Ioo 0 π) => flux_div (m := q + 1 / 2 + k) h hx
  have cF : ContinuousOn (Fw ε q (q + 1 / 2 + k) g) (uIcc t₁ t₂ ×ˢ uIcc 0 (2 * π)) := fun x hx =>
    (fd x (sub x.1 hx.1)).1.continuousAt.continuousWithinAt
  have cG : ContinuousOn (Gw ε q (q + 1 / 2 + k) g) (uIcc t₁ t₂ ×ˢ uIcc 0 (2 * π)) := fun x hx =>
    (fd x (sub x.1 hx.1)).2.1.continuousAt.continuousWithinAt
  have inn : ∀ x ∈ Ioo (min t₁ t₂) (max t₁ t₂) ×ˢ Ioo (min 0 (2 * π)) (max 0 (2 * π)) \ (∅ : Set (ℝ × ℝ)),
      x.1 ∈ Ioo 0 π := fun x hx => sub x.1 (Ioo_subset_Icc_self hx.1.1)
  have Hi : IntegrableOn (fun x => fderiv ℝ (Fw ε q (q + 1 / 2 + k) g) x (1, 0)
      + fderiv ℝ (Gw ε q (q + 1 / 2 + k) g) x (0, 1)) (uIcc t₁ t₂ ×ˢ uIcc 0 (2 * π)) :=
    (integrableOn_zero (E := ℂ)).congr_fun (fun x hx => (fd x (sub x.1 hx.1)).2.2.symm)
      (measurableSet_uIcc.prod measurableSet_uIcc)
  have key := integral2_divergence_prod_of_hasFDerivWithinAt_off_countable (Fw ε q (q + 1 / 2 + k) g)
    (Gw ε q (q + 1 / 2 + k) g) (fderiv ℝ (Fw ε q (q + 1 / 2 + k) g)) (fderiv ℝ (Gw ε q (q + 1 / 2 + k) g))
    t₁ 0 t₂ (2 * π) ∅ countable_empty cF cG (fun x hx => (fd x (inn x hx)).1.hasFDerivAt)
    (fun x hx => (fd x (inn x hx)).2.1.hasFDerivAt) Hi
  have in0 : ∀ a ∈ uIcc t₁ t₂, (∫ p in (0 : ℝ)..(2 * π), fderiv ℝ (Fw ε q (q + 1 / 2 + k) g) (a, p) (1, 0)
      + fderiv ℝ (Gw ε q (q + 1 / 2 + k) g) (a, p) (0, 1)) = 0 := by
    intro a ha
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun p _ => (fd (a, p) (sub a ha)).2.2]
    exact intervalIntegral.integral_zero
  have L0 : (∫ a in t₁..t₂, ∫ p in (0 : ℝ)..(2 * π), fderiv ℝ (Fw ε q (q + 1 / 2 + k) g) (a, p) (1, 0)
      + fderiv ℝ (Gw ε q (q + 1 / 2 + k) g) (a, p) (0, 1)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun a ha => in0 a ha]
    exact intervalIntegral.integral_zero
  have P0 : (∫ a in t₁..t₂, Gw ε q (q + 1 / 2 + k) g (a, 2 * π)) = ∫ a in t₁..t₂, Gw ε q (q + 1 / 2 + k) g (a, 0) :=
    intervalIntegral.integral_congr fun a ha => by
      show (ε : ℂ) * Complex.I * iS a * Fw ε q (q + 1 / 2 + k) g (a, 2 * π)
        = (ε : ℂ) * Complex.I * iS a * Fw ε q (q + 1 / 2 + k) g (a, 0)
      rw [Fw_periodic h k (sub a ha)]
  rw [L0, P0] at key
  unfold coef
  linear_combination key

/-- 補題（軽）：重みと明示形の積は 1 -/
theorem wt_mul (ε q m : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) : ((prof (ε * m) (ε * q) t : ℝ) : ℂ) * wt ε q m t = 1 := by
  unfold wt
  rw [← Complex.ofReal_mul, prof_mul_inv _ _ ht, Complex.ofReal_one]

/-- 定理（重）：g の φ についての Fourier 係数は明示形の定数倍。仮定：m = q + 1/2 + k -/
theorem fourier_eq {ε q : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g) (k : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    (∫ p in (0 : ℝ)..(2 * π), em (-(q + 1 / 2 + k)) p * g (t, p))
      = coef ε q (q + 1 / 2 + k) g (π / 2) * ((prof (ε * (q + 1 / 2 + k)) (ε * q) t : ℝ) : ℂ) := by
  have hm : π / 2 ∈ Ioo 0 π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have c : coef ε q (q + 1 / 2 + k) g t
      = wt ε q (q + 1 / 2 + k) t * ∫ p in (0 : ℝ)..(2 * π), em (-(q + 1 / 2 + k)) p * g (t, p) := by
    unfold coef
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun p _ => ?_
    show em (-(q + 1 / 2 + k)) p * wt ε q (q + 1 / 2 + k) t * g (t, p)
      = wt ε q (q + 1 / 2 + k) t * (em (-(q + 1 / 2 + k)) p * g (t, p))
    ring1
  rw [← coef_const h k ht hm, c]
  linear_combination (-∫ p in (0 : ℝ)..(2 * π), em (-(q + 1 / 2 + k)) p * g (t, p)) * wt_mul ε q (q + 1 / 2 + k) ht

/-! ### 3. L² の条件 -/

/-- 定理（中）：(tan(θ/2)^a (sin θ)^p)² が (0, π) で可積分 ⇔ |a| < p + 1/2 -/
theorem U_sq_integrable_iff (a p : ℝ) :
    IntegrableOn (fun t => (tan (t / 2) ^ a * sin t ^ p) ^ 2) (Ioo 0 π) ↔ |a| < p + 1 / 2 := by
  have e : Ioo 0 π = Ioo 0 (π / 2) ∪ Ico (π / 2) π :=
    (Ioo_union_Ico_eq_Ioo (by linarith [pi_pos]) (by linarith [pi_pos])).symm
  have mp : MeasurePreserving (fun s : ℝ => π - s) volume volume :=
    Measure.measurePreserving_sub_left volume π
  have me : MeasurableEmbedding (fun s : ℝ => π - s) := (MeasurableEquiv.subLeft π).measurableEmbedding
  have pre : (fun s : ℝ => π - s) ⁻¹' Ioo (π / 2) π = Ioo 0 (π / 2) := by
    ext s
    constructor
    · intro hs
      have h1 : π / 2 < π - s := hs.1
      have h2 : π - s < π := hs.2
      exact ⟨by linarith, by linarith⟩
    · intro hs
      have h1 : 0 < s := hs.1
      have h2 : s < π / 2 := hs.2
      show π / 2 < π - s ∧ π - s < π
      exact ⟨by linarith, by linarith⟩
  have r := mp.integrableOn_comp_preimage me (f := fun t => (tan (t / 2) ^ a * sin t ^ p) ^ 2) (s := Ioo (π / 2) π)
  rw [pre] at r
  rw [← CFT.ZeroModeL2.zero_mode_L2, e, integrableOn_union, integrableOn_Ico_iff_integrableOn_Ioo, ← r]
  first
    | done
    | exact Iff.rfl

/-- 補題（中）：|∫₀^{2π}f|² ≤ 2π∫₀^{2π}|f|²（Cauchy–Schwarz）。仮定：f は連続 -/
theorem sq_integral_le {f : ℝ → ℂ} (hf : Continuous f) :
    ‖∫ p in (0 : ℝ)..(2 * π), f p‖ ^ 2 ≤ 2 * π * ∫ p in (0 : ℝ)..(2 * π), ‖f p‖ ^ 2 := by
  have h0 : (0 : ℝ) ≤ 2 * π := two_pi_pos.le
  have hN : ‖∫ p in (0 : ℝ)..(2 * π), f p‖ ≤ ∫ p in (0 : ℝ)..(2 * π), ‖f p‖ :=
    intervalIntegral.norm_integral_le_integral_norm h0
  obtain ⟨N, hNdef⟩ : ∃ N, N = ∫ p in (0 : ℝ)..(2 * π), ‖f p‖ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∫ p in (0 : ℝ)..(2 * π), ‖f p‖ ^ 2 := ⟨_, rfl⟩
  have ht : N / (2 * π) * (2 * π) = N := div_mul_cancel₀ _ two_pi_pos.ne'
  have hI : (∫ p in (0 : ℝ)..(2 * π), (‖f p‖ - N / (2 * π)) ^ 2)
      = M - 2 * (N / (2 * π)) * N + (N / (2 * π)) ^ 2 * (2 * π) := by
    have i1 : IntervalIntegrable (fun p => ‖f p‖ ^ 2) volume 0 (2 * π) := (hf.norm.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun p => 2 * (N / (2 * π)) * ‖f p‖) volume 0 (2 * π) :=
      (continuous_const.mul hf.norm).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => (N / (2 * π)) ^ 2) volume 0 (2 * π) :=
      continuous_const.intervalIntegrable _ _
    have e : (∫ p in (0 : ℝ)..(2 * π), (‖f p‖ - N / (2 * π)) ^ 2)
        = ∫ p in (0 : ℝ)..(2 * π), (‖f p‖ ^ 2 - 2 * (N / (2 * π)) * ‖f p‖ + (N / (2 * π)) ^ 2) :=
      intervalIntegral.integral_congr fun p _ => by
        show (‖f p‖ - N / (2 * π)) ^ 2 = ‖f p‖ ^ 2 - 2 * (N / (2 * π)) * ‖f p‖ + (N / (2 * π)) ^ 2
        ring1
    rw [e, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hNdef, ← hMdef, smul_eq_mul]
    ring1
  have hpos : 0 ≤ ∫ p in (0 : ℝ)..(2 * π), (‖f p‖ - N / (2 * π)) ^ 2 :=
    intervalIntegral.integral_nonneg h0 fun p _ => sq_nonneg _
  rw [hI] at hpos
  have k : 2 * π * M - N ^ 2 = 2 * π * (M - 2 * (N / (2 * π)) * N + (N / (2 * π)) ^ 2 * (2 * π)) := by
    linear_combination (-(N / (2 * π) * (2 * π) - N)) * ht
  have k2 := mul_nonneg h0 hpos
  rw [← hNdef] at hN
  rw [← hMdef]
  have k3 : ‖∫ p in (0 : ℝ)..(2 * π), f p‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
  linarith

/-- 補題（軽）：g(θ, ·) は連続 -/
theorem slice_continuous {ε q : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Continuous fun p : ℝ => g (t, p) :=
  continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := fun p : ℝ => (t, p)) (h.diff (t, p) ht).continuousAt
      (continuous_const.prod_mk continuous_id).continuousAt

/-- 定理（重）：∫|g|² sin θ dθdφ < ∞ なら、|εm| < εq + 1/2 でない m = q + 1/2 + k の Fourier 係数は 0 -/
theorem coef_zero {ε q : ℝ} {g : ℝ × ℝ → ℂ} (h : ModeEq ε q g)
    (hL : IntegrableOn (fun x : ℝ × ℝ => ‖g x‖ ^ 2 * sin x.1) (Ioo 0 π ×ˢ Ioc 0 (2 * π))) (k : ℤ)
    (hn : ¬ |ε * (q + 1 / 2 + k)| < ε * q + 1 / 2) : coef ε q (q + 1 / 2 + k) g (π / 2) = 0 := by
  by_contra hC
  refine hn ((U_sq_integrable_iff _ _).1 ?_)
  obtain ⟨C, hCdef⟩ : ∃ C, C = coef ε q (q + 1 / 2 + k) g (π / 2) := ⟨_, rfl⟩
  rw [← hCdef] at hC
  have hC2 : 0 < ‖C‖ ^ 2 := pow_pos (norm_pos_iff.2 hC) 2
  have hP : Integrable (fun x : ℝ × ℝ => ‖g x‖ ^ 2 * sin x.1)
      ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact hL
  have hH := hP.integral_prod_left
  have hb : ∀ t ∈ Ioo 0 π, (tan (t / 2) ^ (ε * (q + 1 / 2 + k)) * sin t ^ (ε * q)) ^ 2
      ≤ 2 * π / ‖C‖ ^ 2 * ∫ p in Ioc 0 (2 * π), ‖g (t, p)‖ ^ 2 * sin t := by
    intro t ht
    have hs := sin_pos_of_mem_Ioo ht
    have b : ‖∫ p in (0 : ℝ)..(2 * π), em (-(q + 1 / 2 + k)) p * g (t, p)‖ ^ 2
        ≤ 2 * π * ∫ p in (0 : ℝ)..(2 * π), ‖em (-(q + 1 / 2 + k)) p * g (t, p)‖ ^ 2 :=
      sq_integral_le ((em_continuous (-(q + 1 / 2 + k))).mul (slice_continuous h ht))
    rw [fourier_eq h k ht, ← hCdef, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at b
    have n1 : (∫ p in (0 : ℝ)..(2 * π), ‖em (-(q + 1 / 2 + k)) p * g (t, p)‖ ^ 2)
        = ∫ p in (0 : ℝ)..(2 * π), ‖g (t, p)‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun p _ => ?_
      show ‖em (-(q + 1 / 2 + k)) p * g (t, p)‖ ^ 2 = ‖g (t, p)‖ ^ 2
      rw [norm_mul, em_norm, one_mul]
    have n2 : (∫ p in Ioc 0 (2 * π), ‖g (t, p)‖ ^ 2 * sin t) = (∫ p in (0 : ℝ)..(2 * π), ‖g (t, p)‖ ^ 2) * sin t := by
      rw [← intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_mul_const]
    rw [n1] at b
    rw [n2, ← prof_sq_sin _ _ ht, div_mul_eq_mul_div, le_div_iff₀ hC2]
    have b2 := mul_le_mul_of_nonneg_right b hs.le
    linarith
  have hm : ContinuousOn (fun t => (tan (t / 2) ^ (ε * (q + 1 / 2 + k)) * sin t ^ (ε * q)) ^ 2) (Ioo 0 π) := fun t ht =>
    ((CFT.AlphaCompleteD.zero_mode (ε * (q + 1 / 2 + k)) (ε * q) t ht.1 ht.2).continuousAt.pow 2).continuousWithinAt
  refine Integrable.mono' (hH.const_mul (2 * π / ‖C‖ ^ 2)) (hm.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hb t ht

/-! ### 4. Fourier 級数の一意性と直交性 -/

/-- 定理（重）：すべての Fourier 係数が 0 の連続な 2π 周期関数は 0（Mathlib の Fourier 級数の収束から） -/
theorem fourier_unique {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2 * π))
    (h0 : ∀ k : ℤ, (∫ p in (0 : ℝ)..(2 * π), em (-(k : ℝ)) p * f p) = 0) (p : ℝ) : f p = 0 := by
  haveI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hcont : Continuous hp.lift := continuous_coinduced_dom.mpr hc
  let F : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, hcont⟩
  have hz : ∀ k : ℤ, fourierCoeff F k = 0 := by
    intro k
    refine (fourierCoeff_eq_intervalIntegral _ k 0).trans ?_
    rw [zero_add]
    refine (congrArg (fun z : ℂ => (1 / (2 * π)) • z)
      ((intervalIntegral.integral_congr fun x _ => ?_).trans (h0 k))).trans (smul_zero _)
    show (fourier (-k) (x : AddCircle (2 * π)) : ℂ) * f x = em (-(k : ℝ)) x * f x
    rw [fourier_coe_apply]
    refine congrArg (fun z : ℂ => z * f x) ?_
    unfold em
    refine congrArg Complex.exp ?_
    have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero)
    push_cast
    rw [div_eq_iff hpi]
    ring1
  have hs : Summable (fourierCoeff F) := by
    have e : fourierCoeff F = fun _ => (0 : ℂ) := funext hz
    rw [e]
    exact summable_zero
  have h1 : HasSum (fun i : ℤ => fourierCoeff F i • (fourier i (p : AddCircle (2 * π)) : ℂ)) (f p) :=
    has_pointwise_sum_fourier_series_of_summable hs (p : AddCircle (2 * π))
  have e2 : (fun i : ℤ => fourierCoeff F i • (fourier i (p : AddCircle (2 * π)) : ℂ)) = fun _ => (0 : ℂ) := by
    funext i
    rw [hz i, zero_smul]
  rw [e2] at h1
  exact h1.unique hasSum_zero

/-- 補題（中）：a − b が整数なら ∫₀^{2π}e^{i(a−b)φ}dφ は a = b のとき 2π、ほかは 0 -/
theorem em_integral {a b : ℝ} {k : ℤ} (hk : a - b = k) :
    (∫ p in (0 : ℝ)..(2 * π), em (a - b) p) = if a = b then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases hab : a = b
  · have e : (∫ p in (0 : ℝ)..(2 * π), em (a - b) p) = ∫ _ in (0 : ℝ)..(2 * π), (1 : ℂ) := by
      refine intervalIntegral.integral_congr fun p _ => ?_
      show em (a - b) p = 1
      rw [hab, sub_self, em_zero_left]
    rw [if_pos hab, e, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · rw [if_neg hab]
    have hc : ((a - b : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hab)) Complex.I_ne_zero
    have e : ∀ p : ℝ, em (a - b) p = Complex.exp (((a - b : ℝ) : ℂ) * Complex.I * (p : ℂ)) := by
      intro p
      unfold em
      congr 1
      rw [Complex.ofReal_mul]
      ring1
    rw [intervalIntegral.integral_congr (g := fun p : ℝ => Complex.exp (((a - b : ℝ) : ℂ) * Complex.I * (p : ℂ)))
      fun p _ => e p, integral_exp_mul_complex hc, ← e, ← e, em_zero_right, hk, em_int, sub_self, zero_div]

/-- 補題（中）：有限和 Σ_j c_j e^{iμ_jφ} の、e^{−imφ} との積分 -/
theorem trig_sum_integral {N : ℕ} (c : Fin N → ℂ) (μ : Fin N → ℝ) (m : ℝ) (hk : ∀ j, ∃ k : ℤ, μ j - m = k) :
    (∫ p in (0 : ℝ)..(2 * π), em (-m) p * ∑ j, c j * em (μ j) p)
      = ∑ j, c j * if μ j = m then ((2 * π : ℝ) : ℂ) else 0 := by
  have e : (∫ p in (0 : ℝ)..(2 * π), em (-m) p * ∑ j, c j * em (μ j) p)
      = ∫ p in (0 : ℝ)..(2 * π), ∑ j, c j * em (μ j - m) p := by
    refine intervalIntegral.integral_congr fun p _ => ?_
    show em (-m) p * ∑ j, c j * em (μ j) p = ∑ j, c j * em (μ j - m) p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, em_add_left]
    ring1
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun p => c j * em (μ j - m) p) volume 0 (2 * π) := fun j _ =>
    (continuous_const.mul (em_continuous (μ j - m))).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_finset_sum hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k, hj⟩ := hk j
  rw [intervalIntegral.integral_const_mul, em_integral hj]

/-- 定理（中）：指数が相異なり差が整数の e^{iμ_jφ} は一次独立 -/
theorem trig_independent {N : ℕ} {c : Fin N → ℂ} {μ : Fin N → ℝ} (hk : ∀ i j, ∃ k : ℤ, μ j - μ i = k)
    (hinj : Function.Injective μ) (h : ∀ p, ∑ j, c j * em (μ j) p = 0) (i : Fin N) : c i = 0 := by
  have e := trig_sum_integral c μ (μ i) (hk i)
  have z : (∫ p in (0 : ℝ)..(2 * π), em (-μ i) p * ∑ j, c j * em (μ j) p) = 0 := by
    have z1 : (∫ p in (0 : ℝ)..(2 * π), em (-μ i) p * ∑ j, c j * em (μ j) p) = ∫ _ in (0 : ℝ)..(2 * π), (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun p _ => ?_
      show em (-μ i) p * ∑ j, c j * em (μ j) p = 0
      rw [h p, mul_zero]
    rw [z1, intervalIntegral.integral_zero]
  rw [z, Finset.sum_eq_single i, if_pos rfl] at e
  · have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
    exact (mul_eq_zero.1 e.symm).resolve_right h2
  · intro j _ hj
    rw [if_neg fun hh => hj (hinj hh), mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ i) hh

/-! ### 5. 完全性 -/

/-- 定理（重）：L² の解は、許される m の明示形の有限和。
    仮定：ε² = 1、a_j = −εq + 1/2 + j（j < N）が条件 |a| < εq + 1/2 をみたす εm（m ∈ q + 1/2 + ℤ）の全部（H・H2・H3） -/
theorem mode_expansion {ε q : ℝ} {g : ℝ × ℝ → ℂ} {N : ℕ} (h : ModeEq ε q g)
    (hL : IntegrableOn (fun x : ℝ × ℝ => ‖g x‖ ^ 2 * sin x.1) (Ioo 0 π ×ˢ Ioc 0 (2 * π))) (hε : ε * ε = 1)
    (H : ∀ k : ℤ, |ε * (q + 1 / 2 + k)| < ε * q + 1 / 2 →
      ∃ j : Fin N, ε * (q + 1 / 2 + k) = -(ε * q) + 1 / 2 + ((j : ℕ) : ℝ))
    (H2 : ∀ j : Fin N, ∃ k : ℤ, ε * (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)) = q + 1 / 2 + k)
    (H3 : ∀ j : Fin N, |-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)| < ε * q + 1 / 2) :
    ∃ c : Fin N → ℂ, ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π →
      g x = ∑ j : Fin N, c j * (em (ε * (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ))) x.2
        * ((prof (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)) (ε * q) x.1 : ℝ) : ℂ)) := by
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_pos.ne'
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin N → ℝ, ∀ j, μ j = ε * (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)) := ⟨_, fun _ => rfl⟩
  have hεμ : ∀ j, ε * μ j = -(ε * q) + 1 / 2 + ((j : ℕ) : ℝ) := by
    intro j
    rw [hμ, ← mul_assoc, hε, one_mul]
  have hcl : ∀ j, ∃ k : ℤ, μ j = q + 1 / 2 + k := by
    intro j
    rw [hμ]
    exact H2 j
  have hinj : Function.Injective μ := by
    intro i j hij
    have e := hεμ i
    rw [hij, hεμ j] at e
    have e' : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by linarith
    exact (Fin.ext (Nat.cast_injective e')).symm
  refine ⟨fun j => coef ε q (μ j) g (π / 2) / ((2 * π : ℝ) : ℂ), ?_⟩
  rintro ⟨t, p⟩ (ht : t ∈ Ioo 0 π)
  obtain ⟨c, hcdef⟩ : ∃ c : Fin N → ℂ, ∀ j, c j = coef ε q (μ j) g (π / 2) / ((2 * π : ℝ) : ℂ)
      * ((prof (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)) (ε * q) t : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hgc := slice_continuous h ht
  have hSc : Continuous fun s : ℝ => ∑ j, c j * em (μ j) s :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (em_continuous (μ j))
  have hper : Function.Periodic (fun s : ℝ => em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s)) (2 * π) := by
    intro s
    show em (-(q + 1 / 2)) (s + 2 * π) * (g (t, s + 2 * π) - ∑ j, c j * em (μ j) (s + 2 * π))
      = em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s)
    have e1 : ∑ j, c j * em (μ j) (s + 2 * π) = em (q + 1 / 2) (2 * π) * ∑ j, c j * em (μ j) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨k, hk⟩ := hcl j
      have e2 : em (μ j) (2 * π) = em (q + 1 / 2) (2 * π) := by
        rw [hk, em_class]
      rw [em_add_right, e2]
      ring1
    rw [e1, h.sect t s ht, em_add_right]
    linear_combination (em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s)) * em_neg_mul (q + 1 / 2) (2 * π)
  have hzero : ∀ k : ℤ, (∫ s in (0 : ℝ)..(2 * π),
      em (-(k : ℝ)) s * (em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s))) = 0 := by
    intro k
    have e1 : (∫ s in (0 : ℝ)..(2 * π), em (-(k : ℝ)) s * (em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s)))
        = ∫ s in (0 : ℝ)..(2 * π), (em (-(q + 1 / 2 + k)) s * g (t, s)
          - em (-(q + 1 / 2 + k)) s * ∑ j, c j * em (μ j) s) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      show em (-(k : ℝ)) s * (em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s))
        = em (-(q + 1 / 2 + k)) s * g (t, s) - em (-(q + 1 / 2 + k)) s * ∑ j, c j * em (μ j) s
      rw [neg_add (q + 1 / 2) (k : ℝ), em_add_left]
      ring1
    have hdiff : ∀ j, ∃ l : ℤ, μ j - (q + 1 / 2 + k) = l := by
      intro j
      obtain ⟨l, hl⟩ := hcl j
      refine ⟨l - k, ?_⟩
      rw [hl]
      push_cast
      ring1
    have i1 : IntervalIntegrable (fun s => em (-(q + 1 / 2 + k)) s * g (t, s)) volume 0 (2 * π) :=
      ((em_continuous (-(q + 1 / 2 + k))).mul hgc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => em (-(q + 1 / 2 + k)) s * ∑ j, c j * em (μ j) s) volume 0 (2 * π) :=
      ((em_continuous (-(q + 1 / 2 + k))).mul hSc).intervalIntegrable _ _
    rw [e1, intervalIntegral.integral_sub i1 i2, fourier_eq h k ht, trig_sum_integral c μ _ hdiff]
    by_cases hm : |ε * (q + 1 / 2 + k)| < ε * q + 1 / 2
    · obtain ⟨j0, hj0⟩ := H k hm
      have e2 : μ j0 = q + 1 / 2 + k := by
        rw [hμ, ← hj0, ← mul_assoc, hε, one_mul]
      rw [Finset.sum_eq_single j0, if_pos e2, hcdef, e2, hj0]
      · linear_combination (-((prof (-(ε * q) + 1 / 2 + ((j0 : ℕ) : ℝ)) (ε * q) t : ℝ) : ℂ))
          * div_mul_cancel₀ (coef ε q (q + 1 / 2 + k) g (π / 2)) h2
      · intro j _ hj
        rw [if_neg fun hh => hj (hinj (hh.trans e2.symm)), mul_zero]
      · intro hh
        exact absurd (Finset.mem_univ j0) hh
    · rw [coef_zero h hL k hm, zero_mul, Finset.sum_eq_zero, sub_zero]
      intro j _
      rw [if_neg, mul_zero]
      intro hh
      apply hm
      rw [← hh, hεμ]
      exact H3 j
  have hfin : em (-(q + 1 / 2)) p * (g (t, p) - ∑ j, c j * em (μ j) p) = 0 :=
    fourier_unique (f := fun s : ℝ => em (-(q + 1 / 2)) s * (g (t, s) - ∑ j, c j * em (μ j) s))
      ((em_continuous (-(q + 1 / 2))).mul (hgc.sub hSc)) hper hzero p
  have hfin' : g (t, p) - ∑ j, c j * em (μ j) p = 0 :=
    (mul_eq_zero.1 hfin).resolve_left (em_ne_zero _ _)
  refine (sub_eq_zero.1 hfin').trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  show c j * em (μ j) p = coef ε q (μ j) g (π / 2) / ((2 * π : ℝ) : ℂ)
    * (em (ε * (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ))) p * ((prof (-(ε * q) + 1 / 2 + ((j : ℕ) : ℝ)) (ε * q) t : ℝ) : ℂ))
  rw [hcdef, ← hμ]
  ring1

/-- 補題（中）：θ だけの関数が (0, π) で可積分なら、(0, π) × (0, 2π] の上でも可積分 -/
theorem strip_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 π)) :
    IntegrableOn (fun x : ℝ × ℝ => f x.1) (Ioo 0 π ×ˢ Ioc 0 (2 * π)) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 (2 * π))) := integrable_const _
  have h2 : Integrable (fun z : ℝ × ℝ => f z.1 * 1)
      ((volume.restrict (Ioo 0 π)).prod (volume.restrict (Ioc 0 (2 * π)))) := Integrable.prod_mul hf h1
  rw [Measure.prod_restrict] at h2
  have h3 : IntegrableOn (fun z : ℝ × ℝ => f z.1 * 1) (Ioo 0 π ×ˢ Ioc 0 (2 * π)) := h2
  simpa only [mul_one] using h3

end CFT.MonopoleDirac
