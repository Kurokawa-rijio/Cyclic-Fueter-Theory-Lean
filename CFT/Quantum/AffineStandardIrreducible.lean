/-
  VI.6 の段 6b：標準の表現 S は既約（要請 (P3)）。

  * `laplace_unique`：∫ e^{−ne^u}F(u) du = 0（n = 0, 1, 2, …）なら F = 0（ほとんど至るところ）。
    x = e^{−e^u} ∈ (0, 1) とおき、多項式で連続関数を近似する（Weierstrass）。
  * `S_irred`：K が不変で f ∈ K、f ≠ 0、g ⊥ K なら、すべての w で conj g(u)·f(u + w) = 0。
    u と w で積分すると ‖g‖₁‖f‖₁ = 0 なので g = 0。
-/
import CFT.Quantum.AffineStandard
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.InnerProductSpace.Projection

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- x = e^{−e^u}（定義） -/
noncomputable def xx (u : ℝ) : ℝ := rexp (-rexp u)

theorem xx_mem (u : ℝ) : xx u ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, by
    show rexp (-rexp u) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos u))⟩

theorem xx_log (u : ℝ) : Real.log (-Real.log (xx u)) = u := by
  unfold xx
  rw [Real.log_exp, neg_neg, Real.log_exp]

theorem log_xx {y : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) : xx (Real.log (-Real.log y)) = y := by
  unfold xx
  rw [Real.exp_log (neg_pos.mpr (Real.log_neg h.1 h.2)), neg_neg, Real.exp_log h.1]

theorem xx_cont : Continuous xx := Real.continuous_exp.comp Real.continuous_exp.neg

open Classical in
/-- g を x の関数とみたもの（定義） -/
noncomputable def push (g : ℝ → ℝ) (y : ℝ) : ℝ := if y ∈ Ioo (0 : ℝ) 1 then g (Real.log (-Real.log y)) else 0

theorem push_xx (g : ℝ → ℝ) (u : ℝ) : push g (xx u) = g u := by
  unfold push
  rw [if_pos (xx_mem u), xx_log]

theorem push_cont {g : ℝ → ℝ} (gc : Continuous g) (gs : HasCompactSupport g) : Continuous (push g) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases h : y ∈ Ioo (0 : ℝ) 1
  · have l : ContinuousAt (fun y => g (Real.log (-Real.log y))) y :=
      gc.continuousAt.comp (((Real.continuousAt_log h.1.ne').neg).log (neg_pos.mpr (Real.log_neg h.1 h.2)).ne')
    refine l.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds h] with z hz
    unfold push
    rw [if_pos hz]
  · have cl : IsClosed (xx '' tsupport g) := (IsCompact.image gs xx_cont).isClosed
    have ny : y ∈ (xx '' tsupport g)ᶜ := by
      rintro ⟨u, -, rfl⟩
      exact h (xx_mem u)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds ny] with z hz
    unfold push
    split_ifs with k
    · refine (image_eq_zero_of_nmem_tsupport fun m => hz ⟨_, m, log_xx k⟩).symm
    · rfl

/-- 種類：定理。Laplace 変換の一意性（整数点だけで足りる） -/
theorem laplace_unique {F : ℝ → ℂ} (hF : Integrable F)
    (h : ∀ n : ℕ, ∫ u, ((rexp (-((n : ℝ) * rexp u)) : ℝ) : ℂ) * F u = 0) : ∀ᵐ u, F u = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable fun g gd gs => ?_
  have gc : Continuous g := gd.continuous
  have ei : ∀ n : ℕ, Integrable fun u => ((rexp (-((n : ℝ) * rexp u)) : ℝ) : ℂ) * F u := fun n => by
    refine hF.bdd_mul' (c := 1) ?_ (Eventually.of_forall fun u => ?_)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_exp).neg)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos u).le))
  have pe : ∀ (p : Polynomial ℝ) (u : ℝ), p.eval (xx u) • F u
      = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * (((rexp (-((i : ℝ) * rexp u)) : ℝ) : ℂ) * F u) := fun p u => by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have x : xx u ^ i = rexp (-((i : ℝ) * rexp u)) := by
      unfold xx
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [x, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have pI : ∀ p : Polynomial ℝ, Integrable fun u => p.eval (xx u) • F u := fun p => by
    simp only [pe]
    exact integrable_finset_sum _ fun i _ => (ei i).const_mul _
  have p0 : ∀ p : Polynomial ℝ, ∫ u, p.eval (xx u) • F u = 0 := fun p => by
    simp only [pe]
    rw [integral_finset_sum _ fun i _ => (ei i).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_left, h i, mul_zero]
  have gI : Integrable fun u => g u • F u := by
    obtain ⟨C, hC⟩ := gs.exists_bound_of_continuous gc
    have k : Integrable fun u => (g u : ℂ) * F u :=
      hF.bdd_mul' (c := C) (Complex.continuous_ofReal.comp gc).aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Complex.norm_real]
        exact hC u)
    exact k.congr (Eventually.of_forall fun u => Complex.real_smul.symm)
  by_contra ne
  set I := ∫ u, g u • F u
  set M := ∫ u, ‖F u‖
  have I0 : 0 < ‖I‖ := norm_pos_iff.mpr ne
  have M0 : 0 ≤ M := integral_nonneg fun u => norm_nonneg _
  have M1 : 0 < M + 1 := by linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (push g) (push_cont gc gs).continuousOn (‖I‖ / (M + 1)) (div_pos I0 M1)
  have eI : I = ∫ u, (g u • F u - p.eval (xx u) • F u) := by
    rw [integral_sub gI (pI p), p0 p, sub_zero]
  have b : ‖I‖ ≤ ‖I‖ / (M + 1) * M := by
    calc ‖I‖ = ‖∫ u, (g u • F u - p.eval (xx u) • F u)‖ := by rw [← eI]
      _ ≤ ∫ u, ‖I‖ / (M + 1) * ‖F u‖ := by
        refine norm_integral_le_of_norm_le (hF.norm.const_mul _) (Eventually.of_forall fun u => ?_)
        rw [← sub_smul, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have q := hp (xx u) (Ioo_subset_Icc_self (xx_mem u))
        rw [push_xx, abs_sub_comm] at q
        exact q.le
      _ = ‖I‖ / (M + 1) * M := integral_mul_left _ _
  have k : ‖I‖ / (M + 1) * M < ‖I‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ M1]
    nlinarith
  linarith

/-- g が不変な部分空間に直交するなら、conj g(u)·f(u + w) = 0 -/
theorem orth_zero {f g : L2R} (h : ∀ w t, 0 ≤ t → (inner g (S.T t (S.V w f)) : ℂ) = 0) (w : ℝ) :
    ∀ᵐ u, (inner (g u) (f (u + w)) : ℂ) = 0 := by
  have c : (fun u => (inner (g u) (S.V w f u) : ℂ)) =ᵐ[volume] fun u => inner (g u) (f (u + w)) := by
    filter_upwards [S_V w f] with u h1
    rw [h1]
  refine laplace_unique ((L2.integrable_inner g (S.V w f)).congr c) fun n => ?_
  rw [← h w n (Nat.cast_nonneg n), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S_T (n : ℝ) (Nat.cast_nonneg n) (S.V w f), S_V w f] with u h1 h2
  rw [h1, h2, inner_mulR]

/-- 種類：定理。標準の表現は既約 -/
theorem S_irred : Irred S := by
  intro K hc hT hV
  by_cases k0 : K = ⊥
  · exact Or.inl k0
  right
  obtain ⟨f, fK, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k0
  haveI : CompleteSpace K := hc.completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun g hg => ?_)
  have z := orth_zero (f := f) (g := g) fun w t ht =>
    (Submodule.mem_orthogonal' K g).mp hg _ (hT t ht _ (hV w f fK))
  have mf : Measurable fun u => (‖f u‖₊ : ENNReal) := (Lp.stronglyMeasurable f).measurable.nnnorm.coe_nnreal_ennreal
  have mg : Measurable fun u => (‖g u‖₊ : ENNReal) := (Lp.stronglyMeasurable g).measurable.nnnorm.coe_nnreal_ennreal
  have d : ∫⁻ w, ∫⁻ u, (‖g u‖₊ : ENNReal) * ‖f (u + w)‖₊ = 0 := by
    have e : ∀ w, ∫⁻ u, (‖g u‖₊ : ENNReal) * ‖f (u + w)‖₊ = 0 := fun w => by
      rw [← lintegral_zero (μ := (volume : Measure ℝ))]
      refine lintegral_congr_ae ?_
      filter_upwards [z w] with u hu
      rw [RCLike.inner_apply, mul_eq_zero, map_eq_zero] at hu
      rcases hu with hu | hu <;> simp [hu]
    simp only [e, lintegral_zero]
  rw [lintegral_lintegral_swap] at d
  · have e : ∀ u, ∫⁻ w, (‖g u‖₊ : ENNReal) * ‖f (u + w)‖₊ = ‖g u‖₊ * ∫⁻ w, (‖f w‖₊ : ENNReal) := fun u => by
      have k : Measurable fun w => (‖f (u + w)‖₊ : ENNReal) := mf.comp (measurable_const_add u)
      rw [lintegral_const_mul _ k, lintegral_add_left_eq_self (fun w => (‖f w‖₊ : ENNReal)) u]
    simp only [e] at d
    rw [lintegral_mul_const _ mg, mul_eq_zero, lintegral_eq_zero_iff mg, lintegral_eq_zero_iff mf] at d
    have nul : ∀ q : L2R, (fun u => (‖q u‖₊ : ENNReal)) =ᵐ[volume] 0 → q = 0 := fun q hq => by
      refine Lp.ext ?_
      filter_upwards [hq, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h1 h2
      rw [h2, Pi.zero_apply]
      simpa using h1
    rcases d with d | d
    · exact nul g d
    · exact absurd (nul f d) f0
  · exact ((mg.comp measurable_snd).mul (mf.comp (measurable_snd.add measurable_fst))).aemeasurable

end CFT.PhysInner
