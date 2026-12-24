/-
  XIV.7：Ω の振動子の準位 φ_n は L²(ℝ) の直交系。

  多項式 × e^{−Mx²/2} の関数の上で ⟨A⁺f, g⟩ = ⟨f, A⁻g⟩（部分積分）。
  これから ⟨φ_m, φ_n⟩ = δ_mn √(π/M)。したがって `level_unitary` の内積は、実際の L² の内積の定数倍である。
-/
import CFT.Quantum.OscillatorSl2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxHeartbeats 3000000

open MeasureTheory Polynomial

namespace CFT.TwoN.Osc

variable {M : ℝ}

/-- 多項式 × e^{−Mx²/2} の形（定義） -/
def IsPG (M : ℝ) (f : SmC) : Prop :=
  ∃ p : ℂ[X], ∀ x : ℝ, f.1 x = p.eval (x : ℂ) * ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ)

/-- 補題（中）：多項式 × e^{−Mx²} は可積分 -/
theorem poly_gauss_integrable (hM : 0 < M) (p : ℂ[X]) :
    Integrable fun x : ℝ => p.eval (x : ℂ) * ((Real.exp (-M * x ^ 2) : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, eval_add]
    ring
  | h_monomial n a =>
    have h : Integrable fun x : ℝ => x ^ (n : ℝ) * Real.exp (-M * x ^ 2) :=
      integrable_rpow_mul_exp_neg_mul_sq hM (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
    refine (h.ofReal.const_mul a).congr (Filter.Eventually.of_forall fun x => ?_)
    show a * ((x ^ (n : ℝ) * Real.exp (-M * x ^ 2) : ℝ) : ℂ) = _
    beta_reduce
    rw [eval_monomial, Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

/-- 補題（軽）：係数の複素共役 -/
theorem conj_eval (p : ℂ[X]) (x : ℝ) :
    (starRingEnd ℂ) (p.eval (x : ℂ)) = (p.map (starRingEnd ℂ)).eval (x : ℂ) := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq => simp only [eval_add, _root_.map_add, Polynomial.map_add, hp, hq]
  | h_monomial n a => simp only [eval_monomial, map_monomial, _root_.map_mul, _root_.map_pow, Complex.conj_ofReal]

theorem gauss_sq (x : ℝ) : ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ) * ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ)
    = ((Real.exp (-M * x ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem IsPG.integrable (hM : 0 < M) {f g : SmC} (hf : IsPG M f) (hg : IsPG M g) :
    Integrable fun x : ℝ => (starRingEnd ℂ) (f.1 x) * g.1 x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine (poly_gauss_integrable hM (p.map (starRingEnd ℂ) * q)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hp, hq, _root_.map_mul, Complex.conj_ofReal, conj_eval, eval_mul]
  rw [← gauss_sq]
  ring

theorem IsPG.deriv (hM : M ≠ 0) {f : SmC} (hf : IsPG M f) : IsPG M (dS f) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨derivative p - C (M : ℂ) * X * p, fun x => ?_⟩
  have h1 : HasDerivAt (fun y : ℝ => p.eval (y : ℂ)) ((derivative p).eval (x : ℂ)) x :=
    (p.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((Real.exp (-(M * y ^ 2) / 2) : ℝ) : ℂ))
      ((-(M * x) * Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ) x := (CFT.Conformal.ground_state M x hM).1.ofReal_comp
  have h3 := h1.mul h2
  have e : f.1 = fun y : ℝ => p.eval (y : ℂ) * ((Real.exp (-(M * y ^ 2) / 2) : ℝ) : ℂ) := funext hp
  rw [dS_apply, e]
  refine h3.deriv.trans ?_
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  push_cast
  ring

theorem IsPG.mulx {f : SmC} (hf : IsPG M f) : IsPG M (xS f) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨X * p, fun x => ?_⟩
  rw [xS_apply, hp, eval_mul, eval_X]
  ring

theorem IsPG.smul (c : ℂ) {f : SmC} (hf : IsPG M f) : IsPG M (c • f) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨C c * p, fun x => ?_⟩
  show c * f.1 x = _
  rw [hp, eval_mul, eval_C]
  ring

theorem IsPG.add {f g : SmC} (hf : IsPG M f) (hg : IsPG M g) : IsPG M (f + g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, fun x => ?_⟩
  show f.1 x + g.1 x = _
  rw [hp, hq, eval_add]
  ring

theorem up_eq (f : SmC) : up (M : ℂ) f = (-1 : ℂ) • dS f + (M : ℂ) • xS f := by
  refine Subtype.ext (funext fun x => ?_)
  show -(dS f).1 x + (M : ℂ) * ((x : ℂ) * f.1 x) = (-1 : ℂ) * (dS f).1 x + (M : ℂ) * ((x : ℂ) * f.1 x)
  ring

theorem IsPG.up (hM : M ≠ 0) {f : SmC} (hf : IsPG M f) : IsPG M (up (M : ℂ) f) := by
  rw [up_eq]
  exact ((hf.deriv hM).smul _).add (hf.mulx.smul _)

theorem IsPG.dn (hM : M ≠ 0) {f : SmC} (hf : IsPG M f) : IsPG M (dn (M : ℂ) f) :=
  (hf.deriv hM).add (hf.mulx.smul (M : ℂ))

theorem phi_isPG (hM : M ≠ 0) (n : ℕ) : IsPG M (phi M n) := by
  induction n with
  | zero => exact ⟨1, fun x => by rw [eval_one, one_mul]; rfl⟩
  | succ n ih => exact (ih.up hM).smul _

/-- L² の内積（定義） -/
noncomputable def l2 (f g : SmC) : ℂ := ∫ x : ℝ, (starRingEnd ℂ) (f.1 x) * g.1 x

/-- 部分積分（定理・重）：⟨A⁺f, g⟩ = ⟨f, A⁻g⟩ -/
theorem l2_adj (hM : 0 < M) {f g : SmC} (hf : IsPG M f) (hg : IsPG M g) :
    l2 (up (M : ℂ) f) g = l2 f (dn (M : ℂ) g) := by
  have i1 := (hf.up hM.ne').integrable hM hg
  have i2 := hf.integrable hM (hg.dn hM.ne')
  have i3 := (hf.deriv hM.ne').integrable hM hg
  have i4 := hf.integrable hM (hg.deriv hM.ne')
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (f.1 x) * g.1 x)
      ((starRingEnd ℂ) ((dS f).1 x) * g.1 x + (starRingEnd ℂ) (f.1 x) * (dS g).1 x) x := fun x =>
    HasDerivAt.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hasDerivS f x))
      (hasDerivS g x)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (i3.add i4) (hf.integrable hM hg)
  have e : ∀ x : ℝ, (starRingEnd ℂ) ((up (M : ℂ) f).1 x) * g.1 x - (starRingEnd ℂ) (f.1 x) * (dn (M : ℂ) g).1 x
      = -((starRingEnd ℂ) ((dS f).1 x) * g.1 x + (starRingEnd ℂ) (f.1 x) * (dS g).1 x) := by
    intro x
    have a1 : (up (M : ℂ) f).1 x = -(dS f).1 x + (M : ℂ) * ((x : ℂ) * f.1 x) := rfl
    have a2 : (dn (M : ℂ) g).1 x = (dS g).1 x + (M : ℂ) * ((x : ℂ) * g.1 x) := rfl
    rw [a1, a2]
    simp only [_root_.map_add, _root_.map_neg, _root_.map_mul, Complex.conj_ofReal]
    ring
  have h1 : l2 (up (M : ℂ) f) g - l2 f (dn (M : ℂ) g) = 0 := by
    unfold l2
    rw [← integral_sub i1 i2, integral_congr_ae (Filter.Eventually.of_forall e), integral_neg]
    rw [show (∫ x : ℝ, (starRingEnd ℂ) ((dS f).1 x) * g.1 x + (starRingEnd ℂ) (f.1 x) * (dS g).1 x) = 0 from h0,
      neg_zero]
  exact sub_eq_zero.1 h1

theorem l2_smul_left (c : ℂ) (f g : SmC) : l2 (c • f) g = (starRingEnd ℂ) c * l2 f g := by
  unfold l2
  rw [← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (starRingEnd ℂ) (c * f.1 x) * g.1 x = _
  rw [_root_.map_mul, mul_assoc]

theorem l2_smul_right (c : ℂ) (f g : SmC) : l2 f (c • g) = c * l2 f g := by
  unfold l2
  rw [← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (starRingEnd ℂ) (f.1 x) * (c * g.1 x) = _
  ring

theorem l2_symm (f g : SmC) : (starRingEnd ℂ) (l2 f g) = l2 g f := by
  unfold l2
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (starRingEnd ℂ) ((starRingEnd ℂ) (f.1 x) * g.1 x) = _
  rw [_root_.map_mul, Complex.conj_conj, mul_comm]

/-- 定理（重）：⟨φ_m, φ_n⟩ = δ_mn √(π/M) -/
theorem phi_orthogonal (hM : 0 < M) (a b : ℕ) :
    l2 (phi M a) (phi M b) = if a = b then ((√(Real.pi / M) : ℝ) : ℂ) else 0 := by
  have hs : ∀ n, ((sn M n : ℝ) : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (sn_pos hM n).ne'
  have hzero : ∀ f : SmC, l2 f 0 = 0 := by
    intro f
    have h := l2_smul_right 0 f 0
    rwa [zero_smul, zero_mul] at h
  have h00 : l2 (phi M 0) (phi M 0) = ((√(Real.pi / M) : ℝ) : ℂ) := by
    unfold l2
    rw [← integral_gaussian M]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ => Real.exp (-M * x ^ 2)))
    show (starRingEnd ℂ) ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ) * ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal, gauss_sq]
    rfl
  have hstep : ∀ m (g : SmC), IsPG M g →
      ((sn M m : ℝ) : ℂ) * l2 (phi M (m + 1)) g = l2 (phi M m) (dn (M : ℂ) g) := by
    intro m g hg
    rw [← l2_adj hM (phi_isPG hM.ne' m) hg, up_phi hM, l2_smul_left, Complex.conj_ofReal]
  have hs0 : ∀ m, l2 (phi M (m + 1)) (phi M 0) = 0 := by
    intro m
    have h := hstep m (phi M 0) (phi_isPG hM.ne' 0)
    rw [show dn (M : ℂ) (phi M 0) = 0 from dn_psi0 hM.ne', hzero] at h
    exact (mul_eq_zero.1 h).resolve_left (hs m)
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rw [if_pos rfl, h00]
    | succ b => rw [if_neg (Nat.succ_ne_zero b).symm, ← l2_symm, hs0, map_zero]
  | succ a ih =>
    cases b with
    | zero => rw [if_neg (Nat.succ_ne_zero a), hs0]
    | succ b =>
      have h := hstep a (phi M (b + 1)) (phi_isPG hM.ne' (b + 1))
      rw [dn_phi hM, l2_smul_right, ih] at h
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl] at h ⊢
        exact mul_left_cancel₀ (hs a) h
      · rw [if_neg hab, mul_zero] at h
        rw [if_neg fun e => hab (Nat.succ_injective e)]
        exact (mul_eq_zero.1 h).resolve_left (hs a)

theorem toFun_isPG (hM : M ≠ 0) (x : ℕ →₀ ℂ) : IsPG M (toFun M x) := by
  refine @Finsupp.induction_linear _ _ _ (fun x => IsPG M (toFun M x)) x ?_ ?_ ?_
  · beta_reduce
    rw [_root_.map_zero]
    exact ⟨0, fun t => by rw [eval_zero, zero_mul]; rfl⟩
  · intro f g hf hg
    beta_reduce
    rw [_root_.map_add]
    exact hf.add hg
  · intro n a
    beta_reduce
    rw [toFun_single]
    exact (phi_isPG hM n).smul a

theorem l2_add_right (hM : 0 < M) {f g h : SmC} (hf : IsPG M f) (hg : IsPG M g) (hh : IsPG M h) :
    l2 f (g + h) = l2 f g + l2 f h := by
  unfold l2
  rw [← integral_add (hf.integrable hM hg) (hf.integrable hM hh)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (starRingEnd ℂ) (f.1 x) * (g.1 x + h.1 x) = _
  exact mul_add _ _ _

/-- 定理（重）：準位の表現の内積は、実際の状態の L² の内積の定数倍 -/
theorem toFun_isometry (hM : 0 < M) (x y : ℕ →₀ ℂ) :
    l2 (toFun M x) (toFun M y) = ((√(Real.pi / M) : ℝ) : ℂ) * fip x y := by
  have hP := toFun_isPG (M := M) hM.ne'
  have hr : ∀ f : SmC, l2 f 0 = 0 := by
    intro f
    have h := l2_smul_right 0 f 0
    rwa [zero_smul, zero_mul] at h
  have key : ∀ (a : ℕ) (c : ℂ) (y : ℕ →₀ ℂ), l2 (toFun M (Finsupp.single a c)) (toFun M y)
      = ((√(Real.pi / M) : ℝ) : ℂ) * fip (Finsupp.single a c) y := by
    intro a c y
    refine @Finsupp.induction_linear _ _ _ (fun y => l2 (toFun M (Finsupp.single a c)) (toFun M y)
      = ((√(Real.pi / M) : ℝ) : ℂ) * fip (Finsupp.single a c) y) y ?_ ?_ ?_
    · beta_reduce
      rw [_root_.map_zero, hr, fip_zero_right, mul_zero]
    · intro f g hf hg
      beta_reduce at hf hg ⊢
      rw [_root_.map_add, l2_add_right hM (hP _) (hP _) (hP _), hf, hg, fip_add_right, mul_add]
    · intro b d
      beta_reduce
      rw [toFun_single, toFun_single, l2_smul_right, l2_smul_left, phi_orthogonal hM, fip_single]
      split_ifs <;> ring
  refine @Finsupp.induction_linear _ _ _ (fun x => l2 (toFun M x) (toFun M y)
      = ((√(Real.pi / M) : ℝ) : ℂ) * fip x y) x ?_ ?_ ?_
  · beta_reduce
    rw [_root_.map_zero, ← l2_symm, hr, _root_.map_zero, fip_zero_left, mul_zero]
  · intro f g hf hg
    beta_reduce at hf hg ⊢
    rw [_root_.map_add, ← l2_symm, l2_add_right hM (hP _) (hP _) (hP _), _root_.map_add, l2_symm, l2_symm,
      hf, hg, fip_add_left, mul_add]
  · intro a c
    exact key a c y

end CFT.TwoN.Osc
