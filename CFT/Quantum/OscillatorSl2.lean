/-
  XIV.7 の量子の n：Ω の振動子 ĥ = −(1/2M)∂² + (M/2)x² の準位 n + ½。

  因数分解 A⁺ = −∂ + Mx、A⁻ = ∂ + Mx、A⁻A⁺ = A⁺A⁻ + 2M、ĥ = (A⁺A⁻ + M)/(2M) を使うと、
  H = ĥ/2、E = (A⁺)²/(4M)、F = (A⁻)²/(4M) は sl(2,ℝ) の交換関係をみたし、Casimir は −3/16。
  準位 n の重さは (n + ½)/2 で、E は n を 2 上げる。偶数の n は最低の重さ 1/4、奇数の n は 3/4 の表現に入る。
-/
import CFT.Quantum.TwoQuantumNumbers
import CFT.Spherical.ConformalFrameOmega
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option maxHeartbeats 3000000

open Complex (I)

namespace CFT.TwoN.Osc

/-! ### 1. C^∞ 関数の上の x と ∂ -/

/-- ℝ の上の複素数値の C^∞ 関数の空間（定義） -/
noncomputable def SmC : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∀ k : ℕ, ContDiff ℝ k f}
  add_mem' hf hg k := (hf k).add (hg k)
  zero_mem' _ := contDiff_const
  smul_mem' _ _ hf k := contDiff_const.mul (hf k)

theorem hasDerivS (f : SmC) (x : ℝ) : HasDerivAt f.1 (deriv f.1 x) x :=
  ((f.2 1).differentiable (by norm_num) x).hasDerivAt

/-- 微分 ∂（定義） -/
noncomputable def dS : Module.End ℂ SmC where
  toFun f := ⟨deriv f.1, fun k => by
    have h := f.2 (k + 1)
    push_cast at h
    exact (contDiff_succ_iff_deriv.1 h).2.2⟩
  map_add' f g := Subtype.ext (funext fun x => ((hasDerivS f x).add (hasDerivS g x)).deriv)
  map_smul' c f := Subtype.ext (funext fun x => ((hasDerivS f x).const_mul c).deriv)

/-- x を掛ける作用素（定義） -/
noncomputable def xS : Module.End ℂ SmC where
  toFun f := ⟨fun x => (x : ℂ) * f.1 x, fun k => Complex.ofRealCLM.contDiff.mul (f.2 k)⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add (x : ℂ) (f.1 x) (g.1 x))
  map_smul' c f := Subtype.ext (funext fun x => mul_left_comm (x : ℂ) c (f.1 x))

theorem dS_apply (f : SmC) (x : ℝ) : (dS f).1 x = deriv f.1 x := rfl
theorem xS_apply (f : SmC) (x : ℝ) : (xS f).1 x = x * f.1 x := rfl

/-- 交換関係 ∂x − x∂ = 1（計算・中） -/
theorem dx (f : SmC) : dS (xS f) = xS (dS f) + f := by
  refine Subtype.ext (funext fun x => ?_)
  have h : HasDerivAt (fun y : ℝ => (y : ℂ) * f.1 y) (1 * f.1 x + x * deriv f.1 x) x :=
    (hasDerivAt_id' x).ofReal_comp.mul (hasDerivS f x)
  refine h.deriv.trans ?_
  show 1 * f.1 x + x * deriv f.1 x = x * deriv f.1 x + f.1 x
  ring

/-! ### 2. sl(2,ℝ) の生成子と Casimir -/

variable (m : ℂ)

/-- P = −(iM/2)x²（定義） -/
noncomputable def oP : Module.End ℂ SmC := (-(I * m / 2)) • (xS * xS)
/-- D = −(x∂ + ½)/2（定義） -/
noncomputable def oD : Module.End ℂ SmC := (-(1 / 2 : ℂ)) • (xS * dS + (1 / 2 : ℂ) • 1)
/-- K = (i/2M)∂²（定義） -/
noncomputable def oK : Module.End ℂ SmC := (I / (2 * m)) • (dS * dS)
/-- ĥ = −(1/2M)∂² + (M/2)x²（定義、Ω の振動子の演算子） -/
noncomputable def ham : Module.End ℂ SmC := (-(1 / (2 * m))) • (dS * dS) + (m / 2) • (xS * xS)
/-- A⁺ = −∂ + Mx（定義） -/
noncomputable def up : Module.End ℂ SmC := -dS + m • xS
/-- A⁻ = ∂ + Mx（定義） -/
noncomputable def dn : Module.End ℂ SmC := dS + m • xS
/-- H = ĥ/2（定義） -/
noncomputable def oH : Module.End ℂ SmC := (1 / 2 : ℂ) • ham m
/-- E = (A⁺)²/(4M)（定義） -/
noncomputable def oE : Module.End ℂ SmC := (1 / (4 * m)) • (up m * up m)
/-- F = (A⁻)²/(4M)（定義） -/
noncomputable def oF : Module.End ℂ SmC := (1 / (4 * m)) • (dn m * dn m)

variable {m}

/-- 定理（中）：P, D, K は sl(2,ℝ) の交換関係をみたし、Casimir はどの C^∞ 関数の上でも −3/16 -/
theorem osc_sl2 (hm : m ≠ 0) : IsSL2 (oP m) oD (oK m) ∧
    ∀ f, cas (oP m) oD (oK m) f = (-3 / 16 : ℂ) • f := by
  have h : (-(I * m / 2)) * (I / (2 * m)) = 1 / 4 := by
    field_simp
    linear_combination (-4 * m) * Complex.I_sq
  unfold oP oK oD cas
  generalize -(I * m / 2) = a at h ⊢
  generalize I / (2 * m) = b at h ⊢
  refine ⟨⟨?_, ?_, ?_⟩, fun f => ?_⟩
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.one_apply, map_add, map_smul, dx]
    match_scalars <;> ring
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.one_apply, map_add, map_smul, dx]
    match_scalars <;> first
      | (ring1; done)
      | linear_combination (-4 : ℂ) * h
      | linear_combination (-2 : ℂ) * h
  · refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.one_apply, map_add, map_smul, dx]
    match_scalars <;> ring
  · simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.one_apply, map_add, map_smul, dx]
    match_scalars <;> first
      | (ring1; done)
      | linear_combination (-1 : ℂ) * h
      | linear_combination (-4 : ℂ) * h
      | linear_combination (-2 : ℂ) * h

/-- 計算（中）：A⁻A⁺ = A⁺A⁻ + 2M -/
theorem dn_up (f : SmC) : dn m (up m f) = up m (dn m f) + (2 * m) • f := by
  unfold dn up
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_smul, map_neg, dx]
  module

/-- 因数分解（定理・中）：ĥ = (A⁺A⁻ + M)/(2M) -/
theorem ham_factor (hm : m ≠ 0) (f : SmC) :
    ham m f = (1 / (2 * m)) • up m (dn m f) + (1 / 2 : ℂ) • f := by
  unfold ham dn up
  simp only [LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add,
    map_smul, dx]
  match_scalars <;> field_simp <;> ring

/-- 定理（中）：H = ĥ/2、E = (A⁺)²/4M、F = (A⁻)²/4M から作る実の生成子は、上の P, D, K そのもの -/
theorem osc_generators (hm : m ≠ 0) :
    gP (oH m) (oE m) (oF m) = oP m ∧ gD (oE m) (oF m) = oD ∧ gK (oH m) (oE m) (oF m) = oK m := by
  unfold gP gD gK oH oE oF oP oD oK ham dn up
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun f => ?_ <;>
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.one_apply, map_add, map_smul, map_neg, dx] <;>
    match_scalars <;> field_simp <;> ring

/-! ### 3. 準位 -/

section levels

variable {M : ℝ}

/-- 基底状態 e^{−Mx²/2}（定義。`CFT.Conformal.ground_state` と同じ関数） -/
noncomputable def psi0 (M : ℝ) : SmC :=
  ⟨fun x => ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ), fun k => Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.pow 2)).neg.div_const 2))⟩

/-- 計算（中）：A⁻ は基底状態を消す -/
theorem dn_psi0 (hM : M ≠ 0) : dn (M : ℂ) (psi0 M) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have h : HasDerivAt (psi0 M).1 ((-(M * x) * Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ) x :=
    (CFT.Conformal.ground_state M x hM).1.ofReal_comp
  show deriv (psi0 M).1 x + (M : ℂ) * ((x : ℂ) * ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ)) = 0
  rw [h.deriv]
  push_cast
  ring

theorem psi0_ne : psi0 M ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) 0
  have h2 : ((Real.exp (-(M * 0 ^ 2) / 2) : ℝ) : ℂ) = 0 := h1
  exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.1 h2)

/-- s_n = √(2M(n + 1))（定義） -/
noncomputable def sn (M : ℝ) (n : ℕ) : ℝ := √(2 * M * (n + 1))

theorem sn_pos (hM : 0 < M) (n : ℕ) : 0 < sn M n := Real.sqrt_pos.2 (by positivity)

theorem sn_sq (hM : 0 < M) (n : ℕ) : ((sn M n : ℝ) : ℂ) * sn M n = 2 * M * (n + 1) := by
  rw [← Complex.ofReal_mul, sn, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- 準位 n の状態 φ_n = A⁺φ_{n−1}/√(2Mn)（定義） -/
noncomputable def phi (M : ℝ) : ℕ → SmC
  | 0 => psi0 M
  | n + 1 => ((sn M n : ℝ) : ℂ)⁻¹ • up (M : ℂ) (phi M n)

theorem up_phi (hM : 0 < M) (n : ℕ) : up (M : ℂ) (phi M n) = ((sn M n : ℝ) : ℂ) • phi M (n + 1) := by
  have h : ((sn M n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sn_pos hM n).ne'
  show _ = ((sn M n : ℝ) : ℂ) • (((sn M n : ℝ) : ℂ)⁻¹ • up (M : ℂ) (phi M n))
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem dn_phi (hM : 0 < M) (n : ℕ) : dn (M : ℂ) (phi M (n + 1)) = ((sn M n : ℝ) : ℂ) • phi M n := by
  induction n with
  | zero =>
    have h : ((sn M 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sn_pos hM 0).ne'
    have hs := sn_sq hM 0
    show dn (M : ℂ) (((sn M 0 : ℝ) : ℂ)⁻¹ • up (M : ℂ) (psi0 M)) = _
    rw [map_smul, dn_up, dn_psi0 hM.ne', map_zero, zero_add, smul_smul]
    show _ = ((sn M 0 : ℝ) : ℂ) • psi0 M
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ h, hs]
    push_cast
    ring
  | succ n ih =>
    have h : ((sn M (n + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sn_pos hM (n + 1)).ne'
    have hs := sn_sq hM (n + 1)
    have hs' := sn_sq hM n
    show dn (M : ℂ) (((sn M (n + 1) : ℝ) : ℂ)⁻¹ • up (M : ℂ) (phi M (n + 1))) = _
    rw [map_smul, dn_up, ih, map_smul, up_phi hM, smul_smul, ← add_smul, smul_smul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ h, hs, hs']
    push_cast
    ring

/-- 定理（中）：ĥφ_n = (n + ½)φ_n -/
theorem ham_phi (hM : 0 < M) (n : ℕ) : ham (M : ℂ) (phi M n) = ((n : ℂ) + 1 / 2) • phi M n := by
  have hm : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  rw [ham_factor hm]
  cases n with
  | zero =>
    show (1 / (2 * (M : ℂ))) • up (M : ℂ) (dn (M : ℂ) (psi0 M)) + (1 / 2 : ℂ) • psi0 M = _
    rw [dn_psi0 hM.ne', map_zero, smul_zero, zero_add, Nat.cast_zero, zero_add]
    rfl
  | succ n =>
    rw [dn_phi hM, map_smul, up_phi hM, smul_smul, smul_smul, ← add_smul, mul_assoc, sn_sq hM]
    congr 1
    push_cast
    field_simp

/-- 定理（中）：φ_n は 0 でない -/
theorem phi_ne (hM : 0 < M) (n : ℕ) : phi M n ≠ 0 := by
  induction n with
  | zero => exact psi0_ne
  | succ n ih =>
    intro h
    have h1 := dn_phi hM n
    rw [h, map_zero] at h1
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 (sn_pos hM n).ne') ih h1.symm

/-- α_n = √((n + 1)(n + 2))/2（定義） -/
noncomputable def al (n : ℕ) : ℝ := √(((n : ℝ) + 1) * (n + 2)) / 2
/-- β_n = √(n(n − 1))/2（定義） -/
noncomputable def be (n : ℕ) : ℝ := √((n : ℝ) * (n - 1)) / 2

theorem sn_mul (hM : 0 < M) (n : ℕ) : sn M n * sn M (n + 1) = 4 * M * al n := by
  unfold sn al
  rw [← Real.sqrt_mul (by positivity)]
  have e : 2 * M * ((n : ℝ) + 1) * (2 * M * (((n + 1 : ℕ) : ℝ) + 1)) = (2 * M) ^ 2 * (((n : ℝ) + 1) * (n + 2)) := by
    push_cast
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- 定理（中）：E は準位を 2 上げ、F は 2 下げる -/
theorem oE_phi (hM : 0 < M) (n : ℕ) : oE (M : ℂ) (phi M n) = ((al n : ℝ) : ℂ) • phi M (n + 2) := by
  have hm : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have h := congrArg (fun r : ℝ => (r : ℂ)) (sn_mul hM n)
  push_cast at h
  show (1 / (4 * (M : ℂ))) • up (M : ℂ) (up (M : ℂ) (phi M n)) = _
  rw [up_phi hM, map_smul, up_phi hM, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, h]
  field_simp

theorem oF_phi (hM : 0 < M) (n : ℕ) : oF (M : ℂ) (phi M n) = ((be n : ℝ) : ℂ) • phi M (n - 2) := by
  have hm : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  show (1 / (4 * (M : ℂ))) • dn (M : ℂ) (dn (M : ℂ) (phi M n)) = _
  match n with
  | 0 =>
    have e : be 0 = 0 := by simp [be]
    show (1 / (4 * (M : ℂ))) • dn (M : ℂ) (dn (M : ℂ) (psi0 M)) = _
    rw [dn_psi0 hM.ne', map_zero, smul_zero, e, Complex.ofReal_zero, zero_smul]
  | 1 =>
    have e : be 1 = 0 := by simp [be]
    rw [dn_phi hM, map_smul]
    show (1 / (4 * (M : ℂ))) • ((sn M 0 : ℝ) : ℂ) • dn (M : ℂ) (psi0 M) = _
    rw [dn_psi0 hM.ne', smul_zero, smul_zero, e, Complex.ofReal_zero, zero_smul]
  | n + 2 =>
    have h := congrArg (fun r : ℝ => (r : ℂ)) (sn_mul hM n)
    push_cast at h
    have e : be (n + 2) = al n := by
      unfold be al
      push_cast
      congr 2
      ring
    rw [dn_phi hM, map_smul, dn_phi hM, smul_smul, smul_smul, e]
    show _ = ((al n : ℝ) : ℂ) • phi M n
    congr 1
    rw [mul_assoc, mul_comm ((sn M (n + 1) : ℝ) : ℂ), h]
    field_simp

/-! ### 4. ユニタリな表現とのつながり -/

/-- 準位の表現（定義）：n を基底とし、重さは (n + ½)/2 -/
noncomputable def lH : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) := sh (fun n : ℕ => ((n : ℝ) + 1 / 2) / 2) id
noncomputable def lE : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) := sh al (fun n => n + 2)
noncomputable def lF : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) := sh be (fun n => n - 2)

/-- 定理（中）：準位の表現はユニタリ -/
theorem level_unitary : UnitaryRep fip lH lE lF := by
  refine model_unitary _ _ _ _ _ (fun n => ?_) (fun n => rfl) (fun n => ?_) (fun n hn => ?_) (fun n => ?_)
  · push_cast
    ring
  · show be (n + 2) = al n
    unfold be al
    push_cast
    congr 2
    ring
  · match n with
    | 0 => simp [be] at hn
    | 1 => simp [be] at hn
    | n + 2 => rfl
  · have h1 : 0 ≤ ((n : ℝ) + 1) * (n + 2) := by positivity
    have h2 : 0 ≤ (n : ℝ) * (n - 1) := by
      rcases n with _ | n
      · simp
      · push_cast
        have : ((n : ℝ) + 1) * (n + 1 - 1) = ((n : ℝ) + 1) * n := by ring
        rw [this]
        positivity
    have e1 := Real.mul_self_sqrt h1
    have e2 := Real.mul_self_sqrt h2
    unfold al be
    linear_combination (1 / 4 : ℝ) * e1 - (1 / 4 : ℝ) * e2

/-- 基底 n を実際の状態 φ_n に送る写像（定義） -/
noncomputable def toFun (M : ℝ) : (ℕ →₀ ℂ) →ₗ[ℂ] SmC := Finsupp.linearCombination ℂ (phi M)

theorem toFun_single (n : ℕ) (a : ℂ) : toFun M (Finsupp.single n a) = a • phi M n :=
  Finsupp.linearCombination_single ℂ a n

/-- 定理（重）：この写像は単射で、H, E, F と可換。つまり準位の表現は、Ω の振動子の実際の状態のつくる表現 -/
theorem toFun_intertwines (hM : 0 < M) : Function.Injective (toFun M) ∧ ∀ x,
    toFun M (lH x) = oH (M : ℂ) (toFun M x) ∧ toFun M (lE x) = oE (M : ℂ) (toFun M x) ∧
    toFun M (lF x) = oF (M : ℂ) (toFun M x) := by
  constructor
  · have h : LinearIndependent ℂ (phi M) := by
      refine Module.End.eigenvectors_linearIndependent' (ham (M : ℂ)) (fun n : ℕ => (n : ℂ) + 1 / 2) ?_ (phi M)
        fun n => ⟨Module.End.mem_eigenspace_iff.2 (ham_phi hM n), phi_ne hM n⟩
      intro a b hab
      exact Nat.cast_injective (add_right_cancel hab)
    exact h
  · intro x
    refine @Finsupp.induction_linear _ _ _ (fun x => toFun M (lH x) = oH (M : ℂ) (toFun M x) ∧
      toFun M (lE x) = oE (M : ℂ) (toFun M x) ∧ toFun M (lF x) = oF (M : ℂ) (toFun M x)) x ?_ ?_ ?_
    · simp
    · rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
      simp only [map_add, f1, f2, f3, g1, g2, g3, and_self]
    · intro n a
      have hH : oH (M : ℂ) (phi M n) = ((1 / 2 : ℂ) * (n + 1 / 2)) • phi M n := by
        show (1 / 2 : ℂ) • ham (M : ℂ) (phi M n) = _
        rw [ham_phi hM, smul_smul]
      unfold lH lE lF
      rw [sh_single, sh_single, sh_single, toFun_single, toFun_single, toFun_single, toFun_single, map_smul,
        map_smul, map_smul, hH, oE_phi hM, oF_phi hM, smul_smul, smul_smul, smul_smul]
      refine ⟨?_, ?_, ?_⟩
      · show _ • phi M n = _
        congr 1
        push_cast
        ring
      · congr 1
        ring
      · congr 1
        ring

/-- 定理（中）：エネルギーが負の Ω（H_Ω = −ĥ）では、上げ下げを入れ替えた (−H, F, E) がユニタリな表現になる -/
theorem flip_unitary {V : Type*} [AddCommGroup V] [Module ℂ V] {ip : V → V → ℂ} {H E F : V →ₗ[ℂ] V}
    (h : UnitaryRep ip H E F) : UnitaryRep ip (-H) F E where
  add_right := h.add_right
  smul_right := h.smul_right
  symm := h.symm
  pos := h.pos
  adjH x y := by
    have e1 : ∀ z, (-H) z = (-1 : ℂ) • H z := fun z => by rw [neg_one_smul]; rfl
    rw [e1, e1, h.smul_right, ← h.symm, h.smul_right, map_mul, h.symm, h.adjH]
    simp
  adjE x y := adjF h x y
  HE x := by
    show -(H (F x)) = F (-(H x)) + F x
    rw [h.HF, map_neg]
    abel
  HF x := by
    show -(H (E x)) = E (-(H x)) - E x
    rw [h.HE, map_neg]
    abel
  FE x := by
    show E (F x) = F (E x) + (2 : ℂ) • (-(H x))
    rw [h.FE, smul_neg]
    abel

/-- 量子の n のまとめ（組立て・重）。M > 0、ĥ = −(1/2M)∂² + (M/2)x²（C^∞ 関数の上の実際の微分）：
    (1) φ_n は 0 でなく ĥφ_n = (n + ½)φ_n。φ₀ = e^{−Mx²/2}。
    (2) H = ĥ/2 と E, F から作る P, D, K は x², x∂ + ½, ∂² の式で、sl(2,ℝ) の交換関係をみたし、Casimir は −3/16。
    (3) 準位の表現はユニタリで、φ_n への写像は単射、H, E, F と可換。
    (4) 重さは (n + ½)/2。F は n = 0, 1 を消し、E は n を 2 上げて 0 にしない：偶数の n は最低の重さ 1/4、奇数は 3/4。
    (5) h(h − 1) = −3/16 はどちらの h でも同じ（−1 と違う値）。
    (6) エネルギーが負の Ω（−ĥ）では (−H, F, E) がユニタリな表現 -/
theorem quantum_n (hM : 0 < M) :
    (∀ n, phi M n ≠ 0 ∧ ham (M : ℂ) (phi M n) = ((n : ℂ) + 1 / 2) • phi M n) ∧
    (∀ x, (phi M 0).1 x = ((Real.exp (-(M * x ^ 2) / 2) : ℝ) : ℂ)) ∧
    (gP (oH (M : ℂ)) (oE (M : ℂ)) (oF (M : ℂ)) = oP (M : ℂ) ∧ gD (oE (M : ℂ)) (oF (M : ℂ)) = oD ∧
      gK (oH (M : ℂ)) (oE (M : ℂ)) (oF (M : ℂ)) = oK (M : ℂ) ∧ IsSL2 (oP (M : ℂ)) oD (oK (M : ℂ)) ∧
      ∀ f, cas (oP (M : ℂ)) oD (oK (M : ℂ)) f = (-3 / 16 : ℂ) • f) ∧
    (UnitaryRep fip lH lE lF ∧ Function.Injective (toFun M) ∧ (∀ n, toFun M (Finsupp.single n 1) = phi M n) ∧
      ∀ x, toFun M (lH x) = oH (M : ℂ) (toFun M x) ∧ toFun M (lE x) = oE (M : ℂ) (toFun M x) ∧
        toFun M (lF x) = oF (M : ℂ) (toFun M x)) ∧
    ((∀ n : ℕ, oH (M : ℂ) (phi M n) = (((n : ℂ) + 1 / 2) / 2) • phi M n) ∧
      oF (M : ℂ) (phi M 0) = 0 ∧ oF (M : ℂ) (phi M 1) = 0 ∧
      ∀ n k : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (oE (M : ℂ) ^ k) (phi M n) = c • phi M (n + 2 * k)) ∧
    ((1 / 4 : ℝ) * (1 / 4 - 1) = -3 / 16 ∧ (3 / 4 : ℝ) * (3 / 4 - 1) = -3 / 16) ∧
    UnitaryRep fip (-lH) lF lE := by
  have hm : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  obtain ⟨g1, g2, g3⟩ := osc_generators hm
  obtain ⟨t1, t2⟩ := toFun_intertwines hM
  refine ⟨fun n => ⟨phi_ne hM n, ham_phi hM n⟩, fun _ => rfl, ⟨g1, g2, g3, osc_sl2 hm⟩,
    ⟨level_unitary, t1, fun n => by rw [toFun_single, one_smul], t2⟩, ⟨fun n => ?_, ?_, ?_, fun n k => ?_⟩,
    ⟨by norm_num, by norm_num⟩, flip_unitary level_unitary⟩
  · show (1 / 2 : ℂ) • ham (M : ℂ) (phi M n) = _
    rw [ham_phi hM, smul_smul]
    congr 1
    ring
  · rw [oF_phi hM]
    simp [be]
  · rw [oF_phi hM]
    simp [be]
  · induction k with
    | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, one_smul]; rfl⟩
    | succ k ih =>
      obtain ⟨c, hc, h⟩ := ih
      have ha : ((al (n + 2 * k) : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 ?_) two_pos).ne'
        positivity
      refine ⟨c * al (n + 2 * k), mul_ne_zero hc ha, ?_⟩
      rw [pow_succ', LinearMap.mul_apply, h, map_smul, oE_phi hM, smul_smul]
      rfl

end levels

end CFT.TwoN.Osc
