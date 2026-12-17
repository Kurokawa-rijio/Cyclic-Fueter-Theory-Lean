/-
  基本表現のディラック場 1 味、質量ゼロという定義の帰結

  ワイルスピノルを四元数 ℍ とし、ディラックスピノルを ℍ ⊕ ℍ とする。
  γ₅ は二つの成分の符号の区別であり、質量項は二つの成分を交換する。
  ゲージ表現は基本表現（j = 1/2）、味数は 1、裸の質量は 0 と定義する。
  これは定義として選んだものであり、証明で導かれた値ではない。

  この定義のもとで、共形共変性、縮約で現れる実効質量 W/r、
  質量ゼロでの θ̄ の消去、基本表現の Dynkin 指数からの b₀ = 20/3、
  ワイル二重項の偶数性による大域アノマリーの回避を証明する。
  存在定理に属する問題はここでは扱わない。
-/
import Mathlib
import CFT.Quantum.S3DiracReduction
import CFT.Quantum.F7RunningCoupling

namespace CFT.DiracDecision

open Matrix Complex Quaternion

/-- ディラックスピノル ℍ ⊕ ℍ。第一成分を左、第二成分を右とする。 -/
abbrev Spinor := ℍ[ℝ] × ℍ[ℝ]

/-- γ₅：左成分に +1、右成分に −1 を掛ける。 -/
noncomputable def gamma5 (ψ : Spinor) : Spinor := (ψ.1, -ψ.2)

/-- 左手型への射影。 -/
noncomputable def projL (ψ : Spinor) : Spinor := (ψ.1, 0)

/-- 右手型への射影。 -/
noncomputable def projR (ψ : Spinor) : Spinor := (0, ψ.2)

/-- 質量項：左右成分を交換し、係数 m を掛ける。 -/
noncomputable def massOp (m : ℝ) (ψ : Spinor) : Spinor := (m • ψ.2, m • ψ.1)

/-- 基本表現のゲージ作用：各ワイル成分への左からの四元数乗算。 -/
noncomputable def leftGauge (u : ℍ[ℝ]) (ψ : Spinor) : Spinor := (u * ψ.1, u * ψ.2)

/-- スピノルのノルム二乗（成分の四元数ノルム二乗の和）。 -/
noncomputable def normSqSpinor (ψ : Spinor) : ℝ :=
  Quaternion.normSq ψ.1 + Quaternion.normSq ψ.2

theorem gamma5_sq (ψ : Spinor) : gamma5 (gamma5 ψ) = ψ := by
  ext <;> simp [gamma5]

theorem projL_idem (ψ : Spinor) : projL (projL ψ) = projL ψ := by
  ext <;> simp [projL]

theorem projR_idem (ψ : Spinor) : projR (projR ψ) = projR ψ := by
  ext <;> simp [projR]

theorem projL_add_projR (ψ : Spinor) : projL ψ + projR ψ = ψ := by
  ext <;> simp [projL, projR]

theorem projL_projR (ψ : Spinor) : projL (projR ψ) = 0 := by
  ext <;> simp [projL, projR]

theorem gamma5_projL (ψ : Spinor) : gamma5 (projL ψ) = projL ψ := by
  ext <;> simp [gamma5, projL]

theorem gamma5_projR (ψ : Spinor) : gamma5 (projR ψ) = -projR ψ := by
  ext <;> simp [gamma5, projR]

/-- γ₅ の +1 固有空間は右成分が消えるスピノルに限る。 -/
theorem gamma5_eq_self_iff (ψ : Spinor) : gamma5 ψ = ψ ↔ ψ.2 = 0 := by
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    simp [gamma5] at h2
    have h3 : ψ.2 + ψ.2 = 0 := by nth_rewrite 1 [← h2]; simp
    have h4 : (2 : ℝ) • ψ.2 = 0 := by rw [two_smul]; exact h3
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  · intro h
    ext <;> simp [gamma5, h]

/-- γ₅ の −1 固有空間は左成分が消えるスピノルに限る。 -/
theorem gamma5_eq_neg_self_iff (ψ : Spinor) : gamma5 ψ = -ψ ↔ ψ.1 = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    simp [gamma5] at h1
    have h3 : ψ.1 + ψ.1 = 0 := by nth_rewrite 2 [h1]; simp
    have h4 : (2 : ℝ) • ψ.1 = 0 := by rw [two_smul]; exact h3
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  · intro h
    ext <;> simp [gamma5, h]

/-- 質量項は γ₅ と反交換する。 -/
theorem massOp_anticomm_gamma5 (m : ℝ) (ψ : Spinor) :
    gamma5 (massOp m ψ) = -massOp m (gamma5 ψ) := by
  ext <;> simp [gamma5, massOp]

/-- 質量項は左右の手型を交換する。 -/
theorem projL_massOp (m : ℝ) (ψ : Spinor) :
    projL (massOp m ψ) = massOp m (projR ψ) := by
  ext <;> simp [projL, projR, massOp]

theorem massOp_sq (m : ℝ) (ψ : Spinor) :
    massOp m (massOp m ψ) = (m ^ 2) • ψ := by
  apply Prod.ext <;> simp [massOp, smul_smul, pow_two]

theorem massOp_zero (ψ : Spinor) : massOp 0 ψ = 0 := by
  ext <;> simp [massOp]

/-- ゲージ作用は γ₅ と交換し、手型を保つ。 -/
theorem leftGauge_comm_gamma5 (u : ℍ[ℝ]) (ψ : Spinor) :
    leftGauge u (gamma5 ψ) = gamma5 (leftGauge u ψ) := by
  ext <;> simp [leftGauge, gamma5, mul_neg]

theorem leftGauge_mul (u v : ℍ[ℝ]) (ψ : Spinor) :
    leftGauge (u * v) ψ = leftGauge u (leftGauge v ψ) := by
  ext <;> simp [leftGauge, mul_assoc]

/-- 単位四元数の左乗算はスピノルのノルムを保つ。 -/
theorem leftGauge_normSq (u : ℍ[ℝ]) (hu : Quaternion.normSq u = 1)
    (ψ : Spinor) : normSqSpinor (leftGauge u ψ) = normSqSpinor ψ := by
  simp [normSqSpinor, leftGauge, map_mul Quaternion.normSq, hu]

/-! ### 共形共変性

計量の共形因子を Ω = e^f と書く。共形変換された計量でのディラック作用素は
  D_g φ = e^{-f} (φ' + (3/2) f' φ)
の形を取り、重み −3/2 の場 φ = e^{-3f/2} ψ に対して
  D_g (e^{-3f/2} ψ) = e^{-5f/2} ψ'
が成り立つ。質量項 mψ はこの重み変換と両立しない。 -/

/-- 成分ごとの微分。 -/
noncomputable def dSpinor (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  (deriv (fun y => (ψ y).1) x, deriv (fun y => (ψ y).2) x)

/-- 共形因子 e^f の計量でのディラック作用素（一次元模型）。 -/
noncomputable def covDirac (f : ℝ → ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  Real.exp (-f x) • (dSpinor ψ x + (3 / 2 * deriv f x) • ψ x)

/-- 質量項つきの作用素。 -/
noncomputable def covDiracMass (f : ℝ → ℝ) (m : ℝ) (ψ : ℝ → Spinor) (x : ℝ) : Spinor :=
  covDirac f ψ x + m • ψ x

private theorem deriv_weight_smul {f : ℝ → ℝ} {ψ : ℝ → ℍ[ℝ]} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) :
    deriv (fun y => Real.exp ((-3 / 2) * f y) • ψ y) x =
      Real.exp ((-3 / 2) * f x) • deriv ψ x +
        (-3 / 2 * deriv f x * Real.exp ((-3 / 2) * f x)) • ψ x := by
  have hc : HasDerivAt (fun y => Real.exp ((-3 / 2) * f y))
      (Real.exp ((-3 / 2) * f x) * (-3 / 2 * deriv f x)) x := by
    have h1 : HasDerivAt (fun y => (-3 / 2) * f y) (-3 / 2 * deriv f x) x := by
      simpa using (hf.hasDerivAt.const_mul (-3 / 2 : ℝ))
    simpa [mul_comm] using h1.exp
  rw [deriv_smul hc.differentiableAt hψ, hc.deriv,
    show Real.exp ((-3 / 2) * f x) * (-3 / 2 * deriv f x) =
      -3 / 2 * deriv f x * Real.exp ((-3 / 2) * f x) from by ring]

/-- 共形共変性：重み −3/2 の場に対して D_g は重み −5/2 で作用する。 -/
theorem conformal_covariance {f : ℝ → ℝ} {ψ : ℝ → Spinor} {x : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hψ1 : DifferentiableAt ℝ (fun y => (ψ y).1) x)
    (hψ2 : DifferentiableAt ℝ (fun y => (ψ y).2) x) :
    covDirac f (fun y => Real.exp ((-3 / 2) * f y) • ψ y) x =
      Real.exp (-5 * f x / 2) • dSpinor ψ x := by
  have hexp : Real.exp (-f x) * Real.exp ((-3 / 2) * f x) =
      Real.exp (-5 * f x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply Prod.ext
  · simp only [covDirac, dSpinor, Prod.smul_fst, Prod.fst_add]
    rw [deriv_weight_smul hf hψ1, smul_add, smul_add, smul_smul, smul_smul, hexp,
      smul_smul, smul_smul, add_assoc, ← add_smul]
    have hcoeff : Real.exp (-f x) * (-3 / 2 * deriv f x * Real.exp ((-3 / 2) * f x)) +
        Real.exp (-f x) * (3 / 2 * deriv f x) * Real.exp ((-3 / 2) * f x) = 0 := by
      ring
    rw [hcoeff, zero_smul, add_zero]
  · simp only [covDirac, dSpinor, Prod.smul_snd, Prod.snd_add]
    rw [deriv_weight_smul hf hψ2, smul_add, smul_add, smul_smul, smul_smul, hexp,
      smul_smul, smul_smul, add_assoc, ← add_smul]
    have hcoeff : Real.exp (-f x) * (-3 / 2 * deriv f x * Real.exp ((-3 / 2) * f x)) +
        Real.exp (-f x) * (3 / 2 * deriv f x) * Real.exp ((-3 / 2) * f x) = 0 := by
      ring
    rw [hcoeff, zero_smul, add_zero]

/-- 質量項は重み −3/2 で変換され、共形共変性の重み −5/2 とずれる。 -/
theorem mass_term_weight {f : ℝ → ℝ} {ψ : ℝ → Spinor} {x : ℝ} (m : ℝ)
    (hf : DifferentiableAt ℝ f x)
    (hψ1 : DifferentiableAt ℝ (fun y => (ψ y).1) x)
    (hψ2 : DifferentiableAt ℝ (fun y => (ψ y).2) x) :
    covDiracMass f m (fun y => Real.exp ((-3 / 2) * f y) • ψ y) x =
      Real.exp (-5 * f x / 2) • dSpinor ψ x +
        (m * Real.exp ((-3 / 2) * f x)) • ψ x := by
  rw [covDiracMass, conformal_covariance hf hψ1 hψ2]
  congr 1
  rw [smul_smul]

/-- 質量ゼロでは共形共変性がそのまま成り立つ。 -/
theorem conformal_covariance_mass_zero {f : ℝ → ℝ} {ψ : ℝ → Spinor} {x : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hψ1 : DifferentiableAt ℝ (fun y => (ψ y).1) x)
    (hψ2 : DifferentiableAt ℝ (fun y => (ψ y).2) x) :
    covDiracMass f 0 (fun y => Real.exp ((-3 / 2) * f y) • ψ y) x =
      Real.exp (-5 * f x / 2) • dSpinor ψ x := by
  rw [mass_term_weight 0 hf hψ1 hψ2]
  simp

/-- 共形共変性が質量項込みで成り立つなら質量はゼロである。
    f x ≠ 0 かつ ψ x ≠ 0 の点で判定できる。 -/
theorem mass_eq_zero_of_conformal {f : ℝ → ℝ} {ψ : ℝ → Spinor} {x : ℝ}
    {m : ℝ} (hf : DifferentiableAt ℝ f x)
    (hψ1 : DifferentiableAt ℝ (fun y => (ψ y).1) x)
    (hψ2 : DifferentiableAt ℝ (fun y => (ψ y).2) x)
    (hfx : f x ≠ 0) (hψx : ψ x ≠ 0)
    (h : covDiracMass f m (fun y => Real.exp ((-3 / 2) * f y) • ψ y) x =
      Real.exp (-5 * f x / 2) • (dSpinor ψ x + m • ψ x)) :
    m = 0 := by
  rw [mass_term_weight m hf hψ1 hψ2, smul_add, smul_smul] at h
  have h' : (m * Real.exp ((-3 / 2) * f x)) • ψ x =
      (Real.exp (-5 * f x / 2) * m) • ψ x :=
    add_left_cancel h
  have h'' : (m * Real.exp ((-3 / 2) * f x) -
        Real.exp (-5 * f x / 2) * m) • ψ x = 0 := by
    rw [sub_smul, h', sub_self]
  replace h' := h''
  rcases smul_eq_zero.mp h' with hc | hψ0
  · have hexp : Real.exp ((-3 / 2) * f x) ≠ Real.exp (-5 * f x / 2) := by
      intro he
      have := Real.exp_injective he
      apply hfx
      linarith
    have : m * (Real.exp ((-3 / 2) * f x) - Real.exp (-5 * f x / 2)) = 0 := by
      linarith [hc]
    rcases mul_eq_zero.mp this with hm | hd
    · exact hm
    · exact absurd (sub_eq_zero.mp hd) hexp
  · exact absurd hψ0 hψx

/-! ### 縮約で現れる実効質量 m_eff = W / r -/

/-- 二次元縮約の実効質量。 -/
noncomputable def effMass (W r : ℝ) : ℝ := W / r

/-- 縮約された作用素：実効質量による左右成分の交換。 -/
noncomputable def reducedOp (W r : ℝ) (ψ : Spinor) : Spinor := massOp (effMass W r) ψ

theorem effMass_neck (r : ℝ) : effMass 0 r = 0 := by
  simp [effMass]

theorem effMass_cap (r : ℝ) (hr : r ≠ 0) : effMass 1 r = 1 / r := by
  simp [effMass]

theorem effMass_cap_neg (r : ℝ) (hr : r ≠ 0) : effMass (-1) r = -(1 / r) := by
  simp [effMass]
  field_simp

theorem reducedOp_sq (W r : ℝ) (ψ : Spinor) :
    reducedOp W r (reducedOp W r ψ) = ((W / r) ^ 2) • ψ := by
  simp [reducedOp, effMass, massOp_sq]

/-- 対称なスピノルは固有値 W/r の固有ベクトルである。 -/
theorem reducedOp_eigen_symm (W r : ℝ) (a : ℍ[ℝ]) :
    reducedOp W r (a, a) = (W / r) • (a, a) := by
  ext <;> simp [reducedOp, effMass, massOp]

/-- 反対称なスピノルは固有値 −W/r の固有ベクトルである。 -/
theorem reducedOp_eigen_antisymm (W r : ℝ) (a : ℍ[ℝ]) :
    reducedOp W r (a, -a) = (-(W / r)) • (a, -a) := by
  ext <;> simp [reducedOp, effMass, massOp, smul_neg, neg_smul]

/-- 首（W = 0）では縮約作用素は消え、零モードが残る。 -/
theorem reducedOp_neck (r : ℝ) (ψ : Spinor) : reducedOp 0 r ψ = 0 := by
  simp [reducedOp, effMass, massOp]

/-! ### S³ 上のスペクトルとギャップ -/

/-- 単位 S³ 上のディラック固有値 ±(n + 3/2)。 -/
noncomputable def s3Level (n : ℕ) (s : ℝ) : ℝ := s * (n + 3 / 2)

theorem s3Level_abs_ge (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    3 / 2 ≤ |s3Level n s| := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases hs with rfl | rfl
  · rw [s3Level, one_mul, _root_.abs_of_nonneg (by linarith : (0:ℝ) ≤ n + 3 / 2)]
    linarith
  · rw [s3Level, _root_.abs_of_nonpos (by linarith : (-1:ℝ) * (n + 3 / 2) ≤ 0)]
    linarith

theorem s3Level_ne_zero (n : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s3Level n s ≠ 0 := by
  have h := s3Level_abs_ge n hs
  intro hz
  rw [hz] at h
  simp at h
  norm_num at h

/-! ### θ̄ とカイラル回転

質量行列式の位相と θ_YM の組は、カイラル回転 α のもとで
(θ_YM, z) ↦ (θ_YM − 2α, e^{2iα} z) と変換され、組の位相
e^{iθ_YM} z は不変である。質量ゼロ（z = 0）では α = θ_YM / 2 と
選ぶことで θ_YM を消去でき、質量もゼロのままである。 -/

/-- カイラル回転で不変な位相の組。 -/
noncomputable def thetaPhase (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (θ * Complex.I) * z

theorem thetaPhase_chiral_invariant (θ α : ℝ) (z : ℂ) :
    thetaPhase (θ - 2 * α) (Complex.exp (2 * α * Complex.I) * z) =
      thetaPhase θ z := by
  simp only [thetaPhase]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- 質量ゼロではカイラル回転で θ_YM を消去できる。 -/
theorem theta_eliminable_of_mass_zero (θ : ℝ) :
    ∃ α : ℝ, θ - 2 * α = 0 ∧
      Complex.exp (2 * α * Complex.I) * (0 : ℂ) = 0 := by
  exact ⟨θ / 2, by ring, by simp⟩

/-- 質量 z が非零なら、組の位相 thetaPhase θ z は 0 でない（すべての θ で）。
    （解説：カイラル回転で θ_YM だけを消しても組の位相は残る、という読みに当たる） -/
theorem thetaPhase_ne_zero_of_mass_ne_zero {θ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    thetaPhase θ z ≠ 0 := by
  simp [thetaPhase, hz, Complex.exp_ne_zero]

/-! ### 基本表現の Dynkin 指数と b₀

基本表現の生成子は T_a = σ_a / 2 で、tr(T_a T_b) = (1/2) δ_ab。
Dynkin 指数 T(F) = 1/2 がこのトレースから出る。ディラック 1 味では
b₀ = (11/3)·2 − (4/3)·(1/2)·1 = 20/3 となる。 -/

/-- 基本表現の生成子 T_a = σ_a / 2。 -/
noncomputable def genFund (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • CFT.S3Dirac.σ a

theorem genFund_trace_mul (a b : Fin 3) :
    Matrix.trace (genFund a * genFund b) = if a = b then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [genFund, CFT.S3Dirac.σ, CFT.AlphaV.σx, CFT.AlphaV.σy, CFT.AlphaV.σz,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [Complex.ext_iff]

/-- 基本表現の Dynkin 指数はトレースから 1/2 である。 -/
theorem dynkinIndex_fundamental :
    Matrix.trace (genFund 0 * genFund 0) = 1 / 2 :=
  genFund_trace_mul 0 0

/-- 生成子の二乗和は Casimir 3/4 を与える（j = 1/2 の j(j+1)）。 -/
theorem genFund_casimir :
    ∑ a, genFund a * genFund a = (3 / 4 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [genFund, CFT.S3Dirac.σ, CFT.AlphaV.σx, CFT.AlphaV.σy, CFT.AlphaV.σz,
      Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [Complex.ext_iff]

/-- 算術の照合（数値・軽）：(11/3)·2 − (4/3)·(1/2)·1 = 20/3。
    （解説：SU(2)、基本表現のディラック 1 味での b₀ の値。Dynkin 指数 T(F) = 1/2 と
    係数の公式は入力で、この定理は算術だけ） -/
theorem b0_dirac_one_flavour :
    (11 / 3 : ℚ) * 2 - 4 / 3 * (1 / 2) * 1 = 20 / 3 := by norm_num

theorem b0_dirac_one_flavour' :
    CFT.F7.b0General 2 (1 / 2) 1 (1 / 2) 0 = 20 / 3 :=
  CFT.F7.b0_one_fermion

theorem b0_dirac_pos : (0 : ℚ) < 20 / 3 := by norm_num

/-- 随伴表現 1 味では寄与が −8/3 となり、基本表現と異なる。 -/
theorem b0_adjoint_one_flavour :
    (11 / 3 : ℚ) * 2 - 4 / 3 * 2 * 1 = 14 / 3 := by norm_num

/-! ### ワイル二重項の偶数性

ディラック 1 味はワイル二重項 2 個からなり、大域アノマリーの符号
(−1)^{二重項の個数} は +1 である。 -/

/-- ディラック 1 味を構成するワイル二重項の個数。 -/
noncomputable def weylDoubletsPerDirac : ℕ := 2

theorem weylDoublets_even : Even weylDoubletsPerDirac := ⟨1, rfl⟩

theorem global_anomaly_sign_dirac :
    (-1 : ℤ) ^ weylDoubletsPerDirac = 1 := by
  simp [weylDoubletsPerDirac]

theorem global_anomaly_sign_even (n : ℕ) : (-1 : ℤ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  simp

theorem global_anomaly_sign_odd (n : ℕ) : (-1 : ℤ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, global_anomaly_sign_even]
  simp

/-! ### 定義として選んだ値の記録 -/

/-- 定義として選ぶ味数。 -/
noncomputable def diracFlavours : ℕ := 1

/-- 定義として選ぶ裸の質量。 -/
noncomputable def diracMass : ℝ := 0

/-- 定義として選ぶ表現のスピン j = 1/2。 -/
noncomputable def diracRepSpin : ℚ := 1 / 2

/-- 定義のもとでの組立て：質量項は消え、b₀ = 20/3、
    大域アノマリーの符号は +1、θ_YM は消去可能である。 -/
theorem decision_assembly (θ : ℝ) (ψ : Spinor) :
    massOp diracMass ψ = 0 ∧
    CFT.F7.b0General 2 (1 / 2) diracFlavours (1 / 2) 0 = 20 / 3 ∧
    (-1 : ℤ) ^ (diracFlavours * weylDoubletsPerDirac) = 1 ∧
    ∃ α : ℝ, θ - 2 * α = 0 := by
  refine ⟨massOp_zero ψ, ?_, ?_, θ / 2, by ring⟩
  · norm_num [diracFlavours, CFT.F7.b0General]
  · simp [diracFlavours, weylDoubletsPerDirac]

end CFT.DiracDecision
