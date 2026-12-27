/-
  XV.22（6）：ヘッジホッグの場の中の Dirac 作用素（直交座標の枠）と、一方向の単極子の場の中の Dirac 作用素（球面の枠）の対応。

  計量 a(ρ)²(−dη² + dρ²) + ℓ²dΩ² を二つの枠で書く：
    直交座標の枠 Ω⁻¹(∂_η, F⁻¹∂_{x_a})（x ∈ ℝ³、|x| = s(ρ)、ds/dρ = s·a/ℓ、ΩF = ℓ/|x|）と、球面の枠 a⁻¹∂_η、a⁻¹∂_ρ、ℓ⁻¹∂_θ、(ℓ sin θ)⁻¹∂_φ（`nE`）。
  場 Ψ = (χ₁, χ₂)（χ はスピン × 等スピンの 2×2 行列）に、同じ回転 V(θ, φ)（`gV`）をスピンと等スピンの両方にかける：
      (UΨ)(η, ρ, θ, φ) = J(Vχ₁Vᵀ, Vχ₂Vᵀ)、 J は定数の行列（γ 行列の表示の取り替え）。
  このとき、どの W(ρ) でも D_球面(UΨ) = U(D_直交Ψ)（`dirac_corr`）。D_球面 のゲージ場は A′ = A′_θdθ + A′_φdφ（`Bt`・`Bp`）で、
  W = 0 では XV.22 の二重項のゲージ場 iT₃cos θ dφ（`aD`）。
  スピンの枠の回転 ∂V は、球面のスピン接続 (cot θ)/(2ℓ) と、直交座標の枠の接続の −1/ℓ にちょうど分かれる（`spin_rot`）。
-/
import CFT.Quantum.NeckHedgehogGauge

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix CFT.FrameDirac CFT.LorentzDirac
open CFT.S3Op (sgn)

/-- 2×2 の複素行列（定義） -/
abbrev M2c := Matrix (Fin 2) (Fin 2) ℂ

/-! ### 1. 表示の取り替え J と γ 行列 -/

/-- J(N₁, N₂)（定義）：等スピン k、AdS₂ のスピン i、球面のスピン s の成分 -/
noncomputable def J (N : M2c × M2c) : Fin 2 → V4 := fun k =>
  ![![N.1 1 k - Complex.I * N.2 1 k, Complex.I * N.1 0 k - N.2 0 k], ![-(N.1 1 k) - Complex.I * N.2 1 k, Complex.I * N.1 0 k + N.2 0 k]]

theorem J_add (M N : M2c × M2c) : J (M + N) = J M + J N := by
  funext k i s
  fin_cases i <;> fin_cases s <;> simp [J] <;> ring

theorem J_smul (c : ℝ) (N : M2c × M2c) : J (c • N) = c • J N := by
  funext k i s
  fin_cases i <;> fin_cases s <;> simp [J, Complex.real_smul] <;> ring

/-- 定理（中）：J は二つの表示の γ 行列をつなぐ（V で回した後の x̂·σ、θ̂·σ、φ̂·σ は −σ₃、−σ₁、σ₂） -/
theorem gD_J (N : M2c × M2c) : gD 0 (J N) = J (N.2, -N.1) ∧ gD 1 (J N) = J (-s3 * N.2, -s3 * N.1) ∧
    gD 2 (J N) = J (-s1 * N.2, -s1 * N.1) ∧ gD 3 (J N) = J (s2 * N.2, s2 * N.1) := by
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have p2 : ∀ w : Fin 2 → ℂ, CFT.FrameDirac.pauliL 2 w = ![w 0, -w 1] := pauli_2
  have q0 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 0 w = ![w 1, w 0] := CFT.MonopoleDirac.gam_0
  have q1 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 1 w = ![-Complex.I * w 1, Complex.I * w 0] := CFT.MonopoleDirac.gam_1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k i s <;> fin_cases i <;> fin_cases s <;>
    simp [gD, gN4, g0, g1, gS, J, p2, q0, q1, s1, s2, s3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- 補題（中）：J(M) = 0 なら M = 0 -/
theorem J_inj {N : M2c × M2c} (h : J N = 0) : N = 0 := by
  have e : ∀ k i s, J N k i s = 0 := fun k i s => by rw [h]; rfl
  have I0 := Complex.I_ne_zero
  have a1 : ∀ k, N.1 1 k = 0 := fun k => by
    have h1 : N.1 1 k - Complex.I * N.2 1 k = 0 := e k 0 0
    have h2 : -(N.1 1 k) - Complex.I * N.2 1 k = 0 := e k 1 0
    linear_combination (h1 - h2) / 2
  have a2 : ∀ k, N.2 1 k = 0 := fun k => by
    have h1 : N.1 1 k - Complex.I * N.2 1 k = 0 := e k 0 0
    rw [a1, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left I0
  have b2 : ∀ k, N.2 0 k = 0 := fun k => by
    have h1 : Complex.I * N.1 0 k - N.2 0 k = 0 := e k 0 1
    have h2 : Complex.I * N.1 0 k + N.2 0 k = 0 := e k 1 1
    linear_combination (h2 - h1) / 2
  have b1 : ∀ k, N.1 0 k = 0 := fun k => by
    have h1 : Complex.I * N.1 0 k - N.2 0 k = 0 := e k 0 1
    rw [b2, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left I0
  refine Prod.ext ?_ ?_
  · ext i k
    fin_cases i
    · exact b1 k
    · exact a1 k
  · ext i k
    fin_cases i
    · exact b2 k
    · exact a2 k

/-! ### 2. 回転 V とスピン接続 -/

theorem add2 (a b c d a' b' c' d' : ℂ) : !![a, b; c, d] + !![a', b'; c', d'] = !![a + a', b + b'; c + c', d + d'] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem neg2 (a b c d : ℂ) : -!![a, b; c, d] = !![-a, -b; -c, -d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem xs2 (x y z : ℝ) : xs x y z = !![(z : ℂ), (x : ℂ) - Complex.I * y; (x : ℂ) + Complex.I * y, -(z : ℂ)] := by
  unfold xs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s1, s2, s3] <;> ring

theorem add2 (a b c d a' b' c' d' : ℂ) : !![a, b; c, d] + !![a', b'; c', d'] = !![a + a', b + b'; c + c', d + d'] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem neg2 (a b c d : ℂ) : -!![a, b; c, d] = !![-a, -b; -c, -d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem xs2 (x y z : ℝ) : xs x y z = !![(z : ℂ), (x : ℂ) - Complex.I * y; (x : ℂ) + Complex.I * y, -(z : ℂ)] := by
  unfold xs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s1, s2, s3] <;> ring

/-- 計算（重）：V は (x̂·σ, θ̂·σ, φ̂·σ) を (−σ₃, −σ₁, σ₂) に回す。スピンの枠の回転は −σ₁(sin θ ∂_θV + ½cos θ V) + σ₂∂_φV = sin θ σ₃V -/
theorem spin_rot (θ φ : ℝ) :
    -s3 * gV θ φ = gV θ φ * xs (sin θ * cos φ) (sin θ * sin φ) (cos θ) ∧
    -s1 * gV θ φ = gV θ φ * xs (cos θ * cos φ) (cos θ * sin φ) (-sin θ) ∧
    s2 * gV θ φ = gV θ φ * xs (-sin φ) (cos φ) 0 ∧
    -s1 * (((sin θ : ℝ) : ℂ) • gVt θ φ + (((cos θ : ℝ) : ℂ) / 2) • gV θ φ) + s2 * gVp θ φ = ((sin θ : ℝ) : ℂ) • (s3 * gV θ φ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := half_facts θ φ
  have I2 := Complex.I_sq
  have cp : ((cos φ : ℝ) : ℂ) = (hE φ ^ 2 + hF φ ^ 2) / 2 := by rw [h5, h6]; ring
  have sp : ((sin φ : ℝ) : ℂ) = -Complex.I * (hE φ ^ 2 - hF φ ^ 2) / 2 := by
    rw [h5, h6]
    linear_combination -((sin φ : ℝ) : ℂ) * I2
  refine ⟨(gV_rotates θ φ).symm, ?_, ?_, ?_⟩
  · rw [xs2, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, h3, h4, cp, sp]
    unfold gV s1
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    generalize Complex.I = I at *
    simp only [neg2, Matrix.mul_fin_two]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (C*f*(C - S)*(C + S)*(e - f)*(e + f)/2) * I2 + (C*e*(e*f - 2)) * h1 + (-C*e*(2*C^2 - 1)) * h2
    · linear_combination (S*e*(C - S)*(C + S)*(e - f)*(e + f)/2) * I2 + (-S*e*f^2) * h1 + (S*f*(2*C^2 - 1)) * h2
    · linear_combination (-S*f*(C - S)*(C + S)*(e - f)*(e + f)/2) * I2 + (-S*e^2*f) * h1 + (S*e*(2*C^2 - 1)) * h2
    · linear_combination (C*e*(C - S)*(C + S)*(e - f)*(e + f)/2) * I2 + (-C*f*(e*f - 2)) * h1 + (C*f*(2*C^2 - 1)) * h2
  · rw [xs2, Complex.ofReal_neg, Complex.ofReal_zero, cp, sp]
    unfold gV s2
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    generalize Complex.I = I at *
    simp only [neg2, Matrix.mul_fin_two]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (0) * I2 + (0) * h1 + (-C*I*e) * h2
    · linear_combination (0) * I2 + (0) * h1 + (-I*S*f) * h2
    · linear_combination (0) * I2 + (0) * h1 + (I*S*e) * h2
    · linear_combination (0) * I2 + (0) * h1 + (-C*I*f) * h2
  · rw [h3, h4]
    unfold gV gVt gVp s1 s2 s3
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    generalize Complex.I = I at *
    simp only [neg2, smul2, add2, Matrix.mul_fin_two]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (C*e/2) * I2 + (C*e/2) * h1 + (0) * h2
    · linear_combination (-S*f/2) * I2 + (-S*f/2) * h1 + (0) * h2
    · linear_combination (-S*e/2) * I2 + (-S*e/2) * h1 + (0) * h2
    · linear_combination (-C*f/2) * I2 + (-C*f/2) * h1 + (0) * h2

/-! ### 3. 場の変換 U -/

/-- 回転 VMVᵀ（定義）：V をスピン（左）と等スピン（右）の両方にかける -/
noncomputable def rt (V : M2c) (M : V2) : M2c := V * (M : M2c) * Vᵀ

/-- 場の変換 (UΨ) = J(Vχ₁Vᵀ, Vχ₂Vᵀ)（定義） -/
noncomputable def Ut (θ φ : ℝ) (w : V2 × V2) : Fin 2 → V4 := J (rt (gV θ φ) w.1, rt (gV θ φ) w.2)

theorem rt_add (V : M2c) (M N : V2) : rt V (M + N) = rt V M + rt V N := by
  show V * ((M : M2c) + (N : M2c)) * Vᵀ = _
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

theorem rt_smul (V : M2c) (c : ℝ) (M : V2) : rt V (c • M) = c • rt V M := by
  show V * (c • (M : M2c)) * Vᵀ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem rt_neg (V : M2c) (M : V2) : rt V (-M) = -rt V M := by
  have := rt_smul V (-1) M
  rwa [neg_one_smul, neg_one_smul] at this

theorem Ut_add (θ φ : ℝ) (v w : V2 × V2) : Ut θ φ (v + w) = Ut θ φ v + Ut θ φ w := by
  unfold Ut
  rw [← J_add]
  exact congrArg J (Prod.ext (rt_add _ _ _) (rt_add _ _ _))

theorem Ut_smul (θ φ : ℝ) (c : ℝ) (w : V2 × V2) : Ut θ φ (c • w) = c • Ut θ φ w := by
  unfold Ut
  rw [← J_smul]
  exact congrArg J (Prod.ext (rt_smul _ _ _) (rt_smul _ _ _))

/-- 定理（中）：U は一対一 -/
theorem Ut_inj {θ φ : ℝ} {w : V2 × V2} (h : Ut θ φ w = 0) : w = 0 := by
  have h0 := J_inj h
  have h1 : rt (gV θ φ) w.1 = 0 := congrArg Prod.fst h0
  have h2 : rt (gV θ φ) w.2 = 0 := congrArg Prod.snd h0
  obtain ⟨u1, u2, -⟩ := gV_su2 θ φ
  have t1 : (gV θ φ)ᵀ * ((gV θ φ)ᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, u2, Matrix.transpose_one]
  have key : ∀ M : V2, rt (gV θ φ) M = 0 → M = 0 := fun M hM => by
    have e : (gV θ φ)ᴴ * rt (gV θ φ) M * ((gV θ φ)ᴴ)ᵀ = (M : M2c) := by
      unfold rt
      calc (gV θ φ)ᴴ * (gV θ φ * (M : M2c) * (gV θ φ)ᵀ) * ((gV θ φ)ᴴ)ᵀ
          = ((gV θ φ)ᴴ * gV θ φ) * (M : M2c) * ((gV θ φ)ᵀ * ((gV θ φ)ᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (M : M2c) := by rw [u2, t1, Matrix.one_mul, Matrix.mul_one]
    rw [hM, Matrix.mul_zero, Matrix.zero_mul] at e
    exact e.symm
  exact Prod.ext (key _ h1) (key _ h2)

/-! ### 4. 微分 -/

/-- 補題（中）：V(t)M(t)V(t)ᵀ の微分 -/
theorem rt_deriv {V : ℝ → M2c} {V' : M2c} {M : ℝ → V2} {M' : V2} {t : ℝ} (hV : ∀ i j, HasDerivAt (fun t => V t i j) (V' i j) t)
    (hM : HasDerivAt M M' t) (i k : Fin 2) : HasDerivAt (fun t => rt (V t) (M t) i k)
      ((V' * (M t : M2c) * (V t)ᵀ + V t * (M' : M2c) * (V t)ᵀ + V t * (M t : M2c) * V'ᵀ : M2c) i k) t := by
  have hm : ∀ j l, HasDerivAt (fun t => M t j l) (M' j l) t := fun j l => hasDerivAt_pi.1 (hasDerivAt_pi.1 hM j) l
  have e : ∀ A B D : M2c, (A * B * Dᵀ) i k = (A i 0 * B 0 0 + A i 1 * B 1 0) * D k 0 + (A i 0 * B 0 1 + A i 1 * B 1 1) * D k 1 := fun A B D => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have h := ((((hV i 0).mul (hm 0 0)).add ((hV i 1).mul (hm 1 0))).mul (hV k 0)).add ((((hV i 0).mul (hm 0 1)).add ((hV i 1).mul (hm 1 1))).mul (hV k 1))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => e (V t) (M t) (V t))).congr_deriv ?_
  rw [Matrix.add_apply, Matrix.add_apply, e, e, e]
  ring

/-- 補題（中）：J の中の微分 -/
theorem J_deriv {N1 N2 : ℝ → M2c} {D1 D2 : M2c} {t : ℝ} (h1 : ∀ i k, HasDerivAt (fun t => N1 t i k) (D1 i k) t)
    (h2 : ∀ i k, HasDerivAt (fun t => N2 t i k) (D2 i k) t) : HasDerivAt (fun t => J (N1 t, N2 t)) (J (D1, D2)) t := by
  refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun s => ?_
  fin_cases i <;> fin_cases s
  · exact (h1 1 k).sub ((h2 1 k).const_mul Complex.I)
  · exact ((h1 0 k).const_mul Complex.I).sub (h2 0 k)
  · exact (h1 1 k).neg.sub ((h2 1 k).const_mul Complex.I)
  · exact ((h1 0 k).const_mul Complex.I).add (h2 0 k)

/-- 曲線に沿った UΨ の微分の値（定義）：V の変化 V′ と、Ψ の変化 w′ -/
noncomputable def dU (V V' : M2c) (w w' : V2 × V2) : Fin 2 → V4 :=
  J (V' * (w.1 : M2c) * Vᵀ + V * (w'.1 : M2c) * Vᵀ + V * (w.1 : M2c) * V'ᵀ, V' * (w.2 : M2c) * Vᵀ + V * (w'.2 : M2c) * Vᵀ + V * (w.2 : M2c) * V'ᵀ)

theorem U_curve {V : ℝ → M2c} {V' : M2c} {w : ℝ → V2 × V2} {w' : V2 × V2} {t : ℝ} (hV : ∀ i j, HasDerivAt (fun t => V t i j) (V' i j) t)
    (hw : HasDerivAt w w' t) : HasDerivAt (fun t => J (rt (V t) (w t).1, rt (V t) (w t).2)) (dU (V t) V' (w t) w') t := by
  have h1 : HasDerivAt (fun t => (w t).1) w'.1 t := (ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt.comp_hasDerivAt t hw
  have h2 : HasDerivAt (fun t => (w t).2) w'.2 t := (ContinuousLinearMap.snd ℝ V2 V2).hasFDerivAt.comp_hasDerivAt t hw
  exact J_deriv (rt_deriv hV h1) (rt_deriv hV h2)

/-- 座標の写像 (η, ρ, θ, φ) ↦ (η, x = S(ρ)·(sin θ cos φ, sin θ sin φ, cos θ))（定義） -/
noncomputable def Xi (S : ℝ → ℝ) (y : X4) : ℝ × (Fin 3 → ℝ) := (y.1.1, Xs (S y.1.2) y.2.1 y.2.2)

theorem Xi_diff {S : ℝ → ℝ} {y : X4} (hS : DifferentiableAt ℝ S y.1.2) : DifferentiableAt ℝ (Xi S) y := by
  have f0 : DifferentiableAt ℝ (fun y : X4 => y.1.1) y := differentiableAt_fst.fst
  have f1 : DifferentiableAt ℝ (fun y : X4 => S y.1.2) y := hS.comp y (differentiableAt_fst.snd : DifferentiableAt ℝ (fun y : X4 => y.1.2) y)
  have f2 : DifferentiableAt ℝ (fun y : X4 => y.2.1) y := differentiableAt_snd.fst
  have f3 : DifferentiableAt ℝ (fun y : X4 => y.2.2) y := differentiableAt_snd.snd
  refine f0.prod (differentiableAt_pi.2 fun i => ?_)
  fin_cases i
  · exact f1.mul (f2.sin.mul f3.cos)
  · exact f1.mul (f2.sin.mul f3.sin)
  · exact f1.mul f2.cos

/-- UΨ（定義） -/
noncomputable def UF (S : ℝ → ℝ) (Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2) (y : X4) : Fin 2 → V4 := Ut y.2.1 y.2.2 (Ψ (Xi S y))

theorem gV_diff (y : X4) (i j : Fin 2) : DifferentiableAt ℝ (fun y : X4 => gV y.2.1 y.2.2 i j) y := by
  have f2 : DifferentiableAt ℝ (fun y : X4 => y.2.1) y := differentiableAt_snd.fst
  have f3 : DifferentiableAt ℝ (fun y : X4 => y.2.2) y := differentiableAt_snd.snd
  have a1 : DifferentiableAt ℝ (fun y : X4 => hS y.2.1) y := (half_deriv y.2.1 y.2.2).1.differentiableAt.comp y f2
  have a2 : DifferentiableAt ℝ (fun y : X4 => hC y.2.1) y := (half_deriv y.2.1 y.2.2).2.1.differentiableAt.comp y f2
  have a3 : DifferentiableAt ℝ (fun y : X4 => hE y.2.2) y := (half_deriv y.2.1 y.2.2).2.2.1.differentiableAt.comp y f3
  have a4 : DifferentiableAt ℝ (fun y : X4 => hF y.2.2) y := (half_deriv y.2.1 y.2.2).2.2.2.differentiableAt.comp y f3
  fin_cases i <;> fin_cases j
  · exact (a1.mul a3).neg
  · exact a2.mul a4
  · exact (a2.mul a3).neg
  · exact (a1.mul a4).neg

theorem UF_diff {S : ℝ → ℝ} {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2} {y : X4} (hS : DifferentiableAt ℝ S y.1.2) (hΨ : DifferentiableAt ℝ Ψ (Xi S y)) :
    DifferentiableAt ℝ (UF S Ψ) y := by
  have hQ : DifferentiableAt ℝ (fun y => Ψ (Xi S y)) y := hΨ.comp y (Xi_diff hS)
  have q1 : ∀ j l, DifferentiableAt ℝ (fun y => (Ψ (Xi S y)).1 j l) y := fun j l => differentiableAt_pi.1 (differentiableAt_pi.1 hQ.fst j) l
  have q2 : ∀ j l, DifferentiableAt ℝ (fun y => (Ψ (Xi S y)).2 j l) y := fun j l => differentiableAt_pi.1 (differentiableAt_pi.1 hQ.snd j) l
  have e : ∀ (A : M2c) (B : V2) (i k : Fin 2), rt A B i k = (A i 0 * B 0 0 + A i 1 * B 1 0) * A k 0 + (A i 0 * B 0 1 + A i 1 * B 1 1) * A k 1 := fun A B i k => by
    unfold rt
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have r : ∀ {Q : X4 → V2}, (∀ j l, DifferentiableAt ℝ (fun y => Q y j l) y) → ∀ i k, DifferentiableAt ℝ (fun y : X4 => rt (gV y.2.1 y.2.2) (Q y) i k) y :=
    fun {Q} hq i k => ((((((gV_diff y i 0).mul (hq 0 0)).add ((gV_diff y i 1).mul (hq 1 0))).mul (gV_diff y k 0)).add
      ((((gV_diff y i 0).mul (hq 0 1)).add ((gV_diff y i 1).mul (hq 1 1))).mul (gV_diff y k 1)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => e _ _ i k)
  have r1 := r q1
  have r2 := r q2
  refine differentiableAt_pi.2 fun k => differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun s => ?_
  fin_cases i <;> fin_cases s
  · exact (r1 1 k).sub ((r2 1 k).const_mul Complex.I)
  · exact ((r1 0 k).const_mul Complex.I).sub (r2 0 k)
  · exact (r1 1 k).neg.sub ((r2 1 k).const_mul Complex.I)
  · exact ((r1 0 k).const_mul Complex.I).add (r2 0 k)

/-- 定理（重）：UΨ の偏微分。∂_ηΨ、∂_xΨ と V の微分で書ける -/
theorem UF_partials {S : ℝ → ℝ} {S1 : ℝ} {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2} {η ρ θ φ : ℝ} (hS : HasDerivAt S S1 ρ)
    (hΨ : DifferentiableAt ℝ Ψ (η, Xs (S ρ) θ φ)) :
    fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (bv 0) = Ut θ φ (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (1, 0)) ∧
    fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (bv 1) = Ut θ φ (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, S1 • Xss θ φ)) ∧
    fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (bv 2)
      = dU (gV θ φ) (gVt θ φ) (Ψ (η, Xs (S ρ) θ φ)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xst (S ρ) θ φ)) ∧
    fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (bv 3)
      = dU (gV θ φ) (gVp θ φ) (Ψ (η, Xs (S ρ) θ φ)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xsp (S ρ) θ φ)) := by
  have hd := (UF_diff (S := S) (Ψ := Ψ) (y := ((η, ρ), (θ, φ))) hS.differentiableAt hΨ).hasFDerivAt
  have z : ∀ (M : M2c) (w w' : V2 × V2), dU M 0 w w' = J (rt M w'.1, rt M w'.2) := fun M w w' => by
    unfold dU rt
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero, zero_add, add_zero]
  have cV : ∀ t : ℝ, ∀ i j, HasDerivAt (fun _ : ℝ => gV θ φ i j) ((0 : M2c) i j) t := fun t i j => hasDerivAt_const t _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c : HasDerivAt (fun t : ℝ => (((t, ρ), (θ, φ)) : X4)) (bv 0) η :=
      ((hasDerivAt_id' η).prod (hasDerivAt_const η ρ)).prod (hasDerivAt_const η (θ, φ))
    have x : HasDerivAt (fun t : ℝ => Ψ (t, Xs (S ρ) θ φ)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (1, 0)) η :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, Xs (S ρ) θ φ) : ℝ × (Fin 3 → ℝ))) η hΨ.hasFDerivAt
        ((hasDerivAt_id' η).prod (hasDerivAt_const η _))
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (((t, ρ), (θ, φ)) : X4)) η hd c
    exact (h1.unique (U_curve (cV η) x)).trans (z _ _ _)
  · have c : HasDerivAt (fun t : ℝ => (((η, t), (θ, φ)) : X4)) (bv 1) ρ :=
      ((hasDerivAt_const ρ η).prod (hasDerivAt_id' ρ)).prod (hasDerivAt_const ρ (θ, φ))
    have p : HasDerivAt (fun t : ℝ => Xs (S t) θ φ) (S1 • Xss θ φ) ρ := hasDerivAt_pi.2 fun a => by
      have h := ((Xs_deriv (S ρ) θ φ a).1).comp ρ hS
      exact h.congr_deriv (mul_comm _ _)
    have x : HasDerivAt (fun t : ℝ => Ψ (η, Xs (S t) θ φ)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, S1 • Xss θ φ)) ρ :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((η, Xs (S t) θ φ) : ℝ × (Fin 3 → ℝ))) ρ hΨ.hasFDerivAt ((hasDerivAt_const ρ η).prod p)
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (((η, t), (θ, φ)) : X4)) ρ hd c
    exact (h1.unique (U_curve (cV ρ) x)).trans (z _ _ _)
  · have c : HasDerivAt (fun t : ℝ => (((η, ρ), (t, φ)) : X4)) (bv 2) θ :=
      (hasDerivAt_const θ (η, ρ)).prod ((hasDerivAt_id' θ).prod (hasDerivAt_const θ φ))
    have p : HasDerivAt (fun t : ℝ => Xs (S ρ) t φ) (Xst (S ρ) θ φ) θ := hasDerivAt_pi.2 fun a => (Xs_deriv (S ρ) θ φ a).2.1
    have x : HasDerivAt (fun t : ℝ => Ψ (η, Xs (S ρ) t φ)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xst (S ρ) θ φ)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((η, Xs (S ρ) t φ) : ℝ × (Fin 3 → ℝ))) θ hΨ.hasFDerivAt ((hasDerivAt_const θ η).prod p)
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (((η, ρ), (t, φ)) : X4)) θ hd c
    exact h1.unique (U_curve (V := fun t => gV t φ) (fun i j => (gV_deriv θ φ i j).1) x)
  · have c : HasDerivAt (fun t : ℝ => (((η, ρ), (θ, t)) : X4)) (bv 3) φ :=
      (hasDerivAt_const φ (η, ρ)).prod ((hasDerivAt_const φ θ).prod (hasDerivAt_id' φ))
    have p : HasDerivAt (fun t : ℝ => Xs (S ρ) θ t) (Xsp (S ρ) θ φ) φ := hasDerivAt_pi.2 fun a => (Xs_deriv (S ρ) θ φ a).2.2
    have x : HasDerivAt (fun t : ℝ => Ψ (η, Xs (S ρ) θ t)) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xsp (S ρ) θ φ)) φ :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((η, Xs (S ρ) θ t) : ℝ × (Fin 3 → ℝ))) φ hΨ.hasFDerivAt ((hasDerivAt_const φ η).prod p)
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (((η, ρ), (θ, t)) : X4)) φ hd c
    exact h1.unique (U_curve (V := fun t => gV θ t) (fun i j => (gV_deriv θ φ i j).2) x)

end CFT.NeckDirac
