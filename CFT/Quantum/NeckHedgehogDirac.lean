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
    linear_combination ((sin φ : ℝ) : ℂ) * I2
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

/-- 場の成分を 2×2 行列とみる（定義） -/
@[reducible] def tm (M : V2) : M2c := M

/-- 回転 VMVᵀ（定義）：V をスピン（左）と等スピン（右）の両方にかける -/
noncomputable def rt (V : M2c) (M : V2) : M2c := V * tm M * Vᵀ

/-- 場の変換 (UΨ) = J(Vχ₁Vᵀ, Vχ₂Vᵀ)（定義） -/
noncomputable def Ut (θ φ : ℝ) (w : V2 × V2) : Fin 2 → V4 := J (rt (gV θ φ) w.1, rt (gV θ φ) w.2)

theorem rt_add (V : M2c) (M N : V2) : rt V (M + N) = rt V M + rt V N := by
  show V * (tm M + tm N) * Vᵀ = _
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

theorem rt_smul (V : M2c) (c : ℝ) (M : V2) : rt V (c • M) = c • rt V M := by
  show V * (c • tm M) * Vᵀ = _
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
    have e : (gV θ φ)ᴴ * rt (gV θ φ) M * ((gV θ φ)ᴴ)ᵀ = tm M := by
      unfold rt
      calc (gV θ φ)ᴴ * (gV θ φ * tm M * (gV θ φ)ᵀ) * ((gV θ φ)ᴴ)ᵀ
          = ((gV θ φ)ᴴ * gV θ φ) * tm M * ((gV θ φ)ᵀ * ((gV θ φ)ᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = tm M := by rw [u2, t1, Matrix.one_mul, Matrix.mul_one]
    rw [hM, Matrix.mul_zero, Matrix.zero_mul] at e
    exact e.symm
  exact Prod.ext (key _ h1) (key _ h2)

/-! ### 4. 微分 -/

/-- 補題（中）：V(t)M(t)V(t)ᵀ の微分 -/
theorem rt_deriv {V : ℝ → M2c} {V' : M2c} {M : ℝ → V2} {M' : V2} {t : ℝ} (hV : ∀ i j, HasDerivAt (fun t => V t i j) (V' i j) t)
    (hM : HasDerivAt M M' t) (i k : Fin 2) : HasDerivAt (fun t => rt (V t) (M t) i k)
      ((V' * tm (M t) * (V t)ᵀ + V t * tm M' * (V t)ᵀ + V t * tm (M t) * V'ᵀ : M2c) i k) t := by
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
  J (V' * tm w.1 * Vᵀ + V * tm w'.1 * Vᵀ + V * tm w.1 * V'ᵀ, V' * tm w.2 * Vᵀ + V * tm w'.2 * Vᵀ + V * tm w.2 * V'ᵀ)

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
  have a1 : DifferentiableAt ℝ (fun y : X4 => hS y.2.1) y := DifferentiableAt.comp (g := hS) (f := fun y : X4 => y.2.1) y (half_deriv y.2.1 y.2.2).1.differentiableAt f2
  have a2 : DifferentiableAt ℝ (fun y : X4 => hC y.2.1) y := DifferentiableAt.comp (g := hC) (f := fun y : X4 => y.2.1) y (half_deriv y.2.1 y.2.2).2.1.differentiableAt f2
  have a3 : DifferentiableAt ℝ (fun y : X4 => hE y.2.2) y := DifferentiableAt.comp (g := hE) (f := fun y : X4 => y.2.2) y (half_deriv y.2.1 y.2.2).2.2.1.differentiableAt f3
  have a4 : DifferentiableAt ℝ (fun y : X4 => hF y.2.2) y := DifferentiableAt.comp (g := hF) (f := fun y : X4 => y.2.2) y (half_deriv y.2.1 y.2.2).2.2.2.differentiableAt f3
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

/-! ### 5. 直交座標の枠の Dirac 作用素の具体形 -/

/-- 補題（重）：断面の上の D_A の具体形（χ の微分可能性は使わない） -/
theorem DA_apply {r P W : ℝ → ℝ} {χ : (Fin 3 → ℝ) → V2} {x : Fin 3 → ℝ} {r1 : ℝ} (hs : 0 < nr x)
    (hr0 : r (P (nr x)) ≠ 0) (hP : HasDerivAt P (r (P (nr x)) / nr x) (nr x)) (hr : HasDerivAt r r1 (P (nr x))) :
    DA r P W χ x = (cf r P x)⁻¹ • (∑ a, gL a (fderiv ℝ χ x (Pi.single a 1)) + ∑ a, gL a (isoR (hedge (W (P (nr x))) x a) (χ x)))
      - ((1 - r1) / r (P (nr x))) • ∑ a, (x a / nr x) • gL a (χ x) := by
  have hF0 : cf r P x ≠ 0 := div_ne_zero hr0 hs.ne'
  have q : HasDerivAt (fun s : ℝ => s * (r (P s))⁻¹) ((1 - r1) / r (P (nr x))) (nr x) := by
    have k := (hasDerivAt_id' (nr x)).mul ((hr.comp (nr x) hP).inv hr0)
    refine k.congr_deriv ?_
    have hs0 := hs.ne'
    show 1 * (r (P (nr x)))⁻¹ + nr x * (-(r1 * (r (P (nr x)) / nr x)) / r (P (nr x)) ^ 2) = (1 - r1) / r (P (nr x))
    field_simp
    ring1
  have eF : (fun y => (cf r P y)⁻¹) = fun y => (fun s : ℝ => s * (r (P s))⁻¹) (id (nr y)) := by
    funext y
    show (r (P (nr y)) / nr y)⁻¹ = nr y * (r (P (nr y)))⁻¹
    rw [inv_div, div_eq_mul_inv]
  obtain ⟨dF, pF⟩ := radial_partial (h := fun s : ℝ => s * (r (P s))⁻¹) (P := id) (x := x) hs (hasDerivAt_id (nr x)) q
  rw [← eF] at dF pF
  have k := dirac_rescale (e := fun (c : Fin 3) (_ : Fin 3 → ℝ) => (Pi.single c 1 : Fin 3 → ℝ))
    (θ := fun (c : Fin 3) (_ : Fin 3 → ℝ) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c)
    (γ := gL) (Ω := cf r P) (x := x) gL_clifford (fun k a => by
      show (Pi.single a (1 : ℝ) : Fin 3 → ℝ) k = dl k a
      rw [Pi.single_apply]
      rfl) (fun a => differentiableAt_const _) dF hF0 χ
  have k' : dirac (fr (cf r P)) (cofr (cf r P)) gL χ x = _ := k
  have t2 : ∑ k, fderiv ℝ (fun y => (cf r P y)⁻¹) x (Pi.single k 1) • gL k (χ x)
      = ((1 - r1) / r (P (nr x))) • ∑ a, (x a / nr x) • gL a (χ x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pF a, one_smul, smul_eq_mul, MulAction.mul_smul, smul_comm]
  have t3 : ∑ a, gL a ((cf r P x)⁻¹ • isoR (hedge (W (P (nr x))) x a) (χ x))
      = (cf r P x)⁻¹ • ∑ a, gL a (isoR (hedge (W (P (nr x))) x a) (χ x)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have c : (((Fintype.card (Fin 3) : ℕ) : ℝ) - 1) / 2 = 1 := by
    rw [Fintype.card_fin]
    norm_num
  unfold DA
  rw [k', dirac_flat, t2, t3, c, one_smul, smul_add]
  abel

/-- 補題（軽）：ldirac は点の近くの場だけで決まる -/
theorem ldirac_congr {ι X V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : ι → ℝ} {e : ι → X → X} {θ : ι → X → X →L[ℝ] ℝ} {γ : ι → V →ₗ[ℝ] V} {A : X → X →ₗ[ℝ] V →ₗ[ℝ] V} {ψ ψ' : X → V} {x : X}
    (h : ψ =ᶠ[nhds x] ψ') : ldirac s e θ γ A ψ x = ldirac s e θ γ A ψ' x := by
  unfold ldirac
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- 直交座標の枠 Ω⁻¹(∂_η, F⁻¹∂_a) とその双対（定義）：Ω = a(P(|x|))、F = r/|x|、r = ℓ/a -/
noncomputable def dcE (a P : ℝ → ℝ) (l : ℝ) (i : Fin 4) (y : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) :=
  (a (P (nr y.2)))⁻¹ • stE (cf (fun t => l / a t) P) i y
noncomputable def dcT (a P : ℝ → ℝ) (l : ℝ) (i : Fin 4) (y : ℝ × (Fin 3 → ℝ)) : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  a (P (nr y.2)) • stT (cf (fun t => l / a t) P) i y

/-- 直交座標の側の一つの成分（定義）：(s/ℓ)Σσ_a(∂_aχ + χA_aᵀ) + κΣx̂_aσ_aχ、κ = a′/(2a²) − 1/ℓ -/
noncomputable def cC (w l κ : ℝ) (x : Fin 3 → ℝ) (d : Fin 3 → V2) (χ : V2) : V2 :=
  (nr x / l) • ∑ a, gL a (d a + isoR (hedge w x a) χ) + κ • ∑ a, (x a / nr x) • gL a χ

/-- 定理（重）：直交座標の枠の Dirac 作用素の具体形 -/
theorem cart_dirac {a P W : ℝ → ℝ} {a1 l : ℝ} {η : ℝ} {x : Fin 3 → ℝ} {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2} (hl : 0 < l) (hs : 0 < nr x)
    (ha : HasDerivAt a a1 (P (nr x))) (h0 : 0 < a (P (nr x))) (hP : HasDerivAt P (l / a (P (nr x)) / nr x) (nr x))
    (hΨ : DifferentiableAt ℝ Ψ (η, x)) :
    ldirac sgn (dcE a P l) (dcT a P l) gamW (hedA P W) Ψ (η, x)
      = ((a (P (nr x)))⁻¹ • (fderiv ℝ Ψ (η, x) (1, 0)).2 + cC (W (P (nr x))) l (a1 / a (P (nr x)) ^ 2 / 2 - 1 / l) x
            (fun b => (fderiv ℝ Ψ (η, x) (0, Pi.single b 1)).2) (Ψ (η, x)).2,
          -((a (P (nr x)))⁻¹ • (fderiv ℝ Ψ (η, x) (1, 0)).1) + cC (W (P (nr x))) l (a1 / a (P (nr x)) ^ 2 / 2 - 1 / l) x
            (fun b => (fderiv ℝ Ψ (η, x) (0, Pi.single b 1)).1) (Ψ (η, x)).1) := by
  set A := a (P (nr x)) with hA
  set s := nr x with hsd
  set r : ℝ → ℝ := fun t => l / a t with hrd
  have A0 := h0.ne'
  have s0 := hs.ne'
  have l0 := hl.ne'
  have hr0 : r (P s) ≠ 0 := div_ne_zero l0 A0
  have hr : HasDerivAt r (-(l * a1) / A ^ 2) (P s) := ((hasDerivAt_const (P s) l).div ha A0).congr_deriv (by ring)
  have hF : cf r P x ≠ 0 := div_ne_zero hr0 s0
  have hd := cf_diff hs hP hr
  -- Ω とその微分
  let Ω : ℝ × (Fin 3 → ℝ) → ℝ := fun y => a (P (nr y.2))
  obtain ⟨o1, o2⟩ := radial_partial (h := a) (P := P) (x := x) hs hP ha
  have oD : HasFDerivAt Ω ((fderiv ℝ (fun y => a (P (nr y))) x).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))) (η, x) :=
    HasFDerivAt.comp (η, x) (g := fun y => a (P (nr y))) (f := Prod.snd) o1.hasFDerivAt hasFDerivAt_snd
  have ΩA : Ω (η, x) = A := rfl
  have pD := oD.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by rw [ΩA]; exact A0))
  let χ : ℝ × (Fin 3 → ℝ) → V2 × V2 := fun y => Ω y ^ (3 / 2 : ℝ) • Ψ y
  have χD : HasFDerivAt χ _ (η, x) := pD.smul hΨ.hasFDerivAt
  have χv : ∀ v, fderiv ℝ χ (η, x) v = A ^ (3 / 2 : ℝ) • fderiv ℝ Ψ (η, x) v
      + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * fderiv ℝ (fun y => a (P (nr y))) x v.2) • Ψ (η, x) := fun v => by
    rw [χD.fderiv]
    rfl
  have χt : fderiv ℝ χ (η, x) (1, 0) = A ^ (3 / 2 : ℝ) • fderiv ℝ Ψ (η, x) (1, 0) := by
    rw [χv]
    show _ + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * fderiv ℝ (fun y => a (P (nr y))) x 0) • Ψ (η, x) = _
    rw [map_zero, mul_zero, zero_smul, add_zero]
  have χa : ∀ b : Fin 3, fderiv ℝ χ (η, x) (0, Pi.single b 1) = A ^ (3 / 2 : ℝ) • fderiv ℝ Ψ (η, x) (0, Pi.single b 1)
      + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (l / A / s * a1)) • (x b / s) • Ψ (η, x) := fun b => by
    rw [χv]
    show _ + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * fderiv ℝ (fun y => a (P (nr y))) x (Pi.single b 1)) • Ψ (η, x) = _
    rw [o2 b]
    refine congrArg _ (Eq.trans (congrArg (fun t : ℝ => t • Ψ (η, x)) ?_) (MulAction.mul_smul _ _ _))
    show 3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (x b / s * (l / A / s * a1)) = _
    ring
  have χ0 : χ (η, x) = A ^ (3 / 2 : ℝ) • Ψ (η, x) := rfl
  -- Ω^{−3/2}χ = Ψ（近くで）
  have near : Ψ =ᶠ[nhds (η, x)] fun y => Ω y ^ (-(3 / 2) : ℝ) • χ y := by
    have hpos : ∀ᶠ y in nhds (η, x), 0 < Ω y := oD.continuousAt.eventually (lt_mem_nhds h0)
    filter_upwards [hpos] with y hy
    show Ψ y = Ω y ^ (-(3 / 2) : ℝ) • Ω y ^ (3 / 2 : ℝ) • Ψ y
    rw [smul_smul, ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, one_smul]
  have main := static_conformal (r := r) (P := P) (W := W) (Ω := Ω) (χ := χ) (η := η) (x := x) hF hd oD.differentiableAt h0 χD.differentiableAt
  refine (ldirac_congr near).trans (main.trans ?_)
  obtain ⟨d1, d2, e1, e2⟩ := slice_derivs χD.differentiableAt
  rw [e1, e2, DA_apply hs hr0 hP hr, DA_apply hs hr0 hP hr, χt]
  simp only [d1, d2, χa]
  rw [χ0, ΩA]
  -- 冪の計算
  have w1 : A ^ (-(5 / 2) : ℝ) * A ^ (3 / 2 : ℝ) = A⁻¹ := by
    rw [← Real.rpow_add h0, ← Real.rpow_neg_one]
    norm_num
  have w2 : A ^ (-(5 / 2) : ℝ) * A ^ (3 / 2 - 1 : ℝ) = (A ^ 2)⁻¹ := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast, ← Real.rpow_neg h0.le]
    norm_num
  have cfe : (cf r P x)⁻¹ = s * A / l := by
    show (l / A / s)⁻¹ = s * A / l
    field_simp
    ring
  -- 一つの成分
  have comp : ∀ (d : Fin 3 → V2) (u : V2), A ^ (-(5 / 2) : ℝ) • ((cf r P x)⁻¹ • (∑ b, gL b (A ^ (3 / 2 : ℝ) • d b
        + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (l / A / s * a1)) • (x b / s) • u) + ∑ b, gL b (isoR (hedge (W (P s)) x b) (A ^ (3 / 2 : ℝ) • u)))
        - ((1 - -(l * a1) / A ^ 2) / r (P s)) • ∑ b, (x b / s) • gL b (A ^ (3 / 2 : ℝ) • u))
      = cC (W (P s)) l (a1 / A ^ 2 / 2 - 1 / l) x d u := fun d u => by
    have i1 : ∀ b, isoR (hedge (W (P s)) x b) (A ^ (3 / 2 : ℝ) • u) = A ^ (3 / 2 : ℝ) • isoR (hedge (W (P s)) x b) u := fun b => (isoL _).map_smul _ _
    have s1 : ∑ b, gL b (A ^ (3 / 2 : ℝ) • d b + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (l / A / s * a1)) • (x b / s) • u)
        = A ^ (3 / 2 : ℝ) • ∑ b, gL b (d b) + (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (l / A / s * a1)) • ∑ b, (x b / s) • gL b u := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [_root_.map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    have s2 : ∑ b, gL b (isoR (hedge (W (P s)) x b) (A ^ (3 / 2 : ℝ) • u)) = A ^ (3 / 2 : ℝ) • ∑ b, gL b (isoR (hedge (W (P s)) x b) u) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [i1, LinearMap.map_smul]
    have s3 : ∑ b, (x b / s) • gL b (A ^ (3 / 2 : ℝ) • u) = A ^ (3 / 2 : ℝ) • ∑ b, (x b / s) • gL b u := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [LinearMap.map_smul, smul_comm]
    have s4 : ∑ b, gL b (d b + isoR (hedge (W (P s)) x b) u) = ∑ b, gL b (d b) + ∑ b, gL b (isoR (hedge (W (P s)) x b) u) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => map_add _ _ _
    unfold cC
    rw [s1, s2, s3, s4, cfe]
    generalize ∑ b, gL b (d b) = G
    generalize ∑ b, gL b (isoR (hedge (W (P s)) x b) u) = H
    generalize ∑ b, (x b / s) • gL b u = R
    have q1 : A ^ (-(5 / 2) : ℝ) * (s * A / l * A ^ (3 / 2 : ℝ)) = s / l := by
      calc _ = (A ^ (-(5 / 2) : ℝ) * A ^ (3 / 2 : ℝ)) * (s * A / l) := by ring
        _ = s / l := by rw [w1]; field_simp
    have q2 : A ^ (-(5 / 2) : ℝ) * (s * A / l * (3 / 2 * A ^ (3 / 2 - 1 : ℝ) * (l / A / s * a1)))
        - A ^ (-(5 / 2) : ℝ) * ((1 - -(l * a1) / A ^ 2) / r (P s) * A ^ (3 / 2 : ℝ)) = a1 / A ^ 2 / 2 - 1 / l := by
      have r0 : r (P s) = l / A := rfl
      calc _ = (A ^ (-(5 / 2) : ℝ) * A ^ (3 / 2 - 1 : ℝ)) * (s * A / l * (3 / 2 * (l / A / s * a1)))
            - (A ^ (-(5 / 2) : ℝ) * A ^ (3 / 2 : ℝ)) * ((1 - -(l * a1) / A ^ 2) / (l / A)) := by rw [r0]; ring
        _ = a1 / A ^ 2 / 2 - 1 / l := by
          rw [w1, w2]
          field_simp
          ring
    rw [← q2, ← q1]
    module
  refine Prod.ext ?_ ?_
  · show A ^ (-(5 / 2) : ℝ) • (A ^ (3 / 2 : ℝ) • (fderiv ℝ Ψ (η, x) (1, 0)).2 + _) = _
    rw [smul_add, smul_smul, w1]
    exact congrArg _ (comp _ _)
  · show A ^ (-(5 / 2) : ℝ) • (-(A ^ (3 / 2 : ℝ) • (fderiv ℝ Ψ (η, x) (1, 0)).1) + _) = _
    rw [smul_add, smul_neg, smul_smul, w1]
    exact congrArg _ (comp _ _)

/-! ### 6. 球面の側 -/

/-- 変換した場 A′ = A′_θdθ + A′_φdφ の二重項への作用（定義） -/
noncomputable def aW (W : ℝ → ℝ) (x : X4) : X4 →ₗ[ℝ] (Fin 2 → V4) →ₗ[ℝ] (Fin 2 → V4) :=
  LinearMap.mk₂ ℝ (fun v Φ k => ∑ j, (((v.2.1 : ℝ) : ℂ) * Bt (W x.1.2) k j + ((v.2.2 : ℝ) : ℂ) * Bp (W x.1.2) x.2.1 k j) • Φ j)
    (fun a b Φ => by
      funext k
      show ∑ j, (((a.2.1 + b.2.1 : ℝ) : ℂ) * _ + ((a.2.2 + b.2.2 : ℝ) : ℂ) * _) • Φ j = ∑ j, _ + ∑ j, _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul]
      congr 1
      push_cast
      ring)
    (fun c a Φ => by
      funext k
      show ∑ j, (((c * a.2.1 : ℝ) : ℂ) * _ + ((c * a.2.2 : ℝ) : ℂ) * _) • Φ j = c • ∑ j, _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring)
    (fun a Φ Ψ => by
      funext k
      show ∑ j, _ • (Φ j + Ψ j) = ∑ j, _ + ∑ j, _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => smul_add _ _ _)
    (fun c a Φ => by
      funext k
      show ∑ j, _ • (c • Φ j) = c • ∑ j, _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _)

/-- 定理（中）：W = 0 では XV.22 の二重項のゲージ場 iT₃cos θ dφ -/
theorem aW_zero : aW (fun _ => 0) = aD := by
  funext x
  refine LinearMap.ext fun v => LinearMap.ext fun Φ => funext fun k => ?_
  rw [aD_eq]
  show ∑ j, (((v.2.1 : ℝ) : ℂ) * Bt 0 k j + ((v.2.2 : ℝ) : ℂ) * Bp 0 x.2.1 k j) • Φ j = _
  have b0 : ∀ k j, Bt 0 k j = 0 := fun k j => by
    unfold Bt
    fin_cases k <;> fin_cases j <;> simp
  simp only [b0, mul_zero, zero_add]

/-- 補題（中）：A′ の作用は、J の中では等スピンの添字への右からの転置 -/
theorem act_J (B : M2c) (N : M2c × M2c) (k : Fin 2) : ∑ j, B k j • J N j = J (N.1 * Bᵀ, N.2 * Bᵀ) k := by
  funext i s
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases s <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem aW_J (W : ℝ → ℝ) (η ρ θ φ : ℝ) (v : X4) (N : M2c × M2c) :
    aW W ((η, ρ), (θ, φ)) v (J N) = J (N.1 * (((v.2.1 : ℝ) : ℂ) • Bt (W ρ) + ((v.2.2 : ℝ) : ℂ) • Bp (W ρ) θ)ᵀ,
      N.2 * (((v.2.1 : ℝ) : ℂ) • Bt (W ρ) + ((v.2.2 : ℝ) : ℂ) • Bp (W ρ) θ)ᵀ) := by
  funext k
  rw [← act_J]
  rfl

/-! ### 7. 点ごとの恒等式 -/

theorem rs (c : ℝ) (M : M2c) : ((c : ℝ) : ℂ) • M = c • M := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

/-- 単位ベクトル θ̂、φ̂（定義） -/
noncomputable def nt (θ φ : ℝ) : Fin 3 → ℝ := ![cos θ * cos φ, cos θ * sin φ, -sin θ]
noncomputable def np (φ : ℝ) : Fin 3 → ℝ := ![-sin φ, cos φ, 0]

theorem Xst_eq (s θ φ : ℝ) (b : Fin 3) : Xst s θ φ b = s * nt θ φ b := by
  fin_cases b <;> rfl

theorem Xsp_eq (s θ φ : ℝ) (b : Fin 3) : Xsp s θ φ b = s * sin θ * np φ b := by
  fin_cases b
  · show s * (sin θ * -sin φ) = s * sin θ * -sin φ
    ring
  · show s * (sin θ * cos φ) = s * sin θ * cos φ
    ring
  · show (0 : ℝ) = s * sin θ * 0
    ring

/-- 補題（中）：x̂、θ̂、φ̂ の完全性 -/
theorem compl3 (θ φ : ℝ) (a b : Fin 3) : Xss θ φ a * Xss θ φ b + nt θ φ a * nt θ φ b + np φ a * np φ b = if a = b then 1 else 0 := by
  have t := sin_sq_add_cos_sq θ
  have p := sin_sq_add_cos_sq φ
  fin_cases a <;> fin_cases b
  · show sin θ * cos φ * (sin θ * cos φ) + cos θ * cos φ * (cos θ * cos φ) + -sin φ * -sin φ = 1
    linear_combination cos φ ^ 2 * t + p
  · show sin θ * cos φ * (sin θ * sin φ) + cos θ * cos φ * (cos θ * sin φ) + -sin φ * cos φ = 0
    linear_combination cos φ * sin φ * t
  · show sin θ * cos φ * cos θ + cos θ * cos φ * -sin θ + -sin φ * 0 = 0
    ring
  · show sin θ * sin φ * (sin θ * cos φ) + cos θ * sin φ * (cos θ * cos φ) + cos φ * -sin φ = 0
    linear_combination cos φ * sin φ * t
  · show sin θ * sin φ * (sin θ * sin φ) + cos θ * sin φ * (cos θ * sin φ) + cos φ * cos φ = 1
    linear_combination sin φ ^ 2 * t + p
  · show sin θ * sin φ * cos θ + cos θ * sin φ * -sin θ + cos φ * 0 = 0
    ring
  · show cos θ * (sin θ * cos φ) + -sin θ * (cos θ * cos φ) + 0 * -sin φ = 0
    ring
  · show cos θ * (sin θ * sin φ) + -sin θ * (cos θ * sin φ) + 0 * cos φ = 0
    ring
  · show cos θ * cos θ + -sin θ * -sin θ + 0 * 0 = 1
    linear_combination t

/-- n·σ（定義） -/
noncomputable def ns (n : Fin 3 → ℝ) : M2c := ∑ a, n a • CFT.AlphaI_AW.σ a

theorem ns_xs (n : Fin 3 → ℝ) : ns n = xs (n 0) (n 1) (n 2) := by
  unfold ns xs
  rw [Fin.sum_univ_three, rs, rs, rs]
  rfl

/-- 補題（中）：Σ_a σ_a∇_a = (x̂·σ)∇_x̂ + (θ̂·σ)∇_θ̂ + (φ̂·σ)∇_φ̂ -/
theorem frame_sum (θ φ : ℝ) (D : Fin 3 → M2c) : ∑ a, CFT.AlphaI_AW.σ a * D a
    = ns (Xss θ φ) * (∑ b, Xss θ φ b • D b) + ns (nt θ φ) * (∑ b, nt θ φ b • D b) + ns (np φ) * (∑ b, np φ b • D b) := by
  have e : ∀ n : Fin 3 → ℝ, ns n * (∑ b, n b • D b) = ∑ a, ∑ b, (n a * n b) • (CFT.AlphaI_AW.σ a * D b) := fun n => by
    unfold ns
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have q : ∀ b, (Xss θ φ a * Xss θ φ b) • (CFT.AlphaI_AW.σ a * D b) + (nt θ φ a * nt θ φ b) • (CFT.AlphaI_AW.σ a * D b)
      + (np φ a * np φ b) • (CFT.AlphaI_AW.σ a * D b) = if a = b then CFT.AlphaI_AW.σ a * D b else 0 := fun b => by
    rw [← add_smul, ← add_smul, compl3]
    split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  rw [Finset.sum_congr rfl fun b _ => q b, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]

/-- 定理（重）：対応の核。χ は一つの成分、d_b = ∂_bχ -/
theorem corr_core {l A h s : ℝ} (hl : 0 < l) (hA : 0 < A) (hs : 0 < s) (w : ℝ) {θ : ℝ} (φ : ℝ) (hθ : sin θ ≠ 0) (χ : M2c) (d : Fin 3 → M2c) :
    -s3 * (A⁻¹ • (gV θ φ * (∑ b, ((s * A / l) • Xss θ φ) b • d b) * (gV θ φ)ᵀ) + h • (gV θ φ * χ * (gV θ φ)ᵀ))
      + -s1 * (l⁻¹ • (gVt θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xst s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVt θ φ)ᵀ)
          + (cos θ / (l * sin θ) / 2) • (gV θ φ * χ * (gV θ φ)ᵀ) + gV θ φ * χ * (gV θ φ)ᵀ * (l⁻¹ • Bt w)ᵀ)
      + s2 * ((l * sin θ)⁻¹ • (gVp θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xsp s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVp θ φ)ᵀ)
          + gV θ φ * χ * (gV θ φ)ᵀ * ((l * sin θ)⁻¹ • Bp w θ)ᵀ)
      = gV θ φ * tm (cC w l (h - 1 / l) (Xs s θ φ) d χ) * (gV θ φ)ᵀ := by
  have l0 := hl.ne'
  have A0 := hA.ne'
  have s0 := hs.ne'
  obtain ⟨r1, r2, r3, r4⟩ := spin_rot θ φ
  obtain ⟨-, g2, g3⟩ := hedge_gauge w hs θ φ
  have g1 := (pull_sph w hs θ φ).1
  have q1 : -s3 * gV θ φ = gV θ φ * ns (Xss θ φ) := by rw [ns_xs]; exact r1
  have q2 : -s1 * gV θ φ = gV θ φ * ns (nt θ φ) := by rw [ns_xs]; exact r2
  have q3 : s2 * gV θ φ = gV θ φ * ns (np φ) := by rw [ns_xs]; exact r3
  rw [rs, rs, show ((cos θ : ℝ) : ℂ) / 2 = ((cos θ / 2 : ℝ) : ℂ) by push_cast; ring, rs] at r4
  set X := Xs s θ φ with hX
  -- 等スピンの共変微分
  let D : Fin 3 → M2c := fun b => d b + χ * (hedge w X b)ᵀ
  have pG : ∀ v : Fin 3 → ℝ, χ * (pullG w X v)ᵀ = ∑ b, v b • (χ * (hedge w X b)ᵀ) := fun v => by
    unfold pullG
    rw [Matrix.transpose_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rs, Matrix.transpose_smul, Matrix.mul_smul]
  have cov : ∀ v : Fin 3 → ℝ, ∑ b, v b • d b + χ * (pullG w X v)ᵀ = ∑ b, v b • D b := fun v => by
    rw [pG, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (smul_add _ _ _).symm
  have gen : ∀ {B Vd G : M2c}, B * gV θ φ = gV θ φ * G - Vd → gV θ φ * χ * Vdᵀ + gV θ φ * χ * (gV θ φ)ᵀ * Bᵀ = gV θ φ * (χ * Gᵀ) * (gV θ φ)ᵀ :=
    fun {B Vd G} hB => by
      have h1 : Vd + B * gV θ φ = gV θ φ * G := by rw [hB]; abel
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul] at h2
      calc _ = gV θ φ * χ * (Vdᵀ + (gV θ φ)ᵀ * Bᵀ) := by rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]
  have er : ∑ b, ((s * A / l) • Xss θ φ) b • d b = (s * A / l) • ∑ b, Xss θ φ b • D b := by
    rw [← cov, g1, Matrix.transpose_zero, Matrix.mul_zero, add_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.smul_apply, smul_eq_mul, MulAction.mul_smul]
  have et : ∑ b, Xst s θ φ b • D b = s • ∑ b, nt θ φ b • D b := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Xst_eq, MulAction.mul_smul]
  have ep : ∑ b, Xsp s θ φ b • D b = (s * sin θ) • ∑ b, np φ b • D b := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [Xsp_eq, MulAction.mul_smul]
  have mv : ∀ {Z R : M2c} (M : M2c), Z * gV θ φ = gV θ φ * R → Z * (gV θ φ * M * (gV θ φ)ᵀ) = gV θ φ * (R * M) * (gV θ φ)ᵀ := fun {Z R} M hZ => by
    calc _ = (Z * gV θ φ) * M * (gV θ φ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ]; simp only [Matrix.mul_assoc]
  have T1 : -s3 * (A⁻¹ • (gV θ φ * (∑ b, ((s * A / l) • Xss θ φ) b • d b) * (gV θ φ)ᵀ) + h • (gV θ φ * χ * (gV θ φ)ᵀ))
      = (s / l) • (gV θ φ * (ns (Xss θ φ) * ∑ b, Xss θ φ b • D b) * (gV θ φ)ᵀ) + h • (gV θ φ * (ns (Xss θ φ) * χ) * (gV θ φ)ᵀ) := by
    rw [er, Matrix.mul_smul, Matrix.smul_mul, smul_smul, show A⁻¹ * (s * A / l) = s / l by field_simp; ring, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, mv _ q1, mv _ q1]
  have T2 : -s1 * (l⁻¹ • (gVt θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xst s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVt θ φ)ᵀ)
          + (cos θ / (l * sin θ) / 2) • (gV θ φ * χ * (gV θ φ)ᵀ) + gV θ φ * χ * (gV θ φ)ᵀ * (l⁻¹ • Bt w)ᵀ)
      = (s / l) • (gV θ φ * (ns (nt θ φ) * ∑ b, nt θ φ b • D b) * (gV θ φ)ᵀ)
        + (l * sin θ)⁻¹ • ((-s1 * (sin θ • gVt θ φ + (cos θ / 2) • gV θ φ)) * χ * (gV θ φ)ᵀ) := by
    have k := gen g2
    have k2 : gV θ φ * (∑ b, Xst s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * (χ * (pullG w X (Xst s θ φ))ᵀ) * (gV θ φ)ᵀ
        = s • (gV θ φ * (∑ b, nt θ φ b • D b) * (gV θ φ)ᵀ) := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, cov, et, Matrix.mul_smul, Matrix.smul_mul]
    have k3 : l⁻¹ • (gVt θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xst s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVt θ φ)ᵀ)
          + (cos θ / (l * sin θ) / 2) • (gV θ φ * χ * (gV θ φ)ᵀ) + gV θ φ * χ * (gV θ φ)ᵀ * (l⁻¹ • Bt w)ᵀ
        = (s / l) • (gV θ φ * (∑ b, nt θ φ b • D b) * (gV θ φ)ᵀ)
          + (l * sin θ)⁻¹ • ((sin θ • gVt θ φ + (cos θ / 2) • gV θ φ) * χ * (gV θ φ)ᵀ) := by
      have e1 : (s / l) • (gV θ φ * (∑ b, nt θ φ b • D b) * (gV θ φ)ᵀ) = l⁻¹ • (s • (gV θ φ * (∑ b, nt θ φ b • D b) * (gV θ φ)ᵀ)) := by
        rw [smul_smul]
        congr 1
        ring
      have e2 : (l * sin θ)⁻¹ * sin θ = l⁻¹ := by field_simp; ring
      have e3 : (l * sin θ)⁻¹ * (cos θ / 2) = cos θ / (l * sin θ) / 2 := by ring
      rw [e1, ← k2, ← k, Matrix.transpose_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, smul_add (l * sin θ)⁻¹, smul_smul, smul_smul, e2, e3]
      module
    rw [k3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mv _ q2]
    simp only [Matrix.mul_assoc]
  have T3 : s2 * ((l * sin θ)⁻¹ • (gVp θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xsp s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVp θ φ)ᵀ)
          + gV θ φ * χ * (gV θ φ)ᵀ * ((l * sin θ)⁻¹ • Bp w θ)ᵀ)
      = (s / l) • (gV θ φ * (ns (np φ) * ∑ b, np φ b • D b) * (gV θ φ)ᵀ) + (l * sin θ)⁻¹ • ((s2 * gVp θ φ) * χ * (gV θ φ)ᵀ) := by
    have k := gen g3
    have k2 : gV θ φ * (∑ b, Xsp s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * (χ * (pullG w X (Xsp s θ φ))ᵀ) * (gV θ φ)ᵀ
        = (s * sin θ) • (gV θ φ * (∑ b, np φ b • D b) * (gV θ φ)ᵀ) := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, cov, ep, Matrix.mul_smul, Matrix.smul_mul]
    have k3 : (l * sin θ)⁻¹ • (gVp θ φ * χ * (gV θ φ)ᵀ + gV θ φ * (∑ b, Xsp s θ φ b • d b) * (gV θ φ)ᵀ + gV θ φ * χ * (gVp θ φ)ᵀ)
          + gV θ φ * χ * (gV θ φ)ᵀ * ((l * sin θ)⁻¹ • Bp w θ)ᵀ
        = (s / l) • (gV θ φ * (∑ b, np φ b • D b) * (gV θ φ)ᵀ) + (l * sin θ)⁻¹ • (gVp θ φ * χ * (gV θ φ)ᵀ) := by
      have e1 : (s / l) • (gV θ φ * (∑ b, np φ b • D b) * (gV θ φ)ᵀ) = (l * sin θ)⁻¹ • ((s * sin θ) • (gV θ φ * (∑ b, np φ b • D b) * (gV θ φ)ᵀ)) := by
        rw [smul_smul]
        congr 1
        field_simp
        ring
      rw [e1, ← k2, ← k, Matrix.transpose_smul, Matrix.mul_smul]
      module
    rw [k3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mv _ q3]
    simp only [Matrix.mul_assoc]
  have T4 : (l * sin θ)⁻¹ • ((-s1 * (sin θ • gVt θ φ + (cos θ / 2) • gV θ φ)) * χ * (gV θ φ)ᵀ) + (l * sin θ)⁻¹ • ((s2 * gVp θ φ) * χ * (gV θ φ)ᵀ)
      = (-(1 / l)) • (gV θ φ * (ns (Xss θ φ) * χ) * (gV θ φ)ᵀ) := by
    have k : s3 * gV θ φ = -(gV θ φ * ns (Xss θ φ)) := by rw [← q1, Matrix.neg_mul, neg_neg]
    rw [← smul_add, ← Matrix.add_mul, ← Matrix.add_mul, r4, k, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      show (l * sin θ)⁻¹ * sin θ = 1 / l by field_simp; ring, Matrix.neg_mul, Matrix.neg_mul, smul_neg, neg_smul]
    simp only [Matrix.mul_assoc]
  have n := nr_Xs hs θ φ
  have R : tm (cC w l (h - 1 / l) X d χ) = (s / l) • ∑ a, CFT.AlphaI_AW.σ a * D a + (h - 1 / l) • (ns (Xss θ φ) * χ) := by
    have a1 : ∑ a, (X a / nr X) • (CFT.AlphaI_AW.σ a * χ) = ns (Xss θ φ) * χ := by
      unfold ns
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have a2 : X a / nr X = Xss θ φ a := by
        rw [n, hX]
        fin_cases a <;> exact mul_div_cancel_left₀ _ s0
      rw [a2, Matrix.smul_mul]
    rw [← a1, ← n]
    rfl
  rw [T1, T2, T3, R, frame_sum θ φ D]
  have T5 : ∀ a b c a4 b4 e e' : M2c, a4 + b4 = e' → a + e + (b + a4) + (c + b4) = a + b + c + e + e' := fun a b c a4 b4 e e' h => by
    rw [← h]
    abel
  rw [T5 _ _ _ _ _ _ _ T4, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, sub_eq_add_neg, add_smul, smul_add, smul_add]
  abel

/-! ### 8. 主定理 -/

theorem gD_clifford (i j : Fin 4) (v : Fin 2 → V4) : gD i (gD j v) + gD j (gD i v) = (2 * (sgn i * dl i j)) • v :=
  funext fun k => gN4_clifford i j (v k)

/-- XV.22（定理・重）：Dirac 作用素どうしの対応 D_球面(UΨ) = U(D_直交Ψ)。W は任意の関数。
    計量は a(ρ)²(−dη² + dρ²) + ℓ²dΩ²。|x| = S(ρ)、S′ = S·a/ℓ、P は S の逆（ρ の一点での値と微分だけを使う）。0 < θ < π（sin θ ≠ 0） -/
theorem dirac_corr {a S P W : ℝ → ℝ} {a1 l η ρ θ φ : ℝ} {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2} (hl : 0 < l) (ha : HasDerivAt a a1 ρ) (h0 : 0 < a ρ)
    (hS0 : 0 < S ρ) (hS : HasDerivAt S (S ρ * a ρ / l) ρ) (hP0 : P (S ρ) = ρ) (hP : HasDerivAt P (l / a ρ / S ρ) (S ρ)) (hθ : sin θ ≠ 0)
    (hΨ : DifferentiableAt ℝ Ψ (η, Xs (S ρ) θ φ)) :
    ldirac sgn (nE a l) (nT a l) gD (aW W) (UF S Ψ) ((η, ρ), (θ, φ))
      = Ut θ φ (ldirac sgn (dcE a P l) (dcT a P l) gamW (hedA P W) Ψ (η, Xs (S ρ) θ φ)) := by
  have n := nr_Xs hS0 θ φ
  have c := cart_dirac (P := P) (W := W) (η := η) (x := Xs (S ρ) θ φ) (Ψ := Ψ) hl (by rw [n]; exact hS0) (by rw [n, hP0]; exact ha)
    (by rw [n, hP0]; exact h0) (by rw [n, hP0]; exact hP) hΨ
  rw [n, hP0] at c
  rw [c]
  obtain ⟨u0, u1, u2, u3⟩ := UF_partials (η := η) (θ := θ) (φ := φ) hS hΨ
  rw [ldirac_neck gD_clifford (aW W) (x := ((η, ρ), (θ, φ))) ha h0.ne' hl.ne' hθ]
  have f0 : ∀ i, fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (nE a l i ((η, ρ), (θ, φ))) = gN a l i ((η, ρ), (θ, φ)) • fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ)) (bv i) :=
    fun i => (fderiv ℝ (UF S Ψ) ((η, ρ), (θ, φ))).map_smul _ _
  have U0 : UF S Ψ ((η, ρ), (θ, φ)) = J (gV θ φ * tm (Ψ (η, Xs (S ρ) θ φ)).1 * (gV θ φ)ᵀ, gV θ φ * tm (Ψ (η, Xs (S ρ) θ φ)).2 * (gV θ φ)ᵀ) := rfl
  have L : ∀ v : Fin 3 → ℝ, fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, v) = ∑ b, v b • fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Pi.single b 1) := fun v => by
    have e : ((0 : ℝ), v) = ∑ b, v b • ((0 : ℝ), (Pi.single b 1 : Fin 3 → ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (Finset.sum_eq_zero fun b _ => mul_zero _).symm
      · rw [Prod.snd_sum]
        funext i
        rw [Finset.sum_apply]
        show v i = ∑ b, v b * (Pi.single b 1 : Fin 3 → ℝ) i
        simp [Pi.single_apply]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
  have L1 : ∀ v : Fin 3 → ℝ, ((fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, v)).1 : V2) = ∑ b, v b • (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Pi.single b 1)).1 := fun v => by
    rw [L, Prod.fst_sum]
    rfl
  have L2 : ∀ v : Fin 3 → ℝ, ((fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, v)).2 : V2) = ∑ b, v b • (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Pi.single b 1)).2 := fun v => by
    rw [L, Prod.snd_sum]
    rfl
  have G : ∀ i, aW W ((η, ρ), (θ, φ)) (nE a l i ((η, ρ), (θ, φ))) (UF S Ψ ((η, ρ), (θ, φ)))
      = J (gV θ φ * tm (Ψ (η, Xs (S ρ) θ φ)).1 * (gV θ φ)ᵀ * (![0, 0, l⁻¹ • Bt (W ρ), (l * sin θ)⁻¹ • Bp (W ρ) θ] i : M2c)ᵀ,
          gV θ φ * tm (Ψ (η, Xs (S ρ) θ φ)).2 * (gV θ φ)ᵀ * (![0, 0, l⁻¹ • Bt (W ρ), (l * sin θ)⁻¹ • Bp (W ρ) θ] i : M2c)ᵀ) := fun i => by
    rw [U0, aW_J]
    have e : ((((nE a l i ((η, ρ), (θ, φ))).2.1 : ℝ) : ℂ) • Bt (W ρ) + (((nE a l i ((η, ρ), (θ, φ))).2.2 : ℝ) : ℂ) • Bp (W ρ) θ : M2c)
        = ![0, 0, l⁻¹ • Bt (W ρ), (l * sin θ)⁻¹ • Bp (W ρ) θ] i := by
      rw [rs, rs]
      fin_cases i
      · show ((a ρ)⁻¹ * 0) • Bt (W ρ) + ((a ρ)⁻¹ * 0) • Bp (W ρ) θ = 0
        rw [mul_zero, zero_smul, zero_smul, add_zero]
      · show ((a ρ)⁻¹ * 0) • Bt (W ρ) + ((a ρ)⁻¹ * 0) • Bp (W ρ) θ = 0
        rw [mul_zero, zero_smul, zero_smul, add_zero]
      · show (l⁻¹ * 1) • Bt (W ρ) + (l⁻¹ * 0) • Bp (W ρ) θ = l⁻¹ • Bt (W ρ)
        rw [mul_zero, zero_smul, add_zero, mul_one]
      · show ((l * sin θ)⁻¹ * 0) • Bt (W ρ) + ((l * sin θ)⁻¹ * 1) • Bp (W ρ) θ = (l * sin θ)⁻¹ • Bp (W ρ) θ
        rw [mul_zero, zero_smul, zero_add, mul_one]
    rw [e]
  rw [G, G, G, G, f0, f0, f0, f0, u0, u1, u2, u3, U0]
  set w := Ψ (η, Xs (S ρ) θ φ) with hw
  have z : ∀ N : M2c, N * (0 : M2c)ᵀ = 0 := fun N => by rw [Matrix.transpose_zero, Matrix.mul_zero]
  have gz : J ((0 : M2c), (0 : M2c)) = 0 := by
    have := J_smul 0 (0 : M2c × M2c)
    rwa [zero_smul, zero_smul] at this
  show gD 0 ((a ρ)⁻¹ • Ut θ φ (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (1, 0)) + J (gV θ φ * tm w.1 * (gV θ φ)ᵀ * (0 : M2c)ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ * (0 : M2c)ᵀ))
      + gD 1 ((a ρ)⁻¹ • Ut θ φ (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, (S ρ * a ρ / l) • Xss θ φ))
        + (a1 / a ρ ^ 2 / 2) • J (gV θ φ * tm w.1 * (gV θ φ)ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ)
        + J (gV θ φ * tm w.1 * (gV θ φ)ᵀ * (0 : M2c)ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ * (0 : M2c)ᵀ))
      + gD 2 (l⁻¹ • dU (gV θ φ) (gVt θ φ) w (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xst (S ρ) θ φ))
        + (cos θ / (l * sin θ) / 2) • J (gV θ φ * tm w.1 * (gV θ φ)ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ)
        + J (gV θ φ * tm w.1 * (gV θ φ)ᵀ * (l⁻¹ • Bt (W ρ))ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ * (l⁻¹ • Bt (W ρ))ᵀ))
      + gD 3 ((l * sin θ)⁻¹ • dU (gV θ φ) (gVp θ φ) w (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Xsp (S ρ) θ φ))
        + J (gV θ φ * tm w.1 * (gV θ φ)ᵀ * ((l * sin θ)⁻¹ • Bp (W ρ) θ)ᵀ, gV θ φ * tm w.2 * (gV θ φ)ᵀ * ((l * sin θ)⁻¹ • Bp (W ρ) θ)ᵀ)) = _
  rw [z, z, gz, add_zero, add_zero]
  unfold Ut dU
  simp only [← J_smul, ← J_add]
  rw [(gD_J _).1, (gD_J _).2.1, (gD_J _).2.2.1, (gD_J _).2.2.2, ← J_add, ← J_add, ← J_add]
  have K1 := corr_core (h := a1 / a ρ ^ 2 / 2) hl h0 hS0 (W ρ) φ hθ (tm w.1) fun b => tm (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Pi.single b 1)).1
  have K2 := corr_core (h := a1 / a ρ ^ 2 / 2) hl h0 hS0 (W ρ) φ hθ (tm w.2) fun b => tm (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (0, Pi.single b 1)).2
  refine congrArg J (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (rt_add _ _ _).symm
    rw [rt_smul, L2, L2, L2]
    refine Eq.trans ?_ (congrArg (fun t => (a ρ)⁻¹ • rt (gV θ φ) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (1, 0)).2 + t) K2)
    exact (add_assoc _ _ _).trans ((add_assoc _ _ _).trans (congrArg _ (add_assoc _ _ _).symm))
  · refine Eq.trans ?_ (rt_add _ _ _).symm
    rw [rt_neg, rt_smul, L1, L1, L1]
    refine Eq.trans ?_ (congrArg (fun t => -((a ρ)⁻¹ • rt (gV θ φ) (fderiv ℝ Ψ (η, Xs (S ρ) θ φ) (1, 0)).1) + t) K1)
    exact (add_assoc _ _ _).trans ((add_assoc _ _ _).trans (congrArg _ (add_assoc _ _ _).symm))

/-- 首 a = ℓ/sin ρ での |x| = tan(ρ/2)、ρ = 2 arctan|x| の値と微分（補題・中） -/
theorem neck_radial {l ρ : ℝ} (hl : 0 < l) (hρ : ρ ∈ Set.Ioo 0 π) :
    0 < tan (ρ / 2) ∧ HasDerivAt (fun t => tan (t / 2)) (tan (ρ / 2) * (l / sin ρ) / l) ρ ∧ 2 * arctan (tan (ρ / 2)) = ρ ∧
    HasDerivAt (fun s => 2 * arctan s) (l / (l / sin ρ) / tan (ρ / 2)) (tan (ρ / 2)) := by
  have h1 : 0 < ρ / 2 := by linarith [hρ.1]
  have h2 : ρ / 2 < π / 2 := by linarith [hρ.2]
  have c0 := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have s0 := sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have ds : sin ρ = 2 * sin (ρ / 2) * cos (ρ / 2) := by rw [← sin_two_mul]; congr 1; ring
  have t0 : tan (ρ / 2) = sin (ρ / 2) / cos (ρ / 2) := tan_eq_sin_div_cos _
  have sc := sin_sq_add_cos_sq (ρ / 2)
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two h1 h2, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_tan c0.ne').comp ρ ((hasDerivAt_id' ρ).div_const 2)).congr_deriv ?_
    rw [t0, ds]
    field_simp
    ring
  · rw [arctan_tan (by linarith) h2]
    ring
  · refine ((hasDerivAt_arctan _).const_mul 2).congr_deriv ?_
    rw [t0, ds]
    have e : 1 + (sin (ρ / 2) / cos (ρ / 2)) ^ 2 = 1 / cos (ρ / 2) ^ 2 := by
      rw [div_pow]
      field_simp
    rw [e]
    field_simp
    ring

/-- 見出し XV.22 の Dirac 作用素の対応（組立て定理・重）。首 ds² = (ℓ/sin ρ)²(−dη² + dρ²) + ℓ²dΩ²、x = tan(ρ/2)·x̂、0 < ρ < π、0 < θ < π。
    (1) どの W(ρ) でも D_球面(UΨ) = U(D_直交Ψ)。U は V(θ, φ) をスピンと等スピンの両方にかけ、γ 行列の表示を取り替える
    (2) W = 0 では、D_球面 は XV.22 の二重項の Dirac 作用素（ゲージ場 iT₃cos θ dφ、`aD`）。だから、ヘッジホッグの W = 0 の場の中で
        Ψ が Dirac 方程式をみたす ⇔ UΨ が一方向の単極子の場の中で Dirac 方程式をみたす
    (3) U は各点で実線形で一対一 -/
theorem xv22_dirac_corr {l : ℝ} (hl : 0 < l) {η ρ θ φ : ℝ} (hρ : ρ ∈ Set.Ioo 0 π) (hθ : θ ∈ Set.Ioo 0 π) {Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2}
    (hΨ : DifferentiableAt ℝ Ψ (η, Xs (tan (ρ / 2)) θ φ)) :
    (∀ W : ℝ → ℝ, ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD (aW W) (UF (fun t => tan (t / 2)) Ψ) ((η, ρ), (θ, φ))
      = Ut θ φ (ldirac sgn (dcE (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) (dcT (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) gamW
          (hedA (fun s => 2 * arctan s) W) Ψ (η, Xs (tan (ρ / 2)) θ φ))) ∧
    (ldirac sgn (nE (fun ρ => l / sin ρ) l) (nT (fun ρ => l / sin ρ) l) gD aD (UF (fun t => tan (t / 2)) Ψ) ((η, ρ), (θ, φ)) = 0 ↔
      ldirac sgn (dcE (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) (dcT (fun ρ => l / sin ρ) (fun s => 2 * arctan s) l) gamW
          (hedA (fun s => 2 * arctan s) fun _ => 0) Ψ (η, Xs (tan (ρ / 2)) θ φ) = 0) ∧
    ((∀ v w, Ut θ φ (v + w) = Ut θ φ v + Ut θ φ w) ∧ (∀ (c : ℝ) w, Ut θ φ (c • w) = c • Ut θ φ w) ∧ ∀ w, Ut θ φ w = 0 → w = 0) := by
  have sρ := sin_pos_of_mem_Ioo hρ
  have sθ := sin_pos_of_mem_Ioo hθ
  obtain ⟨t0, t1, t2, t3⟩ := neck_radial hl hρ
  have ha : HasDerivAt (fun ρ => l / sin ρ) (-(l * cos ρ) / sin ρ ^ 2) ρ :=
    ((hasDerivAt_const ρ l).div (hasDerivAt_sin ρ) sρ.ne').congr_deriv (by ring)
  have key : ∀ W : ℝ → ℝ, _ := fun W => dirac_corr (a := fun ρ => l / sin ρ) (S := fun t => tan (t / 2)) (P := fun s => 2 * arctan s) (W := W) (η := η)
    (φ := φ) hl ha (div_pos hl sρ) t0 t1 t2 t3 sθ.ne' hΨ
  refine ⟨key, ?_, Ut_add θ φ, Ut_smul θ φ, fun w => Ut_inj⟩
  rw [← aW_zero, key]
  constructor
  · exact Ut_inj
  · intro h
    rw [h]
    have := Ut_smul θ φ 0 0
    rwa [zero_smul, zero_smul] at this

/-- 仮定をみたす例 -/
theorem xv22_dirac_corr_nonempty : hyp% xv22_dirac_corr := by
  have m : (1 : ℝ) ∈ Set.Ioo 0 π := ⟨one_pos, by linarith [pi_gt_three]⟩
  refine ⟨⟨1, one_pos, 0, 1, 1, 0, m, m, fun _ => 0, differentiableAt_const _, 0, trivial⟩, ⟨1, one_pos, 0, 1, 1, 0, m, m, fun _ => 0, differentiableAt_const _, trivial⟩,
    ⟨1, one_pos, 0, 1, 1, 0, m, m, fun _ => 0, differentiableAt_const _, 0, 0, trivial⟩,
    ⟨1, one_pos, 0, 1, 1, 0, m, m, fun _ => 0, differentiableAt_const _, 0, 0, trivial⟩, ⟨1, one_pos, 0, 1, 1, 0, m, m, fun _ => 0, differentiableAt_const _, 0, ?_, trivial⟩⟩
  have := Ut_smul 1 0 0 0
  rwa [zero_smul, zero_smul] at this

end CFT.NeckDirac
