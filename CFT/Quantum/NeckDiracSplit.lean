/-
  XV.22（2）：首の 4 次元の Dirac 方程式を、AdS₂ と S² の部分に分ける。

  γ 行列は V = ℂ²（AdS₂）⊗ ℂ²（S²）の上の γ⁰ = iσ_z ⊗ σ_z、γ¹ = −σ_y ⊗ σ_z、γ² = 1 ⊗ σ_x、γ³ = 1 ⊗ σ_y。
  首のゲージ場 A = q cos θ dφ（等スピンの一つの成分）の中で、Ψ = f(η, ρ) ⊗ ζ(θ, φ) について（`ldirac_split`）
    D₄Ψ = (D₂f) ⊗ σ_zζ + ℓ⁻¹ f ⊗ (D_{S²,q}ζ)、
    D₂f は質量のない 2 次元の Dirac 作用素、D_{S²,q} は VII.7 の単極子の Dirac 作用素 `diracMonopole q`。
-/
import CFT.Quantum.NeckFrameDirac
import CFT.Quantum.MonopoleDiracOperator

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.FrameDirac CFT.LorentzDirac
open CFT.S3Op (sgn)

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- 定理（重）：首の 4 次元の Dirac 作用素の具体形。γ は符号 (−+++) の Clifford の関係をみたす任意の行列 -/
theorem ldirac_neck {γ : Fin 4 → V →ₗ[ℝ] V} (hγ : ∀ i j v, γ i (γ j v) + γ j (γ i v) = (2 * (sgn i * dl i j)) • v)
    (A : X4 → X4 →ₗ[ℝ] V →ₗ[ℝ] V) {a : ℝ → ℝ} {a1 l : ℝ} {x : X4} (ha : HasDerivAt a a1 x.1.2) (h0 : a x.1.2 ≠ 0) (hl : l ≠ 0)
    (hs : sin x.2.1 ≠ 0) (ψ : X4 → V) :
    ldirac sgn (nE a l) (nT a l) γ A ψ x
      = γ 0 (fderiv ℝ ψ x (nE a l 0 x) + A x (nE a l 0 x) (ψ x))
        + γ 1 (fderiv ℝ ψ x (nE a l 1 x) + (a1 / a x.1.2 ^ 2 / 2) • ψ x + A x (nE a l 1 x) (ψ x))
        + γ 2 (fderiv ℝ ψ x (nE a l 2 x) + (cos x.2.1 / (l * sin x.2.1) / 2) • ψ x + A x (nE a l 2 x) (ψ x))
        + γ 3 (fderiv ℝ ψ x (nE a l 3 x) + A x (nE a l 3 x) (ψ x)) := by
  set h := a1 / a x.1.2 ^ 2
  set c := cos x.2.1 / (l * sin x.2.1)
  have s0 : sgn 0 = -1 := rfl
  have s3 : sgn 3 = 1 := rfl
  have anti : ∀ i j : Fin 4, i ≠ j → ∀ v, γ i (γ j v) = -γ j (γ i v) := fun i j hij v => by
    have k := hγ i j v
    have e : dl i j = 0 := if_neg hij
    rw [e, mul_zero, mul_zero, zero_smul] at k
    exact eq_neg_of_add_eq_zero_left k
  have q0 : ∀ v, γ 0 (γ 0 v) = -v := fun v => by
    rw [lgamma_sq hγ 0 v, s0, neg_one_smul]
  have q3 : ∀ v, γ 3 (γ 3 v) = v := fun v => by
    rw [lgamma_sq hγ 3 v, s3, one_smul]
  have t0 : ∑ b, ∑ k, lconn sgn (nE a l) (nT a l) 0 b k x • γ b (γ k (ψ x)) = h • γ 0 (γ 1 (ψ x)) + (-h) • γ 1 (γ 0 (ψ x)) := by
    simp only [lconn_neck ha h0 hl hs, Fin.sum_univ_four]
    simp [cT]
  have t1 : ∑ b, ∑ k, lconn sgn (nE a l) (nT a l) 1 b k x • γ b (γ k (ψ x)) = 0 := by
    simp only [lconn_neck ha h0 hl hs]
    simp [cT]
  have t2 : ∑ b, ∑ k, lconn sgn (nE a l) (nT a l) 2 b k x • γ b (γ k (ψ x)) = 0 := by
    simp only [lconn_neck ha h0 hl hs]
    simp [cT]
  have t3 : ∑ b, ∑ k, lconn sgn (nE a l) (nT a l) 3 b k x • γ b (γ k (ψ x)) = c • γ 2 (γ 3 (ψ x)) + (-c) • γ 3 (γ 2 (ψ x)) := by
    simp only [lconn_neck ha h0 hl hs, Fin.sum_univ_four]
    simp [cT]
  have k0 : γ 0 ((1 / 4 : ℝ) • (h • γ 0 (γ 1 (ψ x)) + (-h) • γ 1 (γ 0 (ψ x)))) = -((h / 2) • γ 1 (ψ x)) := by
    rw [anti 1 0 (by decide), (γ 0).map_smul, map_add (γ 0), (γ 0).map_smul, (γ 0).map_smul, map_neg (γ 0), q0]
    module
  have k3 : γ 3 ((1 / 4 : ℝ) • (c • γ 2 (γ 3 (ψ x)) + (-c) • γ 3 (γ 2 (ψ x)))) = -((c / 2) • γ 2 (ψ x)) := by
    rw [anti 2 3 (by decide), (γ 3).map_smul, map_add (γ 3), (γ 3).map_smul, (γ 3).map_smul, map_neg (γ 3), q3]
    module
  unfold ldirac
  rw [Fin.sum_univ_four, t0, t1, t2, t3]
  simp only [map_add, map_sub, k0, k3, smul_zero, map_zero, (γ 1).map_smul, (γ 2).map_smul]
  abel
end

/-- スピノルの空間 ℂ²（AdS₂）⊗ ℂ²（S²）（定義） -/
abbrev V4 := Fin 2 → Fin 2 → ℂ

/-- γ⁰ = iσ_z ⊗ σ_z（定義） -/
noncomputable def g0 : V4 →ₗ[ℝ] V4 where
  toFun ψ := ![Complex.I • pauliL 2 (ψ 0), (-Complex.I) • pauliL 2 (ψ 1)]
  map_add' a b := by
    funext i
    fin_cases i
    · show Complex.I • pauliL 2 (a 0 + b 0) = Complex.I • pauliL 2 (a 0) + Complex.I • pauliL 2 (b 0)
      rw [map_add, smul_add]
    · show (-Complex.I) • pauliL 2 (a 1 + b 1) = (-Complex.I) • pauliL 2 (a 1) + (-Complex.I) • pauliL 2 (b 1)
      rw [map_add, smul_add]
  map_smul' c a := by
    funext i
    fin_cases i
    · show Complex.I • pauliL 2 (c • a 0) = c • Complex.I • pauliL 2 (a 0)
      rw [(pauliL 2).map_smul, smul_comm]
    · show (-Complex.I) • pauliL 2 (c • a 1) = c • (-Complex.I) • pauliL 2 (a 1)
      rw [(pauliL 2).map_smul, smul_comm]

/-- γ¹ = −σ_y ⊗ σ_z（定義） -/
noncomputable def g1 : V4 →ₗ[ℝ] V4 where
  toFun ψ := ![Complex.I • pauliL 2 (ψ 1), (-Complex.I) • pauliL 2 (ψ 0)]
  map_add' a b := by
    funext i
    fin_cases i
    · show Complex.I • pauliL 2 (a 1 + b 1) = Complex.I • pauliL 2 (a 1) + Complex.I • pauliL 2 (b 1)
      rw [map_add, smul_add]
    · show (-Complex.I) • pauliL 2 (a 0 + b 0) = (-Complex.I) • pauliL 2 (a 0) + (-Complex.I) • pauliL 2 (b 0)
      rw [map_add, smul_add]
  map_smul' c a := by
    funext i
    fin_cases i
    · show Complex.I • pauliL 2 (c • a 1) = c • Complex.I • pauliL 2 (a 1)
      rw [(pauliL 2).map_smul, smul_comm]
    · show (-Complex.I) • pauliL 2 (c • a 0) = c • (-Complex.I) • pauliL 2 (a 0)
      rw [(pauliL 2).map_smul, smul_comm]

/-- 球面の γ 行列 1 ⊗ σ_a（定義） -/
noncomputable def gS (b : Fin 2) : V4 →ₗ[ℝ] V4 := LinearMap.pi fun i => (CFT.MonopoleDirac.gam b).comp (LinearMap.proj i)

/-- 首の γ 行列（定義） -/
noncomputable def gN4 : Fin 4 → V4 →ₗ[ℝ] V4 := ![g0, g1, gS 0, gS 1]

/-- 計算（重）：Clifford の関係 -/
theorem gN4_clifford (i j : Fin 4) (v : V4) : gN4 i (gN4 j v) + gN4 j (gN4 i v) = (2 * (sgn i * dl i j)) • v := by
  have p2 : ∀ w : Fin 2 → ℂ, pauliL 2 w = ![w 0, -w 1] := pauli_2
  have q0 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 0 w = ![w 1, w 0] := CFT.MonopoleDirac.gam_0
  have q1 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 1 w = ![-Complex.I * w 1, Complex.I * w 0] := CFT.MonopoleDirac.gam_1
  have s0 : sgn 0 = -1 := rfl
  have s1 : sgn 1 = 1 := rfl
  have s2 : sgn 2 = 1 := rfl
  have s3 : sgn 3 = 1 := rfl
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  funext α β
  fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
    simp [gN4, g0, g1, gS, p2, q0, q1, s0, s1, s2, s3, dl, ← mul_assoc, I2] <;> (try ring_nf) <;> (try simp)

/-- 等スピンの一つの成分がみるゲージ場 iA、A = q cos θ dφ（定義） -/
noncomputable def aQ (q : ℝ) (x : X4) : X4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 :=
  LinearMap.mk₂ ℝ (fun v ψ => (Complex.I * ((q * cos x.2.1 * v.2.2 : ℝ) : ℂ)) • ψ)
    (fun a b ψ => by
      show (Complex.I * ((q * cos x.2.1 * (a.2.2 + b.2.2) : ℝ) : ℂ)) • ψ = _
      rw [← add_smul]
      congr 1
      push_cast
      ring)
    (fun c a ψ => by
      show (Complex.I * ((q * cos x.2.1 * (c * a.2.2) : ℝ) : ℂ)) • ψ = c • _
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring)
    (fun a ψ χ => smul_add _ _ _) (fun c a ψ => smul_comm _ _ _)

/-- 質量のない 2 次元の Dirac 作用素（定義）：計量 a²(−dη² + dρ²)、a′/(2a²) は AdS₂ のスピン接続 -/
noncomputable def d2 (a : ℝ → ℝ) (f : ℝ × ℝ → Fin 2 → ℂ) (y : ℝ × ℝ) : Fin 2 → ℂ :=
  let D := fun (v : ℝ × ℝ) (i : Fin 2) => fderiv ℝ f y v i
  let h := deriv a y.2 / a y.2 ^ 2 / 2
  ![Complex.I * ((a y.2)⁻¹ • D (1, 0) 0 + ((a y.2)⁻¹ • D (0, 1) 1 + h • f y 1)),
    -Complex.I * ((a y.2)⁻¹ • D (1, 0) 1 + ((a y.2)⁻¹ • D (0, 1) 0 + h • f y 0))]

/-- 積の場 Ψ = f ⊗ ζ（定義） -/
noncomputable def tens (f : ℝ × ℝ → Fin 2 → ℂ) (ζ : ℝ × ℝ → Fin 2 → ℂ) (x : X4) : V4 := fun i => f x.1 i • ζ x.2

/-- 計算（中）：積の場の微分 -/
theorem tens_fderiv {f ζ : ℝ × ℝ → Fin 2 → ℂ} {x : X4} (hf : DifferentiableAt ℝ f x.1) (hζ : DifferentiableAt ℝ ζ x.2) (v : X4) :
    fderiv ℝ (tens f ζ) x v = fun i => fderiv ℝ f x.1 v.1 i • ζ x.2 + f x.1 i • fderiv ℝ ζ x.2 v.2 := by
  have h1 : ∀ i, HasFDerivAt (fun y : X4 => f y.1 i)
      (((ContinuousLinearMap.proj i).comp (fderiv ℝ f x.1)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp x.1 hf.hasFDerivAt).comp x
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : X4 => ζ y.2) ((fderiv ℝ ζ x.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) x :=
    hζ.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt
  have h := hasFDerivAt_pi.2 fun i => (h1 i).smul h2
  have e : fderiv ℝ (tens f ζ) x = _ := h.fderiv
  rw [e]
  funext i
  show f x.1 i • fderiv ℝ ζ x.2 v.2 + fderiv ℝ f x.1 v.1 i • ζ x.2 = _
  rw [add_comm]

/-- 定理（重）：首の 4 次元の Dirac 作用素の分離 D₄(f ⊗ ζ) = (D₂f) ⊗ σ_zζ + ℓ⁻¹ f ⊗ D_{S²,q}ζ -/
theorem ldirac_split {a : ℝ → ℝ} {l q : ℝ} {x : X4} {f ζ : ℝ × ℝ → Fin 2 → ℂ} (ha : DifferentiableAt ℝ a x.1.2) (h0 : a x.1.2 ≠ 0)
    (hl : l ≠ 0) (hs : sin x.2.1 ≠ 0) (hf : DifferentiableAt ℝ f x.1) (hζ : DifferentiableAt ℝ ζ x.2) (i : Fin 2) :
    ldirac sgn (nE a l) (nT a l) gN4 (aQ q) (tens f ζ) x i
      = d2 a f x.1 i • pauliL 2 (ζ x.2) + (((l⁻¹ : ℝ) : ℂ) * f x.1 i) • CFT.MonopoleDirac.diracMonopole q ζ x.2 := by
  have p2 : ∀ w : Fin 2 → ℂ, pauliL 2 w = ![w 0, -w 1] := pauli_2
  have q0 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 0 w = ![w 1, w 0] := CFT.MonopoleDirac.gam_0
  have q1 : ∀ w : Fin 2 → ℂ, CFT.MonopoleDirac.gam 1 w = ![-Complex.I * w 1, Complex.I * w 0] := CFT.MonopoleDirac.gam_1
  have hS : CFT.MonopoleDirac.diracMonopole q ζ x.2 = _ := CFT.MonopoleDirac.DA_apply (b := CFT.MonopoleDirac.monoB q) (ψ := ζ) hs
  rw [ldirac_neck gN4_clifford (aQ q) ha.hasDerivAt h0 hl hs, hS, tens_fderiv hf hζ, tens_fderiv hf hζ, tens_fderiv hf hζ,
    tens_fderiv hf hζ]
  have e0 : nE a l 0 x = (((a x.1.2)⁻¹ • (1, 0), (0, 0)) : X4) := by
    show (a x.1.2)⁻¹ • (((1, 0), (0, 0)) : X4) = _
    simp
  have e1 : nE a l 1 x = (((a x.1.2)⁻¹ • (0, 1), (0, 0)) : X4) := by
    show (a x.1.2)⁻¹ • (((0, 1), (0, 0)) : X4) = _
    simp
  have e2 : nE a l 2 x = (((0, 0), l⁻¹ • (1, 0)) : X4) := by
    show l⁻¹ • (((0, 0), (1, 0)) : X4) = _
    simp
  have e3 : nE a l 3 x = (((0, 0), (l * sin x.2.1)⁻¹ • (0, 1)) : X4) := by
    show (l * sin x.2.1)⁻¹ • (((0, 0), (0, 1)) : X4) = _
    simp
  have z1 : fderiv ℝ f x.1 (0, 0) = 0 := (fderiv ℝ f x.1).map_zero
  have z2 : fderiv ℝ ζ x.2 (0, 0) = 0 := (fderiv ℝ ζ x.2).map_zero
  rw [e0, e1, e2, e3]
  simp only [z1, z2, map_smul]
  have hb : CFT.MonopoleDirac.monoB q x.2.1 = q * cos x.2.1 := rfl
  rw [hb]
  have a0 : ∀ (r : ℝ) (v : ℝ × ℝ) (ψ : V4), aQ q x ((r • v, (0, 0)) : X4) ψ = 0 := fun r v ψ => by
    show (Complex.I * ((q * cos x.2.1 * 0 : ℝ) : ℂ)) • ψ = 0
    simp
  have a2 : ∀ (r : ℝ) (ψ : V4), aQ q x (((0, 0), r • (1, 0)) : X4) ψ = 0 := fun r ψ => by
    show (Complex.I * ((q * cos x.2.1 * (r * 0) : ℝ) : ℂ)) • ψ = 0
    simp
  have a3 : ∀ (r : ℝ) (ψ : V4), aQ q x (((0, 0), r • (0, 1)) : X4) ψ = (Complex.I * ((q * cos x.2.1 * (r * 1) : ℝ) : ℂ)) • ψ :=
    fun _ _ => rfl
  rw [a0, a0, a2, a3]
  have T : tens f ζ x = fun i => f x.1 i • ζ x.2 := rfl
  rw [T]
  have L : ∀ (A0 A1 A2 A3 : V4) (i : Fin 2), (gN4 0 A0 + gN4 1 A1 + gN4 2 A2 + gN4 3 A3) i
      = gN4 0 A0 i + gN4 1 A1 i + CFT.MonopoleDirac.gam 0 (A2 i) + CFT.MonopoleDirac.gam 1 (A3 i) := fun _ _ _ _ _ => rfl
  have c00 : ∀ ψ : V4, gN4 0 ψ 0 = Complex.I • pauliL 2 (ψ 0) := fun _ => rfl
  have c01 : ∀ ψ : V4, gN4 0 ψ 1 = (-Complex.I) • pauliL 2 (ψ 1) := fun _ => rfl
  have c10 : ∀ ψ : V4, gN4 1 ψ 0 = Complex.I • pauliL 2 (ψ 1) := fun _ => rfl
  have c11 : ∀ ψ : V4, gN4 1 ψ 1 = (-Complex.I) • pauliL 2 (ψ 0) := fun _ => rfl
  have d0 : d2 a f x.1 0 = Complex.I * ((a x.1.2)⁻¹ • fderiv ℝ f x.1 (1, 0) 0
      + ((a x.1.2)⁻¹ • fderiv ℝ f x.1 (0, 1) 1 + (deriv a x.1.2 / a x.1.2 ^ 2 / 2) • f x.1 1)) := rfl
  have d1 : d2 a f x.1 1 = -Complex.I * ((a x.1.2)⁻¹ • fderiv ℝ f x.1 (1, 0) 1
      + ((a x.1.2)⁻¹ • fderiv ℝ f x.1 (0, 1) 0 + (deriv a x.1.2 / a x.1.2 ^ 2 / 2) • f x.1 0)) := rfl
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [L, c00, c10, d0]
    generalize fderiv ℝ f x.1 (1, 0) = f0
    generalize fderiv ℝ f x.1 (0, 1) = f1
    generalize fderiv ℝ ζ x.2 (1, 0) = z0
    generalize fderiv ℝ ζ x.2 (0, 1) = z3
    generalize f x.1 = F
    generalize ζ x.2 = Z
    generalize deriv a x.1.2 = A1
    generalize a x.1.2 = A
    generalize cos x.2.1 = C
    generalize sin x.2.1 = S
    simp only [p2, q0, q1]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [Complex.real_smul] <;> ring
  · rw [L, c01, c11, d1]
    generalize fderiv ℝ f x.1 (1, 0) = f0
    generalize fderiv ℝ f x.1 (0, 1) = f1
    generalize fderiv ℝ ζ x.2 (1, 0) = z0
    generalize fderiv ℝ ζ x.2 (0, 1) = z3
    generalize f x.1 = F
    generalize ζ x.2 = Z
    generalize deriv a x.1.2 = A1
    generalize a x.1.2 = A
    generalize cos x.2.1 = C
    generalize sin x.2.1 = S
    simp only [p2, q0, q1]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [Complex.real_smul] <;> ring

end CFT.NeckDirac

