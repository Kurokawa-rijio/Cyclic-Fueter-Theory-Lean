/-
  鍵 K2（VII.7）：S² の単極子の Dirac 作用素（部品 2）。枠の Dirac 作用素 `FrameDirac.dirac` から実際に作る。

  計量 dθ² + sin²θ dφ² の正規直交枠 e₁ = ∂_θ、e₂ = (1/sin θ)∂_φ、双対の枠 dθ、sin θ dφ、γ₁ = σ_x、γ₂ = σ_y、
  ゲージ場 A = b(θ) dφ（単極子は b = q cos θ）について
    D ψ = Σ_a γ^a (e_a ψ − ¼ Σ_bk ω_abk γ^bγ^k ψ + iA(e_a) ψ)
  とする。ω は `FrameDirac.conn`（Koszul の公式、枠の実際の微分）。示すこと：
  1. ω_{2 12} = cot θ、ω_{2 21} = −cot θ、ほかは 0（`conn_sphere`）。
  2. Dψ = σ_x(∂_θ + ½cot θ)ψ + σ_y (1/sin θ)(∂_φ + ib)ψ（`DA_apply`）。0 < θ < π の各点、微分は `fderiv`。
  3. 成分ごとの形：(Dψ)₁ は ψ₂ の、(Dψ)₂ は ψ₁ の一階の作用素（`DA_comp`）。
  i を掛けていないので D は反自己共役（自己共役なのは −iD）。ゼロモードは同じである。
-/
import CFT.Quantum.MonopoleDiracBase
import CFT.Quantum.ConformalDiracBall

namespace CFT.MonopoleDirac -- 部品 2：球面の Dirac 作用素

open Real Set CFT.FrameDirac

/-! ### 1. 枠と γ 行列 -/

/-- 球面の正規直交枠 e₁ = ∂_θ、e₂ = (1/sin θ)∂_φ（定義） -/
noncomputable def eS : Fin 2 → ℝ × ℝ → ℝ × ℝ := ![fun _ => (1, 0), fun y => (0, (sin y.1)⁻¹)]

/-- 双対の枠 dθ、sin θ dφ（定義） -/
noncomputable def thS : Fin 2 → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ :=
  ![fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ, fun y => sin y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ]

/-- γ₁ = σ_x、γ₂ = σ_y（定義） -/
noncomputable def gam : Fin 2 → (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) := ![pauliL 0, pauliL 1]

/-- 計算（軽）：γ₁v = (v₂, v₁) -/
theorem gam_0 (v : Fin 2 → ℂ) : gam 0 v = ![v 1, v 0] := pauli_0 v

/-- 計算（軽）：γ₂v = (−iv₂, iv₁) -/
theorem gam_1 (v : Fin 2 → ℂ) : gam 1 v = ![-Complex.I * v 1, Complex.I * v 0] := pauli_1 v

/-- 補題（軽）：γ₁γ₂ = −γ₂γ₁ -/
theorem gam_anti (v : Fin 2 → ℂ) : gam 0 (gam 1 v) = -gam 1 (gam 0 v) :=
  eq_neg_of_add_eq_zero_left (pauli_anti v).1

/-- 補題（軽）：γ₁² = 1、γ₂² = 1 -/
theorem gam_sq (a : Fin 2) (v : Fin 2 → ℂ) : gam a (gam a v) = v := by
  fin_cases a
  · exact pauli_sq 0 v
  · exact pauli_sq 1 v

/-- 定理（中）：Clifford の関係 γ_aγ_b + γ_bγ_a = 2δ_ab -/
theorem gam_clifford (a b : Fin 2) (v : Fin 2 → ℂ) : gam a (gam b v) + gam b (gam a v) = (2 * dl a b) • v := by
  by_cases h : a = b
  · subst h
    rw [gam_sq]
    unfold dl
    rw [if_pos rfl]
    module
  · unfold dl
    rw [if_neg h, mul_zero, zero_smul]
    fin_cases a <;> fin_cases b
    · exact absurd rfl h
    · exact (pauli_anti v).1
    · exact (add_comm _ _).trans (pauli_anti v).1
    · exact absurd rfl h

/-- 定理（中）：カイラリティ −iγ₁γ₂ = σ_z -/
theorem gam_chirality (v : Fin 2 → ℂ) : (-Complex.I) • gam 0 (gam 1 v) = pauliL 2 v := by
  rw [gam_1, gam_0, pauli_2]
  funext j
  fin_cases j
  · show -Complex.I * (Complex.I * v 0) = v 0
    linear_combination (-v 0) * Complex.I_mul_I
  · show -Complex.I * (-Complex.I * v 1) = -v 1
    linear_combination (v 1) * Complex.I_mul_I

/-- 補題（軽）：双対 θ^k(e_a) = δ_ka。仮定：sin θ ≠ 0 -/
theorem thS_eS {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) (k a : Fin 2) : thS k x (eS a x) = dl k a := by
  have d0 : dl (0 : Fin 2) 0 = 1 := if_pos rfl
  have d1 : dl (1 : Fin 2) 1 = 1 := if_pos rfl
  have d2 : dl (0 : Fin 2) 1 = 0 := if_neg (by decide)
  have d3 : dl (1 : Fin 2) 0 = 0 := if_neg (by decide)
  fin_cases k <;> fin_cases a
  · exact d0.symm
  · exact d2.symm
  · refine Eq.trans ?_ d3.symm
    show sin x.1 * (0 : ℝ) = 0
    exact mul_zero _
  · refine Eq.trans ?_ d1.symm
    show sin x.1 * (sin x.1)⁻¹ = 1
    exact mul_inv_cancel₀ hs

/-! ### 2. 接続 -/

/-- 補題（中）：De₂(v) = (0, −cos θ/sin²θ · v_θ)。仮定：sin θ ≠ 0 -/
theorem eS_1_fderiv {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) (v : ℝ × ℝ) :
    fderiv ℝ (eS 1) x v = (0, -cos x.1 / sin x.1 ^ 2 * v.1) := by
  have h1 : HasDerivAt (fun t => (sin t)⁻¹) (-cos x.1 / sin x.1 ^ 2) x.1 := (Real.hasDerivAt_sin x.1).inv hs
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (sin y.1)⁻¹)
      ((-cos x.1 / sin x.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := h1.comp_hasFDerivAt x hasFDerivAt_fst
  have h3 : HasFDerivAt (eS 1) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      ((-cos x.1 / sin x.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := (hasFDerivAt_const (0 : ℝ) x).prod h2
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) h3.fderiv).trans rfl

/-- 補題（中）：[e₁, e₂] = (0, −cos θ/sin²θ)。仮定：sin θ ≠ 0 -/
theorem bracket_sphere {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) :
    bracket (eS 0) (eS 1) x = (0, -cos x.1 / sin x.1 ^ 2) := by
  have h0 : fderiv ℝ (eS 0) x = 0 := by
    show fderiv ℝ (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) x = 0
    exact fderiv_const_apply _
  unfold bracket
  rw [h0, eS_1_fderiv hs]
  show ((0 : ℝ), -cos x.1 / sin x.1 ^ 2 * (1 : ℝ)) - (0 : ℝ × ℝ) = _
  rw [mul_one, sub_zero]

/-- 補題（中）：構造関数 c_{12}^1 = 0、c_{12}^2 = −cot θ。仮定：sin θ ≠ 0 -/
theorem strc_sphere {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) :
    strc eS thS 0 1 0 x = 0 ∧ strc eS thS 0 1 1 x = -(cos x.1 / sin x.1) := by
  constructor
  · unfold strc
    exact (congrArg (thS 0 x) (bracket_sphere hs)).trans rfl
  · unfold strc
    rw [bracket_sphere hs]
    show sin x.1 * (-cos x.1 / sin x.1 ^ 2) = _
    have h : sin x.1 * (sin x.1)⁻¹ = 1 := mul_inv_cancel₀ hs
    linear_combination (-cos x.1 * (sin x.1)⁻¹) * h

/-- 補題（軽）：c_{aa}^k = 0 -/
theorem strc_diag (a k : Fin 2) (x : ℝ × ℝ) : strc eS thS a a k x = 0 := by
  have h := strc_antisymm eS thS a a k x
  linarith

/-- 定理（中）：球面の接続は ω_{2 12} = cot θ、ω_{2 21} = −cot θ だけ。仮定：sin θ ≠ 0 -/
theorem conn_sphere {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) :
    (∀ b k, conn eS thS 0 b k x = 0) ∧ conn eS thS 1 0 0 x = 0 ∧ conn eS thS 1 1 1 x = 0 ∧
      conn eS thS 1 0 1 x = cos x.1 / sin x.1 ∧ conn eS thS 1 1 0 x = -(cos x.1 / sin x.1) := by
  obtain ⟨h1, h2⟩ := strc_sphere hs
  have h3 := strc_antisymm eS thS 1 0 0 x
  have h4 := strc_antisymm eS thS 1 0 1 x
  have a1 := strc_diag 0 0 x
  have a2 := strc_diag 0 1 x
  have a3 := strc_diag 1 0 x
  have a4 := strc_diag 1 1 x
  have c00 : conn eS thS 0 0 0 x = 0 := by
    unfold conn
    linarith
  have c01 : conn eS thS 0 0 1 x = 0 := by
    unfold conn
    linarith
  have c10 : conn eS thS 0 1 0 x = 0 := by
    unfold conn
    linarith
  have c11 : conn eS thS 0 1 1 x = 0 := by
    unfold conn
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b k
    fin_cases b <;> fin_cases k
    · exact c00
    · exact c01
    · exact c10
    · exact c11
  · unfold conn
    linarith
  · unfold conn
    linarith
  · unfold conn
    linarith
  · unfold conn
    linarith

/-! ### 3. Dirac 作用素 -/

/-- ゲージ場 A = b(θ) dφ（定義） -/
noncomputable def AdP (b : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := b x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- 球面の、ゲージ場 A = b(θ) dφ の中の Dirac 作用素 Dψ + Σ_a γ^a iA(e_a)ψ（定義） -/
noncomputable def DA (b : ℝ → ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) : Fin 2 → ℂ :=
  dirac eS thS gam ψ x + ∑ a, gam a ((Complex.I * ((AdP b x (eS a x) : ℝ) : ℂ)) • ψ x)

/-- 単極子のゲージ場の成分 b(θ) = q cos θ（定義） -/
noncomputable def monoB (q : ℝ) : ℝ → ℝ := fun t => q * cos t

/-- S² の単極子の Dirac 作用素（A = q cos θ dφ、定義） -/
noncomputable def diracMonopole (q : ℝ) : (ℝ × ℝ → Fin 2 → ℂ) → ℝ × ℝ → Fin 2 → ℂ := DA (monoB q)

/-- 補題（中）：γ₂ ¼(cγ₁γ₂ − cγ₂γ₁)v = −(c/2)γ₁v -/
theorem spin_term (c : ℝ) (v : Fin 2 → ℂ) :
    gam 1 ((1 / 4 : ℝ) • (c • gam 0 (gam 1 v) + (-c) • gam 1 (gam 0 v))) = -((c / 2) • gam 0 v) := by
  rw [gam_anti, (gam 1).map_smul, map_add (gam 1), (gam 1).map_smul, (gam 1).map_smul, map_neg (gam 1), gam_sq]
  module

/-- 補題（重）：ゲージ場のない球面の Dirac 作用素。仮定：sin θ ≠ 0 -/
theorem dirac_sphere {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) :
    dirac eS thS gam ψ x = gam 0 (fderiv ℝ ψ x (1, 0))
      + (gam 1 ((sin x.1)⁻¹ • fderiv ℝ ψ x (0, 1)) + (cos x.1 / sin x.1 / 2) • gam 0 (ψ x)) := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := conn_sphere hs
  have t0 : ∑ b, ∑ k, conn eS thS 0 b k x • gam b (gam k (ψ x)) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by rw [c0, zero_smul]
  have t1 : ∑ b, ∑ k, conn eS thS 1 b k x • gam b (gam k (ψ x))
      = (cos x.1 / sin x.1) • gam 0 (gam 1 (ψ x)) + (-(cos x.1 / sin x.1)) • gam 1 (gam 0 (ψ x)) := by
    simp only [Fin.sum_univ_two]
    rw [c1, c2, c3, c4, zero_smul, zero_smul, zero_add, add_zero]
  have e1 : fderiv ℝ ψ x (eS 1 x) = (sin x.1)⁻¹ • fderiv ℝ ψ x (0, 1) := by
    have e : eS 1 x = (sin x.1)⁻¹ • ((0 : ℝ), (1 : ℝ)) := by
      show ((0 : ℝ), (sin x.1)⁻¹) = _
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rw [e, map_smul]
  have e0 : eS 0 x = ((1 : ℝ), (0 : ℝ)) := rfl
  unfold dirac
  rw [Fin.sum_univ_two, t0, t1, e1, e0, map_sub (gam 1), spin_term, smul_zero, sub_zero, sub_neg_eq_add]

/-- 定理（重）：Dψ = σ_x(∂_θψ + ½cot θ ψ) + σ_y (1/sin θ)(∂_φψ + ib ψ)。仮定：sin θ ≠ 0 -/
theorem DA_apply {b : ℝ → ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (hs : sin x.1 ≠ 0) :
    DA b ψ x = gam 0 (fderiv ℝ ψ x (1, 0) + (cos x.1 / sin x.1 / 2) • ψ x)
      + gam 1 ((sin x.1)⁻¹ • (fderiv ℝ ψ x (0, 1) + (Complex.I * ((b x.1 : ℝ) : ℂ)) • ψ x)) := by
  have d2 : ∑ a, gam a ((Complex.I * ((AdP b x (eS a x) : ℝ) : ℂ)) • ψ x)
      = gam 1 ((sin x.1)⁻¹ • ((Complex.I * ((b x.1 : ℝ) : ℂ)) • ψ x)) := by
    have a0 : AdP b x (eS 0 x) = 0 := by
      show b x.1 * (0 : ℝ) = 0
      exact mul_zero _
    have a1 : AdP b x (eS 1 x) = b x.1 * (sin x.1)⁻¹ := rfl
    rw [Fin.sum_univ_two, a0, a1, Complex.ofReal_zero, mul_zero, zero_smul, map_zero (gam 0), zero_add]
    refine congrArg (gam 1) ?_
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [Complex.ofReal_mul]
    ring1
  unfold DA
  rw [dirac_sphere hs, d2]
  generalize (Complex.I * ((b x.1 : ℝ) : ℂ)) • ψ x = W
  rw [map_add (gam 0), smul_add, map_add (gam 1), (gam 0).map_smul]
  abel

/-- 補題（軽）：成分の全微分は全微分の成分。仮定：ψ は x で微分可能 -/
theorem fderiv_comp_apply {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (h : DifferentiableAt ℝ ψ x) (i : Fin 2) (v : ℝ × ℝ) :
    fderiv ℝ (fun y => ψ y i) x v = fderiv ℝ ψ x v i := by
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) (hasFDerivAt_pi'.1 h.hasFDerivAt i).fderiv).trans rfl

/-- 定理（重）：成分ごとの形。(Dψ)₁ = opb(−1) ψ₂、(Dψ)₂ = opb(+1) ψ₁。仮定：0 < θ < π、ψ は x で微分可能 -/
theorem DA_comp {b : ℝ → ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) (h : DifferentiableAt ℝ ψ x) :
    DA b ψ x 0 = opb (sgn 1) ((b x.1 : ℝ) : ℂ) x (fderiv ℝ (fun y => ψ y 1) x (1, 0))
        (fderiv ℝ (fun y => ψ y 1) x (0, 1)) (ψ x 1) ∧
      DA b ψ x 1 = opb (sgn 0) ((b x.1 : ℝ) : ℂ) x (fderiv ℝ (fun y => ψ y 0) x (1, 0))
        (fderiv ℝ (fun y => ψ y 0) x (0, 1)) (ψ x 0) := by
  have e1 : ((cos x.1 / sin x.1 / 2 : ℝ) : ℂ) = cC x.1 * iS x.1 / 2 := by
    unfold cC iS
    push_cast
    ring1
  have e2 : (((sin x.1)⁻¹ : ℝ) : ℂ) = iS x.1 := rfl
  have s0 : ((sgn 0 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have s1 : ((sgn 1 : ℝ) : ℂ) = -1 := by
    show (((-1 : ℝ)) : ℂ) = -1
    rw [Complex.ofReal_neg, Complex.ofReal_one]
  rw [DA_apply (sin_pos_of_mem_Ioo hx).ne', gam_0, gam_1]
  simp only [fderiv_comp_apply h]
  unfold opb
  rw [s0, s1]
  constructor
  · show (fderiv ℝ ψ x (1, 0) + (cos x.1 / sin x.1 / 2) • ψ x) 1
      + -Complex.I * ((sin x.1)⁻¹ • (fderiv ℝ ψ x (0, 1) + (Complex.I * ((b x.1 : ℝ) : ℂ)) • ψ x)) 1 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [e1, e2]
    ring1
  · show (fderiv ℝ ψ x (1, 0) + (cos x.1 / sin x.1 / 2) • ψ x) 0
      + Complex.I * ((sin x.1)⁻¹ • (fderiv ℝ ψ x (0, 1) + (Complex.I * ((b x.1 : ℝ) : ℂ)) • ψ x)) 0 = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [e1, e2]
    ring1

/-- 定理（中）：単極子では、D ψ = 0 ⇔ 二つの成分がそれぞれ成分の方程式をみたす。仮定：0 < θ < π、ψ は x で微分可能 -/
theorem monopole_eq_zero_iff {q : ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π)
    (h : DifferentiableAt ℝ ψ x) :
    diracMonopole q ψ x = 0 ↔ ∀ i : Fin 2, opc (sgn i) q x (fderiv ℝ (fun y => ψ y i) x (1, 0))
      (fderiv ℝ (fun y => ψ y i) x (0, 1)) (ψ x i) = 0 := by
  obtain ⟨h0, h1⟩ := DA_comp (b := monoB q) hx h
  have hb : ((monoB q x.1 : ℝ) : ℂ) = (q : ℂ) * cC x.1 := Complex.ofReal_mul _ _
  rw [hb] at h0 h1
  constructor
  · intro hz i
    have hz' : DA (monoB q) ψ x = 0 := hz
    rw [hz'] at h0 h1
    fin_cases i
    · exact h1.symm
    · exact h0.symm
  · intro hz
    funext j
    fin_cases j
    · exact h0.trans (hz 1)
    · exact h1.trans (hz 0)

/-- 補題（軽）：D の値は x の近くの ψ だけで決まる -/
theorem DA_congr {b : ℝ → ℝ} {ψ χ : ℝ × ℝ → Fin 2 → ℂ} {x : ℝ × ℝ} (h : ψ =ᶠ[nhds x] χ) : DA b ψ x = DA b χ x := by
  unfold DA dirac
  rw [h.fderiv_eq, h.eq_of_nhds]

end CFT.MonopoleDirac
