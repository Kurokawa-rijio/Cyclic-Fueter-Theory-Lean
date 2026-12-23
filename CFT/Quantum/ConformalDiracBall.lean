/-
  鍵 K2（V.1）：質量殻 H³ と量子半球の Dirac 作用素の共形共変性（具体的な作用素で）。

  開球 |x| < 1 の座標で、二つの計量はどちらも平らな計量の定数倍（場所による）：
    半球 g^Q = ½ g_{S³} = f_S² Σdx_i²、 f_S = √2/(1 + |x|²)
    質量殻 g^R = g_{H³} = f_H² Σdx_i²、 f_H = 2/(1 − |x|²)
  g^R = Ω² g^Q、Ω = √2(1 + |x|²)/(1 − |x|²)。|x| = tanh(ρ/2) なら Ω² = 2cosh²ρ = 2/cos²χ（tan χ = sinh ρ）で、
  `CFT.Wigner.conformal_factor` の因子と同じ（`Om_sq_radial`）。
  正規直交枠 e_a = f⁻¹∂_a と Pauli 行列で `FrameDirac.dirac` を作り、
    D_R(Ω⁻¹ψ) = Ω⁻² D_Q ψ（|x| < 1 の各点、ψ : ℂ² 値で微分可能）
  を示す（`dirac_hemisphere_massshell`）。したがって開球の上の局所的な解 Dψ = 0 は Ω⁻¹ を掛けて対応する。
  L² 性・境界条件・指数・縮退度・スペクトルが対応するとは言っていない（L² の零モードは対応しない）。
  |x| < 1 は開半球の全体（赤道を除く）と H³ の全体。
-/
import CFT.Quantum.ConformalDiracFrame
import CFT.Quantum.WignerRotationHolonomy

namespace CFT.FrameDirac -- 半球と質量殻

open Real CFT.AlphaI_AW

/-! ### Pauli 行列 -/

/-- Pauli 行列 σ_a の ℂ² への作用（実線形写像、定義） -/
def pauliL (a : Fin 3) : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) := (Matrix.mulVecLin (σ a)).restrictScalars ℝ

/-- 計算（軽）：σ₁v = (v₂, v₁) -/
theorem pauli_0 (v : Fin 2 → ℂ) : pauliL 0 v = ![v 1, v 0] := by
  show σ1.mulVec v = _
  funext j
  fin_cases j <;> simp [σ1, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> rfl

/-- 計算（軽）：σ₂v = (−iv₂, iv₁) -/
theorem pauli_1 (v : Fin 2 → ℂ) : pauliL 1 v = ![-Complex.I * v 1, Complex.I * v 0] := by
  show σ2.mulVec v = _
  funext j
  fin_cases j <;> simp [σ2, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> rfl

/-- 計算（軽）：σ₃v = (v₁, −v₂) -/
theorem pauli_2 (v : Fin 2 → ℂ) : pauliL 2 v = ![v 0, -v 1] := by
  show σ3.mulVec v = _
  funext j
  fin_cases j <;> simp [σ3, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> rfl

/-- 補題（軽）：σ_aσ_a = 1 -/
theorem pauli_sq (a : Fin 3) (v : Fin 2 → ℂ) : pauliL a (pauliL a v) = v := by
  fin_cases a
  · show pauliL 0 (pauliL 0 v) = v
    rw [pauli_0, pauli_0]
    funext j
    fin_cases j
    · rfl
    · rfl
  · show pauliL 1 (pauliL 1 v) = v
    rw [pauli_1, pauli_1]
    funext j
    fin_cases j
    · show -Complex.I * (Complex.I * v 0) = v 0
      linear_combination (-v 0) * Complex.I_mul_I
    · show Complex.I * (-Complex.I * v 1) = v 1
      linear_combination (-v 1) * Complex.I_mul_I
  · show pauliL 2 (pauliL 2 v) = v
    rw [pauli_2, pauli_2]
    funext j
    fin_cases j
    · rfl
    · show - -v 1 = v 1
      ring1

/-- 補題（軽）：異なる Pauli 行列は反可換 -/
theorem pauli_anti (v : Fin 2 → ℂ) : pauliL 0 (pauliL 1 v) + pauliL 1 (pauliL 0 v) = 0 ∧
    pauliL 0 (pauliL 2 v) + pauliL 2 (pauliL 0 v) = 0 ∧ pauliL 1 (pauliL 2 v) + pauliL 2 (pauliL 1 v) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pauli_1 v, pauli_0 v, pauli_0, pauli_1]
    funext j
    fin_cases j
    · show Complex.I * v 0 + -Complex.I * v 0 = 0
      ring1
    · show -Complex.I * v 1 + Complex.I * v 1 = 0
      ring1
  · rw [pauli_2 v, pauli_0 v, pauli_0, pauli_2]
    funext j
    fin_cases j
    · show -v 1 + v 1 = 0
      ring1
    · show v 0 + -v 0 = 0
      ring1
  · rw [pauli_2 v, pauli_1 v, pauli_1, pauli_2]
    funext j
    fin_cases j
    · show -Complex.I * -v 1 + -Complex.I * v 1 = 0
      ring1
    · show Complex.I * v 0 + -(Complex.I * v 0) = 0
      ring1

/-- 補題（中）：Clifford の関係 σ_aσ_b + σ_bσ_a = 2δ_ab -/
theorem pauli_clifford (a b : Fin 3) (v : Fin 2 → ℂ) :
    pauliL a (pauliL b v) + pauliL b (pauliL a v) = (2 * dl a b) • v := by
  by_cases h : a = b
  · subst h
    rw [pauli_sq]
    unfold dl
    rw [if_pos rfl]
    module
  · unfold dl
    rw [if_neg h, mul_zero, zero_smul]
    obtain ⟨h1, h2, h3⟩ := pauli_anti v
    fin_cases a <;> fin_cases b
    · exact absurd rfl h
    · exact h1
    · exact h2
    · exact (add_comm _ _).trans h1
    · exact absurd rfl h
    · exact h3
    · exact (add_comm _ _).trans h2
    · exact (add_comm _ _).trans h3
    · exact absurd rfl h

/-! ### 二つの計量と枠 -/

/-- |x|²（定義） -/
def rr (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

/-- 半球の因子 f_S = √2/(1 + |x|²)（定義） -/
noncomputable def fS (y : Fin 3 → ℝ) : ℝ := √2 * (1 + rr y)⁻¹

/-- 質量殻の因子 f_H = 2/(1 − |x|²)（定義） -/
noncomputable def fH (y : Fin 3 → ℝ) : ℝ := 2 * (1 - rr y)⁻¹

/-- 共形因子 Ω = √2(1 + |x|²)/(1 − |x|²)（定義） -/
noncomputable def Om (y : Fin 3 → ℝ) : ℝ := √2 * (1 + rr y) * (1 - rr y)⁻¹

/-- 計量 f² Σ dx_i²（定義） -/
def gm (f : (Fin 3 → ℝ) → ℝ) (y u v : Fin 3 → ℝ) : ℝ := f y ^ 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)

/-- 枠 e_a = f⁻¹∂_a（定義） -/
noncomputable def fr (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ := (f y)⁻¹ • (Pi.single a 1 : Fin 3 → ℝ)

/-- 双対の枠 θ^k = f dx^k（定義） -/
noncomputable def cofr (f : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  f y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k

/-- 補題（軽）：θ^k(e_a) = δ_ka。仮定：f ≠ 0 -/
theorem cofr_fr {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ} (h : f y ≠ 0) (k a : Fin 3) : cofr f k y (fr f a y) = dl k a := by
  show f y * ((f y)⁻¹ * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) k) = dl k a
  rw [Pi.single_apply, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rfl

/-- 補題（中）：枠は計量 f²Σdx² で正規直交。仮定：f ≠ 0 -/
theorem fr_orthonormal {f : (Fin 3 → ℝ) → ℝ} {y : Fin 3 → ℝ} (h : f y ≠ 0) (a b : Fin 3) :
    gm f y (fr f a y) (fr f b y) = dl a b := by
  have hi : f y * (f y)⁻¹ = 1 := mul_inv_cancel₀ h
  have e : ∀ c k : Fin 3, fr f c y k = (f y)⁻¹ * dl k c := by
    intro c k
    show (f y)⁻¹ * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) k = (f y)⁻¹ * dl k c
    rw [Pi.single_apply]
    rfl
  have s : dl 0 a * dl 0 b + dl 1 a * dl 1 b + dl 2 a * dl 2 b = dl a b := by
    fin_cases a <;> fin_cases b <;> simp [dl]
  unfold gm
  simp only [e]
  linear_combination (f y * (f y)⁻¹ + 1) * (dl 0 a * dl 0 b + dl 1 a * dl 1 b + dl 2 a * dl 2 b) * hi + s

/-- 補題（軽）：0 ≤ |x|² -/
theorem rr_nonneg (y : Fin 3 → ℝ) : 0 ≤ rr y := by
  unfold rr
  positivity

/-- 補題（軽）：f_S > 0 -/
theorem fS_pos (y : Fin 3 → ℝ) : 0 < fS y := by
  have h := rr_nonneg y
  unfold fS
  positivity

/-- 補題（軽）：|x| < 1 なら Ω > 0 -/
theorem Om_pos {y : Fin 3 → ℝ} (h : rr y < 1) : 0 < Om y := by
  have h0 := rr_nonneg y
  have h1 : 0 < 1 - rr y := by linarith
  unfold Om
  positivity

/-- 計算（軽）：Ω f_S = f_H（計量では g^R = Ω²g^Q） -/
theorem Om_fS (y : Fin 3 → ℝ) : Om y * fS y = fH y := by
  have h0 := rr_nonneg y
  have h1 : (1 + rr y) * (1 + rr y)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold Om fS fH
  linear_combination (√2 * √2 * (1 - rr y)⁻¹) * h1 + (1 - rr y)⁻¹ * h2

/-- 補題（軽）：|x|² は微分可能 -/
theorem rr_diff : Differentiable ℝ rr := by
  unfold rr
  fun_prop

/-- 補題（軽）：逆数の微分可能性 -/
theorem inv_diff {h : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hd : DifferentiableAt ℝ h x) (h0 : h x ≠ 0) :
    DifferentiableAt ℝ (fun y => (h y)⁻¹) x :=
  ((hasDerivAt_inv h0).comp_hasFDerivAt x hd.hasFDerivAt).differentiableAt

/-- 補題（軽）：f_S は微分可能 -/
theorem fS_diff (x : Fin 3 → ℝ) : DifferentiableAt ℝ fS x := by
  have h := rr_nonneg x
  exact (inv_diff ((rr_diff x).const_add 1) (by linarith)).const_mul √2

/-- 補題（軽）：|x| < 1 で Ω は微分可能 -/
theorem Om_diff {x : Fin 3 → ℝ} (h : rr x < 1) : DifferentiableAt ℝ Om x :=
  (((rr_diff x).const_add 1).const_mul √2).mul (inv_diff ((rr_diff x).const_sub 1) (by linarith))

/-! ### 共形共変性 -/

/-- 定理（重）：開球の各点で D_R(Ω⁻¹ψ) = Ω⁻² D_Q ψ。D_Q は半球 ½g_{S³}、D_R は質量殻 g_{H³} の Dirac 作用素。
    仮定：|x| < 1、ψ は x で微分可能 -/
theorem dirac_hemisphere_massshell {ψ : (Fin 3 → ℝ) → Fin 2 → ℂ} {x : Fin 3 → ℝ} (hx : rr x < 1)
    (hψ : DifferentiableAt ℝ ψ x) :
    dirac (fr fH) (cofr fH) pauliL (fun y => (Om y)⁻¹ • ψ y) x
      = (Om x ^ 2)⁻¹ • dirac (fr fS) (cofr fS) pauliL ψ x := by
  have hS := (fS_pos x).ne'
  have k := dirac_conformal (e := fr fS) (θ := cofr fS) (γ := pauliL) (Ω := Om) (ψ := ψ) (x := x) pauli_clifford
    (fun k a => cofr_fr hS k a) (fun a => (inv_diff (fS_diff x) hS).smul_const (Pi.single a 1 : Fin 3 → ℝ)) (Om_diff hx)
    (Om_pos hx) hψ
  have e1 : (fun (a : Fin 3) (y : Fin 3 → ℝ) => (Om y)⁻¹ • fr fS a y) = fr fH := by
    funext a y
    unfold fr
    rw [smul_smul, ← mul_inv, Om_fS]
  have e2 : (fun (k : Fin 3) (y : Fin 3 → ℝ) => Om y • cofr fS k y) = cofr fH := by
    funext k y
    unfold cofr
    rw [smul_smul, Om_fS]
  have p1 : -(((Fintype.card (Fin 3) : ℝ) - 1) / 2) = -1 := by
    rw [Fintype.card_fin]
    norm_num
  have p2 : -(((Fintype.card (Fin 3) : ℝ) + 1) / 2) = -2 := by
    rw [Fintype.card_fin]
    norm_num
  have e3 : (fun y => Om y ^ (-(((Fintype.card (Fin 3) : ℝ) - 1) / 2)) • ψ y) = fun y => (Om y)⁻¹ • ψ y := by
    funext y
    rw [p1, Real.rpow_neg_one]
  rw [e1, e2, e3, p2, Real.rpow_neg (Om_pos hx).le, Real.rpow_two] at k
  exact k

/-- 定理（中）：|x| = tanh(ρ/2) = sinh(ρ/2)/cosh(ρ/2) の点では、Ω = √2 cosh ρ、Ω² = 2/cos²χ（χ = gd ρ、tan χ = sinh ρ）、
    面積半径は質量殻で f_H|x| = sinh ρ、動径の長さは f_H d|x|/dρ = 1。つまり g^R = dρ² + sinh²ρ dΩ² -/
theorem Om_sq_radial (ρ : ℝ) {y : Fin 3 → ℝ} (hy : rr y = (sinh (ρ / 2) / cosh (ρ / 2)) ^ 2) :
    Om y = √2 * cosh ρ ∧ Om y ^ 2 = 2 / cos (CFT.AlphaIV.gd ρ) ^ 2 ∧ fH y * (sinh (ρ / 2) / cosh (ρ / 2)) = sinh ρ ∧
    ∃ d : ℝ, HasDerivAt (fun s : ℝ => sinh (s / 2) / cosh (s / 2)) d ρ ∧ fH y * d = 1 := by
  have hc : cosh (ρ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : cosh (ρ / 2) ^ 2 = sinh (ρ / 2) ^ 2 + 1 := Real.cosh_sq (ρ / 2)
  have e : (1 - rr y)⁻¹ = cosh (ρ / 2) ^ 2 := by
    rw [hy]
    have : 1 - (sinh (ρ / 2) / cosh (ρ / 2)) ^ 2 = (cosh (ρ / 2) ^ 2)⁻¹ := by
      rw [div_pow, eq_comm, inv_eq_one_div, eq_sub_iff_add_eq, ← add_div, add_comm, ← h1, div_self (pow_ne_zero 2 hc)]
    rw [this, inv_inv]
  have hi : cosh (ρ / 2) * (cosh (ρ / 2))⁻¹ = 1 := mul_inv_cancel₀ hc
  have c2 : cosh ρ = cosh (ρ / 2) ^ 2 + sinh (ρ / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ ρ two_ne_zero]
  have s2 : sinh ρ = 2 * sinh (ρ / 2) * cosh (ρ / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ ρ two_ne_zero]
  have o1 : Om y = √2 * cosh ρ := by
    unfold Om
    rw [e, hy, c2, div_eq_mul_inv (sinh (ρ / 2))]
    linear_combination (√2 * sinh (ρ / 2) ^ 2 * (cosh (ρ / 2) * (cosh (ρ / 2))⁻¹ + 1)) * hi
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨o1, ?_, ?_, (cosh (ρ / 2) * (1 / 2) * cosh (ρ / 2) - sinh (ρ / 2) * (sinh (ρ / 2) * (1 / 2))) / cosh (ρ / 2) ^ 2,
    ?_, ?_⟩
  · rw [CFT.Wigner.conformal_factor, o1, mul_pow, h2]
  · unfold fH
    rw [e, s2, div_eq_mul_inv (sinh (ρ / 2))]
    linear_combination (2 * sinh (ρ / 2) * cosh (ρ / 2)) * hi
  · have l : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) ρ := (hasDerivAt_id' ρ).div_const 2
    have a1 : HasDerivAt (fun s : ℝ => sinh (s / 2)) (cosh (ρ / 2) * (1 / 2)) ρ :=
      HasDerivAt.comp (h₂ := sinh) (h := fun s : ℝ => s / 2) ρ (Real.hasDerivAt_sinh (ρ / 2)) l
    have a2 : HasDerivAt (fun s : ℝ => cosh (s / 2)) (sinh (ρ / 2) * (1 / 2)) ρ :=
      HasDerivAt.comp (h₂ := cosh) (h := fun s : ℝ => s / 2) ρ (Real.hasDerivAt_cosh (ρ / 2)) l
    exact a1.div a2 hc
  · unfold fH
    rw [e, div_eq_mul_inv _ (cosh (ρ / 2) ^ 2), ← inv_pow]
    linear_combination (cosh (ρ / 2) * (cosh (ρ / 2))⁻¹ + 1) * hi + (cosh (ρ / 2) ^ 2 * (cosh (ρ / 2))⁻¹ ^ 2) * h1

/-- V.1（共形対応）の見出し（組立て・重）。開球 |x| < 1 で、g^Q = f_S²Σdx²、g^R = f_H²Σdx²、Ω f_S = f_H とする。
    (1) e_a = f⁻¹∂_a はそれぞれの計量の正規直交枠。
    (2) D_R(Ω⁻¹ψ) = Ω⁻² D_Q ψ。
    (3) 局所解の対応（L² 性や境界条件は含まない）：球の上で微分可能な ψ について、D_R(Ω⁻¹ψ) = 0 ⇔ D_Q ψ = 0。
    (4) |x| = tanh(ρ/2) で Ω² = 2/cos²χ（`metric_pullback` の因子） -/
theorem v1_conformal_headline :
    (∀ x, rr x < 1 → ∀ a b, gm fS x (fr fS a x) (fr fS b x) = dl a b ∧ gm fH x (fr fH a x) (fr fH b x) = dl a b) ∧
    (∀ (ψ : (Fin 3 → ℝ) → Fin 2 → ℂ) (x : Fin 3 → ℝ), rr x < 1 → DifferentiableAt ℝ ψ x →
      dirac (fr fH) (cofr fH) pauliL (fun y => (Om y)⁻¹ • ψ y) x
        = (Om x ^ 2)⁻¹ • dirac (fr fS) (cofr fS) pauliL ψ x) ∧
    (∀ ψ : (Fin 3 → ℝ) → Fin 2 → ℂ, (∀ x, rr x < 1 → DifferentiableAt ℝ ψ x) →
      ((∀ x, rr x < 1 → dirac (fr fH) (cofr fH) pauliL (fun y => (Om y)⁻¹ • ψ y) x = 0) ↔
        ∀ x, rr x < 1 → dirac (fr fS) (cofr fS) pauliL ψ x = 0)) ∧
    ∀ (ρ : ℝ) (y : Fin 3 → ℝ), rr y = (sinh (ρ / 2) / cosh (ρ / 2)) ^ 2 →
      Om y ^ 2 = 2 / cos (CFT.AlphaIV.gd ρ) ^ 2 := by
  refine ⟨fun x hx a b => ⟨fr_orthonormal (fS_pos x).ne' a b, fr_orthonormal ?_ a b⟩,
    fun ψ x hx hψ => dirac_hemisphere_massshell hx hψ, fun ψ hψ => ?_, fun ρ y hy => (Om_sq_radial ρ hy).2.1⟩
  · rw [← Om_fS]
    exact mul_ne_zero (Om_pos hx).ne' (fS_pos x).ne'
  · refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [dirac_hemisphere_massshell hx (hψ x hx), smul_eq_zero]
    exact or_iff_right (inv_ne_zero (pow_ne_zero 2 (Om_pos hx).ne'))

end CFT.FrameDirac
