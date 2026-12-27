/-
  XV.22（5）：ヘッジホッグの場と、一方向の単極子 A³ = cos θ dφ をつなぐゲージ変換。

  ヘッジホッグの場 A = Σ_a dx_a A_a、A_a = −(i/2)((1 − W)/|x|)ε_abk x̂_bτ_k（`TwistDirac.hedge`）を x = s(sin θ cos φ, sin θ sin φ, cos θ) で引き戻し、
  V(θ, φ) = iτ₂e^{iθτ₂/2}e^{iφτ₃/2} ∈ SU(2) で変換する（A′ = VAV⁻¹ − dV·V⁻¹）。V(x̂·τ)V⁻¹ = −τ₃ で、どの W でも
      A′_s = 0、 A′_θ = −(W/2)·iτ₂、 A′_φ = (i/2)cos θ τ₃ − (iW/2)sin θ τ₁。
  W = 0 では A′ = (i/2)cos θ τ₃ dφ。これは XV.22 の二重項のゲージ場 `aD`（iT₃cos θ dφ、T₃ = ±½）である（`aD_eq`）。
  * V は φ → φ + 2π で符号が変わる（中心 −1 の分）。一価で θ = 0 では φ によらない変換は V_N = e^{iφτ₃/2}V（θ = π では φ による）で、W = 0 では A″ = (i/2)(cos θ − 1)τ₃ dφ（`northV`）
  * 共変性：(d + A′)(Vψ) = V(d + A)ψ（`gauge_cov`）
  0 < s、θ と φ は任意の実数（球面の座標としては 0 < θ < π）。
-/
import CFT.Quantum.NeckReductionHeadline
import CFT.Foundations.HypothesisType

namespace CFT.NeckDirac

set_option maxHeartbeats 1000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix

/-! ### 半角の関数 -/

/-- sin(θ/2)、cos(θ/2)、e^{iφ/2}、e^{−iφ/2}（定義） -/
noncomputable def hS (θ : ℝ) : ℂ := ((sin (θ / 2) : ℝ) : ℂ)
noncomputable def hC (θ : ℝ) : ℂ := ((cos (θ / 2) : ℝ) : ℂ)
noncomputable def hE (φ : ℝ) : ℂ := Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)
noncomputable def hF (φ : ℝ) : ℂ := Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I))

theorem half_facts (θ φ : ℝ) : hS θ ^ 2 + hC θ ^ 2 = 1 ∧ hE φ * hF φ = 1 ∧ ((sin θ : ℝ) : ℂ) = 2 * hS θ * hC θ ∧
    ((cos θ : ℝ) : ℂ) = hC θ ^ 2 - hS θ ^ 2 ∧ hE φ ^ 2 = ((cos φ : ℝ) : ℂ) + ((sin φ : ℝ) : ℂ) * Complex.I ∧
    hF φ ^ 2 = ((cos φ : ℝ) : ℂ) - ((sin φ : ℝ) : ℂ) * Complex.I := by
  have h2 : θ = 2 * (θ / 2) := by ring
  have e2 : ∀ z : ℂ, Complex.exp z ^ 2 = Complex.exp (2 * z) := fun z => by rw [two_mul, Complex.exp_add, sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hS hC
    exact_mod_cast sin_sq_add_cos_sq (θ / 2)
  · unfold hE hF
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · unfold hS hC
    have : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by conv_lhs => rw [h2, sin_two_mul]
    rw [this]
    push_cast
    ring
  · unfold hS hC
    have : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by conv_lhs => rw [h2, cos_two_mul']
    rw [this]
    push_cast
    ring
  · unfold hE
    rw [e2, show 2 * (((φ / 2 : ℝ) : ℂ) * Complex.I) = (φ : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  · unfold hF
    rw [e2, show 2 * -(((φ / 2 : ℝ) : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast
    ring

theorem half_deriv (θ φ : ℝ) : HasDerivAt hS (hC θ / 2) θ ∧ HasDerivAt hC (-(hS θ) / 2) θ ∧ HasDerivAt hE (Complex.I / 2 * hE φ) φ ∧
    HasDerivAt hF (-(Complex.I / 2) * hF φ) φ := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := fun t => (hasDerivAt_id' t).div_const 2
  have dc : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ) * Complex.I) (((1 / 2 : ℝ) : ℂ) * Complex.I) φ := (d φ).ofReal_comp.mul_const Complex.I
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((hasDerivAt_sin (θ / 2)).comp θ (d θ)).ofReal_comp).congr_deriv ?_
    unfold hC
    push_cast
    ring
  · refine (((hasDerivAt_cos (θ / 2)).comp θ (d θ)).ofReal_comp).congr_deriv ?_
    unfold hS
    push_cast
    ring
  · refine dc.cexp.congr_deriv ?_
    unfold hE
    push_cast
    ring
  · refine dc.neg.cexp.congr_deriv ?_
    unfold hF
    push_cast
    ring

/-! ### 2×2 行列の道具 -/

theorem m2 {a b c d a' b' c' d' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

theorem sub2 (a b c d a' b' c' d' : ℂ) : !![a, b; c, d] - !![a', b'; c', d'] = !![a - a', b - b'; c - c', d - d'] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem smul2 (k a b c d : ℂ) : k • !![a, b; c, d] = !![k * a, k * b; k * c, k * d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### ヘッジホッグの引き戻し -/

/-- 極座標 x = s(sin θ cos φ, sin θ sin φ, cos θ) と、その偏微分（定義） -/
noncomputable def Xs (s θ φ : ℝ) : Fin 3 → ℝ := ![s * (sin θ * cos φ), s * (sin θ * sin φ), s * cos θ]
noncomputable def Xss (θ φ : ℝ) : Fin 3 → ℝ := ![sin θ * cos φ, sin θ * sin φ, cos θ]
noncomputable def Xst (s θ φ : ℝ) : Fin 3 → ℝ := ![s * (cos θ * cos φ), s * (cos θ * sin φ), s * -sin θ]
noncomputable def Xsp (s θ φ : ℝ) : Fin 3 → ℝ := ![s * (sin θ * -sin φ), s * (sin θ * cos φ), 0]

theorem Xs_deriv (s θ φ : ℝ) (a : Fin 3) : HasDerivAt (fun s => Xs s θ φ a) (Xss θ φ a) s ∧ HasDerivAt (fun θ => Xs s θ φ a) (Xst s θ φ a) θ ∧
    HasDerivAt (fun φ => Xs s θ φ a) (Xsp s θ φ a) φ := by
  have m : ∀ k : ℝ, HasDerivAt (fun s : ℝ => s * k) k s := fun k => ((hasDerivAt_id' s).mul_const k).congr_deriv (one_mul k)
  fin_cases a
  · exact ⟨m _, ((hasDerivAt_sin θ).mul_const _).const_mul s, ((hasDerivAt_cos φ).const_mul _).const_mul s⟩
  · exact ⟨m _, ((hasDerivAt_sin θ).mul_const _).const_mul s, ((hasDerivAt_sin φ).const_mul _).const_mul s⟩
  · exact ⟨m _, (hasDerivAt_cos θ).const_mul s, hasDerivAt_const φ _⟩

theorem nr_Xs {s : ℝ} (hs : 0 < s) (θ φ : ℝ) : nr (Xs s θ φ) = s := by
  have : CFT.FrameDirac.rr (Xs s θ φ) = s ^ 2 := by
    show (s * (sin θ * cos φ)) ^ 2 + (s * (sin θ * sin φ)) ^ 2 + (s * cos θ) ^ 2 = s ^ 2
    linear_combination s ^ 2 * sin θ ^ 2 * sin_sq_add_cos_sq φ + s ^ 2 * sin_sq_add_cos_sq θ
  unfold nr
  rw [this, Real.sqrt_sq hs.le]

/-- 場の値 A(v) = Σ_a v_a A_a（定義） -/
noncomputable def pullG (w : ℝ) (x v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ a, ((v a : ℝ) : ℂ) • hedge w x a

/-- 補題（軽）：`hedA`（XV.21 のゲージ場の 1 形式）は、等スピンの添字への `pullG` の作用 -/
theorem hedA_pull (P W : ℝ → ℝ) (X v : ℝ × (Fin 3 → ℝ)) (Φ : V2 × V2) :
    hedA P W X v Φ = (isoR (pullG (W (P (nr X.2))) X.2 v.2) Φ.1, isoR (pullG (W (P (nr X.2))) X.2 v.2) Φ.2) := by
  have k : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * (pullG (W (P (nr X.2))) X.2 v.2)ᵀ = ∑ a, v.2 a • (M * (hedge (W (P (nr X.2))) X.2 a)ᵀ) := fun M => by
    unfold pullG
    rw [Matrix.transpose_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [hedA_apply, LinearMap.sum_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (k Φ.1).symm
  · rw [Prod.snd_sum]
    exact (k Φ.2).symm

theorem pull_gen (w : ℝ) (x v : Fin 3 → ℝ) (a b c : ℝ) (ha : a = v 1 * (x 2 / nr x) - v 2 * (x 1 / nr x)) (hb : b = v 2 * (x 0 / nr x) - v 0 * (x 2 / nr x))
    (hc : c = v 0 * (x 1 / nr x) - v 1 * (x 0 / nr x)) :
    pullG w x v = ((-Complex.I / 2) * (((1 - w) / nr x : ℝ) : ℂ)) • !![(c : ℂ), (a : ℂ) - Complex.I * b; (a : ℂ) + Complex.I * b, -(c : ℂ)] := by
  rw [ha, hb, hc]
  unfold pullG hedge
  rw [Fin.sum_univ_three, smul2]
  generalize x 0 / nr x = n0
  generalize x 1 / nr x = n1
  generalize x 2 / nr x = n2
  generalize (((1 - w) / nr x : ℝ) : ℂ) = k
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s1, s2, s3] <;> ring

/-- 計算（重）：引き戻した場の成分 A_s = 0、A_θ、A_φ -/
theorem pull_sph (w : ℝ) {s : ℝ} (hs : 0 < s) (θ φ : ℝ) :
    pullG w (Xs s θ φ) (Xss θ φ) = 0 ∧
    pullG w (Xs s θ φ) (Xst s θ φ) = !![0, (1 - w) / 2 * hF φ ^ 2; -(1 - w) / 2 * hE φ ^ 2, 0] ∧
    pullG w (Xs s θ φ) (Xsp s θ φ) = ((-Complex.I / 2) * (1 - w) * (2 * hS θ * hC θ)) •
      !![-(2 * hS θ * hC θ), (hC θ ^ 2 - hS θ ^ 2) * hF φ ^ 2; (hC θ ^ 2 - hS θ ^ 2) * hE φ ^ 2, 2 * hS θ * hC θ] := by
  obtain ⟨-, -, e3, e4, e5, e6⟩ := half_facts θ φ
  have n := nr_Xs hs θ φ
  have s0 := hs.ne'
  have x0 : Xs s θ φ 0 / nr (Xs s θ φ) = sin θ * cos φ := by rw [n]; exact mul_div_cancel_left₀ _ s0
  have x1 : Xs s θ φ 1 / nr (Xs s θ φ) = sin θ * sin φ := by rw [n]; exact mul_div_cancel_left₀ _ s0
  have x2 : Xs s θ φ 2 / nr (Xs s θ φ) = cos θ := by rw [n]; exact mul_div_cancel_left₀ _ s0
  have t := sin_sq_add_cos_sq θ
  have p := sin_sq_add_cos_sq φ
  have hk : (((1 - w) / s : ℝ) : ℂ) * s = 1 - w := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ s0]
    push_cast
    ring
  have I2 := Complex.I_sq
  rw [← e3, ← e4, e5, e6]
  refine ⟨?_, ?_, ?_⟩
  · rw [pull_gen w _ _ 0 0 0 (by rw [x1, x2]; show 0 = sin θ * sin φ * cos θ - cos θ * (sin θ * sin φ); ring)
      (by rw [x0, x2]; show 0 = cos θ * (sin θ * cos φ) - sin θ * cos φ * cos θ; ring)
      (by rw [x0, x1]; show 0 = sin θ * cos φ * (sin θ * sin φ) - sin θ * sin φ * (sin θ * cos φ); ring), smul2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [pull_gen w _ _ (s * sin φ) (s * -cos φ) 0
      (by rw [x1, x2]; show s * sin φ = s * (cos θ * sin φ) * cos θ - s * -sin θ * (sin θ * sin φ); linear_combination -(s * sin φ) * t)
      (by rw [x0, x2]; show s * -cos φ = s * -sin θ * (sin θ * cos φ) - s * (cos θ * cos φ) * cos θ; linear_combination s * cos φ * t)
      (by rw [x0, x1]; show 0 = s * (cos θ * cos φ) * (sin θ * sin φ) - s * (cos θ * sin φ) * (sin θ * cos φ); ring), smul2, n]
    refine m2 ?_ ?_ ?_ ?_
    · push_cast
      ring
    · push_cast at hk ⊢
      linear_combination (-Complex.I / 2 * (Complex.sin φ + Complex.I * Complex.cos φ)) * hk - (1 - (w : ℂ)) / 2 * Complex.cos φ * I2
    · push_cast at hk ⊢
      linear_combination (-Complex.I / 2 * (Complex.sin φ - Complex.I * Complex.cos φ)) * hk + (1 - (w : ℂ)) / 2 * Complex.cos φ * I2
    · push_cast
      ring
  · rw [pull_gen w _ _ (s * (sin θ * cos θ * cos φ)) (s * (sin θ * cos θ * sin φ)) (s * -(sin θ * sin θ))
      (by rw [x1, x2]; show s * (sin θ * cos θ * cos φ) = s * (sin θ * cos φ) * cos θ - 0 * (sin θ * sin φ); ring)
      (by rw [x0, x2]; show s * (sin θ * cos θ * sin φ) = 0 * (sin θ * cos φ) - s * (sin θ * -sin φ) * cos θ; ring)
      (by rw [x0, x1]; show s * -(sin θ * sin θ) = s * (sin θ * -sin φ) * (sin θ * sin φ) - s * (sin θ * cos φ) * (sin θ * cos φ)
          linear_combination s * sin θ ^ 2 * p), smul2, smul2, n]
    refine m2 ?_ ?_ ?_ ?_
    · push_cast at hk ⊢
      linear_combination (Complex.I / 2 * (Complex.sin θ * Complex.sin θ)) * hk
    · push_cast at hk ⊢
      linear_combination (-Complex.I / 2 * (Complex.sin θ * Complex.cos θ * (Complex.cos φ - Complex.I * Complex.sin φ))) * hk
    · push_cast at hk ⊢
      linear_combination (-Complex.I / 2 * (Complex.sin θ * Complex.cos θ * (Complex.cos φ + Complex.I * Complex.sin φ))) * hk
    · push_cast at hk ⊢
      linear_combination (-Complex.I / 2 * (Complex.sin θ * Complex.sin θ)) * hk

/-! ### ゲージ変換 -/

/-- V = iτ₂e^{iθτ₂/2}e^{iφτ₃/2}（定義）と、その偏微分、逆行列 -/
noncomputable def gV (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hS θ * hE φ), hC θ * hF φ; -(hC θ * hE φ), -(hS θ * hF φ)]
noncomputable def gVt (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hC θ * hE φ) / 2, -(hS θ * hF φ) / 2; hS θ * hE φ / 2, -(hC θ * hF φ) / 2]
noncomputable def gVp (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(Complex.I / 2 * (hS θ * hE φ)), -(Complex.I / 2 * (hC θ * hF φ)); -(Complex.I / 2 * (hC θ * hE φ)), Complex.I / 2 * (hS θ * hF φ)]
noncomputable def gVi (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hS θ * hF φ), -(hC θ * hF φ); hC θ * hE φ, -(hS θ * hE φ)]

theorem gV_deriv (θ φ : ℝ) (i j : Fin 2) : HasDerivAt (fun θ => gV θ φ i j) (gVt θ φ i j) θ ∧ HasDerivAt (fun φ => gV θ φ i j) (gVp θ φ i j) φ := by
  obtain ⟨d1, d2, d3, d4⟩ := half_deriv θ φ
  fin_cases i <;> fin_cases j
  · exact ⟨(d1.mul_const _).neg.congr_deriv (by show -(hC θ / 2 * hE φ) = -(hC θ * hE φ) / 2; ring),
      (d3.const_mul _).neg.congr_deriv (by show -(hS θ * (Complex.I / 2 * hE φ)) = -(Complex.I / 2 * (hS θ * hE φ)); ring)⟩
  · exact ⟨(d2.mul_const _).congr_deriv (by show -(hS θ) / 2 * hF φ = -(hS θ * hF φ) / 2; ring),
      (d4.const_mul _).congr_deriv (by show hC θ * (-(Complex.I / 2) * hF φ) = -(Complex.I / 2 * (hC θ * hF φ)); ring)⟩
  · exact ⟨(d2.mul_const _).neg.congr_deriv (by show -(-(hS θ) / 2 * hE φ) = hS θ * hE φ / 2; ring),
      (d3.const_mul _).neg.congr_deriv (by show -(hC θ * (Complex.I / 2 * hE φ)) = -(Complex.I / 2 * (hC θ * hE φ)); ring)⟩
  · exact ⟨(d1.mul_const _).neg.congr_deriv (by show -(hC θ / 2 * hF φ) = -(hC θ * hF φ) / 2; ring),
      (d4.const_mul _).neg.congr_deriv (by show -(hS θ * (-(Complex.I / 2) * hF φ)) = Complex.I / 2 * (hS θ * hF φ); ring)⟩

/-- 定理（中）：V ∈ SU(2) -/
theorem gV_su2 (θ φ : ℝ) : gV θ φ * (gV θ φ)ᴴ = 1 ∧ (gV θ φ)ᴴ * gV θ φ = 1 ∧ (gV θ φ).det = 1 := by
  obtain ⟨h1, h2, -⟩ := half_facts θ φ
  have cS : star (hS θ) = hS θ := Complex.conj_ofReal _
  have cC : star (hC θ) = hC θ := Complex.conj_ofReal _
  have cE : star (hE φ) = hF φ := by
    unfold hE hF
    rw [Complex.star_def, ← Complex.exp_conj, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have cF : star (hF φ) = hE φ := by rw [← cE, star_star]
  have e : (gV θ φ)ᴴ = gVi θ φ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gV, gVi, Matrix.conjTranspose_apply, star_mul', cS, cC, cE, cF, -Complex.star_def, -RCLike.star_def]
  have o : (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1] := Matrix.one_fin_two
  refine ⟨?_, ?_, ?_⟩
  · rw [e, o]
    unfold gV gVi
    rw [Matrix.mul_fin_two]
    exact m2 (by linear_combination hE φ * hF φ * h1 + h2) (by ring) (by ring) (by linear_combination hE φ * hF φ * h1 + h2)
  · rw [e, o]
    unfold gV gVi
    rw [Matrix.mul_fin_two]
    exact m2 (by linear_combination hE φ * hF φ * h1 + h2) (by ring) (by ring) (by linear_combination hE φ * hF φ * h1 + h2)
  · unfold gV
    rw [Matrix.det_fin_two_of]
    linear_combination hE φ * hF φ * h1 + h2

/-- 変換した場 A′_θ、A′_φ（定義） -/
noncomputable def Bt (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(w : ℂ) / 2; (w : ℂ) / 2, 0]
noncomputable def Bp (w θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I / 2 * ((cos θ : ℝ) : ℂ), -(Complex.I * w * ((sin θ : ℝ) : ℂ) / 2); -(Complex.I * w * ((sin θ : ℝ) : ℂ) / 2), -(Complex.I / 2 * ((cos θ : ℝ) : ℂ))]

/-- 定理（重）：A′V = VA − dV（つまり A′ = VAV⁻¹ − dV·V⁻¹） -/
theorem hedge_gauge (w : ℝ) {s : ℝ} (hs : 0 < s) (θ φ : ℝ) :
    gV θ φ * pullG w (Xs s θ φ) (Xss θ φ) = 0 ∧
    Bt w * gV θ φ = gV θ φ * pullG w (Xs s θ φ) (Xst s θ φ) - gVt θ φ ∧
    Bp w θ * gV θ φ = gV θ φ * pullG w (Xs s θ φ) (Xsp s θ φ) - gVp θ φ := by
  obtain ⟨p1, p2, p3⟩ := pull_sph w hs θ φ
  obtain ⟨h1, h2, h3, h4, -, -⟩ := half_facts θ φ
  refine ⟨by rw [p1, Matrix.mul_zero], ?_, ?_⟩
  · rw [p2]
    unfold Bt gV gVt
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, sub2]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (-C * e * ((w : ℂ) - 1) / 2) * h2
    · linear_combination (-S * f * ((w : ℂ) - 1) / 2) * h2
    · linear_combination (S * e * ((w : ℂ) - 1) / 2) * h2
    · linear_combination (-C * f * ((w : ℂ) - 1) / 2) * h2
  · rw [p3, smul2]
    unfold Bp gV gVp
    rw [h3, h4]
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    generalize Complex.I = I
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, sub2]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (-I*S*e*(2*C^2*e*f*w - 2*C^2*e*f - 4*S^2*e*f*w + 4*S^2*e*f + 4*S^2*w - 4*S^2 + 2*e*f*w - 2*e*f - 2*w + 1)/2) * h1
        + (-I*S*e*(S - 1)*(S + 1)*(2*S^2 - 1)*(w - 1)) * h2
    · linear_combination (C*I*f*(2*S^2*e*f*w - 2*S^2*e*f - 4*S^2*w + 4*S^2 + 1)/2) * h1 + (-C*I*S^2*f*(2*S^2 - 1)*(w - 1)) * h2
    · linear_combination (C*I*e*(2*S^2*e*f*w - 2*S^2*e*f - 4*S^2*w + 4*S^2 + 1)/2) * h1 + (-C*I*S^2*e*(2*S^2 - 1)*(w - 1)) * h2
    · linear_combination (I*S*f*(2*C^2*e*f*w - 2*C^2*e*f - 4*S^2*e*f*w + 4*S^2*e*f + 4*S^2*w - 4*S^2 + 2*e*f*w - 2*e*f - 2*w + 1)/2) * h1
        + (I*S*f*(S - 1)*(S + 1)*(2*S^2 - 1)*(w - 1)) * h2

/-- 定理（中）：V は x̂·τ を −τ₃ に回す -/
theorem gV_rotates (θ φ : ℝ) : gV θ φ * xs (sin θ * cos φ) (sin θ * sin φ) (cos θ) = -s3 * gV θ φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := half_facts θ φ
  have he : xs (sin θ * cos φ) (sin θ * sin φ) (cos θ) = !![((cos θ : ℝ) : ℂ), ((sin θ : ℝ) : ℂ) * hF φ ^ 2; ((sin θ : ℝ) : ℂ) * hE φ ^ 2, -((cos θ : ℝ) : ℂ)] := by
    rw [h5, h6]
    unfold xs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s1, s2, s3] <;> ring
  have hs3 : -s3 = !![(-1 : ℂ), 0; 0, 1] := by
    unfold s3
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he, hs3, h3, h4]
  unfold gV
  generalize hS θ = S at *
  generalize hC θ = C at *
  generalize hE φ = e at *
  generalize hF φ = f at *
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  refine m2 ?_ ?_ ?_ ?_
  · linear_combination (S*e*(2*e*f - 1)) * h1 + (-2*S*e*(S - 1)*(S + 1)) * h2
  · linear_combination (-C*f) * h1 + (-2*C*S^2*f) * h2
  · linear_combination (-C*e) * h1 + (-2*C*S^2*e) * h2
  · linear_combination (-S*f*(2*e*f - 1)) * h1 + (2*S*f*(S - 1)*(S + 1)) * h2

/-- 定理（中）：W = 0 の変換した場は、XV.22 の二重項のゲージ場 iT₃cos θ dφ -/
theorem aD_eq (x v : X4) (Φ : Fin 2 → V4) (k : Fin 2) : aD x v Φ k = ∑ j, (((v.2.2 : ℝ) : ℂ) * Bp 0 x.2.1 k j) • Φ j := by
  show (Complex.I * ((qk k * cos x.2.1 * v.2.2 : ℝ) : ℂ)) • Φ k = _
  rw [Fin.sum_univ_two]
  fin_cases k
  · show (Complex.I * ((1 / 2 * cos x.2.1 * v.2.2 : ℝ) : ℂ)) • Φ 0
      = (((v.2.2 : ℝ) : ℂ) * (Complex.I / 2 * ((cos x.2.1 : ℝ) : ℂ))) • Φ 0 + (((v.2.2 : ℝ) : ℂ) * -(Complex.I * ((0 : ℝ) : ℂ) * ((sin x.2.1 : ℝ) : ℂ) / 2)) • Φ 1
    rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, neg_zero, mul_zero, zero_smul, add_zero]
    congr 1
    push_cast
    ring
  · show (Complex.I * ((-(1 / 2) * cos x.2.1 * v.2.2 : ℝ) : ℂ)) • Φ 1
      = (((v.2.2 : ℝ) : ℂ) * -(Complex.I * ((0 : ℝ) : ℂ) * ((sin x.2.1 : ℝ) : ℂ) / 2)) • Φ 0 + (((v.2.2 : ℝ) : ℂ) * -(Complex.I / 2 * ((cos x.2.1 : ℝ) : ℂ))) • Φ 1
    rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, neg_zero, mul_zero, zero_smul, zero_add]
    congr 1
    push_cast
    ring

/-- 定理（中）：共変性 (d + A′)(Vψ) = V(d + A)ψ -/
theorem gauge_cov {V : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {A A' dV : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ} {dψ : Fin 2 → ℂ} {t : ℝ}
    (hV : ∀ i j, HasDerivAt (fun t => V t i j) (dV i j) t) (hψ : ∀ i, HasDerivAt (fun t => ψ t i) (dψ i) t) (h : A' * V t = V t * A - dV) (i : Fin 2) :
    ∃ D : ℂ, HasDerivAt (fun t => (V t *ᵥ ψ t) i) D t ∧ D + (A' *ᵥ (V t *ᵥ ψ t)) i = (V t *ᵥ (dψ + A *ᵥ ψ t)) i := by
  have e : ∀ t, (V t *ᵥ ψ t) i = V t i 0 * ψ t 0 + V t i 1 * ψ t 1 := fun t => by
    show ∑ j, V t i j * ψ t j = _
    exact Fin.sum_univ_two _
  refine ⟨_, (((hV i 0).mul (hψ 0)).add ((hV i 1).mul (hψ 1))).congr_of_eventuallyEq (Filter.Eventually.of_forall e), ?_⟩
  rw [Matrix.mulVec_mulVec, h, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
  have a1 : (dV *ᵥ ψ t) i = dV i 0 * ψ t 0 + dV i 1 * ψ t 1 := by
    show ∑ j, dV i j * ψ t j = _
    exact Fin.sum_univ_two _
  have a2 : (V t *ᵥ dψ) i = V t i 0 * dψ 0 + V t i 1 * dψ 1 := by
    show ∑ j, V t i j * dψ j = _
    exact Fin.sum_univ_two _
  rw [a1, a2]
  ring

/-! ### 一価で、θ = 0 では φ によらない変換 -/

/-- V_N = e^{iφτ₃/2}V（定義）と、その偏微分 -/
noncomputable def nV (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hS θ * hE φ ^ 2), hC θ; -hC θ, -(hS θ * hF φ ^ 2)]
noncomputable def nVt (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hC θ / 2 * hE φ ^ 2), -(hS θ) / 2; hS θ / 2, -(hC θ / 2 * hF φ ^ 2)]
noncomputable def nVp (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(hS θ * (Complex.I * hE φ ^ 2)), 0; 0, hS θ * (Complex.I * hF φ ^ 2)]

theorem nV_deriv (θ φ : ℝ) (i j : Fin 2) : HasDerivAt (fun θ => nV θ φ i j) (nVt θ φ i j) θ ∧ HasDerivAt (fun φ => nV θ φ i j) (nVp θ φ i j) φ := by
  obtain ⟨d1, d2, d3, d4⟩ := half_deriv θ φ
  have q3 : HasDerivAt (fun φ => hE φ ^ 2) (Complex.I * hE φ ^ 2) φ := by
    refine ((d3.mul d3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq _)).congr_deriv ?_
    ring
  have q4 : HasDerivAt (fun φ => hF φ ^ 2) (-(Complex.I * hF φ ^ 2)) φ := by
    refine ((d4.mul d4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => sq _)).congr_deriv ?_
    ring
  fin_cases i <;> fin_cases j
  · exact ⟨(d1.mul_const _).neg, (q3.const_mul _).neg⟩
  · exact ⟨d2, hasDerivAt_const φ _⟩
  · exact ⟨d2.neg.congr_deriv (by show -(-(hS θ) / 2) = hS θ / 2; ring), hasDerivAt_const φ _⟩
  · exact ⟨(d1.mul_const _).neg, (q4.const_mul _).neg.congr_deriv (by show -(hS θ * -(Complex.I * hF φ ^ 2)) = hS θ * (Complex.I * hF φ ^ 2); ring)⟩

/-- 補題（中）：φ → φ + 2π で e^{±iφ/2} は符号を変える -/
theorem half_shift (φ : ℝ) : hE (φ + 2 * π) = -hE φ ∧ hF (φ + 2 * π) = -hF φ := by
  constructor
  · unfold hE
    rw [show (((φ + 2 * π) / 2 : ℝ) : ℂ) * Complex.I = ((φ / 2 : ℝ) : ℂ) * Complex.I + π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]
  · unfold hF
    rw [show -((((φ + 2 * π) / 2 : ℝ) : ℂ) * Complex.I) = -(((φ / 2 : ℝ) : ℂ) * Complex.I) - π * Complex.I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]

/-- 定理（重）：北のゲージ。V_N は一価で北極では φ によらない。W = 0 の場は (i/2)(cos θ − 1)τ₃ dφ になる -/
theorem northV {s : ℝ} (hs : 0 < s) (θ φ : ℝ) :
    nV θ φ = !![hE φ, 0; 0, hF φ] * gV θ φ ∧ nV θ (φ + 2 * π) = nV θ φ ∧ nV 0 φ = nV 0 0 ∧
    0 = nV θ φ * pullG 0 (Xs s θ φ) (Xst s θ φ) - nVt θ φ ∧
    !![Complex.I / 2 * (((cos θ : ℝ) : ℂ) - 1), 0; 0, -(Complex.I / 2 * (((cos θ : ℝ) : ℂ) - 1))] * nV θ φ
      = nV θ φ * pullG 0 (Xs s θ φ) (Xsp s θ φ) - nVp θ φ := by
  obtain ⟨-, p2, p3⟩ := pull_sph 0 hs θ φ
  obtain ⟨h1, h2, h3, h4, -, -⟩ := half_facts θ φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold nV gV
    rw [Matrix.mul_fin_two]
    exact m2 (by ring) (by linear_combination -(hC θ) * h2) (by linear_combination hC θ * h2) (by ring)
  · unfold nV
    rw [(half_shift φ).1, (half_shift φ).2, neg_sq, neg_sq]
  · have z : hS 0 = 0 := by
      unfold hS
      rw [zero_div, sin_zero, Complex.ofReal_zero]
    unfold nV
    rw [z]
    exact m2 (by ring) rfl rfl (by ring)
  · rw [p2, Complex.ofReal_zero, show (0 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 0, 0] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    unfold nV nVt
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    rw [Matrix.mul_fin_two, sub2]
    refine m2 ?_ ?_ ?_ ?_
    · ring
    · linear_combination (S*(e*f + 1)/2) * h2
    · linear_combination (-S*(e*f + 1)/2) * h2
    · ring
  · rw [p3, smul2, Complex.ofReal_zero, h4]
    unfold nV nVp
    generalize hS θ = S at *
    generalize hC θ = C at *
    generalize hE φ = e at *
    generalize hF φ = f at *
    generalize Complex.I = I
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, sub2]
    refine m2 ?_ ?_ ?_ ?_
    · linear_combination (I*S*e^2*(2*C^2 + 1)/2) * h1
    · linear_combination (-C*I*(2*S^2*e^2*f^2 - 4*S^2 - 1)/2) * h1 + (C*I*S^2*(2*S^2 - 1)*(e*f + 1)) * h2
    · linear_combination (-C*I*(2*S^2*e^2*f^2 - 4*S^2 - 1)/2) * h1 + (C*I*S^2*(2*S^2 - 1)*(e*f + 1)) * h2
    · linear_combination (-I*S*f^2*(2*C^2 + 1)/2) * h1

/-- XV.22（組立て定理・重）：ヘッジホッグの W = 0 の場と、一方向の単極子の場 A³ = cos θ dφ は、0 < θ < π でゲージ変換で移り合う（極では代数の等式）。
    場の変換だけで、Dirac 作用素どうしの対応（直交座標の枠から球面の枠へのスピンの回転）は含まない。時間成分はどちらの場でも 0。
    s > 0、θ、φ は任意の実数とする。
    (1) V(θ, φ) ∈ SU(2) で、x̂·τ を −τ₃ に回す
    (2) `Xss`・`Xst`・`Xsp` は極座標 `Xs` の偏微分、`gVt`・`gVp` は V の偏微分
    (3) どの W でも A′ = VAV⁻¹ − dV·V⁻¹ は A′_s = 0、A′_θ = `Bt W`、A′_φ = `Bp W θ`（A は `pullG`。`hedA` の引き戻しとの一致は `hedA_pull`、
        共変性は `gauge_cov`、どちらも別の定理）
    (4) W = 0 の A′ は、XV.22 の二重項のゲージ場 iT₃cos θ dφ（`aD`）
    (5) V は φ → φ + 2π で符号を変える。一価で θ = 0 では φ によらない V_N = e^{iφτ₃/2}V では、W = 0 の場は (i/2)(cos θ − 1)τ₃ dφ -/
theorem xv22_hedgehog_gauge {s : ℝ} (hs : 0 < s) (θ φ : ℝ) :
    ((gV θ φ * (gV θ φ)ᴴ = 1 ∧ (gV θ φ)ᴴ * gV θ φ = 1 ∧ (gV θ φ).det = 1) ∧
      gV θ φ * xs (sin θ * cos φ) (sin θ * sin φ) (cos θ) = -s3 * gV θ φ) ∧
    ((∀ a, HasDerivAt (fun s => Xs s θ φ a) (Xss θ φ a) s ∧ HasDerivAt (fun θ => Xs s θ φ a) (Xst s θ φ a) θ ∧
        HasDerivAt (fun φ => Xs s θ φ a) (Xsp s θ φ a) φ) ∧
      ∀ i j, HasDerivAt (fun θ => gV θ φ i j) (gVt θ φ i j) θ ∧ HasDerivAt (fun φ => gV θ φ i j) (gVp θ φ i j) φ) ∧
    (∀ w : ℝ, gV θ φ * pullG w (Xs s θ φ) (Xss θ φ) = 0 ∧
      Bt w * gV θ φ = gV θ φ * pullG w (Xs s θ φ) (Xst s θ φ) - gVt θ φ ∧
      Bp w θ * gV θ φ = gV θ φ * pullG w (Xs s θ φ) (Xsp s θ φ) - gVp θ φ) ∧
    (Bt 0 = 0 ∧ ∀ (x v : X4) (Φ : Fin 2 → V4) (k : Fin 2), aD x v Φ k = ∑ j, (((v.2.2 : ℝ) : ℂ) * Bp 0 x.2.1 k j) • Φ j) ∧
    (gV θ (φ + 2 * π) = -gV θ φ ∧ nV θ φ = !![hE φ, 0; 0, hF φ] * gV θ φ ∧ nV θ (φ + 2 * π) = nV θ φ ∧ nV 0 φ = nV 0 0 ∧
      0 = nV θ φ * pullG 0 (Xs s θ φ) (Xst s θ φ) - nVt θ φ ∧
      !![Complex.I / 2 * (((cos θ : ℝ) : ℂ) - 1), 0; 0, -(Complex.I / 2 * (((cos θ : ℝ) : ℂ) - 1))] * nV θ φ
        = nV θ φ * pullG 0 (Xs s θ φ) (Xsp s θ φ) - nVp θ φ) := by
  refine ⟨⟨gV_su2 θ φ, gV_rotates θ φ⟩, ⟨Xs_deriv s θ φ, gV_deriv θ φ⟩, fun w => hedge_gauge w hs θ φ, ⟨?_, aD_eq⟩, ?_, northV hs θ φ⟩
  · unfold Bt
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · unfold gV
    rw [(half_shift φ).1, (half_shift φ).2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- 仮定をみたす例 -/
theorem xv22_hedgehog_gauge_nonempty : hyp% xv22_hedgehog_gauge :=
  ⟨⟨1, one_pos, 1, 0, trivial⟩, ⟨1, one_pos, 1, 0, 0, trivial⟩, ⟨1, one_pos, 1, 0, 0, 0, trivial⟩, ⟨1, one_pos, 1, 0, 0, trivial⟩,
    ⟨1, one_pos, 1, 0, 0, 0, 0, 0, trivial⟩⟩

end CFT.NeckDirac
