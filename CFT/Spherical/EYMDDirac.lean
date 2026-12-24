/-
  XV.27（4）：計量 −2e^ω du dv + r²dΩ² の上の、SU(2) の 2 重項の質量のない 4 次元の Dirac 場。

  場 Ψ は V4 = ℂ² ⊗ ℂ² ⊗ ℂ²（カイラリティ、スピン、アイソスピン）に値をとる。Ψ = (ψ₁, ψ₂) と書く。
    γ⁰(ψ₁, ψ₂) = (−ψ₂, ψ₁)、 γ^i(ψ₁, ψ₂) = (σ_iψ₂, σ_iψ₁)、 γ^aγ^b + γ^bγ^a = 2η^ab（η = diag(−1, 1, 1, 1)、`gam_clifford`）
    ゲージ場の作用 D = d + A、A = −(i/2)A^a τ_a（`gaugeA`、A^a は `YMAnsatz.ymA`：W τ₁dθ + W sin θ τ₂dφ + cos θ τ₃dφ）
    正規直交枠（`fr`、`fr_orthonormal`）：f = e^{−ω/2}/√2 として
      e₀ = f(∂_u + ∂_v)、 e₁ = r⁻¹∂_θ、 e₂ = (r sin θ)⁻¹∂_φ、 e₃ = f(∂_v − ∂_u)
    Dirac 作用素は `LorentzDirac.ldirac`（スピン接続は枠の交換子から計算したもの）。Dirac 方程式は DΨ = 0。
  球対称な場：ψ₁ = P e₊₋ − Q e₋₊、ψ₂ = Q e₊₋ + P e₋₊（`pack`）。e₊₋ はスピン上・アイソスピン下（動径の向き）。
    e₊₋ − e₋₊ = ε、e₊₋ + e₋₊ = σ₃ε なので、XV.21 の ansatz（ε と (x̂·σ)ε）と同じ種類の組
    （x̂ を第 3 軸にしたゲージ。XV.21 の形に直すには、カイラリティの入れ替えと τ₃ のまわりの 90° のゲージ回転が要る。定理にはしていない）。
    P = c r⁻¹e^{−ω/4} a(u, v)、Q = c r⁻¹e^{−ω/4} b(u, v)。
  結果：
  * `cov_ansatz`：共変微分 D_aΨ の表。
  * `dirac_iff`：DΨ = 0 ⇔ a_v = −iμb、b_u = −iμa、μ = Wν、ν = e^{ω/2}/(√2 r)。ν の形はここで出る（仮定ではない）。
-/
import CFT.Spherical.EYMDYangMills
import CFT.Quantum.LorentzFrameDirac

namespace CFT.EYMD -- 4 次元の Dirac 場（XV.27、鍵 K2）

open Real Set Filter Topology CFT.FrameDirac CFT.LorentzDirac

/-- 場の値の空間 ℂ² ⊗ ℂ² ⊗ ℂ²（カイラリティ、スピン、アイソスピン） -/
abbrev V4 := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- 成分を並べた元（定義） -/
def mk8 (a b c d e f g h : ℂ) : V4 := ![![![a, b], ![c, d]], ![![e, f], ![g, h]]]

/-- 補題（軽）：`mk8` の成分 -/
theorem mk8_c (a b c d e f g h : ℂ) : mk8 a b c d e f g h 0 0 0 = a ∧ mk8 a b c d e f g h 0 0 1 = b ∧
    mk8 a b c d e f g h 0 1 0 = c ∧ mk8 a b c d e f g h 0 1 1 = d ∧ mk8 a b c d e f g h 1 0 0 = e ∧
    mk8 a b c d e f g h 1 0 1 = f ∧ mk8 a b c d e f g h 1 1 0 = g ∧ mk8 a b c d e f g h 1 1 1 = h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 補題（軽）：8 成分が等しければ等しい -/
theorem ext8 {M N : V4} (h0 : M 0 0 0 = N 0 0 0) (h1 : M 0 0 1 = N 0 0 1) (h2 : M 0 1 0 = N 0 1 0) (h3 : M 0 1 1 = N 0 1 1)
    (h4 : M 1 0 0 = N 1 0 0) (h5 : M 1 0 1 = N 1 0 1) (h6 : M 1 1 0 = N 1 1 0) (h7 : M 1 1 1 = N 1 1 1) : M = N := by
  funext c i j
  fin_cases c <;> fin_cases i <;> fin_cases j
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### γ 行列とアイソスピン -/

/-- 計量の符号 η = diag(−1, 1, 1, 1)（定義） -/
def sg : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- γ 行列の作用（定義）：γ⁰(ψ₁, ψ₂) = (−ψ₂, ψ₁)、γ^i(ψ₁, ψ₂) = (σ_iψ₂, σ_iψ₁) -/
noncomputable def gf : Fin 4 → V4 → V4 :=
  ![fun M => mk8 (-M 1 0 0) (-M 1 0 1) (-M 1 1 0) (-M 1 1 1) (M 0 0 0) (M 0 0 1) (M 0 1 0) (M 0 1 1),
    fun M => mk8 (M 1 1 0) (M 1 1 1) (M 1 0 0) (M 1 0 1) (M 0 1 0) (M 0 1 1) (M 0 0 0) (M 0 0 1),
    fun M => mk8 (-Complex.I * M 1 1 0) (-Complex.I * M 1 1 1) (Complex.I * M 1 0 0) (Complex.I * M 1 0 1)
      (-Complex.I * M 0 1 0) (-Complex.I * M 0 1 1) (Complex.I * M 0 0 0) (Complex.I * M 0 0 1),
    fun M => mk8 (M 1 0 0) (M 1 0 1) (-M 1 1 0) (-M 1 1 1) (M 0 0 0) (M 0 0 1) (-M 0 1 0) (-M 0 1 1)]

/-- アイソスピンの作用 τ_a（定義、`tf 0 = τ₁`、`tf 1 = τ₂`、`tf 2 = τ₃`） -/
noncomputable def tf : Fin 3 → V4 → V4 :=
  ![fun M => mk8 (M 0 0 1) (M 0 0 0) (M 0 1 1) (M 0 1 0) (M 1 0 1) (M 1 0 0) (M 1 1 1) (M 1 1 0),
    fun M => mk8 (-Complex.I * M 0 0 1) (Complex.I * M 0 0 0) (-Complex.I * M 0 1 1) (Complex.I * M 0 1 0)
      (-Complex.I * M 1 0 1) (Complex.I * M 1 0 0) (-Complex.I * M 1 1 1) (Complex.I * M 1 1 0),
    fun M => mk8 (M 0 0 0) (-M 0 0 1) (M 0 1 0) (-M 0 1 1) (M 1 0 0) (-M 1 0 1) (M 1 1 0) (-M 1 1 1)]

/-- 補題（軽）：`gf`・`tf` の成分の式 -/
theorem gf_eq (M : V4) : gf 0 M = mk8 (-M 1 0 0) (-M 1 0 1) (-M 1 1 0) (-M 1 1 1) (M 0 0 0) (M 0 0 1) (M 0 1 0) (M 0 1 1) ∧
    gf 1 M = mk8 (M 1 1 0) (M 1 1 1) (M 1 0 0) (M 1 0 1) (M 0 1 0) (M 0 1 1) (M 0 0 0) (M 0 0 1) ∧
    gf 2 M = mk8 (-Complex.I * M 1 1 0) (-Complex.I * M 1 1 1) (Complex.I * M 1 0 0) (Complex.I * M 1 0 1)
      (-Complex.I * M 0 1 0) (-Complex.I * M 0 1 1) (Complex.I * M 0 0 0) (Complex.I * M 0 0 1) ∧
    gf 3 M = mk8 (M 1 0 0) (M 1 0 1) (-M 1 1 0) (-M 1 1 1) (M 0 0 0) (M 0 0 1) (-M 0 1 0) (-M 0 1 1) := ⟨rfl, rfl, rfl, rfl⟩

/-- 補題（軽）：`tf` の成分の式 -/
theorem tf_eq (M : V4) : tf 0 M = mk8 (M 0 0 1) (M 0 0 0) (M 0 1 1) (M 0 1 0) (M 1 0 1) (M 1 0 0) (M 1 1 1) (M 1 1 0) ∧
    tf 1 M = mk8 (-Complex.I * M 0 0 1) (Complex.I * M 0 0 0) (-Complex.I * M 0 1 1) (Complex.I * M 0 1 0)
      (-Complex.I * M 1 0 1) (Complex.I * M 1 0 0) (-Complex.I * M 1 1 1) (Complex.I * M 1 1 0) ∧
    tf 2 M = mk8 (M 0 0 0) (-M 0 0 1) (M 0 1 0) (-M 0 1 1) (M 1 0 0) (-M 1 0 1) (M 1 1 0) (-M 1 1 1) := ⟨rfl, rfl, rfl⟩

/-- 補題（中）：`gf` は加法的で、実数倍と交換する -/
theorem gf_lin : ∀ k, (∀ M N : V4, gf k (M + N) = gf k M + gf k N) ∧ ∀ (c : ℝ) (M : V4), gf k (c • M) = c • gf k M := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine ⟨fun M N => ?_, fun c M => ?_⟩ <;>
    simp only [gf_eq] <;> refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mk8_c, Pi.add_apply, Pi.smul_apply, Complex.real_smul] <;> ring1

/-- 補題（中）：`tf` は加法的で、実数倍と交換する -/
theorem tf_lin : ∀ k, (∀ M N : V4, tf k (M + N) = tf k M + tf k N) ∧ ∀ (c : ℝ) (M : V4), tf k (c • M) = c • tf k M := by
  refine all3 ?_ ?_ ?_ <;> refine ⟨fun M N => ?_, fun c M => ?_⟩ <;>
    simp only [tf_eq] <;> refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mk8_c, Pi.add_apply, Pi.smul_apply, Complex.real_smul] <;> ring1

/-- γ 行列（定義、実線形写像） -/
noncomputable def gam (k : Fin 4) : V4 →ₗ[ℝ] V4 where
  toFun := gf k
  map_add' := (gf_lin k).1
  map_smul' := (gf_lin k).2

/-- ゲージ場の生成子 M ↦ −(i/2)τ_aM（定義、実線形写像） -/
noncomputable def gen (a : Fin 3) : V4 →ₗ[ℝ] V4 where
  toFun M := (-(Complex.I / 2)) • tf a M
  map_add' M N := by
    show (-(Complex.I / 2)) • tf a (M + N) = (-(Complex.I / 2)) • tf a M + (-(Complex.I / 2)) • tf a N
    rw [(tf_lin a).1, smul_add]
  map_smul' c M := by
    show (-(Complex.I / 2)) • tf a (c • M) = c • ((-(Complex.I / 2)) • tf a M)
    rw [(tf_lin a).2, smul_comm]

/-- 補題（軽）：`gam` は `gf` -/
theorem gam_apply (k : Fin 4) (M : V4) : gam k M = gf k M := rfl

/-- 補題（軽）：`gen` の式 -/
theorem gen_apply (a : Fin 3) (M : V4) : gen a M = (-(Complex.I / 2)) • tf a M := rfl

/-- 補題（軽）：Fin 4 の δ の表 -/
theorem dl_tab : ∀ a b : Fin 4, dl a b = (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℝ) a b := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [dl]

/-- 定理（中）：Clifford の関係 γ^aγ^b + γ^bγ^a = 2η^ab -/
theorem gam_clifford : ∀ (a b : Fin 4) (M : V4), gam a (gam b M) + gam b (gam a M) = (2 * (sg a * dl a b)) • M := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [gam_apply, dl_tab]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> intro M <;> simp only [gf_eq] <;>
    refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mk8_c, Pi.add_apply, Pi.smul_apply, Complex.real_smul, sg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
    push_cast <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

set_option maxHeartbeats 0 in
/-- 定理（中）：アイソスピンの代数 [T_a, T_b] = Σ ε_abc T_c（T_a = −(i/2)τ_a）。T_a は γ 行列と交換する -/
theorem gen_algebra : (∀ (a b : Fin 3) (M : V4), gen a (gen b M) - gen b (gen a M) = ∑ c, CFT.YMAnsatz.eps a b c • gen c M) ∧
    ∀ (k : Fin 4) (a : Fin 3) (M : V4), gam k (gen a M) = gen a (gam k M) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  constructor
  · simp only [gen_apply, Fin.sum_univ_three]
    refine all3 ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> intro M <;> simp only [tf_eq, CFT.YMAnsatz.eps] <;>
      refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mk8_c, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
      push_cast <;> first | ring1 | (ring_nf; simp only [Complex.I_sq, hI3]; ring1)
  · simp only [gen_apply, gam_apply]
    refine all4 ?_ ?_ ?_ ?_ <;> refine all3 ?_ ?_ ?_ <;> intro M <;> simp only [gf_eq, tf_eq] <;>
      refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mk8_c, Pi.smul_apply, smul_eq_mul] <;> ring1

/-! ### ゲージ場 -/

/-- ゲージ場 A = Σ_a A^a_μdx^μ T_a（定義、T_a = −(i/2)τ_a、A^a_μ は `gA`） -/
noncomputable def gaugeA (W : ℝ × ℝ → ℝ) (x : X4) : X4 →ₗ[ℝ] V4 →ₗ[ℝ] V4 :=
  ∑ a, (∑ μ, gA W x a μ • (LinearMap.proj μ : X4 →ₗ[ℝ] ℝ)).smulRight (gen a)

/-- 補題（軽）：`gaugeA` の値 -/
theorem gaugeA_apply (W : ℝ × ℝ → ℝ) (x t : X4) (M : V4) :
    gaugeA W x t M = ∑ a, (∑ μ, gA W x a μ * t μ) • gen a M := by
  unfold gaugeA
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

/-! ### 正規直交枠 -/

/-- f = e^{−ω/2}/√2（定義） -/
noncomputable def fF (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := (√2)⁻¹ * Real.exp (-(1 / 2) * w q)

/-- 1/r（定義） -/
noncomputable def fR (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := (r q)⁻¹

/-- 補題（軽）：f > 0、2Ωf² = 1、√2 f = e^{−ω/2} -/
theorem fF_facts (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : 0 < fF w q ∧ 2 * Om w q * fF w q ^ 2 = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨mul_pos (inv_pos.mpr h0) (Real.exp_pos _), ?_⟩
  have e : Real.exp (w q) * Real.exp (-(1 / 2) * w q) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [show w q + ((2 : ℕ) : ℝ) * (-(1 / 2) * w q) = 0 by
      push_cast
      ring1, Real.exp_zero]
  unfold fF Om
  rw [mul_pow, inv_pow, h2]
  linear_combination e

/-- 枠の係数の (u, v) の部分（定義） -/
noncomputable def cfH (r w : ℝ × ℝ → ℝ) : Fin 4 → ℝ × ℝ → ℝ := ![fF w, fR r, fR r, fF w]

/-- 枠の係数の θ の部分（定義） -/
noncomputable def cfK : Fin 4 → ℝ → ℝ := ![k1, k1, kin, k1]

/-- 枠の係数（定義）：f、1/r、1/(r sin θ)、f -/
noncomputable def cf (r w : ℝ × ℝ → ℝ) (a : Fin 4) (y : X4) : ℝ := sep (cfH r w a) (cfK a) y

/-- 枠の向き（定義）：∂_u + ∂_v、∂_θ、∂_φ、∂_v − ∂_u -/
def Ev : Fin 4 → X4 := ![![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 1, 0, 0]]

/-- 座標 1-形式 dx^μ（定義） -/
noncomputable def dx (μ : Fin 4) : X4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ

/-- `Ev` の双対（定義） -/
noncomputable def Ec : Fin 4 → X4 →L[ℝ] ℝ := ![(1 / 2 : ℝ) • (dx 0 + dx 1), dx 2, dx 3, (1 / 2 : ℝ) • (dx 1 - dx 0)]

/-- 正規直交枠 e_a（定義） -/
noncomputable def fr (r w : ℝ × ℝ → ℝ) (a : Fin 4) (y : X4) : X4 := cf r w a y • Ev a

/-- 双対の枠 θ^k（定義） -/
noncomputable def cofr (r w : ℝ × ℝ → ℝ) (k : Fin 4) (y : X4) : X4 →L[ℝ] ℝ := (cf r w k y)⁻¹ • Ec k

/-- 補題（軽）：`Ec` は `Ev` の双対 -/
theorem Ec_Ev : ∀ k a, Ec k (Ev a) = dl k a := by
  intro k a
  rw [dl_tab]
  fin_cases k <;> fin_cases a <;> simp [Ec, Ev, dx] <;> norm_num

/-- 補題（軽）：枠の係数は 0 でない。仮定：r ≠ 0、sin θ ≠ 0 -/
theorem cf_ne {r : ℝ × ℝ → ℝ} (w : ℝ × ℝ → ℝ) {x : X4} (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ a, cf r w a x ≠ 0 := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hf : fF w (uv x) ≠ 0 := (fF_facts w _).1.ne'
  exact all4 (mul_ne_zero hf h1) (mul_ne_zero (inv_ne_zero hr0) h1) (mul_ne_zero (inv_ne_zero hr0) (inv_ne_zero hs))
    (mul_ne_zero hf h1)

/-- 定理（中）：θ^k(e_a) = δ_ka。仮定：r ≠ 0、sin θ ≠ 0 -/
theorem cofr_fr {r w : ℝ × ℝ → ℝ} {x : X4} (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (k a : Fin 4) :
    cofr r w k x (fr r w a x) = dl k a := by
  unfold cofr fr
  rw [ContinuousLinearMap.smul_apply, map_smul, Ec_Ev, smul_eq_mul, smul_eq_mul]
  by_cases h : k = a
  · rw [h, ← mul_assoc, inv_mul_cancel₀ (cf_ne w hr0 hs a), one_mul]
  · have h0 : dl k a = 0 := if_neg h
    rw [h0, mul_zero, mul_zero]

set_option maxHeartbeats 0 in
/-- 定理（中）：枠は計量 `gm` について正規直交 g(e_a, e_b) = η_ab。仮定：r ≠ 0、sin θ ≠ 0 -/
theorem fr_orthonormal {r w : ℝ × ℝ → ℝ} {x : X4} (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ a b, ∑ i, ∑ j, gm r w x i j * fr r w a x i * fr r w b x j = sg a * dl a b := by
  obtain ⟨-, hf⟩ := fF_facts w (uv x)
  simp only [dl_tab, fr, cf, sep, Pi.smul_apply, smul_eq_mul]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, gm, cfH, cfK, Ev, sg, k1, kin, fR,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]) <;>
    first | done | (field_simp; done) | (field_simp; ring1) | linear_combination hf | linear_combination (-1 : ℝ) * hf | ring1

/-! ### スピン接続 -/

/-- 補題（中）：定数の枠に関数を掛けた枠 c_aE_a の構造関数 -/
theorem strc_scaled {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq ι] {c : ι → X → ℝ} {E : ι → X}
    {Es : ι → X →L[ℝ] ℝ} (hd : ∀ k a, Es k (E a) = dl k a) {x : X} (hc : ∀ a, DifferentiableAt ℝ (c a) x) (a b k : ι) :
    strc (fun a y => c a y • E a) (fun k y => (c k y)⁻¹ • Es k) a b k x
      = (c k x)⁻¹ * (fderiv ℝ (c b) x (c a x • E a) * dl k b - fderiv ℝ (c a) x (c b x • E b) * dl k a) := by
  have F : ∀ b, fderiv ℝ (fun y => c b y • E b) x = (fderiv ℝ (c b) x).smulRight (E b) := fun b =>
    ((hc b).hasFDerivAt.smul_const (E b)).fderiv
  unfold strc bracket
  simp only [F]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_sub,
    map_smul (Es k), map_smul (Es k), hd, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- `cfH` の ∂_u の値（定義） -/
noncomputable def cfHu (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2) * du w p * fF w p, -(du r p * fR r p ^ 2), -(du r p * fR r p ^ 2), -(1 / 2) * du w p * fF w p]

/-- `cfH` の ∂_v の値（定義） -/
noncomputable def cfHv (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2) * dv w p * fF w p, -(dv r p * fR r p ^ 2), -(dv r p * fR r p ^ 2), -(1 / 2) * dv w p * fF w p]

/-- `cfK` の微分の値（定義） -/
noncomputable def cfKd (θ : ℝ) : Fin 4 → ℝ := ![0, 0, din θ, 0]

/-- 補題（中）：枠の係数の実際の偏微分。仮定：r, ω は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem cf_pd {r w : ℝ × ℝ → ℝ} {x : X4} (hr : DifferentiableAt ℝ r (uv x)) (hw : DifferentiableAt ℝ w (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) (a : Fin 4) : DifferentiableAt ℝ (cf r w a) x ∧
    ∀ μ, pd μ (cf r w a) x = (![cfHu r w (uv x) a * cfK a (x 2), cfHv r w (uv x) a * cfK a (x 2),
      cfH r w a (uv x) * cfKd (x 2) a, 0] : Fin 4 → ℝ) μ := by
  have hF : D1 (fF w) (uv x) (-(1 / 2) * du w (uv x) * fF w (uv x)) (-(1 / 2) * dv w (uv x) * fF w (uv x)) :=
    ((D1.const ((√2)⁻¹ : ℝ) (uv x)).mul ((D1.const (-(1 / 2) : ℝ) (uv x)).mul (D1.of_diff hw)).exp).congr
      (by
        unfold fF
        ring1)
      (by
        unfold fF
        ring1)
  have hR : D1 (fR r) (uv x) (-(du r (uv x) * fR r (uv x) ^ 2)) (-(dv r (uv x) * fR r (uv x) ^ 2)) :=
    ((D1.of_diff hr).inv hr0).congr
      (by
        unfold fR
        rw [inv_pow]
        ring1)
      (by
        unfold fR
        rw [inv_pow]
        ring1)
  have H : ∀ a, D1 (cfH r w a) (uv x) (cfHu r w (uv x) a) (cfHv r w (uv x) a) := all4 hF hR hR hF
  have h1 : HasDerivAt k1 0 (x 2) := hasDerivAt_const _ 1
  have hin : HasDerivAt kin (din (x 2)) (x 2) := (hasDerivAt_inv hs).comp (x 2) (Real.hasDerivAt_sin (x 2))
  have K : ∀ a, HasDerivAt (cfK a) (cfKd (x 2) a) (x 2) := all4 h1 h1 hin h1
  exact pd_sep (H a) (K a)

/-- 補題（中）：枠の方向の微分 -/
theorem fr_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r w : ℝ × ℝ → ℝ) (f : X4 → E) (x : X4) (a : Fin 4) :
    fderiv ℝ f x (fr r w a x) = cf r w a x • ∑ μ, Ev a μ • pd μ f x := by
  unfold fr
  rw [map_smul, fderiv_expand]

/-- スピン接続の表 ω_abk（定義）：f = e^{−ω/2}/√2、k = 1/r、t = cos θ/sin θ -/
noncomputable def wT (f k t r1 r2 w1 w2 : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, f * (w2 - w1) / 2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-(f * (w2 - w1) / 2), 0, 0, 0]],
    ![![0, f * (r1 + r2) * k, 0, 0], ![-(f * (r1 + r2) * k), 0, 0, -(f * (r2 - r1) * k)], ![0, 0, 0, 0], ![0, f * (r2 - r1) * k, 0, 0]],
    ![![0, 0, f * (r1 + r2) * k, 0], ![0, 0, t * k, 0], ![-(f * (r1 + r2) * k), -(t * k), 0, -(f * (r2 - r1) * k)], ![0, 0, f * (r2 - r1) * k, 0]],
    ![![0, 0, 0, f * (w1 + w2) / 2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-(f * (w1 + w2) / 2), 0, 0, 0]]]

set_option maxHeartbeats 0 in
/-- 定理（重）：枠から計算したスピン接続の 64 成分。仮定：r, ω は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem lconn_null {r w : ℝ × ℝ → ℝ} {x : X4} (hr : DifferentiableAt ℝ r (uv x)) (hw : DifferentiableAt ℝ w (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) : ∀ a b k, lconn sg (fr r w) (cofr r w) a b k x
      = wT (fF w (uv x)) (r (uv x))⁻¹ (kct (x 2)) (du r (uv x)) (dv r (uv x)) (du w (uv x)) (dv w (uv x)) a b k := by
  have hf0 : fF w (uv x) ≠ 0 := (fF_facts w _).1.ne'
  have S : ∀ a b k, strc (fr r w) (cofr r w) a b k x
      = (cf r w k x)⁻¹ * (fderiv ℝ (cf r w b) x (cf r w a x • Ev a) * dl k b - fderiv ℝ (cf r w a) x (cf r w b x • Ev b) * dl k a) :=
    fun a b k => strc_scaled (c := cf r w) Ec_Ev (fun a => (cf_pd hr hw hr0 hs a).1) a b k
  have D : ∀ a b, fderiv ℝ (cf r w b) x (cf r w a x • Ev a) = cf r w a x * ∑ μ, Ev a μ * (![cfHu r w (uv x) b * cfK b (x 2),
      cfHv r w (uv x) b * cfK b (x 2), cfH r w b (uv x) * cfKd (x 2) b, 0] : Fin 4 → ℝ) μ := by
    intro a b
    rw [map_smul, fderiv_expand, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun μ _ => by rw [(cf_pd hr hw hr0 hs b).2 μ, smul_eq_mul]
  unfold lconn
  simp only [S, D]
  simp only [dl_tab, cf, sep, Fin.sum_univ_four]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [cfH, cfK, cfHu, cfHv, cfKd, Ev, sg, wT, k1, kin, din, kct, fR,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero, sub_self]) <;>
    first | done | (field_simp; ring1) | (field_simp; done) | ring1

/-! ### 球対称な場 -/

/-- 球対称な場の形（定義）：ψ₁ = P e₊₋ − Q e₋₊、ψ₂ = Q e₊₋ + P e₋₊ -/
def pack (P Q : ℂ) : V4 := mk8 0 P (-Q) 0 0 Q P 0

/-- 補題（中）：`pack` の二つのカイラリティは ε = iσ₂ と σ₃ε の組み合わせ（XV.21 の ansatz とは、カイラリティの入れ替えとゲージ回転の分だけ違う）：
    ψ₁ = ((P + Q)/2)ε + ((P − Q)/2)σ₃ε、ψ₂ = ((Q − P)/2)ε + ((P + Q)/2)σ₃ε -/
theorem pack_singlet (P Q : ℂ) :
    pack P Q 0 = ((P + Q) / 2) • ![![0, 1], ![-1, 0]] + ((P - Q) / 2) • ![![0, 1], ![1, 0]] ∧
    pack P Q 1 = ((Q - P) / 2) • ![![0, 1], ![-1, 0]] + ((P + Q) / 2) • ![![0, 1], ![1, 0]] := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;> simp [pack, mk8] <;> ring1

/-- 補題（軽）：`pack` は (P, Q) について線形 -/
theorem pack_eq (P Q : ℂ) : pack P Q = P • pack 1 0 + Q • pack 0 1 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [pack, mk8_c, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring1

/-- 補題（中）：`pack` と微分 -/
theorem pack_D1 {P Q : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {P1 P2 Q1 Q2 : ℂ} (hP : D1 P p P1 P2) (hQ : D1 Q p Q1 Q2) :
    D1 (fun q => pack (P q) (Q q)) p (pack P1 Q1) (pack P2 Q2) := by
  have h : ∀ {f : ℝ × ℝ → ℂ} {a b : ℂ} (B : V4), D1 f p a b → D1 (fun q => f q • B) p (a • B) (b • B) := by
    intro f a b B hf
    have ha : fderiv ℝ f p (1, 0) = a := hf.2.1
    have hb : fderiv ℝ f p (0, 1) = b := hf.2.2
    refine D1.of_has (hf.1.hasFDerivAt.smul_const B) ?_ ?_
    · rw [ContinuousLinearMap.smulRight_apply, ha]
    · rw [ContinuousLinearMap.smulRight_apply, hb]
  have k := (h (pack 1 0) hP).add (h (pack 0 1) hQ)
  rw [← pack_eq, ← pack_eq] at k
  have e : (fun q => pack (P q) (Q q)) = fun q => P q • pack 1 0 + Q q • pack 0 1 := funext fun q => pack_eq _ _
  rw [e]
  exact k

/-- 共変微分 D_aΨ = e_aΨ − ¼Σω_abkγ^bγ^kΨ + A(e_a)Ψ（定義、枠の成分） -/
noncomputable def cov (r w W : ℝ × ℝ → ℝ) (Ψ : X4 → V4) (x : X4) (a : Fin 4) : V4 :=
  fderiv ℝ Ψ x (fr r w a x) - (1 / 4 : ℝ) • ∑ b, ∑ k, lconn sg (fr r w) (cofr r w) a b k x • gam b (gam k (Ψ x))
    + gaugeA W x (fr r w a x) (Ψ x)

/-- 補題（軽）：4 次元の Dirac 作用素 `LorentzDirac.ldirac` は Σ_a γ^aD_a -/
theorem ldirac_eq (r w W : ℝ × ℝ → ℝ) (Ψ : X4 → V4) (x : X4) :
    ldirac sg (fr r w) (cofr r w) gam (gaugeA W) Ψ x = ∑ a, gam a (cov r w W Ψ x a) := rfl

/-- 共変微分の表（定義）：f = e^{−ω/2}/√2、k = 1/r -/
noncomputable def covT (f k W r1 r2 w1 w2 : ℝ) (P Q P1 P2 Q1 Q2 : ℂ) : Fin 4 → V4 :=
  ![pack (f * (P1 + P2 + ((w2 - w1) / 4 : ℝ) * P)) (f * (Q1 + Q2 - ((w2 - w1) / 4 : ℝ) * Q)),
    mk8 (-(k * (Complex.I * (W / 2 : ℝ) * P + f * r1 * Q))) 0 0 (k * (Complex.I * (W / 2 : ℝ) * Q + f * r2 * P))
      (-(k * (Complex.I * (W / 2 : ℝ) * Q + f * r2 * P))) 0 0 (-(k * (Complex.I * (W / 2 : ℝ) * P + f * r1 * Q))),
    mk8 (k * (Complex.I * f * r1 * Q - (W / 2 : ℝ) * P)) 0 0 (k * (Complex.I * f * r2 * P - (W / 2 : ℝ) * Q))
      (k * (Complex.I * f * r2 * P - (W / 2 : ℝ) * Q)) 0 0 (-(k * (Complex.I * f * r1 * Q - (W / 2 : ℝ) * P))),
    pack (f * (P2 - P1 + ((w1 + w2) / 4 : ℝ) * P)) (f * (Q2 - Q1 - ((w1 + w2) / 4 : ℝ) * Q))]

/-- ゲージ場の枠の成分の作用の表（定義） -/
noncomputable def gaT (k t W : ℝ) (M : V4) : Fin 4 → V4 := ![0, (W * k) • gen 0 M, (W * k) • gen 1 M + (t * k) • gen 2 M, 0]

/-- 枠の方向の微分の表（定義） -/
noncomputable def deT (f : ℝ) (P1 P2 Q1 Q2 : ℂ) : Fin 4 → V4 :=
  ![f • (pack P1 Q1 + pack P2 Q2), 0, 0, f • (pack P2 Q2 - pack P1 Q1)]

set_option maxHeartbeats 0 in
/-- 計算（重）：共変微分の表の恒等式（スピン接続の cot θ の項とゲージ場の cos θ の項が打ち消し合う） -/
theorem cov_alg (f k t W r1 r2 w1 w2 : ℝ) (P Q P1 P2 Q1 Q2 : ℂ) : ∀ a, deT f P1 P2 Q1 Q2 a
      - (1 / 4 : ℝ) • ∑ b, ∑ j, wT f k t r1 r2 w1 w2 a b j • gam b (gam j (pack P Q)) + gaT k t W (pack P Q) a
      = covT f k W r1 r2 w1 w2 P Q P1 P2 Q1 Q2 a := by
  simp only [Fin.sum_univ_four, gam_apply]
  refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [deT, wT, gaT, covT, gen_apply, gf_eq, tf_eq, pack,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      zero_smul, add_zero, zero_add] <;>
    refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mk8_c, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul, smul_eq_mul] <;>
    push_cast <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- 定理（重）：球対称な場 Ψ = pack(P(u, v), Q(u, v)) の共変微分。
    仮定：r, ω は (u, v) で微分可能、P, Q の偏微分は P1, P2, Q1, Q2、r ≠ 0、sin θ ≠ 0 -/
theorem cov_ansatz {r w W : ℝ × ℝ → ℝ} {P Q : ℝ × ℝ → ℂ} {x : X4} {P1 P2 Q1 Q2 : ℂ} (hr : DifferentiableAt ℝ r (uv x))
    (hw : DifferentiableAt ℝ w (uv x)) (hP : D1 P (uv x) P1 P2) (hQ : D1 Q (uv x) Q1 Q2) (hr0 : r (uv x) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) (a : Fin 4) : cov r w W (fun y => pack (P (uv y)) (Q (uv y))) x a
      = covT (fF w (uv x)) (r (uv x))⁻¹ (W (uv x)) (du r (uv x)) (dv r (uv x)) (du w (uv x)) (dv w (uv x)) (P (uv x)) (Q (uv x))
          P1 P2 Q1 Q2 a := by
  have p1 := (pd_uv (pack_D1 hP hQ)).2
  have e1 : ∀ a, fderiv ℝ (fun y => pack (P (uv y)) (Q (uv y))) x (fr r w a x) = deT (fF w (uv x)) P1 P2 Q1 Q2 a := by
    intro a
    rw [fr_deriv]
    simp only [p1, Fin.sum_univ_four, cf, sep]
    revert a
    refine all4 ?_ ?_ ?_ ?_ <;>
      simp only [deT, cfH, cfK, k1, Ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, smul_zero, zero_smul, add_zero, zero_add, one_smul, mul_one] <;>
      module
  have e2 : ∀ a, gaugeA W x (fr r w a x) (pack (P (uv x)) (Q (uv x)))
      = gaT (r (uv x))⁻¹ (kct (x 2)) (W (uv x)) (pack (P (uv x)) (Q (uv x))) a := by
    intro a
    rw [gaugeA_apply]
    generalize pack (P (uv x)) (Q (uv x)) = M
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, fr, cf, sep, Pi.smul_apply, smul_eq_mul, gA]
    have q1 : W (uv x) * Real.sin (x 2) * ((r (uv x))⁻¹ * (Real.sin (x 2))⁻¹) = W (uv x) * (r (uv x))⁻¹ := by
      field_simp
      ring1
    have q2 : Real.cos (x 2) * ((r (uv x))⁻¹ * (Real.sin (x 2))⁻¹) = Real.cos (x 2) * (Real.sin (x 2))⁻¹ * (r (uv x))⁻¹ := by ring1
    revert a
    refine all4 ?_ ?_ ?_ ?_ <;>
      simp only [gaT, cfH, cfK, k1, kin, kct, fR, Ev, CFT.YMAnsatz.ymA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, zero_smul, add_zero, zero_add, mul_one,
        q1, q2]
  have L := lconn_null hr hw hr0 hs
  unfold cov
  try beta_reduce
  rw [e1, e2]
  simp only [L]
  exact cov_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ a

/-! ### Dirac 方程式 -/

/-- 計算（重）：Σ_a γ^aD_aΨ の値。𝒫 = 2f(P_v + (r_v/r + ω_v/4)P) + i(W/r)Q、𝒬 = 2f(Q_u + (r_u/r + ω_u/4)Q) + i(W/r)P -/
theorem dirac_alg (f k W r1 r2 w1 w2 : ℝ) (P Q P1 P2 Q1 Q2 : ℂ) :
    ∑ a, gam a (covT f k W r1 r2 w1 w2 P Q P1 P2 Q1 Q2 a)
      = mk8 0 (-(2 * f * (Q1 + (k * r1 + w1 / 4) * Q) + Complex.I * k * W * P))
          (-(2 * f * (P2 + (k * r2 + w2 / 4) * P) + Complex.I * k * W * Q)) 0 0
          (2 * f * (P2 + (k * r2 + w2 / 4) * P) + Complex.I * k * W * Q)
          (-(2 * f * (Q1 + (k * r1 + w1 / 4) * Q) + Complex.I * k * W * P)) 0 := by
  simp only [Fin.sum_univ_four, gam_apply, covT, pack, gf_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mk8_c, Pi.add_apply] <;> push_cast <;>
    first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- 重み c r⁻¹e^{−ω/4}（定義） -/
noncomputable def wt (c : ℝ) (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := c * (r q)⁻¹ * Real.exp (-(1 / 4) * w q)

/-- 球対称な 4 次元の Dirac 場 Ψ（定義）：P = c r⁻¹e^{−ω/4}a、Q = c r⁻¹e^{−ω/4}b -/
noncomputable def Psi (c : ℝ) (r w : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (x : X4) : V4 :=
  pack (wt c r w (uv x) • a (uv x)) (wt c r w (uv x) • b (uv x))

/-- 補題（中）：重みの微分。仮定：r, ω は p で微分可能、r ≠ 0 -/
theorem wt_D1 (c : ℝ) {r w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hw : DifferentiableAt ℝ w p) (hr0 : r p ≠ 0) :
    D1 (wt c r w) p (-(wt c r w p * ((r p)⁻¹ * du r p + du w p / 4))) (-(wt c r w p * ((r p)⁻¹ * dv r p + dv w p / 4))) :=
  (((D1.const c p).mul ((D1.of_diff hr).inv hr0)).mul ((D1.const (-(1 / 4) : ℝ) p).mul (D1.of_diff hw)).exp).congr
    (by
      unfold wt
      rw [← inv_pow]
      ring1)
    (by
      unfold wt
      rw [← inv_pow]
      ring1)

/-- 質量の因子 ν = e^{ω/2}/(√2 r)（定義） -/
noncomputable def nu (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := Real.exp (w q / 2) / (√2 * r q)

/-- 質量 μ = Wν（定義） -/
noncomputable def mu (r w W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := W q * nu r w q

/-- 補題（軽）：2fν = 1/r -/
theorem two_f_nu (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : 2 * fF w q * nu r w q = (r q)⁻¹ := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : Real.exp (-(1 / 2) * w q) * Real.exp (w q / 2) = 1 := by
    rw [← Real.exp_add, show -(1 / 2) * w q + w q / 2 = 0 by ring1, Real.exp_zero]
  have h3 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 2⁻¹ := by rw [← mul_inv, h2]
  have hn : nu r w q = Real.exp (w q / 2) * ((√2)⁻¹ * (r q)⁻¹) := by
    unfold nu
    rw [div_eq_mul_inv (Real.exp (w q / 2)), mul_inv]
  rw [hn]
  unfold fF
  linear_combination (2 * (√2 : ℝ)⁻¹ * (√2)⁻¹ * (r q)⁻¹) * e + 2 * (r q)⁻¹ * h3

/-- 補題（中）：場 P = c r⁻¹e^{−ω/4}a の微分と、P_v + (r_v/r + ω_v/4)P = c r⁻¹e^{−ω/4}a_v -/
theorem field_D1 (c : ℝ) {r w : ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (hw : DifferentiableAt ℝ w p)
    (hr0 : r p ≠ 0) (ha : DifferentiableAt ℝ a p) : D1 (fun q => wt c r w q • a q) p
      ((wt c r w p : ℂ) * (du a p - ((r p)⁻¹ * du r p + du w p / 4 : ℝ) * a p))
      ((wt c r w p : ℂ) * (dv a p - ((r p)⁻¹ * dv r p + dv w p / 4 : ℝ) * a p)) :=
  ((wt_D1 c hr hw hr0).smul (D1.of_diff ha)).congr
    (by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring1)
    (by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring1)

/-- 定理（重）：4 次元の Dirac 作用素の値（球対称な場の上）：成分は 2f·c r⁻¹e^{−ω/4}(a_v + iμb) と 2f·c r⁻¹e^{−ω/4}(b_u + iμa)。
    仮定：r, ω, a, b は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem ldirac_ansatz (c : ℝ) {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ} {x : X4} (hr : DifferentiableAt ℝ r (uv x))
    (hw : DifferentiableAt ℝ w (uv x)) (ha : DifferentiableAt ℝ a (uv x)) (hb : DifferentiableAt ℝ b (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) : ldirac sg (fr r w) (cofr r w) gam (gaugeA W) (Psi c r w a b) x
      = mk8 0 (-(2 * fF w (uv x) * wt c r w (uv x) * (du b (uv x) + Complex.I * mu r w W (uv x) * a (uv x))))
          (-(2 * fF w (uv x) * wt c r w (uv x) * (dv a (uv x) + Complex.I * mu r w W (uv x) * b (uv x)))) 0 0
          (2 * fF w (uv x) * wt c r w (uv x) * (dv a (uv x) + Complex.I * mu r w W (uv x) * b (uv x)))
          (-(2 * fF w (uv x) * wt c r w (uv x) * (du b (uv x) + Complex.I * mu r w W (uv x) * a (uv x)))) 0 := by
  have hP := field_D1 c hr hw hr0 ha
  have hQ := field_D1 c hr hw hr0 hb
  have h2 : 2 * (fF w (uv x) : ℂ) * (nu r w (uv x) : ℂ) = (((r (uv x))⁻¹ : ℝ) : ℂ) := by
    rw [← two_f_nu r w (uv x)]
    push_cast
    ring1
  rw [ldirac_eq]
  have e : ∀ j, cov r w W (Psi c r w a b) x j = _ := fun j => cov_ansatz (W := W) hr hw hP hQ hr0 hs j
  simp only [e, dirac_alg]
  unfold mu
  simp only [Complex.real_smul]
  refine congrArg₂ (fun X Y : ℂ => mk8 0 (-X) (-Y) 0 0 Y (-X) 0) ?_ ?_
  · push_cast at h2 ⊢
    linear_combination (-(Complex.I * (wt c r w (uv x) : ℂ) * (W (uv x) : ℂ) * a (uv x))) * h2
  · push_cast at h2 ⊢
    linear_combination (-(Complex.I * (wt c r w (uv x) : ℂ) * (W (uv x) : ℂ) * b (uv x))) * h2

end CFT.EYMD
