/-
  Q1 (2026-11-24): 正準交換関係 [x, p] = iħ の i は、ℍ_ℂ の複素構造のどれか

  命題帳 Q1: 「正準交換関係 [x, p] = iħ の i が、ℍ_ℂ の複素構造のどれから来るか」
  足場: QuaternionBasics (CFT.AlphaI.rho : ℍ → M₂(ℂ))、QG4 の交換関係。

  QG4 側の特定 (ツリー実地調査):
  * 命題帳の QG4 は「実条件から内積を決める」(済・一様)。その Lean 本体は
    CFT/Quantum/AffineQuantizationInnerProduct.lean (α-VI.6) で、ツリー内で
    証明済みの交換関係はここだけ:
    `CFT.Affine.affine_commutator`: K̂ψ = (K₀+k)ψ、D̂ψ = iħ(kψ′ + ½ψ) について
    [D̂, K̂]ψ = iħ(K̂ − K₀)ψ。ここでは i は最初から ℂ の中心の虚数単位
    Complex.I として入っている。
  * 文字通りの [ĉ, p̂] = −ħ (i を含まない実の形) という定理はツリーには無い。
    本モジュールでその実の形を明示的に作る: p̂_実 = ħ∂ (微分そのもの) とすると
    [x̂, ħ∂]ψ = −ħψ (`q1_comm_real`)。これが「i を剥いだ」QG4 の実の形であり、
    運動量に −J (J は複素構造の候補) を掛けた p̂_J = −Jħ∂ に対して
    [x̂, p̂_J]ψ = Jħψ (`q1_comm_J`)。したがって問題は「どの J か」に帰着する。

  候補 (M₂(ℂ) = ℍ_ℂ の上、有限次元モデル):
  * J_c: 中心の i (スカラー行列 Complex.I • 1)
  * J_a (a = 1,2,3): 四元数ユニット e_a の ρ による左乗算
    J₁ = ρ(e₁) = diag(i, −i), J₂ = ρ(e₂), J₃ = ρ(e₃)
  * (右乗算 R_a は四元数側で別に扱う: `q1_R_sq` 等。R_a は M₂(ℂ) の行列乗算
    としては現れない。)

  結論 (同定): i は中心の i (J_c) である。根拠:
  1. 全候補とも J² = −1 を満たす (`q1_Jc_sq`, `q1_J1_sq` 等) ので、二乗だけでは
     区別できない。
  2. τ₂ (エルミート共役) についても全候補とも奇 (J† = −J) で区別できない
     (`q1_Jc_star`, `q1_J1_star`)。
  3. 決め手は中心性: 正準交換関係の右辺は c-数 (全ての観測量と可換な中心元)
     でなければならない。J_c は中心 (`q1_Jc_central`) だが、J₁ は中心でない
     (J₁J₂ = J₃ = −J₂J₁、`q1_J1_not_central`)。実際 J₁ を使うと交換子は
     状態の第2成分に −iħ を返す非スカラー作用素になる (`q1_J1_action_e2`,
     `q1_J1_not_scalar_i`)。
  4. スカラー J ∈ ℂ で J² = −1 なら J = ±i (`q1_scalar_J_eq`) で、符号は
     p̂ = −iħ∂ の規約 (自己共役性と正のエネルギー側) で +i に固定される。

  sympy 照合 (2026-11-24): ρ(e₁)=[[i,0],[0,−i]], ρ(e₂)=[[0,1],[−1,0]],
  ρ(e₃)=[[0,i],[i,0]]、全候補 J²=−1、J₁J₂=J₃=−J₂J₁、
  [x, −Jħ∂]ψ = Jħψ (行列値で確認)、[x, ħ∂]ψ = −ħψ、
  J₁e₂ = −ie₂ ≠ ie₂ = J_c e₂、全候補 J† = −J。
-/
import CFT.Foundations.QuaternionBasics

open Quaternion

namespace CFT.Q1

/-! ### 候補の定義 -/

/-- 中心の複素構造 J_c = i • 1 (M₂(ℂ) のスカラー行列) -/
def Jc : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1

/-- 四元数ユニット e₁ による左乗算 J₁ = ρ(e₁) -/
noncomputable def J1 : Matrix (Fin 2) (Fin 2) ℂ := CFT.AlphaI.rho ⟨0, 1, 0, 0⟩

/-- 四元数ユニット e₂ による左乗算 J₂ = ρ(e₂) -/
noncomputable def J2 : Matrix (Fin 2) (Fin 2) ℂ := CFT.AlphaI.rho ⟨0, 0, 1, 0⟩

/-- 四元数ユニット e₃ による左乗算 J₃ = ρ(e₃) -/
noncomputable def J3 : Matrix (Fin 2) (Fin 2) ℂ := CFT.AlphaI.rho ⟨0, 0, 0, 1⟩

/-! ### ρ の基本性質と明示形 -/

/-- ρ(1) = 1 -/
theorem q1_rho_one : CFT.AlphaI.rho (1 : ℍ[ℝ]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI.rho]

/-- ρ(−1) = −1 -/
theorem q1_rho_neg_one : CFT.AlphaI.rho (-1 : ℍ[ℝ]) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI.rho]

/-- ρ は符号を保つ -/
theorem q1_rho_neg (q : ℍ[ℝ]) : CFT.AlphaI.rho (-q) = -CFT.AlphaI.rho q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI.rho] <;> ring

/-- J₁ の明示形: diag(i, −i) -/
theorem q1_rho_e1 : J1 = !![Complex.I, 0; 0, -Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J1, CFT.AlphaI.rho]

/-- J₂ の明示形 -/
theorem q1_rho_e2 : J2 = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, CFT.AlphaI.rho]

/-- J₃ の明示形 -/
theorem q1_rho_e3 : J3 = !![0, Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J3, CFT.AlphaI.rho]

/-! ### 全候補 J² = −1 (二乗だけでは区別できない) -/

/-- J_c² = −1 -/
theorem q1_Jc_sq : Jc * Jc = -1 := by
  unfold Jc
  rw [smul_mul_smul_comm, Matrix.one_mul, Complex.I_mul_I, neg_smul, one_smul]

/-- J₁² = −1 (ρ が積を保つことと四元数の i² = −1 から) -/
theorem q1_J1_sq : J1 * J1 = -1 := by
  rw [J1, ← CFT.AlphaI.rho_mul, CFT.AlphaI.i_sq, q1_rho_neg_one]

/-- J₂² = −1 -/
theorem q1_J2_sq : J2 * J2 = -1 := by
  rw [J2, ← CFT.AlphaI.rho_mul, CFT.AlphaI.j_sq, q1_rho_neg_one]

/-- J₃² = −1 -/
theorem q1_J3_sq : J3 * J3 = -1 := by
  rw [J3, ← CFT.AlphaI.rho_mul, CFT.AlphaI.k_sq, q1_rho_neg_one]

/-! ### 四元数ユニットの積と非中心性 -/

/-- e₁e₂ = e₃ (四元数) -/
theorem q1_e1_mul_e2 : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp

/-- e₂e₁ = −e₃ (四元数、反可換) -/
theorem q1_e2_mul_e1 : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -⟨0, 0, 0, 1⟩ := by
  ext <;> simp

/-- J₁J₂ = J₃ -/
theorem q1_J1_mul_J2 : J1 * J2 = J3 := by
  rw [J1, J2, J3, ← CFT.AlphaI.rho_mul, q1_e1_mul_e2]

/-- J₂J₁ = −J₃ -/
theorem q1_J2_mul_J1 : J2 * J1 = -J3 := by
  rw [J2, J1, J3, ← CFT.AlphaI.rho_mul, q1_e2_mul_e1, q1_rho_neg]

/-- J₃ の (0,1) 成分は i ≠ 0 -/
theorem q1_J3_entry : J3 0 1 = Complex.I := by
  simp [J3, CFT.AlphaI.rho]

/-- J₁ は M₂(ℂ) の中心に属さない (J₂ と反可換で、積は 0 でない) -/
theorem q1_J1_not_central : J1 * J2 ≠ J2 * J1 := by
  rw [q1_J1_mul_J2, q1_J2_mul_J1]
  intro h
  have h01 : J3 0 1 = (-J3) 0 1 := congrFun (congrFun h 0) 1
  rw [q1_J3_entry, Matrix.neg_apply, q1_J3_entry] at h01
  exact Complex.I_ne_zero (by linear_combination h01 / 2)

/-- 一方 J_c は中心に属する: 全ての行列と可換 -/
theorem q1_Jc_central (M : Matrix (Fin 2) (Fin 2) ℂ) : Jc * M = M * Jc := by
  simp [Jc, smul_mul_assoc, mul_smul_comm]

/-! ### τ₂ (エルミート共役) では区別できない -/

/-- τ₂ のもとで J_c は奇: J_c† = −J_c -/
theorem q1_Jc_star : star Jc = -Jc := by
  rw [Jc, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp

/-- τ₂ のもとで J₁ も奇: J₁† = −J₁ (よって τ₂ だけでは i を同定できない) -/
theorem q1_J1_star : star J1 = -J1 := by
  rw [q1_rho_e1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-! ### 交換関係への寄与 -/

/-- QG4 の実の形: p̂_実 = ħ∂ (i を含まない微分) に対して [x̂, ħ∂]ψ = −ħψ。
    これが命題帳 Q1 の言う「[ĉ, p̂] = −ħ」の中身 (i を剥いだ形) -/
theorem q1_comm_real (hb : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ)
    (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun y => ((y : ℝ) : ℂ) * ψ y) (ψ x + ((x : ℝ) : ℂ) * ψ') x ∧
    ((x : ℝ) : ℂ) * (hb * ψ') - hb * (ψ x + ((x : ℝ) : ℂ) * ψ') = -(hb * ψ x) := by
  constructor
  · have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h := h1.mul hψ
    simpa using h
  · push_cast
    ring

/-- 一般のスカラー J に対して p̂_J = −Jħ∂ と置くと [x̂, p̂_J]ψ = Jħψ (点ごと) -/
theorem q1_comm_J (J : ℂ) (hb : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ) :
    ((x : ℝ) : ℂ) * (-(J * hb) * ψ') - (-(J * hb)) * (ψ x + ((x : ℝ) : ℂ) * ψ')
      = J * hb * ψ x := by
  push_cast
  ring

/-- J = 中心の i の場合: [x̂, p̂]ψ = iħψ (通常の正準交換関係) -/
theorem q1_comm_central (hb : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ) :
    ((x : ℝ) : ℂ) * (-(Complex.I * hb) * ψ') - (-(Complex.I * hb)) * (ψ x + ((x : ℝ) : ℂ) * ψ')
      = Complex.I * hb * ψ x :=
  q1_comm_J Complex.I hb ψ ψ' x

/-- スカラー J ∈ ℂ が J² = −1 を満たせば J = i か J = −i -/
theorem q1_scalar_J_eq (J : ℂ) (hJ : J * J = -1) :
    J = Complex.I ∨ J = -Complex.I := by
  have h : (J - Complex.I) * (J + Complex.I) = 0 := by
    linear_combination hJ - Complex.I_mul_I
  rcases mul_eq_zero.mp h with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact eq_neg_of_add_eq_zero_left h2

/-! ### J₁ を使うと交換子はスカラーにならない -/

/-- J₁ は第2基底ベクトルに −i を返す (中心の i なら +i) -/
theorem q1_J1_action_e2 : Matrix.mulVec J1 ![0, 1] = ![0, -Complex.I] := by
  rw [q1_rho_e1]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]

/-- J_c は第2基底ベクトルに +i を返す -/
theorem q1_Jc_action_e2 : Matrix.mulVec Jc ![0, 1] = ![0, Complex.I] := by
  ext i
  fin_cases i <;> simp [Jc, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

/-- J₁ による交換子の値は iħ • (恒等作用) ではない:
    J₁ *ᵥ e₂ ≠ i • e₂。すなわち J₁ では [x̂, p̂] = iħ·1 は成り立たない -/
theorem q1_J1_not_scalar_i : Matrix.mulVec J1 ![0, 1] ≠ Complex.I • ![0, 1] := by
  rw [q1_J1_action_e2]
  intro h
  have h1 : (![0, -Complex.I] : Fin 2 → ℂ) 1 = (Complex.I • ![0, 1]) 1 := by rw [h]
  simp at h1
  exact Complex.I_ne_zero (by linear_combination -h1 / 2)

/-! ### 右乗算の候補 (四元数側) -/

/-- 左乗算 L_a: a² = −1 なら L_a² = −1 (作用素として) -/
theorem q1_L_sq (a q : ℍ[ℝ]) (ha : a * a = -1) : a * (a * q) = -q := by
  rw [← mul_assoc, ha]
  exact neg_one_mul q

/-- 右乗算 R_a: a² = −1 なら R_a² = −1 (作用素として) -/
theorem q1_R_sq (a q : ℍ[ℝ]) (ha : a * a = -1) : q * a * a = -q := by
  rw [mul_assoc, ha]
  exact mul_neg_one q

/-- 左乗算と右乗算は可換 (結合法則) ので、R_a は L とは独立な候補だが、
    ℍ_ℂ の ℂ 構造 (中心の i によるスカラー倍) とは別の作用素である -/
theorem q1_L_R_commute (a b q : ℍ[ℝ]) : a * (q * b) = (a * q) * b :=
  (mul_assoc a q b).symm

/-! ### 同定のまとめ -/

/-- Q1 の同定: 中心の i は (i) J² = −1 を満たし、(ii) 中心に属し、
    (iii) 交換関係に iħ を与える。J₁ も J² = −1 を満たすが中心に属さない -/
theorem q1_identification :
    Jc * Jc = -1 ∧ (∀ M : Matrix (Fin 2) (Fin 2) ℂ, Jc * M = M * Jc) ∧
    J1 * J1 = -1 ∧ ¬ (∀ M : Matrix (Fin 2) (Fin 2) ℂ, J1 * M = M * J1) := by
  refine ⟨q1_Jc_sq, q1_Jc_central, q1_J1_sq, ?_⟩
  intro hcent
  exact q1_J1_not_central (hcent J2)

end CFT.Q1
