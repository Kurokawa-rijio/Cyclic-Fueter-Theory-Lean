/-
  Q6: 角運動量の合成と SU(2) の表現を四元数で (2026-11-24)

  命題帳 Q6: SU(2) = 単位四元数。角運動量の合成 (テンソル積の分解、
  Clebsch–Gordan) と SU(2) の表現を四元数の言葉で書く。足場は
  QuaternionBasics (CFT.AlphaI: 実形 ρ : ℍ → M₂(ℂ)、det ρ(q) = |q|²、
  ρ は積を保つ) と QuaternionCommutantSO4 (CFT.VIIComm: 左掛け算行列
  Lm、右掛け算行列 Rm、so(4) の中の可換子環)。

  規約 (足場に合わせた):
  * 四元数ユニット i, j, k は ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩。
    [i, j] = 2k (巡回) なので、生成子を J_a = (ユニット)/2 と置くと
    [J₁, J₂] = J₃ (巡回) という su(2) の交換関係になる。
    四元数表示の J_a は反エルミート型で J₁² + J₂² + J₃² = −3/4
    (= −j(j+1), j = 1/2)。エルミート型 (Pauli 表示 S_a = σ_a/2) では
    [S₁, S₂] = i S₃ (巡回)、S₁² + S₂² + S₃² = +3/4 = j(j+1)。
    符号の違いは規約 (反エルミート生成子かエルミート生成子か) の違い。
  * スピンは m = 2j (ℕ) で添字付ける。次元は m + 1、カシミール
    j(j+1) は m(m+2)/4。

  形式化した内容:
  * 四元数ユニットの積表と交換子 [i,j] = 2k (巡回)、J_a の交換関係と
    四元数カシミール。Lm 表示でも L(i)L(j) = L(k)、[L(i),L(j)] = 2L(k)。
  * SU(2) = 単位四元数: 単位四元数 (normSq = 1) の ρ 像は行列式 1
    (AlphaI.det_rho の系)、単位四元数は積と共役で閉じる、ρ は積を保つ。
  * Pauli 表示の生成子 S_a の交換関係とカシミール 3/4。
  * カシミール値 m = 0..4: 0, 3/4, 2, 15/4, 6。
  * 合成の次元公式の小さい場合:
    1/2⊗1/2 = 0⊕1、1/2⊗1 = 1/2⊕3/2、1⊗1 = 0⊕1⊕2、
    1/2⊗3/2 = 1⊕2、3/2⊗3/2 = 0⊕1⊕2⊕3 (次元のみ)。
    次元で重み付けしたカシミールの和 (トレース恒等式) も 2 例。
  * 1/2⊗1/2 の CG 状態の具体形: 一重項 (0,1,−1,0) と三重項 m=0 状態
    (0,1,1,0) (基底 uu, ud, du, dd、規格化 1/√2 を落とした形) が
    直交し、交換作用素の固有値 −1 / +1 を持つ。

  形式化していない内容:
  * 一般の j₁, j₂ に対する次元公式 Σ の証明 (小さい場合の確認のみ)。
  * 一般の Clebsch–Gordan 係数 (3j 記号) と直交関係。
  * SU(2) 群としての同型 (単位四元数のなす群 ≅ SU(2) を群同型として
    構成すること)。ここでは ρ の行列式と積の保存まで。
  * 表現の既約性の一般論 (カシミールの値の計算のみで、既約性の証明は
    Schur の補題等の一般論を要する)。

  sympy による照合 (2026-11-24): ρ 表示でのユニットの積表と交換子、
  J_a と S_a の交換関係とカシミール、Lm の積と交換子、カシミール値
  m(m+2)/4 (m = 0..4)、CG 次元恒等式 5 件、一重項/三重項の交換固有値
  と直交性・ノルム² = 2。すべて一致。
-/
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.QuaternionCommutantSO4

open Matrix Quaternion

namespace CFT.Q6

/-! ### 四元数ユニットとその積表 -/

/-- 四元数ユニット i -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- 四元数ユニット j -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- 四元数ユニット k -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- i² = −1 -/
theorem qi_sq : qi * qi = -1 := by
  ext <;> simp [qi]

/-- j² = −1 -/
theorem qj_sq : qj * qj = -1 := by
  ext <;> simp [qj]

/-- k² = −1 -/
theorem qk_sq : qk * qk = -1 := by
  ext <;> simp [qk]

/-- ij = k -/
theorem qi_mul_qj : qi * qj = qk := by
  ext <;> simp [qi, qj, qk]

/-- jk = i -/
theorem qj_mul_qk : qj * qk = qi := by
  ext <;> simp [qi, qj, qk]

/-- ki = j -/
theorem qk_mul_qi : qk * qi = qj := by
  ext <;> simp [qi, qj, qk]

/-- ji = −k (反可換性) -/
theorem qj_mul_qi : qj * qi = -qk := by
  ext <;> simp [qi, qj, qk]

/-- 交換子 [i, j] = 2k -/
theorem comm_qi_qj : qi * qj - qj * qi = ⟨0, 0, 0, 2⟩ := by
  ext <;> simp [qi, qj, qk] <;> ring

/-! ### su(2) 生成子 J_a = (ユニット)/2 (四元数表示、反エルミート型) -/

/-- 生成子 J₁ = i/2 -/
noncomputable def J1 : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩

/-- 生成子 J₂ = j/2 -/
noncomputable def J2 : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

/-- 生成子 J₃ = k/2 -/
noncomputable def J3 : ℍ[ℝ] := ⟨0, 0, 0, 1 / 2⟩

/-- [J₁, J₂] = J₃ -/
theorem comm_J1_J2 : J1 * J2 - J2 * J1 = J3 := by
  ext <;> simp [J1, J2, J3] <;> ring

/-- [J₂, J₃] = J₁ -/
theorem comm_J2_J3 : J2 * J3 - J3 * J2 = J1 := by
  ext <;> simp [J1, J2, J3] <;> ring

/-- [J₃, J₁] = J₂ -/
theorem comm_J3_J1 : J3 * J1 - J1 * J3 = J2 := by
  ext <;> simp [J1, J2, J3] <;> ring

/-- 四元数カシミール: J₁² + J₂² + J₃² = −3/4 = −j(j+1) (j = 1/2、
反エルミート規約なので符号は負) -/
theorem casimir_quat :
    J1 * J1 + J2 * J2 + J3 * J3 = ⟨-3 / 4, 0, 0, 0⟩ := by
  ext <;> simp [J1, J2, J3] <;> ring

/-! ### Lm 表示 (QuaternionCommutantSO4 の足場) での生成子 -/

/-- L(i) L(j) = L(k): 左掛け算表示は四元数の積を保つ (ユニットの場合) -/
theorem lm_mul_ij :
    CFT.VIIComm.Lm 0 1 0 0 * CFT.VIIComm.Lm 0 0 1 0 = CFT.VIIComm.Lm 0 0 0 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [CFT.VIIComm.Lm, Matrix.mul_apply, Fin.sum_univ_four]

/-- [L(i), L(j)] = 2 L(k) = L(2k): Lm 表示での交換子 -/
theorem lm_comm_ij :
    CFT.VIIComm.Lm 0 1 0 0 * CFT.VIIComm.Lm 0 0 1 0
      - CFT.VIIComm.Lm 0 0 1 0 * CFT.VIIComm.Lm 0 1 0 0
      = CFT.VIIComm.Lm 0 0 0 2 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [CFT.VIIComm.Lm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ### SU(2) = 単位四元数 (ρ 表示) -/

/-- 単位四元数 (normSq = 1) の ρ 像は行列式 1: SU(2) の行列式条件 -/
theorem rho_det_of_unit (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) :
    (CFT.AlphaI.rho q).det = 1 := by
  rw [CFT.AlphaI.det_rho, h]
  simp

/-- 単位四元数は積で閉じる -/
theorem unit_normSq_mul (p q : ℍ[ℝ]) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) : Quaternion.normSq (p * q) = 1 := by
  rw [CFT.AlphaI.normSq_mul', hp, hq, mul_one]

/-- 単位四元数は共役 (逆元) で閉じる -/
theorem unit_normSq_star (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) :
    Quaternion.normSq (star q) = 1 := by
  rw [Quaternion.normSq_star, h]

/-! ### Pauli 表示の生成子 S_a = σ_a/2 (エルミート型) -/

/-- S₁ = σ₁/2 -/
noncomputable def S1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]

/-- S₂ = σ₂/2 -/
noncomputable def S2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(Complex.I / 2); Complex.I / 2, 0]

/-- S₃ = σ₃/2 -/
noncomputable def S3 : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]

/-- [S₁, S₂] = i S₃ (エルミート規約) -/
theorem comm_S1_S2 : S1 * S2 - S2 * S1 = Complex.I • S3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S1, S2, S3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    push_cast <;> ring_nf <;> (try rw [Complex.I_sq]) <;> ring

/-- カシミール: S₁² + S₂² + S₃² = (3/4)·1 = j(j+1)·1 (j = 1/2) -/
theorem casimir_S :
    S1 * S1 + S2 * S2 + S3 * S3 = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S1, S2, S3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply] <;>
    push_cast <;> ring_nf <;> (try rw [Complex.I_sq]) <;> ring

/-! ### 次元とカシミール (m = 2j で添字付ける) -/

/-- スピン j = m/2 の表現の次元 2j + 1 = m + 1 -/
def spinDim (m : ℕ) : ℕ := m + 1

/-- 次元の有理数版 -/
def dimQ (m : ℕ) : ℚ := (m : ℚ) + 1

/-- カシミール J² の固有値 j(j+1) = m(m+2)/4 -/
def casimir (m : ℕ) : ℚ := (m : ℚ) * ((m : ℚ) + 2) / 4

/-- カシミールの値: j = 0, 1/2, 1, 3/2, 2 で 0, 3/4, 2, 15/4, 6 -/
theorem casimir_values :
    casimir 0 = 0 ∧ casimir 1 = 3 / 4 ∧ casimir 2 = 2 ∧ casimir 3 = 15 / 4
      ∧ casimir 4 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [casimir]

/-- 次元は dimQ と一致する -/
theorem dimQ_eq (m : ℕ) : dimQ m = (spinDim m : ℚ) := by
  simp [dimQ, spinDim]

/-! ### 角運動量の合成: 次元公式の小さい場合 -/

/-- 1/2 ⊗ 1/2 = 0 ⊕ 1 の次元: 2·2 = 1 + 3 -/
theorem cg_half_half : spinDim 1 * spinDim 1 = spinDim 0 + spinDim 2 := by
  decide

/-- 1/2 ⊗ 1 = 1/2 ⊕ 3/2 の次元: 2·3 = 2 + 4 -/
theorem cg_half_one : spinDim 1 * spinDim 2 = spinDim 1 + spinDim 3 := by
  decide

/-- 1 ⊗ 1 = 0 ⊕ 1 ⊕ 2 の次元: 3·3 = 1 + 3 + 5 -/
theorem cg_one_one : spinDim 2 * spinDim 2 = spinDim 0 + spinDim 2 + spinDim 4 := by
  decide

/-- 1/2 ⊗ 3/2 = 1 ⊕ 2 の次元: 2·4 = 3 + 5 -/
theorem cg_half_threehalf : spinDim 1 * spinDim 3 = spinDim 2 + spinDim 4 := by
  decide

/-- 3/2 ⊗ 3/2 = 0 ⊕ 1 ⊕ 2 ⊕ 3 の次元: 4·4 = 1 + 3 + 5 + 7 -/
theorem cg_threehalf_threehalf :
    spinDim 3 * spinDim 3 = spinDim 0 + spinDim 2 + spinDim 4 + spinDim 6 := by
  decide

/-- 1/2⊗1/2 分解のカシミール・トレース: 1·0 + 3·2 = 6 -/
theorem cg_casimir_trace_half_half :
    dimQ 0 * casimir 0 + dimQ 2 * casimir 2 = 6 := by
  norm_num [dimQ, casimir]

/-- 1/2⊗1 分解のカシミール・トレース: 2·(3/4) + 4·(15/4) = 33/2 -/
theorem cg_casimir_trace_half_one :
    dimQ 1 * casimir 1 + dimQ 3 * casimir 3 = 33 / 2 := by
  norm_num [dimQ, casimir]

/-! ### 1/2 ⊗ 1/2 の CG 状態 (基底 uu, ud, du, dd) -/

/-- 一重項 (j = 0, m = 0): (ud − du)/√2 の √2 倍 -/
def singlet : Fin 4 → ℚ := ![0, 1, -1, 0]

/-- 三重項 (j = 1, m = 0): (ud + du)/√2 の √2 倍 -/
def triplet0 : Fin 4 → ℚ := ![0, 1, 1, 0]

/-- 二つのスピンの交換作用素 (ud ↔ du) -/
def swapMat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- 有理内積 -/
def qinner (v w : Fin 4 → ℚ) : ℚ := ∑ i, v i * w i

/-- 一重項は交換で反対称 (固有値 −1) -/
theorem singlet_swap : swapMat *ᵥ singlet = -singlet := by
  ext i
  fin_cases i <;>
    simp [swapMat, singlet, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_four]

/-- 三重項 m=0 状態は交換で対称 (固有値 +1) -/
theorem triplet0_swap : swapMat *ᵥ triplet0 = triplet0 := by
  ext i
  fin_cases i <;>
    simp [swapMat, triplet0, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_four]

/-- 一重項と三重項 m=0 状態は直交する -/
theorem singlet_triplet0_orthogonal : qinner singlet triplet0 = 0 := by
  simp [qinner, singlet, triplet0, Fin.sum_univ_four]

/-- 一重項のノルム² = 2 (規格化 1/√2 を落としたため) -/
theorem singlet_normSq : qinner singlet singlet = 2 := by
  norm_num [qinner, singlet, Fin.sum_univ_four]

/-- 三重項 m=0 状態のノルム² = 2 -/
theorem triplet0_normSq : qinner triplet0 triplet0 = 2 := by
  norm_num [qinner, triplet0, Fin.sum_univ_four]

end CFT.Q6
