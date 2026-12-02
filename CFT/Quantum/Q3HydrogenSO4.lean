/-
  Q3:水素原子 ― 束縛状態 = S³ 上の調和関数(Fock の SO(4))、第1段(代数核)

  命題帳 Q3:水素原子の束縛状態は運動量空間の立体射影で S³ 上の調和関数に
  なる(Fock 1935)。隠れた対称性は角運動量 L と Laplace–Runge–Lenz(LRL)
  ベクトル A が閉じる SO(4) 代数。本ファイルはその代数核を、有限次元の
  行列モデルで形式化する。

  * 足場の棚卸し:古典側の LRL ベクトル保存は CFT.Mechanics
    (ClassicalMechanicsLaws の kepler_lrl_x / kepler_lrl_y、平面 Kepler
    問題、導分代数の上)で既に閉じている。S³ 側は CFT.S3Dirac
    (S3DiracReduction:単位四元数 = S³ の左不変枠、Pauli 行列 σ と
    Levi-Civita 記号 ε)に S³ の幾何がある。ただし水素原子・Fock 射影・
    SO(4) 交換関係そのものはツリー内に無かった(新規)。

  * 行列モデル:so(4) ≅ su(2) ⊕ su(2) を ℂ² ⊗ ℂ² の上で
      M_i = (1/2) σ_i ⊗ 1,   N_i = (1/2) 1 ⊗ σ_i
    と置く(M は左因子、N は右因子)。物理の生成子は
      L_i  = M_i + N_i        (角運動量)
      A'_i = M_i − N_i        (正規化した LRL ベクトル A' = A / √(−2H))
    束縛セクターでは H は負のスカラーとして働くので、[A_i, A_j] =
    −2H · i ε_ijk L_k を −2H で割ると [A'_i, A'_j] = i ε_ijk L_k となり、
    (L, A') は so(4) の標準形をなす。本ファイルで示すのは:
      [L_i, L_j]  = i ε_ijk L_k     (comm_LL)
      [L_i, A'_j] = i ε_ijk A'_k    (comm_LA)
      [A'_i, A'_j] = i ε_ijk L_k    (comm_AA)
      [M_i, N_j]  = 0               (cross_comm)
    基底は Pauli 交換関係 [σ_i, σ_j] = 2i ε_ijk σ_k (pauli_comm)。

  * カシミールと縮退:この表現は (j₁, j₂) = (1/2, 1/2)、つまり水素の
    n = 2 準位に対応する。
      Σ_i M_i² = Σ_i N_i² = (3/4)·1        (casimir_ML, casimir_NR)
      C₁ = Σ_i (L_i² + A'_i²) = 3·1 = (n² − 1)·1   (casimir_total)
      Σ_i L_i A'_i = 0                      (casimir_constraint)
    最後の式は水素の拘束条件 L·A = 0(古典でも量子でも A ⊥ L)の行列モデル版で、
    j₁ = j₂ を強制する。一般の準位の縮退は数え上げで示す:
      Σ_{l=0}^{n−1} (2l + 1) = n²           (degeneracy_sum)
    これは S³ 上の次数 n−1 の球面調和関数の次元 (n²) が、角運動量
    l = 0, …, n−1 の多重項 (2l+1 次元) の和に分解することと一致する
    (s3_harmonic_dim)。n = 1, 2, 3 で具体的に確認 (degeneracy_one 等)。

  * Fock の立体射影:運動量 p ∈ ℝ³ と p₀ > 0(束縛エネルギーで決まる尺度、
    E = −p₀²/2)に対し ξ₀ = (|p|² − p₀²)/(|p|² + p₀²)、
    ξ_i = 2 p₀ p_i/(|p|² + p₀²) と置くと ξ は単位 S³ の上にある
    (fock_on_sphere、多項式版が fock_poly)。エネルギー準位は
    E_n = −1/(2n²)(原子単位、hydrogenEnergy_two 等)、p₀ = 1/n との
    対応が fock_energy。

  * sympy による照合(2026-11-24):上記の交換関係 27 本、カシミール
    C₁ = 3、L·A' = 0、縮退 Σ(2l+1) = n² (n = 1..6)、Fock 射影の
    |ξ|² = 1(記号計算)、E_n = −1/(2n²) と −p₀²/2 (p₀ = 1/n) の一致を
    すべて確認済み。

  * 残る部分(未形式化、正直に記録):(i) Fock 射影の解析的部分 ― 運動量空間
    波動関数が実際に S³ 上の調和関数 (球面調和関数) になること、固有値と
    準位 n の同定は関数解析 (L²(S³) の調和解析) が要り本段では扱わない。
    (ii) 作用素版の交換関係 (無限次元、H を作用素として扱う形) は行列
    モデルで置き換えた。(iii) 古典 LRL 保存 (ClassicalMechanicsLaws) と
    本ファイルの量子代数の接続は、古典極限の議論として別段が必要。
-/
import CFT.Quantum.S3DiracReduction

open Matrix Complex
open CFT.AlphaV CFT.S3Dirac

namespace CFT.Q3

/-! ### kronecker 積の分配則(左因子・右因子) -/

/-- kronecker 積は左因子の和に分配する -/
theorem kron_add_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) (A + B) C
      = Matrix.kroneckerMap (· * ·) A C + Matrix.kroneckerMap (· * ·) B C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

/-- kronecker 積は左因子の差に分配する -/
theorem kron_sub_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) (A - B) C
      = Matrix.kroneckerMap (· * ·) A C - Matrix.kroneckerMap (· * ·) B C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

/-- kronecker 積は左因子のスカラー倍と可換 -/
theorem kron_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) (c • A) B
      = c • Matrix.kroneckerMap (· * ·) A B := by
  ext ⟨a, b⟩ ⟨c', d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- kronecker 積は左因子の有限和に分配する(Fin 3 の和) -/
theorem kron_sum_left (f : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) (∑ k, f k) B
      = ∑ k, Matrix.kroneckerMap (· * ·) (f k) B := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, kron_add_left, kron_add_left]

/-- kronecker 積は右因子の和に分配する -/
theorem kron_add_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) A (B + C)
      = Matrix.kroneckerMap (· * ·) A B + Matrix.kroneckerMap (· * ·) A C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.add_apply]
  ring

/-- kronecker 積は右因子の差に分配する -/
theorem kron_sub_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) A (B - C)
      = Matrix.kroneckerMap (· * ·) A B - Matrix.kroneckerMap (· * ·) A C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

/-- kronecker 積は右因子のスカラー倍と可換 -/
theorem kron_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) A (c • B)
      = c • Matrix.kroneckerMap (· * ·) A B := by
  ext ⟨a, b⟩ ⟨c', d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- kronecker 積は右因子の有限和に分配する(Fin 3 の和) -/
theorem kron_sum_right (A : Matrix (Fin 2) (Fin 2) ℂ) (f : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kroneckerMap (· * ·) A (∑ k, f k)
      = ∑ k, Matrix.kroneckerMap (· * ·) A (f k) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, kron_add_right, kron_add_right]

/-! ### Pauli 代数(su(2) の核) -/

/-- Pauli 行列の二乗は単位行列:σ_i² = 1 -/
theorem pauli_mul_self (i : Fin 3) : σ i * σ i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [σ, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq, pow_succ]) <;> (try ring)

/-- Pauli 交換関係:[σ_i, σ_j] = 2i Σ_k ε_ijk σ_k -/
theorem pauli_comm (i j : Fin 3) :
    σ i * σ j - σ j * σ i = (2 * I) • ∑ k, (eps i j k : ℂ) • σ k := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [σ, σx, σy, σz, eps, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq, pow_succ]) <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try ring)

/-! ### so(4) = su(2) ⊕ su(2) の生成子(ℂ² ⊗ ℂ² の行列モデル) -/

/-- 左因子の生成子 M_i = (1/2) σ_i ⊗ 1 -/
noncomputable def ML (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.kroneckerMap (· * ·) (σ i) 1

/-- 右因子の生成子 N_i = (1/2) 1 ⊗ σ_i -/
noncomputable def NR (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.kroneckerMap (· * ·) 1 (σ i)

/-- 角運動量 L_i = M_i + N_i -/
noncomputable def Lgen (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ML i + NR i

/-- 正規化した LRL ベクトル A'_i = M_i − N_i(A' = A / √(−2H)) -/
noncomputable def Agen (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ML i - NR i

/-- 左因子同士の積:M_i M_j = (1/4) (σ_i σ_j) ⊗ 1 -/
theorem prod_ML (i j : Fin 3) :
    ML i * ML j = (1 / 4 : ℂ) • Matrix.kroneckerMap (· * ·) (σ i * σ j) 1 := by
  simp only [ML]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, mul_one,
    show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]

/-- 右因子同士の積:N_i N_j = (1/4) 1 ⊗ (σ_i σ_j) -/
theorem prod_NR (i j : Fin 3) :
    NR i * NR j = (1 / 4 : ℂ) • Matrix.kroneckerMap (· * ·) 1 (σ i * σ j) := by
  simp only [NR]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, one_mul,
    show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]

/-- 左と右の混合積:M_i N_j = (1/4) σ_i ⊗ σ_j -/
theorem prod_ML_NR (i j : Fin 3) :
    ML i * NR j = (1 / 4 : ℂ) • Matrix.kroneckerMap (· * ·) (σ i) (σ j) := by
  simp only [ML, NR]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]

/-- 右と左の混合積:N_i M_j = (1/4) σ_j ⊗ σ_i -/
theorem prod_NR_ML (i j : Fin 3) :
    NR i * ML j = (1 / 4 : ℂ) • Matrix.kroneckerMap (· * ·) (σ j) (σ i) := by
  simp only [NR, ML]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]

/-- 左因子と右因子は可換:[M_i, N_j] = 0(so(4) の直和分解) -/
theorem cross_comm (i j : Fin 3) : ML i * NR j = NR j * ML i := by
  rw [prod_ML_NR, prod_NR_ML]

/-! ### 各因子の交換関係 -/

/-- 左因子の su(2) 交換関係:[M_i, M_j] = i Σ_k ε_ijk M_k -/
theorem comm_ML (i j : Fin 3) :
    ML i * ML j - ML j * ML i = I • ∑ k, (eps i j k : ℂ) • ML k := by
  rw [prod_ML, prod_ML, ← smul_sub, ← kron_sub_left, pauli_comm]
  simp only [ML, kron_smul_left, kron_sum_left, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- 右因子の su(2) 交換関係:[N_i, N_j] = i Σ_k ε_ijk N_k -/
theorem comm_NR (i j : Fin 3) :
    NR i * NR j - NR j * NR i = I • ∑ k, (eps i j k : ℂ) • NR k := by
  rw [prod_NR, prod_NR, ← smul_sub, ← kron_sub_right, pauli_comm]
  simp only [NR, kron_smul_right, kron_sum_right, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-! ### SO(4) 交換関係(Fock の隠れた対称性) -/

/-- 【Q3】角運動量の交換関係:[L_i, L_j] = i Σ_k ε_ijk L_k -/
theorem comm_LL (i j : Fin 3) :
    Lgen i * Lgen j - Lgen j * Lgen i = I • ∑ k, (eps i j k : ℂ) • Lgen k := by
  have key : Lgen i * Lgen j - Lgen j * Lgen i
      = (ML i * ML j - ML j * ML i) + (NR i * NR j - NR j * NR i) := by
    simp only [Lgen, add_mul, mul_add]
    rw [cross_comm i j, cross_comm j i]
    abel
  rw [key, comm_ML, comm_NR]
  simp only [Lgen, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]

/-- 【Q3】L と A' の交換関係:[L_i, A'_j] = i Σ_k ε_ijk A'_k(A' は L の下でベクトル) -/
theorem comm_LA (i j : Fin 3) :
    Lgen i * Agen j - Agen j * Lgen i = I • ∑ k, (eps i j k : ℂ) • Agen k := by
  have key : Lgen i * Agen j - Agen j * Lgen i
      = (ML i * ML j - ML j * ML i) - (NR i * NR j - NR j * NR i) := by
    simp only [Lgen, Agen, add_mul, mul_add, sub_mul, mul_sub]
    rw [cross_comm i j, cross_comm j i]
    abel
  rw [key, comm_ML, comm_NR]
  simp only [Agen, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_smul]

/-- 【Q3】A' 同士の交換関係:[A'_i, A'_j] = i Σ_k ε_ijk L_k
(正規化前は [A_i, A_j] = −2H · i ε_ijk L_k。束縛セクターで H を負のスカラー
として −2H で割る正規化により so(4) の標準形になる) -/
theorem comm_AA (i j : Fin 3) :
    Agen i * Agen j - Agen j * Agen i = I • ∑ k, (eps i j k : ℂ) • Lgen k := by
  have key : Agen i * Agen j - Agen j * Agen i
      = (ML i * ML j - ML j * ML i) + (NR i * NR j - NR j * NR i) := by
    simp only [Lgen, Agen, add_mul, mul_add, sub_mul, mul_sub]
    rw [cross_comm i j, cross_comm j i]
    abel
  rw [key, comm_ML, comm_NR]
  simp only [Lgen, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]

/-! ### カシミールと水素の拘束条件 -/

/-- 左因子のカシミール:Σ_i M_i² = (3/4)·1(j₁ = 1/2 の j₁(j₁+1)) -/
theorem casimir_ML :
    ∑ i, ML i * ML i = (3 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have h : ∀ i : Fin 3, ML i * ML i
      = (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    intro i
    rw [prod_ML, pauli_mul_self]
    simp
  simp only [h, Fin.sum_univ_three, ← add_smul]
  norm_num

/-- 右因子のカシミール:Σ_i N_i² = (3/4)·1(j₂ = 1/2 の j₂(j₂+1)) -/
theorem casimir_NR :
    ∑ i, NR i * NR i = (3 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have h : ∀ i : Fin 3, NR i * NR i
      = (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    intro i
    rw [prod_NR, pauli_mul_self]
    simp
  simp only [h, Fin.sum_univ_three, ← add_smul]
  norm_num

/-- 二乗和の恒等式:L_i² + A'_i² = 2(M_i² + N_i²)(混合項は可換性で消える) -/
theorem Lgen_sq_add_Agen_sq (i : Fin 3) :
    Lgen i * Lgen i + Agen i * Agen i
      = (ML i * ML i + NR i * NR i) + (ML i * ML i + NR i * NR i) := by
  simp only [Lgen, Agen, add_mul, mul_add, sub_mul, mul_sub]
  rw [cross_comm i i]
  abel

/-- 【Q3】第1カシミール:C₁ = Σ_i (L_i² + A'_i²) = 3·1
水素では C₁ + 1 = n² の形で準位を決める。ここでは n = 2:(1/2, 1/2) 表現で
C₁ = 3 = 2² − 1(casimir_n_two) -/
theorem casimir_total :
    ∑ i, (Lgen i * Lgen i + Agen i * Agen i)
      = (3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  simp only [Lgen_sq_add_Agen_sq, Finset.sum_add_distrib, casimir_ML, casimir_NR, ← add_smul]
  norm_num

/-- L_i A'_i の展開:(M_i + N_i)(M_i − N_i) = M_i² − N_i²(混合項は可換性で消える) -/
theorem Lgen_dot_Agen (i : Fin 3) :
    Lgen i * Agen i = ML i * ML i - NR i * NR i := by
  simp only [Lgen, Agen, add_mul, mul_add, sub_mul, mul_sub]
  rw [cross_comm i i]
  abel

/-- 【Q3】水素の拘束条件:Σ_i L_i A'_i = 0
古典・量子とも LRL ベクトルは角運動量に直交する (L·A = 0)。行列モデルでは
左右のカシミールが等しい (j₁ = j₂) ことと等価で、これが縮退 n² の前提になる -/
theorem casimir_constraint : ∑ i, Lgen i * Agen i = 0 := by
  simp only [Lgen_dot_Agen]
  rw [Finset.sum_sub_distrib, casimir_ML, casimir_NR, sub_self]

/-- n = 2 の準位:C₁ + 1 = 4 = n²(C₁ = 3 は casimir_total) -/
theorem casimir_n_two : (3 : ℂ) + 1 = (2 : ℂ) ^ 2 := by norm_num

/-! ### 縮退 n² の数え上げ(S³ 調和関数の次元) -/

/-- 【Q3】縮退の数え上げ:Σ_{l=0}^{n−1} (2l + 1) = n²
準位 n の水素束縛状態は角運動量 l = 0, …, n−1 の多重項 (各 2l+1 次元) からなる -/
theorem degeneracy_sum (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- n = 1 の縮退:1 = 1² -/
theorem degeneracy_one : ∑ l ∈ Finset.range 1, (2 * l + 1) = 1 := by
  norm_num [degeneracy_sum]

/-- n = 2 の縮退:1 + 3 = 4 = 2²(上の (1/2, 1/2) 表現の次元と一致) -/
theorem degeneracy_two : ∑ l ∈ Finset.range 2, (2 * l + 1) = 4 := by
  norm_num [degeneracy_sum]

/-- n = 3 の縮退:1 + 3 + 5 = 9 = 3² -/
theorem degeneracy_three : ∑ l ∈ Finset.range 3, (2 * l + 1) = 9 := by
  norm_num [degeneracy_sum]

/-- 【Q3】S³ 上の次数 k の球面調和関数の次元は (k+1)² で、l 分解の和と一致する
水素の準位 n = k+1 の束縛状態が S³ 調和関数として n² 重に縮退することの数え上げ -/
theorem s3_harmonic_dim (k : ℕ) :
    (k + 1) ^ 2 = ∑ l ∈ Finset.range (k + 1), (2 * l + 1) :=
  (degeneracy_sum (k + 1)).symm

/-! ### Fock の立体射影とエネルギー準位 -/

/-- Fock 射影の多項式恒等式:(|p|² − p₀²)² + 4p₀²|p|² = (|p|² + p₀²)² -/
theorem fock_poly (p0 p1 p2 p3 : ℝ) :
    (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) ^ 2 + 4 * p0 ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2)
      = (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2 := by ring

/-- 【Q3】Fock の立体射影は S³ の上に落ちる:ξ₀ = (|p|² − p₀²)/(|p|² + p₀²)、
ξ_i = 2p₀p_i/(|p|² + p₀²) と置くと ξ₀² + ξ₁² + ξ₂² + ξ₃² = 1 -/
theorem fock_on_sphere (p0 p1 p2 p3 : ℝ) (h : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0) :
    ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) ^ 2
      + (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) ^ 2
      + (2 * p0 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) ^ 2
      + (2 * p0 * p3 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) ^ 2 = 1 := by
  field_simp
  linear_combination fock_poly p0 p1 p2 p3

/-- 水素のエネルギー準位 E_n = −1/(2n²)(原子単位) -/
def hydrogenEnergy (n : ℕ) : ℚ := -1 / (2 * (n : ℚ) ^ 2)

/-- E₁ = −1/2 -/
theorem hydrogenEnergy_one : hydrogenEnergy 1 = -1 / 2 := by norm_num [hydrogenEnergy]

/-- E₂ = −1/8 -/
theorem hydrogenEnergy_two : hydrogenEnergy 2 = -1 / 8 := by norm_num [hydrogenEnergy]

/-- E₃ = −1/18 -/
theorem hydrogenEnergy_three : hydrogenEnergy 3 = -1 / 18 := by norm_num [hydrogenEnergy]

/-- 【Q3】Fock の尺度との対応:E_n = −p₀²/2(p₀ = 1/n)
束縛エネルギー E = −p₀²/2 で決まる p₀ が立体射影の尺度になることの代数形 -/
theorem fock_energy (n : ℕ) (hn : (n : ℚ) ≠ 0) :
    hydrogenEnergy n = -((n : ℚ)⁻¹ ^ 2) / 2 := by
  rw [hydrogenEnergy]
  field_simp
  ring

end CFT.Q3
