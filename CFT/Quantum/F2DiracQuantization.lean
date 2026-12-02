/-
  F2: 自由ディラック場を ℝ × S³ で量子化（有限モードの核）

  命題帳 F2（足場: S3DiracReduction、SpinCurvatureS3）。単位 S³ 上の
  ディラック作用素のスペクトルは ±(n + 3/2)（n = 0, 1, 2, …）で、
  各符号の縮退は (n+1)(n+2)。これはツリー内では
  * `CFT.FER.fer_free_plus` / `fer_free_minus`（FermionDiracSpectrum）:
    λ = 0 で 2j + 3/2 と −(2j + 1/2)、すなわち n = 2j での ±(n + 3/2)
  * `CFT.S3Dirac.level_singlet` / `level_triplet'`（S3DiracReduction）:
    左不変断面への還元 D = 3/2 + λΣσ⊗σ、一重項 3/2 − 3λ・三重項 3/2 + λ
  として入っている。本モジュールはその上の量子化の代数の核を有限モードで
  形式化する:

  1. スペクトル側: ω_n = n + 3/2、縮退 (n+1)(n+2)、殻ごとの零点エネルギー
     −(縮退)·ω_n（粒子・反粒子の対で −(1/2)ω ずつ）の切断和の閉形式
     E₀(N) = −(N+1)(N+2)²(N+3)/4（四次発散。繰り込みは残り）。
     なお ζ 正則化した値は sympy の Hurwitz ζ で照合済み:
     Σ_n (n+1)(n+2)(n+3/2) の正則化値 = −17/960、よって E₀^reg = +17/960
     （S³ 上のディラック場のカシミールエネルギーの標準値。命題帳 F4 の
     照合リストにはディラック場の値がまだ無いので、照合はここが初出）。
  2. 1 モードの反交換代数: a = !![0,1;0,0]、a† = !![0,0;1,0] に対し
     {a, a†} = 1、a² = (a†)² = 0（パウリ排他）、数演算子 N = a†a = diag(0,1)、
     N² = N、H = ω(N − 1/2) の固有値 ∓ω/2（真空 −ω/2 が零点エネルギー）。
  3. 2 モードの Jordan–Wigner 表示: b₀ = a ⊗ 1、b₁ = Z ⊗ a（Z = diag(1,−1)）
     に対し全反交換関係 {b_i, b†_j} = δ_ij、{b_i, b_j} = {b†_i, b†_j} = 0 を
     具体的行列で証明。数演算子は N₀ = N ⊗ 1、N₁ = 1 ⊗ N で可換・冪等。
     H₂ は占有配位の対角行列、電荷 Q = N₀ − N₁（モード 0 = 粒子、
     モード 1 = 反粒子と読む）も対角で真空 0・粒子 +1・反粒子 −1。
     sympy で N = 2, 3 の JW 行列の全反交換関係を照合済み。
  4. 一般の有限モード（添字集合 ι）: フォック配位空間 ι → Fin 2
     （次元 2^|ι|、ι = Fin N で 2^N）、占有基底で対角な演算子の固有値方程式、
     ハミルトニアン H = Σ_j ω_j (N_j − 1/2) の固有値と基底エネルギー
     −(1/2)Σω_j、正規順序した電荷 Q = Σ_j (N_{b,j} − N_{d,j}) の
     真空 0・1 粒子 +1。

  残り（レポート F2.md に記録）: 一般 N での JW 演算子そのものの行列表示と
  反交換関係の帰納的証明（ここでは N ≤ 2 の具体行列＋対角な観測量の一般形
  まで）、無限モード極限とフォック空間の解析的構成、場の演算子 ψ(x) の構成、
  共形変換でトールマン宇宙へ移す部分（F5）。
-/
import CFT.Quantum.S3DiracReduction
import CFT.Quantum.FermionDiracSpectrum

open Matrix

namespace CFT.F2

/-! ### 1. スペクトルと零点エネルギーの切断和 -/

/-- ディラック固有値の絶対値 ω_n = n + 3/2（単位 S³、ℏ = R = 1） -/
noncomputable def omega (n : ℕ) : ℝ := n + 3 / 2

/-- 殻 n の縮退 (n+1)(n+2)（各符号ごと） -/
def deg (n : ℕ) : ℕ := (n + 1) * (n + 2)

theorem omega_pos (n : ℕ) : 0 < omega n := by
  unfold omega
  positivity

/-- `CFT.FER.fer_free_plus` の 2j + 3/2 との一致（n = 2j） -/
theorem omega_eq_fer (n : ℕ) : omega n = 2 * ((n : ℝ) / 2) + 3 / 2 := by
  unfold omega
  ring

theorem deg_pos (n : ℕ) : 0 < deg n :=
  Nat.mul_pos (by omega) (by omega)

/-- 殻 n の零点エネルギー: 粒子・反粒子あわせて −(縮退)·ω_n
（各モード −(1/2)ω_n、モード数は縮退×2 本） -/
def shellZP (n : ℕ) : ℚ := -((deg n : ℚ)) * (n + 3 / 2)

/-- 切断 N までの零点エネルギー E₀(N) = Σ_{n≤N} shellZP n -/
def zpCutoff (N : ℕ) : ℚ := ∑ n ∈ Finset.range (N + 1), shellZP n

/-- E₀(N) の閉形式: −(N+1)(N+2)²(N+3)/4（四次発散、繰り込みは残り）。
sympy で Σ (n+1)(n+2)(2n+3) = (N+1)(N+2)²(N+3)/2 と照合済み。 -/
theorem zpCutoff_closed (N : ℕ) :
    zpCutoff N = -(((N : ℚ) + 1) * ((N : ℚ) + 2) ^ 2 * ((N : ℚ) + 3)) / 4 := by
  induction N with
  | zero => norm_num [zpCutoff, shellZP, deg, Finset.sum_range_succ]
  | succ N ih =>
    have hsum : zpCutoff (N + 1) = zpCutoff N + shellZP (N + 1) := by
      simp only [zpCutoff, Finset.sum_range_succ]
    rw [hsum, ih]
    simp only [shellZP, deg]
    push_cast
    ring

/-! ### 2. 1 モードの反交換代数 -/

/-- 消滅演算子 a = !![0, 1; 0, 0] -/
def aOp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- 生成演算子 a† = !![0, 0; 1, 0] -/
def aDag : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- パリティ Z = diag(1, −1)（JW 列に使う） -/
def zOp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- 数演算子 N = a† a -/
noncomputable def numOp : Matrix (Fin 2) (Fin 2) ℂ := aDag * aOp

/-- 反交換関係 {a, a†} = 1 -/
theorem car_one_mode : aOp * aDag + aDag * aOp = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aOp, aDag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- a² = 0 -/
theorem aOp_sq : aOp * aOp = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- (a†)² = 0（パウリ排他: 同じモードは二重に占有できない） -/
theorem aDag_sq : aDag * aDag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aDag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- 数演算子は占有数の対角行列 diag(0, 1) -/
theorem numOp_eq : numOp = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numOp, aOp, aDag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- N² = N（固有値は 0/1 のみ = 占有数は 0 か 1） -/
theorem numOp_idem : numOp * numOp = numOp := by
  rw [numOp_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- a† は真空を占有状態にする -/
theorem aDag_creates : aDag *ᵥ ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;>
    simp [aDag, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- a は占有状態を真空にする -/
theorem aOp_annihilates : aOp *ᵥ ![0, 1] = ![1, 0] := by
  ext i
  fin_cases i <;>
    simp [aOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- a は真空を消す -/
theorem aOp_vacuum : aOp *ᵥ ![1, 0] = 0 := by
  ext i
  fin_cases i <;>
    simp [aOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- 1 モードのハミルトニアン H = ω(N − 1/2) -/
noncomputable def hOne (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := w • (numOp - (1 / 2 : ℂ) • 1)

/-- H は対角で固有値は ∓ω/2 -/
theorem hOne_eq (w : ℂ) : hOne w = !![-(w / 2), 0; 0, w / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hOne, numOp, aOp, aDag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring) <;> (try norm_num)

/-- 真空のエネルギー = −ω/2（零点エネルギー） -/
theorem hOne_vac (w : ℂ) : hOne w *ᵥ ![1, 0] = (-(w / 2)) • ![1, 0] := by
  rw [hOne_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;>
    (try ring)

/-- 占有状態のエネルギー = +ω/2 -/
theorem hOne_occ (w : ℂ) : hOne w *ᵥ ![0, 1] = (w / 2) • ![0, 1] := by
  rw [hOne_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;>
    (try ring)

/-! ### 3. 2 モードの Jordan–Wigner 表示 -/

/-- JW 表示の生成・消滅演算子: b₀ = a ⊗ 1、b₁ = Z ⊗ a -/
def bOp : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![Matrix.kroneckerMap (· * ·) aOp 1, Matrix.kroneckerMap (· * ·) zOp aOp]

/-- b₀† = a† ⊗ 1、b₁† = Z ⊗ a† -/
def bDag : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![Matrix.kroneckerMap (· * ·) aDag 1, Matrix.kroneckerMap (· * ·) zOp aDag]

/-- 2 モードの数演算子 N_i = b†_i b_i -/
noncomputable def numTwo (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := bDag i * bOp i

/-- 全反交換関係 {b_i, b†_j} = δ_ij（sympy で N = 2, 3 とも照合済み） -/
theorem car_two (i j : Fin 2) :
    bOp i * bDag j + bDag j * bOp i = if i = j then 1 else 0 := by
  have hz : zOp * zOp = 1 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hza : aOp * zOp + zOp * aOp = 0 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [aOp, zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hzd : zOp * aDag + aDag * zOp = 0 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [aDag, zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : bOp 0 * bDag 0 + bDag 0 * bOp 0 = 1 := by
    simp only [bOp, bDag, Matrix.cons_val_zero]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
      ← Matrix.kroneckerMap_add_left (· * ·) add_mul, car_one_mode,
      Matrix.kroneckerMap_one_one _ zero_mul mul_zero (one_mul _)]
  have h11 : bOp 1 * bDag 1 + bDag 1 * bOp 1 = 1 := by
    simp only [bOp, bDag, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hz,
      ← Matrix.kroneckerMap_add_right (· * ·) mul_add, car_one_mode,
      Matrix.kroneckerMap_one_one _ zero_mul mul_zero (one_mul _)]
  have h01 : bOp 0 * bDag 1 + bDag 1 * bOp 0 = 0 := by
    simp only [bOp, bDag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      ← Matrix.kroneckerMap_add_left (· * ·) add_mul, hza]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  have h10 : bOp 1 * bDag 0 + bDag 0 * bOp 1 = 0 := by
    simp only [bOp, bDag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
      ← Matrix.kroneckerMap_add_left (· * ·) add_mul, hzd]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  fin_cases i <;> fin_cases j
  · show bOp 0 * bDag 0 + bDag 0 * bOp 0 = if (0 : Fin 2) = 0 then 1 else 0
    rw [if_pos rfl]; exact h00
  · show bOp 0 * bDag 1 + bDag 1 * bOp 0 = if (0 : Fin 2) = 1 then 1 else 0
    rw [if_neg (by decide)]; exact h01
  · show bOp 1 * bDag 0 + bDag 0 * bOp 1 = if (1 : Fin 2) = 0 then 1 else 0
    rw [if_neg (by decide)]; exact h10
  · show bOp 1 * bDag 1 + bDag 1 * bOp 1 = if (1 : Fin 2) = 1 then 1 else 0
    rw [if_pos rfl]; exact h11

/-- {b_i, b_j} = 0 -/
theorem bb_two (i j : Fin 2) : bOp i * bOp j + bOp j * bOp i = 0 := by
  have hza : aOp * zOp + zOp * aOp = 0 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [aOp, zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hz : zOp * zOp = 1 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : bOp 0 * bOp 0 + bOp 0 * bOp 0 = 0 := by
    simp only [bOp, Matrix.cons_val_zero]
    rw [← Matrix.mul_kronecker_mul, aOp_sq, mul_one]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  have h01 : bOp 0 * bOp 1 + bOp 1 * bOp 0 = 0 := by
    simp only [bOp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      ← Matrix.kroneckerMap_add_left (· * ·) add_mul, hza]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  have h11 : bOp 1 * bOp 1 + bOp 1 * bOp 1 = 0 := by
    simp only [bOp, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, hz, aOp_sq]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  fin_cases i <;> fin_cases j
  · show bOp 0 * bOp 0 + bOp 0 * bOp 0 = 0; exact h00
  · show bOp 0 * bOp 1 + bOp 1 * bOp 0 = 0; exact h01
  · show bOp 1 * bOp 0 + bOp 0 * bOp 1 = 0
    rw [add_comm]; exact h01
  · show bOp 1 * bOp 1 + bOp 1 * bOp 1 = 0; exact h11

/-- {b†_i, b†_j} = 0 -/
theorem bdbd_two (i j : Fin 2) : bDag i * bDag j + bDag j * bDag i = 0 := by
  have hzd : aDag * zOp + zOp * aDag = 0 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [aDag, zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hz : zOp * zOp = 1 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : bDag 0 * bDag 0 + bDag 0 * bDag 0 = 0 := by
    simp only [bDag, Matrix.cons_val_zero]
    rw [← Matrix.mul_kronecker_mul, aDag_sq, mul_one]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  have h01 : bDag 0 * bDag 1 + bDag 1 * bDag 0 = 0 := by
    simp only [bDag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      ← Matrix.kroneckerMap_add_left (· * ·) add_mul, hzd]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  have h11 : bDag 1 * bDag 1 + bDag 1 * bDag 1 = 0 := by
    simp only [bDag, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, hz, aDag_sq]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  fin_cases i <;> fin_cases j
  · show bDag 0 * bDag 0 + bDag 0 * bDag 0 = 0; exact h00
  · show bDag 0 * bDag 1 + bDag 1 * bDag 0 = 0; exact h01
  · show bDag 1 * bDag 0 + bDag 0 * bDag 1 = 0
    rw [add_comm]; exact h01
  · show bDag 1 * bDag 1 + bDag 1 * bDag 1 = 0; exact h11

/-- (b_i)² = 0（2 モードでもパウリ排他） -/
theorem bOp_sq (i : Fin 2) : bOp i * bOp i = 0 := by
  have hz : zOp * zOp = 1 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [zOp, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · show bOp 0 * bOp 0 = 0
    simp only [bOp, Matrix.cons_val_zero]
    rw [← Matrix.mul_kronecker_mul, aOp_sq, mul_one]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]
  · show bOp 1 * bOp 1 = 0
    simp only [bOp, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, hz, aOp_sq]
    ext ⟨p, q⟩ ⟨r, s⟩ <;> simp [Matrix.kroneckerMap_apply]

/-- N₀ = N ⊗ 1 -/
theorem numTwo_zero : numTwo 0 = Matrix.kroneckerMap (· * ·) numOp 1 := by
  have h : numTwo 0 = Matrix.kroneckerMap (· * ·) (aDag * aOp) 1 := by
    show bDag 0 * bOp 0 = Matrix.kroneckerMap (· * ·) (aDag * aOp) 1
    simp only [bOp, bDag, Matrix.cons_val_zero]
    rw [← Matrix.mul_kronecker_mul, mul_one]
  exact h

/-- N₁ = 1 ⊗ N（JW 列の Z は二乗すると消える） -/
theorem numTwo_one : numTwo 1 = Matrix.kroneckerMap (· * ·) 1 numOp := by
  have hz : zOp * zOp = 1 := by
    ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [zOp, Matrix.mul_apply, Fin.sum_univ_two]
  have h : numTwo 1 = Matrix.kroneckerMap (· * ·) 1 (aDag * aOp) := by
    show bDag 1 * bOp 1 = Matrix.kroneckerMap (· * ·) 1 (aDag * aOp)
    simp only [bOp, bDag, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Matrix.mul_kronecker_mul, hz]
  exact h

/-- N_i² = N_i（占有数は 0/1） -/
theorem numTwo_idem (i : Fin 2) : numTwo i * numTwo i = numTwo i := by
  fin_cases i
  · show numTwo 0 * numTwo 0 = numTwo 0
    rw [numTwo_zero, ← Matrix.mul_kronecker_mul, numOp_idem, mul_one, ← numTwo_zero]
  · show numTwo 1 * numTwo 1 = numTwo 1
    rw [numTwo_one, ← Matrix.mul_kronecker_mul, numOp_idem, mul_one, ← numTwo_one]

/-- 占有数 0/1 を ℂ の値として読む -/
def occ (x : Fin 2) : ℂ := if x = 0 then 0 else 1

theorem occ_zero : occ 0 = 0 := if_pos rfl

theorem occ_one : occ 1 = 1 := if_neg (by decide)

/-- 2 モードのハミルトニアン H₂ = ω₀(N₀ − 1/2) + ω₁(N₁ − 1/2) -/
noncomputable def hTwo (w0 w1 : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  w0 • (numTwo 0 - (1 / 2 : ℂ) • 1) + w1 • (numTwo 1 - (1 / 2 : ℂ) • 1)

/-- H₂ は占有配位 (c₀, c₁) で対角、固有値は ω₀(c₀ − 1/2) + ω₁(c₁ − 1/2) -/
theorem hTwo_diag (w0 w1 : ℂ) :
    hTwo w0 w1 = fun c d => if c = d then w0 * (occ c.1 - 1 / 2) + w1 * (occ c.2 - 1 / 2) else 0 := by
  simp only [hTwo, numTwo_zero, numTwo_one]
  ext ⟨p, q⟩ ⟨r, s⟩ <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [numOp, aOp, aDag, occ, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    (try ring) <;> (try norm_num) <;> (try split_ifs with h) <;>
    (try exact absurd h (by decide)) <;> (try ring) <;> (try norm_num)

/-- 電荷 Q = N₀ − N₁（モード 0 を粒子、モード 1 を反粒子と読む） -/
noncomputable def qTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := numTwo 0 - numTwo 1

/-- Q は対角で固有値は c₀ − c₁（真空 0、粒子 +1、反粒子 −1、対 0） -/
theorem qTwo_diag :
    qTwo = fun c d => if c = d then occ c.1 - occ c.2 else 0 := by
  simp only [qTwo, numTwo_zero, numTwo_one]
  ext ⟨p, q⟩ ⟨r, s⟩ <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [numOp, aOp, aDag, occ, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    (try ring) <;> (try norm_num)

/-- 占有基底ベクトル（配位 c にデルタ） -/
def basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Fin 2) : (ι → Fin 2) → ℂ :=
  fun d => if d = c then 1 else 0

/-- 配位で対角な演算子 -/
def diagOp {ι : Type*} [Fintype ι] [DecidableEq ι] (E : (ι → Fin 2) → ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun c d => if c = d then E c else 0

/-- 対角演算子の固有値方程式: diagOp E |c⟩ = E(c) |c⟩ -/
theorem diagOp_mulVec_basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (E : (ι → Fin 2) → ℂ)
    (c : ι → Fin 2) :
    diagOp E *ᵥ basisVec c = E c • basisVec c := by
  ext d
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases h : d = c
  · subst h
    rw [Finset.sum_eq_single d
      (fun b _ hb => by simp [diagOp, basisVec, hb, Ne.symm hb]) (by simp)]
    simp [diagOp, basisVec]
  · have hz : ∀ b ∈ (Finset.univ : Finset (ι → Fin 2)), diagOp E d b * basisVec c b = 0 := by
      intro b _
      by_cases hb : b = c
      · subst hb
        simp [diagOp, basisVec, h]
      · simp [diagOp, basisVec, hb]
    have hsum := Finset.sum_eq_zero hz
    rw [hsum]
    simp [basisVec, h]

/-- フォック配位空間の次元: |Fin N → Fin 2| = 2^N -/
theorem fock_card (N : ℕ) : Fintype.card (Fin N → Fin 2) = 2 ^ N := by
  rw [Fintype.card_pi]
  simp [Fintype.card_fin, Finset.prod_const, Finset.card_univ]

/-- 一般の有限モードのハミルトニアン H = Σ_j ω_j (N_j − 1/2)（対角形） -/
noncomputable def hamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  diagOp (fun c => ∑ j, w j * (occ (c j) - 1 / 2))

/-- H の固有値方程式: H |c⟩ = (Σ_j ω_j (c_j − 1/2)) |c⟩ -/
theorem hamiltonian_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) (c : ι → Fin 2) :
    hamiltonian w *ᵥ basisVec c = (∑ j, w j * (occ (c j) - 1 / 2)) • basisVec c :=
  diagOp_mulVec_basisVec _ _

/-- 基底エネルギーの和の形: 真空配位での固有値は −(1/2) Σ_j ω_j -/
theorem ground_energy_sum {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (∑ j, w j * (occ ((0 : ι → Fin 2) j) - 1 / 2)) = -(1 / 2 : ℂ) * ∑ j, w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Pi.zero_apply, occ_zero]
  ring

/-- 基底エネルギー = −(1/2)Σω（零点エネルギーの一般形） -/
theorem hamiltonian_ground {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ) :
    hamiltonian w *ᵥ basisVec 0 = (-(1 / 2 : ℂ) * ∑ j, w j) • basisVec 0 := by
  rw [hamiltonian_eigen, ground_energy_sum]

/-- 正規順序した電荷 Q = Σ_j (N_{b,j} − N_{d,j})。
モードは (粒子か反粒子か, 殻の添字) で添字づけする。 -/
noncomputable def chargeOp {ι : Type*} [Fintype ι] [DecidableEq ι] : Matrix (Bool × ι → Fin 2) (Bool × ι → Fin 2) ℂ :=
  diagOp (fun c => ∑ j, (occ (c (true, j)) - occ (c (false, j))))

/-- Q の固有値方程式 -/
theorem chargeOp_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Bool × ι → Fin 2) :
    chargeOp *ᵥ basisVec c
      = (∑ j, (occ (c (true, j)) - occ (c (false, j)))) • basisVec c :=
  diagOp_mulVec_basisVec _ _

/-- 真空の電荷は 0（正規順序） -/
theorem chargeOp_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] :
    chargeOp *ᵥ basisVec 0 = (0 : ℂ) • basisVec (0 : Bool × ι → Fin 2) := by
  rw [chargeOp_eigen]
  congr 1
  simp [Pi.zero_apply, occ_zero]

/-- 1 粒子状態の電荷は +1 -/
theorem chargeOp_one_particle {ι : Type*} [Fintype ι] [DecidableEq ι] (j0 : ι) :
    chargeOp *ᵥ basisVec (Function.update 0 (true, j0) 1)
      = (1 : ℂ) • basisVec (Function.update 0 (true, j0) (1 : Fin 2)) := by
  rw [chargeOp_eigen]
  congr 1
  have hu : ∀ j : ι,
      (Function.update (0 : Bool × ι → Fin 2) (true, j0) 1) (false, j) = 0 := by
    intro j
    have hne : (false, j) ≠ (true, j0) := by simp
    rw [Function.update_noteq hne]
    simp
  have hu2 : ∀ j : ι, j ≠ j0 →
      (Function.update (0 : Bool × ι → Fin 2) (true, j0) 1) (true, j) = 0 := by
    intro j hj
    have hne : (true, j) ≠ (true, j0) := by simp [hj]
    rw [Function.update_noteq hne]
    simp
  rw [Finset.sum_eq_single j0]
  · have h1 : (Function.update (0 : Bool × ι → Fin 2) (true, j0) 1) (true, j0) = 1 :=
      Function.update_self _ _ _
    rw [h1, hu j0, occ_one, occ_zero]
    norm_num
  · intro j _ hj
    rw [hu2 j hj, hu j, occ_zero]
    exact sub_self _
  · simp

end CFT.F2
