/-
  F1: 共形結合した自由スカラー場を ℝ × S³ で量子化（モード分解 → フォック空間）
  （命題帳 F1 の第1段：有限モード切断での振動子代数）

  物理の設定（命題帳 F の節）: アインシュタイン静的宇宙 ℝ × S³（半径 1）の上で
  共形結合スカラー □̂φ = φ を量子化する。式の形は共形因子 Ω の式 □̂Ω = Ω
  （足場 `CFT.Conformal`、`ConformalFrameOmega.lean`）と同じ。

  モード分解（外部の標準事実、本ファイルでは代数として確認する部分のみ証明）:
  S³ 上のスカラー球面調和関数は次数 l ≥ 0 で、−Δ_{S³} の固有値は l(l+2)、
  縮退は (l+1)²。共形結合の項は R/6 = 1（R = 6）なので
    ω² = l(l+2) + 1 = (l+1)²、すなわち ω_n = n（n = l+1 ≥ 1）、縮退 n²。
  これは重力子（R3/QG5c、ω = n、縮退 2(n²−4)）と周波数は同じで縮退だけ違う。
  各モードは周波数 n の調和振動子で、準位は n(k + 1/2)。

  振動子代数の具体モデル: Mathlib にフォック空間の解析的構成は無いので、
  1 モードの振動子代数を多項式環 ℝ[X] の上の実現で与える:
    消滅演算子 a = d/dX、生成演算子 a† = X 倍。
  この実現では [a, a†] = 1 が微分の積の公式からそのまま出て（`f1_commutator`）、
  数演算子 N = a†a は X^k を固有値 k の固有状態にし（`f1_number_eigen`）、
  真空は 1（定数多項式）で a·1 = 0（`f1_annihilate_vacuum`）、
  (a†)^k·1 = X^k（`f1_creation_pow_vacuum`）。すなわち占有数表示の
  代数構造（真空・生成・消滅・数演算子・ハミルトニアン固有値）は
  このモデルで完全に具体化される。

  ハミルトニアンと零点エネルギー:
  H = Σ_n ω_n (N_n + 1/2)。殻 n の零点は縮退 n² × n/2 = n³/2。
  切断 N までの和は (1/2)Σ_{n≤N} n³ = (N(N+1)/2)²/2（四次発散）。
  ゼータ繰り込みした値 (1/2)ζ(−3) = (1/2)(1/120) = 1/240 は F4 の値で、
  ツリー内では `CFT.QG5b.qg5b_f4_all_sum`（QG5bF4ZeroPoint.lean）に
  入力値として現れる。本ファイルでは導出せず、その値との接続だけを
  `f1_f4_scalar_zp` として記録する（ζ(−3) = 1/120 自体は外部）。

  残る部分（正直な記録）:
  * 異なるモード同士の交換関係 [a_n, a†_m] = δ_{nm} は多変数多項式環
    （テンソル積）での実現が要り、本段では扱わない。
  * 無限モードのフォック空間の解析的構成（完備化、H の自己随伴性、
    場の演算子 φ(η, x) の分布としての定義）は Mathlib の範囲を超える。
  * 球面調和関数の存在・完全性（−Δ_{S³} のスペクトルそのもの）は外部。
    ここで証明するのは固有値の代数関係 ω² = l(l+2)+1 = (l+1)² と
    それ以降の振動子代数だけである。

  sympy 照合: l(l+2)+1 = (l+1)²、Σ_{n=1}^N n³ = (N(N+1)/2)²、
  (1/2)ζ(−3) = 1/240、殻の零点 n²·(n/2) = n³/2。
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Real Polynomial

namespace CFT.F1

/-! ### F1-1: モード周波数と縮退 -/

/-- 共形結合込みの周波数の二乗: −Δ_{S³} の固有値 l(l+2) に共形項 R/6 = 1 を
加えると (l+1)² になる。n = l+1 と置けば ω_n = n -/
theorem f1_freq_sq (l : ℕ) : (l : ℝ) * (l + 2) + 1 = (l + 1) ^ 2 := by
  ring

/-- 縮退: 次数 l のスカラー球面調和関数の次元は (l+1)² = n²（n = l+1） -/
def f1Degeneracy (n : ℕ) : ℕ := n ^ 2

/-- 縮退の具体値: n = 1, 2, 3 で 1, 4, 9 -/
theorem f1_degeneracy_values :
    f1Degeneracy 1 = 1 ∧ f1Degeneracy 2 = 4 ∧ f1Degeneracy 3 = 9 := by
  norm_num [f1Degeneracy]

/-- 縮退は殻の番号 n = l+1 で書ける: deg(l) = (l+1)² -/
theorem f1_degeneracy_shift (l : ℕ) : (l + 1) ^ 2 = f1Degeneracy (l + 1) := rfl

/-! ### F1-2: 古典モードは周波数 n の調和振動子 -/

/-- モード関数の第1微分 -/
theorem f1_mode_hasDerivAt (A B : ℝ) (n : ℕ) (η : ℝ) :
    HasDerivAt (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))
      (-A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η)) η := by
  have hlin : HasDerivAt (fun η : ℝ => (n : ℝ) * η) (n : ℝ) η := by
    simpa using (hasDerivAt_id η).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun η => Real.cos ((n : ℝ) * η))
      (-(Real.sin ((n : ℝ) * η)) * (n : ℝ)) η := hlin.cos
  have hsin : HasDerivAt (fun η => Real.sin ((n : ℝ) * η))
      (Real.cos ((n : ℝ) * η) * (n : ℝ)) η := hlin.sin
  have h3 := (hcos.const_mul A).add (hsin.const_mul B)
  exact h3.congr_deriv (by ring)

/-- モード関数の第2微分 -/
theorem f1_mode_hasDerivAt₂ (A B : ℝ) (n : ℕ) (η : ℝ) :
    HasDerivAt
      (fun η => -A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η))
      (-A * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * η)
        - B * (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * η)) η := by
  have hlin : HasDerivAt (fun η : ℝ => (n : ℝ) * η) (n : ℝ) η := by
    simpa using (hasDerivAt_id η).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun η => Real.cos ((n : ℝ) * η))
      (-(Real.sin ((n : ℝ) * η)) * (n : ℝ)) η := hlin.cos
  have hsin : HasDerivAt (fun η => Real.sin ((n : ℝ) * η))
      (Real.cos ((n : ℝ) * η) * (n : ℝ)) η := hlin.sin
  have h3 := (hsin.const_mul (-A * (n : ℝ))).add (hcos.const_mul (B * (n : ℝ)))
  exact h3.congr_deriv (by ring)

/-- モード方程式 φ″ + n²φ = 0: □̂φ = φ をモード分解した各成分の方程式
（η 依存性は周波数 n の振動子、S³ 依存性は固有値 n² − 1 = l(l+2)） -/
theorem f1_mode_ode (A B : ℝ) (n : ℕ) (η : ℝ) :
    deriv (deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))) η
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η)) = 0 := by
  have hderiv : deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))
      = fun η => -A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η) := by
    funext x
    exact (f1_mode_hasDerivAt A B n x).deriv
  rw [hderiv, (f1_mode_hasDerivAt₂ A B n η).deriv]
  ring

/-- モードの古典エネルギー (1/2)(φ′² + n²φ²) = (n²/2)(A² + B²) は η によらない -/
theorem f1_mode_energy (A B : ℝ) (n : ℕ) (η : ℝ) :
    (1 / 2 : ℝ) * ((-A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η)) ^ 2
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η)
        + B * Real.sin ((n : ℝ) * η)) ^ 2)
    = ((n : ℝ) ^ 2 / 2) * (A ^ 2 + B ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * η)
  linear_combination ((n : ℝ) ^ 2 * (A ^ 2 + B ^ 2) / 2) * hsc

/-! ### F1-3: 振動子代数（多項式モデル: a = d/dX、a† = X 倍） -/

/-- 生成演算子の占有基底への作用: a† X^k = X^{k+1} -/
theorem f1_creation_raise (k : ℕ) : (X : ℝ[X]) * X ^ k = X ^ (k + 1) :=
  (pow_succ' X k).symm

/-- 消滅演算子の占有基底への作用: a X^{k+1} = (k+1) X^k -/
theorem f1_annihilation_lower (k : ℕ) :
    derivative ((X : ℝ[X]) ^ (k + 1)) = C ((k : ℝ) + 1) * X ^ k := by
  rw [derivative_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- 交換関係 [a, a†] = 1: 任意の多項式 p に対して a(a†p) − a†(a p) = p。
微分の積の公式 derivative (X * p) = p + X * derivative p から出る -/
theorem f1_commutator (p : ℝ[X]) :
    derivative (X * p) - X * derivative p = p := by
  rw [derivative_mul, derivative_X]
  simp only [one_mul]
  rw [add_sub_cancel_right]

/-- [a, a] = 0（自明な交換関係の確認） -/
theorem f1_commutator_self (p : ℝ[X]) :
    derivative (derivative p) - derivative (derivative p) = 0 := by
  simp

/-- 真空（定数多項式 1）は消滅演算子で消える: a·1 = 0 -/
theorem f1_annihilate_vacuum : derivative (1 : ℝ[X]) = 0 := derivative_one

/-- 数演算子 N = a†a の固有値: N X^k = k X^k（占有数表示） -/
theorem f1_number_eigen (k : ℕ) :
    (X : ℝ[X]) * derivative (X ^ k) = C (k : ℝ) * X ^ k := by
  cases k with
  | zero => simp
  | succ k =>
      rw [derivative_X_pow]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      ring

/-- 生成演算子の冪を真空に作用させると占有基底になる: (a†)^k · 1 = X^k -/
theorem f1_creation_pow_vacuum (k : ℕ) :
    (fun p : ℝ[X] => X * p)^[k] 1 = X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']

/-- 1 モードのハミルトニアン H_ω = ω(N + 1/2)（作用素としての定義） -/
noncomputable def f1Hamiltonian (ω : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ω • (X * derivative p + (1 / 2 : ℝ) • p)

/-- ハミルトニアンの固有値: H_ω X^k = ω(k + 1/2) X^k（振動子の準位） -/
theorem f1_hamiltonian_eigen (ω : ℝ) (k : ℕ) :
    f1Hamiltonian ω (X ^ k) = C (ω * ((k : ℝ) + 1 / 2)) * X ^ k := by
  unfold f1Hamiltonian
  rw [f1_number_eigen]
  simp only [smul_eq_C_mul]
  have h3 : (C (ω * ((k : ℝ) + 1 / 2)) : ℝ[X])
      = C ω * (C (k : ℝ) + C (1 / 2 : ℝ)) := by
    rw [← C_add, ← C_mul]
  rw [h3]
  ring

/-- 真空エネルギー: H_ω·1 = (ω/2)·1（零点エネルギー ω/2 の出所） -/
theorem f1_vacuum_energy (ω : ℝ) :
    f1Hamiltonian ω 1 = C (ω / 2) * 1 := by
  have h := f1_hamiltonian_eigen ω 0
  simp only [pow_zero, Nat.cast_zero, zero_add] at h
  rw [h]
  congr 1
  ring

/-! ### F1-4: 殻の零点エネルギーと切断和 -/

/-- 殻 n の零点エネルギー: 縮退 n² × モードあたりの零点 n/2 = n³/2 -/
theorem f1_shell_zp (n : ℕ) :
    (f1Degeneracy n : ℚ) * ((n : ℚ) / 2) = (n : ℚ) ^ 3 / 2 := by
  simp only [f1Degeneracy]
  push_cast
  ring

/-- 三乗和の閉形式: Σ_{n=0}^{N} n³ = (N(N+1)/2)² -/
theorem f1_sum_cubes (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℚ) ^ 3 = ((N : ℚ) * (N + 1) / 2) ^ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- 切断 N までの零点エネルギー（n = 0 の殻は空なので range でよい）:
Z(N) = Σ n³/2 = (N(N+1)/2)²/2。四次発散する -/
theorem f1_zp_cutoff (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℚ) ^ 3 / 2 = ((N : ℚ) * (N + 1) / 2) ^ 2 / 2 := by
  rw [← Finset.sum_div, f1_sum_cubes]

/-- 切断和の具体値: Z(1) = 1/2、Z(2) = 9/2、Z(3) = 18 -/
theorem f1_zp_cutoff_values :
    (∑ n ∈ Finset.range 2, (n : ℚ) ^ 3 / 2) = 1 / 2 ∧
    (∑ n ∈ Finset.range 3, (n : ℚ) ^ 3 / 2) = 9 / 2 ∧
    (∑ n ∈ Finset.range 4, (n : ℚ) ^ 3 / 2) = 18 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Finset.sum_range_succ]

/-- F4 のスカラー零点エネルギー 1/240 との接続（記録）:
繰り込み値 (1/2)ζ(−3) = 1/240 は (1/2)·(1/120) という形であり、
ζ(−3) = 1/120 の部分は外部の入力。ツリー内では
`CFT.QG5b.qg5b_f4_all_sum_corrected` に 1/240 が入力値として現れる
（旧 `qg5b_f4_all_sum` は YM 零点 33/40 の誤読を含むため参照しない） -/
theorem f1_f4_scalar_zp : (1 / 2 : ℚ) * (1 / 120) = 1 / 240 := by norm_num

/-! ### F1-5: 有限モード切断でのフォック空間（占有数表示のエネルギー） -/

/-- 有限のモード集合 s と占有数 m : ℕ → ℕ（殻 n の各モードが一様に m n 個
占有されている場合）に対する全エネルギー:
E(s, m) = Σ_{n ∈ s} n² · n · (m n + 1/2) -/
def f1Energy (s : Finset ℕ) (m : ℕ → ℕ) : ℚ :=
  ∑ n ∈ s, (n : ℚ) ^ 2 * (n : ℚ) * ((m n : ℚ) + 1 / 2)

/-- 全粒子数（殻 n の縮退 n² × 占有数 m n の和） -/
def f1ParticleNumber (s : Finset ℕ) (m : ℕ → ℕ) : ℚ :=
  ∑ n ∈ s, (n : ℚ) ^ 2 * (m n : ℚ)

/-- エネルギーの分解: E(s, m) = 励起エネルギー Σ n³·m n + 零点 Σ n³/2 -/
theorem f1_energy_split (s : Finset ℕ) (m : ℕ → ℕ) :
    f1Energy s m
      = (∑ n ∈ s, (n : ℚ) ^ 3 * (m n : ℚ)) + ∑ n ∈ s, (n : ℚ) ^ 3 / 2 := by
  unfold f1Energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- 真空（占有数すべて 0）のエネルギーは零点エネルギーの和 -/
theorem f1_vacuum_energy_sum (s : Finset ℕ) :
    f1Energy s (fun _ => 0) = ∑ n ∈ s, (n : ℚ) ^ 3 / 2 := by
  rw [f1_energy_split]
  simp

/-- 励起エネルギーは非負: E(s, m) ≥ E(s, 0)。真空が基底状態 -/
theorem f1_energy_ge_vacuum (s : Finset ℕ) (m : ℕ → ℕ) :
    f1Energy s (fun _ => 0) ≤ f1Energy s m := by
  rw [f1_energy_split s m, f1_vacuum_energy_sum s]
  have h : (0 : ℚ) ≤ ∑ n ∈ s, (n : ℚ) ^ 3 * (m n : ℚ) := by
    apply Finset.sum_nonneg
    intro n _
    positivity
  linarith

/-- 真空の粒子数は 0 -/
theorem f1_vacuum_particle_number (s : Finset ℕ) :
    f1ParticleNumber s (fun _ => 0) = 0 := by
  simp [f1ParticleNumber]

/-- 1 粒子状態（殻 j の各モードに 1 個…ではなく、占有を定数 1 にした
一様 1 占有）の粒子数は縮退の和 Σ n² -/
theorem f1_one_occupation_particle_number (s : Finset ℕ) :
    f1ParticleNumber s (fun _ => 1) = ∑ n ∈ s, (n : ℚ) ^ 2 := by
  simp [f1ParticleNumber]

end CFT.F1
