/-
Q3:水素原子 ― Fock の立体射影、第3段(Δ_{S³} 固有方程式の多項式核)

命題帳 Q3 の残りだった「Δ_{S³}Y = −k(k+2)Y という固有方程式そのもの」の
多項式核を Lean で形式化する。

* S³ 上のラプラシアン Δ_{S³} の ambient 表示:極座標分解
  Δ_{ℝ⁴} = ∂²_r + (3/r)∂_r + (1/r²)Δ_{S³} より、|x| = 1 上で
  Δ_{S³}F = ΔF − Σᵢⱼ xᵢxⱼ∂ᵢ∂ⱼF − 3Σᵢ xᵢ∂ᵢF.
  本段では右辺を多項式として sphLap F と定義する(これが S³ 上の
  Laplace–Beltrami の ambient 表示であることは、極座標分解の標準的事実
  として引用する。3 次元の場合の ambient 表示と球座標の内在的
  ラプラシアンの一致は sympy で照合済み)。多様体レベルの
  Laplace–Beltrami の定義からの導出そのものは本段の範囲外として残す。
* Euler 恒等式(Mathlib: IsHomogeneous.sum_X_mul_pderiv,
  IsHomogeneous.pderiv)から、k 次斉次 F に対し
  radial1 F = k • F、radial2 F = k(k−1) • F。よって
  sphLap F = euclLap F − k(k+2) • F;調和(ΔF = 0)なら
  sphLap F = −k(k+2) • F。これが固有方程式の多項式形で、第2段の
  s3LapEigen (k ↦ −k(k+2)) と一致する。
* 具体例:1 (k=0, 0)、X 0 (k=1, −3)、X 0²−X 1² (k=2, −8)、
  X 0³−3X 0X 1² (k=3, −15)。非調和の例 X 0² では
  sphLap = 2 − 8X 0² = ΔF − 8F。
* sympy による照合(2026-11-24):上の恒等式すべてと、3 次元での
  ambient 表示と内在的ラプラシアンの一致を確認済み。

残る部分(未形式化、正直に記録):(i) 多様体レベルの Laplace–Beltrami
  の定義と ambient 表示の同一視の Lean での証明(本段は ambient 表示を
  定義として採用)。(ii) 作用素版の交換関係(無限次元)。(iii) 古典 LRL
  保存との接続。
-/
import CFT.Quantum.Q3FockProjection
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace CFT.Q3

open MvPolynomial Finset

/-- 4 変数のユークリッド・ラプラシアン(多項式版). -/
noncomputable def euclLap (F : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ i, pderiv i (pderiv i F)

/-- 動径方向の 1 階作用素 Σᵢ xᵢ∂ᵢ. -/
noncomputable def radial1 (F : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ i, X i * pderiv i F

/-- 動径方向の 2 階作用素 Σᵢⱼ xᵢxⱼ∂ᵢ∂ⱼ. -/
noncomputable def radial2 (F : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ i, ∑ j, X i * X j * pderiv i (pderiv j F)

/-- S³ ラプラシアンの ambient 表示:Δ_{S³} = Δ − radial2 − 3·radial1 (|x| = 1 上). -/
noncomputable def sphLap (F : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  euclLap F - radial2 F - 3 • radial1 F

/-! ### 数値リテラルと C -/

/-- C 2 = 2 (多項式環での数値リテラル). -/
theorem C_two : (C (2 : ℝ) : MvPolynomial (Fin 4) ℝ) = 2 := by
  have h := MvPolynomial.C_eq_coe_nat (σ := Fin 4) (R := ℝ) 2
  simpa using h

/-- C 3 = 3 (多項式環での数値リテラル). -/
theorem C_three : (C (3 : ℝ) : MvPolynomial (Fin 4) ℝ) = 3 := by
  have h := MvPolynomial.C_eq_coe_nat (σ := Fin 4) (R := ℝ) 3
  simpa using h

/-! ### Euler 恒等式の 2 階版 -/

/-- Euler 恒等式の第1式(Mathlib の `IsHomogeneous.sum_X_mul_pderiv`). -/
theorem euler_first {n : ℕ} {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous n) :
    radial1 F = n • F :=
  hF.sum_X_mul_pderiv

/-- radial2 は radial1 の反復:Σⱼ xⱼ·radial1(∂ⱼF). -/
theorem radial2_eq (F : MvPolynomial (Fin 4) ℝ) :
    radial2 F = ∑ j, X j * radial1 (pderiv j F) := by
  simp only [radial2, radial1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Euler 恒等式の第2式:Σᵢⱼ xᵢxⱼ∂ᵢ∂ⱼF = k(k−1)•F. -/
theorem euler_second {n : ℕ} {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous n) :
    radial2 F = (n * (n - 1)) • F := by
  have h1 : ∀ j : Fin 4, radial1 (pderiv j F) = (n - 1) • pderiv j F :=
    fun j => (hF.pderiv (i := j)).sum_X_mul_pderiv
  have h2 : (∑ j, X j * pderiv j F) = n • F := hF.sum_X_mul_pderiv
  rw [radial2_eq]
  calc ∑ j, X j * radial1 (pderiv j F)
      = ∑ j, X j * ((n - 1) • pderiv j F) :=
        Finset.sum_congr rfl fun j _ => by rw [h1 j]
    _ = (n - 1) • ∑ j, X j * pderiv j F := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ = (n - 1) • (n • F) := by rw [h2]
    _ = (n * (n - 1)) • F := by rw [smul_smul, mul_comm (n - 1) n]

/-- 自然数の恒等式 k(k−1) + 3k = k(k+2). -/
theorem nat_euler_combine (k : ℕ) : k * (k - 1) + 3 * k = k * (k + 2) := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

/-! ### 球面ラプラシアンの固有方程式 -/

/-- k 次斉次多項式に対する sphLap の表示. -/
theorem sphLap_eq_of_homogeneous {k : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) :
    sphLap F = euclLap F - (k * (k + 2)) • F := by
  have e1 := euler_first hF
  have e2 := euler_second hF
  have h3 : (3 : ℕ) • radial1 F = (3 * k) • F := by
    rw [show (3 : ℕ) • radial1 F = 3 • (k • F) by rw [e1]]
    rw [smul_smul]
  unfold sphLap
  rw [e2, h3, sub_sub, ← add_smul, nat_euler_combine]

/-- 固有方程式:調和な k 次斉次多項式は sphLap の固有値 −k(k+2) の固有関数. -/
theorem sphLap_eq_of_harmonic {k : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) (hH : euclLap F = 0) :
    sphLap F = -((k * (k + 2)) • F) := by
  rw [sphLap_eq_of_homogeneous hF, hH, zero_sub]

/-- 固有値 0 (k = 0). -/
theorem sphLap_eigen_zero {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous 0) (hH : euclLap F = 0) : sphLap F = 0 := by
  rw [sphLap_eq_of_harmonic hF hH]; simp

/-- 固有値 −3 (k = 1). -/
theorem sphLap_eigen_one {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous 1) (hH : euclLap F = 0) : sphLap F = -3 • F := by
  have h := sphLap_eq_of_harmonic hF hH
  simpa using h

/-- 固有値 −8 (k = 2). -/
theorem sphLap_eigen_two {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous 2) (hH : euclLap F = 0) : sphLap F = -8 • F := by
  have h := sphLap_eq_of_harmonic hF hH
  simpa using h

/-- 固有値 −15 (k = 3). -/
theorem sphLap_eigen_three {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous 3) (hH : euclLap F = 0) : sphLap F = -15 • F := by
  have h := sphLap_eq_of_harmonic hF hH
  simpa using h

/-- 第2段の s3LapEigen との一致:固有値は −k(k+2). -/
theorem sphLap_eq_s3LapEigen {k : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) (hH : euclLap F = 0) :
    sphLap F = ((s3LapEigen (k : ℤ) : ℤ) : ℝ) • F := by
  have h := sphLap_eq_of_harmonic hF hH
  have e : (((s3LapEigen (k : ℤ) : ℤ)) : ℝ) = -((k * (k + 2) : ℕ) : ℝ) := by
    unfold s3LapEigen
    push_cast
    ring
  rw [h, e, neg_smul, Nat.cast_smul_eq_nsmul]

/-- S³ 上の点での評価形(非調和版). -/
theorem sphLap_eval_of_homogeneous {k : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) (ξ : Fin 4 → ℝ) :
    eval ξ (sphLap F) = eval ξ (euclLap F) - ((k * (k + 2) : ℕ) : ℝ) * eval ξ F := by
  rw [sphLap_eq_of_homogeneous hF]
  simp [map_sub, map_nsmul, nsmul_eq_mul]

/-- S³ 上の点での評価形(固有方程式). -/
theorem sphLap_eval_of_harmonic {k : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) (hH : euclLap F = 0) (ξ : Fin 4 → ℝ) :
    eval ξ (sphLap F) = -((k * (k + 2) : ℕ) : ℝ) * eval ξ F := by
  rw [sphLap_eq_of_harmonic hF hH]
  simp [map_neg, map_nsmul, nsmul_eq_mul]

/-! ### euclLap の基本計算 -/

/-- euclLap は差を保つ. -/
theorem euclLap_sub (F G : MvPolynomial (Fin 4) ℝ) :
    euclLap (F - G) = euclLap F - euclLap G := by
  simp only [euclLap, map_sub, Finset.sum_sub_distrib]

/-- euclLap は定数倍を保つ. -/
theorem euclLap_C_mul (r : ℝ) (F : MvPolynomial (Fin 4) ℝ) :
    euclLap (C r * F) = C r * euclLap F := by
  simp only [euclLap, pderiv_C_mul, Finset.mul_sum]

/-- ∂ᵢXᵢ = 1 の 2 回微分は 0. -/
theorem euclLap_X (i : Fin 4) : euclLap (X i : MvPolynomial (Fin 4) ℝ) = 0 := by
  unfold euclLap
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i
  · subst h
    rw [pderiv_X_self, pderiv_one]
  · rw [pderiv_X_of_ne (Ne.symm h), map_zero]

/-- ∂ᵢ(Xᵢ²) = 2Xᵢ. -/
theorem pderiv_self_X_pow_two (i : Fin 4) :
    pderiv i ((X i : MvPolynomial (Fin 4) ℝ) ^ 2) = 2 * X i := by
  rw [pderiv_pow, pderiv_X_self]
  simp

/-- ∂ᵢ(Xᵢ³) = 3Xᵢ². -/
theorem pderiv_self_X_pow_three (i : Fin 4) :
    pderiv i ((X i : MvPolynomial (Fin 4) ℝ) ^ 3) = 3 * X i ^ 2 := by
  rw [pderiv_pow, pderiv_X_self]
  simp

/-- j ≠ i なら ∂ⱼ(Xᵢⁿ) = 0. -/
theorem pderiv_X_pow_of_ne {i j : Fin 4} (h : j ≠ i) (n : ℕ) :
    pderiv j ((X i : MvPolynomial (Fin 4) ℝ) ^ n) = 0 := by
  rw [pderiv_pow, pderiv_X_of_ne (Ne.symm h), mul_zero]

/-- Δ(Xᵢ²) = 2. -/
theorem euclLap_X_pow_two (i : Fin 4) :
    euclLap ((X i : MvPolynomial (Fin 4) ℝ) ^ 2) = 2 := by
  have h : ∀ j : Fin 4,
      pderiv j (pderiv j ((X i : MvPolynomial (Fin 4) ℝ) ^ 2)) =
        if j = i then (2 : MvPolynomial (Fin 4) ℝ) else 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, pderiv_self_X_pow_two]
      have e2 : (2 : MvPolynomial (Fin 4) ℝ) * X i = C 2 * X i := by
        rw [← C_two]
      rw [e2, pderiv_C_mul, pderiv_X_self, mul_one]
      exact C_two
    · rw [if_neg hji, pderiv_X_pow_of_ne hji, map_zero]
  unfold euclLap
  simp only [h]
  rw [Finset.sum_ite_eq']
  simp

/-- Δ(Xᵢ³) = 6Xᵢ. -/
theorem euclLap_X_pow_three (i : Fin 4) :
    euclLap ((X i : MvPolynomial (Fin 4) ℝ) ^ 3) = 6 * X i := by
  have h : ∀ j : Fin 4,
      pderiv j (pderiv j ((X i : MvPolynomial (Fin 4) ℝ) ^ 3)) =
        if j = i then (6 : MvPolynomial (Fin 4) ℝ) * X i else 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, pderiv_self_X_pow_three]
      have e2 : (3 : MvPolynomial (Fin 4) ℝ) * (X i ^ 2) = C 3 * (X i ^ 2) := by
        rw [← C_three]
      rw [e2, pderiv_C_mul, pderiv_self_X_pow_two, C_three]
      ring
    · rw [if_neg hji, pderiv_X_pow_of_ne hji, map_zero]
  unfold euclLap
  simp only [h]
  rw [Finset.sum_ite_eq']
  simp

/-- i ≠ j なら Δ(XᵢXⱼ²) = 2Xᵢ. -/
theorem euclLap_X_mul_X_pow_two {i j : Fin 4} (h : i ≠ j) :
    euclLap ((X i : MvPolynomial (Fin 4) ℝ) * (X j) ^ 2) = 2 * X i := by
  have h0 : pderiv j ((X i : MvPolynomial (Fin 4) ℝ) * (X j) ^ 2)
      = X i * ((2 : MvPolynomial (Fin 4) ℝ) * X j) := by
    rw [pderiv_mul, pderiv_X_of_ne h, pderiv_self_X_pow_two, zero_mul, zero_add]
  have h1 : ∀ k : Fin 4,
      pderiv k (pderiv k ((X i : MvPolynomial (Fin 4) ℝ) * (X j) ^ 2)) =
        if k = j then (2 : MvPolynomial (Fin 4) ℝ) * X i else 0 := by
    intro k
    by_cases hkj : k = j
    · subst k
      rw [if_pos rfl, h0]
      have e2 : X i * ((2 : MvPolynomial (Fin 4) ℝ) * X j)
          = (2 : MvPolynomial (Fin 4) ℝ) * (X i * X j) := by ring
      rw [e2]
      have e3 : (2 : MvPolynomial (Fin 4) ℝ) * (X i * X j) = C 2 * (X i * X j) := by
        rw [← C_two]
      rw [e3, pderiv_C_mul, pderiv_mul, pderiv_X_of_ne h, pderiv_X_self, C_two]
      ring
    · rw [if_neg hkj]
      have e4 : pderiv k ((X i : MvPolynomial (Fin 4) ℝ) * (X j) ^ 2) =
          (if k = i then (X j : MvPolynomial (Fin 4) ℝ) ^ 2 else 0) := by
        rw [pderiv_mul, pderiv_X_pow_of_ne hkj]
        by_cases hki : k = i
        · subst hki
          rw [if_pos rfl, pderiv_X_self, one_mul, mul_zero, add_zero]
        · rw [if_neg hki, pderiv_X_of_ne (Ne.symm hki), zero_mul, zero_add, mul_zero]
      rw [e4]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl, pderiv_X_pow_of_ne hkj]
      · rw [if_neg hki, map_zero]
  unfold euclLap
  simp only [h1]
  rw [Finset.sum_ite_eq']
  simp

/-! ### 具体例:調和多項式と固有方程式 -/

/-- 次数 1 の調和多項式 ξ₀. -/
noncomputable def harmLin : MvPolynomial (Fin 4) ℝ := X 0

/-- 次数 2 の調和多項式 ξ₀² − ξ₁². -/
noncomputable def harmQuad : MvPolynomial (Fin 4) ℝ := (X 0) ^ 2 - (X 1) ^ 2

/-- 次数 3 の調和多項式 ξ₀³ − 3ξ₀ξ₁². -/
noncomputable def harmCubic : MvPolynomial (Fin 4) ℝ :=
  (X 0) ^ 3 - C 3 * ((X 0) * (X 1) ^ 2)

/-- ξ₀ は 1 次斉次. -/
theorem harmLin_homogeneous : harmLin.IsHomogeneous 1 :=
  isHomogeneous_X _ 0

/-- ξ₀ は調和. -/
theorem harmLin_harmonic : euclLap harmLin = 0 :=
  euclLap_X 0

/-- ξ₀² − ξ₁² は 2 次斉次. -/
theorem harmQuad_homogeneous : harmQuad.IsHomogeneous 2 :=
  (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)

/-- ξ₀² − ξ₁² は調和. -/
theorem harmQuad_harmonic : euclLap harmQuad = 0 := by
  show euclLap ((X 0 : MvPolynomial (Fin 4) ℝ) ^ 2 - (X 1) ^ 2) = 0
  rw [euclLap_sub, euclLap_X_pow_two, euclLap_X_pow_two, sub_self]

/-- ξ₀³ − 3ξ₀ξ₁² は 3 次斉次. -/
theorem harmCubic_homogeneous : harmCubic.IsHomogeneous 3 := by
  show ((X 0 : MvPolynomial (Fin 4) ℝ) ^ 3 -
    C 3 * ((X 0) * (X 1) ^ 2)).IsHomogeneous 3
  apply IsHomogeneous.sub
  · exact isHomogeneous_X_pow _ _
  · exact ((isHomogeneous_X _ 0).mul (isHomogeneous_X_pow _ _)).C_mul 3

/-- ξ₀³ − 3ξ₀ξ₁² は調和. -/
theorem harmCubic_harmonic : euclLap harmCubic = 0 := by
  show euclLap ((X 0 : MvPolynomial (Fin 4) ℝ) ^ 3 -
    C 3 * ((X 0) * (X 1) ^ 2)) = 0
  rw [euclLap_sub, euclLap_X_pow_three, euclLap_C_mul,
    euclLap_X_mul_X_pow_two (by decide : (0 : Fin 4) ≠ 1)]
  have e3 : C 3 * (2 * X 0 : MvPolynomial (Fin 4) ℝ) = 6 * X 0 := by
    rw [C_three]; ring
  rw [e3, sub_self]

/-- 固有方程式:Δ_{S³}ξ₀ = −3ξ₀. -/
theorem sphLap_harmLin : sphLap harmLin = -3 • harmLin :=
  sphLap_eigen_one harmLin_homogeneous harmLin_harmonic

/-- 固有方程式:Δ_{S³}(ξ₀²−ξ₁²) = −8(ξ₀²−ξ₁²). -/
theorem sphLap_harmQuad : sphLap harmQuad = -8 • harmQuad :=
  sphLap_eigen_two harmQuad_homogeneous harmQuad_harmonic

/-- 固有方程式:Δ_{S³}(ξ₀³−3ξ₀ξ₁²) = −15(ξ₀³−3ξ₀ξ₁²). -/
theorem sphLap_harmCubic : sphLap harmCubic = -15 • harmCubic :=
  sphLap_eigen_three harmCubic_homogeneous harmCubic_harmonic

/-- 非調和の例:Δ_{S³}(ξ₀²) = 2 − 8ξ₀². -/
theorem sphLap_X_pow_two (i : Fin 4) :
    sphLap ((X i : MvPolynomial (Fin 4) ℝ) ^ 2)
      = 2 - (8 : MvPolynomial (Fin 4) ℝ) * (X i) ^ 2 := by
  have hH : ((X i : MvPolynomial (Fin 4) ℝ) ^ 2).IsHomogeneous 2 :=
    isHomogeneous_X_pow _ _
  rw [sphLap_eq_of_homogeneous hH, euclLap_X_pow_two]
  norm_num [nsmul_eq_mul]

end CFT.Q3
