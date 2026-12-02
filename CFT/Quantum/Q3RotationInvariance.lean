/-
Q3:水素原子 ― Fock の立体射影、第5段(回転不変性:[R_{ij}, Δ_{S³}] = 0)

命題帳 Q3 の残りだった「J_i と sphLap の交換([J_i, Δ_{S³}] = 0、
回転不変性)」を、4 変数多項式上の回転生成子として Lean で形式化する。
第4段(Q3OperatorCommutators)の J₁, J₂, J₃ は 3 変数(ξ₁, ξ₂, ξ₃)
上の実形の回転生成子だったが、ここでは S³ ⊂ ℝ⁴ の 4 変数多項式上に
一般の回転生成子 R_{ij} = x_i ∂_j − x_j ∂_i を置く。
空間回転は R₂₃, R₃₁, R₁₂ で、J₁ ↔ R₂₃、J₂ ↔ R₃₁、J₃ ↔ R₁₂ の
対応(添字を +1 ずらしたもの)になっている。

* R_{ij} は euclLap・radial1・radial2 のそれぞれと交換する。
  証明の核は pderiv の積の法則と偏微分の交換律
  (第4段の `pderiv_pderiv_comm`)。
* よって R_{ij} は sphLap = euclLap − radial2 − 3•radial1 と交換する。
* 系:調和な k 次斉次多項式が固有値 −k(k+2) の固有関数なら、
  その回転像も同じ固有値の固有関数(回転は固有空間を保つ)。
  具体例 harmLin・harmQuad・harmCubic で確認。
* 空間回転の交換関係 [R₂₃, R₃₁] = −R₁₂ ほか 2 本も証明し、
  第4段の [J₁, J₂] = −J₃ と同じ代数が 4 変数側でも成り立つことを示す。

sympy による照合(2026-11-24):4 変数の単項式(次数 ≤ 3)とその
ランダムな線形結合 39 個について、R_{ij} と euclLap・radial1・
radial2・sphLap の交換、および空間回転の交換子 3 本を確認済み。
harmQuad = x₀² − x₁² に対して R₁₂(harmQuad) = 2x₁x₂、
sphLap(R₁₂ harmQuad) = −8 • R₁₂(harmQuad) も確認済み。

残る部分(未形式化、正直に記録):(i) 多様体レベルの Laplace–Beltrami
  の定義と ambient 表示の同一視の Lean での証明。(ii) 古典 LRL
  保存との接続。
-/
import CFT.Quantum.Q3OperatorCommutators
import CFT.Quantum.Q3SphericalLaplacian

namespace CFT.Q3

open MvPolynomial Finset

/-- 回転生成子 R_{ij} = x_i ∂_j − x_j ∂_i (4 変数多項式上). -/
noncomputable def rotGen (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ :=
  X i * pderiv j F - X j * pderiv i F

/-! ### 偏微分の基本補題 -/

/-- pderiv i (X j) の if 形(第4段の `pderiv_X_fin3` の 4 変数版). -/
theorem pderiv_X_fin4 (i j : Fin 4) :
    pderiv i (X j : MvPolynomial (Fin 4) ℝ)
      = if i = j then (1 : MvPolynomial (Fin 4) ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact MvPolynomial.pderiv_X_self i
  · rw [if_neg h]
    exact MvPolynomial.pderiv_X_of_ne (Ne.symm h)

/-- pderiv の積の法則の X i 版. -/
theorem pderiv_X_mul {k i : Fin 4} (G : MvPolynomial (Fin 4) ℝ) :
    pderiv k (X i * G) = X i * pderiv k G + (if k = i then G else 0) := by
  rw [MvPolynomial.pderiv_mul, pderiv_X_fin4]
  by_cases h : k = i
  · subst h
    simp only [eq_self_iff_true, if_true]
    ring
  · simp only [if_neg h]
    ring

/-- 2 階偏微分の X i 版:∂_k²(X_i G) = X_i ∂_k²G + 2δ_{ki}∂_kG. -/
theorem pderiv_sq_X_mul {k i : Fin 4} (G : MvPolynomial (Fin 4) ℝ) :
    pderiv k (pderiv k (X i * G))
      = X i * pderiv k (pderiv k G) + (if k = i then 2 * pderiv k G else 0) := by
  rw [pderiv_X_mul, map_add, pderiv_X_mul]
  by_cases h : k = i
  · subst h
    simp only [eq_self_iff_true, if_true]
    ring
  · simp only [if_neg h, map_zero, add_zero]

/-! ### rotGen の線形性 -/

/-- rotGen は 0 を 0 に写す. -/
theorem rotGen_zero (i j : Fin 4) :
    rotGen i j (0 : MvPolynomial (Fin 4) ℝ) = 0 := by
  simp [rotGen]

/-- rotGen は差を保つ. -/
theorem rotGen_sub (i j : Fin 4) (F G : MvPolynomial (Fin 4) ℝ) :
    rotGen i j (F - G) = rotGen i j F - rotGen i j G := by
  simp only [rotGen, map_sub]
  ring

/-- rotGen は符号を保つ. -/
theorem rotGen_neg (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    rotGen i j (-F) = -rotGen i j F := by
  simp only [rotGen, map_neg]
  ring

/-- rotGen は自然数スカラー倍を保つ. -/
theorem rotGen_nsmul (i j : Fin 4) (n : ℕ) (F : MvPolynomial (Fin 4) ℝ) :
    rotGen i j (n • F) = n • rotGen i j F := by
  simp only [rotGen, map_nsmul]
  simp only [nsmul_eq_mul]
  ring

/-! ### euclLap との交換 -/

/-- Δ(X_i G) = X_i ΔG + 2∂_iG. -/
theorem euclLap_X_mul (i : Fin 4) (G : MvPolynomial (Fin 4) ℝ) :
    euclLap (X i * G) = X i * euclLap G + 2 * pderiv i G := by
  have h : ∀ k : Fin 4, pderiv k (pderiv k (X i * G))
      = X i * pderiv k (pderiv k G) + (if k = i then 2 * pderiv k G else 0) :=
    fun k => pderiv_sq_X_mul G
  unfold euclLap
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp

/-- Δ は pderiv と交換する. -/
theorem euclLap_pderiv (j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    euclLap (pderiv j F) = pderiv j (euclLap F) := by
  unfold euclLap
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pderiv_pderiv_comm (F := F) (i := k) (j := j),
    pderiv_pderiv_comm (F := pderiv k F) (i := k) (j := j)]

/-- R_{ij} は euclLap と交換する. -/
theorem euclLap_rotGen (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    euclLap (rotGen i j F) = rotGen i j (euclLap F) := by
  have h1 : euclLap (X i * pderiv j F)
      = X i * pderiv j (euclLap F) + 2 * pderiv i (pderiv j F) := by
    rw [euclLap_X_mul, euclLap_pderiv]
  have h2 : euclLap (X j * pderiv i F)
      = X j * pderiv i (euclLap F) + 2 * pderiv j (pderiv i F) := by
    rw [euclLap_X_mul, euclLap_pderiv]
  unfold rotGen
  rw [euclLap_sub, h1, h2, pderiv_pderiv_comm (F := F) (i := i) (j := j)]
  ring

/-! ### radial1 との交換 -/

/-- radial1 は和を保つ. -/
theorem radial1_add (F G : MvPolynomial (Fin 4) ℝ) :
    radial1 (F + G) = radial1 F + radial1 G := by
  simp only [radial1, map_add, mul_add, Finset.sum_add_distrib]

/-- radial1 は差を保つ. -/
theorem radial1_sub (F G : MvPolynomial (Fin 4) ℝ) :
    radial1 (F - G) = radial1 F - radial1 G := by
  simp only [radial1, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- radial1(X_i G) = X_i radial1 G + X_i G. -/
theorem radial1_X_mul (i : Fin 4) (G : MvPolynomial (Fin 4) ℝ) :
    radial1 (X i * G) = X i * radial1 G + X i * G := by
  have h : ∀ k : Fin 4, X k * pderiv k (X i * G)
      = X i * (X k * pderiv k G) + (if k = i then X k * G else 0) := by
    intro k
    rw [pderiv_X_mul]
    by_cases hki : k = i
    · subst hki
      simp only [eq_self_iff_true, if_true]
      ring
    · simp only [if_neg hki]
      ring
  unfold radial1
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp

/-- radial1(∂_jF) = ∂_j(radial1 F) − ∂_jF. -/
theorem radial1_pderiv (j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    radial1 (pderiv j F) = pderiv j (radial1 F) - pderiv j F := by
  have key : ∀ k : Fin 4, X k * pderiv k (pderiv j F)
      = pderiv j (X k * pderiv k F) - (if j = k then pderiv k F else 0) := by
    intro k
    rw [pderiv_X_mul, pderiv_pderiv_comm]
    ring
  have hsum : (∑ k : Fin 4, (if j = k then pderiv k F else 0)) = pderiv j F := by
    rw [Finset.sum_ite_eq]
    simp
  unfold radial1
  calc ∑ k, X k * pderiv k (pderiv j F)
      = ∑ k, (pderiv j (X k * pderiv k F) - (if j = k then pderiv k F else 0)) :=
        Finset.sum_congr rfl (fun k _ => key k)
    _ = (∑ k, pderiv j (X k * pderiv k F))
        - (∑ k, (if j = k then pderiv k F else 0)) := Finset.sum_sub_distrib
    _ = pderiv j (∑ k, X k * pderiv k F) - pderiv j F := by
        rw [← map_sum, hsum]

/-- R_{ij} は radial1 と交換する. -/
theorem radial1_rotGen (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    radial1 (rotGen i j F) = rotGen i j (radial1 F) := by
  have h1 : radial1 (X i * pderiv j F) = X i * pderiv j (radial1 F) := by
    rw [radial1_X_mul, radial1_pderiv]
    ring
  have h2 : radial1 (X j * pderiv i F) = X j * pderiv i (radial1 F) := by
    rw [radial1_X_mul, radial1_pderiv]
    ring
  unfold rotGen
  rw [radial1_sub, h1, h2]

/-! ### radial2 との交換 -/

/-- radial2 は差を保つ. -/
theorem radial2_sub (F G : MvPolynomial (Fin 4) ℝ) :
    radial2 (F - G) = radial2 F - radial2 G := by
  simp only [radial2, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- radial2(X_i G) = X_i radial2 G + 2 X_i radial1 G. -/
theorem radial2_X_mul (i : Fin 4) (G : MvPolynomial (Fin 4) ℝ) :
    radial2 (X i * G) = X i * radial2 G + 2 * (X i * radial1 G) := by
  have h : ∀ j : Fin 4, X j * radial1 (pderiv j (X i * G))
      = X j * (X i * radial1 (pderiv j G) + X i * pderiv j G)
        + (if j = i then X j * radial1 G else 0) := by
    intro j
    rw [pderiv_X_mul]
    by_cases hji : j = i
    · subst hji
      simp only [eq_self_iff_true, if_true, radial1_add, radial1_X_mul]
      ring
    · simp only [if_neg hji, add_zero, radial1_X_mul]
  rw [radial2_eq, radial2_eq]
  simp only [h]
  rw [Finset.sum_add_distrib]
  have e : (∑ j : Fin 4, X j * (X i * radial1 (pderiv j G) + X i * pderiv j G))
      = X i * (∑ j : Fin 4, X j * radial1 (pderiv j G)) + X i * radial1 G := by
    have step : ∀ j : Fin 4, X j * (X i * radial1 (pderiv j G) + X i * pderiv j G)
        = X i * (X j * radial1 (pderiv j G)) + X i * (X j * pderiv j G) := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => step j), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [e, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

/-- radial2(∂_jF) = ∂_j(radial2 F) − 2 radial1(∂_jF). -/
theorem radial2_pderiv (j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    radial2 (pderiv j F) = pderiv j (radial2 F) - 2 * radial1 (pderiv j F) := by
  rw [radial2_eq, radial2_eq]
  have h : ∀ l : Fin 4, X l * radial1 (pderiv l (pderiv j F))
      = X l * (pderiv j (radial1 (pderiv l F)) - pderiv j (pderiv l F)) := by
    intro l
    rw [pderiv_pderiv_comm, radial1_pderiv]
  simp only [h]
  rw [map_sum]
  have h2 : ∀ l : Fin 4, pderiv j (X l * radial1 (pderiv l F))
      = X l * pderiv j (radial1 (pderiv l F))
        + (if j = l then radial1 (pderiv l F) else 0) := by
    intro l
    rw [pderiv_X_mul]
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h3 : (∑ l : Fin 4, X l * pderiv j (pderiv l F)) = radial1 (pderiv j F) := by
    unfold radial1
    apply Finset.sum_congr rfl
    intro l _
    rw [pderiv_pderiv_comm]
  rw [h3]
  ring

/-- R_{ij} は radial2 と交換する. -/
theorem radial2_rotGen (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    radial2 (rotGen i j F) = rotGen i j (radial2 F) := by
  have h1 : radial2 (X i * pderiv j F) = X i * pderiv j (radial2 F) := by
    rw [radial2_X_mul, radial2_pderiv]
    ring
  have h2 : radial2 (X j * pderiv i F) = X j * pderiv i (radial2 F) := by
    rw [radial2_X_mul, radial2_pderiv]
    ring
  unfold rotGen
  rw [radial2_sub, h1, h2]

/-! ### sphLap との交換(主定理)とその系 -/

/-- 主定理:R_{ij} は S³ ラプラシアンと交換する(回転不変性). -/
theorem sphLap_rotGen (i j : Fin 4) (F : MvPolynomial (Fin 4) ℝ) :
    sphLap (rotGen i j F) = rotGen i j (sphLap F) := by
  unfold sphLap
  rw [euclLap_rotGen, radial2_rotGen, radial1_rotGen, rotGen_sub, rotGen_sub,
    rotGen_nsmul]

/-- R_{ij} は調和性を保つ. -/
theorem euclLap_rotGen_zero (i j : Fin 4) {F : MvPolynomial (Fin 4) ℝ}
    (hH : euclLap F = 0) : euclLap (rotGen i j F) = 0 := by
  rw [euclLap_rotGen, hH, rotGen_zero]

/-- 固有関数の保存:R_{ij} は固有値 −k(k+2) の固有関数を
    同じ固有値の固有関数に写す. -/
theorem sphLap_rotGen_eigen {k : ℕ} {i j : Fin 4} {F : MvPolynomial (Fin 4) ℝ}
    (hF : sphLap F = -((k * (k + 2)) • F)) :
    sphLap (rotGen i j F) = -((k * (k + 2)) • rotGen i j F) := by
  rw [sphLap_rotGen, hF, rotGen_neg, rotGen_nsmul]

/-- 調和な k 次斉次多項式の回転像も同じ固有値の固有関数. -/
theorem sphLap_rotGen_harmonic {k : ℕ} {i j : Fin 4} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous k) (hH : euclLap F = 0) :
    sphLap (rotGen i j F) = -((k * (k + 2)) • rotGen i j F) :=
  sphLap_rotGen_eigen (sphLap_eq_of_harmonic hF hH)

/-- 具体例:回転像も固有値 −3 の固有関数. -/
theorem sphLap_rotGen_harmLin (i j : Fin 4) :
    sphLap (rotGen i j harmLin) = -3 • rotGen i j harmLin := by
  have h := sphLap_rotGen_harmonic (i := i) (j := j) (F := harmLin) (k := 1)
    harmLin_homogeneous harmLin_harmonic
  simpa using h

/-- 具体例:回転像も固有値 −8 の固有関数. -/
theorem sphLap_rotGen_harmQuad (i j : Fin 4) :
    sphLap (rotGen i j harmQuad) = -8 • rotGen i j harmQuad := by
  have h := sphLap_rotGen_harmonic (i := i) (j := j) (F := harmQuad) (k := 2)
    harmQuad_homogeneous harmQuad_harmonic
  simpa using h

/-- 具体例:回転像も固有値 −15 の固有関数. -/
theorem sphLap_rotGen_harmCubic (i j : Fin 4) :
    sphLap (rotGen i j harmCubic) = -15 • rotGen i j harmCubic := by
  have h := sphLap_rotGen_harmonic (i := i) (j := j) (F := harmCubic) (k := 3)
    harmCubic_homogeneous harmCubic_harmonic
  simpa using h

/-! ### 空間回転(第4段の J_i に対応)とその交換関係 -/

/-- 空間回転 R₂₃ は sphLap と交換する(J₁ に対応). -/
theorem sphLap_rotGen_23 (F : MvPolynomial (Fin 4) ℝ) :
    sphLap (rotGen 2 3 F) = rotGen 2 3 (sphLap F) :=
  sphLap_rotGen 2 3 F

/-- 空間回転 R₃₁ は sphLap と交換する(J₂ に対応). -/
theorem sphLap_rotGen_31 (F : MvPolynomial (Fin 4) ℝ) :
    sphLap (rotGen 3 1 F) = rotGen 3 1 (sphLap F) :=
  sphLap_rotGen 3 1 F

/-- 空間回転 R₁₂ は sphLap と交換する(J₃ に対応). -/
theorem sphLap_rotGen_12 (F : MvPolynomial (Fin 4) ℝ) :
    sphLap (rotGen 1 2 F) = rotGen 1 2 (sphLap F) :=
  sphLap_rotGen 1 2 F

private theorem pderiv_1_X1 : pderiv 1 (X 1 : MvPolynomial (Fin 4) ℝ) = 1 :=
  MvPolynomial.pderiv_X_self 1
private theorem pderiv_1_X2 : pderiv 1 (X 2 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_1_X3 : pderiv 1 (X 3 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_2_X1 : pderiv 2 (X 1 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_2_X2 : pderiv 2 (X 2 : MvPolynomial (Fin 4) ℝ) = 1 :=
  MvPolynomial.pderiv_X_self 2
private theorem pderiv_2_X3 : pderiv 2 (X 3 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_3_X1 : pderiv 3 (X 1 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_3_X2 : pderiv 3 (X 2 : MvPolynomial (Fin 4) ℝ) = 0 :=
  MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_3_X3 : pderiv 3 (X 3 : MvPolynomial (Fin 4) ℝ) = 1 :=
  MvPolynomial.pderiv_X_self 3

/-- [R₂₃, R₃₁] = −R₁₂ (第4段の [J₁, J₂] = −J₃ の 4 変数版). -/
theorem comm_rotGen_23_31 (F : MvPolynomial (Fin 4) ℝ) :
    rotGen 2 3 (rotGen 3 1 F) - rotGen 3 1 (rotGen 2 3 F) = -rotGen 1 2 F := by
  simp only [rotGen, map_sub, MvPolynomial.pderiv_mul,
    pderiv_1_X1, pderiv_1_X2, pderiv_1_X3,
    pderiv_2_X1, pderiv_2_X2, pderiv_2_X3,
    pderiv_3_X1, pderiv_3_X2, pderiv_3_X3,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 3) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 3) (j := 2)]
  ring

/-- [R₃₁, R₁₂] = −R₂₃ (第4段の [J₂, J₃] = −J₁ の 4 変数版). -/
theorem comm_rotGen_31_12 (F : MvPolynomial (Fin 4) ℝ) :
    rotGen 3 1 (rotGen 1 2 F) - rotGen 1 2 (rotGen 3 1 F) = -rotGen 2 3 F := by
  simp only [rotGen, map_sub, MvPolynomial.pderiv_mul,
    pderiv_1_X1, pderiv_1_X2, pderiv_1_X3,
    pderiv_2_X1, pderiv_2_X2, pderiv_2_X3,
    pderiv_3_X1, pderiv_3_X2, pderiv_3_X3,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 3) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 3) (j := 2)]
  ring

/-- [R₁₂, R₂₃] = −R₃₁ (第4段の [J₃, J₁] = −J₂ の 4 変数版). -/
theorem comm_rotGen_12_23 (F : MvPolynomial (Fin 4) ℝ) :
    rotGen 1 2 (rotGen 2 3 F) - rotGen 2 3 (rotGen 1 2 F) = -rotGen 3 1 F := by
  simp only [rotGen, map_sub, MvPolynomial.pderiv_mul,
    pderiv_1_X1, pderiv_1_X2, pderiv_1_X3,
    pderiv_2_X1, pderiv_2_X2, pderiv_2_X3,
    pderiv_3_X1, pderiv_3_X2, pderiv_3_X3,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 3) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1),
    pderiv_pderiv_comm (F := F) (i := 3) (j := 2)]
  ring

end CFT.Q3
