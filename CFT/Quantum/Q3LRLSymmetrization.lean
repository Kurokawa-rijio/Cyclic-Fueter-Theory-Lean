/-
Q3:水素原子 ― 第19段(量子 LRL から古典 LRL への対称化極限)

命題帳 Q3 の残りだった「量子 LRL A' から古典 A への対称化極限」の
第1段。3 変数多項式上の微分作用素として、運動量作用素
p_i = -iħ ∂_i と角運動量 L_i = ε_ijk X_j p_k を定義し、次を示す。

* 正準交換関係の多項式模型: p_i (X_j F) - X_j p_i F = -iħ δ_ij F
  (Q1 の抽象的な [x, p] = iħ の具体化)。
* L_i = -iħ J_i (第4段の回転生成子 J_i との橋)。
* (p × L)_i = B_i + 2iħ p_i、(L × p)_i = -B_i。ここで
  B_i = X_i p² - Σ_l X_l p_i p_l。
* 対称化された積 sym_i = (1/2)((p × L)_i - (L × p)_i) は
  sym_i = (p × L)_i - iħ p_i。すなわち対称化の補正は交換関係
  そのもの (iħ p_i) で、古典極限では消える。
* 補正の係数表示: sym_i - (p × L)_i = -ħ² ∂_i。係数ごとには
  ħ → 0 で 0 に収束する (多項式自体には位相がないため、極限は
  各単項式の係数で述べる)。

sympy による照合(2026-11-25):単項式 x^a y^b z^c (a,b,c ≤ 3) の
全てで上の恒等式と正準交換関係を確認済み。

残る部分(未形式化、正直に記録):(i) -mk r̂ の項を含む量子 LRL
A' = sym(p × L) - mk r̂ 全体と古典 LRL (第6・7段) との対応。
r̂ = r/|r| は多項式ではないため別段が要る。(ii) 作用素の
Tendsto としての極限: MvPolynomial に位相がないため、極限は
係数ごとの形で記録した。
-/
import CFT.Quantum.Q3OperatorCommutators

namespace CFT.Q3

open MvPolynomial Finset Filter Topology

/-- 偏微分は定数多項式との積を通す. -/
private theorem pderiv_C_mul (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) (i : Fin 3) :
    pderiv i (C c * F) = C c * pderiv i F := by
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]

/-- 偏微分は和を通す. -/
private theorem pderiv_add (F G : MvPolynomial (Fin 3) ℂ) (i : Fin 3) :
    pderiv i (F + G) = pderiv i F + pderiv i G :=
  (pderiv i).toLinearMap.map_add F G

/-- 偏微分は差を通す. -/
private theorem pderiv_sub (F G : MvPolynomial (Fin 3) ℂ) (i : Fin 3) :
    pderiv i (F - G) = pderiv i F - pderiv i G :=
  (pderiv i).toLinearMap.map_sub F G

/-- C (1/2) を掛けて 2 を掛けると元に戻る (多項式環には逆元がないためこの形で述べる). -/
private theorem C_half_mul_two (X : MvPolynomial (Fin 3) ℂ) :
    C (1 / 2 : ℂ) * (2 * X) = X := by
  have h : C (1 / 2 : ℂ) * (2 : MvPolynomial (Fin 3) ℂ) = 1 := by
    rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 3) ℂ) 2, ← map_mul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
  rw [← mul_assoc, h, one_mul]

/-- 運動量作用素 p_i = -iħ ∂_i (ℂ[X₀,X₁,X₂] 上). -/
noncomputable def pOp (hbar : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  C (-Complex.I * hbar) * pderiv i F

/-- 角運動量 L₀ = X₁ p₂ - X₂ p₁. -/
noncomputable def LOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  X 1 * pOp hbar 2 F - X 2 * pOp hbar 1 F

/-- 角運動量 L₁ = X₂ p₀ - X₀ p₂. -/
noncomputable def LOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  X 2 * pOp hbar 0 F - X 0 * pOp hbar 2 F

/-- 角運動量 L₂ = X₀ p₁ - X₁ p₀. -/
noncomputable def LOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  X 0 * pOp hbar 1 F - X 1 * pOp hbar 0 F

/-- 二次式 B_i = X_i p² - Σ_l X_l p_i p_l. -/
noncomputable def quadB (hbar : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  X i * (pOp hbar 0 (pOp hbar 0 F) + pOp hbar 1 (pOp hbar 1 F) + pOp hbar 2 (pOp hbar 2 F))
    - (X 0 * pOp hbar i (pOp hbar 0 F) + X 1 * pOp hbar i (pOp hbar 1 F)
      + X 2 * pOp hbar i (pOp hbar 2 F))

/-- (p × L) の第 0 成分. -/
noncomputable def crossPL0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  pOp hbar 1 (LOp2 hbar F) - pOp hbar 2 (LOp1 hbar F)

/-- (p × L) の第 1 成分. -/
noncomputable def crossPL1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  pOp hbar 2 (LOp0 hbar F) - pOp hbar 0 (LOp2 hbar F)

/-- (p × L) の第 2 成分. -/
noncomputable def crossPL2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  pOp hbar 0 (LOp1 hbar F) - pOp hbar 1 (LOp0 hbar F)

/-- (L × p) の第 0 成分. -/
noncomputable def crossLP0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  LOp1 hbar (pOp hbar 2 F) - LOp2 hbar (pOp hbar 1 F)

/-- (L × p) の第 1 成分. -/
noncomputable def crossLP1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  LOp2 hbar (pOp hbar 0 F) - LOp0 hbar (pOp hbar 2 F)

/-- (L × p) の第 2 成分. -/
noncomputable def crossLP2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  LOp0 hbar (pOp hbar 1 F) - LOp1 hbar (pOp hbar 0 F)

/-- 対称化された積 sym_0 = (1/2)((p × L)_0 - (L × p)_0). -/
noncomputable def sym0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  C (1 / 2 : ℂ) * (crossPL0 hbar F - crossLP0 hbar F)

/-- 対称化された積 sym_1 = (1/2)((p × L)_1 - (L × p)_1). -/
noncomputable def sym1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  C (1 / 2 : ℂ) * (crossPL1 hbar F - crossLP1 hbar F)

/-- 対称化された積 sym_2 = (1/2)((p × L)_2 - (L × p)_2). -/
noncomputable def sym2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  C (1 / 2 : ℂ) * (crossPL2 hbar F - crossLP2 hbar F)

theorem pOp_add (hbar : ℂ) (i : Fin 3) (F G : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (F + G) = pOp hbar i F + pOp hbar i G := by
  simp only [pOp, pderiv_add, mul_add]

theorem pOp_sub (hbar : ℂ) (i : Fin 3) (F G : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (F - G) = pOp hbar i F - pOp hbar i G := by
  simp only [pOp, pderiv_sub, mul_sub]

theorem pOp_mul_C (hbar c : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (C c * F) = C c * pOp hbar i F := by
  simp only [pOp, pderiv_C_mul]
  ring

theorem pOp_mul_X_eq (hbar : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (X i * F) = X i * pOp hbar i F - C (Complex.I * hbar) * F := by
  simp only [pOp, pderiv_mul, pderiv_X_fin3, if_pos rfl, if_true, one_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat]
  ring

theorem pOp_mul_X_ne (hbar : ℂ) (i j : Fin 3) (h : i ≠ j) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (X j * F) = X j * pOp hbar i F := by
  simp only [pOp, pderiv_mul, pderiv_X_fin3, if_neg h, zero_mul, zero_add]
  ring

theorem pOp_pOp_comm (hbar : ℂ) (i j : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (pOp hbar j F) = pOp hbar j (pOp hbar i F) := by
  simp only [pOp, pderiv_C_mul]
  rw [pderiv_pderiv_comm]

/-- 正準交換関係: [p_i, X_i] = -iħ. -/
theorem ccr_eq (hbar : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (X i * F) - X i * pOp hbar i F = -(C (Complex.I * hbar) * F) := by
  rw [pOp_mul_X_eq]
  abel

/-- 正準交換関係: i ≠ j なら [p_i, X_j] = 0. -/
theorem ccr_ne (hbar : ℂ) (i j : Fin 3) (h : i ≠ j) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (X j * F) - X j * pOp hbar i F = 0 := by
  rw [pOp_mul_X_ne hbar i j h F]
  exact sub_self _

/-- L₀ = -iħ J₁ (第4段の回転生成子との橋). -/
theorem LOp0_eq_J (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar F = C (-Complex.I * hbar) * J₁ F := by
  simp only [LOp0, J₁, pOp]
  ring

/-- L₁ = -iħ J₂. -/
theorem LOp1_eq_J (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar F = C (-Complex.I * hbar) * J₂ F := by
  simp only [LOp1, J₂, pOp]
  ring

/-- L₂ = -iħ J₃. -/
theorem LOp2_eq_J (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar F = C (-Complex.I * hbar) * J₃ F := by
  simp only [LOp2, J₃, pOp]
  ring

/-- (p × L)_0 = B_0 + 2iħ p_0. -/
theorem crossPL0_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossPL0 hbar F = quadB hbar 0 F + C (2 * Complex.I * hbar) * pOp hbar 0 F := by
  have e1 : pOp hbar 1 (LOp2 hbar F)
      = X 0 * pOp hbar 1 (pOp hbar 1 F) - X 1 * pOp hbar 1 (pOp hbar 0 F)
        + C (Complex.I * hbar) * pOp hbar 0 F := by
    simp only [LOp2, pOp_sub,
      pOp_mul_X_ne hbar 1 0 (by decide) (pOp hbar 1 F),
      pOp_mul_X_eq hbar 1 (pOp hbar 0 F)]
    abel
  have e2 : pOp hbar 2 (LOp1 hbar F)
      = X 2 * pOp hbar 2 (pOp hbar 0 F) - C (Complex.I * hbar) * pOp hbar 0 F
        - X 0 * pOp hbar 2 (pOp hbar 2 F) := by
    simp only [LOp1, pOp_sub,
      pOp_mul_X_eq hbar 2 (pOp hbar 0 F),
      pOp_mul_X_ne hbar 2 0 (by decide) (pOp hbar 2 F)]
  rw [crossPL0, e1, e2, pOp_pOp_comm hbar 1 0 F, pOp_pOp_comm hbar 2 0 F]
  simp only [quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat]
  ring

/-- (p × L)_1 = B_1 + 2iħ p_1. -/
theorem crossPL1_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossPL1 hbar F = quadB hbar 1 F + C (2 * Complex.I * hbar) * pOp hbar 1 F := by
  have e1 : pOp hbar 2 (LOp0 hbar F)
      = X 1 * pOp hbar 2 (pOp hbar 2 F) - X 2 * pOp hbar 2 (pOp hbar 1 F)
        + C (Complex.I * hbar) * pOp hbar 1 F := by
    simp only [LOp0, pOp_sub,
      pOp_mul_X_ne hbar 2 1 (by decide) (pOp hbar 2 F),
      pOp_mul_X_eq hbar 2 (pOp hbar 1 F)]
    abel
  have e2 : pOp hbar 0 (LOp2 hbar F)
      = X 0 * pOp hbar 0 (pOp hbar 1 F) - C (Complex.I * hbar) * pOp hbar 1 F
        - X 1 * pOp hbar 0 (pOp hbar 0 F) := by
    simp only [LOp2, pOp_sub,
      pOp_mul_X_eq hbar 0 (pOp hbar 1 F),
      pOp_mul_X_ne hbar 0 1 (by decide) (pOp hbar 0 F)]
  rw [crossPL1, e1, e2, pOp_pOp_comm hbar 2 1 F, pOp_pOp_comm hbar 0 1 F]
  simp only [quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat]
  ring

/-- (p × L)_2 = B_2 + 2iħ p_2. -/
theorem crossPL2_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossPL2 hbar F = quadB hbar 2 F + C (2 * Complex.I * hbar) * pOp hbar 2 F := by
  have e1 : pOp hbar 0 (LOp1 hbar F)
      = X 2 * pOp hbar 0 (pOp hbar 0 F) - X 0 * pOp hbar 0 (pOp hbar 2 F)
        + C (Complex.I * hbar) * pOp hbar 2 F := by
    simp only [LOp1, pOp_sub,
      pOp_mul_X_ne hbar 0 2 (by decide) (pOp hbar 0 F),
      pOp_mul_X_eq hbar 0 (pOp hbar 2 F)]
    abel
  have e2 : pOp hbar 1 (LOp0 hbar F)
      = X 1 * pOp hbar 1 (pOp hbar 2 F) - C (Complex.I * hbar) * pOp hbar 2 F
        - X 2 * pOp hbar 1 (pOp hbar 1 F) := by
    simp only [LOp0, pOp_sub,
      pOp_mul_X_eq hbar 1 (pOp hbar 2 F),
      pOp_mul_X_ne hbar 1 2 (by decide) (pOp hbar 1 F)]
  rw [crossPL2, e1, e2, pOp_pOp_comm hbar 0 2 F, pOp_pOp_comm hbar 1 2 F]
  simp only [quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat]
  ring

/-- (L × p)_0 = -B_0. -/
theorem crossLP0_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP0 hbar F = -quadB hbar 0 F := by
  simp only [crossLP0, LOp1, LOp2, quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat] <;> try ring

/-- (L × p)_1 = -B_1. -/
theorem crossLP1_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP1 hbar F = -quadB hbar 1 F := by
  simp only [crossLP1, LOp2, LOp0, quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat] <;> try ring

/-- (L × p)_2 = -B_2. -/
theorem crossLP2_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP2 hbar F = -quadB hbar 2 F := by
  simp only [crossLP2, LOp0, LOp1, quadB, pOp, pderiv_C_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, map_one, map_ofNat] <;> try ring

/-- 対称化された積 sym_0 = (p × L)_0 - iħ p_0. -/
theorem sym0_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym0 hbar F = crossPL0 hbar F - C (Complex.I * hbar) * pOp hbar 0 F := by
  have hkey : C (1 / 2 : ℂ) * (crossPL0 hbar F - crossLP0 hbar F)
      = crossPL0 hbar F - C (Complex.I * hbar) * pOp hbar 0 F := by
    rw [crossPL0_eq, crossLP0_eq]
    have hC2 : C (2 * Complex.I * hbar)
        = (2 : MvPolynomial (Fin 3) ℂ) * C (Complex.I * hbar) := by
      simp only [map_mul, map_ofNat, mul_assoc]
    rw [hC2]
    rw [show (quadB hbar 0 F + 2 * C (Complex.I * hbar) * pOp hbar 0 F)
        - (-quadB hbar 0 F)
        = 2 * (quadB hbar 0 F + C (Complex.I * hbar) * pOp hbar 0 F) by
      rw [show (2 : MvPolynomial (Fin 3) ℂ)
          * (quadB hbar 0 F + C (Complex.I * hbar) * pOp hbar 0 F)
          = 2 * quadB hbar 0 F + 2 * (C (Complex.I * hbar) * pOp hbar 0 F) by ring]
      ring]
    rw [C_half_mul_two]
    ring
  simp only [sym0]
  exact hkey

/-- 対称化された積 sym_1 = (p × L)_1 - iħ p_1. -/
theorem sym1_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym1 hbar F = crossPL1 hbar F - C (Complex.I * hbar) * pOp hbar 1 F := by
  have hkey : C (1 / 2 : ℂ) * (crossPL1 hbar F - crossLP1 hbar F)
      = crossPL1 hbar F - C (Complex.I * hbar) * pOp hbar 1 F := by
    rw [crossPL1_eq, crossLP1_eq]
    have hC2 : C (2 * Complex.I * hbar)
        = (2 : MvPolynomial (Fin 3) ℂ) * C (Complex.I * hbar) := by
      simp only [map_mul, map_ofNat, mul_assoc]
    rw [hC2]
    rw [show (quadB hbar 1 F + 2 * C (Complex.I * hbar) * pOp hbar 1 F)
        - (-quadB hbar 1 F)
        = 2 * (quadB hbar 1 F + C (Complex.I * hbar) * pOp hbar 1 F) by
      rw [show (2 : MvPolynomial (Fin 3) ℂ)
          * (quadB hbar 1 F + C (Complex.I * hbar) * pOp hbar 1 F)
          = 2 * quadB hbar 1 F + 2 * (C (Complex.I * hbar) * pOp hbar 1 F) by ring]
      ring]
    rw [C_half_mul_two]
    ring
  simp only [sym1]
  exact hkey

/-- 対称化された積 sym_2 = (p × L)_2 - iħ p_2. -/
theorem sym2_eq (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym2 hbar F = crossPL2 hbar F - C (Complex.I * hbar) * pOp hbar 2 F := by
  have hkey : C (1 / 2 : ℂ) * (crossPL2 hbar F - crossLP2 hbar F)
      = crossPL2 hbar F - C (Complex.I * hbar) * pOp hbar 2 F := by
    rw [crossPL2_eq, crossLP2_eq]
    have hC2 : C (2 * Complex.I * hbar)
        = (2 : MvPolynomial (Fin 3) ℂ) * C (Complex.I * hbar) := by
      simp only [map_mul, map_ofNat, mul_assoc]
    rw [hC2]
    rw [show (quadB hbar 2 F + 2 * C (Complex.I * hbar) * pOp hbar 2 F)
        - (-quadB hbar 2 F)
        = 2 * (quadB hbar 2 F + C (Complex.I * hbar) * pOp hbar 2 F) by
      rw [show (2 : MvPolynomial (Fin 3) ℂ)
          * (quadB hbar 2 F + C (Complex.I * hbar) * pOp hbar 2 F)
          = 2 * quadB hbar 2 F + 2 * (C (Complex.I * hbar) * pOp hbar 2 F) by ring]
      ring]
    rw [C_half_mul_two]
    ring
  simp only [sym2]
  exact hkey

/-- 対称化の補正 sym_0 - (p × L)_0 = -ħ² ∂_0. -/
theorem sym0_sub (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym0 hbar F - crossPL0 hbar F = -(C (hbar ^ 2) * pderiv 0 F) := by
  have hI : (Complex.I * hbar) * (-Complex.I * hbar) = hbar ^ 2 := by
    linear_combination (-hbar ^ 2) * Complex.I_mul_I
  have h : C (Complex.I * hbar) * pOp hbar 0 F = C (hbar ^ 2) * pderiv 0 F := by
    simp only [pOp, ← mul_assoc, ← map_mul, hI]
  rw [sym0_eq, show crossPL0 hbar F - C (Complex.I * hbar) * pOp hbar 0 F
      - crossPL0 hbar F = -(C (Complex.I * hbar) * pOp hbar 0 F) by abel, h]

/-- 対称化の補正 sym_1 - (p × L)_1 = -ħ² ∂_1. -/
theorem sym1_sub (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym1 hbar F - crossPL1 hbar F = -(C (hbar ^ 2) * pderiv 1 F) := by
  have hI : (Complex.I * hbar) * (-Complex.I * hbar) = hbar ^ 2 := by
    linear_combination (-hbar ^ 2) * Complex.I_mul_I
  have h : C (Complex.I * hbar) * pOp hbar 1 F = C (hbar ^ 2) * pderiv 1 F := by
    simp only [pOp, ← mul_assoc, ← map_mul, hI]
  rw [sym1_eq, show crossPL1 hbar F - C (Complex.I * hbar) * pOp hbar 1 F
      - crossPL1 hbar F = -(C (Complex.I * hbar) * pOp hbar 1 F) by abel, h]

/-- 対称化の補正 sym_2 - (p × L)_2 = -ħ² ∂_2. -/
theorem sym2_sub (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    sym2 hbar F - crossPL2 hbar F = -(C (hbar ^ 2) * pderiv 2 F) := by
  have hI : (Complex.I * hbar) * (-Complex.I * hbar) = hbar ^ 2 := by
    linear_combination (-hbar ^ 2) * Complex.I_mul_I
  have h : C (Complex.I * hbar) * pOp hbar 2 F = C (hbar ^ 2) * pderiv 2 F := by
    simp only [pOp, ← mul_assoc, ← map_mul, hI]
  rw [sym2_eq, show crossPL2 hbar F - C (Complex.I * hbar) * pOp hbar 2 F
      - crossPL2 hbar F = -(C (Complex.I * hbar) * pOp hbar 2 F) by abel, h]

/-- 古典極限 (係数ごと): sym_0 - (p × L)_0 の各係数は ħ → 0 で 0 に収束する. -/
theorem sym0_limit (F : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    Tendsto (fun hbar : ℂ => (sym0 hbar F - crossPL0 hbar F).coeff s) (𝓝 0) (𝓝 0) := by
  have h : ∀ hbar : ℂ, (sym0 hbar F - crossPL0 hbar F).coeff s
      = (-(hbar ^ 2)) * (pderiv 0 F).coeff s := by
    intro hbar
    rw [sym0_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, neg_mul]
  simp only [h]
  have h1 : Tendsto (fun hbar : ℂ => -(hbar ^ 2)) (𝓝 0) (𝓝 0) := by
    have h2 := (continuous_pow 2).tendsto (0 : ℂ)
    simpa using h2.neg
  simpa using Filter.Tendsto.mul_const ((pderiv 0 F).coeff s) h1

/-- 古典極限 (係数ごと): sym_1 - (p × L)_1 の各係数は ħ → 0 で 0 に収束する. -/
theorem sym1_limit (F : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    Tendsto (fun hbar : ℂ => (sym1 hbar F - crossPL1 hbar F).coeff s) (𝓝 0) (𝓝 0) := by
  have h : ∀ hbar : ℂ, (sym1 hbar F - crossPL1 hbar F).coeff s
      = (-(hbar ^ 2)) * (pderiv 1 F).coeff s := by
    intro hbar
    rw [sym1_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, neg_mul]
  simp only [h]
  have h1 : Tendsto (fun hbar : ℂ => -(hbar ^ 2)) (𝓝 0) (𝓝 0) := by
    have h2 := (continuous_pow 2).tendsto (0 : ℂ)
    simpa using h2.neg
  simpa using Filter.Tendsto.mul_const ((pderiv 1 F).coeff s) h1

/-- 古典極限 (係数ごと): sym_2 - (p × L)_2 の各係数は ħ → 0 で 0 に収束する. -/
theorem sym2_limit (F : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    Tendsto (fun hbar : ℂ => (sym2 hbar F - crossPL2 hbar F).coeff s) (𝓝 0) (𝓝 0) := by
  have h : ∀ hbar : ℂ, (sym2 hbar F - crossPL2 hbar F).coeff s
      = (-(hbar ^ 2)) * (pderiv 2 F).coeff s := by
    intro hbar
    rw [sym2_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, neg_mul]
  simp only [h]
  have h1 : Tendsto (fun hbar : ℂ => -(hbar ^ 2)) (𝓝 0) (𝓝 0) := by
    have h2 := (continuous_pow 2).tendsto (0 : ℂ)
    simpa using h2.neg
  simpa using Filter.Tendsto.mul_const ((pderiv 2 F).coeff s) h1

end CFT.Q3
