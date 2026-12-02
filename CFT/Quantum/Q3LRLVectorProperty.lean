/-
Q3:水素原子 ― 第24段(量子 LRL のベクトル性:多項式模型)

命題帳 Q3 の残りだった「量子 LRL 全体のベクトル性
[L_i, A'_j] = iħε_ijk A'_k と ħ → 0 での古典 LRL への対応」の
うち、多項式模型での対称化部分 sym のベクトル性を扱う。
第19段の sym_i = (1/2)((p × L)_i - (L × p)_i) に対し、次を示す。

* Q3-24a [基礎]: [L_i, p_j] = iħε_ijk p_k (9 本)。
* Q3-24b [基礎]: [L_i, L_j] = i�ħε_ijk L_k (LOp 形、6 本+対角 0)。
* Q3-24c [主]: [L_i, (p × L)_j] = iħε_ijk (p × L)_k (9 本)。
* Q3-24d [主]: [L_i, (L × p)_j] = iħε_ijk (L × p)_k (9 本)。
* Q3-24e [主]: [L_i, sym_j] = iħε_ijk sym_k (9 本)。

ここで [A, B]F = A(B F) - B(A F) は作用素の交換子を F に
作用させたものである。証明の核は交換子の Leibniz 則
[L, U∘V] = [L, U]∘V + U∘[L, V] と、ε テンソルの縮約である。

sympy による照合(2026-11-25):単項式 x^a y^b z^c (a,b,c ≤ 3) の
全てで上の 45 本の恒等式を確認済み(`/tmp/q3_24_sympy.py`)。

残る部分(未形式化、正直に記録):(i) -mk r̂ の項を含む量子 LRL
A' = sym - mk r̂ 全体と古典 LRL (第6・7段) との対応。r̂ は
多項式ではないため関数模型への移し替えが要る(第23段の
[L_a, r̂_b] との組立て)。(ii) 作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3LRLSymmetrization

namespace CFT.Q3

open MvPolynomial Finset Filter Topology

/-- 運動量作用素は符号を通す. -/
theorem pOp_neg (hbar : ℂ) (i : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    pOp hbar i (-F) = -pOp hbar i F := by
  simp [pOp]

/-- L₀ は差を通す. -/
theorem LOp0_sub (hbar : ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (F - G) = LOp0 hbar F - LOp0 hbar G := by
  simp only [LOp0, pOp_sub]
  ring

/-- L₁ は差を通す. -/
theorem LOp1_sub (hbar : ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (F - G) = LOp1 hbar F - LOp1 hbar G := by
  simp only [LOp1, pOp_sub]
  ring

/-- L₂ は差を通す. -/
theorem LOp2_sub (hbar : ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (F - G) = LOp2 hbar F - LOp2 hbar G := by
  simp only [LOp2, pOp_sub]
  ring

/-- L₀ は定数倍を通す. -/
theorem LOp0_C_mul (hbar : ℂ) (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (C c * F) = C c * LOp0 hbar F := by
  simp only [LOp0, pOp_mul_C]
  ring

/-- L₁ は定数倍を通す. -/
theorem LOp1_C_mul (hbar : ℂ) (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (C c * F) = C c * LOp1 hbar F := by
  simp only [LOp1, pOp_mul_C]
  ring

/-- L₂ は定数倍を通す. -/
theorem LOp2_C_mul (hbar : ℂ) (c : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (C c * F) = C c * LOp2 hbar F := by
  simp only [LOp2, pOp_mul_C]
  ring

/-- [L₀, p₀] = 0. -/
theorem comm_LOp0_pOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (pOp hbar 0 F) - pOp hbar 0 (LOp0 hbar F) = 0 := by
  simp only [LOp0, pOp_sub,
    pOp_mul_X_ne hbar 0 1 (by decide) (pOp hbar 2 F),
    pOp_mul_X_ne hbar 0 2 (by decide) (pOp hbar 1 F)]
  rw [pOp_pOp_comm hbar 2 0 F, pOp_pOp_comm hbar 1 0 F]
  abel

/-- [L₀, p₁] = iħ p₂. -/
theorem comm_LOp0_pOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (pOp hbar 1 F) - pOp hbar 1 (LOp0 hbar F)
      = C (Complex.I * hbar) * pOp hbar 2 F := by
  simp only [LOp0, pOp_sub,
    pOp_mul_X_eq hbar 1 (pOp hbar 2 F),
    pOp_mul_X_ne hbar 1 2 (by decide) (pOp hbar 1 F)]
  rw [pOp_pOp_comm hbar 2 1 F]
  abel

/-- [L₀, p₂] = -iħ p₁. -/
theorem comm_LOp0_pOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (pOp hbar 2 F) - pOp hbar 2 (LOp0 hbar F)
      = -(C (Complex.I * hbar) * pOp hbar 1 F) := by
  simp only [LOp0, pOp_sub,
    pOp_mul_X_ne hbar 2 1 (by decide) (pOp hbar 2 F),
    pOp_mul_X_eq hbar 2 (pOp hbar 1 F)]
  rw [pOp_pOp_comm hbar 2 1 F]
  abel

/-- [L₁, p₀] = -iħ p₂. -/
theorem comm_LOp1_pOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (pOp hbar 0 F) - pOp hbar 0 (LOp1 hbar F)
      = -(C (Complex.I * hbar) * pOp hbar 2 F) := by
  simp only [LOp1, pOp_sub,
    pOp_mul_X_ne hbar 0 2 (by decide) (pOp hbar 0 F),
    pOp_mul_X_eq hbar 0 (pOp hbar 2 F)]
  rw [pOp_pOp_comm hbar 0 2 F]
  abel

/-- [L₁, p₁] = 0. -/
theorem comm_LOp1_pOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (pOp hbar 1 F) - pOp hbar 1 (LOp1 hbar F) = 0 := by
  simp only [LOp1, pOp_sub,
    pOp_mul_X_ne hbar 1 2 (by decide) (pOp hbar 0 F),
    pOp_mul_X_ne hbar 1 0 (by decide) (pOp hbar 2 F)]
  rw [pOp_pOp_comm hbar 0 1 F, pOp_pOp_comm hbar 2 1 F]
  abel

/-- [L₁, p₂] = iħ p₀. -/
theorem comm_LOp1_pOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (pOp hbar 2 F) - pOp hbar 2 (LOp1 hbar F)
      = C (Complex.I * hbar) * pOp hbar 0 F := by
  simp only [LOp1, pOp_sub,
    pOp_mul_X_eq hbar 2 (pOp hbar 0 F),
    pOp_mul_X_ne hbar 2 0 (by decide) (pOp hbar 2 F)]
  rw [pOp_pOp_comm hbar 0 2 F]
  abel

/-- [L₂, p₀] = iħ p₁. -/
theorem comm_LOp2_pOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (pOp hbar 0 F) - pOp hbar 0 (LOp2 hbar F)
      = C (Complex.I * hbar) * pOp hbar 1 F := by
  simp only [LOp2, pOp_sub,
    pOp_mul_X_eq hbar 0 (pOp hbar 1 F),
    pOp_mul_X_ne hbar 0 1 (by decide) (pOp hbar 0 F)]
  rw [pOp_pOp_comm hbar 1 0 F]
  abel

/-- [L₂, p₁] = -iħ p₀. -/
theorem comm_LOp2_pOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (pOp hbar 1 F) - pOp hbar 1 (LOp2 hbar F)
      = -(C (Complex.I * hbar) * pOp hbar 0 F) := by
  simp only [LOp2, pOp_sub,
    pOp_mul_X_ne hbar 1 0 (by decide) (pOp hbar 1 F),
    pOp_mul_X_eq hbar 1 (pOp hbar 0 F)]
  rw [pOp_pOp_comm hbar 1 0 F]
  abel

/-- [L₂, p₂] = 0. -/
theorem comm_LOp2_pOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (pOp hbar 2 F) - pOp hbar 2 (LOp2 hbar F) = 0 := by
  simp only [LOp2, pOp_sub,
    pOp_mul_X_ne hbar 2 0 (by decide) (pOp hbar 1 F),
    pOp_mul_X_ne hbar 2 1 (by decide) (pOp hbar 0 F)]
  rw [pOp_pOp_comm hbar 1 2 F, pOp_pOp_comm hbar 0 2 F]
  abel

/-- [L₀, L₁] = iħ L₂. -/
theorem comm_LOp0_LOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (LOp1 hbar F) - LOp1 hbar (LOp0 hbar F)
      = C (Complex.I * hbar) * LOp2 hbar F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I * hbar) * (-Complex.I * hbar) = (-(hbar ^ 2) : ℂ) := by
    have e : (-Complex.I * hbar) * (-Complex.I * hbar)
        = ((-Complex.I) * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by
      rw [neg_mul_neg, Complex.I_mul_I]]
    ring
  have hI2 : (Complex.I * hbar) * (-Complex.I * hbar) = (hbar ^ 2 : ℂ) := by
    have e : (Complex.I * hbar) * (-Complex.I * hbar)
        = (Complex.I * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show Complex.I * (-Complex.I) = (1 : ℂ) by
      rw [mul_neg, Complex.I_mul_I, neg_neg]]
    ring
  have e1 : LOp0 hbar (LOp1 hbar F) = C (-(hbar ^ 2)) * J₁ (J₂ F) := by
    simp only [LOp1_eq_J, LOp0_eq_J, J₁_C_mul, ← mul_assoc, hC, hI]
  have e2 : LOp1 hbar (LOp0 hbar F) = C (-(hbar ^ 2)) * J₂ (J₁ F) := by
    simp only [LOp0_eq_J, LOp1_eq_J, J₂_C_mul, ← mul_assoc, hC, hI]
  have e3 : C (Complex.I * hbar) * LOp2 hbar F = C (hbar ^ 2) * J₃ F := by
    simp only [LOp2_eq_J, ← mul_assoc, hC, hI2]
  rw [e1, e2, e3]
  have hneg : C (-(hbar ^ 2) : ℂ) = -(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ) :=
    map_neg _ _
  rw [hneg]
  linear_combination (-(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ)) * comm_J₁_J₂ F

/-- [L₁, L₂] = iħ L₀. -/
theorem comm_LOp1_LOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (LOp2 hbar F) - LOp2 hbar (LOp1 hbar F)
      = C (Complex.I * hbar) * LOp0 hbar F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I * hbar) * (-Complex.I * hbar) = (-(hbar ^ 2) : ℂ) := by
    have e : (-Complex.I * hbar) * (-Complex.I * hbar)
        = ((-Complex.I) * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by
      rw [neg_mul_neg, Complex.I_mul_I]]
    ring
  have hI2 : (Complex.I * hbar) * (-Complex.I * hbar) = (hbar ^ 2 : ℂ) := by
    have e : (Complex.I * hbar) * (-Complex.I * hbar)
        = (Complex.I * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show Complex.I * (-Complex.I) = (1 : ℂ) by
      rw [mul_neg, Complex.I_mul_I, neg_neg]]
    ring
  have e1 : LOp1 hbar (LOp2 hbar F) = C (-(hbar ^ 2)) * J₂ (J₃ F) := by
    simp only [LOp2_eq_J, LOp1_eq_J, J₂_C_mul, ← mul_assoc, hC, hI]
  have e2 : LOp2 hbar (LOp1 hbar F) = C (-(hbar ^ 2)) * J₃ (J₂ F) := by
    simp only [LOp1_eq_J, LOp2_eq_J, J₃_C_mul, ← mul_assoc, hC, hI]
  have e3 : C (Complex.I * hbar) * LOp0 hbar F = C (hbar ^ 2) * J₁ F := by
    simp only [LOp0_eq_J, ← mul_assoc, hC, hI2]
  rw [e1, e2, e3]
  have hneg : C (-(hbar ^ 2) : ℂ) = -(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ) :=
    map_neg _ _
  rw [hneg]
  linear_combination (-(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ)) * comm_J₂_J₃ F

/-- [L₂, L₀] = iħ L₁. -/
theorem comm_LOp2_LOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (LOp0 hbar F) - LOp0 hbar (LOp2 hbar F)
      = C (Complex.I * hbar) * LOp1 hbar F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I * hbar) * (-Complex.I * hbar) = (-(hbar ^ 2) : ℂ) := by
    have e : (-Complex.I * hbar) * (-Complex.I * hbar)
        = ((-Complex.I) * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by
      rw [neg_mul_neg, Complex.I_mul_I]]
    ring
  have hI2 : (Complex.I * hbar) * (-Complex.I * hbar) = (hbar ^ 2 : ℂ) := by
    have e : (Complex.I * hbar) * (-Complex.I * hbar)
        = (Complex.I * (-Complex.I)) * (hbar * hbar) := by ring
    rw [e, show Complex.I * (-Complex.I) = (1 : ℂ) by
      rw [mul_neg, Complex.I_mul_I, neg_neg]]
    ring
  have e1 : LOp2 hbar (LOp0 hbar F) = C (-(hbar ^ 2)) * J₃ (J₁ F) := by
    simp only [LOp0_eq_J, LOp2_eq_J, J₃_C_mul, ← mul_assoc, hC, hI]
  have e2 : LOp0 hbar (LOp2 hbar F) = C (-(hbar ^ 2)) * J₁ (J₃ F) := by
    simp only [LOp2_eq_J, LOp0_eq_J, J₁_C_mul, ← mul_assoc, hC, hI]
  have e3 : C (Complex.I * hbar) * LOp1 hbar F = C (hbar ^ 2) * J₂ F := by
    simp only [LOp1_eq_J, ← mul_assoc, hC, hI2]
  rw [e1, e2, e3]
  have hneg : C (-(hbar ^ 2) : ℂ) = -(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ) :=
    map_neg _ _
  rw [hneg]
  linear_combination (-(C (hbar ^ 2) : MvPolynomial (Fin 3) ℂ)) * comm_J₃_J₁ F

/-- [L₁, L₀] = -iħ L₂. -/
theorem comm_LOp1_LOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (LOp0 hbar F) - LOp0 hbar (LOp1 hbar F)
      = -(C (Complex.I * hbar) * LOp2 hbar F) := by
  linear_combination -comm_LOp0_LOp1 hbar F

/-- [L₂, L₁] = -iħ L₀. -/
theorem comm_LOp2_LOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (LOp1 hbar F) - LOp1 hbar (LOp2 hbar F)
      = -(C (Complex.I * hbar) * LOp0 hbar F) := by
  linear_combination -comm_LOp1_LOp2 hbar F

/-- [L₀, L₂] = -iħ L₁. -/
theorem comm_LOp0_LOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (LOp2 hbar F) - LOp2 hbar (LOp0 hbar F)
      = -(C (Complex.I * hbar) * LOp1 hbar F) := by
  linear_combination -comm_LOp2_LOp0 hbar F

/-- 運動量作用素は 0 を 0 に写す. -/
theorem pOp_zero (hbar : ℂ) (i : Fin 3) :
    pOp hbar i 0 = 0 := by
  simp [pOp]

/-- [L₀, L₀] = 0. -/
theorem comm_LOp0_LOp0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (LOp0 hbar F) - LOp0 hbar (LOp0 hbar F) = 0 :=
  sub_self _

/-- [L₁, L₁] = 0. -/
theorem comm_LOp1_LOp1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (LOp1 hbar F) - LOp1 hbar (LOp1 hbar F) = 0 :=
  sub_self _

/-- [L₂, L₂] = 0. -/
theorem comm_LOp2_LOp2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (LOp2 hbar F) - LOp2 hbar (LOp2 hbar F) = 0 :=
  sub_self _

/-- [L₀, (p × L)₀] = 0. -/
theorem comm_LOp0_crossPL0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp0 hbar F) = 0 := by
  have hA : LOp0 hbar (pOp hbar 1 (LOp2 hbar F))
      - pOp hbar 1 (LOp2 hbar (LOp0 hbar F))
      = C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F)
        - C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F) := by
    have hsplit : LOp0 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 1 (LOp2 hbar F))
          - pOp hbar 1 (LOp0 hbar (LOp2 hbar F)))
          + (pOp hbar 1 (LOp0 hbar (LOp2 hbar F))
            - pOp hbar 1 (LOp2 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp1 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 1 (LOp0 hbar (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp0 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F)) := by
      rw [← pOp_sub, comm_LOp0_LOp2, pOp_neg, pOp_mul_C]
    rw [hLL]
    abel
  have hB : LOp0 hbar (pOp hbar 2 (LOp1 hbar F))
      - pOp hbar 2 (LOp1 hbar (LOp0 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F))
        + C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F) := by
    have hsplit : LOp0 hbar (pOp hbar 2 (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp0 hbar (LOp1 hbar F)))
          + (pOp hbar 2 (LOp0 hbar (LOp1 hbar F))
            - pOp hbar 2 (LOp1 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp2 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 2 (LOp0 hbar (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp0 hbar F))
        = C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F) := by
      rw [← pOp_sub, comm_LOp0_LOp1, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp0 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp0 hbar F)
      = (LOp0 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp0 hbar F)))
        - (LOp0 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp1 hbar (LOp0 hbar F))) := by
    simp only [crossPL0, LOp0_sub]
    abel
  rw [hsplit, hA, hB]
  abel

/-- [L₁, (p × L)₀] = -iħ (p × L)₂. -/
theorem comm_LOp1_crossPL0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp1 hbar F)
      = -(C (Complex.I * hbar) * crossPL2 hbar F) := by
  have hA : LOp1 hbar (pOp hbar 1 (LOp2 hbar F))
      - pOp hbar 1 (LOp2 hbar (LOp1 hbar F))
      = 0 + C (Complex.I * hbar) * pOp hbar 1 (LOp0 hbar F) := by
    have hsplit : LOp1 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 1 (LOp2 hbar F))
          - pOp hbar 1 (LOp1 hbar (LOp2 hbar F)))
          + (pOp hbar 1 (LOp1 hbar (LOp2 hbar F))
            - pOp hbar 1 (LOp2 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp1 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 1 (LOp1 hbar (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp1 hbar F))
        = C (Complex.I * hbar) * pOp hbar 1 (LOp0 hbar F) := by
      rw [← pOp_sub, comm_LOp1_LOp2, pOp_mul_C]
    rw [hLL]
  have hB : LOp1 hbar (pOp hbar 2 (LOp1 hbar F))
      - pOp hbar 2 (LOp1 hbar (LOp1 hbar F))
      = C (Complex.I * hbar) * pOp hbar 0 (LOp1 hbar F) + 0 := by
    have hsplit : LOp1 hbar (pOp hbar 2 (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp1 hbar (LOp1 hbar F)))
          + (pOp hbar 2 (LOp1 hbar (LOp1 hbar F))
            - pOp hbar 2 (LOp1 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp2 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 2 (LOp1 hbar (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp1 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp1_LOp1, pOp_zero]
    rw [hLL]
  have hsplit : LOp1 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp1 hbar F)
      = (LOp1 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp1 hbar F)))
        - (LOp1 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp1 hbar (LOp1 hbar F))) := by
    simp only [crossPL0, LOp1_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL2]
  ring

/-- [L₂, (p × L)₀] = iħ (p × L)₁. -/
theorem comm_LOp2_crossPL0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp2 hbar F)
      = C (Complex.I * hbar) * crossPL1 hbar F := by
  have hA : LOp2 hbar (pOp hbar 1 (LOp2 hbar F))
      - pOp hbar 1 (LOp2 hbar (LOp2 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 0 (LOp2 hbar F)) + 0 := by
    have hsplit : LOp2 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 1 (LOp2 hbar F))
          - pOp hbar 1 (LOp2 hbar (LOp2 hbar F)))
          + (pOp hbar 1 (LOp2 hbar (LOp2 hbar F))
            - pOp hbar 1 (LOp2 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp1 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 1 (LOp2 hbar (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp2 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp2_LOp2, pOp_zero]
    rw [hLL]
  have hB : LOp2 hbar (pOp hbar 2 (LOp1 hbar F))
      - pOp hbar 2 (LOp1 hbar (LOp2 hbar F))
      = 0 + -(C (Complex.I * hbar) * pOp hbar 2 (LOp0 hbar F)) := by
    have hsplit : LOp2 hbar (pOp hbar 2 (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp2 hbar (LOp1 hbar F)))
          + (pOp hbar 2 (LOp2 hbar (LOp1 hbar F))
            - pOp hbar 2 (LOp1 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp2 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 2 (LOp2 hbar (LOp1 hbar F))
        - pOp hbar 2 (LOp1 hbar (LOp2 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 2 (LOp0 hbar F)) := by
      rw [← pOp_sub, comm_LOp2_LOp1, pOp_neg, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp2 hbar (crossPL0 hbar F) - crossPL0 hbar (LOp2 hbar F)
      = (LOp2 hbar (pOp hbar 1 (LOp2 hbar F))
        - pOp hbar 1 (LOp2 hbar (LOp2 hbar F)))
        - (LOp2 hbar (pOp hbar 2 (LOp1 hbar F))
          - pOp hbar 2 (LOp1 hbar (LOp2 hbar F))) := by
    simp only [crossPL0, LOp2_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL1]
  ring

/-- [L₀, (p × L)₁] = iħ (p × L)₂. -/
theorem comm_LOp0_crossPL1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp0 hbar F)
      = C (Complex.I * hbar) * crossPL2 hbar F := by
  have hA : LOp0 hbar (pOp hbar 2 (LOp0 hbar F))
      - pOp hbar 2 (LOp0 hbar (LOp0 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 1 (LOp0 hbar F)) + 0 := by
    have hsplit : LOp0 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 2 (LOp0 hbar F))
          - pOp hbar 2 (LOp0 hbar (LOp0 hbar F)))
          + (pOp hbar 2 (LOp0 hbar (LOp0 hbar F))
            - pOp hbar 2 (LOp0 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp2 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 2 (LOp0 hbar (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp0 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp0_LOp0, pOp_zero]
    rw [hLL]
  have hB : LOp0 hbar (pOp hbar 0 (LOp2 hbar F))
      - pOp hbar 0 (LOp2 hbar (LOp0 hbar F))
      = 0 + -(C (Complex.I * hbar) * pOp hbar 0 (LOp1 hbar F)) := by
    have hsplit : LOp0 hbar (pOp hbar 0 (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp0 hbar (LOp2 hbar F)))
          + (pOp hbar 0 (LOp0 hbar (LOp2 hbar F))
            - pOp hbar 0 (LOp2 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp0 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 0 (LOp0 hbar (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp0 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 0 (LOp1 hbar F)) := by
      rw [← pOp_sub, comm_LOp0_LOp2, pOp_neg, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp0 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp0 hbar F)
      = (LOp0 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp0 hbar F)))
        - (LOp0 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp2 hbar (LOp0 hbar F))) := by
    simp only [crossPL1, LOp0_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL2]
  ring

/-- [L₁, (p × L)₁] = 0. -/
theorem comm_LOp1_crossPL1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp1 hbar F) = 0 := by
  have hA : LOp1 hbar (pOp hbar 2 (LOp0 hbar F))
      - pOp hbar 2 (LOp0 hbar (LOp1 hbar F))
      = C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F)
        + -(C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F)) := by
    have hsplit : LOp1 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 2 (LOp0 hbar F))
          - pOp hbar 2 (LOp1 hbar (LOp0 hbar F)))
          + (pOp hbar 2 (LOp1 hbar (LOp0 hbar F))
            - pOp hbar 2 (LOp0 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp2 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 2 (LOp1 hbar (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp1 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F)) := by
      rw [← pOp_sub, comm_LOp1_LOp0, pOp_neg, pOp_mul_C]
    rw [hLL]
  have hB : LOp1 hbar (pOp hbar 0 (LOp2 hbar F))
      - pOp hbar 0 (LOp2 hbar (LOp1 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 2 (LOp2 hbar F))
        + C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F) := by
    have hsplit : LOp1 hbar (pOp hbar 0 (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp1 hbar (LOp2 hbar F)))
          + (pOp hbar 0 (LOp1 hbar (LOp2 hbar F))
            - pOp hbar 0 (LOp2 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp0 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 0 (LOp1 hbar (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp1 hbar F))
        = C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F) := by
      rw [← pOp_sub, comm_LOp1_LOp2, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp1 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp1 hbar F)
      = (LOp1 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp1 hbar F)))
        - (LOp1 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp2 hbar (LOp1 hbar F))) := by
    simp only [crossPL1, LOp1_sub]
    abel
  rw [hsplit, hA, hB]
  abel

/-- [L₂, (p × L)₁] = -iħ (p × L)₀. -/
theorem comm_LOp2_crossPL1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp2 hbar F)
      = -(C (Complex.I * hbar) * crossPL0 hbar F) := by
  have hA : LOp2 hbar (pOp hbar 2 (LOp0 hbar F))
      - pOp hbar 2 (LOp0 hbar (LOp2 hbar F))
      = 0 + C (Complex.I * hbar) * pOp hbar 2 (LOp1 hbar F) := by
    have hsplit : LOp2 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 2 (LOp0 hbar F))
          - pOp hbar 2 (LOp2 hbar (LOp0 hbar F)))
          + (pOp hbar 2 (LOp2 hbar (LOp0 hbar F))
            - pOp hbar 2 (LOp0 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp2 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 2 (LOp2 hbar (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp2 hbar F))
        = C (Complex.I * hbar) * pOp hbar 2 (LOp1 hbar F) := by
      rw [← pOp_sub, comm_LOp2_LOp0, pOp_mul_C]
    rw [hLL]
  have hB : LOp2 hbar (pOp hbar 0 (LOp2 hbar F))
      - pOp hbar 0 (LOp2 hbar (LOp2 hbar F))
      = C (Complex.I * hbar) * pOp hbar 1 (LOp2 hbar F) + 0 := by
    have hsplit : LOp2 hbar (pOp hbar 0 (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp2 hbar (LOp2 hbar F)))
          + (pOp hbar 0 (LOp2 hbar (LOp2 hbar F))
            - pOp hbar 0 (LOp2 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp0 hbar (LOp2 hbar F)]
    have hLL : pOp hbar 0 (LOp2 hbar (LOp2 hbar F))
        - pOp hbar 0 (LOp2 hbar (LOp2 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp2_LOp2, pOp_zero]
    rw [hLL]
  have hsplit : LOp2 hbar (crossPL1 hbar F) - crossPL1 hbar (LOp2 hbar F)
      = (LOp2 hbar (pOp hbar 2 (LOp0 hbar F))
        - pOp hbar 2 (LOp0 hbar (LOp2 hbar F)))
        - (LOp2 hbar (pOp hbar 0 (LOp2 hbar F))
          - pOp hbar 0 (LOp2 hbar (LOp2 hbar F))) := by
    simp only [crossPL1, LOp2_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL0]
  ring

/-- [L₀, (p × L)₂] = -iħ (p × L)₁. -/
theorem comm_LOp0_crossPL2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp0 hbar F)
      = -(C (Complex.I * hbar) * crossPL1 hbar F) := by
  have hA : LOp0 hbar (pOp hbar 0 (LOp1 hbar F))
      - pOp hbar 0 (LOp1 hbar (LOp0 hbar F))
      = 0 + C (Complex.I * hbar) * pOp hbar 0 (LOp2 hbar F) := by
    have hsplit : LOp0 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 0 (LOp1 hbar F))
          - pOp hbar 0 (LOp0 hbar (LOp1 hbar F)))
          + (pOp hbar 0 (LOp0 hbar (LOp1 hbar F))
            - pOp hbar 0 (LOp1 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp0 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 0 (LOp0 hbar (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp0 hbar F))
        = C (Complex.I * hbar) * pOp hbar 0 (LOp2 hbar F) := by
      rw [← pOp_sub, comm_LOp0_LOp1, pOp_mul_C]
    rw [hLL]
  have hB : LOp0 hbar (pOp hbar 1 (LOp0 hbar F))
      - pOp hbar 1 (LOp0 hbar (LOp0 hbar F))
      = C (Complex.I * hbar) * pOp hbar 2 (LOp0 hbar F) + 0 := by
    have hsplit : LOp0 hbar (pOp hbar 1 (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp0 hbar F))
        = (LOp0 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp0 hbar (LOp0 hbar F)))
          + (pOp hbar 1 (LOp0 hbar (LOp0 hbar F))
            - pOp hbar 1 (LOp0 hbar (LOp0 hbar F))) := by
      abel
    rw [hsplit, comm_LOp0_pOp1 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 1 (LOp0 hbar (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp0 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp0_LOp0, pOp_zero]
    rw [hLL]
  have hsplit : LOp0 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp0 hbar F)
      = (LOp0 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp0 hbar F)))
        - (LOp0 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp0 hbar (LOp0 hbar F))) := by
    simp only [crossPL2, LOp0_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL1]
  ring

/-- [L₁, (p × L)₂] = iħ (p × L)₀. -/
theorem comm_LOp1_crossPL2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp1 hbar F)
      = C (Complex.I * hbar) * crossPL0 hbar F := by
  have hA : LOp1 hbar (pOp hbar 0 (LOp1 hbar F))
      - pOp hbar 0 (LOp1 hbar (LOp1 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 2 (LOp1 hbar F)) + 0 := by
    have hsplit : LOp1 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 0 (LOp1 hbar F))
          - pOp hbar 0 (LOp1 hbar (LOp1 hbar F)))
          + (pOp hbar 0 (LOp1 hbar (LOp1 hbar F))
            - pOp hbar 0 (LOp1 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp0 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 0 (LOp1 hbar (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp1 hbar F))
        = 0 := by
      rw [← pOp_sub, comm_LOp1_LOp1, pOp_zero]
    rw [hLL]
  have hB : LOp1 hbar (pOp hbar 1 (LOp0 hbar F))
      - pOp hbar 1 (LOp0 hbar (LOp1 hbar F))
      = 0 + -(C (Complex.I * hbar) * pOp hbar 1 (LOp2 hbar F)) := by
    have hsplit : LOp1 hbar (pOp hbar 1 (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp1 hbar F))
        = (LOp1 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp1 hbar (LOp0 hbar F)))
          + (pOp hbar 1 (LOp1 hbar (LOp0 hbar F))
            - pOp hbar 1 (LOp0 hbar (LOp1 hbar F))) := by
      abel
    rw [hsplit, comm_LOp1_pOp1 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 1 (LOp1 hbar (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp1 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 1 (LOp2 hbar F)) := by
      rw [← pOp_sub, comm_LOp1_LOp0, pOp_neg, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp1 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp1 hbar F)
      = (LOp1 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp1 hbar F)))
        - (LOp1 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp0 hbar (LOp1 hbar F))) := by
    simp only [crossPL2, LOp1_sub]
    abel
  rw [hsplit, hA, hB]
  simp only [crossPL0]
  ring

/-- [L₂, (p × L)₂] = 0. -/
theorem comm_LOp2_crossPL2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp2 hbar F) = 0 := by
  have hA : LOp2 hbar (pOp hbar 0 (LOp1 hbar F))
      - pOp hbar 0 (LOp1 hbar (LOp2 hbar F))
      = C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F)
        + -(C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F)) := by
    have hsplit : LOp2 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 0 (LOp1 hbar F))
          - pOp hbar 0 (LOp2 hbar (LOp1 hbar F)))
          + (pOp hbar 0 (LOp2 hbar (LOp1 hbar F))
            - pOp hbar 0 (LOp1 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp0 hbar (LOp1 hbar F)]
    have hLL : pOp hbar 0 (LOp2 hbar (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp2 hbar F))
        = -(C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F)) := by
      rw [← pOp_sub, comm_LOp2_LOp1, pOp_neg, pOp_mul_C]
    rw [hLL]
  have hB : LOp2 hbar (pOp hbar 1 (LOp0 hbar F))
      - pOp hbar 1 (LOp0 hbar (LOp2 hbar F))
      = -(C (Complex.I * hbar) * pOp hbar 0 (LOp0 hbar F))
        + C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F) := by
    have hsplit : LOp2 hbar (pOp hbar 1 (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp2 hbar F))
        = (LOp2 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp2 hbar (LOp0 hbar F)))
          + (pOp hbar 1 (LOp2 hbar (LOp0 hbar F))
            - pOp hbar 1 (LOp0 hbar (LOp2 hbar F))) := by
      abel
    rw [hsplit, comm_LOp2_pOp1 hbar (LOp0 hbar F)]
    have hLL : pOp hbar 1 (LOp2 hbar (LOp0 hbar F))
        - pOp hbar 1 (LOp0 hbar (LOp2 hbar F))
        = C (Complex.I * hbar) * pOp hbar 1 (LOp1 hbar F) := by
      rw [← pOp_sub, comm_LOp2_LOp0, pOp_mul_C]
    rw [hLL]
  have hsplit : LOp2 hbar (crossPL2 hbar F) - crossPL2 hbar (LOp2 hbar F)
      = (LOp2 hbar (pOp hbar 0 (LOp1 hbar F))
        - pOp hbar 0 (LOp1 hbar (LOp2 hbar F)))
        - (LOp2 hbar (pOp hbar 1 (LOp0 hbar F))
          - pOp hbar 1 (LOp0 hbar (LOp2 hbar F))) := by
    simp only [crossPL2, LOp2_sub]
    abel
  rw [hsplit, hA, hB]
  abel

/-- (L × p)₀ = 2iħ p₀ - (p × L)₀. -/
theorem crossLP0_eq_alt (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP0 hbar F = C (2 * Complex.I * hbar) * pOp hbar 0 F - crossPL0 hbar F := by
  rw [crossLP0_eq, crossPL0_eq]
  ring

/-- (L × p)₁ = 2iħ p₁ - (p × L)₁. -/
theorem crossLP1_eq_alt (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP1 hbar F = C (2 * Complex.I * hbar) * pOp hbar 1 F - crossPL1 hbar F := by
  rw [crossLP1_eq, crossPL1_eq]
  ring

/-- (L × p)₂ = 2iħ p₂ - (p × L)₂. -/
theorem crossLP2_eq_alt (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    crossLP2 hbar F = C (2 * Complex.I * hbar) * pOp hbar 2 F - crossPL2 hbar F := by
  rw [crossLP2_eq, crossPL2_eq]
  ring

/-- [L₀, (L × p)₀] = 0. -/
theorem comm_LOp0_crossLP0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossLP0 hbar F) - crossLP0 hbar (LOp0 hbar F) = 0 := by
  have h1 : LOp0 hbar (pOp hbar 0 F)
      = 0 + pOp hbar 0 (LOp0 hbar F) :=
    by linear_combination comm_LOp0_pOp0 hbar F
  have h2 : LOp0 hbar (crossPL0 hbar F)
      = 0 + crossPL0 hbar (LOp0 hbar F) :=
    by linear_combination comm_LOp0_crossPL0 hbar F
  rw [crossLP0_eq_alt, crossLP0_eq_alt hbar (LOp0 hbar F), LOp0_sub, LOp0_C_mul, h1, h2]
  ring

/-- [L₀, (L × p)₁] = iħ (L × p)₂. -/
theorem comm_LOp0_crossLP1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossLP1 hbar F) - crossLP1 hbar (LOp0 hbar F)
      = C (Complex.I * hbar) * crossLP2 hbar F := by
  have h1 : LOp0 hbar (pOp hbar 1 F)
      = C (Complex.I * hbar) * pOp hbar 2 F + pOp hbar 1 (LOp0 hbar F) :=
    by linear_combination comm_LOp0_pOp1 hbar F
  have h2 : LOp0 hbar (crossPL1 hbar F)
      = C (Complex.I * hbar) * crossPL2 hbar F + crossPL1 hbar (LOp0 hbar F) :=
    by linear_combination comm_LOp0_crossPL1 hbar F
  rw [crossLP1_eq_alt, crossLP1_eq_alt hbar (LOp0 hbar F), LOp0_sub, LOp0_C_mul, h1, h2,
    crossLP2_eq_alt]
  ring

/-- [L₀, (L × p)₂] = -iħ (L × p)₁. -/
theorem comm_LOp0_crossLP2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (crossLP2 hbar F) - crossLP2 hbar (LOp0 hbar F)
      = -(C (Complex.I * hbar) * crossLP1 hbar F) := by
  have h1 : LOp0 hbar (pOp hbar 2 F)
      = -(C (Complex.I * hbar) * pOp hbar 1 F) + pOp hbar 2 (LOp0 hbar F) :=
    by linear_combination comm_LOp0_pOp2 hbar F
  have h2 : LOp0 hbar (crossPL2 hbar F)
      = -(C (Complex.I * hbar) * crossPL1 hbar F) + crossPL2 hbar (LOp0 hbar F) :=
    by linear_combination comm_LOp0_crossPL2 hbar F
  rw [crossLP2_eq_alt, crossLP2_eq_alt hbar (LOp0 hbar F), LOp0_sub, LOp0_C_mul, h1, h2,
    crossLP1_eq_alt]
  ring

/-- [L₁, (L × p)₀] = -iħ (L × p)₂. -/
theorem comm_LOp1_crossLP0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossLP0 hbar F) - crossLP0 hbar (LOp1 hbar F)
      = -(C (Complex.I * hbar) * crossLP2 hbar F) := by
  have h1 : LOp1 hbar (pOp hbar 0 F)
      = -(C (Complex.I * hbar) * pOp hbar 2 F) + pOp hbar 0 (LOp1 hbar F) :=
    by linear_combination comm_LOp1_pOp0 hbar F
  have h2 : LOp1 hbar (crossPL0 hbar F)
      = -(C (Complex.I * hbar) * crossPL2 hbar F) + crossPL0 hbar (LOp1 hbar F) :=
    by linear_combination comm_LOp1_crossPL0 hbar F
  rw [crossLP0_eq_alt, crossLP0_eq_alt hbar (LOp1 hbar F), LOp1_sub, LOp1_C_mul, h1, h2,
    crossLP2_eq_alt]
  ring

/-- [L₁, (L × p)₁] = 0. -/
theorem comm_LOp1_crossLP1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossLP1 hbar F) - crossLP1 hbar (LOp1 hbar F) = 0 := by
  have h1 : LOp1 hbar (pOp hbar 1 F)
      = 0 + pOp hbar 1 (LOp1 hbar F) :=
    by linear_combination comm_LOp1_pOp1 hbar F
  have h2 : LOp1 hbar (crossPL1 hbar F)
      = 0 + crossPL1 hbar (LOp1 hbar F) :=
    by linear_combination comm_LOp1_crossPL1 hbar F
  rw [crossLP1_eq_alt, crossLP1_eq_alt hbar (LOp1 hbar F), LOp1_sub, LOp1_C_mul, h1, h2]
  ring

/-- [L₁, (L × p)₂] = iħ (L × p)₀. -/
theorem comm_LOp1_crossLP2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (crossLP2 hbar F) - crossLP2 hbar (LOp1 hbar F)
      = C (Complex.I * hbar) * crossLP0 hbar F := by
  have h1 : LOp1 hbar (pOp hbar 2 F)
      = C (Complex.I * hbar) * pOp hbar 0 F + pOp hbar 2 (LOp1 hbar F) :=
    by linear_combination comm_LOp1_pOp2 hbar F
  have h2 : LOp1 hbar (crossPL2 hbar F)
      = C (Complex.I * hbar) * crossPL0 hbar F + crossPL2 hbar (LOp1 hbar F) :=
    by linear_combination comm_LOp1_crossPL2 hbar F
  rw [crossLP2_eq_alt, crossLP2_eq_alt hbar (LOp1 hbar F), LOp1_sub, LOp1_C_mul, h1, h2,
    crossLP0_eq_alt]
  ring

/-- [L₂, (L × p)₀] = iħ (L × p)₁. -/
theorem comm_LOp2_crossLP0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossLP0 hbar F) - crossLP0 hbar (LOp2 hbar F)
      = C (Complex.I * hbar) * crossLP1 hbar F := by
  have h1 : LOp2 hbar (pOp hbar 0 F)
      = C (Complex.I * hbar) * pOp hbar 1 F + pOp hbar 0 (LOp2 hbar F) :=
    by linear_combination comm_LOp2_pOp0 hbar F
  have h2 : LOp2 hbar (crossPL0 hbar F)
      = C (Complex.I * hbar) * crossPL1 hbar F + crossPL0 hbar (LOp2 hbar F) :=
    by linear_combination comm_LOp2_crossPL0 hbar F
  rw [crossLP0_eq_alt, crossLP0_eq_alt hbar (LOp2 hbar F), LOp2_sub, LOp2_C_mul, h1, h2,
    crossLP1_eq_alt]
  ring

/-- [L₂, (L × p)₁] = -iħ (L × p)₀. -/
theorem comm_LOp2_crossLP1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossLP1 hbar F) - crossLP1 hbar (LOp2 hbar F)
      = -(C (Complex.I * hbar) * crossLP0 hbar F) := by
  have h1 : LOp2 hbar (pOp hbar 1 F)
      = -(C (Complex.I * hbar) * pOp hbar 0 F) + pOp hbar 1 (LOp2 hbar F) :=
    by linear_combination comm_LOp2_pOp1 hbar F
  have h2 : LOp2 hbar (crossPL1 hbar F)
      = -(C (Complex.I * hbar) * crossPL0 hbar F) + crossPL1 hbar (LOp2 hbar F) :=
    by linear_combination comm_LOp2_crossPL1 hbar F
  rw [crossLP1_eq_alt, crossLP1_eq_alt hbar (LOp2 hbar F), LOp2_sub, LOp2_C_mul, h1, h2,
    crossLP0_eq_alt]
  ring

/-- [L₂, (L × p)₂] = 0. -/
theorem comm_LOp2_crossLP2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (crossLP2 hbar F) - crossLP2 hbar (LOp2 hbar F) = 0 := by
  have h1 : LOp2 hbar (pOp hbar 2 F)
      = 0 + pOp hbar 2 (LOp2 hbar F) :=
    by linear_combination comm_LOp2_pOp2 hbar F
  have h2 : LOp2 hbar (crossPL2 hbar F)
      = 0 + crossPL2 hbar (LOp2 hbar F) :=
    by linear_combination comm_LOp2_crossPL2 hbar F
  rw [crossLP2_eq_alt, crossLP2_eq_alt hbar (LOp2 hbar F), LOp2_sub, LOp2_C_mul, h1, h2]
  ring

/-- [L₀, sym₀] = 0. -/
theorem comm_LOp0_sym0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (sym0 hbar F) - sym0 hbar (LOp0 hbar F) = 0 := by
  have h1 : LOp0 hbar (sym0 hbar F)
      = C (1 / 2 : ℂ) * (LOp0 hbar (crossPL0 hbar F) - LOp0 hbar (crossLP0 hbar F)) := by
    simp only [sym0, LOp0_C_mul, LOp0_sub]
  have h2 : sym0 hbar (LOp0 hbar F)
      = C (1 / 2 : ℂ) * (crossPL0 hbar (LOp0 hbar F) - crossLP0 hbar (LOp0 hbar F)) := by
    simp only [sym0]
  have e1 : LOp0 hbar (crossPL0 hbar F) = crossPL0 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossPL0 hbar F
  have e2 : LOp0 hbar (crossLP0 hbar F) = crossLP0 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossLP0 hbar F
  rw [h1, h2, e1, e2]
  abel

/-- [L₀, sym₁] = iħ sym₂. -/
theorem comm_LOp0_sym1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (sym1 hbar F) - sym1 hbar (LOp0 hbar F)
      = C (Complex.I * hbar) * sym2 hbar F := by
  have h1 : LOp0 hbar (sym1 hbar F)
      = C (1 / 2 : ℂ) * (LOp0 hbar (crossPL1 hbar F) - LOp0 hbar (crossLP1 hbar F)) := by
    simp only [sym1, LOp0_C_mul, LOp0_sub]
  have h2 : sym1 hbar (LOp0 hbar F)
      = C (1 / 2 : ℂ) * (crossPL1 hbar (LOp0 hbar F) - crossLP1 hbar (LOp0 hbar F)) := by
    simp only [sym1]
  have e1 : LOp0 hbar (crossPL1 hbar F)
      = C (Complex.I * hbar) * crossPL2 hbar F + crossPL1 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossPL1 hbar F
  have e2 : LOp0 hbar (crossLP1 hbar F)
      = C (Complex.I * hbar) * crossLP2 hbar F + crossLP1 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossLP1 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym2]
  ring

/-- [L₀, sym₂] = -iħ sym₁. -/
theorem comm_LOp0_sym2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp0 hbar (sym2 hbar F) - sym2 hbar (LOp0 hbar F)
      = -(C (Complex.I * hbar) * sym1 hbar F) := by
  have h1 : LOp0 hbar (sym2 hbar F)
      = C (1 / 2 : ℂ) * (LOp0 hbar (crossPL2 hbar F) - LOp0 hbar (crossLP2 hbar F)) := by
    simp only [sym2, LOp0_C_mul, LOp0_sub]
  have h2 : sym2 hbar (LOp0 hbar F)
      = C (1 / 2 : ℂ) * (crossPL2 hbar (LOp0 hbar F) - crossLP2 hbar (LOp0 hbar F)) := by
    simp only [sym2]
  have e1 : LOp0 hbar (crossPL2 hbar F)
      = -(C (Complex.I * hbar) * crossPL1 hbar F) + crossPL2 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossPL2 hbar F
  have e2 : LOp0 hbar (crossLP2 hbar F)
      = -(C (Complex.I * hbar) * crossLP1 hbar F) + crossLP2 hbar (LOp0 hbar F) := by
    linear_combination comm_LOp0_crossLP2 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym1]
  ring

/-- [L₁, sym₀] = -iħ sym₂. -/
theorem comm_LOp1_sym0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (sym0 hbar F) - sym0 hbar (LOp1 hbar F)
      = -(C (Complex.I * hbar) * sym2 hbar F) := by
  have h1 : LOp1 hbar (sym0 hbar F)
      = C (1 / 2 : ℂ) * (LOp1 hbar (crossPL0 hbar F) - LOp1 hbar (crossLP0 hbar F)) := by
    simp only [sym0, LOp1_C_mul, LOp1_sub]
  have h2 : sym0 hbar (LOp1 hbar F)
      = C (1 / 2 : ℂ) * (crossPL0 hbar (LOp1 hbar F) - crossLP0 hbar (LOp1 hbar F)) := by
    simp only [sym0]
  have e1 : LOp1 hbar (crossPL0 hbar F)
      = -(C (Complex.I * hbar) * crossPL2 hbar F) + crossPL0 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossPL0 hbar F
  have e2 : LOp1 hbar (crossLP0 hbar F)
      = -(C (Complex.I * hbar) * crossLP2 hbar F) + crossLP0 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossLP0 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym2]
  ring

/-- [L₁, sym₁] = 0. -/
theorem comm_LOp1_sym1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (sym1 hbar F) - sym1 hbar (LOp1 hbar F) = 0 := by
  have h1 : LOp1 hbar (sym1 hbar F)
      = C (1 / 2 : ℂ) * (LOp1 hbar (crossPL1 hbar F) - LOp1 hbar (crossLP1 hbar F)) := by
    simp only [sym1, LOp1_C_mul, LOp1_sub]
  have h2 : sym1 hbar (LOp1 hbar F)
      = C (1 / 2 : ℂ) * (crossPL1 hbar (LOp1 hbar F) - crossLP1 hbar (LOp1 hbar F)) := by
    simp only [sym1]
  have e1 : LOp1 hbar (crossPL1 hbar F) = crossPL1 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossPL1 hbar F
  have e2 : LOp1 hbar (crossLP1 hbar F) = crossLP1 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossLP1 hbar F
  rw [h1, h2, e1, e2]
  abel

/-- [L₁, sym₂] = iħ sym₀. -/
theorem comm_LOp1_sym2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp1 hbar (sym2 hbar F) - sym2 hbar (LOp1 hbar F)
      = C (Complex.I * hbar) * sym0 hbar F := by
  have h1 : LOp1 hbar (sym2 hbar F)
      = C (1 / 2 : ℂ) * (LOp1 hbar (crossPL2 hbar F) - LOp1 hbar (crossLP2 hbar F)) := by
    simp only [sym2, LOp1_C_mul, LOp1_sub]
  have h2 : sym2 hbar (LOp1 hbar F)
      = C (1 / 2 : ℂ) * (crossPL2 hbar (LOp1 hbar F) - crossLP2 hbar (LOp1 hbar F)) := by
    simp only [sym2]
  have e1 : LOp1 hbar (crossPL2 hbar F)
      = C (Complex.I * hbar) * crossPL0 hbar F + crossPL2 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossPL2 hbar F
  have e2 : LOp1 hbar (crossLP2 hbar F)
      = C (Complex.I * hbar) * crossLP0 hbar F + crossLP2 hbar (LOp1 hbar F) := by
    linear_combination comm_LOp1_crossLP2 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym0]
  ring

/-- [L₂, sym₀] = iħ sym₁. -/
theorem comm_LOp2_sym0 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (sym0 hbar F) - sym0 hbar (LOp2 hbar F)
      = C (Complex.I * hbar) * sym1 hbar F := by
  have h1 : LOp2 hbar (sym0 hbar F)
      = C (1 / 2 : ℂ) * (LOp2 hbar (crossPL0 hbar F) - LOp2 hbar (crossLP0 hbar F)) := by
    simp only [sym0, LOp2_C_mul, LOp2_sub]
  have h2 : sym0 hbar (LOp2 hbar F)
      = C (1 / 2 : ℂ) * (crossPL0 hbar (LOp2 hbar F) - crossLP0 hbar (LOp2 hbar F)) := by
    simp only [sym0]
  have e1 : LOp2 hbar (crossPL0 hbar F)
      = C (Complex.I * hbar) * crossPL1 hbar F + crossPL0 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossPL0 hbar F
  have e2 : LOp2 hbar (crossLP0 hbar F)
      = C (Complex.I * hbar) * crossLP1 hbar F + crossLP0 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossLP0 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym1]
  ring

/-- [L₂, sym₁] = -iħ sym₀. -/
theorem comm_LOp2_sym1 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (sym1 hbar F) - sym1 hbar (LOp2 hbar F)
      = -(C (Complex.I * hbar) * sym0 hbar F) := by
  have h1 : LOp2 hbar (sym1 hbar F)
      = C (1 / 2 : ℂ) * (LOp2 hbar (crossPL1 hbar F) - LOp2 hbar (crossLP1 hbar F)) := by
    simp only [sym1, LOp2_C_mul, LOp2_sub]
  have h2 : sym1 hbar (LOp2 hbar F)
      = C (1 / 2 : ℂ) * (crossPL1 hbar (LOp2 hbar F) - crossLP1 hbar (LOp2 hbar F)) := by
    simp only [sym1]
  have e1 : LOp2 hbar (crossPL1 hbar F)
      = -(C (Complex.I * hbar) * crossPL0 hbar F) + crossPL1 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossPL1 hbar F
  have e2 : LOp2 hbar (crossLP1 hbar F)
      = -(C (Complex.I * hbar) * crossLP0 hbar F) + crossLP1 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossLP1 hbar F
  rw [h1, h2, e1, e2]
  simp only [sym0]
  ring

/-- [L₂, sym₂] = 0. -/
theorem comm_LOp2_sym2 (hbar : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    LOp2 hbar (sym2 hbar F) - sym2 hbar (LOp2 hbar F) = 0 := by
  have h1 : LOp2 hbar (sym2 hbar F)
      = C (1 / 2 : ℂ) * (LOp2 hbar (crossPL2 hbar F) - LOp2 hbar (crossLP2 hbar F)) := by
    simp only [sym2, LOp2_C_mul, LOp2_sub]
  have h2 : sym2 hbar (LOp2 hbar F)
      = C (1 / 2 : ℂ) * (crossPL2 hbar (LOp2 hbar F) - crossLP2 hbar (LOp2 hbar F)) := by
    simp only [sym2]
  have e1 : LOp2 hbar (crossPL2 hbar F) = crossPL2 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossPL2 hbar F
  have e2 : LOp2 hbar (crossLP2 hbar F) = crossLP2 hbar (LOp2 hbar F) := by
    linear_combination comm_LOp2_crossLP2 hbar F
  rw [h1, h2, e1, e2]
  abel

end CFT.Q3
