/-
  16 = (4, 2, 1) ⊕ (4̄, 1, 2)：スピノル表現の具体的な分解

  カイラリティ +1 の 16 次元（`Spinor16.sixteen`）を、状態の番号付け `code` と符号 `qp` で
    ℂ^(Fin 4 × Fin 2 ⊕ Fin 4 × Fin 2) = (ℂ⁴ ⊗ ℂ²) ⊕ (ℂ⁴ ⊗ ℂ²)
  と同一視し（`sixteenEquiv`）、楕円体の対称性の Lie 環の元 X = diag(P, M)
  （P ∈ so(4)、M ∈ so(6)）の作用 σ(X) が
    左の因子：f6(M) ⊗ 1 + 1 ⊗ fL(P)、右の因子：conj(f6(M)) ⊗ 1 + 1 ⊗ fR(P)
  に一致することを示す（`intertwine`）。f6 : so(6) ≅ su(4)、(fL, fR) : so(4) ≅ su(2)_L ⊕ su(2)_R は
  PatiSalamLieEquiv の同型で、conj(A) = −Aᵀ（A ∈ su(4)）は 4 の双対表現 4̄ である。
-/
import CFT.Unification.EllipsoidSymmetryAlgebra
import CFT.Unification.SpinorSixteen

namespace CFT.SpinorPatiSalam -- VII.8：SO(10) → Pati–Salam と一世代の電荷

open Matrix CFT CFT.BlockOrthogonal CFT.PatiSalamLie CFT.SpinLie CFT.Spinor16
open CFT.EllipsoidSymmetry (patiSalam)

/-- (4, 2, 1) ⊕ (4̄, 1, 2) の添字。左は (色 0–2 とレプトン 3, SU(2)_L の添字)、
右は (反色 0–2 と反レプトン 3, SU(2)_R の添字) -/
abbrev C : Type := (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2)

/-- 添字に対応するスピノルの状態 -/
def code : C → S
  | Sum.inl (0, 0) => (false, true, true, false, false)
  | Sum.inl (0, 1) => (false, true, true, true, true)
  | Sum.inl (1, 0) => (true, false, true, false, false)
  | Sum.inl (1, 1) => (true, false, true, true, true)
  | Sum.inl (2, 0) => (true, true, false, false, false)
  | Sum.inl (2, 1) => (true, true, false, true, true)
  | Sum.inl (3, 0) => (false, false, false, false, false)
  | Sum.inl (3, 1) => (false, false, false, true, true)
  | Sum.inr (0, 0) => (true, false, false, false, true)
  | Sum.inr (0, 1) => (true, false, false, true, false)
  | Sum.inr (1, 0) => (false, true, false, false, true)
  | Sum.inr (1, 1) => (false, true, false, true, false)
  | Sum.inr (2, 0) => (false, false, true, false, true)
  | Sum.inr (2, 1) => (false, false, true, true, false)
  | Sum.inr (3, 0) => (true, true, true, false, true)
  | Sum.inr (3, 1) => (true, true, true, true, false)

/-- 状態から添字への逆の対応（偶の状態で正しい） -/
def dec : S → C
  | (false, true, true, false, false) => Sum.inl (0, 0)
  | (false, true, true, true, true) => Sum.inl (0, 1)
  | (true, false, true, false, false) => Sum.inl (1, 0)
  | (true, false, true, true, true) => Sum.inl (1, 1)
  | (true, true, false, false, false) => Sum.inl (2, 0)
  | (true, true, false, true, true) => Sum.inl (2, 1)
  | (false, false, false, false, false) => Sum.inl (3, 0)
  | (false, false, false, true, true) => Sum.inl (3, 1)
  | (true, false, false, false, true) => Sum.inr (0, 0)
  | (true, false, false, true, false) => Sum.inr (0, 1)
  | (false, true, false, false, true) => Sum.inr (1, 0)
  | (false, true, false, true, false) => Sum.inr (1, 1)
  | (false, false, true, false, true) => Sum.inr (2, 0)
  | (false, false, true, true, false) => Sum.inr (2, 1)
  | (true, true, true, false, true) => Sum.inr (3, 0)
  | (true, true, true, true, false) => Sum.inr (3, 1)
  | _ => Sum.inl (0, 0)

/-- 4̄ の側の基底の符号（位相の番号 0 または 2） -/
def qp : C → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (0, _) => 0
  | Sum.inr (1, _) => 2
  | Sum.inr (2, _) => 0
  | Sum.inr (3, _) => 2

theorem code_l00 : code (Sum.inl (0, 0)) = (false, true, true, false, false) := rfl
theorem qp_l00 : qp (Sum.inl (0, 0)) = 0 := rfl
theorem code_l01 : code (Sum.inl (0, 1)) = (false, true, true, true, true) := rfl
theorem qp_l01 : qp (Sum.inl (0, 1)) = 0 := rfl
theorem code_l10 : code (Sum.inl (1, 0)) = (true, false, true, false, false) := rfl
theorem qp_l10 : qp (Sum.inl (1, 0)) = 0 := rfl
theorem code_l11 : code (Sum.inl (1, 1)) = (true, false, true, true, true) := rfl
theorem qp_l11 : qp (Sum.inl (1, 1)) = 0 := rfl
theorem code_l20 : code (Sum.inl (2, 0)) = (true, true, false, false, false) := rfl
theorem qp_l20 : qp (Sum.inl (2, 0)) = 0 := rfl
theorem code_l21 : code (Sum.inl (2, 1)) = (true, true, false, true, true) := rfl
theorem qp_l21 : qp (Sum.inl (2, 1)) = 0 := rfl
theorem code_l30 : code (Sum.inl (3, 0)) = (false, false, false, false, false) := rfl
theorem qp_l30 : qp (Sum.inl (3, 0)) = 0 := rfl
theorem code_l31 : code (Sum.inl (3, 1)) = (false, false, false, true, true) := rfl
theorem qp_l31 : qp (Sum.inl (3, 1)) = 0 := rfl
theorem code_r00 : code (Sum.inr (0, 0)) = (true, false, false, false, true) := rfl
theorem qp_r00 : qp (Sum.inr (0, 0)) = 0 := rfl
theorem code_r01 : code (Sum.inr (0, 1)) = (true, false, false, true, false) := rfl
theorem qp_r01 : qp (Sum.inr (0, 1)) = 0 := rfl
theorem code_r10 : code (Sum.inr (1, 0)) = (false, true, false, false, true) := rfl
theorem qp_r10 : qp (Sum.inr (1, 0)) = 2 := rfl
theorem code_r11 : code (Sum.inr (1, 1)) = (false, true, false, true, false) := rfl
theorem qp_r11 : qp (Sum.inr (1, 1)) = 2 := rfl
theorem code_r20 : code (Sum.inr (2, 0)) = (false, false, true, false, true) := rfl
theorem qp_r20 : qp (Sum.inr (2, 0)) = 0 := rfl
theorem code_r21 : code (Sum.inr (2, 1)) = (false, false, true, true, false) := rfl
theorem qp_r21 : qp (Sum.inr (2, 1)) = 0 := rfl
theorem code_r30 : code (Sum.inr (3, 0)) = (true, true, true, false, true) := rfl
theorem qp_r30 : qp (Sum.inr (3, 0)) = 2 := rfl
theorem code_r31 : code (Sum.inr (3, 1)) = (true, true, true, true, false) := rfl
theorem qp_r31 : qp (Sum.inr (3, 1)) = 2 := rfl

theorem dec_code : ∀ c : C, dec (code c) = c := by decide +kernel

theorem odd_code : ∀ c : C, odd (code c) = false := by decide +kernel

theorem code_dec : ∀ a b c d e : Bool, odd (a, b, c, d, e) = false →
    code (dec (a, b, c, d, e)) = (a, b, c, d, e) := by decide +kernel

theorem qp_sq : ∀ c : C, qp c + qp c = 0 := by decide +kernel

theorem ph_qp_sq (c : C) : ph (qp c) * ph (qp c) = 1 := by rw [← ph_add, qp_sq, ph_0]

/-- 座標の取り替え ψ ↦ (c ↦ ± ψ(code c)) -/
noncomputable def W : (S → ℂ) →ₗ[ℂ] (C → ℂ) where
  toFun ψ := fun c => ph (qp c) * ψ (code c)
  map_add' ψ χ := by funext c; simp only [Pi.add_apply, mul_add]
  map_smul' t ψ := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem W_apply (ψ : S → ℂ) (c : C) : W ψ c = ph (qp c) * ψ (code c) := rfl

/-- 16 ≃ (ℂ⁴ ⊗ ℂ²) ⊕ (ℂ⁴ ⊗ ℂ²)（ℂ 上の線形同型） -/
noncomputable def sixteenEquiv : sixteen ≃ₗ[ℂ] (C → ℂ) where
  toFun ψ := W ψ.1
  map_add' ψ χ := W.map_add ψ.1 χ.1
  map_smul' t ψ := W.map_smul t ψ.1
  invFun Ψ := ⟨fun s => if odd s = true then 0 else ph (qp (dec s)) * Ψ (dec s), by
    rw [mem_sixteen]
    intro s hs
    exact if_pos hs⟩
  left_inv ψ := by
    apply Subtype.ext
    funext s
    show (if odd s = true then 0 else ph (qp (dec s)) * (ph (qp (dec s)) * ψ.1 (code (dec s))))
      = ψ.1 s
    by_cases hs : odd s = true
    · rw [if_pos hs, (mem_sixteen ψ.1).1 ψ.2 s hs]
    · rw [if_neg hs, ← mul_assoc, ph_qp_sq, one_mul]
      obtain ⟨a, b, c, d, e⟩ := s
      rw [code_dec a b c d e (by simpa using hs)]
  right_inv Ψ := by
    funext c
    show ph (qp c) * (if odd (code c) = true then 0
      else ph (qp (dec (code c))) * Ψ (dec (code c))) = Ψ c
    rw [if_neg (by rw [odd_code]; decide), dec_code, ← mul_assoc, ph_qp_sq, one_mul]

theorem sixteenEquiv_apply (ψ : sixteen) : sixteenEquiv ψ = W ψ.1 := rfl

/-- カイラリティ +1 の空間は 16 次元。 -/
theorem finrank_sixteen : Module.finrank ℂ sixteen = 16 := by
  rw [sixteenEquiv.finrank_eq, Module.finrank_pi]
  first
    | rfl
    | decide
    | simp

/-- (4, 2, 1) ⊕ (4̄, 1, 2) の上の su(4) ⊕ su(2)_L ⊕ su(2)_R の作用 -/
noncomputable def rep (p : Matrix (Fin 4) (Fin 4) ℂ ×
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) (Ψ : C → ℂ) : C → ℂ
  | Sum.inl (a, b) => ∑ a', p.1 a a' * Ψ (Sum.inl (a', b)) + ∑ b', p.2.1 b b' * Ψ (Sum.inl (a, b'))
  | Sum.inr (a, b) => ∑ a', star (p.1 a a') * Ψ (Sum.inr (a', b))
      + ∑ b', p.2.2 b b' * Ψ (Sum.inr (a, b'))

theorem rep_l (p : Matrix (Fin 4) (Fin 4) ℂ ×
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) (Ψ : C → ℂ) (a : Fin 4) (b : Fin 2) :
    rep p Ψ (Sum.inl (a, b))
      = ∑ a', p.1 a a' * Ψ (Sum.inl (a', b)) + ∑ b', p.2.1 b b' * Ψ (Sum.inl (a, b')) := rfl

theorem rep_r (p : Matrix (Fin 4) (Fin 4) ℂ ×
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) (Ψ : C → ℂ) (a : Fin 4) (b : Fin 2) :
    rep p Ψ (Sum.inr (a, b)) = ∑ a', star (p.1 a a') * Ψ (Sum.inr (a', b))
      + ∑ b', p.2.2 b b' * Ψ (Sum.inr (a, b')) := rfl

/-- su(4) の元では複素共役は −Aᵀ（双対表現 4̄）。 -/
theorem conj_eq_dual {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ su n) (a b : Fin n) :
    star (A a b) = (-Aᵀ) a b := congrFun (congrFun hA.1 b) a

/-! ### 反対称な和 -/

theorem skew_sum4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) (Q : Fin 4 → Fin 4 → ℂ)
    (hQ : ∀ i j, i ≠ j → Q j i = -Q i j) :
    ∑ i, ∑ j, (M i j : ℂ) * Q i j = 2 * ((M 0 1 : ℂ) * Q 0 1 + (M 0 2 : ℂ) * Q 0 2 + (M 0 3 : ℂ) * Q 0 3 + (M 1 2 : ℂ) * Q 1 2 + (M 1 3 : ℂ) * Q 1 3 + (M 2 3 : ℂ) * Q 2 3) := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have q10 : Q 1 0 = -Q 0 1 := hQ 0 1 (by decide)
  have q20 : Q 2 0 = -Q 0 2 := hQ 0 2 (by decide)
  have q30 : Q 3 0 = -Q 0 3 := hQ 0 3 (by decide)
  have q21 : Q 2 1 = -Q 1 2 := hQ 1 2 (by decide)
  have q31 : Q 3 1 = -Q 1 3 := hQ 1 3 (by decide)
  have q32 : Q 3 2 = -Q 2 3 := hQ 2 3 (by decide)
  simp only [Fin.sum_univ_four, m00, m10, m20, m30, m11, m21, m31, m22, m32, m33,
    q10, q20, q30, q21, q31, q32, Complex.ofReal_neg, Complex.ofReal_zero]
  ring

theorem skew_sum6 {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : Mᵀ = -M) (Q : Fin 6 → Fin 6 → ℂ)
    (hQ : ∀ i j, i ≠ j → Q j i = -Q i j) :
    ∑ i, ∑ j, (M i j : ℂ) * Q i j = 2 * ((M 0 1 : ℂ) * Q 0 1 + (M 0 2 : ℂ) * Q 0 2 + (M 0 3 : ℂ) * Q 0 3 + (M 0 4 : ℂ) * Q 0 4 + (M 0 5 : ℂ) * Q 0 5 + (M 1 2 : ℂ) * Q 1 2 + (M 1 3 : ℂ) * Q 1 3 + (M 1 4 : ℂ) * Q 1 4 + (M 1 5 : ℂ) * Q 1 5 + (M 2 3 : ℂ) * Q 2 3 + (M 2 4 : ℂ) * Q 2 4 + (M 2 5 : ℂ) * Q 2 5 + (M 3 4 : ℂ) * Q 3 4 + (M 3 5 : ℂ) * Q 3 5 + (M 4 5 : ℂ) * Q 4 5) := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m40 : M 4 0 = -M 0 4 := SpinLie.skew_apply hM 0 4
  have m50 : M 5 0 = -M 0 5 := SpinLie.skew_apply hM 0 5
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m41 : M 4 1 = -M 1 4 := SpinLie.skew_apply hM 1 4
  have m51 : M 5 1 = -M 1 5 := SpinLie.skew_apply hM 1 5
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m42 : M 4 2 = -M 2 4 := SpinLie.skew_apply hM 2 4
  have m52 : M 5 2 = -M 2 5 := SpinLie.skew_apply hM 2 5
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have m43 : M 4 3 = -M 3 4 := SpinLie.skew_apply hM 3 4
  have m53 : M 5 3 = -M 3 5 := SpinLie.skew_apply hM 3 5
  have m44 : M 4 4 = 0 := skew_diag hM 4
  have m54 : M 5 4 = -M 4 5 := SpinLie.skew_apply hM 4 5
  have m55 : M 5 5 = 0 := skew_diag hM 5
  have q10 : Q 1 0 = -Q 0 1 := hQ 0 1 (by decide)
  have q20 : Q 2 0 = -Q 0 2 := hQ 0 2 (by decide)
  have q30 : Q 3 0 = -Q 0 3 := hQ 0 3 (by decide)
  have q40 : Q 4 0 = -Q 0 4 := hQ 0 4 (by decide)
  have q50 : Q 5 0 = -Q 0 5 := hQ 0 5 (by decide)
  have q21 : Q 2 1 = -Q 1 2 := hQ 1 2 (by decide)
  have q31 : Q 3 1 = -Q 1 3 := hQ 1 3 (by decide)
  have q41 : Q 4 1 = -Q 1 4 := hQ 1 4 (by decide)
  have q51 : Q 5 1 = -Q 1 5 := hQ 1 5 (by decide)
  have q32 : Q 3 2 = -Q 2 3 := hQ 2 3 (by decide)
  have q42 : Q 4 2 = -Q 2 4 := hQ 2 4 (by decide)
  have q52 : Q 5 2 = -Q 2 5 := hQ 2 5 (by decide)
  have q43 : Q 4 3 = -Q 3 4 := hQ 3 4 (by decide)
  have q53 : Q 5 3 = -Q 3 5 := hQ 3 5 (by decide)
  have q54 : Q 5 4 = -Q 4 5 := hQ 4 5 (by decide)
  simp only [Fin.sum_univ_six, m00, m10, m20, m30, m40, m50, m11, m21, m31, m41, m51, m22, m32, m42, m52, m33, m43, m53, m44, m54, m55,
    q10, q20, q30, q40, q50, q21, q31, q41, q51, q32, q42, q52, q43, q53, q54, Complex.ofReal_neg, Complex.ofReal_zero]
  ring

theorem GG_anti {i j : V} (h : i ≠ j) (ψ : S → ℂ) (s : S) :
    (G j * G i) ψ s = -(G i * G j) ψ s := by
  have h1 := congrFun (LinearMap.congr_fun (isClifford_G i j) ψ) s
  rw [if_neg h] at h1
  have h2 : (G i * G j) ψ s + (G j * G i) ψ s = 0 := h1
  linear_combination h2

/-- 積 G_i G_j の値（R⁴ の側） -/
noncomputable def Q4 (ψ : S → ℂ) (s : S) (i j : Fin 4) : ℂ :=
  ph (gp4 i s + gp4 j (gf4 i s)) * ψ (gf4 j (gf4 i s))

/-- 積 G_i G_j の値（R⁶ の側） -/
noncomputable def Q6 (ψ : S → ℂ) (s : S) (i j : Fin 6) : ℂ :=
  ph (gp6 i s + gp6 j (gf6 i s)) * ψ (gf6 j (gf6 i s))

theorem spin_block {P : Matrix (Fin 4) (Fin 4) ℝ} {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hP : Pᵀ = -P) (hM : Mᵀ = -M) (ψ : S → ℂ) (s : S) :
    spinLin G (blockDiag P M) ψ s = (1 / 2 : ℂ) * (((P 0 1 : ℂ) * Q4 ψ s 0 1 + (P 0 2 : ℂ) * Q4 ψ s 0 2 + (P 0 3 : ℂ) * Q4 ψ s 0 3 + (P 1 2 : ℂ) * Q4 ψ s 1 2 + (P 1 3 : ℂ) * Q4 ψ s 1 3 + (P 2 3 : ℂ) * Q4 ψ s 2 3)
      + ((M 0 1 : ℂ) * Q6 ψ s 0 1 + (M 0 2 : ℂ) * Q6 ψ s 0 2 + (M 0 3 : ℂ) * Q6 ψ s 0 3 + (M 0 4 : ℂ) * Q6 ψ s 0 4 + (M 0 5 : ℂ) * Q6 ψ s 0 5 + (M 1 2 : ℂ) * Q6 ψ s 1 2 + (M 1 3 : ℂ) * Q6 ψ s 1 3 + (M 1 4 : ℂ) * Q6 ψ s 1 4 + (M 1 5 : ℂ) * Q6 ψ s 1 5 + (M 2 3 : ℂ) * Q6 ψ s 2 3 + (M 2 4 : ℂ) * Q6 ψ s 2 4 + (M 2 5 : ℂ) * Q6 ψ s 2 5 + (M 3 4 : ℂ) * Q6 ψ s 3 4 + (M 3 5 : ℂ) * Q6 ψ s 3 5 + (M 4 5 : ℂ) * Q6 ψ s 4 5)) := by
  have e4 : ∀ i j, (G (Sum.inl i) * G (Sum.inl j)) ψ s = Q4 ψ s i j := fun i j => GG_apply _ _ ψ s
  have e6 : ∀ i j, (G (Sum.inr i) * G (Sum.inr j)) ψ s = Q6 ψ s i j := fun i j => GG_apply _ _ ψ s
  have a4 : ∀ i j, i ≠ j → Q4 ψ s j i = -Q4 ψ s i j := fun i j h => by
    rw [← e4, ← e4]
    exact GG_anti (fun h' => h (Sum.inl.inj h')) ψ s
  have a6 : ∀ i j, i ≠ j → Q6 ψ s j i = -Q6 ψ s i j := fun i j h => by
    rw [← e6, ← e6]
    exact GG_anti (fun h' => h (Sum.inr.inj h')) ψ s
  have b11 : ∀ i j, blockDiag P M (Sum.inl i) (Sum.inl j) = P i j := fun _ _ => rfl
  have b12 : ∀ i j, blockDiag P M (Sum.inl i) (Sum.inr j) = 0 := fun _ _ => rfl
  have b21 : ∀ i j, blockDiag P M (Sum.inr i) (Sum.inl j) = 0 := fun _ _ => rfl
  have b22 : ∀ i j, blockDiag P M (Sum.inr i) (Sum.inr j) = M i j := fun _ _ => rfl
  rw [spin_apply]
  simp only [Fintype.sum_sum_type, b11, b12, b21, b22, e4, e6, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [skew_sum4 hP _ a4, skew_sum6 hM _ a6]
  ring

/-! ### 位相と反転の値 -/

theorem sb_t : sb true = 2 := rfl
theorem sb_f : sb false = 0 := rfl
theorem yb_t : yb true = 1 := rfl
theorem yb_f : yb false = 3 := rfl
theorem gp6_0 (a b c d e : Bool) : gp6 0 (a, b, c, d, e) = 0 := rfl
theorem gf6_0 (a b c d e : Bool) : gf6 0 (a, b, c, d, e) = (!a, b, c, d, e) := rfl
theorem gp6_1 (a b c d e : Bool) : gp6 1 (a, b, c, d, e) = yb a := rfl
theorem gf6_1 (a b c d e : Bool) : gf6 1 (a, b, c, d, e) = (!a, b, c, d, e) := rfl
theorem gp6_2 (a b c d e : Bool) : gp6 2 (a, b, c, d, e) = sb a := rfl
theorem gf6_2 (a b c d e : Bool) : gf6 2 (a, b, c, d, e) = (a, !b, c, d, e) := rfl
theorem gp6_3 (a b c d e : Bool) : gp6 3 (a, b, c, d, e) = sb a + yb b := rfl
theorem gf6_3 (a b c d e : Bool) : gf6 3 (a, b, c, d, e) = (a, !b, c, d, e) := rfl
theorem gp6_4 (a b c d e : Bool) : gp6 4 (a, b, c, d, e) = sb a + sb b := rfl
theorem gf6_4 (a b c d e : Bool) : gf6 4 (a, b, c, d, e) = (a, b, !c, d, e) := rfl
theorem gp6_5 (a b c d e : Bool) : gp6 5 (a, b, c, d, e) = sb a + sb b + yb c := rfl
theorem gf6_5 (a b c d e : Bool) : gf6 5 (a, b, c, d, e) = (a, b, !c, d, e) := rfl
theorem gp4_0 (a b c d e : Bool) : gp4 0 (a, b, c, d, e) = sb a + sb b + sb c := rfl
theorem gf4_0 (a b c d e : Bool) : gf4 0 (a, b, c, d, e) = (a, b, c, !d, e) := rfl
theorem gp4_1 (a b c d e : Bool) : gp4 1 (a, b, c, d, e) = sb a + sb b + sb c + yb d := rfl
theorem gf4_1 (a b c d e : Bool) : gf4 1 (a, b, c, d, e) = (a, b, c, !d, e) := rfl
theorem gp4_2 (a b c d e : Bool) : gp4 2 (a, b, c, d, e) = sb a + sb b + sb c + sb d := rfl
theorem gf4_2 (a b c d e : Bool) : gf4 2 (a, b, c, d, e) = (a, b, c, d, !e) := rfl
theorem gp4_3 (a b c d e : Bool) : gp4 3 (a, b, c, d, e) = sb a + sb b + sb c + sb d + yb e := rfl
theorem gf4_3 (a b c d e : Bool) : gf4 3 (a, b, c, d, e) = (a, b, c, d, !e) := rfl

theorem cmat_val {n : ℕ} (r i : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    cmat r i a b = (r a b : ℂ) + (i a b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cmat]

theorem cmat_star {n : ℕ} (r i : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    star (cmat r i a b) = (r a b : ℂ) - (i a b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cmat]

set_option maxHeartbeats 8000000 in
/-- 分解の定理：W(σ(diag(P, M)) ψ) = rep(f6 M, fL P, fR P)(W ψ)。 -/
theorem intertwine {P : Matrix (Fin 4) (Fin 4) ℝ} {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hP : Pᵀ = -P) (hM : Mᵀ = -M) (ψ : S → ℂ) :
    W (spinLin G (blockDiag P M) ψ) = rep (f6 M, (fL P, fR P)) (W ψ) := by
  funext c
  rcases c with ⟨a, b⟩ | ⟨a, b⟩
  · rw [rep_l, W_apply, spin_block hP hM]
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      (simp only [Fin.sum_univ_four, Fin.sum_univ_two, W_apply, Q4, Q6, f6, fL, fR, cmat_val,
        qp_l00, qp_l01, qp_l10, qp_l11, qp_l20, qp_l21, qp_l30, qp_l31,
        code_l00, code_l01, code_l10, code_l11, code_l20, code_l21, code_l30, code_l31,
        gp6_0, gf6_0, gp6_1, gf6_1, gp6_2, gf6_2, gp6_3, gf6_3, gp6_4, gf6_4, gp6_5, gf6_5, gp4_0, gf4_0, gp4_1, gf4_1, gp4_2, gf4_2, gp4_3, gf4_3,
        r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
        i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
        rL_00, rL_01, rL_10, rL_11, iL_00, iL_01, iL_10, iL_11,
        sb_t, sb_f, yb_t, yb_f, Bool.not_true, Bool.not_false, Fin.isValue, Fin.reduceAdd,
        ph_0, ph_1, ph_2, ph_3]
       push_cast
       ring)
  · rw [rep_r, W_apply, spin_block hP hM]
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      (simp only [Fin.sum_univ_four, Fin.sum_univ_two, W_apply, Q4, Q6, f6, fL, fR, cmat_val,
        Complex.star_def, _root_.map_add, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I,
        qp_r00, qp_r01, qp_r10, qp_r11, qp_r20, qp_r21, qp_r30, qp_r31,
        code_r00, code_r01, code_r10, code_r11, code_r20, code_r21, code_r30, code_r31,
        gp6_0, gf6_0, gp6_1, gf6_1, gp6_2, gf6_2, gp6_3, gf6_3, gp6_4, gf6_4, gp6_5, gf6_5, gp4_0, gf4_0, gp4_1, gf4_1, gp4_2, gf4_2, gp4_3, gf4_3,
        r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
        i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
        rR_00, rR_01, rR_10, rR_11, iR_00, iR_01, iR_10, iR_11,
        sb_t, sb_f, yb_t, yb_f, Bool.not_true, Bool.not_false, Fin.isValue, Fin.reduceAdd,
        ph_0, ph_1, ph_2, ph_3]
       push_cast
       ring)

end CFT.SpinorPatiSalam
