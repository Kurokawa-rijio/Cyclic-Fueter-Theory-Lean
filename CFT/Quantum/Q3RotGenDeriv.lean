/-
Q3:水素原子 ― 第26段(回転生成子の微分公式と関数模型での [L, p])

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体 A' = sym - mk r̂ の
ベクトル性と ħ → 0 での古典 LRL への対応」のうち、対称化部分 sym_i の多項式
模型(第19・24段)から関数模型(第23段)への移し替えの第2段。

* pderivSliceC_radRotGenC:∂_j(J_a f) = J_a(∂_j f) - (e_a × ∇f)_j
  (第25段で sympy により符号を確認済み:-(e_a × ∇f)_j が正しい。
  証明は座標×偏微分の積の微分公式 + スライス版 Clairaut)。
* pderivSliceC_LGenC:∂_j(L_a f) = L_a(∂_j f) + iħ (e_a × ∇f)_j。
* pOpC と comm_LGenC_pOpC:関数模型での [L_a, p_j] f
  = -iħ (e_a × p f)_j、すなわち [L_a, p_j] = iħ ε_ajk p_k
  (第24段の多項式模型の結果の関数模型版)。

sympy による照合(2026-11-28):3 例の C² 関数について微分公式と交換子を
記号的に確認(/tmp/q3_26_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 関数模型での [L_i, L_j]。
(ii) [L_i, sym_j] と [L_i, A'_j] の組立て。
(iii) ħ → 0 での古典 LRL への対応。作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3SliceClairaut

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### 座標×偏微分の積の微分公式 -/

/-- 座標のスライス微分(ℂ値版):∂_j(x_l) = δ_jl. -/
theorem hasDerivAt_coord_sliceC (x : Fin 3 → ℝ) (j l : Fin 3) :
    HasDerivAt (fun t => ((Function.update x j t l : ℝ) : ℂ))
      ((Pi.single j (1 : ℂ) : Fin 3 → ℂ) l) (x j) := by
  by_cases hlj : l = j
  · subst hlj
    have hfun : (fun t => ((Function.update x l t l : ℝ) : ℂ)) = fun t => ((t : ℝ) : ℂ) := by
      funext t
      simp [Function.update_self]
    rw [hfun]
    simpa [Pi.single_eq_same] using (hasDerivAt_id (x l)).ofReal_comp
  · have hfun : (fun t => ((Function.update x j t l : ℝ) : ℂ))
        = fun _ => ((x l : ℝ) : ℂ) := by
      funext t
      rw [Function.update_of_ne hlj]
    rw [hfun]
    simpa [Pi.single_eq_of_ne hlj] using hasDerivAt_const (x j) ((x l : ℝ) : ℂ)

/-- 偏微分のスライス微分は混合偏微分(Clairaut を適用した形). -/
theorem hasDerivAt_pderivSliceC_slice' (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (j m : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun t => pderivSliceC f m (Function.update x j t))
      (pderivSliceC (fun y => pderivSliceC f j y) m x) (x j) := by
  have h := hasDerivAt_pderivSliceC_slice f x j m hF
  rwa [clairaut_pderivSliceC f x j m hF] at h

/-- 座標×偏微分の積のスライス微分:∂_j(x_l ∂_m f)
= δ_jl ∂_m f + x_l ∂_m∂_j f. -/
theorem hasDerivAt_coord_mul_pderivSliceC (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (j l m : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun t => ((Function.update x j t l : ℝ) : ℂ)
        * pderivSliceC f m (Function.update x j t))
      ((Pi.single j (1 : ℂ) : Fin 3 → ℂ) l * pderivSliceC f m x
        + (x l : ℂ) * pderivSliceC (fun y => pderivSliceC f j y) m x) (x j) := by
  have h := (hasDerivAt_coord_sliceC x j l).mul
    (hasDerivAt_pderivSliceC_slice' f x j m hF)
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  rw [hupd] at h
  exact h

/-! ### 回転生成子の微分公式 -/

/-- 回転生成子の微分公式(HasDerivAt 版):
∂_j(J_a f) = J_a(∂_j f) - (e_a × ∇f)_j. -/
theorem hasDerivAt_radRotGenC_slice (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun t => radRotGenC a f (Function.update x j t))
      (radRotGenC a (fun y => pderivSliceC f j y) x
        - cross3C (Pi.single a (1 : ℂ)) (fun k => pderivSliceC f k x) j) (x j) := by
  have hprod : ∀ l m, HasDerivAt
      (fun t => ((Function.update x j t l : ℝ) : ℂ)
        * pderivSliceC f m (Function.update x j t))
      ((Pi.single j (1 : ℂ) : Fin 3 → ℂ) l * pderivSliceC f m x
        + (x l : ℂ) * pderivSliceC (fun y => pderivSliceC f j y) m x) (x j) :=
    fun l m => hasDerivAt_coord_mul_pderivSliceC f x j l m hF
  fin_cases a <;> fin_cases j <;>
    simp only [radRotGenC, cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    refine ((hprod _ _).sub (hprod _ _)).congr_deriv ?_ <;>
    simp <;>
    ring

/-- 回転生成子の微分公式:∂_j(J_a f) = J_a(∂_j f) - (e_a × ∇f)_j. -/
theorem pderivSliceC_radRotGenC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    pderivSliceC (fun y => radRotGenC a f y) j x
      = radRotGenC a (fun y => pderivSliceC f j y) x
        - cross3C (Pi.single a (1 : ℂ)) (fun k => pderivSliceC f k x) j := by
  rw [pderivSliceC]
  exact (hasDerivAt_radRotGenC_slice f x a j hF).deriv

/-- 角運動量の微分公式:∂_j(L_a f) = L_a(∂_j f) + iħ (e_a × ∇f)_j. -/
theorem pderivSliceC_LGenC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pderivSliceC (fun y => LGenC hbar a f y) j x
      = LGenC hbar a (fun y => pderivSliceC f j y) x
        + Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun k => pderivSliceC f k x) j := by
  have hdiff : DifferentiableAt ℝ (fun t => radRotGenC a f (Function.update x j t)) (x j) :=
    (hasDerivAt_radRotGenC_slice f x a j hF).differentiableAt
  have h1 : pderivSliceC (fun y => LGenC hbar a f y) j x
      = -Complex.I * hbar * pderivSliceC (fun y => radRotGenC a f y) j x := by
    rw [pderivSliceC, pderivSliceC]
    have hfun : (fun t => LGenC hbar a f (Function.update x j t))
        = fun t => (-Complex.I * hbar) * radRotGenC a f (Function.update x j t) := by
      funext t
      rfl
    rw [hfun, deriv_const_mul _ hdiff]
  rw [h1, pderivSliceC_radRotGenC f x a j hF]
  simp only [LGenC]
  ring

/-! ### 関数模型での [L, p] -/

/-- 運動量作用素 p_j = -iħ ∂_j (関数模型). -/
noncomputable def pOpC (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  -Complex.I * hbar * pderivSliceC f j x

/-- 回転生成子は定数倍と可換. -/
theorem radRotGenC_const_mul (c : ℂ) (a : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    radRotGenC a (fun y => c * f y) x = c * radRotGenC a f x := by
  have hg : ∀ k, DifferentiableAt ℝ (fun t => (fun _ => c) (Function.update x k t)) (x k) :=
    fun k => differentiableAt_const c
  have h := radRotGenC_mul a hf hg (f := f) (g := fun _ => c)
  have h0 : radRotGenC a (fun _ => c) x = 0 := by
    fin_cases a <;>
      simp [radRotGenC, cross3C, pderivSliceC]
  rw [h0] at h
  simpa using h

/-- 角運動量は定数倍と可換. -/
theorem LGenC_const_mul (c : ℂ) (hbar : ℂ) (a : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    LGenC hbar a (fun y => c * f y) x = c * LGenC hbar a f x := by
  simp only [LGenC, radRotGenC_const_mul c a f x hf]
  ring

/-- 外積は右側の定数倍と可換. -/
theorem cross3C_const_mul_right (u : Fin 3 → ℂ) (v : Fin 3 → ℂ) (c : ℂ) (j : Fin 3) :
    cross3C u (fun k => c * v k) j = c * cross3C u v j := by
  fin_cases j <;>
    simp [cross3C] <;>
    ring

/-- 関数模型での [L_a, p_j] f = -iħ (e_a × p f)_j、
すなわち [L_a, p_j] = iħ ε_ajk p_k (第24段の多項式模型の結果の関数模型版). -/
theorem comm_LGenC_pOpC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    LGenC hbar a (fun y => pOpC hbar j f y) x
        - pOpC hbar j (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun k => pOpC hbar k f x) j := by
  have h1 : LGenC hbar a (fun y => pOpC hbar j f y) x
      = -Complex.I * hbar * LGenC hbar a (fun y => pderivSliceC f j y) x := by
    have hfun : (fun y => pOpC hbar j f y)
        = fun y => (-Complex.I * hbar) * pderivSliceC f j y := by
      funext y
      rfl
    rw [hfun]
    exact LGenC_const_mul _ hbar a _ x
      (fun k => differentiableAt_pderivSliceC_slice f x k j hF)
  have h2 : pOpC hbar j (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * pderivSliceC (fun y => LGenC hbar a f y) j x := rfl
  have h3 : (fun k => pOpC hbar k f x)
      = fun k => (-Complex.I * hbar) * pderivSliceC f k x := by
    funext k
    rfl
  rw [h1, h2, pderivSliceC_LGenC f x a j hbar hF, h3, cross3C_const_mul_right]
  ring

end CFT.Q3
