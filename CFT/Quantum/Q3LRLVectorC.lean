/-
Q3:水素原子 ― 第29段(関数模型での [L, p×L]・[L, sym]・[L, A'] の組立て)

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体 A' = sym - mk r̂ の
ベクトル性と ħ → 0 での古典 LRL への対応」のうち、対称化部分 sym_i の多項式
模型(第19・24段)から関数模型(第23・25・26・27・28段)への移し替えの第5段。

* comm_LGenC_pCrossLC:[L_a, (p×L)_j] f = -iħ (e_a × (p×L) f)_j、
  すなわち [L_a, (p×L)_j] = iħ ε_ajk (p×L)_k (第24段の多項式模型の
  結果の関数模型版)。証明は第28段の Leibniz 分解 [L_a, p_k L_l]
  = [L_a, p_k] L_l + p_k [L_a, L_l] の二つの場合の組立てと、
  ε-恒等式 Σ ε_jkl[(e_a×p)_k L_l + p_k (e_a×L)_l] = (e_a×(p×L))_j
  (sympy で 9 通りすべて照合済み)。p·L = 0 は要らない
  (δ_ja の項が二つの和で打ち消す)。
* comm_LGenC_symC:[L_a, sym_j] f = -iħ (e_a × sym f)_j、
  すなわち [L_a, sym_j] = iħ ε_ajk sym_k (第24段の結果の関数模型版)。
* comm_LGenC_lrlC:[L_a, A'_j] f = -iħ (e_a × A' f)_j、
  すなわち [L_a, A'_j] = iħ ε_ajk A'_k。-mk r̂ 項は第23段の
  [L_a, r̂_b·] = -iħ (e_a × r̂)_b (掛け算作用素)から入る。
  これで量子 LRL 全体 A' のベクトル性が関数模型でも閉じた。

sympy による照合(2026-11-29):一般の 3 次多項式について [L, p×L]・
[L, sym]・[L, A'] の 9 通りすべてと、径方向の核 J_a r̂_b = (e_a × r̂)_b、
ε-恒等式を確認(/tmp/q3_29_sympy.py)。フロートの桁は証明に使わず、
Lean の定理が本体。

残る部分(未形式化、正直に記録):ħ → 0 での古典 LRL への対応。
作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3LSymCommutator

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### pOpC のスライスの微分可能性と外積の線形性 -/

/-- C² なら pOpC のスライスは微分可能. -/
theorem differentiableAt_pOpC_slice (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (k m : Fin 3) (hbar : ℂ) (hCg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (fun t => pOpC hbar k g (Function.update x m t)) (x m) := by
  have h := hasDerivAt_pderivSliceC_slice' g x m k hCg
  have hfun : (fun t => pOpC hbar k g (Function.update x m t))
      = fun t => (-Complex.I * hbar) * pderivSliceC g k (Function.update x m t) := by
    funext t
    rfl
  rw [hfun]
  exact (h.const_mul _).differentiableAt

/-- pOpC は定数係数の外積と可換. -/
theorem pOpC_cross3C_single (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a k l : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pOpC hbar k (fun y => cross3C (Pi.single a (1 : ℂ)) (fun m => LGenC hbar m f y) l) x
      = cross3C (Pi.single a (1 : ℂ))
          (fun m => pOpC hbar k (fun z => LGenC hbar m f z) x) l := by
  have hd : ∀ m, DifferentiableAt ℝ
      (fun t => LGenC hbar m f (Function.update x k t)) (x k) :=
    fun m => differentiableAt_LGenC_slice f x m k hbar hF
  fin_cases a <;> fin_cases l <;>
    simp only [cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    simp <;>
    first
      | exact pOpC_sub hbar k _ _ x (hd _) (hd _)
      | simp [pOpC, pderivSliceC]

/-- 外積は右側の差と可換. -/
theorem cross3C_sub_right (u v w : Fin 3 → ℂ) (j : Fin 3) :
    cross3C u (fun k => v k - w k) j = cross3C u v j - cross3C u w j := by
  fin_cases j <;>
    simp only [cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    simp <;>
    ring

/-- (e_a × r̂)_j の複素化. -/
theorem cross3C_single_ofReal_radUnit (x : Fin 3 → ℝ) (a j : Fin 3) :
    cross3C (Pi.single a (1 : ℂ)) (fun i => ((radUnit x i : ℝ) : ℂ)) j
      = ↑(cross3 (Pi.single a (1 : ℝ)) (fun i => radUnit x i) j) := by
  fin_cases a <;> fin_cases j <;>
    simp [cross3C, cross3]

/-! ### 関数模型での [L, p×L] -/

/-- 関数模型での [L_a, (p×L)_j] f = -iħ (e_a × (p×L) f)_j、
すなわち [L_a, (p×L)_j] = iħ ε_ajk (p×L)_k
(第24段の多項式模型の結果の関数模型版). -/
theorem comm_LGenC_pCrossLC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    LGenC hbar a (fun y => pCrossLC hbar j f y) x
        - pCrossLC hbar j (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun k => pCrossLC hbar k f x) j := by
  have hF2 : ContDiffAt ℝ 2 f x := hF.of_le (by norm_num)
  have hdA : ∀ (m k' l : Fin 3), DifferentiableAt ℝ
      (fun t => pOpC hbar k' (fun z => LGenC hbar l f z) (Function.update x m t)) (x m) :=
    fun m k' l => differentiableAt_pOpC_slice (fun z => LGenC hbar l f z) x k' m hbar
      (contDiffAt_LGenC_of_contDiffAt3 f x l hbar hF)
  have hsplit : ∀ (X1 X2 Y1 Y2 : ℂ),
      (X1 - X2) - (Y1 - Y2) = (X1 - Y1) - (X2 - Y2) :=
    fun _ _ _ _ => by ring
  fin_cases a <;> fin_cases j <;>
    simp only [pCrossLC, pCrossLC0, pCrossLC1, pCrossLC2, cross3C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two] <;>
    simp <;>
    rw [LGenC_sub hbar _ (fun k => hdA k _ _) (fun k => hdA k _ _), hsplit] <;>
    rw [comm_LGenC_pOpC_LGenC f x _ _ _ hbar hF,
      comm_LGenC_pOpC_LGenC f x _ _ _ hbar hF] <;>
    rw [pOpC_cross3C_single f x _ _ _ hbar hF2,
      pOpC_cross3C_single f x _ _ _ hbar hF2] <;>
    simp only [cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    simp <;>
    ring

/-! ### 関数模型での [L, sym] -/

/-- C³ なら (p×L)_j f のスライスは微分可能. -/
theorem differentiableAt_pCrossLC_slice (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j m : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (fun t => pCrossLC hbar j f (Function.update x m t)) (x m) := by
  have hd : ∀ (k' l : Fin 3), DifferentiableAt ℝ
      (fun t => pOpC hbar k' (fun z => LGenC hbar l f z) (Function.update x m t)) (x m) :=
    fun k' l => differentiableAt_pOpC_slice (fun z => LGenC hbar l f z) x k' m hbar
      (contDiffAt_LGenC_of_contDiffAt3 f x l hbar hF)
  fin_cases j <;>
    simp only [pCrossLC, pCrossLC0, pCrossLC1, pCrossLC2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two] <;>
    first
      | exact (hd 1 2).sub (hd 2 1)
      | exact (hd 2 0).sub (hd 0 2)
      | exact (hd 0 1).sub (hd 1 0)

/-- 関数模型での [L_a, sym_j] f = -iħ (e_a × sym f)_j、
すなわち [L_a, sym_j] = iħ ε_ajk sym_k
(第24段の多項式模型の結果の関数模型版). -/
theorem comm_LGenC_symC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    LGenC hbar a (fun y => symC hbar j f y) x
        - symC hbar j (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun k => symC hbar k f x) j := by
  have hF2 : ContDiffAt ℝ 2 f x := hF.of_le (by norm_num)
  have hdP : ∀ k, DifferentiableAt ℝ
      (fun t => pOpC hbar j f (Function.update x k t)) (x k) :=
    fun k => differentiableAt_pOpC_slice f x j k hbar hF2
  have hdP' : ∀ k, DifferentiableAt ℝ
      (fun t => Complex.I * hbar * pOpC hbar j f (Function.update x k t)) (x k) :=
    fun k => (hdP k).const_mul _
  have hdPC : ∀ k, DifferentiableAt ℝ
      (fun t => pCrossLC hbar j f (Function.update x k t)) (x k) :=
    fun k => differentiableAt_pCrossLC_slice f x j k hbar hF
  have h1 := comm_LGenC_pCrossLC f x a j hbar hF
  have h2 := comm_LGenC_pOpC f x a j hbar hF2
  simp only [symC]
  rw [LGenC_sub hbar a hdPC hdP', LGenC_const_mul _ hbar a _ x hdP,
    cross3C_sub_right, cross3C_const_mul_right]
  linear_combination h1 - Complex.I * hbar * h2

/-! ### 関数模型での [L, A'] -/

/-- 関数模型での [L_a, A'_j] f = -iħ (e_a × A' f)_j、
すなわち [L_a, A'_j] = iħ ε_ajk A'_k。
これで量子 LRL 全体 A' のベクトル性が関数模型でも閉じた. -/
theorem comm_LGenC_lrlC (m k : ℝ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hx : x ≠ 0) (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    LGenC hbar a (fun y => lrlC m k hbar j f y) x
        - lrlC m k hbar j (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun i => lrlC m k hbar i f x) j := by
  have hF2 : ContDiffAt ℝ 2 f x := hF.of_le (by norm_num)
  have hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k) :=
    fun k => differentiableAt_slice_of_contDiffAt f x k hF2
  have hdSym : ∀ k, DifferentiableAt ℝ
      (fun t => symC hbar j f (Function.update x k t)) (x k) := by
    intro k
    have h1 := differentiableAt_pCrossLC_slice f x j k hbar hF
    have h2 := (differentiableAt_pOpC_slice f x j k hbar hF2).const_mul
      (Complex.I * hbar)
    exact h1.sub h2
  have hdRad : ∀ i, DifferentiableAt ℝ
      (fun t => ((m * k : ℝ) : ℂ) * ((radUnit (Function.update x i t) j : ℝ) : ℂ)
        * f (Function.update x i t)) (x i) :=
    fun i => (((hasDerivAt_radUnitC_slice hx j i).differentiableAt).const_mul
      ((m * k : ℝ) : ℂ)).mul (hf i)
  have hdRadUnit : ∀ i, DifferentiableAt ℝ
      (fun t => ((radUnit (Function.update x i t) j : ℝ) : ℂ)
        * f (Function.update x i t)) (x i) :=
    fun i => ((hasDerivAt_radUnitC_slice hx j i).differentiableAt).mul (hf i)
  have hSym := comm_LGenC_symC f x a j hbar hF
  have hRad := LGenC_radUnit_comm hx a j hbar hf
  simp only [lrlC]
  have hfun : (fun y => ((m * k : ℝ) : ℂ) * ((radUnit y j : ℝ) : ℂ) * f y)
      = fun y => ((m * k : ℝ) : ℂ) * (((radUnit y j : ℝ) : ℂ) * f y) := by
    funext y
    ring
  have hfun2 : (fun i => ((m * k : ℝ) : ℂ) * ((radUnit x i : ℝ) : ℂ) * f x)
      = fun i => (((m * k : ℝ) : ℂ) * f x) * ((radUnit x i : ℝ) : ℂ) := by
    funext i
    ring
  rw [LGenC_sub hbar a hdSym hdRad, hfun, LGenC_const_mul _ hbar a _ x hdRadUnit,
    cross3C_sub_right, hfun2, cross3C_const_mul_right,
    cross3C_single_ofReal_radUnit]
  linear_combination hSym - ((m * k : ℝ) : ℂ) * hRad

end CFT.Q3
