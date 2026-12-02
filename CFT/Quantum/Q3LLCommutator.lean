/-
Q3:水素原子 ― 第27段(関数模型での [L_i, L_j])

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体 A' = sym - mk r̂ の
ベクトル性と ħ → 0 での古典 LRL への対応」のうち、対称化部分 sym_i の多項式
模型(第19・24段)から関数模型(第23段)への移し替えの第3段。

* comm_radRotGenC:[J_a, J_b] f = (e_a × J f)_b、すなわち
  [J_a, J_b] = -ε_abk J_k (第4段の多項式模型の結果の関数模型版)。
  (e_a × J f)_b = ε_bak J_k = -ε_abk J_k であることに注意。
  証明は第26段の微分公式 ∂_j(J_b f) = J_b(∂_j f) - (e_b × ∇f)_j を
  J_a の定義に代入し、9 通りの場合分けののち混合偏微分を Clairaut
  (第25段)で正規化して ring で閉じる。C² 性のみで足りる
  (J_b f の C² 性は要らない:微分公式はスライスの HasDerivAt として
  f の C² 性だけから出る)。
* comm_LGenC_LGenC:[L_a, L_b] f = -iħ (e_a × L f)_b、すなわち
  [L_a, L_b] = iħ ε_abk L_k (第24段の多項式模型の結果の関数模型版)。
  L = -iħ J と定数倍の可換性から [J, J] に帰着する。

sympy による照合(2026-11-29):一般の 3 次多項式について [J, J]・[L, L]
の 9 通りすべてを確認(/tmp/q3_27_sympy.py)。フロートの桁は証明に使わず、
Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 関数模型での [L_i, sym_j] と
[L_i, A'_j] の組立て。(ii) ħ → 0 での古典 LRL への対応。
作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3RotGenDeriv

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### 関数模型での [J, J] -/

/-- 関数模型での [J_a, J_b] f = (e_a × J f)_b、すなわち
[J_a, J_b] = -ε_abk J_k (第4段の多項式模型の結果の関数模型版). -/
theorem comm_radRotGenC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a b : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    radRotGenC a (fun y => radRotGenC b f y) x
        - radRotGenC b (fun y => radRotGenC a f y) x
      = cross3C (Pi.single a (1 : ℂ)) (fun k => radRotGenC k f x) b := by
  have h1 : ∀ m, pderivSliceC (fun y => radRotGenC b f y) m x
      = radRotGenC b (fun y => pderivSliceC f m y) x
        - cross3C (Pi.single b (1 : ℂ)) (fun k => pderivSliceC f k x) m :=
    fun m => pderivSliceC_radRotGenC f x b m hF
  have h2 : ∀ m, pderivSliceC (fun y => radRotGenC a f y) m x
      = radRotGenC a (fun y => pderivSliceC f m y) x
        - cross3C (Pi.single a (1 : ℂ)) (fun k => pderivSliceC f k x) m :=
    fun m => pderivSliceC_radRotGenC f x a m hF
  show cross3C (fun j => ((x j : ℝ) : ℂ))
        (fun k => pderivSliceC (fun y => radRotGenC b f y) k x) a
      - cross3C (fun j => ((x j : ℝ) : ℂ))
        (fun k => pderivSliceC (fun y => radRotGenC a f y) k x) b
      = cross3C (Pi.single a (1 : ℂ)) (fun k => radRotGenC k f x) b
  simp only [h1, h2]
  simp only [radRotGenC]
  fin_cases a <;> fin_cases b <;>
    simp only [cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    simp <;>
    (try rw [clairaut_pderivSliceC f x 0 1 hF]) <;>
    (try rw [clairaut_pderivSliceC f x 0 2 hF]) <;>
    (try rw [clairaut_pderivSliceC f x 1 2 hF]) <;>
    ring

/-! ### 関数模型での [L, L] -/

/-- 関数模型での [L_a, L_b] f = -iħ (e_a × L f)_b、すなわち
[L_a, L_b] = iħ ε_abk L_k (第24段の多項式模型の結果の関数模型版). -/
theorem comm_LGenC_LGenC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a b : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    LGenC hbar a (fun y => LGenC hbar b f y) x
        - LGenC hbar b (fun y => LGenC hbar a f y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun k => LGenC hbar k f x) b := by
  have hd : ∀ (c k : Fin 3), DifferentiableAt ℝ
      (fun t => radRotGenC c f (Function.update x k t)) (x k) :=
    fun c k => (hasDerivAt_radRotGenC_slice f x c k hF).differentiableAt
  have hL1 : LGenC hbar a (fun y => LGenC hbar b f y) x
      = (-Complex.I * hbar)
        * ((-Complex.I * hbar) * radRotGenC a (fun y => radRotGenC b f y) x) := by
    have hfun : (fun y => LGenC hbar b f y)
        = fun y => (-Complex.I * hbar) * radRotGenC b f y := funext fun y => rfl
    rw [hfun, LGenC_const_mul _ hbar a _ x (fun k => hd b k)]
    rfl
  have hL2 : LGenC hbar b (fun y => LGenC hbar a f y) x
      = (-Complex.I * hbar)
        * ((-Complex.I * hbar) * radRotGenC b (fun y => radRotGenC a f y) x) := by
    have hfun : (fun y => LGenC hbar a f y)
        = fun y => (-Complex.I * hbar) * radRotGenC a f y := funext fun y => rfl
    rw [hfun, LGenC_const_mul _ hbar b _ x (fun k => hd a k)]
    rfl
  have hJ := comm_radRotGenC f x a b hF
  rw [hL1, hL2]
  simp only [LGenC, cross3C_const_mul_right]
  linear_combination ((-Complex.I * hbar) * (-Complex.I * hbar)) * hJ

end CFT.Q3
