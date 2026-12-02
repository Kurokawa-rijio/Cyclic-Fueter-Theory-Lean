/-
Q3:水素原子 ― 第23段(-mk r̂ 項の微分・回転代数)

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体と古典 LRL
(第6・7段) との対応」のうち、r̂ = r/|r| が多項式でないために別段が
要った部分の微分・回転代数を Lean で形式化する。

* 動径距離 r = √(x·x) と単位動径ベクトル r̂_i = x_i / r の定義。
* |r̂|² = 1、r̂_i · r = x_i。
* 偏微分(スライス微分)の公式: ∂_j r = x_j / r、
  ∂_j r̂_i = (δ_ij - r̂_i r̂_j) / r。
* 発散 div r̂ = 2/r。
* 回転生成子 J_a = (x × ∇)_a (第4段の J_1, J_2, J_3 の関数版) の
  r̂ への作用: J_a r̂_b = (e_a × r̂)_b。すなわち r̂ は回転のもとで
  ベクトルとして振る舞う。
* 連鎖律の橋: Σ_j (∂_j r̂_i) v_j = unitVecDeriv (第7段の d(r̂)/dt
  の代数形)。
* 古典 LRL への橋: lrlVec k r r v = (v × L) - k • r̂。
* 量子側: 複素関数版の回転生成子と角運動量 L_a = -iħ J_a について、
  [L_a, r̂_b の掛け算作用素] = -iħ (e_a × r̂)_b の掛け算作用素。
  すなわち -mk r̂ 項はベクトル作用素であり、ħ を含まない項そのものは
  古典と量子で同一。

sympy による照合(2026-11-25):微分公式・発散・回転表・連鎖律の橋・
lrlVec の橋をすべて記号的に確認済み(/tmp/q3_23_sympy.py)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 量子 LRL A' = sym - mk r̂ 全体の
ベクトル性 [L_i, A'_j] = iħ ε_ijk A'_k と ħ → 0 での古典 LRL への
対応の完成には、対称化部分 sym_i の多項式模型(第19段)から関数模型
への移し替えが要る。(ii) 作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3LRLTimeDerivative

namespace CFT.Q3

open Finset Filter Topology

noncomputable def radR (x : Fin 3 → ℝ) : ℝ := Real.sqrt (dot3 x x)

noncomputable def radUnit (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := x i / radR x

theorem radR_sq (x : Fin 3 → ℝ) : (radR x) ^ 2 = dot3 x x := by
  rw [radR, Real.sq_sqrt (dot3_self_nonneg x)]

theorem radR_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < radR x :=
  Real.sqrt_pos.mpr (dot3_self_pos hx)

theorem radR_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : radR x ≠ 0 :=
  ne_of_gt (radR_pos hx)

theorem radUnit_mul_radR {x : Fin 3 → ℝ} (hx : x ≠ 0) (i : Fin 3) :
    radUnit x i * radR x = x i := by
  rw [radUnit, div_mul_cancel₀ _ (radR_ne_zero hx)]

theorem dot3_update_sq (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    dot3 (Function.update x j t) (Function.update x j t)
      = t ^ 2 + (dot3 x x - x j ^ 2) := by
  fin_cases j <;> simp [dot3] <;> ring

theorem hasDerivAt_radR_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t => radR (Function.update x j t)) (x j / radR x) (x j) := by
  have hpos : 0 < dot3 x x := dot3_self_pos hx
  have h2 : HasDerivAt (fun t => dot3 (Function.update x j t) (Function.update x j t))
      (2 * x j) (x j) := by
    have hfun : (fun t => dot3 (Function.update x j t) (Function.update x j t))
        = fun t => t ^ 2 + (dot3 x x - x j ^ 2) :=
      funext fun t => dot3_update_sq x j t
    rw [hfun]
    have h := (hasDerivAt_pow 2 (x j)).add_const (dot3 x x - x j ^ 2)
    simpa using h
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  have hne : dot3 (Function.update x j (x j)) (Function.update x j (x j)) ≠ 0 := by
    rw [hupd]; exact ne_of_gt hpos
  have h3 := h2.sqrt hne
  rw [hupd] at h3
  have hval : (2 * x j) / (2 * Real.sqrt (dot3 x x)) = x j / radR x := by
    show (2 * x j) / (2 * Real.sqrt (dot3 x x)) = x j / Real.sqrt (dot3 x x)
    exact mul_div_mul_left _ _ two_ne_zero
  rw [hval] at h3
  exact h3

theorem deriv_radR_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (j : Fin 3) :
    deriv (fun t => radR (Function.update x j t)) (x j) = x j / radR x :=
  (hasDerivAt_radR_slice hx j).deriv

theorem hasDerivAt_radUnit_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun t => radUnit (Function.update x j t) i)
      (((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x) (x j) := by
  have hnum : HasDerivAt (fun t => Function.update x j t i)
      (if i = j then (1 : ℝ) else 0) (x j) := by
    by_cases hij : i = j
    · subst hij
      simpa using hasDerivAt_id (x i)
    · have hfun : (fun t => Function.update x j t i) = fun _ => x i := by
        funext t
        exact Function.update_of_ne hij _ _
      rw [hfun]
      simpa [hij] using hasDerivAt_const (x j) (x i)
  have hden := hasDerivAt_radR_slice hx j
  have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
  have hne : radR (Function.update x j (x j)) ≠ 0 := by
    rw [hupd]; exact radR_ne_zero hx
  have hdiv := hnum.div hden hne
  rw [hupd] at hdiv
  have hval : ((if i = j then (1 : ℝ) else 0) * radR x - x i * (x j / radR x)) / (radR x) ^ 2
      = ((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x := by
    have hr : radR x ≠ 0 := radR_ne_zero hx
    by_cases hij : i = j
    · rw [if_pos hij]
      simp only [radUnit, mul_div_assoc, div_mul_div_comm]
      rw [div_eq_div_iff (pow_ne_zero 2 hr) hr, sub_mul, sub_mul,
        ← pow_two (radR x),
        mul_assoc (x i) (x j / radR x) (radR x), div_mul_cancel₀ _ hr,
        mul_assoc (x i) (x j / radR x ^ 2) (radR x ^ 2),
        div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
      ring
    · rw [if_neg hij]
      simp only [radUnit, mul_div_assoc, div_mul_div_comm]
      rw [div_eq_div_iff (pow_ne_zero 2 hr) hr, sub_mul, sub_mul,
        ← pow_two (radR x),
        mul_assoc (x i) (x j / radR x) (radR x), div_mul_cancel₀ _ hr,
        mul_assoc (x i) (x j / radR x ^ 2) (radR x ^ 2),
        div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
      ring
  rw [hval] at hdiv
  exact hdiv

theorem deriv_radUnit_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    deriv (fun t => radUnit (Function.update x j t) i) (x j)
      = ((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x :=
  (hasDerivAt_radUnit_slice hx i j).deriv


noncomputable def pderivSlice (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

noncomputable def radRotGen (a : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  cross3 x (fun k => pderivSlice f k x) a

theorem radRotGen_radUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) (a b : Fin 3) :
    radRotGen a (fun y => radUnit y b) x
      = cross3 (Pi.single a 1) (fun i => radUnit x i) b := by
  have hr : radR x ≠ 0 := radR_ne_zero hx
  fin_cases a <;> fin_cases b <;>
    simp only [radRotGen, pderivSlice, deriv_radUnit_slice hx, cross3, Pi.single,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Function.update_self, Function.update_of_ne] <;>
    simp <;>
    simp only [← radUnit_mul_radR hx] <;>
    field_simp <;>
    ring

theorem radUnit_normSq {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∑ i, (radUnit x i) ^ 2 = 1 := by
  have hr : (radR x) ^ 2 ≠ 0 := pow_ne_zero 2 (radR_ne_zero hx)
  rw [Fin.sum_univ_three]
  simp only [radUnit, div_pow, ← add_div, radR_sq]
  rw [div_eq_one_iff_eq (ne_of_gt (dot3_self_pos hx))]
  show (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2
  ring

theorem div_radUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (∑ i, deriv (fun t => radUnit (Function.update x i t) i) (x i)) = 2 / radR x := by
  have hnorm := radUnit_normSq hx
  rw [Fin.sum_univ_three] at hnorm
  rw [Fin.sum_univ_three]
  simp only [deriv_radUnit_slice hx]
  simp only [if_true, ← add_div, ← add_div]
  have hsum : ((1 - radUnit x 0 * radUnit x 0) + (1 - radUnit x 1 * radUnit x 1))
      + (1 - radUnit x 2 * radUnit x 2) = 2 := by
    linear_combination -hnorm
  rw [hsum]

theorem radUnit_chain_rule {x v : Fin 3 → ℝ} (hx : x ≠ 0) (i : Fin 3) :
    (∑ j, deriv (fun t => radUnit (Function.update x j t) i) (x j) * v j)
      = unitVecDeriv x v (radR x) i := by
  have hr : radR x ≠ 0 := radR_ne_zero hx
  have hsum : (∑ j, ((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) * v j)
      = v i - radUnit x i * (∑ j, radUnit x j * v j) := by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ j, (if i = j then (1 : ℝ) else 0) * v j) = v i := by
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, one_mul]
      · intro j _ hji
        rw [if_neg (Ne.symm hji), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have h2 : (∑ j, radUnit x i * radUnit x j * v j)
        = radUnit x i * (∑ j, radUnit x j * v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, h2]
  have hderiv : ∀ j, deriv (fun t => radUnit (Function.update x j t) i) (x j)
      = ((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x :=
    fun j => deriv_radUnit_slice hx i j
  simp only [hderiv, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsum]
  have hdot : (∑ j, radUnit x j * v j) = dot3 x v / radR x := by
    rw [Fin.sum_univ_three]
    simp only [radUnit, dot3]
    field_simp
  rw [hdot]
  simp only [unitVecDeriv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← radUnit_mul_radR hx i]
  field_simp
  ring

theorem lrlVec_radUnit {k : ℝ} {r v : Fin 3 → ℝ} (hr : r ≠ 0) :
    lrlVec k (radR r) r v = cross3 v (cross3 r v) - k • (fun i => radUnit r i) := by
  have hrr : radR r ≠ 0 := radR_ne_zero hr
  simp only [lrlVec, radUnit]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp


/-- 3 次元ベクトルの外積(複素数成分版). -/
noncomputable def cross3C (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross3C_ofReal (u v : Fin 3 → ℝ) :
    cross3C (fun i => ((u i : ℝ) : ℂ)) (fun i => ((v i : ℝ) : ℂ))
      = fun i => ((cross3 u v i : ℝ) : ℂ) := by
  funext i
  fin_cases i <;>
    simp only [cross3C, cross3] <;>
    simp

/-- 複素関数への偏微分(スライス微分). -/
noncomputable def pderivSliceC (f : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (x : Fin 3 → ℝ) : ℂ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- 回転生成子(複素関数版). -/
noncomputable def radRotGenC (a : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  cross3C (fun j => ((x j : ℝ) : ℂ)) (fun k => pderivSliceC f k x) a

/-- 角運動量 L_a = -iħ J_a (複素関数版). -/
noncomputable def LGenC (hbar : ℂ) (a : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  -Complex.I * hbar * radRotGenC a f x

theorem hasDerivAt_radUnitC_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun t => ((radUnit (Function.update x j t) i : ℝ) : ℂ))
      (↑(((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x)) (x j) :=
  (hasDerivAt_radUnit_slice hx i j).ofReal_comp

theorem deriv_radUnitC_slice {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    deriv (fun t => ((radUnit (Function.update x j t) i : ℝ) : ℂ)) (x j)
      = ↑(((if i = j then (1 : ℝ) else 0) - radUnit x i * radUnit x j) / radR x) :=
  (hasDerivAt_radUnitC_slice hx i j).deriv

theorem pderivSliceC_radUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    pderivSliceC (fun y => ((radUnit y j : ℝ) : ℂ)) i x
      = ↑(((if j = i then (1 : ℝ) else 0) - radUnit x j * radUnit x i) / radR x) := by
  rw [pderivSliceC]
  exact deriv_radUnitC_slice hx j i

theorem pderivSliceC_ofReal {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {i : Fin 3}
    (hf : DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)) :
    pderivSliceC (fun y => ((f y : ℝ) : ℂ)) i x = ↑(pderivSlice f i x) := by
  rw [pderivSliceC, pderivSlice]
  exact (hf.hasDerivAt.ofReal_comp).deriv

theorem radRotGenC_ofReal {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (a : Fin 3)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    radRotGenC a (fun y => ((f y : ℝ) : ℂ)) x = ↑(radRotGen a f x) := by
  have hgrad : (fun k => pderivSliceC (fun y => ((f y : ℝ) : ℂ)) k x)
      = fun k => ((pderivSlice f k x : ℝ) : ℂ) :=
    funext fun k => pderivSliceC_ofReal (hf k)
  simp only [radRotGenC, radRotGen, hgrad, cross3C_ofReal]

theorem radRotGenC_radUnit {x : Fin 3 → ℝ} (hx : x ≠ 0) (a b : Fin 3) :
    radRotGenC a (fun y => ((radUnit y b : ℝ) : ℂ)) x
      = ↑(cross3 (Pi.single a 1) (fun i => radUnit x i) b) := by
  have hd : ∀ k, DifferentiableAt ℝ
      (fun t => radUnit (Function.update x k t) b) (x k) :=
    fun k => (hasDerivAt_radUnit_slice hx b k).differentiableAt
  rw [radRotGenC_ofReal a hd, radRotGen_radUnit hx]

theorem radRotGenC_mul {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (a : Fin 3)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k))
    (hg : ∀ k, DifferentiableAt ℝ (fun t => g (Function.update x k t)) (x k)) :
    radRotGenC a (fun y => g y * f y) x
      = radRotGenC a g x * f x + g x * radRotGenC a f x := by
  simp only [radRotGenC, cross3C]
  fin_cases a <;>
    simp only [pderivSliceC, deriv_mul (hg 0) (hf 0), deriv_mul (hg 1) (hf 1),
      deriv_mul (hg 2) (hf 2), Function.update_eq_self] <;>
    simp <;>
    ring

theorem radRotGenC_radUnit_comm {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (a b : Fin 3)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    radRotGenC a (fun y => ((radUnit y b : ℝ) : ℂ) * f y) x
        - ((radUnit x b : ℝ) : ℂ) * radRotGenC a f x
      = ↑(cross3 (Pi.single a 1) (fun i => radUnit x i) b) * f x := by
  have hg : ∀ k, DifferentiableAt ℝ
      (fun t => ((radUnit (Function.update x k t) b : ℝ) : ℂ)) (x k) :=
    fun k => (hasDerivAt_radUnitC_slice hx b k).differentiableAt
  rw [radRotGenC_mul a hf hg, radRotGenC_radUnit hx a b]
  ring

theorem LGenC_radUnit_comm {f : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (a b : Fin 3) (hbar : ℂ)
    (hf : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    LGenC hbar a (fun y => ((radUnit y b : ℝ) : ℂ) * f y) x
        - ((radUnit x b : ℝ) : ℂ) * LGenC hbar a f x
      = -Complex.I * hbar * ↑(cross3 (Pi.single a 1) (fun i => radUnit x i) b) * f x := by
  have h := radRotGenC_radUnit_comm hx a b hf (f := f)
  simp only [LGenC]
  linear_combination (-Complex.I * hbar) * h


end CFT.Q3
