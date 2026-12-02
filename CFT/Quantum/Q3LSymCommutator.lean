/-
Q3:水素原子 ― 第28段(関数模型での [L_i, sym_j] と [L_i, A'_j] の組立て)

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体 A' = sym - mk r̂ の
ベクトル性と ħ → 0 での古典 LRL への対応」のうち、対称化部分 sym_i の多項式
模型(第19・24段)から関数模型(第23・25・26・27段)への移し替えの第4段。

* pCrossLC:関数模型での (p × L)_j (成分ごとの定義、第19段の crossPL0/1/2
  の関数模型版)。symC j = (p × L)_j - iħ p_j (第19段の sym_i の関数模型版)。
* lrlC:関数模型での量子 LRL 全体 A'_j = sym_j - mk r̂_j (掛け算作用素)。
* contDiffAt_pderivSliceC_of_contDiffAt3:C³ なら 1 階偏微分は C²
  (ContDiffAt.fderiv_right + fderiv 表示)。
* contDiffAt_LGenC_of_contDiffAt3:C³ なら L_l f は C² (座標×偏微分の積)。
* comm_LGenC_pOpC_LGenC:Leibniz 分解 [L_a, p_k L_l]
  = [L_a, p_k] L_l + p_k [L_a, L_l] (関数模型版、C³ のもとで)。
  [L, p×L]・[L, sym]・[L, A'] の組立てへの橋渡しとなる核の補題。

sympy による照合(2026-11-29):Leibniz 分解の組立てに要る ε-恒等式
Σ ε_jkl[(e_a×p)_k L_l + p_k (e_a×L)_l] = (e_a×(p×L))_j を
(a, j) の 9 通りすべてで確認(/tmp/q3_28_sympy.py)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 関数模型での [L_i, (p×L)_j]・
[L_i, sym_j]・[L_i, A'_j] の組立て(本段の Leibniz 補題と ε-恒等式から。
pOpC∘LGenC のスライスの微分可能性と cross3C の展開が要る)。
(ii) ħ → 0 での古典 LRL への対応。作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3LLCommutator

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### 関数模型での (p × L)・sym・A' の定義 -/

/-- (p × L)_0 = p_1 L_2 - p_2 L_1 (関数模型). -/
noncomputable def pCrossLC0 (hbar : ℂ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pOpC hbar 1 (fun y => LGenC hbar 2 f y) x
    - pOpC hbar 2 (fun y => LGenC hbar 1 f y) x

/-- (p × L)_1 = p_2 L_0 - p_0 L_2 (関数模型). -/
noncomputable def pCrossLC1 (hbar : ℂ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pOpC hbar 2 (fun y => LGenC hbar 0 f y) x
    - pOpC hbar 0 (fun y => LGenC hbar 2 f y) x

/-- (p × L)_2 = p_0 L_1 - p_1 L_0 (関数模型). -/
noncomputable def pCrossLC2 (hbar : ℂ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pOpC hbar 0 (fun y => LGenC hbar 1 f y) x
    - pOpC hbar 1 (fun y => LGenC hbar 0 f y) x

/-- 関数模型での (p × L)_j. -/
noncomputable def pCrossLC (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  ![pCrossLC0 hbar f x, pCrossLC1 hbar f x, pCrossLC2 hbar f x] j

/-- 関数模型での対称化部分 sym_j = (p × L)_j - iħ p_j. -/
noncomputable def symC (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  pCrossLC hbar j f x - Complex.I * hbar * pOpC hbar j f x

/-- 関数模型での量子 LRL 全体 A'_j = sym_j - mk r̂_j (掛け算作用素). -/
noncomputable def lrlC (m k : ℝ) (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  symC hbar j f x - ((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x

/-! ### C³ 性からの導出 -/

/-- C³ なら 1 階偏微分は C². -/
theorem contDiffAt_pderivSliceC_of_contDiffAt3 (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (i : Fin 3) (hF : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 (fun y => pderivSliceC f i y) x := by
  have hevF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hF.eventually (by decide)
  have hev : (fun y => pderivSliceC f i y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) := by
    filter_upwards [hevF] with y hy
    exact pderivSliceC_eq_fderiv f y i (hy.differentiableAt (by norm_num))
      (fun k => differentiableAt_slice_of_contDiffAt f y k (hy.of_le (by norm_num)))
  have hF2 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hF.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x :=
    hF2.clm_apply (g := fun _ : Fin 3 → ℝ => Pi.single i (1 : ℝ)) contDiffAt_const
  exact hG.congr_of_eventuallyEq hev

/-- 座標関数は C². -/
theorem contDiffAt_coord_ofReal (x : Fin 3 → ℝ) (j : Fin 3) :
    ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => ((y j : ℝ) : ℂ)) x := by
  have h1 : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => y j) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff
      (n := 2)).contDiffAt
  have h2 := (Complex.ofRealCLM.contDiff (n := 2)).contDiffAt (x := x j)
  have h3 := ContDiffAt.comp x h2 h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards with y
  rfl

/-- C³ なら L_l f は C². -/
theorem contDiffAt_LGenC_of_contDiffAt3 (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (l : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 (fun y => LGenC hbar l f y) x := by
  have hmul : ∀ j k, ContDiffAt ℝ 2
      (fun y : Fin 3 → ℝ => ((y j : ℝ) : ℂ) * pderivSliceC f k y) x :=
    fun j k => (contDiffAt_coord_ofReal x j).mul
      (contDiffAt_pderivSliceC_of_contDiffAt3 f x k hF)
  have hsub : ∀ j₁ k₁ j₂ k₂, ContDiffAt ℝ 2
      (fun y : Fin 3 → ℝ => ((y j₁ : ℝ) : ℂ) * pderivSliceC f k₁ y
        - ((y j₂ : ℝ) : ℂ) * pderivSliceC f k₂ y) x :=
    fun j₁ k₁ j₂ k₂ => (hmul j₁ k₁).sub (hmul j₂ k₂)
  have hconst : ContDiffAt ℝ 2
      (fun y : Fin 3 → ℝ => -Complex.I * hbar * radRotGenC l f y) x := by
    have hJ : ContDiffAt ℝ 2 (fun y => radRotGenC l f y) x := by
      fin_cases l <;>
        simp only [radRotGenC, cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two] <;>
        first
          | exact hsub 1 2 2 1
          | exact hsub 2 0 0 2
          | exact hsub 0 1 1 0
    exact (contDiffAt_const (c := -Complex.I * hbar)).mul hJ
  have : (fun y => LGenC hbar l f y)
      = fun y => -Complex.I * hbar * radRotGenC l f y := funext fun y => rfl
  rw [this]
  exact hconst

/-! ### 作用素の線形性(微分可能性のあるところで) -/

/-- pOpC は定数倍と可換(スライスが微分可能なところで). -/
theorem pOpC_const_mul (hbar : ℂ) (k : Fin 3) (c : ℂ) (g : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ)
    (hg : DifferentiableAt ℝ (fun t => g (Function.update x k t)) (x k)) :
    pOpC hbar k (fun y => c * g y) x = c * pOpC hbar k g x := by
  show -Complex.I * hbar * deriv (fun t => c * g (Function.update x k t)) (x k)
      = c * (-Complex.I * hbar * deriv (fun t => g (Function.update x k t)) (x k))
  rw [deriv_const_mul c hg]
  ring

/-- pOpC は差と可換(スライスが微分可能なところで). -/
theorem pOpC_sub (hbar : ℂ) (k : Fin 3) (g h : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ)
    (hg : DifferentiableAt ℝ (fun t => g (Function.update x k t)) (x k))
    (hh : DifferentiableAt ℝ (fun t => h (Function.update x k t)) (x k)) :
    pOpC hbar k (fun y => g y - h y) x
      = pOpC hbar k g x - pOpC hbar k h x := by
  show -Complex.I * hbar * deriv (fun t => g (Function.update x k t)
        - h (Function.update x k t)) (x k)
      = -Complex.I * hbar * deriv (fun t => g (Function.update x k t)) (x k)
        - -Complex.I * hbar * deriv (fun t => h (Function.update x k t)) (x k)
  rw [deriv_sub hg hh]
  ring

/-- 回転生成子は差と可換(スライスが微分可能なところで). -/
theorem radRotGenC_sub {g h : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (a : Fin 3)
    (hg : ∀ k, DifferentiableAt ℝ (fun t => g (Function.update x k t)) (x k))
    (hh : ∀ k, DifferentiableAt ℝ (fun t => h (Function.update x k t)) (x k)) :
    radRotGenC a (fun y => g y - h y) x
      = radRotGenC a g x - radRotGenC a h x := by
  simp only [radRotGenC, cross3C]
  fin_cases a <;>
    simp only [pderivSliceC, deriv_sub (hg 0) (hh 0), deriv_sub (hg 1) (hh 1),
      deriv_sub (hg 2) (hh 2), Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two] <;>
    simp <;>
    ring

/-- 角運動量は差と可換(スライスが微分可能なところで). -/
theorem LGenC_sub {g h : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hbar : ℂ) (a : Fin 3)
    (hg : ∀ k, DifferentiableAt ℝ (fun t => g (Function.update x k t)) (x k))
    (hh : ∀ k, DifferentiableAt ℝ (fun t => h (Function.update x k t)) (x k)) :
    LGenC hbar a (fun y => g y - h y) x
      = LGenC hbar a g x - LGenC hbar a h x := by
  simp only [LGenC, radRotGenC_sub a hg hh]
  ring

/-! ### Leibniz 分解のための微分可能性 -/

/-- 外積の各成分は微分可能性を保つ. -/
theorem differentiableAt_cross3C_apply {u v : ℝ → (Fin 3 → ℂ)} {t : ℝ} {a : Fin 3}
    (hu : ∀ i, DifferentiableAt ℝ (fun s => u s i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun s => v s i) t) :
    DifferentiableAt ℝ (fun s => cross3C (u s) (v s) a) t := by
  have h : DifferentiableAt ℝ (fun s => cross3C (u s) (v s)) t := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;>
      simp only [cross3C, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two] <;>
      simp <;>
      first
        | exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
        | exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
        | exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  exact (differentiableAt_pi.mp h) a

/-- C² なら L_a g のスライスは微分可能. -/
theorem differentiableAt_LGenC_slice (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a m : Fin 3) (hbar : ℂ) (hCg : ContDiffAt ℝ 2 g x) :
    DifferentiableAt ℝ (fun t => LGenC hbar a g (Function.update x m t)) (x m) := by
  have hcoord : ∀ j, DifferentiableAt ℝ
      (fun t => ((Function.update x m t j : ℝ) : ℂ)) (x m) :=
    fun j => (hasDerivAt_coord_sliceC x m j).differentiableAt
  have hpart : ∀ k, DifferentiableAt ℝ
      (fun t => pderivSliceC g k (Function.update x m t)) (x m) :=
    fun k => differentiableAt_pderivSliceC_slice g x m k hCg
  have h : DifferentiableAt ℝ (fun t => cross3C
      (fun j => ((Function.update x m t j : ℝ) : ℂ))
      (fun k => pderivSliceC g k (Function.update x m t)) a) (x m) :=
    differentiableAt_cross3C_apply (u := fun t => fun j =>
      ((Function.update x m t j : ℝ) : ℂ))
    (v := fun t => fun k => pderivSliceC g k (Function.update x m t)) hcoord hpart
  have hfun : (fun t => LGenC hbar a g (Function.update x m t))
      = fun t => -Complex.I * hbar * cross3C
          (fun j => ((Function.update x m t j : ℝ) : ℂ))
          (fun k => pderivSliceC g k (Function.update x m t)) a := by
    funext t
    rfl
  rw [hfun]
  exact h.const_mul _

/-! ### Leibniz 分解 [L_a, p_k L_l] -/

/-- Leibniz 分解:[L_a, p_k L_l] = [L_a, p_k] L_l + p_k [L_a, L_l]
(関数模型版、C³ のもとで). -/
theorem comm_LGenC_pOpC_LGenC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a k l : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 3 f x) :
    LGenC hbar a (fun y => pOpC hbar k (fun z => LGenC hbar l f z) y) x
        - pOpC hbar k (fun y => LGenC hbar l (fun z => LGenC hbar a f z) y) x
      = -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun m => pOpC hbar m (fun z => LGenC hbar l f z) x) k
        + -Complex.I * hbar * pOpC hbar k
          (fun y => cross3C (Pi.single a (1 : ℂ)) (fun m => LGenC hbar m f y) l) x := by
  have hF2 : ContDiffAt ℝ 2 f x := hF.of_le (by norm_num)
  have hCg : ContDiffAt ℝ 2 (fun y => LGenC hbar l f y) x :=
    contDiffAt_LGenC_of_contDiffAt3 f x l hbar hF
  -- 第1項:[L_a, p_k] を L_l f に適用
  have hb1 := comm_LGenC_pOpC (fun y => LGenC hbar l f y) x a k hbar hCg
  -- 第2項の準備:スライスの微分可能性
  have hd1 : DifferentiableAt ℝ
      (fun t => LGenC hbar a (fun z => LGenC hbar l f z) (Function.update x k t)) (x k) :=
    differentiableAt_LGenC_slice (fun z => LGenC hbar l f z) x a k hbar hCg
  have hd2 : DifferentiableAt ℝ
      (fun t => LGenC hbar l (fun z => LGenC hbar a f z) (Function.update x k t)) (x k) :=
    differentiableAt_LGenC_slice (fun z => LGenC hbar a f z) x l k hbar
      (contDiffAt_LGenC_of_contDiffAt3 f x a hbar hF)
  have hsub := pOpC_sub hbar k
    (fun y => LGenC hbar a (fun z => LGenC hbar l f z) y)
    (fun y => LGenC hbar l (fun z => LGenC hbar a f z) y) x hd1 hd2
  -- 差の関数はスライス上で -iħ (e_a × L f)_l に一致する
  have hevF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hF.eventually (by decide)
  have hupd : Filter.Tendsto (fun t => Function.update x k t) (𝓝 (x k)) (𝓝 x) := by
    have hc := (hasDerivAt_update_line3 x k).continuousAt.tendsto
    rwa [Function.update_eq_self] at hc
  have hev3 : ∀ᶠ t in 𝓝 (x k), ContDiffAt ℝ 3 f (Function.update x k t) :=
    hupd.eventually hevF
  have hev : (fun t => LGenC hbar a (fun z => LGenC hbar l f z) (Function.update x k t)
        - LGenC hbar l (fun z => LGenC hbar a f z) (Function.update x k t))
      =ᶠ[𝓝 (x k)] (fun t => -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun m => LGenC hbar m f (Function.update x k t)) l) := by
    filter_upwards [hev3] with t ht
    exact comm_LGenC_LGenC f (Function.update x k t) a l hbar (ht.of_le (by norm_num))
  have hderiv : deriv (fun t => LGenC hbar a (fun z => LGenC hbar l f z)
        (Function.update x k t)
        - LGenC hbar l (fun z => LGenC hbar a f z) (Function.update x k t)) (x k)
      = deriv (fun t => -Complex.I * hbar * cross3C (Pi.single a (1 : ℂ))
          (fun m => LGenC hbar m f (Function.update x k t)) l) (x k) :=
    Filter.EventuallyEq.deriv_eq hev
  have hdiff : DifferentiableAt ℝ (fun t => cross3C (Pi.single a (1 : ℂ))
      (fun m => LGenC hbar m f (Function.update x k t)) l) (x k) :=
    differentiableAt_cross3C_apply
      (fun i => differentiableAt_const _)
      (fun i => differentiableAt_LGenC_slice f x i k hbar hF2)
  -- 第2項:p_k ([L_a, L_l] f)
  have hb2 : pOpC hbar k (fun y => LGenC hbar a (fun z => LGenC hbar l f z) y) x
        - pOpC hbar k (fun y => LGenC hbar l (fun z => LGenC hbar a f z) y) x
      = -Complex.I * hbar * pOpC hbar k
          (fun y => cross3C (Pi.single a (1 : ℂ)) (fun m => LGenC hbar m f y) l) x := by
    rw [← hsub]
    show -Complex.I * hbar * deriv (fun t => LGenC hbar a
          (fun z => LGenC hbar l f z) (Function.update x k t)
          - LGenC hbar l (fun z => LGenC hbar a f z) (Function.update x k t)) (x k)
        = -Complex.I * hbar * pOpC hbar k
          (fun y => cross3C (Pi.single a (1 : ℂ)) (fun m => LGenC hbar m f y) l) x
    rw [hderiv, deriv_const_mul _ hdiff]
    simp only [pOpC, pderivSliceC]
  -- 分解の組立て
  have hsplit : LGenC hbar a (fun y => pOpC hbar k (fun z => LGenC hbar l f z) y) x
        - pOpC hbar k (fun y => LGenC hbar l (fun z => LGenC hbar a f z) y) x
      = (LGenC hbar a (fun y => pOpC hbar k (fun z => LGenC hbar l f z) y) x
          - pOpC hbar k (fun y => LGenC hbar a (fun z => LGenC hbar l f z) y) x)
        + (pOpC hbar k (fun y => LGenC hbar a (fun z => LGenC hbar l f z) y) x
          - pOpC hbar k (fun y => LGenC hbar l (fun z => LGenC hbar a f z) y) x) := by
    ring
  rw [hsplit, hb1, hb2]

end CFT.Q3
