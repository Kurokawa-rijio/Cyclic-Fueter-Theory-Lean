/-
Q3:水素原子 ― 第30段(関数模型での ħ → 0 の古典極限)

命題帳 Q3 の残りだった「ħ → 0 での古典 LRL への対応」のうち、作用素の
Tendsto としての極限を関数模型で形式化。

* classicalLRLOp:古典形の 2 階微分作用素 D_j = Σ ε_jkl ∂_k(J_l f) (ħ を含まない)。
* pCrossLC_eq_hbar_sq:(p × L)_j = -ħ² D_j (C² のもとで)。
* symC_sub_pCrossLC:sym_j - (p × L)_j = -ħ² ∂_j f (正則性なし、定義からの代数)。
* symC_eq_hbar_sq / lrlC_eq_hbar_sq:A'_j = -ħ² (D_j + ∂_j f) - mk r̂_j f。
  すなわち量子 LRL の ħ に依存する部分はちょうど ħ² 倍の古典形の微分作用素。
* tendsto_pCrossLC / tendsto_symC / tendsto_lrlC:
  固定した C² 関数 f と点 x について、ħ → 0 で (p×L)_j → 0、sym_j → 0、
  A'_j → -mk r̂_j f。
* lrlC_rescaled:ħ ≠ 0 なら (A'_j + mk r̂_j f)/ħ² = -(D_j + ∂_j f)。
  リスケールした量子作用素は ħ によらない古典形の微分作用素に等しい。

sympy による照合(2026-11-29):一般の 3 次多項式について (1)〜(3) の恒等式と
リスケール恒等式を確認(/tmp/q3_30_sympy.py)。数値でも ħ = 0.1, 0.01, 0.001 で
A'_j → -mk r̂_j f を確認。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):波束上の期待値としての古典対応
(半古典状態での ⟨A'⟩ が古典軌道の A = p×L - mk r̂ になぞること。QG8 の
波束の仕組みが要る)。作用素ノルムでの一様な極限も残る。
-/
import CFT.Quantum.Q3LRLVectorC

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### 古典形の 2 階微分作用素 -/

/-- 古典形の 2 階微分作用素 D_0 = ∂_1(J_2 f) - ∂_2(J_1 f). -/
noncomputable def classicalLRLOp0 (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pderivSliceC (fun y => radRotGenC 2 f y) 1 x
    - pderivSliceC (fun y => radRotGenC 1 f y) 2 x

/-- 古典形の 2 階微分作用素 D_1 = ∂_2(J_0 f) - ∂_0(J_2 f). -/
noncomputable def classicalLRLOp1 (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pderivSliceC (fun y => radRotGenC 0 f y) 2 x
    - pderivSliceC (fun y => radRotGenC 2 f y) 0 x

/-- 古典形の 2 階微分作用素 D_2 = ∂_0(J_1 f) - ∂_1(J_0 f). -/
noncomputable def classicalLRLOp2 (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pderivSliceC (fun y => radRotGenC 1 f y) 0 x
    - pderivSliceC (fun y => radRotGenC 0 f y) 1 x

/-- 古典形の 2 階微分作用素 D_j = Σ ε_jkl ∂_k(J_l f). -/
noncomputable def classicalLRLOp (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) : ℂ :=
  ![classicalLRLOp0 f x, classicalLRLOp1 f x, classicalLRLOp2 f x] j

/-! ### p_k L_l の ħ² スケーリング -/

/-- ∂_j(L_a f) の LGenC 側を -iħ ∂_j(J_a f) と書く形. -/
theorem pderivSliceC_LGenC_eq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (a j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pderivSliceC (fun y => LGenC hbar a f y) j x
      = -Complex.I * hbar * pderivSliceC (fun y => radRotGenC a f y) j x := by
  rw [pderivSliceC, pderivSliceC]
  have hdiff : DifferentiableAt ℝ
      (fun t => radRotGenC a f (Function.update x j t)) (x j) :=
    (hasDerivAt_radRotGenC_slice f x a j hF).differentiableAt
  have hfun : (fun t => LGenC hbar a f (Function.update x j t))
      = fun t => (-Complex.I * hbar) * radRotGenC a f (Function.update x j t) := by
    funext t
    rfl
  rw [hfun, deriv_const_mul _ hdiff]

/-- p_k(L_l f) = -ħ² ∂_k(J_l f). -/
theorem pOpC_LGenC_eq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (k l : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pOpC hbar k (fun y => LGenC hbar l f y) x
      = -(hbar ^ 2 : ℂ) * pderivSliceC (fun y => radRotGenC l f y) k x := by
  have h1 := pderivSliceC_LGenC_eq f x l k hbar hF
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [pOpC]
  rw [h1]
  linear_combination (hbar ^ 2 * pderivSliceC (fun y => radRotGenC l f y) k x) * hI

/-- (p × L)_0 = -ħ² D_0. -/
theorem pCrossLC0_eq_hbar_sq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pCrossLC0 hbar f x = -(hbar ^ 2 : ℂ) * classicalLRLOp0 f x := by
  simp only [pCrossLC0, classicalLRLOp0]
  rw [pOpC_LGenC_eq f x 1 2 hbar hF, pOpC_LGenC_eq f x 2 1 hbar hF]
  ring

/-- (p × L)_1 = -ħ² D_1. -/
theorem pCrossLC1_eq_hbar_sq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pCrossLC1 hbar f x = -(hbar ^ 2 : ℂ) * classicalLRLOp1 f x := by
  simp only [pCrossLC1, classicalLRLOp1]
  rw [pOpC_LGenC_eq f x 2 0 hbar hF, pOpC_LGenC_eq f x 0 2 hbar hF]
  ring

/-- (p × L)_2 = -ħ² D_2. -/
theorem pCrossLC2_eq_hbar_sq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pCrossLC2 hbar f x = -(hbar ^ 2 : ℂ) * classicalLRLOp2 f x := by
  simp only [pCrossLC2, classicalLRLOp2]
  rw [pOpC_LGenC_eq f x 0 1 hbar hF, pOpC_LGenC_eq f x 1 0 hbar hF]
  ring

/-- (p × L)_j = -ħ² D_j. -/
theorem pCrossLC_eq_hbar_sq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    pCrossLC hbar j f x = -(hbar ^ 2 : ℂ) * classicalLRLOp j f x := by
  fin_cases j <;>
    simp [pCrossLC, classicalLRLOp, classicalLRLOp0, classicalLRLOp1,
      classicalLRLOp2, pCrossLC0_eq_hbar_sq f x hbar hF,
      pCrossLC1_eq_hbar_sq f x hbar hF, pCrossLC2_eq_hbar_sq f x hbar hF]

/-! ### 対称化の補正と量子 LRL の ħ² 形 -/

/-- sym_j - (p × L)_j = -ħ² ∂_j f (正則性なし). -/
theorem symC_sub_pCrossLC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hbar : ℂ) :
    symC hbar j f x - pCrossLC hbar j f x
      = -(hbar ^ 2 : ℂ) * pderivSliceC f j x := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [symC, pOpC]
  linear_combination (hbar ^ 2 * pderivSliceC f j x) * hI

/-- sym_j = -ħ² (D_j + ∂_j f). -/
theorem symC_eq_hbar_sq (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    symC hbar j f x
      = -(hbar ^ 2 : ℂ) * (classicalLRLOp j f x + pderivSliceC f j x) := by
  have h1 := symC_sub_pCrossLC f x j hbar
  have h2 := pCrossLC_eq_hbar_sq f x j hbar hF
  linear_combination h1 + h2

/-- A'_j = -ħ² (D_j + ∂_j f) - mk r̂_j f. -/
theorem lrlC_eq_hbar_sq (m k : ℝ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hbar : ℂ) (hF : ContDiffAt ℝ 2 f x) :
    lrlC m k hbar j f x
      = -(hbar ^ 2 : ℂ) * (classicalLRLOp j f x + pderivSliceC f j x)
        - ((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x := by
  have h := symC_eq_hbar_sq f x j hbar hF
  simp only [lrlC]
  linear_combination h

/-! ### ħ → 0 の極限 -/

/-- (p × L)_j → 0 (ħ → 0). -/
theorem tendsto_pCrossLC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    Tendsto (fun hbar : ℂ => pCrossLC hbar j f x) (𝓝 0) (𝓝 0) := by
  have hfun : (fun hbar : ℂ => pCrossLC hbar j f x)
      = fun hbar => -(hbar ^ 2 : ℂ) * classicalLRLOp j f x := by
    funext hbar
    exact pCrossLC_eq_hbar_sq f x j hbar hF
  rw [hfun]
  have hpow : Tendsto (fun hbar : ℂ => hbar ^ 2) (𝓝 0) (𝓝 ((0 : ℂ) ^ 2)) :=
    (continuous_pow 2).tendsto 0
  have h := hpow.mul_const (classicalLRLOp j f x)
  simpa [neg_mul] using h.neg

/-- sym_j → 0 (ħ → 0). -/
theorem tendsto_symC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    Tendsto (fun hbar : ℂ => symC hbar j f x) (𝓝 0) (𝓝 0) := by
  have hfun : (fun hbar : ℂ => symC hbar j f x)
      = fun hbar => -(hbar ^ 2 : ℂ) * (classicalLRLOp j f x + pderivSliceC f j x) := by
    funext hbar
    exact symC_eq_hbar_sq f x j hbar hF
  rw [hfun]
  have hpow : Tendsto (fun hbar : ℂ => hbar ^ 2) (𝓝 0) (𝓝 ((0 : ℂ) ^ 2)) :=
    (continuous_pow 2).tendsto 0
  have h := hpow.mul_const (classicalLRLOp j f x + pderivSliceC f j x)
  simpa [neg_mul] using h.neg

/-- 対称化の補正 sym_j - (p × L)_j → 0 (ħ → 0、正則性なし). -/
theorem tendsto_symC_sub_pCrossLC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) :
    Tendsto (fun hbar : ℂ => symC hbar j f x - pCrossLC hbar j f x)
      (𝓝 0) (𝓝 0) := by
  have hfun : (fun hbar : ℂ => symC hbar j f x - pCrossLC hbar j f x)
      = fun hbar => -(hbar ^ 2 : ℂ) * pderivSliceC f j x := by
    funext hbar
    exact symC_sub_pCrossLC f x j hbar
  rw [hfun]
  have hpow : Tendsto (fun hbar : ℂ => hbar ^ 2) (𝓝 0) (𝓝 ((0 : ℂ) ^ 2)) :=
    (continuous_pow 2).tendsto 0
  have h := hpow.mul_const (pderivSliceC f j x)
  simpa [neg_mul] using h.neg

/-- A'_j → -mk r̂_j f (ħ → 0). -/
theorem tendsto_lrlC (m k : ℝ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    Tendsto (fun hbar : ℂ => lrlC m k hbar j f x) (𝓝 0)
      (𝓝 (-((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x)) := by
  have hfun : (fun hbar : ℂ => lrlC m k hbar j f x)
      = fun hbar => -(hbar ^ 2 : ℂ) * (classicalLRLOp j f x + pderivSliceC f j x)
          - ((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x := by
    funext hbar
    exact lrlC_eq_hbar_sq m k f x j hbar hF
  rw [hfun]
  have hpow : Tendsto (fun hbar : ℂ => hbar ^ 2) (𝓝 0) (𝓝 ((0 : ℂ) ^ 2)) :=
    (continuous_pow 2).tendsto 0
  have h1 : Tendsto
      (fun hbar : ℂ => -(hbar ^ 2 : ℂ) * (classicalLRLOp j f x + pderivSliceC f j x))
      (𝓝 0) (𝓝 0) := by
    have h := hpow.mul_const (classicalLRLOp j f x + pderivSliceC f j x)
    simpa [neg_mul] using h.neg
  have h2 := h1.sub
    (tendsto_const_nhds (x := ((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x))
  simpa using h2

/-- (A'_j + mk r̂_j f)/ħ² = -(D_j + ∂_j f) (ħ ≠ 0). -/
theorem lrlC_rescaled (m k : ℝ) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (j : Fin 3) (hbar : ℂ) (hne : hbar ≠ 0) (hF : ContDiffAt ℝ 2 f x) :
    (lrlC m k hbar j f x + ((m * k : ℝ) : ℂ) * ((radUnit x j : ℝ) : ℂ) * f x)
        / (hbar ^ 2 : ℂ)
      = -(classicalLRLOp j f x + pderivSliceC f j x) := by
  have h2 : (hbar ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 hne
  rw [lrlC_eq_hbar_sq m k f x j hbar hF, sub_add_cancel, neg_mul, neg_div,
    mul_div_cancel_left₀ _ h2]

end CFT.Q3
