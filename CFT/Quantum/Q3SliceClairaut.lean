/-
Q3:水素原子 ― 第25段(関数模型への移し替え 第1段:スライス版 Clairaut)

命題帳 Q3 の残りだった「-mk r̂ の項を含む量子 LRL 全体 A' = sym - mk r̂ の
ベクトル性と ħ → 0 での古典 LRL への対応」のうち、対称化部分 sym_i の多項式
模型(第19・24段)から関数模型(第23段)への移し替えに要る解析の土台。

* fderiv_apply3C:Fin 3・ℂ値版の fderiv の偏微分表示
  (第20段の fderiv_apply4 の Fin 3・ℂ値への移植)。
* pderivSliceC_eq_fderiv:スライス偏微分は fderiv の Pi.single i 1 への適用。
* C² 性からの偏微分の微分可能性と、スライス版 Clairaut
  ∂_i∂_j f = ∂_j∂_i f (第15段の 2 変数版の Fin 3 スライスへの移植。
  Mathlib の ContDiffAt.isSymmSndFDerivAt が核心)。
* hasDerivAt_pderivSliceC_slice:偏微分のスライス方向の微分は混合偏微分。
  次段(回転生成子の微分公式 ∂_j(J_a f) = J_a(∂_j f) - (e_a × ∇f)_j)で使う。

sympy による照合(2026-11-28):3 例の C² 関数について混合偏微分の一致を確認。
回転生成子の微分公式も同例で先行照合済み(/tmp/q3_25_sympy.py)。
ただし当初の符号の読み(+(e_a × ∇f)_j)は誤りで、sympy が反例を出し、
正しくは -(e_a × ∇f)_j であることが判明した(ε_ajl = -ε_jal による)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):(i) 回転生成子の微分公式と関数模型での
[L_i, p_j]・[L_i, L_j]。(ii) [L_i, sym_j] と [L_i, A'_j] の組立て。
(iii) ħ → 0 での古典 LRL への対応。作用素の Tendsto としての極限。
-/
import CFT.Quantum.Q3LRLRadialUnit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### 座標方向の直線の微分(Fin 3 版) -/

/-- t ↦ Function.update x i t の微分は Pi.single i 1 (第22段の Fin 4 版の移植). -/
theorem hasDerivAt_update_line3 (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => Function.update x i t)
      (Pi.single i (1 : ℝ) : Fin 3 → ℝ) (x i) := by
  apply hasDerivAt_pi.2
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (x j)
  · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (x i) (x j)

/-! ### fderiv の偏微分表示(Fin 3・ℂ値版) -/

/-- fderiv の偏微分表示:第20段の fderiv_apply4 の Fin 3・ℂ値への移植. -/
theorem fderiv_apply3C (G : (Fin 3 → ℝ) → ℂ) (p : Fin 3 → ℝ)
    (hG : DifferentiableAt ℝ G p)
    (hGi : ∀ i, DifferentiableAt ℝ (fun t => G (Function.update p i t)) (p i))
    (v : Fin 3 → ℝ) :
    fderiv ℝ G p v
      = ∑ i, v i • deriv (fun t => G (Function.update p i t)) (p i) := by
  have hsingle : ∀ i, fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 3 → ℝ))
      = deriv (fun t => G (Function.update p i t)) (p i) := by
    intro i
    have hα : HasDerivAt (fun (t : ℝ) => p + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
        ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const
        ((Pi.single i (1 : ℝ) : Fin 3 → ℝ))).const_add p
      simpa using h
    have hcomp : HasDerivAt (fun t => G (Function.update p i (p i + t)))
        (fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0 := by
      have hc : HasDerivAt (G ∘ fun (t : ℝ) => p + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          (fderiv ℝ G p ((Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hα (by simp)
      simp only [Function.comp_apply] at hc
      have heq : ∀ t : ℝ, p + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)
          = Function.update p i (p i + t) := by
        intro t
        funext j
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same]
        · rw [Function.update_of_ne hji]
          simp [Pi.single_eq_of_ne hji]
      simpa only [heq] using hc
    have hslice : HasDerivAt (fun t => G (Function.update p i (p i + t)))
        (deriv (fun t => G (Function.update p i t)) (p i)) 0 := by
      have hc := HasDerivAt.scomp_of_eq 0 (hGi i).hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add (p i)) (by simp)
      simpa using hc
    exact hcomp.unique hslice
  have hdecomp : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  conv_lhs => rw [hdecomp, map_sum]
  simp only [map_smul, hsingle]

/-! ### スライス偏微分の fderiv 表示 -/

/-- スライス偏微分は fderiv の Pi.single i 1 への適用. -/
theorem pderivSliceC_eq_fderiv (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x)
    (hfi : ∀ k, DifferentiableAt ℝ (fun t => f (Function.update x k t)) (x k)) :
    pderivSliceC f i x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
  have h := fderiv_apply3C f x hf hfi (Pi.single i (1 : ℝ))
  have hsum : ∑ k, ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) k •
        deriv (fun t => f (Function.update x k t)) (x k)
      = deriv (fun t => f (Function.update x i t)) (x i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  rw [hsum] at h
  show deriv (fun t => f (Function.update x i t)) (x i)
      = fderiv ℝ f x (Pi.single i (1 : ℝ))
  exact h.symm

/-! ### C² 性からの微分可能性の導出 -/

/-- 局所 C² 性から、座標方向のスライスの微分可能性(第22段の局所版). -/
theorem differentiableAt_slice_of_contDiffAt (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (i : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i) := by
  have hFd : DifferentiableAt ℝ f x := hF.differentiableAt (by norm_num)
  have hFd' : DifferentiableAt ℝ f (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hFd
  have hline : DifferentiableAt ℝ (fun t => Function.update x i t) (x i) :=
    (hasDerivAt_update_line3 x i).differentiableAt
  exact DifferentiableAt.comp (f := fun t => Function.update x i t)
    (g := f) (x i) hFd' hline

/-- 局所 C² 性から、偏微分 (fun y => pderivSliceC f i y) の微分可能性. -/
theorem pderivSliceC_differentiableAt_of_contDiff2 (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (i : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pderivSliceC f i y) x := by
  have hevF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hF.eventually (by decide)
  have hev : (fun y => pderivSliceC f i y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) := by
    filter_upwards [hevF] with y hy
    exact pderivSliceC_eq_fderiv f y i (hy.differentiableAt (by norm_num))
      (fun k => differentiableAt_slice_of_contDiffAt f y k hy)
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ f) x := hF1.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x :=
    hFd.clm_apply (differentiableAt_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
  exact (hev.differentiableAt_iff).mpr hG

/-- 偏微分のスライス方向の微分可能性. -/
theorem differentiableAt_pderivSliceC_slice (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (j k : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun t => pderivSliceC f k (Function.update x j t)) (x j) := by
  have hdiff : DifferentiableAt ℝ (fun y => pderivSliceC f k y) x :=
    pderivSliceC_differentiableAt_of_contDiff2 f x k hF
  have hGx : DifferentiableAt ℝ (fun y => pderivSliceC f k y)
      (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact hdiff
  exact DifferentiableAt.comp (f := fun t => Function.update x j t)
    (g := fun y => pderivSliceC f k y) (x j) hGx
    (hasDerivAt_update_line3 x j).differentiableAt

/-- 偏微分のスライス方向の微分は混合偏微分. -/
theorem hasDerivAt_pderivSliceC_slice (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) (j k : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun t => pderivSliceC f k (Function.update x j t))
      (pderivSliceC (fun y => pderivSliceC f k y) j x) (x j) := by
  have hdiff : DifferentiableAt ℝ (fun y => pderivSliceC f k y) x :=
    pderivSliceC_differentiableAt_of_contDiff2 f x k hF
  have hcomp : HasDerivAt (fun t => pderivSliceC f k (Function.update x j t))
      (fderiv ℝ (fun y => pderivSliceC f k y) x (Pi.single j (1 : ℝ))) (x j) := by
    have hc : HasDerivAt ((fun y => pderivSliceC f k y) ∘
        (fun t => Function.update x j t))
        (fderiv ℝ (fun y => pderivSliceC f k y) x (Pi.single j (1 : ℝ))) (x j) :=
      HasFDerivAt.comp_hasDerivAt_of_eq (x j) hdiff.hasFDerivAt
        (hasDerivAt_update_line3 x j) (by simp)
    simpa only [Function.comp_apply] using hc
  rw [pderivSliceC_eq_fderiv (fun y => pderivSliceC f k y) x j hdiff
    (fun l => differentiableAt_pderivSliceC_slice f x l k hF)]
  exact hcomp

/-! ### スライス版 Clairaut の定理 -/

/-- Clairaut の定理(スライス版):C² なら ∂_i∂_j f = ∂_j∂_i f.
第15段の 2 変数版の証明構造(第2微分の対称性 + fderiv の偏微分表示)を
Fin 3 のスライス偏微分へ移植したもの. -/
theorem clairaut_pderivSliceC (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ)
    (i j : Fin 3) (hF : ContDiffAt ℝ 2 f x) :
    pderivSliceC (fun y => pderivSliceC f j y) i x
      = pderivSliceC (fun y => pderivSliceC f i y) j x := by
  -- 第2微分の対称性
  have hsym : IsSymmSndFDerivAt ℝ f x := hF.isSymmSndFDerivAt (by simp)
  have hsym2 := hsym (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  -- fderiv ℝ f の微分可能性
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ f) x := hF1.differentiableAt (by norm_num)
  have hFd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := hFd.hasFDerivAt
  -- Gj, Gi の微分可能性と fderiv
  have hGj : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x :=
    hFd.clm_apply (differentiableAt_const ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
  have hGi : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x :=
    hFd.clm_apply (differentiableAt_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
  have hGjfd : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x
      = (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single j (1 : ℝ)) := by
    have h := hFd'.clm_apply (hasFDerivAt_const ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) x)
    simpa using h.fderiv
  have hGifd : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
      = (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i (1 : ℝ)) := by
    have h := hFd'.clm_apply (hasFDerivAt_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) x)
    simpa using h.fderiv
  -- 近傍での C² 性
  have hevF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hF.eventually (by decide)
  -- スライスでの偏微分の一致
  have hT : ∀ k, Tendsto (fun t => Function.update x k t) (𝓝 (x k)) (𝓝 x) := by
    intro k
    have h := (hasDerivAt_update_line3 x k).continuousAt
    simpa [Function.update_eq_self] using h.tendsto
  have hevj : (fun t => fderiv ℝ f (Function.update x i t) (Pi.single j (1 : ℝ)))
      =ᶠ[𝓝 (x i)] (fun t => pderivSliceC f j (Function.update x i t)) := by
    have hline : ∀ᶠ t in 𝓝 (x i), ContDiffAt ℝ 2 f (Function.update x i t) :=
      (hT i).eventually hevF
    filter_upwards [hline] with t ht
    exact (pderivSliceC_eq_fderiv f (Function.update x i t) j
      (ht.differentiableAt (by norm_num))
      (fun k => differentiableAt_slice_of_contDiffAt f (Function.update x i t) k ht)).symm
  have hevi : (fun t => fderiv ℝ f (Function.update x j t) (Pi.single i (1 : ℝ)))
      =ᶠ[𝓝 (x j)] (fun t => pderivSliceC f i (Function.update x j t)) := by
    have hline : ∀ᶠ t in 𝓝 (x j), ContDiffAt ℝ 2 f (Function.update x j t) :=
      (hT j).eventually hevF
    filter_upwards [hline] with t ht
    exact (pderivSliceC_eq_fderiv f (Function.update x j t) i
      (ht.differentiableAt (by norm_num))
      (fun k => differentiableAt_slice_of_contDiffAt f (Function.update x j t) k ht)).symm
  -- Gj, Gi のスライスの微分可能性
  have hGjs : ∀ k, DifferentiableAt ℝ
      (fun t => fderiv ℝ f (Function.update x k t) (Pi.single j (1 : ℝ))) (x k) := by
    intro k
    have hGx : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ)))
        (Function.update x k (x k)) := by
      rw [Function.update_eq_self]
      exact hGj
    exact DifferentiableAt.comp (f := fun t => Function.update x k t)
      (g := fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) (x k) hGx
      (hasDerivAt_update_line3 x k).differentiableAt
  have hGis : ∀ k, DifferentiableAt ℝ
      (fun t => fderiv ℝ f (Function.update x k t) (Pi.single i (1 : ℝ))) (x k) := by
    intro k
    have hGx : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)))
        (Function.update x k (x k)) := by
      rw [Function.update_eq_self]
      exact hGi
    exact DifferentiableAt.comp (f := fun t => Function.update x k t)
      (g := fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) (x k) hGx
      (hasDerivAt_update_line3 x k).differentiableAt
  -- fderiv ℝ Gj (Pi.single i 1) = 混合偏微分
  have hval_j : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x
        (Pi.single i (1 : ℝ))
      = pderivSliceC (fun y => pderivSliceC f j y) i x := by
    have h := fderiv_apply3C (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x hGj hGjs
      (Pi.single i (1 : ℝ))
    have hsum : ∑ k, ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) k •
          deriv (fun t => fderiv ℝ f (Function.update x k t) (Pi.single j (1 : ℝ))) (x k)
        = deriv (fun t => fderiv ℝ f (Function.update x i t) (Pi.single j (1 : ℝ)))
          (x i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · simp
    rw [hsum, hevj.deriv_eq] at h
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x
          (Pi.single i (1 : ℝ))
        = deriv (fun t => pderivSliceC f j (Function.update x i t)) (x i)
    exact h
  have hval_i : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
        (Pi.single j (1 : ℝ))
      = pderivSliceC (fun y => pderivSliceC f i y) j x := by
    have h := fderiv_apply3C (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x hGi hGis
      (Pi.single j (1 : ℝ))
    have hsum : ∑ k, ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) k •
          deriv (fun t => fderiv ℝ f (Function.update x k t) (Pi.single i (1 : ℝ))) (x k)
        = deriv (fun t => fderiv ℝ f (Function.update x j t) (Pi.single i (1 : ℝ)))
          (x j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · simp
    rw [hsum, hevi.deriv_eq] at h
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
          (Pi.single j (1 : ℝ))
        = deriv (fun t => pderivSliceC f i (Function.update x j t)) (x j)
    exact h
  -- 組立て
  have key1 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
        (Pi.single j (1 : ℝ))
      = fderiv ℝ (fderiv ℝ f) x (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
    rw [hGifd, ContinuousLinearMap.flip_apply]
  have key2 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x
        (Pi.single i (1 : ℝ))
      = fderiv ℝ (fderiv ℝ f) x (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    rw [hGjfd, ContinuousLinearMap.flip_apply]
  rw [← hval_j, ← hval_i, key2, key1]
  exact hsym2

end CFT.Q3
