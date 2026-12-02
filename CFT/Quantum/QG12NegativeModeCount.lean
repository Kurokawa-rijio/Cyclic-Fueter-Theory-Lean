/-
  QG12 負モードの有無・第2段 (b-1) (2026-11-22): 無限個の負モードの
  数え上げの線形代数の核心

  命題帳 QG12-2b: 台が互いに素なバンプの無限族から、二次変分が負になる
  方向が無限個あることを数え上げる。この段ではその線形代数の核心を、
  抽象的な対称双線形形式 B について形式化する。意図する具体化は
  B(φ, ψ) = ∫ ∇φ·∇ψ d⁴x で、二次形式は Q(φ) = -c·B(φ, φ)
  (c = 3/(8πG) > 0、QG12-1 のバルクの二次変分 2·(-c·|∇φ|²) の
  積分版)。この段で示すこと:
  * 対角的な族 B(vᵢ, vⱼ) = δᵢⱼ·bᵢ (bᵢ > 0) に対して、Gram 恒等式
    B(∑ cᵢvᵢ, ∑ cⱼvⱼ) = ∑ cᵢ²bᵢ (qg12_gram_diag)。
  * 係数が非零ならその和は真に正 (qg12_gram_pos)。よって Q は
    span 上で真に負 (qg12_neg_quad_lt)。
  * 族 v は線形独立 (qg12_lin_indep)。よって span の次元は N
    (qg12_span_finrank)。
  * ℕ で添字づけられた対角的な族からは、任意の N に対して N 次元の
    負の部分空間が取れる (qg12_inf_many_neg_modes)。すなわち
    「無限個の負モード」は「任意の有限個の負の方向」という形で
    形式化される。
  残り: QG12-2b-2 (台が互いに素なバンプの族の構成。平行移動した
  バンプの台の非交わり。距離・球の補題が要る)、QG12-2b-3
  (積分レベル: 台が素なら B(φᵢ, φⱼ) = 0 (i ≠ j) で、
  B(φᵢ, φᵢ) = ∫|∇φ|² > 0。ルベーグ積分の形式化が要る)。
  ガウス型バンプの ∫|∇φ|² = π² は QG12-1 で sympy + mpmath 30 桁で
  照合済み (/tmp/qg12_check.py)。この段の Gram 恒等式も sympy で照合
  済み (/tmp/qg12_2b_check.py、残差 0)。
  定理 9 件、定義 1 件。
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic

namespace CFT.QG12

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- 二次形式 Q(φ) = -c·B(φ, φ)。c > 0 のとき、QG12-1 のバルクの
    二次変分 2·(-c·|∇φ|²) の積分版にあたる。 -/
noncomputable def qg12NegQuad (c : ℝ) (B : LinearMap.BilinForm ℝ V) (φ : V) : ℝ :=
  -c * B φ φ

/-- 双線形形式の左の和への分配。 -/
theorem qg12_bilin_sum_left {n : ℕ} {v : Fin n → V} {c : Fin n → ℝ} {w : V} :
    B (∑ i, c i • v i) w = ∑ i, c i * B (v i) w := by
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- 双線形形式の右の和への分配。 -/
theorem qg12_bilin_sum_right {n : ℕ} {v : Fin n → V} {d : Fin n → ℝ} {w : V} :
    B w (∑ j, d j • v j) = ∑ j, d j * B w (v j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]

/-- 双線形形式の両側の和への分配。 -/
theorem qg12_bilin_sum {n : ℕ} {v : Fin n → V} {c d : Fin n → ℝ} :
    B (∑ i, c i • v i) (∑ j, d j • v j)
      = ∑ i, ∑ j, c i * d j * B (v i) (v j) := by
  rw [qg12_bilin_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [qg12_bilin_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Gram 恒等式: 対角的な族では B(∑ cᵢvᵢ, ∑ cⱼvⱼ) = ∑ cᵢ²bᵢ。 -/
theorem qg12_gram_diag {n : ℕ} {v : Fin n → V} {b c : Fin n → ℝ}
    (hdiag : ∀ i j, B (v i) (v j) = if i = j then b i else 0) :
    B (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, (c i) ^ 2 * b i := by
  rw [qg12_bilin_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hterm : ∀ j, c i * c j * B (v i) (v j)
      = if i = j then c i * c j * b i else 0 := by
    intro j
    rw [hdiag i j]
    by_cases h : i = j <;> simp [h]
  have hsum : ∑ j, (if i = j then c i * c j * b i else 0) = c i * c i * b i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      exact if_neg (Ne.symm hij)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl (fun j _ => hterm j), hsum, pow_two]

/-- 係数が非零で bᵢ > 0 なら、Gram 和は真に正。 -/
theorem qg12_gram_pos {n : ℕ} {b c : Fin n → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∃ i, c i ≠ 0) :
    0 < ∑ i, (c i) ^ 2 * b i := by
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (sq_nonneg _) (le_of_lt (hb i))
  · obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_univ i, mul_pos (sq_pos_of_ne_zero hi) (hb i)⟩

/-- 対角的な族 (bᵢ > 0) は線形独立。B(∑ gᵢvᵢ, vⱼ) = gⱼ·bⱼ から。 -/
theorem qg12_lin_indep {n : ℕ} {v : Fin n → V} {b : Fin n → ℝ}
    (hb : ∀ i, 0 < b i)
    (hdiag : ∀ i j, B (v i) (v j) = if i = j then b i else 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : B (∑ i, g i • v i) (v j) = 0 := by
    rw [hg]
    simp
  rw [qg12_bilin_sum_left] at h1
  have h2 : ∑ i, g i * B (v i) (v j) = g j * b j := by
    rw [Finset.sum_eq_single j]
    · rw [hdiag]
      simp
    · intro i _ hij
      rw [hdiag, if_neg hij, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt (hb j))

/-- 二次形式は span 上で真に負: c > 0、係数が非零なら Q < 0。 -/
theorem qg12_neg_quad_lt {n : ℕ} {v : Fin n → V} {b c' : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hb : ∀ i, 0 < b i)
    (hdiag : ∀ i j, B (v i) (v j) = if i = j then b i else 0)
    (hg : ∃ i, c' i ≠ 0) :
    qg12NegQuad c B (∑ i, c' i • v i) < 0 := by
  unfold qg12NegQuad
  rw [qg12_gram_diag hdiag]
  have hpos : 0 < ∑ i, (c' i) ^ 2 * b i := qg12_gram_pos hb hg
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hpos

/-- span の次元は N。 -/
theorem qg12_span_finrank {n : ℕ} {v : Fin n → V} {b : Fin n → ℝ}
    (hb : ∀ i, 0 < b i)
    (hdiag : ∀ i j, B (v i) (v j) = if i = j then b i else 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = n := by
  rw [finrank_span_eq_card (qg12_lin_indep hb hdiag)]
  simp

/-- 無限個の負モード (任意の有限個の負の方向): ℕ で添字づけられた
    対角的な族からは、任意の N に対して N 次元の部分空間 W が取れ、
    その上の非零の一次結合はすべて Q < 0 を満たす。 -/
theorem qg12_inf_many_neg_modes {v : ℕ → V} {b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hb : ∀ i, 0 < b i)
    (hdiag : ∀ i j, B (v i) (v j) = if i = j then b i else 0)
    (N : ℕ) :
    ∃ W : Submodule ℝ V, Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad c B (∑ i, g i • v (i : ℕ)) < 0 ∧
        (∑ i, g i • v (i : ℕ)) ∈ W := by
  have hdiagN : ∀ i j : Fin N, B (v (i : ℕ)) (v (j : ℕ))
      = if i = j then b (i : ℕ) else 0 := by
    intro i j
    rw [hdiag i j]
    by_cases h : i = j
    · simp [h]
    · have h' : (i : ℕ) ≠ (j : ℕ) := fun hh => h (Fin.ext hh)
      simp [h, h']
  refine ⟨Submodule.span ℝ (Set.range (fun i : Fin N => v (i : ℕ))), ?_, ?_⟩
  · exact qg12_span_finrank (v := fun i : Fin N => v (i : ℕ))
      (b := fun i : Fin N => b (i : ℕ)) (fun i => hb i) hdiagN
  · intro g hg
    refine ⟨?_, ?_⟩
    · exact qg12_neg_quad_lt hc (fun i => hb i) hdiagN hg
    · apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end CFT.QG12
