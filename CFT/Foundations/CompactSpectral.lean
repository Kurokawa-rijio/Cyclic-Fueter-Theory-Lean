/-
  コンパクトな対称作用素のスペクトル定理（実 Hilbert 空間）。

  * `exists_eigen`：T ≠ 0 がコンパクトで対称なら、固有ベクトルがある。
  * `eigen_complete`：固有空間の和の直交補空間は 0。
  証明：‖T x_n‖ → ‖T‖ となる列をとり、T² の固有値 ‖T‖² の固有ベクトルをつくる。
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact

set_option maxHeartbeats 2000000

open Filter Topology Set

namespace CFT.CompactSpec -- 再+++

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- コンパクトな対称作用素の固有ベクトル（定理・重） -/
theorem exists_eigen {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : ∀ x y, (inner (T x) y : ℝ) = inner x (T y))
    (h0 : T ≠ 0) : ∃ (m : ℝ) (v : H), v ≠ 0 ∧ T v = m • v := by
  obtain ⟨L, hL⟩ : ∃ L, L = ‖T‖ := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [hL]; exact norm_pos_iff.2 h0
  have hx : ∀ n : ℕ, ∃ x : H, ‖x‖ < 1 ∧ L - 1 / ((n : ℝ) + 1) < ‖T x‖ := fun n =>
    T.exists_lt_apply_of_lt_opNorm (by
      rw [← hL]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  choose x hx1 hx2 using hx
  obtain ⟨K, hK, hKs⟩ := hc.image_closedBall_subset_compact (𝕜₁ := ℝ) 1
  have hm : ∀ n, T (x n) ∈ K := fun n => hKs ⟨x n, mem_closedBall_zero_iff.2 (hx1 n).le, rfl⟩
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq hm
  have hle : ∀ n, ‖T (x n)‖ ≤ L := fun n => by
    refine (T.le_opNorm _).trans ?_
    rw [← hL]
    nlinarith [hx1 n, norm_nonneg (x n)]
  have hn : Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n : ℕ => L - 1 / ((n : ℝ) + 1)) atTop (𝓝 (L - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => (hx2 n).le) hle
  have hd : Tendsto (fun n => ‖T (T (x n)) - (L ^ 2) • x n‖) atTop (𝓝 0) := by
    have b : ∀ n, ‖T (T (x n)) - (L ^ 2) • x n‖ ≤ √(2 * L ^ 2 * (L ^ 2 - ‖T (x n)‖ ^ 2)) := fun n => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L),
        hs (T (x n)) (x n), real_inner_self_eq_norm_sq]
      have h1 : ‖T (T (x n))‖ ≤ L * ‖T (x n)‖ := by rw [hL]; exact T.le_opNorm _
      have h2 : ‖T (T (x n))‖ ≤ L ^ 2 := h1.trans (by nlinarith [hle n])
      have h3 : ‖T (T (x n))‖ ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left (norm_nonneg _) h2 2
      have h4 : (L ^ 2 * ‖x n‖) ^ 2 ≤ (L ^ 2) ^ 2 :=
        pow_le_pow_left (by positivity) (mul_le_of_le_one_right (sq_nonneg L) (hx1 n).le) 2
      nlinarith
    have c : Tendsto (fun n => √(2 * L ^ 2 * (L ^ 2 - ‖T (x n)‖ ^ 2))) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := 2 * L ^ 2)).mul
        ((tendsto_const_nhds (x := L ^ 2)).sub (hn.pow 2)))
      rw [sub_self, mul_zero, Real.sqrt_zero] at h1
      exact h1
    exact squeeze_zero (fun n => norm_nonneg _) b c
  have hy2 : T (T y) = (L ^ 2) • y := by
    have h1 : Tendsto (fun n => T (T (T (x (φ n))) - (L ^ 2) • x (φ n))) atTop (𝓝 (T 0)) :=
      (T.continuous.tendsto 0).comp ((tendsto_zero_iff_norm_tendsto_zero.2 hd).comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun n => T (T (T (x (φ n))) - (L ^ 2) • x (φ n))) atTop (𝓝 (T (T y) - (L ^ 2) • y)) := by
      have h3 := ((T.continuous.tendsto _).comp ((T.continuous.tendsto y).comp hy)).sub (hy.const_smul (L ^ 2))
      refine h3.congr fun n => ?_
      show T (T (T (x (φ n)))) - (L ^ 2) • T (x (φ n)) = _
      rw [map_sub, map_smul]
    have h4 := tendsto_nhds_unique h2 h1
    rw [map_zero, sub_eq_zero] at h4
    exact h4
  have hyn : ‖y‖ = L := tendsto_nhds_unique hy.norm (hn.comp hφ.tendsto_atTop)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by rw [hyn]; exact hLp)
  by_cases hw : T y + L • y = 0
  · exact ⟨-L, y, hy0, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hw⟩
  · refine ⟨L, T y + L • y, hw, ?_⟩
    rw [map_add, map_smul, hy2, smul_add, smul_smul, sq, add_comm]

/-- 完全性（定理・重）：固有空間の和の直交補空間は 0 -/
theorem eigen_complete [CompleteSpace H] {T : H →L[ℝ] H} (hc : IsCompactOperator T)
    (hs : ∀ x y, (inner (T x) y : ℝ) = inner x (T y)) {g : H} (hg : ∀ (m : ℝ) (v : H), T v = m • v → (inner v g : ℝ) = 0) :
    g = 0 := by
  let W : Submodule ℝ H :=
    { carrier := {g | ∀ (m : ℝ) (v : H), T v = m • v → (inner v g : ℝ) = 0}
      zero_mem' := fun m v _ => inner_zero_right v
      add_mem' := fun ha hb m v h => by rw [inner_add_right, ha m v h, hb m v h, add_zero]
      smul_mem' := fun c a ha m v h => by rw [real_inner_smul_right, ha m v h, mul_zero] }
  have hWc : IsClosed (W : Set H) := by
    have e : (W : Set H) = ⋂ (m : ℝ) (v : H) (_ : T v = m • v), {g | (inner v g : ℝ) = 0} := by
      ext g
      simp only [mem_iInter, mem_setOf_eq]
      rfl
    rw [e]
    exact isClosed_iInter fun m => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hWi : ∀ g ∈ W, T g ∈ W := fun g hg m v h => by
    show (inner v (T g) : ℝ) = 0
    rw [← hs, h, real_inner_smul_left, hg m v h, mul_zero]
  let S : W →L[ℝ] W := (T.comp W.subtypeL).codRestrict W fun x => hWi x x.2
  have hSc : IsCompactOperator S := (hc.comp_clm W.subtypeL).codRestrict (fun x => hWi x x.2) hWc
  have hSs : ∀ x y, (inner (S x) y : ℝ) = inner x (S y) := fun x y => hs x y
  have no : ∀ (m : ℝ) (v : W), S v = m • v → v = 0 := fun m v h => by
    have h1 : T (v : H) = m • (v : H) := congrArg Subtype.val h
    have h2 := v.2 m v h1
    exact Subtype.ext (inner_self_eq_zero.1 h2)
  have hS0 : S = 0 := by
    by_contra hn
    obtain ⟨m, v, hv, hv2⟩ := exists_eigen hSc hSs hn
    exact hv (no m v hv2)
  have h := no 0 ⟨g, hg⟩ (by rw [hS0, zero_smul]; rfl)
  exact congrArg Subtype.val h

end CFT.CompactSpec
