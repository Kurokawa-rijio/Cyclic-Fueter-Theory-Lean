/-
  X.10-C（7）：三次の不変量は一つ。

  対称でトレースのない N×N 行列（N ≥ 3、N = 10 では 54 次元）の上で、SO(N) の作用 A ↦ RARᵀ で不変な三重線形形式 B は、
  対角の上で B(A, A, A) = c·tr(A³) の形に限る（`so_invariant_cubic`）。二次の場合は `so_invariant_form`（c·tr(A²)）。
  証明：A を対角化し、対角行列を P_i = E_ii − 1/N の和で書く。置換で不変なので B(P_i, P_j, P_k) は添字の一致の型だけで決まり、
  Σd_i = 0 から Σd_i³ の項だけが残る。
-/
import CFT.Unification.SphereIsotropy

namespace CFT.SphereVar

open Finset

variable {N : ℕ}

/-- 補題（中）：相異なる三つの添字を、相異なる三つの添字に移す置換 -/
theorem exists_perm3 {i j k i' j' k' : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k') :
    ∃ σ : Equiv.Perm (Fin N), σ i = i' ∧ σ j = j' ∧ σ k = k' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm hij hij'
  refine ⟨σ.trans (Equiv.swap (σ k) k'), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hik (σ.injective (h1.trans h))) hik'
  · rw [Equiv.trans_apply, h2]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hjk (σ.injective (h2.trans h))) hjk'
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- 補題（中）：Σd = 0 のときの和 -/
theorem sum_two_deltas {d : Fin N → ℝ} (h0 : ∑ i, d i = 0) (c0 c1 c2 : ℝ) (i j : Fin N) :
    ∑ k, d k * (c0 + c1 * (if k = i then 1 else 0) + c2 * (if k = j then 1 else 0)) = c1 * d i + c2 * d j := by
  have e : ∀ k, d k * (c0 + c1 * (if k = i then 1 else 0) + c2 * (if k = j then 1 else 0))
      = c0 * d k + c1 * (if k = i then d k else 0) + c2 * (if k = j then d k else 0) := fun k => by
    split_ifs <;> ring
  simp only [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h0, sum_ite_eq', sum_ite_eq', if_pos (mem_univ i),
    if_pos (mem_univ j)]
  ring

/-- 定理（重）：SO(N) で不変な三次の形式は c·tr(A³) だけ -/
theorem so_invariant_cubic (hN : 3 ≤ N)
    (B : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ)
    (hB : ∀ R : Matrix (Fin N) (Fin N) ℝ, R * R.transpose = 1 → R.det = 1 →
      ∀ A A' A'' : Matrix (Fin N) (Fin N) ℝ, A.transpose = A → A.trace = 0 → A'.transpose = A' → A'.trace = 0 →
        A''.transpose = A'' → A''.trace = 0 → B (R * A * R.transpose) (R * A' * R.transpose) (R * A'' * R.transpose) = B A A' A'') :
    ∃ c : ℝ, ∀ A : Matrix (Fin N) (Fin N) ℝ, A.transpose = A → A.trace = 0 → B A A A = c * (A * A * A).trace := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  let k₀ : Fin N := ⟨2, by omega⟩
  have h01 : i₀ ≠ j₀ := fun h => absurd (congrArg Fin.val h) (by norm_num [i₀, j₀])
  have h02 : i₀ ≠ k₀ := fun h => absurd (congrArg Fin.val h) (by norm_num [i₀, k₀])
  have h12 : j₀ ≠ k₀ := fun h => absurd (congrArg Fin.val h) (by norm_num [j₀, k₀])
  have hPs : ∀ d : Fin N → ℝ, (Matrix.diagonal d).transpose = Matrix.diagonal d := fun d => Matrix.diagonal_transpose d
  have hPt : ∀ i : Fin N, (Matrix.diagonal (pv i)).trace = 0 := by
    intro i
    rw [Matrix.trace_diagonal]
    unfold pv
    rw [sum_sub_distrib, sum_ite_eq' univ i, if_pos (mem_univ i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hN0, sub_self]
  let b : Fin N → Fin N → Fin N → ℝ := fun i j k => B (Matrix.diagonal (pv i)) (Matrix.diagonal (pv j)) (Matrix.diagonal (pv k))
  have hσ : ∀ (σ : Equiv.Perm (Fin N)) (i j k : Fin N), b (σ i) (σ j) (σ k) = b i j k := by
    intro σ i j k
    obtain ⟨U, hU, hUd⟩ := perm_conj σ
    obtain ⟨W, hW, hWd, hWU⟩ := fix_det i₀ hU
    show B (Matrix.diagonal (pv (σ i))) (Matrix.diagonal (pv (σ j))) (Matrix.diagonal (pv (σ k))) = _
    rw [← hUd i, ← hUd j, ← hUd k, ← hWU, ← hWU, ← hWU]
    exact hB W hW hWd _ _ _ (hPs _) (hPt i) (hPs _) (hPt j) (hPs _) (hPt k)
  set x := b i₀ i₀ i₀ with hx
  set y1 := b i₀ i₀ j₀ with hy1
  set y2 := b i₀ j₀ i₀ with hy2
  set y3 := b j₀ i₀ i₀ with hy3
  set z := b i₀ j₀ k₀ with hz
  -- 添字の一致の型だけで決まる
  have hb : ∀ i j k, b i j k = (z + (y1 - z) * (if j = i then 1 else 0))
      + ((y2 - z) + (x - y1 - y2 - y3 + 2 * z) * (if j = i then 1 else 0)) * (if k = i then 1 else 0)
      + (y3 - z) * (if k = j then 1 else 0) := by
    intro i j k
    by_cases hij : j = i
    · subst hij
      by_cases hk : k = j
      · subst hk
        have := hσ (Equiv.swap i₀ k) i₀ i₀ i₀
        rw [Equiv.swap_apply_left] at this
        simp only [if_true]
        rw [this]
        ring
      · obtain ⟨σ, s1, s2⟩ := exists_perm h01 (Ne.symm hk)
        have := hσ σ i₀ i₀ j₀
        rw [s1, s2] at this
        simp only [if_true, if_neg hk]
        rw [this]
        ring
    · by_cases hk : k = i
      · subst hk
        obtain ⟨σ, s1, s2⟩ := exists_perm h01 (Ne.symm hij)
        have := hσ σ i₀ j₀ i₀
        rw [s1, s2] at this
        simp only [if_true, if_neg hij, if_neg (Ne.symm hij)]
        rw [this]
        ring
      · by_cases hkj : k = j
        · subst hkj
          obtain ⟨σ, s1, s2⟩ := exists_perm h01 hij
          have := hσ σ j₀ i₀ i₀
          rw [s1, s2] at this
          simp only [if_true, if_neg hij]
          rw [this]
          ring
        · obtain ⟨σ, s1, s2, s3⟩ := exists_perm3 h01 h02 h12 (Ne.symm hij) (Ne.symm hk) (Ne.symm hkj)
          have := hσ σ i₀ j₀ k₀
          rw [s1, s2, s3] at this
          simp only [if_neg hij, if_neg hk, if_neg hkj]
          rw [this]
          ring
  refine ⟨x - y1 - y2 - y3 + 2 * z, fun A hA hAt => ?_⟩
  obtain ⟨U, d, hU, hAd⟩ := exists_diag hA
  have hU' : U.transpose * U = 1 := Matrix.mul_eq_one_comm.1 hU
  have d0 : ∑ i, d i = 0 := by
    rw [hAd, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.trace_diagonal] at hAt
    exact hAt
  -- 右辺
  have hR : (A * A * A).trace = ∑ i, d i * d i * d i := by
    have e : A * A * A = U * (Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d) * U.transpose := by
      rw [hAd]
      calc U * Matrix.diagonal d * U.transpose * (U * Matrix.diagonal d * U.transpose) * (U * Matrix.diagonal d * U.transpose)
          = U * Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal d * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hU', Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
  -- 左辺
  obtain ⟨W, hW, hWd, hWU⟩ := fix_det i₀ hU
  have hL : B A A A = B (Matrix.diagonal d) (Matrix.diagonal d) (Matrix.diagonal d) := by
    have t : (Matrix.diagonal d).trace = 0 := by rw [Matrix.trace_diagonal]; exact d0
    rw [hAd, ← hWU]
    exact hB W hW hWd _ _ _ (hPs _) t (hPs _) t (hPs _) t
  have hD : Matrix.diagonal d = ∑ i, d i • Matrix.diagonal (pv i) := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : p = q
    · simp only [if_pos h]
      unfold pv
      have e : ∀ i, d i * ((if p = i then 1 else 0) - 1 / (N : ℝ)) = (if p = i then d i else 0) - 1 / (N : ℝ) * d i := fun i => by
        split_ifs <;> ring
      simp only [e]
      rw [sum_sub_distrib, sum_ite_eq, if_pos (mem_univ p), ← mul_sum, d0, mul_zero, sub_zero]
    · simp only [if_neg h, mul_zero, sum_const_zero]
  have e3 : ∀ X Y, B X Y (Matrix.diagonal d) = ∑ k, d k * B X Y (Matrix.diagonal (pv k)) := fun X Y => by
    rw [hD, map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have e2 : ∀ X Z, B X (Matrix.diagonal d) Z = ∑ j, d j * B X (Matrix.diagonal (pv j)) Z := fun X Z => by
    rw [hD, map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have e1 : ∀ Y Z, B (Matrix.diagonal d) Y Z = ∑ i, d i * B (Matrix.diagonal (pv i)) Y Z := fun Y Z => by
    rw [hD, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  set w := x - y1 - y2 - y3 + 2 * z with hw
  have f3 : ∀ i j, B (Matrix.diagonal (pv i)) (Matrix.diagonal (pv j)) (Matrix.diagonal d)
      = ((y2 - z) + w * (if j = i then 1 else 0)) * d i + (y3 - z) * d j := fun i j => by
    rw [e3, ← sum_two_deltas d0 (z + (y1 - z) * (if j = i then 1 else 0))]
    exact sum_congr rfl fun k _ => congrArg (d k * ·) (hb i j k)
  have f2 : ∀ i, B (Matrix.diagonal (pv i)) (Matrix.diagonal d) (Matrix.diagonal d) = w * (d i * d i) + (y3 - z) * ∑ j, d j * d j := fun i => by
    rw [e2]
    simp only [f3]
    have e : ∀ j, d j * (((y2 - z) + w * (if j = i then 1 else 0)) * d i + (y3 - z) * d j)
        = d j * ((y2 - z) * d i + (w * d i) * (if j = i then 1 else 0) + 0 * (if j = i then 1 else 0)) + (y3 - z) * (d j * d j) := fun j => by
      ring
    simp only [e]
    rw [sum_add_distrib, sum_two_deltas d0, ← mul_sum]
    ring
  rw [hL, hR, e1]
  simp only [f2]
  have e : ∀ i, d i * (w * (d i * d i) + (y3 - z) * ∑ j, d j * d j) = w * (d i * d i * d i) + ((y3 - z) * ∑ j, d j * d j) * d i := fun i => by
    ring
  simp only [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, d0, mul_zero, add_zero]

end CFT.SphereVar

