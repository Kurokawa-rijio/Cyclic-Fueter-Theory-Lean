/-
  QG7c 二つの鞍点の間の橋・第2段 (b-2) (2026-11-22): 鎖の有限部分和の
  多変数ラプラシアン = 0

  命題帳 QG7c-2b-2: U_β の鎖の有限部分和 Σ_{k=-M}^{M} 1/(ρ²+(z-kβ)²)
  について、多変数ラプラシアン qg7bLap = 0 を示す。各項は中心
  a_k = (0,0,0,kβ) に対する 1/|x-a_k|² (qg7cInvSq) で、QG7c-2a により
  各項のラプラシアンは 0。有限和の 2 階微分の加法性
  (iteratedDeriv 2 の有限和への分配) を一般の 1 次元関数の補題として
  証明し、方向ごとに適用してから方向の和と項の和を交換する。
  さらに軸を外れた点では橋の結論 (スカラー曲率・バルク密度 = 0) も
  鎖の有限部分和に適用できることを示す (QG7c-1 の橋との組立て)。
  sympy で照合済み: 1 項のラプラシアン = 0、切片の 2 階微分の公式
  s''(0) = (6d²-2q)/(d²+q)³、有限鎖和のラプラシアン = 0 (数値)。
  定理 13 件、定義 2 件。
-/
import CFT.Quantum.QG7cMultivarHarmonic
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

/-- 有限和の 2 階反復微分は各項の 2 階反復微分の和。
    各項が t の近傍で微分可能で、その微分が t で微分可能なら成立する。-/
theorem qg7c_iteratedDeriv_two_finset_sum {ι : Type*} {S : Finset ι} {f : ι → ℝ → ℝ}
    {t : ℝ}
    (hd : ∀ k ∈ S, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (f k) s)
    (hd2 : ∀ k ∈ S, DifferentiableAt ℝ (deriv (f k)) t) :
    iteratedDeriv 2 (fun s => ∑ k ∈ S, f k s) t = ∑ k ∈ S, iteratedDeriv 2 (f k) t := by
  have hderiv_eq : deriv (fun s => ∑ k ∈ S, f k s)
      =ᶠ[𝓝 t] fun s => ∑ k ∈ S, deriv (f k) s := by
    filter_upwards [(Filter.eventually_all_finset S).mpr (fun k hk => hd k hk)] with s hs
    exact deriv_sum (fun k hk => hs k hk)
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, hderiv_eq.deriv_eq, deriv_sum hd2]
  apply Finset.sum_congr rfl
  intro k _
  rw [CFT.QG7b.qg7b_iteratedDeriv_two]

/-- 1/|y-a|² の切片は ((x i - a i)+t)² + (他の座標の 2 乗和) の逆数。-/
theorem qg7c_invSq_slice_eq {a x : Fin 4 → ℝ} (i : Fin 4) :
    (fun t => qg7cInvSq a (Function.update x i (x i + t)))
      = fun t => (((x i - a i) + t) ^ 2
        + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2)⁻¹ := by
  rw [qg7c_invSq_eq_affine, qg7c_affine_invSq_slice_eq i]
  funext t
  simp

/-- 1/|y-a|² の切片は x ≠ a なら 0 の近傍で微分可能。-/
theorem qg7c_invSq_slice_diff_near {a x : Fin 4 → ℝ} {i : Fin 4} (hx : x ≠ a) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ
      (fun s => qg7cInvSq a (Function.update x i (x i + s))) t := by
  have hr2 : 0 < ∑ j, (x j - a j) ^ 2 := qg7c_sum_sq_pos hx
  have hne : (x i - a i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0 := by
    rw [qg7c_sum_add_diff_singleton (d := fun j => x j - a j) i]
    exact ne_of_gt hr2
  have hcont : ContinuousAt
      (fun t => (x i - a i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) 0 := by
    fun_prop
  have hne' : ∀ᶠ t in 𝓝 0,
      (x i - a i + t) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0 :=
    hcont.eventually_ne (by simpa using hne)
  have heq : (fun s => qg7cInvSq a (Function.update x i (x i + s)))
      = fun s => (0 : ℝ) + 1 * (((x i - a i) + s) ^ 2
        + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2)⁻¹ := by
    rw [qg7c_invSq_eq_affine, qg7c_affine_invSq_slice_eq i]
  rw [heq]
  filter_upwards [hne'] with t ht
  exact (qg7c_affine_invSq_hasDerivAt (d := x i - a i)
    (q := ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) (c := 0) (k := 1) ht).differentiableAt

/-- 1/|y-a|² の切片の微分は x ≠ a なら 0 で微分可能。-/
theorem qg7c_invSq_slice_deriv_diffAt {a x : Fin 4 → ℝ} {i : Fin 4} (hx : x ≠ a) :
    DifferentiableAt ℝ
      (deriv (fun s => qg7cInvSq a (Function.update x i (x i + s)))) 0 := by
  have hr2 : 0 < ∑ j, (x j - a j) ^ 2 := qg7c_sum_sq_pos hx
  have hne : (x i - a i) ^ 2 + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2 ≠ 0 := by
    rw [qg7c_sum_add_diff_singleton (d := fun j => x j - a j) i]
    exact ne_of_gt hr2
  have heq : (fun s => qg7cInvSq a (Function.update x i (x i + s)))
      = fun s => (0 : ℝ) + 1 * (((x i - a i) + s) ^ 2
        + ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2)⁻¹ := by
    rw [qg7c_invSq_eq_affine, qg7c_affine_invSq_slice_eq i]
  rw [heq]
  exact qg7c_affine_invSq_deriv_differentiableAt (d := x i - a i)
    (q := ∑ j ∈ Finset.univ \ {i}, (x j - a j) ^ 2) (c := 0) (k := 1) hne

/-- 有限和の方向 2 階微分は各項の方向 2 階微分の和。-/
theorem qg7c_invSq_sum_dirDeriv2 {ι : Type*} {S : Finset ι} {a : ι → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} {i : Fin 4} (hx : ∀ k ∈ S, x ≠ a k) :
    CFT.QG7b.qg7bDirDeriv2 (fun y => ∑ k ∈ S, qg7cInvSq (a k) y) x i
      = ∑ k ∈ S, CFT.QG7b.qg7bDirDeriv2 (qg7cInvSq (a k)) x i := by
  show iteratedDeriv 2 (fun t => ∑ k ∈ S, qg7cInvSq (a k) (Function.update x i (x i + t))) 0
      = ∑ k ∈ S, iteratedDeriv 2
        (fun t => qg7cInvSq (a k) (Function.update x i (x i + t))) 0
  exact qg7c_iteratedDeriv_two_finset_sum
    (f := fun k t => qg7cInvSq (a k) (Function.update x i (x i + t)))
    (fun k hk => qg7c_invSq_slice_diff_near (hx k hk))
    (fun k hk => qg7c_invSq_slice_deriv_diffAt (hx k hk))

/-- 有限個の 1/|x-a|² の和の多変数ラプラシアンは 0 (x がどの中心とも異なれば)。-/
theorem qg7c_invSq_sum_lap_eq_zero {ι : Type*} {S : Finset ι} {a : ι → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hx : ∀ k ∈ S, x ≠ a k) :
    CFT.QG7b.qg7bLap (fun y => ∑ k ∈ S, qg7cInvSq (a k) y) x = 0 := by
  calc CFT.QG7b.qg7bLap (fun y => ∑ k ∈ S, qg7cInvSq (a k) y) x
      = ∑ i, ∑ k ∈ S, CFT.QG7b.qg7bDirDeriv2 (qg7cInvSq (a k)) x i := by
        simp only [CFT.QG7b.qg7bLap]
        exact Finset.sum_congr rfl fun i _ => qg7c_invSq_sum_dirDeriv2 hx
    _ = ∑ k ∈ S, ∑ i, CFT.QG7b.qg7bDirDeriv2 (qg7cInvSq (a k)) x i := Finset.sum_comm
    _ = ∑ k ∈ S, CFT.QG7b.qg7bLap (qg7cInvSq (a k)) x := by
        apply Finset.sum_congr rfl
        intro k _
        rfl
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact qg7c_invSq_lap_eq_zero (hx k hk)

/-- 鎖の中心 a_k = (0,0,0,kβ)。-/
noncomputable def qg7cChainCenter (β : ℝ) (k : ℤ) : Fin 4 → ℝ :=
  Function.update 0 3 ((k : ℝ) * β)

/-- 鎖の有限部分和 Σ_{k=-M}^{M} 1/(ρ²+(z-kβ)²)。-/
noncomputable def qg7cChainSum (β : ℝ) (M : ℕ) (y : Fin 4 → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) M, qg7cInvSq (qg7cChainCenter β k) y

/-- 鎖の項は 1/(ρ²+(z-kβ)²) の形 (ρ² = x₀²+x₁²+x₂²、z = x₃)。-/
theorem qg7c_chain_term_eq {β : ℝ} {k : ℤ} (y : Fin 4 → ℝ) :
    qg7cInvSq (qg7cChainCenter β k) y
      = ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3 - (k : ℝ) * β) ^ 2)⁻¹ := by
  have h0 : qg7cChainCenter β k 0 = 0 := by simp [qg7cChainCenter]
  have h1 : qg7cChainCenter β k 1 = 0 := by simp [qg7cChainCenter]
  have h2 : qg7cChainCenter β k 2 = 0 := by simp [qg7cChainCenter]
  have h3 : qg7cChainCenter β k 3 = (k : ℝ) * β := by simp [qg7cChainCenter]
  have hsum : (∑ j, (y j - qg7cChainCenter β k j) ^ 2)
      = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3 - (k : ℝ) * β) ^ 2 := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  simp only [qg7cInvSq]
  rw [hsum]

/-- 鎖の有限部分和の多変数ラプラシアンは 0 (x がどの中心とも異なれば)。-/
theorem qg7c_chain_sum_lap_eq_zero {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ}
    (hx : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, x ≠ qg7cChainCenter β k) :
    CFT.QG7b.qg7bLap (qg7cChainSum β M) x = 0 :=
  qg7c_invSq_sum_lap_eq_zero (S := Finset.Icc (-(M : ℤ)) M)
    (a := qg7cChainCenter β) hx

/-- 鎖の有限部分和の切片は、軸を外れた点では全体で微分可能。
    (hOff: 方向 i について、他の座標の 2 乗和がどの中心についても正。)-/
theorem qg7c_chain_sum_slice_differentiable {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hOff : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
      0 < ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2) :
    Differentiable ℝ (fun t => qg7cChainSum β M (Function.update x i (x i + t))) := by
  have hslice : (fun t => qg7cChainSum β M (Function.update x i (x i + t)))
      = fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          qg7cInvSq (qg7cChainCenter β k) (Function.update x i (x i + t)) := by
    funext t
    rfl
  rw [hslice]
  apply Differentiable.sum
  intro k hk
  have hq := hOff k hk
  have heq : (fun t => qg7cInvSq (qg7cChainCenter β k) (Function.update x i (x i + t)))
      = fun t => (0 : ℝ) + 1 * (((x i - qg7cChainCenter β k i) + t) ^ 2
        + ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2)⁻¹ := by
    rw [qg7c_invSq_eq_affine, qg7c_affine_invSq_slice_eq i]
  rw [heq]
  intro t
  exact (qg7c_affine_invSq_hasDerivAt (d := x i - qg7cChainCenter β k i)
    (q := ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2) (c := 0) (k := 1)
    (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hq))).differentiableAt

/-- 鎖の有限部分和の切片の微分は、軸を外れた点では 0 で微分可能。-/
theorem qg7c_chain_sum_slice_deriv_diffAt {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ} {i : Fin 4}
    (hOff : ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
      0 < ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2)
    (hx : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, x ≠ qg7cChainCenter β k) :
    DifferentiableAt ℝ
      (deriv (fun t => qg7cChainSum β M (Function.update x i (x i + t)))) 0 := by
  have hslice : (fun t => qg7cChainSum β M (Function.update x i (x i + t)))
      = fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          qg7cInvSq (qg7cChainCenter β k) (Function.update x i (x i + t)) := by
    funext t
    rfl
  have hderiv_eq : deriv (fun t => qg7cChainSum β M (Function.update x i (x i + t)))
      =ᶠ[𝓝 0] fun t => ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          deriv (fun s => qg7cInvSq (qg7cChainCenter β k)
            (Function.update x i (x i + s))) t := by
    rw [hslice]
    filter_upwards [(Filter.eventually_all_finset _).mpr (fun k hk =>
      qg7c_invSq_slice_diff_near (i := i) (hx k hk))] with t ht
    exact deriv_sum (fun k hk => ht k hk)
  rw [hderiv_eq.differentiableAt_iff]
  apply DifferentiableAt.sum
  intro k hk
  exact qg7c_invSq_slice_deriv_diffAt (hx k hk)

/-- 鎖の有限部分和は、中心を避けた点では正。-/
theorem qg7c_chain_sum_pos {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ}
    (hx : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, x ≠ qg7cChainCenter β k) :
    0 < qg7cChainSum β M x := by
  have hne : (Finset.Icc (-(M : ℤ)) M).Nonempty :=
    Finset.nonempty_Icc.mpr (neg_le_self (by exact_mod_cast Nat.zero_le M))
  show 0 < ∑ k ∈ Finset.Icc (-(M : ℤ)) M, qg7cInvSq (qg7cChainCenter β k) x
  apply Finset.sum_pos _ hne
  intro k hk
  have hr2 : 0 < ∑ j, (x j - qg7cChainCenter β k j) ^ 2 := qg7c_sum_sq_pos (hx k hk)
  simp only [qg7cInvSq]
  exact inv_pos.mpr hr2

/-- 鎖の有限部分和の橋: 軸を外れた点ではスカラー曲率は 0。-/
theorem qg7c_chain_sum_scalar_curv_zero {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ}
    (hx : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, x ≠ qg7cChainCenter β k)
    (hOff : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, ∀ i,
      0 < ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2) :
    qg7cScalarCurv (qg7cChainSum β M) x = 0 := by
  apply qg7c_scalar_curv_zero_of_harmonic
  · exact ne_of_gt (qg7c_chain_sum_pos hx)
  · intro i
    exact qg7c_chain_sum_slice_differentiable (fun k hk => hOff k hk i)
  · intro i
    exact qg7c_chain_sum_slice_deriv_diffAt (fun k hk => hOff k hk i) hx
  · exact qg7c_chain_sum_lap_eq_zero hx

/-- 鎖の有限部分和の橋: 軸を外れた点ではバルク密度は 0。-/
theorem qg7c_chain_sum_bulk_density_zero {β : ℝ} {M : ℕ} {x : Fin 4 → ℝ}
    (hx : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, x ≠ qg7cChainCenter β k)
    (hOff : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, ∀ i,
      0 < ∑ j ∈ Finset.univ \ {i}, (x j - qg7cChainCenter β k j) ^ 2) :
    qg7cBulkDensity (qg7cChainSum β M) x = 0 := by
  apply qg7c_bulk_density_zero_of_harmonic
  · exact ne_of_gt (qg7c_chain_sum_pos hx)
  · intro i
    exact qg7c_chain_sum_slice_differentiable (fun k hk => hOff k hk i)
  · intro i
    exact qg7c_chain_sum_slice_deriv_diffAt (fun k hk => hOff k hk i) hx
  · exact qg7c_chain_sum_lap_eq_zero hx

end CFT.QG7c
