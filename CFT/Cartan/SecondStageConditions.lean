/-
  II.5 の段 5：2 段目の両立条件の数え上げ。

  * `solvable_iff`：2 段目の式 A(x)E + b(x, f) = 0 が解ける ⇔ すべての左核の元 w で w·b(x, f) = 0（両立条件）。
  * `Wv`：左核の 7 本の元。K₀〜K₃（捩れの行だけ）と、Hessian の捩れ 3 本 e_k(e_m B) − e_m(e_k B) = Σ br_x e_x B。
    B = 0、e_k B = 0 のとき w·b = 0 が自動的に成り立ち（`Wv_auto`）、一次独立（`Wv_li`）。
  * `leftker_finrank`：階数 12 なら左核は 9 次元。`cond_rank`：両立条件のうち独立なものは高々 2 本。
-/
import CFT.Cartan.SecondStageRankLocus
import CFT.Cartan.SecondStageSystem
import CFT.Cartan.TorsionLeftKernel

open scoped Matrix

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

theorem li_sub {ι V : Type*} [AddCommGroup V] [Module K V] {p : Submodule K V} {w : ι → V} (h : LinearIndependent K w) (m : ∀ s, w s ∈ p) :
    LinearIndependent K (fun s => (⟨w s, m s⟩ : p)) := LinearIndependent.of_comp p.subtype h

/-- 9 次元の空間からの線形写像が、一次独立な 7 本を 0 にするなら、像は高々 2 次元 -/
theorem rank_le_two {V M : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup M] [Module K M] (Φ : V →ₗ[K] M)
    {w : Fin 4 ⊕ Fin 3 → V} (li : LinearIndependent K w) (h : ∀ s, Φ (w s) = 0) (d : Module.finrank K V = 9) :
    Module.finrank K (LinearMap.range Φ) ≤ 2 := by
  have rn := LinearMap.finrank_range_add_finrank_ker Φ
  have sp : Submodule.span K (Set.range w) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact h s
  have c := Submodule.finrank_mono sp
  have cd : Fintype.card (Fin 4 ⊕ Fin 3) = 7 := by simp
  rw [finrank_span_eq_card li, cd] at c
  omega

/-- 左核の 7 本（定義）。0〜3 は捩れの行だけ、残りは Hessian の捩れ (0, 1), (0, 2), (1, 2) -/
def Wv (x : Fin 7 → K) : Fin 4 ⊕ Fin 3 → Row → K
  | .inl 0, .inl 2 => -((x 0 - x 2) ^ 4 * (x 1 - x 2) ^ 2)
  | .inl 0, .inl 4 => (x 0 - x 2) ^ 3 * (x 1 - x 2)
  | .inl 0, .inl 6 => (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 2
  | .inl 1, .inl 1 => (x 0 - x 2) ^ 5 * (x 1 - x 2)
  | .inl 1, .inl 5 => (x 0 - x 2) ^ 3 * (x 1 - x 2)
  | .inl 1, .inl 9 => 2 * (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 2
  | .inl 2, .inl 0 => -((x 0 - x 2) ^ 3)
  | .inl 2, .inl 8 => (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 3 * (x 1 - x 2) ^ 2
  | .inl 2, .inl 10 => (x 0 - x 1) ^ 4 * (x 0 - x 2) ^ 2
  | .inl 3, .inl 3 => (x 0 - x 2) ^ 3
  | .inl 3, .inl 7 => -((x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 5 * (x 1 - x 2) ^ 2)
  | .inl 3, .inl 11 => (x 0 - x 1) ^ 4 * (x 0 - x 2) ^ 3 * (x 1 - x 2)
  | .inr 0, .inl 0 => -(gA x / ((x 0 - x 1) ^ 5 * (x 0 - x 2)))
  | .inr 0, .inl 3 => -(gB x / ((x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 3))
  | .inr 0, .inl 6 => -(gC x / (2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 3))
  | .inr 0, .inl 9 => -(gD x / ((x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2))
  | .inr 0, .inr (0, 1) => 1
  | .inr 0, .inr (1, 0) => -1
  | .inr 1, .inl 1 => -(gA x / (2 * (x 0 - x 1) ^ 5))
  | .inr 1, .inl 4 => -(gB x / (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2))
  | .inr 1, .inl 7 => -(gC x / ((x 1 - x 2)))
  | .inr 1, .inl 10 => -(gD x / ((x 0 - x 2) ^ 2 * (x 1 - x 2)))
  | .inr 1, .inr (0, 2) => 1
  | .inr 1, .inr (2, 0) => -1
  | .inr 2, .inl 2 => -(gA x / (2 * (x 0 - x 1) ^ 4))
  | .inr 2, .inl 5 => -(gB x / (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2))
  | .inr 2, .inl 8 => -(gC x / ((x 0 - x 2)))
  | .inr 2, .inl 11 => -(gD x / ((x 0 - x 2) * (x 1 - x 2) ^ 2))
  | .inr 2, .inr (1, 2) => 1
  | .inr 2, .inr (2, 1) => -1
  | _, _ => 0

/-- 左核の元と式の積（定義） -/
def dt (w s : Row → K) : K := ∑ ρ, w ρ * s ρ

variable [CharZero K] [Algebra ℚ K]

omit [CharZero K] [Algebra ℚ K] in
theorem dcan {g D T : K} (hD : D ≠ 0) : g / D * (D * T) = g * T := by
  rw [← mul_assoc, div_mul_cancel₀ _ hD]

/-- L0j は e_0 B の短い式と等しい -/
theorem L0_eq {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    L0j (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = Lw (pt x f) 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  exact L0_jet _ _ _ _ _ _ _ _ E hp hq hr

/-- Hessian の捩れ：e_k(e_m B) − e_m(e_k B) = Σ_v (∂B/∂v)·[交換子の行] + Σ_x br_x e_x B -/
theorem hess_row (P : Pt K) (hr : P.p = P.q - P.r) (E : Fin 3 → Fin 4 → K) (k m : Fin 3) :
    Rw P E k m - Rw P E m k = (∑ v, GB P v * Tw P E k m v) + ∑ y, brw P k m y * Lw P y := by
  have h := hess_symm P hr (X P k) (X P m)
  have s : ∑ y, brw P k m y * Lw P y = ∑ v, GB P v * ∑ y, brw P k m y * X P y v := by
    simp only [Lw, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by ring
  have e : Rw P E k m - Rw P E m k = (∑ v, dGB P (X P k) v * X P m v - ∑ v, dGB P (X P m) v * X P k v)
      + ∑ v, GB P v * (DX P (X P k) (E k) m v - DX P (X P m) (E m) k v) := by
    unfold Rw
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, h, sub_self, zero_add, s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Tw
  ring

theorem WK_0 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inl 0)) (Sys x f E) = 0 := by
  have h := K0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  unfold dt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, Wv, Sys, nrow]
  linear_combination h

theorem WK_1 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inl 1)) (Sys x f E) = -(2 * x 5 * (x 0 - x 1) ^ 5 * (x 0 - x 2) ^ 3 * (x 1 - x 2)) * BjX x := by
  have h := K1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  unfold dt BjX
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, Wv, Sys, nrow]
  linear_combination h

theorem WK_2 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inl 2)) (Sys x f E) = x 4 * (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 4 * BjX x := by
  have h := K2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  unfold dt BjX
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, Wv, Sys, nrow]
  linear_combination h

theorem WK_3 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inl 3)) (Sys x f E) = x 3 * (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 3 * (2 * x 0 - x 1 - x 2) * (2 * x 0 ^ 2 - 2 * x 0 * x 1 - 2 * x 0 * x 2 - x 1 ^ 2 + 4 * x 1 * x 2 - x 2 ^ 2) * BjX x - (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 3 * (x 1 - x 2) * Lw (pt x f) 0 := by
  have h := K3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  rw [L0_eq hx] at h
  unfold dt BjX
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, Wv, Sys, nrow]
  linear_combination h

theorem WH_0 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inr 0)) (Sys x f E) = ∑ y, brw (pt x f) 0 1 y * Lw (pt x f) y := by
  have h := hess_row (pt x f) (show x 0 - x 1 = (x 0 - x 2) - (x 1 - x 2) by ring) E 0 1
  obtain ⟨hp, hq, hr⟩ := hx
  have t0 := Tl_010 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t1 := Tl_011 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t2 := Tl_012 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n0 := T_0 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n1 := T_3 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n2 := T_6 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n3 := T_9 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6] at h
  simp only [pt] at h
  rw [t0, t1, t2] at h
  have c : dt (Wv x (.inr 0)) (Sys x f E) = Rw (pt x f) E 0 1 - Rw (pt x f) E 1 0
      - (gA x / ((x 0 - x 1) ^ 5 * (x 0 - x 2)) * nrow x f E 0 + gB x / ((x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 3) * nrow x f E 3 + gC x / (2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 3) * nrow x f E 6 + gD x / ((x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2) * nrow x f E 9) := by
    unfold dt
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sum12, Fin.sum_univ_three, Wv, Sys]
    ring
  rw [c]
  simp only [nrow, pt]
  rw [h, n0, n1, n2, n3]
  have d0 : ((x 0 - x 1) ^ 5 * (x 0 - x 2) : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d1 : ((x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 3 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d2 : (2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 3 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d3 : ((x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2 : K) ≠ 0 := by
    simp [hp, hq, hr]
  rw [dcan d0, dcan d1, dcan d2, dcan d3]
  ring

theorem WH_1 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inr 1)) (Sys x f E) = ∑ y, brw (pt x f) 0 2 y * Lw (pt x f) y := by
  have h := hess_row (pt x f) (show x 0 - x 1 = (x 0 - x 2) - (x 1 - x 2) by ring) E 0 2
  obtain ⟨hp, hq, hr⟩ := hx
  have t0 := Tl_020 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t1 := Tl_021 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t2 := Tl_022 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n0 := T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n1 := T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n2 := T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n3 := T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6] at h
  simp only [pt] at h
  rw [t0, t1, t2] at h
  have c : dt (Wv x (.inr 1)) (Sys x f E) = Rw (pt x f) E 0 2 - Rw (pt x f) E 2 0
      - (gA x / (2 * (x 0 - x 1) ^ 5) * nrow x f E 1 + gB x / (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2) * nrow x f E 4 + gC x / ((x 1 - x 2)) * nrow x f E 7 + gD x / ((x 0 - x 2) ^ 2 * (x 1 - x 2)) * nrow x f E 10) := by
    unfold dt
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sum12, Fin.sum_univ_three, Wv, Sys]
    ring
  rw [c]
  simp only [nrow, pt]
  rw [h, n0, n1, n2, n3]
  have d0 : (2 * (x 0 - x 1) ^ 5 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d1 : (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d2 : ((x 1 - x 2) : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d3 : ((x 0 - x 2) ^ 2 * (x 1 - x 2) : K) ≠ 0 := by
    simp [hp, hq, hr]
  rw [dcan d0, dcan d1, dcan d2, dcan d3]
  ring

theorem WH_2 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    dt (Wv x (.inr 2)) (Sys x f E) = ∑ y, brw (pt x f) 1 2 y * Lw (pt x f) y := by
  have h := hess_row (pt x f) (show x 0 - x 1 = (x 0 - x 2) - (x 1 - x 2) by ring) E 1 2
  obtain ⟨hp, hq, hr⟩ := hx
  have t0 := Tl_120 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t1 := Tl_121 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t2 := Tl_122 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n0 := T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n1 := T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n2 := T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n3 := T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6] at h
  simp only [pt] at h
  rw [t0, t1, t2] at h
  have c : dt (Wv x (.inr 2)) (Sys x f E) = Rw (pt x f) E 1 2 - Rw (pt x f) E 2 1
      - (gA x / (2 * (x 0 - x 1) ^ 4) * nrow x f E 2 + gB x / (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2) * nrow x f E 5 + gC x / ((x 0 - x 2)) * nrow x f E 8 + gD x / ((x 0 - x 2) * (x 1 - x 2) ^ 2) * nrow x f E 11) := by
    unfold dt
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sum12, Fin.sum_univ_three, Wv, Sys]
    ring
  rw [c]
  simp only [nrow, pt]
  rw [h, n0, n1, n2, n3]
  have d0 : (2 * (x 0 - x 1) ^ 4 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d1 : (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2 : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d2 : ((x 0 - x 2) : K) ≠ 0 := by
    simp [hp, hq, hr]
  have d3 : ((x 0 - x 2) * (x 1 - x 2) ^ 2 : K) ≠ 0 := by
    simp [hp, hq, hr]
  rw [dcan d0, dcan d1, dcan d2, dcan d3]
  ring

/-- 種類：定理。B = 0、e_k B = 0 のとき、7 本の条件は E によらず自動的に成り立つ -/
theorem Wv_auto {x : Fin 7 → K} (hx : Dist x) (hB : BjX x = 0) {f : Fin 4 → K} (hL : ∀ k, Lw (pt x f) k = 0) (E : Fin 3 → Fin 4 → K)
    (s : Fin 4 ⊕ Fin 3) : dt (Wv x s) (Sys x f E) = 0 := by
  rcases s with i | i <;> fin_cases i
  · exact WK_0 hx f E
  · exact (WK_1 hx f E).trans (by rw [hB, mul_zero])
  · exact (WK_2 hx f E).trans (by rw [hB, mul_zero])
  · exact (WK_3 hx f E).trans (by rw [hB, hL, mul_zero, mul_zero, sub_zero])
  · exact (WH_0 hx f E).trans (Finset.sum_eq_zero fun y _ => by rw [hL, mul_zero])
  · exact (WH_1 hx f E).trans (Finset.sum_eq_zero fun y _ => by rw [hL, mul_zero])
  · exact (WH_2 hx f E).trans (Finset.sum_eq_zero fun y _ => by rw [hL, mul_zero])

theorem dt_add (w s t : Row → K) : dt w (fun ρ => s ρ + t ρ) = dt w s + dt w t := by
  unfold dt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => mul_add _ _ _

theorem Wv_AE {x : Fin 7 → K} (hx : Dist x) (E : Fin 3 → Fin 4 → K) (s : Fin 4 ⊕ Fin 3) : dt (Wv x s) (AE x E) = 0 := by
  have a : dt (Wv x s) (Sys x 0 E) = dt (Wv x s) (AE x E) + dt (Wv x s) (Sys x 0 0) := by
    rw [← dt_add]
    exact congrArg _ (funext fun ρ => Sys_affine hx 0 E ρ)
  have b : dt (Wv x s) (Sys x 0 E) = dt (Wv x s) (Sys x 0 0) := by
    rcases s with i | i <;> fin_cases i
    · exact (WK_0 hx 0 E).trans (WK_0 hx 0 0).symm
    · exact (WK_1 hx 0 E).trans (WK_1 hx 0 0).symm
    · exact (WK_2 hx 0 E).trans (WK_2 hx 0 0).symm
    · exact (WK_3 hx 0 E).trans (WK_3 hx 0 0).symm
    · exact (WH_0 hx 0 E).trans (WH_0 hx 0 0).symm
    · exact (WH_1 hx 0 E).trans (WH_1 hx 0 0).symm
    · exact (WH_2 hx 0 E).trans (WH_2 hx 0 0).symm
  rw [b] at a
  exact self_eq_add_left.mp a

omit [CharZero K] [Algebra ℚ K] in
/-- 種類：定理。7 本は一次独立 -/
theorem Wv_li {x : Fin 7 → K} (hx : Dist x) : LinearIndependent K (Wv x) := by
  obtain ⟨hp, hq, hr⟩ := hx
  rw [Fintype.linearIndependent_iff]
  intro g h
  have ev : ∀ ρ, ∑ s, g s * Wv x s ρ = 0 := fun ρ => by
    have := congrFun h ρ
    rwa [Finset.sum_apply] at this
  have r0 : g (.inr 0) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv] using ev (.inr (0, 1))
  have r1 : g (.inr 1) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv] using ev (.inr (0, 2))
  have r2 : g (.inr 2) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv] using ev (.inr (1, 2))
  have k0 : g (.inl 0) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv, r0, r1, r2, hp, hq, hr] using ev (.inl 2)
  have k1 : g (.inl 1) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv, r0, r1, r2, hp, hq, hr] using ev (.inl 1)
  have k2 : g (.inl 2) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv, r0, r1, r2, hp, hq, hr] using ev (.inl 0)
  have k3 : g (.inl 3) = 0 := by simpa [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, Wv, r0, r1, r2, hp, hq, hr] using ev (.inl 3)
  intro s
  rcases s with i | i <;> fin_cases i
  exacts [k0, k1, k2, k3, r0, r1, r2]

/-! ### 左核と両立条件 -/

omit [CharZero K] [Algebra ℚ K] in
theorem dt_smul_add (a : K) (w w' s : Row → K) : dt (a • w + w') s = a * dt w s + dt w' s := by
  unfold dt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by
    show (a * w ρ + w' ρ) * s ρ = _
    ring

omit [CharZero K] [Algebra ℚ K] in
/-- 係数行列の左核（定義） -/
def LK (x : Fin 7 → K) : Submodule K (Row → K) := LinearMap.ker (Amat x)ᵀ.mulVecLin

omit [CharZero K] [Algebra ℚ K] in
theorem mem_LK {x : Fin 7 → K} {w : Row → K} : w ∈ LK x ↔ ∀ c, dt w (fun ρ => Amat x ρ c) = 0 := by
  have e : ∀ c, ((Amat x)ᵀ *ᵥ w) c = dt w (fun ρ => Amat x ρ c) := fun c => by
    show ∑ ρ, Amat x ρ c * w ρ = ∑ ρ, w ρ * Amat x ρ c
    exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
  constructor
  · intro h c
    rw [← e]
    exact congrFun (LinearMap.mem_ker.mp h) c
  · intro h
    exact LinearMap.mem_ker.mpr (funext fun c => (e c).trans (h c))

theorem Wv_mem {x : Fin 7 → K} (hx : Dist x) (s : Fin 4 ⊕ Fin 3) : Wv x s ∈ LK x := mem_LK.mpr fun _ => Wv_AE hx _ s

/-- 種類：定理。階数 12 なら左核は 9 次元 -/
theorem leftker_finrank {x : Fin 7 → K} (hx : Dist x) (hD : Dlt x ≠ 0) : Module.finrank K (LK x) = 9 := by
  have rn := LinearMap.finrank_range_add_finrank_ker (Amat x)ᵀ.mulVecLin
  have rk : Module.finrank K (LinearMap.range (Amat x)ᵀ.mulVecLin) = 12 := (Matrix.rank_transpose (Amat x)).trans ((rank_iff hx).mpr hD)
  have dm : Module.finrank K (Row → K) = 21 := by simp
  rw [rk, dm] at rn
  unfold LK
  omega

/-- 両立条件：左核の元 w に、f ↦ w·b(x, f) を対応させる（定義）。f は e_k B = 0 をみたすもの -/
def cond (x : Fin 7 → K) : LK x →ₗ[K] ({f : Fin 4 → K // ∀ k, Lw (pt x f) k = 0} → K) where
  toFun := fun w f => dt w (Sys x f 0)
  map_add' := fun w w' => funext fun f => by
    have := dt_smul_add 1 (w : Row → K) w' (Sys x f 0)
    rw [one_smul, one_mul] at this
    exact this
  map_smul' := fun a w => funext fun f => by
    have := dt_smul_add a (w : Row → K) 0 (Sys x f 0)
    rw [add_zero] at this
    refine this.trans ?_
    show _ + dt 0 _ = a * _
    unfold dt
    simp

theorem cond_apply (x : Fin 7 → K) (w : LK x) (f : {f : Fin 4 → K // ∀ k, Lw (pt x f) k = 0}) :
    cond x w f = dt (w : Row → K) (Sys x f 0) := rfl

/-- 7 本に対応する条件は 0 -/
theorem cond_Wv {x : Fin 7 → K} (hx : Dist x) (hB : BjX x = 0) (s : Fin 4 ⊕ Fin 3) : cond x ⟨Wv x s, Wv_mem hx s⟩ = 0 := by
  funext f
  rw [cond_apply, Pi.zero_apply]
  exact Wv_auto hx hB f.2 0 s

/-- 種類：定理。λ が相異なり、B = 0、Δ ≠ 0 の点では、e_k B = 0 をみたす f の上の関数として
一次独立な両立条件は高々 2 本 -/
theorem cond_rank {x : Fin 7 → K} (hx : Dist x) (hB : BjX x = 0) (hD : Dlt x ≠ 0) : Module.finrank K (LinearMap.range (cond x)) ≤ 2 :=
  rank_le_two (cond x) (li_sub (Wv_li hx) (Wv_mem hx)) (cond_Wv hx hB) (leftker_finrank hx hD)

/-- 種類：定理。2 段目の式が解ける ⇔ すべての左核の元で両立条件が成り立つ -/
theorem solvable_iff {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) :
    (∃ E, ∀ ρ, Sys x f E ρ = 0) ↔ ∀ w ∈ LK x, dt w (Sys x f 0) = 0 := by
  have wA : ∀ w ∈ LK x, ∀ E, dt w (AE x E) = 0 := fun w hw E => by
    have h := mem_LK.mp hw
    have e : dt w (AE x E) = ∑ c, dt w (fun ρ => Amat x ρ c) * E c.1 c.2 := by
      unfold dt
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Amat_mulVec]
      show w ρ * ∑ c, Amat x ρ c * E c.1 c.2 = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
    rw [e]
    exact Finset.sum_eq_zero fun c _ => by rw [h c, zero_mul]
  constructor
  · rintro ⟨E, hE⟩ w hw
    have a : dt w (Sys x f E) = dt w (AE x E) + dt w (Sys x f 0) := by
      rw [← dt_add]
      exact congrArg _ (funext fun ρ => Sys_affine hx f E ρ)
    rw [wA w hw, zero_add] at a
    rw [← a]
    exact Finset.sum_eq_zero fun ρ _ => by rw [hE, mul_zero]
  · intro h
    set U := LinearMap.range (Amat x).mulVecLin
    have hU : (fun ρ => -Sys x f 0 ρ) ∈ U := by
      by_contra n
      obtain ⟨φ, φ0, φU⟩ := Submodule.exists_dual_map_eq_bot_of_nmem n inferInstance
      set w : Row → K := fun ρ => φ (fun j => if ρ = j then 1 else 0)
      have rep : ∀ s : Row → K, φ s = dt w s := fun s => by
        rw [LinearMap.pi_apply_eq_sum_univ φ s]
        exact Finset.sum_congr rfl fun ρ _ => mul_comm (s ρ) (w ρ)
      have hw : w ∈ LK x := mem_LK.mpr fun c => by
        rw [← rep]
        have m : (fun ρ => Amat x ρ c) ∈ U := ⟨Pi.single c 1, by
          funext ρ
          simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        have := Submodule.mem_map_of_mem (f := φ) m
        rw [φU] at this
        exact (Submodule.mem_bot K).mp this
      refine φ0 ?_
      rw [rep]
      have := h w hw
      unfold dt at this ⊢
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← this]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    obtain ⟨z, hz⟩ := hU
    refine ⟨fun k j => z (k, j), fun ρ => ?_⟩
    rw [Sys_affine hx, ← Amat_mulVec]
    have := congrFun hz ρ
    show (Amat x *ᵥ z) ρ + _ = 0
    rw [show (Amat x *ᵥ z) ρ = -Sys x f 0 ρ from this, neg_add_cancel]

end CFT.Cartan.Jet
