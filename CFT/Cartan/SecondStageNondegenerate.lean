/-
  II.5（10 の続き）：添字の付けかえと、実の C2 枠が退化しないこと（R が整域で、実の点が R の元を分けるとき。まとめ）。

  1. `Frame.perm`・`C2_perm`：枠の添字を置換 σ で付けかえたものも枠で、C2 も保たれる（σ は三つの和と、二つずつの積の和を保つので、全部の置換でよい）。
  2. `coef_iff`：α, β, γ の k 番目が 0 ⇔ e_k λ₀ = e_k λ₁ = e_k λ₂ = 0。
  3. `one_zero`：λ が e_k 方向に動かないなら、どの実の点でも、残りの二つの方向のどちらかで e λ = 0。
     `two_zero`：λ が二つの方向に動かないなら、どの実の点でも、残りの方向でも e λ = 0。
     `eta_zero_real`：η = 0 なら、どの実の点でも、ある方向で e λ = 0。
  4. `c2_nondegenerate`：R が整域で、すべての実の点で 0 の元が 0 だけなら、C2 枠の α, β, γ, η はどれも 0 でない。
     「0 でない」は R の元として 0 でない（恒等的に 0 ではない）の意味で、各点で 0 でないという意味ではない。
     仮定は、連結な開集合の上の実解析関数の環などで成り立つ。C^∞(U) は整域でないので当てはまらない。
  断り：`c2_nondegenerate` には、仮定をみたす例を付けていない。4 の仮定をみたす C2 枠があるかは未解決（あれば、α, β, γ, η がどれも 0 でない）。
-/
import CFT.Cartan.SecondStageSpecial

namespace CFT.Cartan

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- 添字を σ で付けかえた枠（定義） -/
def Frame.perm (F : Frame R) (σ : Equiv.Perm (Fin 3)) : Frame R where
  e := fun i => F.e (σ i)
  Γ := fun i j k => F.Γ (σ i) (σ j) (σ k)
  metric := fun i j k => F.metric (σ i) (σ j) (σ k)
  torsion := fun k m f => (F.torsion (σ k) (σ m) f).trans
    (Equiv.sum_comp σ (fun x => (F.Γ x (σ m) (σ k) - F.Γ x (σ k) (σ m)) * F.e x f)).symm

namespace Jet

variable {F : Frame R} {lam : Fin 3 → R}

theorem perm_Riem (F : Frame R) (σ : Equiv.Perm (Fin 3)) (n j k m : Fin 3) : (F.perm σ).Riem n j k m = F.Riem (σ n) (σ j) (σ k) (σ m) := by
  have a := Equiv.sum_comp σ (fun x => F.Γ x (σ j) (σ m) * F.Γ (σ n) x (σ k) - F.Γ x (σ j) (σ k) * F.Γ (σ n) x (σ m))
  have b := Equiv.sum_comp σ (fun x => F.br (σ k) (σ m) x * F.Γ (σ n) (σ j) x)
  unfold Frame.Riem
  rw [← a, ← b]
  rfl

theorem perm_Ric (F : Frame R) (σ : Equiv.Perm (Fin 3)) (j m : Fin 3) : (F.perm σ).Ric j m = F.Ric (σ j) (σ m) := by
  unfold Frame.Ric
  rw [← Equiv.sum_comp σ (fun n => F.Riem n (σ j) n (σ m))]
  exact Finset.sum_congr rfl fun n _ => perm_Riem F σ n j n m

theorem perm_ricD (lam : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) : ricD (fun x => lam (σ x)) i j = ricD lam (σ i) (σ j) := by
  by_cases h : i = j
  · subst h
    simp only [ricD, if_true]
  · have h' : σ i ≠ σ j := fun e => h (σ.injective e)
    simp only [ricD, if_neg h, if_neg h']

theorem perm_nabla (F : Frame R) (lam : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) (k i j : Fin 3) :
    (F.perm σ).nablaRic (fun x => lam (σ x)) k i j = F.nablaRic lam (σ k) (σ i) (σ j) := by
  have a := Equiv.sum_comp σ (fun x => F.Γ x (σ i) (σ k) * ricD lam x (σ j))
  have b := Equiv.sum_comp σ (fun x => F.Γ x (σ j) (σ k) * ricD lam (σ i) x)
  unfold Frame.nablaRic
  rw [← a, ← b]
  simp only [perm_ricD]
  rfl

theorem perm_unit (H : C2 F lam) {i j : Fin 3} (h : i ≠ j) : IsUnit (lam i - lam j) := by
  have a := H.u01
  have b := H.u02
  have c := H.u12
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | exact a
    | exact b
    | exact c
    | exact (show IsUnit (lam 1 - lam 0) by rw [← neg_sub]; exact a.neg)
    | exact (show IsUnit (lam 2 - lam 0) by rw [← neg_sub]; exact b.neg)
    | exact (show IsUnit (lam 2 - lam 1) by rw [← neg_sub]; exact c.neg)

/-- 種類：定理（中）。C2 枠の添字を付けかえても C2 枠 -/
theorem C2_perm (H : C2 F lam) (σ : Equiv.Perm (Fin 3)) : C2 (F.perm σ) (fun x => lam (σ x)) := by
  have s1 : lam (σ 0) + lam (σ 1) + lam (σ 2) = lam 0 + lam 1 + lam 2 := by
    have := Equiv.sum_comp σ lam
    rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  have q1 : lam (σ 0) ^ 2 + lam (σ 1) ^ 2 + lam (σ 2) ^ 2 = lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    have := Equiv.sum_comp σ (fun x => lam x ^ 2)
    rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  have s2 : lam (σ 0) * lam (σ 1) + lam (σ 1) * lam (σ 2) + lam (σ 2) * lam (σ 0) = lam 0 * lam 1 + lam 1 * lam 2 + lam 2 * lam 0 := by
    have u2 : IsUnit (2 : R) := two_isUnit
    refine u2.mul_left_cancel ?_
    linear_combination (lam (σ 0) + lam (σ 1) + lam (σ 2) + (lam 0 + lam 1 + lam 2)) * s1 - q1
  refine ⟨fun j => ?_, fun j m h => ?_, fun k => ?_, fun k => ?_, fun k i j => ?_, ?_, ?_, ?_⟩
  · rw [perm_Ric]
    exact H.ric_diag (σ j)
  · rw [perm_Ric]
    exact H.ric_off _ _ fun e => h (σ.injective e)
  · show F.e (σ k) (lam (σ 0) + lam (σ 1) + lam (σ 2)) = 0
    rw [s1]
    exact H.sig1 (σ k)
  · show F.e (σ k) (lam (σ 0) * lam (σ 1) + lam (σ 1) * lam (σ 2) + lam (σ 2) * lam (σ 0)) = 0
    rw [s2]
    exact H.sig2 (σ k)
  · rw [perm_nabla, perm_nabla]
    exact H.codazzi _ _ _
  · exact perm_unit H fun e => absurd (σ.injective e) (by decide)
  · exact perm_unit H fun e => absurd (σ.injective e) (by decide)
  · exact perm_unit H fun e => absurd (σ.injective e) (by decide)

/-- (α, β, γ)（定義） -/
noncomputable def abc (F : Frame R) (lam : Fin 3 → R) : Fin 3 → R
  | 0 => alpha F lam
  | 1 => beta F lam
  | 2 => gamma F lam

/-- 種類：定理（中）。α, β, γ の k 番目が（点 ψ で）0 ⇔ λ は（点 ψ で）e_k 方向に動かない -/
theorem coef_iff (H : C2 F lam) {S : Type*} [CommRing S] (ψ : R →+* S) (k : Fin 3) : ψ (abc F lam k) = 0 ↔ ∀ i, ψ (F.e k (lam i)) = 0 := by
  have up := (H.u01).map ψ
  have uq := (H.u02).map ψ
  have ur := (H.u12).map ψ
  have e0 : F.e k (lam 0) = X (ptF F lam) k 0 := ekv H k 0
  have e1 : F.e k (lam 1) = X (ptF F lam) k 1 := ekv H k 1
  have e2 : F.e k (lam 2) = X (ptF F lam) k 2 := ekv H k 2
  constructor
  · intro h i
    have w : ∀ x : R, ψ (abc F lam k * x) = 0 := fun x => by rw [map_mul, h, zero_mul]
    fin_cases i
    · refine (congrArg ψ e0).trans ?_
      fin_cases k
      · refine (congrArg ψ ?_).trans (w (-((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 1 - lam 2))))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w (-((lam 0 - lam 1) * (lam 1 - lam 2) ^ 2)))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w ((lam 0 - lam 2) * (lam 1 - lam 2) ^ 2))
        simp only [X, ptF, abc]; ring
    · refine (congrArg ψ e1).trans ?_
      fin_cases k
      · refine (congrArg ψ ?_).trans (w ((lam 0 - lam 1) * (lam 0 - lam 2) ^ 2))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 1 - lam 2)))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w (-((lam 0 - lam 2) ^ 2 * (lam 1 - lam 2))))
        simp only [X, ptF, abc]; ring
    · refine (congrArg ψ e2).trans ?_
      fin_cases k
      · refine (congrArg ψ ?_).trans (w (-((lam 0 - lam 1) ^ 2 * (lam 0 - lam 2))))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w (-((lam 0 - lam 1) ^ 2 * (lam 1 - lam 2))))
        simp only [X, ptF, abc]; ring
      · refine (congrArg ψ ?_).trans (w ((lam 0 - lam 1) * (lam 0 - lam 2) * (lam 1 - lam 2)))
        simp only [X, ptF, abc]; ring
  · intro h
    have h0 : ψ (X (ptF F lam) k 0) = 0 := by rw [← e0]; exact h 0
    fin_cases k
    · refine ((up.mul uq).mul ur).mul_right_eq_zero.1 ?_
      rw [← map_mul, ← map_mul, ← map_mul, ← neg_eq_zero, ← map_neg, ← h0]
      refine congrArg ψ ?_
      simp only [X, ptF, abc]; ring
    · refine (up.mul (ur.pow 2)).mul_right_eq_zero.1 ?_
      rw [← map_pow, ← map_mul, ← map_mul, ← neg_eq_zero, ← map_neg, ← h0]
      refine congrArg ψ ?_
      simp only [X, ptF, abc]; ring
    · refine (uq.mul (ur.pow 2)).mul_right_eq_zero.1 ?_
      rw [← map_pow, ← map_mul, ← map_mul, ← h0]
      refine congrArg ψ ?_
      simp only [X, ptF, abc]; ring

/-- 環の中での形：k 番目が 0 ⇔ λ は e_k 方向に動かない -/
theorem coef_iff' (H : C2 F lam) (k : Fin 3) : abc F lam k = 0 ↔ ∀ i, F.e k (lam i) = 0 := coef_iff H (RingHom.id R) k

/-- 種類：定理（重・主）。λ が e_{σ2} 方向に動かないなら、どの実の点でも、e_{σ0} 方向か e_{σ1} 方向で e λ = 0 -/
theorem one_zero (H : C2 F lam) (σ : Equiv.Perm (Fin 3)) (h : abc F lam (σ 2) = 0) (φ : R →+* ℝ) :
    φ (abc F lam (σ 0)) = 0 ∨ φ (abc F lam (σ 1)) = 0 := by
  have H' := C2_perm H σ
  have h2 := (coef_iff' H (σ 2)).1 h
  have c : abc (F.perm σ) (fun x => lam (σ x)) 2 = 0 := (coef_iff' H' 2).2 fun i => h2 (σ i)
  have g := gamma_zero H' φ c
  have back : ∀ k, φ (abc (F.perm σ) (fun x => lam (σ x)) k) = 0 → φ (abc F lam (σ k)) = 0 := fun k hk =>
    (coef_iff H φ (σ k)).2 fun i => by
      have t := (coef_iff H' φ k).1 hk (σ.symm i)
      have t' : φ (F.e (σ k) (lam (σ (σ.symm i)))) = 0 := t
      rwa [Equiv.apply_symm_apply] at t'
  exact (mul_eq_zero.1 g).imp (back 0) (back 1)

/-- 種類：定理（重・主）。λ が e_{σ0} と e_{σ1} の方向に動かないなら、どの実の点でも e_{σ2} λ = 0 -/
theorem two_zero (H : C2 F lam) (σ : Equiv.Perm (Fin 3)) (h0 : abc F lam (σ 0) = 0) (h1 : abc F lam (σ 1) = 0) (φ : R →+* ℝ) :
    φ (abc F lam (σ 2)) = 0 := by
  have H' := C2_perm H σ
  have a : abc (F.perm σ) (fun x => lam (σ x)) 0 = 0 := (coef_iff' H' 0).2 fun i => (coef_iff' H (σ 0)).1 h0 (σ i)
  have b : abc (F.perm σ) (fun x => lam (σ x)) 1 = 0 := (coef_iff' H' 1).2 fun i => (coef_iff' H (σ 1)).1 h1 (σ i)
  have g : φ (abc (F.perm σ) (fun x => lam (σ x)) 2) = 0 := alpha_beta_zero H' φ a b
  refine (coef_iff H φ (σ 2)).2 fun i => ?_
  have t' : φ (F.e (σ 2) (lam (σ (σ.symm i)))) = 0 := (coef_iff H' φ 2).1 g (σ.symm i)
  rwa [Equiv.apply_symm_apply] at t'

/-- 種類：定理（重・主）。η = 0 の C2 枠では、どの実の点でも αβγ = 0 -/
theorem eta_zero_real (H : C2 F lam) (h : eta F lam = 0) (φ : R →+* ℝ) : φ (abc F lam 0) * φ (abc F lam 1) * φ (abc F lam 2) = 0 := by
  have e := congrArg φ (eta_zero H h)
  simp only [map_mul, map_add, map_sub, map_pow, map_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (N_pos (q := φ (ptF F lam).q) (pr0 H φ)).ne'

/-- 種類：定理（重・主、II.5）。R が整域で、すべての実の点で 0 の元が 0 だけのとき、C2 枠の α, β, γ, η はどれも 0 でない。
    つまり、固有値はどの方向にも本当に動き、η も消えない -/
theorem c2_nondegenerate [IsDomain R] (sep : ∀ a : R, (∀ φ : R →+* ℝ, φ a = 0) → a = 0) (H : C2 F lam) :
    alpha F lam ≠ 0 ∧ beta F lam ≠ 0 ∧ gamma F lam ≠ 0 ∧ eta F lam ≠ 0 := by
  obtain ⟨φ⟩ : Nonempty (R →+* ℝ) := by
    by_contra h
    exact one_ne_zero (sep 1 fun φ => absurd ⟨φ⟩ h)
  have three : ¬ ∀ k, abc F lam k = 0 := fun h => all_zero_real H φ (h 0) (h 1) (h 2)
  have two : ∀ σ : Equiv.Perm (Fin 3), abc F lam (σ 0) = 0 → abc F lam (σ 1) ≠ 0 := fun σ h0 h1 => by
    refine three fun k => ?_
    have h2 := sep _ (two_zero H σ h0 h1)
    obtain ⟨j, rfl⟩ := σ.surjective k
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have one : ∀ k, abc F lam k ≠ 0 := fun k hk => by
    have h : abc F lam ((Equiv.swap k 2) 2) = 0 := by rw [Equiv.swap_apply_right]; exact hk
    have m : abc F lam ((Equiv.swap k 2) 0) * abc F lam ((Equiv.swap k 2) 1) = 0 :=
      sep _ fun ψ => by
        rw [map_mul]
        exact mul_eq_zero.2 (one_zero H _ h ψ)
    rcases mul_eq_zero.1 m with m | m
    · refine two (Equiv.swap k 2 * Equiv.swap 1 2) ?_ ?_
      · exact m
      · exact h
    · refine two (Equiv.swap k 2 * Equiv.swap 0 1 * Equiv.swap 1 2) ?_ ?_
      · exact m
      · exact h
  refine ⟨one 0, one 1, one 2, fun h => ?_⟩
  have m : abc F lam 0 * abc F lam 1 * abc F lam 2 = 0 := sep _ fun ψ => by
    rw [map_mul, map_mul]
    exact eta_zero_real H h ψ
  rcases mul_eq_zero.1 m with m | m
  · rcases mul_eq_zero.1 m with m | m
    · exact one 0 m
    · exact one 1 m
  · exact one 2 m

end Jet

end CFT.Cartan

