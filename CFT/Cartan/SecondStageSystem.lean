/-
  II.5 の段 3（続き）：21 本の式は E について一次で、係数は x だけで決まる（`Sys_affine`）。
-/
import CFT.Cartan.SecondStageSystemDefs
import CFT.Cartan.SecondStageJetTorsionC

open scoped Matrix

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

theorem aff_0 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 0 = AE x E (.inl 0) + nrow x f 0 0 := by
  simp only [nrow]
  rw [nN_0, nN_0]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_1 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 1 = AE x E (.inl 1) + nrow x f 0 1 := by
  simp only [nrow]
  rw [nN_1, nN_1]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_2 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 2 = AE x E (.inl 2) + nrow x f 0 2 := by
  simp only [nrow]
  rw [nN_2, nN_2]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_3 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 3 = AE x E (.inl 3) + nrow x f 0 3 := by
  simp only [nrow]
  rw [nN_3, nN_3]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_4 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 4 = AE x E (.inl 4) + nrow x f 0 4 := by
  simp only [nrow]
  rw [nN_4, nN_4]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_5 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 5 = AE x E (.inl 5) + nrow x f 0 5 := by
  simp only [nrow]
  rw [nN_5, nN_5]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_6 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 6 = AE x E (.inl 6) + nrow x f 0 6 := by
  simp only [nrow]
  rw [nN_6, nN_6]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_7 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 7 = AE x E (.inl 7) + nrow x f 0 7 := by
  simp only [nrow]
  rw [nN_7, nN_7]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_8 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 8 = AE x E (.inl 8) + nrow x f 0 8 := by
  simp only [nrow]
  rw [nN_8, nN_8]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_9 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 9 = AE x E (.inl 9) + nrow x f 0 9 := by
  simp only [nrow]
  rw [nN_9, nN_9]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_10 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 10 = AE x E (.inl 10) + nrow x f 0 10 := by
  simp only [nrow]
  rw [nN_10, nN_10]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem aff_11 (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 11 = AE x E (.inl 11) + nrow x f 0 11 := by
  simp only [nrow]
  rw [nN_11, nN_11]
  simp only [NN, ptK, AE, Pi.zero_apply]
  ring

theorem affR_00 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 0 = (∑ j, cL x 0 j * E 0 j) + Rw (pt x f) 0 0 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 0 v = DX (pt x f) (X (pt x f) 0) 0 0 v + DX (pt x 0) 0 (E 0) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 0 v) + Rw (pt x f) 0 0 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 0 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_01 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 1 = (∑ j, cL x 1 j * E 0 j) + Rw (pt x f) 0 0 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 1 v = DX (pt x f) (X (pt x f) 0) 0 1 v + DX (pt x 0) 0 (E 0) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 1 v) + Rw (pt x f) 0 0 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 1 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_02 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 2 = (∑ j, cL x 2 j * E 0 j) + Rw (pt x f) 0 0 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 2 v = DX (pt x f) (X (pt x f) 0) 0 2 v + DX (pt x 0) 0 (E 0) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 2 v) + Rw (pt x f) 0 0 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 2 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_10 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 0 = (∑ j, cL x 0 j * E 1 j) + Rw (pt x f) 0 1 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 0 v = DX (pt x f) (X (pt x f) 1) 0 0 v + DX (pt x 0) 0 (E 1) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 0 v) + Rw (pt x f) 0 1 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 0 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_11 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 1 = (∑ j, cL x 1 j * E 1 j) + Rw (pt x f) 0 1 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 1 v = DX (pt x f) (X (pt x f) 1) 0 1 v + DX (pt x 0) 0 (E 1) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 1 v) + Rw (pt x f) 0 1 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 1 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_12 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 2 = (∑ j, cL x 2 j * E 1 j) + Rw (pt x f) 0 1 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 2 v = DX (pt x f) (X (pt x f) 1) 0 2 v + DX (pt x 0) 0 (E 1) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 2 v) + Rw (pt x f) 0 1 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 2 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_20 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 0 = (∑ j, cL x 0 j * E 2 j) + Rw (pt x f) 0 2 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 0 v = DX (pt x f) (X (pt x f) 2) 0 0 v + DX (pt x 0) 0 (E 2) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 0 v) + Rw (pt x f) 0 2 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 0 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_21 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 1 = (∑ j, cL x 1 j * E 2 j) + Rw (pt x f) 0 2 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 1 v = DX (pt x f) (X (pt x f) 2) 0 1 v + DX (pt x 0) 0 (E 2) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 1 v) + Rw (pt x f) 0 2 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 1 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

theorem affR_22 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 2 = (∑ j, cL x 2 j * E 2 j) + Rw (pt x f) 0 2 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 2 v = DX (pt x f) (X (pt x f) 2) 0 2 v + DX (pt x 0) 0 (E 2) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 2 v) + Rw (pt x f) 0 2 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 2 v)
    ring
  rw [s]
  congr 1
  rw [Fin.sum_univ_seven, GB3, GB4, GB5, GB6]
  simp only [DX, pt, ptK, cL, Fin.sum_univ_four, Pi.zero_apply]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  simp only [inv_eq_one_div]
  first
    | (field_simp; ring)
    | field_simp
    | (ring_nf; field_simp; ring)

/-- 種類：定理。21 本の式は E について一次で、係数は x だけで決まる -/
theorem Sys_affine {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) (ρ : Row) :
    Sys x f E ρ = AE x E ρ + Sys x f 0 ρ := by
  rcases ρ with i | ⟨k, m⟩
  · fin_cases i
    · exact aff_0 x f E
    · exact aff_1 x f E
    · exact aff_2 x f E
    · exact aff_3 x f E
    · exact aff_4 x f E
    · exact aff_5 x f E
    · exact aff_6 x f E
    · exact aff_7 x f E
    · exact aff_8 x f E
    · exact aff_9 x f E
    · exact aff_10 x f E
    · exact aff_11 x f E
  · fin_cases k <;> fin_cases m
    · exact affR_00 hx f E
    · exact affR_01 hx f E
    · exact affR_02 hx f E
    · exact affR_10 hx f E
    · exact affR_11 hx f E
    · exact affR_12 hx f E
    · exact affR_20 hx f E
    · exact affR_21 hx f E
    · exact affR_22 hx f E

end CFT.Cartan.Jet
