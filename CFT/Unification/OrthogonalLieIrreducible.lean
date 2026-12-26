/-
  X.10（1）：so(n) の作用での既約性（Lie 環の段）。

  A_ab = E_ab − E_ba（so(n) の生成子）の交換子 [A_ab, S] で不変な部分空間 W を考える。
  * n ≥ 3 の対称トレースレス行列：S ≠ 0 なら、ある a ≠ b で S_ab ≠ 0 か S_aa ≠ S_bb。([A_ab,·]³ + [A_ab,·])S は (a, b) のブロックだけに残り、
    そこから E_aa − E_bb、E_ab + E_ba、さらにすべての生成元が出る（`symmTraceless_lie_irreducible`）。
  * 長方形の行列：A_ab X と X A_cd を重ねると、一つの成分だけが残る（`rect_lie_irreducible`）。
  直交群 O(n) の鏡映は使わない。だから SO(4) × SO(6) の Lie 環 so(4) ⊕ so(6) だけで既約であることが言える。
-/
import CFT.Unification.RepresentationIrreducibility

namespace CFT.OrthLie

open Matrix CFT.Ellipsoid54 CFT.RepresentationIrreducibility

set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- 補題（中）：A_ab を左から掛けた成分 -/
theorem skew_mul (a b : ι) (S : Matrix ι κ ℝ) (i : ι) (j : κ) :
    (pairSkew a b * S) i j = (if i = a then S b j else 0) - (if i = b then S a j else 0) := by
  rw [Matrix.mul_apply]
  simp only [pairSkew, Matrix.sub_apply, E_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : i = a <;> simp [h]
  · by_cases h : i = b <;> simp [h]

/-- 補題（中）：A_ab を右から掛けた成分 -/
theorem mul_skew (a b : ι) (S : Matrix κ ι ℝ) (i : κ) (j : ι) :
    (S * pairSkew a b) i j = (if j = b then S i a else 0) - (if j = a then S i b else 0) := by
  rw [Matrix.mul_apply]
  simp only [pairSkew, Matrix.sub_apply, E_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : j = b <;> simp [h]
  · by_cases h : j = a <;> simp [h]

theorem skew_trans (a b : ι) : (pairSkew a b)ᵀ = -pairSkew a b := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, pairSkew_apply, pairSkew_apply]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : j = a <;> by_cases h4 : j = b <;> simp [h1, h2, h3, h4]

/-- [A_ab, S]（定義） -/
def ad (a b : ι) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ := pairSkew a b * S - S * pairSkew a b

theorem ad_apply (a b : ι) (S : Matrix ι ι ℝ) (i j : ι) :
    ad a b S i j = (if i = a then S b j else 0) - (if i = b then S a j else 0)
      - ((if j = b then S i a else 0) - (if j = a then S i b else 0)) := by
  unfold ad
  rw [Matrix.sub_apply, skew_mul, mul_skew]

theorem ad_pairSym (a b : ι) (hab : a ≠ b) : ad a b (pairSym a b) = (2 : ℝ) • diagDiff a b := by
  have hba := hab.symm
  ext i j
  rw [ad_apply, Matrix.smul_apply, diagDiff_apply]
  simp only [pairSym_apply]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : j = a <;> by_cases h4 : j = b <;> simp_all <;> norm_num

theorem ad_diagDiff (a b : ι) (hab : a ≠ b) : ad a b (diagDiff a b) = (-2 : ℝ) • pairSym a b := by
  have hba := hab.symm
  ext i j
  rw [ad_apply, Matrix.smul_apply, pairSym_apply]
  simp only [diagDiff_apply]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : j = a <;> by_cases h4 : j = b <;> simp_all <;> norm_num

/-- 補題（中）：添字を動かす -/
theorem ad_move (a b c : ι) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : ad c a (pairSym a b) = pairSym c b := by
  have h1 := hab.symm
  have h2 := hca.symm
  have h3 := hcb.symm
  ext i j
  rw [ad_apply, pairSym_apply]
  simp only [pairSym_apply]
  by_cases k1 : i = a <;> by_cases k2 : i = b <;> by_cases k3 : i = c <;> by_cases k4 : j = a <;> by_cases k5 : j = b <;>
    by_cases k6 : j = c <;> simp_all

/-- 計算（重）：([A_ab,·]³ + [A_ab,·])S は (a, b) のブロックだけに残る -/
theorem ad_isolate (a b : ι) (hab : a ≠ b) {S : Matrix ι ι ℝ} (hS : Sᵀ = S) :
    ad a b (ad a b (ad a b S)) + ad a b S = (-6 * S a b) • diagDiff a b + (-3 * (S b b - S a a)) • pairSym a b := by
  have hs : ∀ i j, S j i = S i j := fun i j => congrFun (congrFun hS i) j
  have hba := hab.symm
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, diagDiff_apply, pairSym_apply, smul_eq_mul, smul_eq_mul]
  simp only [ad_apply]
  by_cases h1 : i = a
  · subst h1
    by_cases h3 : j = i
    · subst h3
      simp [hab, hba]
      linarith [hs j b]
    · by_cases h4 : j = b
      · subst h4
        simp [hab, hba]
        ring
      · have h3' : ¬i = j := fun h => h3 h.symm
        have h4' : ¬b = j := fun h => h4 h.symm
        simp [hab, hba, h3, h4, h3', h4']
  · by_cases h2 : i = b
    · subst h2
      by_cases h3 : j = a
      · subst h3
        simp [hab, hba]
        ring
      · by_cases h4 : j = i
        · subst h4
          simp [hab, hba]
          linarith [hs a j]
        · have h3' : ¬a = j := fun h => h3 h.symm
          have h4' : ¬i = j := fun h => h4 h.symm
          simp [hab, hba, h3, h4, h3', h4']
    · have h1' : ¬a = i := fun h => h1 h.symm
      have h2' : ¬b = i := fun h => h2 h.symm
      by_cases h3 : j = a
      · subst h3
        simp [hab, hba, h1, h2, h1', h2']
      · by_cases h4 : j = b
        · subst h4
          simp [hab, hba, h1, h2, h1', h2']
        · simp [hab, hba, h1, h2, h3, h4]

/-- 定理（重）：n ≥ 3 の対称トレースレス行列は、so(n) の作用で既約 -/
theorem symmTraceless_lie_irreducible (h3 : 3 ≤ Fintype.card ι) (W : Submodule ℝ (Matrix ι ι ℝ)) (hW : W ≤ symmTracelessSubmodule ι)
    (hinv : ∀ a b : ι, ∀ S ∈ W, ad a b S ∈ W) : W = ⊥ ∨ W = symmTracelessSubmodule ι := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  refine Or.inr (le_antisymm hW ?_)
  obtain ⟨S, hS, hne⟩ := (Submodule.ne_bot_iff W).1 h0
  have hsym := (hW hS).1
  have htr := (hW hS).2
  have hs : ∀ i j, S j i = S i j := fun i j => congrFun (congrFun hsym i) j
  -- 種になる組
  obtain ⟨a, b, hab, hseed⟩ : ∃ a b : ι, a ≠ b ∧ (S a b ≠ 0 ∨ S b b - S a a ≠ 0) := by
    by_contra hn
    push_neg at hn
    refine hne ?_
    have hc : 0 < Fintype.card ι := by omega
    have hd : ∀ i j, S i i = S j j := fun i j => by
      by_cases h : i = j
      · rw [h]
      · linarith [(hn i j h).2]
    have hz : ∀ i, S i i = 0 := fun i => by
      have e : S.trace = (Fintype.card ι : ℝ) * S i i := by
        unfold Matrix.trace
        simp only [Matrix.diag_apply]
        rw [Finset.sum_congr rfl fun j _ => hd j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [htr] at e
      exact (mul_eq_zero.1 e.symm).resolve_left (by exact_mod_cast hc.ne')
    ext i j
    by_cases h : i = j
    · subst h
      exact hz i
    · exact (hn i j h).1
  have hU : (2 * S a b) • diagDiff a b + (S b b - S a a) • pairSym a b ∈ W := by
    have h1 := hinv a b _ hS
    have h := W.smul_mem (-1 / 3) (W.add_mem (hinv a b _ (hinv a b _ h1)) h1)
    rw [ad_isolate a b hab hsym, smul_add, smul_smul, smul_smul] at h
    convert h using 3 <;> ring
  have adl : ∀ (a b : ι) (x y : ℝ) (P Q : Matrix ι ι ℝ), ad a b (x • P + y • Q) = x • ad a b P + y • ad a b Q := fun a b x y P Q => by
    unfold ad
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_sub]
    abel
  have hdd : diagDiff a b ∈ W := by
    have h2 := hinv a b _ hU
    rw [adl, ad_diagDiff a b hab, ad_pairSym a b hab, smul_smul, smul_smul] at h2
    set x := 2 * S a b
    set y := S b b - S a a
    have hxy : x ^ 2 + y ^ 2 ≠ 0 := by
      rcases hseed with h | h
      · have : 0 < x ^ 2 := by positivity
        positivity
      · have : 0 < y ^ 2 := by positivity
        positivity
    have h4 := W.smul_mem (x ^ 2 + y ^ 2)⁻¹ (W.add_mem (W.smul_mem x hU) (W.smul_mem (y / 2) h2))
    have e : x • (x • diagDiff a b + y • pairSym a b) + (y / 2) • ((x * -2) • pairSym a b + (y * 2) • diagDiff a b)
        = (x ^ 2 + y ^ 2) • diagDiff a b := by
      simp only [smul_add, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [e, smul_smul, inv_mul_cancel₀ hxy, one_smul] at h4
  have half : ∀ {c : ℝ} {P : Matrix ι ι ℝ}, c ≠ 0 → c • P ∈ W → P ∈ W := fun {c P} hc h => by
    have := W.smul_mem c⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hps : pairSym a b ∈ W := by
    have h := hinv a b _ hdd
    rw [ad_diagDiff a b hab] at h
    exact half (by norm_num) h
  have comm : ∀ p q : ι, pairSym p q = pairSym q p := fun p q => by
    unfold pairSym
    exact add_comm _ _
  have mv : ∀ p q r : ι, p ≠ q → r ≠ q → pairSym p q ∈ W → pairSym r q ∈ W := fun p q r hpq hrq h => by
    by_cases hr : r = p
    · rwa [hr]
    · have := hinv r p _ h
      rwa [ad_move p q r hpq hr hrq] at this
  have all : ∀ p q : ι, p ≠ q → pairSym p q ∈ W := fun p q hpq => by
    by_cases hpb : p = b
    · -- p = b
      by_cases hqa : q = a
      · rw [hpb, hqa, comm]
        exact hps
      · obtain h := mv a b q hab (fun h => hpq (by rw [hpb, h])) hps
        rw [hpb, comm]
        exact h
    · have h1 := mv a b p hab hpb hps
      rw [comm] at h1 ⊢
      by_cases hqb : q = b
      · rwa [hqb]
      · exact mv b p q (fun h => hpb h.symm) (fun h => hpq h.symm) h1
  refine symmTraceless_le_of_generators W a all fun p q hpq => ?_
  have h := hinv p q _ (all p q hpq)
  rw [ad_pairSym p q hpq] at h
  exact half (by norm_num) h

/-- 定理（重）：行も列も 3 以上の長方形の行列は、左からの so(m) と右からの so(n) の作用で既約 -/
theorem rect_lie_irreducible (h3 : 3 ≤ Fintype.card ι) (h3' : 3 ≤ Fintype.card κ) (W : Submodule ℝ (Matrix ι κ ℝ))
    (hl : ∀ a b : ι, ∀ X ∈ W, pairSkew a b * X ∈ W) (hr : ∀ c d : κ, ∀ X ∈ W, X * pairSkew c d ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  refine Or.inr (eq_top_iff.2 fun Y _ => ?_)
  obtain ⟨X, hX, hne⟩ := (Submodule.ne_bot_iff W).1 h0
  obtain ⟨a, c, hac⟩ : ∃ a c, X a c ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hne (Matrix.ext hn)
  have pick : ∀ {τ : Type _} [Fintype τ] [DecidableEq τ], 3 ≤ Fintype.card τ → ∀ a : τ, ∃ b d : τ, b ≠ a ∧ d ≠ a ∧ b ≠ d := by
    intro τ _ _ h a
    obtain ⟨b, d, e, hbd, hbe, hde⟩ := Fintype.two_lt_card_iff.1 (by omega : 2 < Fintype.card τ)
    by_cases h1 : b = a
    · exact ⟨d, e, fun h => hbd (by rw [h1, h]), fun h => hbe (by rw [h1, h]), hde⟩
    · by_cases h2 : d = a
      · exact ⟨b, e, h1, fun h => hde (by rw [h2, h]), hbe⟩
      · exact ⟨b, d, h1, h2, hbd⟩
  obtain ⟨b, d, hba, hda, hbd⟩ := pick h3 a
  obtain ⟨b', d', hba', hda', hbd'⟩ := pick h3' c
  -- 行 a だけを残す
  have row : ∀ Z : Matrix ι κ ℝ, pairSkew a b * (pairSkew a b * (pairSkew a d * (pairSkew a d * Z)))
      = Matrix.of fun i j => if i = a then Z a j else 0 := fun Z => by
    ext i j
    rw [Matrix.of_apply]
    simp only [skew_mul]
    have k1 := hba.symm
    have k2 := hda.symm
    have k3 := hbd.symm
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h4 : i = d <;> simp_all
  have col : ∀ Z : Matrix ι κ ℝ, Z * pairSkew c b' * pairSkew c b' * pairSkew c d' * pairSkew c d'
      = Matrix.of fun i j => if j = c then Z i c else 0 := fun Z => by
    ext i j
    rw [Matrix.of_apply]
    simp only [mul_skew]
    have k1 := hba'.symm
    have k2 := hda'.symm
    have k3 := hbd'.symm
    by_cases h1 : j = c <;> by_cases h2 : j = b' <;> by_cases h4 : j = d' <;> simp_all
  have hE : E a c ∈ W := by
    have h1 := hl a b _ (hl a b _ (hl a d _ (hl a d _ hX)))
    rw [row] at h1
    have h2 := hr c d' _ (hr c d' _ (hr c b' _ (hr c b' _ h1)))
    rw [col] at h2
    have h4 := W.smul_mem (X a c)⁻¹ h2
    convert h4 using 1
    ext i j
    rw [E_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hi : i = a <;> by_cases hj : j = c <;> simp [hi, hj, hac]
  have neg_mem' : ∀ {P : Matrix ι κ ℝ}, -P ∈ W → P ∈ W := fun {P} h => by simpa using W.neg_mem h
  have hE2 : ∀ i, E i c ∈ W := fun i => by
    by_cases hi : i = a
    · rwa [hi]
    · have h := hl i a _ hE
      convert h using 1
      ext p q
      rw [skew_mul, E_apply, E_apply, E_apply]
      have hi' : ¬a = i := fun h => hi h.symm
      by_cases h1 : p = i <;> by_cases h2 : p = a <;> by_cases h4 : q = c <;> simp_all
  have hE3 : ∀ i j, E i j ∈ W := fun i j => by
    by_cases hj : j = c
    · rw [hj]
      exact hE2 i
    · have h := hr c j _ (hE2 i)
      convert h using 1
      ext p q
      rw [mul_skew, E_apply, E_apply, E_apply]
      have hj' : ¬c = j := fun h => hj h.symm
      by_cases h1 : p = i <;> by_cases h2 : q = j <;> by_cases h4 : q = c <;> simp_all
  have e : Y = ∑ i, ∑ j, Y i j • E i j := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]) (by simp),
      Finset.sum_eq_single q (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  rw [e]
  exact W.sum_mem fun i _ => W.sum_mem fun j _ => W.smul_mem _ (hE3 i j)

end CFT.OrthLie
