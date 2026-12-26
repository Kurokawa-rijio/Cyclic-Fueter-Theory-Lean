import Mathlib

/-!
# sl₂ の表現のテンソル積の分解（角運動量の合成）

h, e, f が [h, e] = 2e、[h, f] = −2f、[e, f] = h をみたす作用素。カシミール C = h² + 2h + 4fe は、最高の重さ n の
既約表現の上で n(n + 2)（= 4j(j + 1)、n = 2j）。
最高の重さ a の既約表現 V と、最高の重さ b_q のベクトルから成る W について、V ⊗ W の基底を、C の固有ベクトルで明示的につくる：
重さ a + b_q − 2s（0 ≤ s ≤ min(a, b_q)）が一回ずつ、それぞれ a + b_q − 2s + 1 本。
-/

open TensorProduct

namespace CFT.Sl2Strings

variable {F : Type*} [Field F] [CharZero F]

/-- sl₂ の関係（定義） -/
structure Rep {V : Type*} [AddCommGroup V] [Module F V] (h e f : Module.End F V) : Prop where
  he : h * e - e * h = 2 * e
  hf : h * f - f * h = -(2 * f)
  ef : e * f - f * e = h

/-- カシミール（定義）。最高の重さ n の表現の上で n(n + 2) -/
def cas {V : Type*} [AddCommGroup V] [Module F V] (h e f : Module.End F V) : Module.End F V := h * h + 2 * h + 4 * (f * e)

/-- 最高の重さのベクトル（定義） -/
structure Prim {V : Type*} [AddCommGroup V] [Module F V] (h e : Module.End F V) (v : V) (n : ℕ) : Prop where
  ne : v ≠ 0
  hv : h v = (n : F) • v
  ev : e v = 0

section one
variable {V : Type*} [AddCommGroup V] [Module F V] {h e f : Module.End F V}

theorem two_app (w : V) : (2 : Module.End F V) w = (2 : F) • w := by
  rw [show (2 : Module.End F V) = algebraMap F (Module.End F V) 2 by simp [map_ofNat], Module.algebraMap_end_apply]

theorem four_app (w : V) : (4 : Module.End F V) w = (4 : F) • w := by
  rw [show (4 : Module.End F V) = algebraMap F (Module.End F V) 4 by simp [map_ofNat], Module.algebraMap_end_apply]

theorem Rep.h_f (R : Rep h e f) (v : V) : h (f v) = f (h v) - (2 : F) • f v := by
  have := LinearMap.congr_fun R.hf v
  simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.neg_apply] at this
  rw [sub_eq_iff_eq_add] at this
  rw [this, two_app]
  abel

theorem Rep.e_f (R : Rep h e f) (v : V) : e (f v) = f (e v) + h v := by
  have := LinearMap.congr_fun R.ef v
  simp only [LinearMap.sub_apply, LinearMap.mul_apply] at this
  rw [← this]; abel

theorem cas_apply (v : V) : cas h e f v = h (h v) + (2 : F) • h v + (4 : F) • f (e v) := by
  simp only [cas, LinearMap.add_apply, LinearMap.mul_apply, two_app, four_app]

/-- 補題（中）：C は f と交換する -/
theorem Rep.cas_f (R : Rep h e f) (v : V) : cas h e f (f v) = f (cas h e f v) := by
  simp only [cas_apply, R.h_f, R.e_f, map_add, map_sub, map_smul]
  module

theorem string_h (R : Rep h e f) {v : V} {n : ℕ} (P : Prim h e v n) (i : ℕ) :
    h ((f ^ i) v) = ((n : F) - 2 * i) • (f ^ i) v := by
  induction i with
  | zero => simpa using P.hv
  | succ i ih =>
    rw [pow_succ', LinearMap.mul_apply, R.h_f, ih, map_smul, ← sub_smul]
    congr 1; push_cast; ring

theorem string_e (R : Rep h e f) {v : V} {n : ℕ} (P : Prim h e v n) (i : ℕ) :
    e ((f ^ (i + 1)) v) = (((i : F) + 1) * ((n : F) - i)) • (f ^ i) v := by
  induction i with
  | zero => simp [R.e_f, P.ev, P.hv]
  | succ i ih =>
    rw [pow_succ', LinearMap.mul_apply, R.e_f, ih, map_smul, string_h R P, ← LinearMap.mul_apply, ← pow_succ', ← add_smul]
    congr 1; push_cast; ring

theorem string_cas (R : Rep h e f) {v : V} {n : ℕ} (P : Prim h e v n) (i : ℕ) :
    cas h e f ((f ^ i) v) = ((n : F) * (n + 2)) • (f ^ i) v := by
  induction i with
  | zero =>
    rw [pow_zero, LinearMap.one_apply, cas_apply, P.ev, P.hv, map_smul, P.hv, map_zero]
    module
  | succ i ih => rw [pow_succ', LinearMap.mul_apply, R.cas_f, ih, map_smul]

theorem string_ne (R : Rep h e f) {v : V} {n : ℕ} (P : Prim h e v n) {i : ℕ} (hi : i ≤ n) : (f ^ i) v ≠ 0 := by
  induction i with
  | zero => simpa using P.ne
  | succ i ih =>
    intro H
    have k := string_e R P i
    rw [H, map_zero] at k
    have h1 : ((i : F) + 1) * ((n : F) - i) ≠ 0 :=
      mul_ne_zero (Nat.cast_add_one_ne_zero i) (sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ i)))
    exact (smul_ne_zero h1 (ih (by omega))) k.symm

/-- 補題（中）：最高の重さが n で次元が n + 1 なら、C は n(n + 2) 倍 -/
theorem cas_scalar [FiniteDimensional F V] (R : Rep h e f) {v : V} {n : ℕ} (P : Prim h e v n) (hd : Module.finrank F V = n + 1) (w : V) :
    cas h e f w = ((n : F) * (n + 2)) • w := by
  have li : LinearIndependent F (fun i : Fin (n + 1) => (f ^ (i : ℕ)) v) :=
    Module.End.eigenvectors_linearIndependent' h (fun i : Fin (n + 1) => (n : F) - 2 * ((i : ℕ) : F))
      (fun i j hij => by
        have : ((i : ℕ) : F) = ((j : ℕ) : F) := by
          have h2 : (2 : F) ≠ 0 := two_ne_zero
          exact mul_left_cancel₀ h2 (sub_right_injective hij)
        exact Fin.ext (by exact_mod_cast this)) _
      (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (string_h R P i), string_ne R P (by omega)⟩)
  let b := basisOfLinearIndependentOfCardEqFinrank li (by rw [hd, Fintype.card_fin])
  have hb : ∀ i, b i = (f ^ (i : ℕ)) v := fun i => by simp [b]
  have : cas h e f = ((n : F) * (n + 2)) • (LinearMap.id : V →ₗ[F] V) := b.ext fun i => by
    rw [hb, string_cas R P]; rfl
  rw [this]; rfl

end one

/-! ### 同時の固有ベクトルの独立性 -/

/-- 補題（中）：三つの作用素の同時の固有ベクトルで、固有値の組がたがいに違うものは独立 -/
theorem joint_independent {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*} [Finite ι] (A B C : Module.End F V)
    (α β γ : ι → F) (y : ι → V) (hy : ∀ i, y i ≠ 0) (hA : ∀ i, A (y i) = α i • y i) (hB : ∀ i, B (y i) = β i • y i)
    (hC : ∀ i, C (y i) = γ i • y i) (hd : ∀ i j, α i = α j → β i = β j → γ i = γ j → i = j) : LinearIndependent F y := by
  classical
  have : ∃ t : F, ∀ i j, α i + t * β i + t ^ 2 * γ i = α j + t * β j + t ^ 2 * γ j → i = j := by
    let p : ι × ι → Polynomial F := fun q => Polynomial.C (α q.1 - α q.2) + Polynomial.C (β q.1 - β q.2) * Polynomial.X
      + Polynomial.C (γ q.1 - γ q.2) * Polynomial.X ^ 2
    have hf : (⋃ q : {q : ι × ι // q.1 ≠ q.2}, {t | (p q.1).IsRoot t}).Finite := by
      refine Set.finite_iUnion fun q => Polynomial.finite_setOf_isRoot fun h0 => q.2 ?_
      have c0 := congrArg (fun r => Polynomial.coeff r 0) h0
      have c1 := congrArg (fun r => Polynomial.coeff r 1) h0
      have c2 := congrArg (fun r => Polynomial.coeff r 2) h0
      simp [-map_sub, -Polynomial.C_sub, p, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, sub_eq_zero] at c0 c1 c2
      exact hd _ _ c0 c1 c2
    obtain ⟨t, ht⟩ := hf.infinite_compl.nonempty
    refine ⟨t, fun i j hij => ?_⟩
    by_contra hne
    refine ht (Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, ?_⟩)
    simp only [p, Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination hij
  obtain ⟨t, ht⟩ := this
  refine Module.End.eigenvectors_linearIndependent' (A + t • B + t ^ 2 • C) (fun i => α i + t * β i + t ^ 2 * γ i)
    (fun i j hij => ht i j hij) y fun i => ⟨Module.End.mem_eigenspace_iff.mpr ?_, hy i⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hA, hB, hC]
  module

/-! ### テンソル積 -/

section tensor
variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- 全体の作用素 A ⊗ 1 + 1 ⊗ B（定義） -/
noncomputable def tot (A : Module.End F V) (B : Module.End F W) : Module.End F (V ⊗[F] W) := A.rTensor W + B.lTensor V

theorem tot_tmul (A : Module.End F V) (B : Module.End F W) (v : V) (w : W) : tot A B (v ⊗ₜ w) = A v ⊗ₜ w + v ⊗ₜ B w := by
  simp [tot]

variable {hv ev fv : Module.End F V} {hw ew fw : Module.End F W}

theorem tot_rep (R : Rep hv ev fv) (S : Rep hw ew fw) : Rep (tot hv hw) (tot ev ew) (tot fv fw) where
  he := TensorProduct.ext' fun v w => by
    have a := LinearMap.congr_fun R.he v
    have b := LinearMap.congr_fun S.he w
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_mul, LinearMap.add_apply] at a b ⊢
    simp only [tot_tmul, map_add]
    rw [sub_eq_iff_eq_add] at a b
    rw [a, b]
    simp only [add_tmul, tmul_add]
    abel
  hf := TensorProduct.ext' fun v w => by
    have a := LinearMap.congr_fun R.hf v
    have b := LinearMap.congr_fun S.hf w
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_mul, LinearMap.add_apply, LinearMap.neg_apply] at a b ⊢
    simp only [tot_tmul, map_add]
    rw [sub_eq_iff_eq_add] at a b
    rw [a, b]
    simp only [add_tmul, tmul_add, neg_tmul, tmul_neg]
    abel
  ef := TensorProduct.ext' fun v w => by
    have a := LinearMap.congr_fun R.ef v
    have b := LinearMap.congr_fun S.ef w
    simp only [LinearMap.sub_apply, LinearMap.mul_apply] at a b ⊢
    simp only [tot_tmul, map_add]
    rw [← a, ← b]
    simp only [sub_tmul, tmul_sub]
    abel

theorem tmul_ne {v : V} {w : W} (h1 : v ≠ 0) (h2 : w ≠ 0) : v ⊗ₜ[F] w ≠ 0 := by
  intro h0
  have h1' := mt (Module.forall_dual_apply_eq_zero_iff F v).mp h1
  have h2' := mt (Module.forall_dual_apply_eq_zero_iff F w).mp h2
  push_neg at h1' h2'
  obtain ⟨φ, hφ⟩ := h1'
  obtain ⟨ψ, hψ⟩ := h2'
  have := congrArg (TensorProduct.lift ((LinearMap.mul F F).compl₁₂ φ ψ)) h0
  simp [hφ, hψ] at this

/-- 合成の係数（定義）：c_j = (−1)^j (a − s + j)! (b − j)!/(j! (s − j)!) -/
def coef (a b s j : ℕ) : F := (-1) ^ j * ((a - s + j).factorial * (b - j).factorial : ℕ) / (j.factorial * (s - j).factorial : ℕ)

theorem coef_ne (a b s j : ℕ) : (coef a b s j : F) ≠ 0 := by
  unfold coef
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_ <;>
    exact_mod_cast (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))

theorem coef_rec {a b s j : ℕ} (ha : s ≤ a) (hb : s ≤ b) (hj : j < s) :
    (coef a b s j : F) * (((s : F) - j) * ((a : F) - s + j + 1)) + coef a b s (j + 1) * (((j : F) + 1) * ((b : F) - j)) = 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold coef
  rw [show j + m + 1 + p - (j + m + 1) + j = p + j by omega, show j + m + 1 + p - (j + m + 1) + (j + 1) = (p + j) + 1 by omega,
    show j + m + 1 + q - j = (m + q) + 1 by omega, show j + m + 1 + q - (j + 1) = m + q by omega,
    show j + m + 1 - j = m + 1 by omega, show j + m + 1 - (j + 1) = m by omega]
  simp only [Nat.factorial_succ]
  have h1 : ((j.factorial : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((m.factorial : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h3 : ((m : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have h4 : ((j : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
  push_cast
  field_simp
  ring

/-- 最高の重さ a + b − 2s のベクトル（定義）：Σ_j c_j f^{s−j}x ⊗ f^j w -/
noncomputable def top (fv : Module.End F V) (fw : Module.End F W) (x : V) (w : W) (a b s : ℕ) : V ⊗[F] W :=
  ∑ j ∈ Finset.range (s + 1), (coef a b s j : F) • ((fv ^ (s - j)) x ⊗ₜ[F] (fw ^ j) w)

/-- 定理（重）：`top` は最高の重さ a + b − 2s のベクトル -/
theorem top_prim (R : Rep hv ev fv) (S : Rep hw ew fw) {x : V} {w : W} {a b s : ℕ} (P : Prim hv ev x a) (Q : Prim hw ew w b)
    (ha : s ≤ a) (hb : s ≤ b) : Prim (tot hv hw) (tot ev ew) (top fv fw x w a b s) (a + b - 2 * s) where
  ne := by
    have li : LinearIndependent F (fun j : Fin (s + 1) => (fv ^ (s - (j : ℕ))) x ⊗ₜ[F] (fw ^ (j : ℕ)) w) :=
      Module.End.eigenvectors_linearIndependent' (hv.rTensor W) (fun j : Fin (s + 1) => (a : F) - 2 * ((s - (j : ℕ) : ℕ) : F))
        (fun i j hij => by
          have : ((s - (i : ℕ) : ℕ) : F) = ((s - (j : ℕ) : ℕ) : F) := mul_left_cancel₀ (two_ne_zero (α := F)) (sub_right_injective hij)
          have h3 : s - (i : ℕ) = s - (j : ℕ) := by exact_mod_cast this
          exact Fin.ext (by omega)) _
        (fun j => ⟨Module.End.mem_eigenspace_iff.mpr (by rw [LinearMap.rTensor_tmul, string_h R P, smul_tmul']),
          tmul_ne (string_ne R P (by omega)) (string_ne S Q (by omega))⟩)
    intro h0
    rw [top, Finset.sum_range] at h0
    exact coef_ne a b s 0 (Fintype.linearIndependent_iff.mp li _ h0 0)
  hv := by
    rw [top, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s := by simpa [Nat.lt_succ_iff] using hj
    rw [map_smul, tot_tmul, string_h R P, string_h S Q, ← smul_tmul', tmul_smul, ← add_smul, smul_comm]
    congr 1
    rw [Nat.cast_sub hj', Nat.cast_sub (by omega)]
    push_cast; ring
  ev := by
    rw [top, map_sum]
    simp only [map_smul, tot_tmul, smul_add]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (fun j => (coef a b s j : F) • ((fv ^ (s - j)) x ⊗ₜ[F] ew ((fw ^ j) w)))]
    simp only [Nat.sub_self, pow_zero, LinearMap.one_apply, P.ev, Q.ev, zero_tmul, tmul_zero, smul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < s := by simpa using hj
    obtain ⟨m, hm⟩ : ∃ m, s - j = m + 1 := ⟨s - j - 1, by omega⟩
    have hm2 : s - (j + 1) = m := by omega
    have hs : (s : F) - j = m + 1 := by
      have : s = j + m + 1 := by omega
      rw [this]; push_cast; ring
    rw [hm, hm2, string_e R P, string_e S Q, ← smul_tmul', tmul_smul, smul_smul, smul_smul, ← add_smul]
    have k := coef_rec (F := F) ha hb hj'
    rw [hs] at k
    have e : (a : F) - s + j + 1 = a - m := by linear_combination (-1 : F) * hs
    rw [e] at k
    rw [k, zero_smul]

/-- 補題（中）：C_V ⊗ 1、1 ⊗ C_W は全体の f と交換するので、`top` の列の上で定数 -/
theorem top_cas (R : Rep hv ev fv) (S : Rep hw ew fw) {x : V} {w : W} {a b s : ℕ} (P : Prim hv ev x a) (Q : Prim hw ew w b) (i : ℕ) :
    (cas hv ev fv).rTensor W ((tot fv fw ^ i) (top fv fw x w a b s)) = ((a : F) * (a + 2)) • (tot fv fw ^ i) (top fv fw x w a b s) ∧
    (cas hw ew fw).lTensor V ((tot fv fw ^ i) (top fv fw x w a b s)) = ((b : F) * (b + 2)) • (tot fv fw ^ i) (top fv fw x w a b s) := by
  have c1 : ∀ z, (cas hv ev fv).rTensor W (tot fv fw z) = tot fv fw ((cas hv ev fv).rTensor W z) := fun z => by
    induction z with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul v w => simp only [tot_tmul, map_add, LinearMap.rTensor_tmul, R.cas_f]
  have c2 : ∀ z, (cas hw ew fw).lTensor V (tot fv fw z) = tot fv fw ((cas hw ew fw).lTensor V z) := fun z => by
    induction z with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul v w => simp only [tot_tmul, map_add, LinearMap.lTensor_tmul, S.cas_f]
  induction i with
  | zero =>
    constructor
    · rw [pow_zero, LinearMap.one_apply, top, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.rTensor_tmul, string_cas R P, ← smul_tmul', smul_comm]
    · rw [pow_zero, LinearMap.one_apply, top, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.lTensor_tmul, string_cas S Q, tmul_smul, smul_comm]
  | succ i ih =>
    rw [pow_succ', LinearMap.mul_apply, c1, c2, ih.1, ih.2, map_smul, map_smul]
    exact ⟨rfl, rfl⟩

/-- 添字（定義）：q、s ≤ min(a, b_q)、i ≤ a + b_q − 2s -/
abbrev Idx {Q : Type*} (a : ℕ) (b : Q → ℕ) : Type _ := Σ q : Q, Σ s : Fin (min a (b q) + 1), Fin (a + b q - 2 * s + 1)

theorem count (a b : ℕ) : ∑ s : Fin (min a b + 1), (a + b - 2 * (s : ℕ) + 1) = (a + 1) * (b + 1) := by
  have key : ∀ m c : ℕ, ∑ s ∈ Finset.range (m + 1), (m + (m + c) - 2 * s + 1) = (m + 1) * (m + c + 1) := fun m c => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have : ∀ s ∈ Finset.range (m + 1), (m + 1 + (m + 1 + c) - 2 * (s + 1) + 1) = (m + (m + c) - 2 * s + 1) := fun s _ => by omega
      rw [Finset.sum_congr rfl this, ih]
      simp only [Nat.mul_zero, Nat.sub_zero]
      ring
  rw [Fin.sum_univ_eq_sum_range (fun s => a + b - 2 * s + 1)]
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h, key]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h, show b + c + b = b + (b + c) by ring, key]
    ring

/-- 成分の最高の重さ n = a + b_q − 2s（定義） -/
def wt {Q : Type*} (a : ℕ) (b : Q → ℕ) (j : Idx a b) : ℕ := a + b j.1 - 2 * j.2.1

theorem idx_ext {Q : Type*} {a : ℕ} {b : Q → ℕ} (hb : Function.Injective b) (j j' : Idx a b) (h1 : b j.1 = b j'.1) (h2 : wt a b j = wt a b j')
    (h3 : (j.2.2 : ℕ) = (j'.2.2 : ℕ)) : j = j' := by
  obtain ⟨q, ⟨s, hs⟩, ⟨i, hi⟩⟩ := j
  obtain ⟨q', ⟨s', hs'⟩, ⟨i', hi'⟩⟩ := j'
  obtain rfl := hb h1
  simp only [wt] at h2 h3
  have : s = s' := by omega
  subst this
  subst h3
  rfl

theorem cas_inj (m n : ℕ) (hmn : (m : F) * (m + 2) = n * (n + 2)) : m = n := by
  have h1 : m * (m + 2) = n * (n + 2) := by exact_mod_cast hmn
  have h2 : (m + 1) ^ 2 = (n + 1) ^ 2 := by linarith [(by ring : (m + 1) ^ 2 = m * (m + 2) + 1), (by ring : (n + 1) ^ 2 = n * (n + 2) + 1)]
  have h3 := Nat.pow_left_injective two_ne_zero h2
  simp only at h3
  omega

/-- 基底のベクトル（定義） -/
noncomputable def vec {Q : Type*} (fv : Module.End F V) (fw : Module.End F W) (x : V) (a : ℕ) (w : Q → W) (b : Q → ℕ) (j : Idx a b) : V ⊗[F] W :=
  (tot fv fw ^ (j.2.2 : ℕ)) (top fv fw x (w j.1) a (b j.1) j.2.1)

theorem vec_prim (R : Rep hv ev fv) (S : Rep hw ew fw) {x : V} {a : ℕ} (P : Prim hv ev x a) {Q : Type*} {w : Q → W} {b : Q → ℕ}
    (Pw : ∀ q, Prim hw ew (w q) (b q)) (j : Idx a b) :
    Prim (tot hv hw) (tot ev ew) (top fv fw x (w j.1) a (b j.1) j.2.1) (wt a b j) :=
  top_prim R S P (Pw j.1) (by have := j.2.1.2; omega) (by have := j.2.1.2; omega)

theorem vec_independent (R : Rep hv ev fv) (S : Rep hw ew fw) {x : V} {a : ℕ} (P : Prim hv ev x a) {Q : Type*} [Finite Q] {w : Q → W} {b : Q → ℕ}
    (hb : Function.Injective b) (Pw : ∀ q, Prim hw ew (w q) (b q)) : LinearIndependent F (vec fv fw x a w b) := by
  have T := tot_rep R S
  refine joint_independent ((cas hw ew fw).lTensor V) (cas (tot hv hw) (tot ev ew) (tot fv fw)) (tot hv hw)
    (fun j => (b j.1 : F) * (b j.1 + 2)) (fun j => (wt a b j : F) * (wt a b j + 2)) (fun j => (wt a b j : F) - 2 * ((j.2.2 : ℕ) : F)) _
    (fun j => string_ne T (vec_prim R S P Pw j) (Nat.lt_succ_iff.mp j.2.2.2))
    (fun j => (top_cas R S P (Pw j.1) _).2) (fun j => string_cas T (vec_prim R S P Pw j) _) (fun j => string_h T (vec_prim R S P Pw j) _) ?_
  intro j j' h1 h2 h3
  have k2 := cas_inj _ _ h2
  refine idx_ext hb j j' (cas_inj _ _ h1) k2 ?_
  simp only [k2] at h3
  have h5 : ((j.2.2 : ℕ) : F) = ((j'.2.2 : ℕ) : F) := mul_left_cancel₀ (two_ne_zero (α := F)) (sub_right_injective h3)
  exact_mod_cast h5

theorem card_idx {Q : Type*} [Fintype Q] (a : ℕ) (b : Q → ℕ) : Fintype.card (Idx a b) = (a + 1) * ∑ q, (b q + 1) := by
  rw [Finset.mul_sum, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.card_sigma, ← count a (b q)]
  simp only [Fintype.card_fin]

/-- 定理（重・主）：V（最高の重さ a、次元 a + 1）と W（最高の重さ b_q のベクトル、次元の和 Σ(b_q + 1)、b_q はたがいに違う）について、
    V ⊗ W には、全体のカシミールの固有ベクトルから成る基底がある：固有値は n(n + 2)、n = a + b_q − 2s（s ≤ min(a, b_q)）で、
    それぞれ n + 1 本 -/
theorem decomposition [FiniteDimensional F V] [FiniteDimensional F W] (R : Rep hv ev fv) (S : Rep hw ew fw) {x : V} {a : ℕ} (P : Prim hv ev x a)
    (hV : Module.finrank F V = a + 1) {Q : Type*} [Fintype Q] [Nonempty Q] {w : Q → W} {b : Q → ℕ} (hb : Function.Injective b)
    (Pw : ∀ q, Prim hw ew (w q) (b q)) (hW : Module.finrank F W = ∑ q, (b q + 1)) :
    ∃ B : Basis (Idx a b) F (V ⊗[F] W), ∀ j,
      cas (tot hv hw) (tot ev ew) (tot fv fw) (B j) = ((wt a b j : F) * (wt a b j + 2)) • B j := by
  have li := vec_independent (fv := fv) (fw := fw) R S P hb Pw
  have hc : Fintype.card (Idx a b) = Module.finrank F (V ⊗[F] W) := by
    rw [Module.finrank_tensorProduct, hV, hW, card_idx]
  haveI : Nonempty (Idx a b) := ⟨⟨Classical.arbitrary Q, 0, 0⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li hc, fun j => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact string_cas (tot_rep R S) (vec_prim R S P Pw j) _

end tensor

end CFT.Sl2Strings
