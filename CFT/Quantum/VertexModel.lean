/-
  XV.13 の部品（B）：`VertexWeight` の仮定をみたす具体的な作用素。

  空間は ℤ →₀ ℂ[x_{i,n}]（i = 0, 1, 2）。番号 0 の作用素は、ℤ の番号 t ごとの数 z + t·（電荷）をかける。
  U_s は「x_{i,n} を x_{i,n} − c_i u^n に置きかえ、u^d の係数に E_{d−s} をかけて足し、t を 1 増やす」作用素で、
  E は exp(Σ_{n>0} y_n z^n/n) の係数である（頂点作用素の代数的な形）。任意の電荷 A, B, D で仮定をみたす（`vertex_model`）。
  範囲：片方の向きだけ。頂点作用素の作り方は、よく知られたものである。
-/
import CFT.Quantum.VertexWeight
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option maxHeartbeats 1000000

namespace CFT.VertM -- 再++

open CFT.Vir CFT.GravC CFT.VertW Finset

/-- 多項式の空間（略記） -/
abbrev R := MvPolynomial (Fin 3 × ℕ) ℂ

/-- 指数関数の係数（定義） -/
noncomputable def e (y : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => ((m : ℂ) + 1)⁻¹ • ∑ k : Fin (m + 1), y (k + 1) * e y (m - k)
termination_by m => m
decreasing_by omega

/-- 負の番号では 0 とした係数（定義） -/
noncomputable def E (y : ℕ → R) (d : ℤ) : R := if d < 0 then 0 else e y d.toNat

theorem E_neg (y : ℕ → R) {d : ℤ} (h : d < 0) : E y d = 0 := if_pos h

theorem E_rec (y : ℕ → R) (d : ℤ) (M : ℕ) (h : d ≤ M) :
    (d : ℂ) • E y d = ∑ k ∈ range M, y (k + 1) * E y (d - (k + 1)) := by
  rcases le_or_lt d 0 with hd | hd
  · rw [sum_eq_zero (fun k _ => by rw [E_neg y (by omega), mul_zero])]
    rcases hd.lt_or_eq with hd | rfl
    · rw [E_neg y hd, smul_zero]
    · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨(d - 1).toNat, by omega⟩
    have hs : range (m + 1) ⊆ range M := range_subset.mpr (by omega)
    rw [← sum_subset hs (fun k _ hk => by
      have := mt mem_range.mpr hk
      rw [E_neg y (by omega), mul_zero])]
    have e1 : E y (m + 1) = e y (m + 1) := by
      unfold E
      rw [if_neg (by omega), show ((m : ℤ) + 1).toNat = m + 1 by omega]
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [e1, e, smul_smul, sum_range]
    push_cast
    rw [mul_inv_cancel₀ hm, one_smul]
    refine sum_congr rfl fun k _ => ?_
    have hk := k.2
    unfold E
    rw [if_neg (by omega), show ((m : ℤ) + 1 - ((k : ℕ) + 1)).toNat = m - k by omega]

/-- y_n = Σ_i c_i x_{i,n}（定義） -/
noncomputable def yy (c : Fin 3 → ℂ) (n : ℕ) : R := ∑ i, c i • MvPolynomial.X (i, n)

theorem yy_deriv (c : Fin 3 → ℂ) (i : Fin 3) (n m : ℕ) :
    MvPolynomial.pderiv (i, n) (yy c m) = if m = n then MvPolynomial.C (c i) else 0 := by
  unfold yy
  rw [map_sum]
  simp only [Derivation.map_smul, MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
  by_cases h : m = n
  · subst h
    rw [if_pos rfl, sum_eq_single i (fun b _ hb => by rw [if_neg (fun h => hb h.1), smul_zero])
      (fun h => absurd (mem_univ i) h)]
    simp [MvPolynomial.smul_eq_C_mul]
  · rw [if_neg h]
    exact sum_eq_zero fun b _ => by rw [if_neg (fun h' => h h'.2), smul_zero]

theorem E_deriv (c : Fin 3 → ℂ) (i : Fin 3) (n : ℕ) (hn : 0 < n) :
    ∀ d : ℤ, MvPolynomial.pderiv (i, n) (E (yy c) d) = (c i / n) • E (yy c) (d - n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have main : ∀ N : ℕ, ∀ d : ℤ, d ≤ N → MvPolynomial.pderiv (i, n) (E (yy c) d) = (c i / n) • E (yy c) (d - n) := by
    intro N
    induction N with
    | zero =>
      intro d hd
      rw [E_neg _ (show d - n < 0 by omega), smul_zero]
      rcases (show d ≤ 0 by exact_mod_cast hd).lt_or_eq with h | rfl
      · rw [E_neg _ h, map_zero]
      · have : E (yy c) 0 = 1 := by unfold E; rw [if_neg (by omega)]; simp [e]
        rw [this, Derivation.map_one_eq_zero]
    | succ N ih =>
      intro d hd
      by_cases hdN : d ≤ N
      · exact ih d hdN
      have hd1 : (d : ℂ) ≠ 0 := by
        have : d ≠ 0 := by omega
        exact_mod_cast this
      have h1 := congrArg (MvPolynomial.pderiv (i, n)) (E_rec (yy c) d (N + 1 + n) (by push_cast at hd ⊢; omega))
      have h2 := E_rec (yy c) (d - n) (N + 1 + n) (by push_cast at hd ⊢; omega)
      rw [Derivation.map_smul, map_sum] at h1
      have t : ∀ k ∈ range (N + 1 + n), MvPolynomial.pderiv (i, n) (yy c (k + 1) * E (yy c) (d - (k + 1)))
          = (c i / n) • (yy c (k + 1) * E (yy c) (d - n - (k + 1)))
            + (if k = n - 1 then c i • E (yy c) (d - n) else 0) := fun k _ => by
        rw [Derivation.leibniz, ih (d - (k + 1)) (by push_cast at hd; omega), yy_deriv, smul_eq_mul, smul_eq_mul,
          show d - (k + 1) - (n : ℤ) = d - n - (k + 1) by ring, mul_smul_comm]
        congr 1
        by_cases hk : k + 1 = n
        · rw [if_pos hk, if_pos (by omega), show d - ((k : ℤ) + 1) = d - n by omega, mul_comm,
            MvPolynomial.smul_eq_C_mul]
        · rw [if_neg hk, if_neg (by omega), mul_zero]
      rw [sum_congr rfl t, sum_add_distrib, ← smul_sum, ← h2, sum_ite_eq' (range (N + 1 + n)) (n - 1),
        if_pos (mem_range.mpr (by omega))] at h1
      have h3 : (d : ℂ) • MvPolynomial.pderiv (i, n) (E (yy c) d) = (d : ℂ) • ((c i / n) • E (yy c) (d - n)) := by
        rw [h1, smul_smul, smul_smul, ← add_smul]
        congr 1
        push_cast
        field_simp
        ring
      exact smul_right_injective _ hd1 h3
  intro d
  exact main d.toNat d (by omega)

/-! ### 置きかえと係数 -/

open Polynomial in
/-- x_{i,n} ↦ x_{i,n} − c_i u^n（定義） -/
noncomputable def sg (c : Fin 3 → ℂ) : R →ₐ[ℂ] Polynomial R :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) - Polynomial.monomial i.2 (MvPolynomial.C (c i.1))

/-- u^d の係数に E_{d−s} をかけて足す（定義） -/
noncomputable def La (y : ℕ → R) (s : ℤ) : Polynomial R →ₗ[ℂ] R :=
  Polynomial.lsum fun d => LinearMap.mulLeft ℂ (E y (d - s))

theorem La_mono (y : ℕ → R) (s : ℤ) (d : ℕ) (r : R) : La y s (Polynomial.monomial d r) = E y (d - s) * r := by
  unfold La
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

theorem La_shift (y : ℕ → R) (s : ℤ) (n : ℕ) (r : R) (g : Polynomial R) :
    La y s (g * Polynomial.monomial n r) = r * La y (s - n) g := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, mul_add]
  | h_monomial d x =>
    rw [Polynomial.monomial_mul_monomial, La_mono, La_mono, show (d : ℤ) - (s - n) = ((d + n : ℕ) : ℤ) - s by push_cast; ring]
    ring

/-- 係数ごとの微分（定義） -/
noncomputable def mD (i : Fin 3 × ℕ) : Polynomial R →ₗ[ℂ] Polynomial R :=
  Polynomial.lsum fun d => ((Polynomial.monomial d).restrictScalars ℂ).comp (MvPolynomial.pderiv i).toLinearMap

theorem mD_mono (i : Fin 3 × ℕ) (d : ℕ) (r : R) :
    mD i (Polynomial.monomial d r) = Polynomial.monomial d (MvPolynomial.pderiv i r) := by
  unfold mD
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

theorem mD_mul (i : Fin 3 × ℕ) (n : ℕ) (r : R) (g : Polynomial R) :
    mD i (g * Polynomial.monomial n r) = mD i g * Polynomial.monomial n r
      + g * Polynomial.monomial n (MvPolynomial.pderiv i r) := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul, add_mul]; abel
  | h_monomial d x =>
    rw [Polynomial.monomial_mul_monomial, mD_mono, mD_mono, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial, ← map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1
    ring

theorem sg_deriv (c : Fin 3 → ℂ) (i : Fin 3 × ℕ) (f : R) : sg c (MvPolynomial.pderiv i f) = mD i (sg c f) := by
  induction f using MvPolynomial.induction_on with
  | h_C a =>
    have : sg c (MvPolynomial.C a) = Polynomial.monomial 0 (MvPolynomial.C a) := by
      unfold sg
      rw [MvPolynomial.aeval_C]
      rfl
    rw [this, mD_mono, MvPolynomial.pderiv_C, map_zero, map_zero]
  | h_add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | h_X p l hp =>
    have hX : sg c (MvPolynomial.X l) = Polynomial.monomial 0 (MvPolynomial.X l)
        - Polynomial.monomial l.2 (MvPolynomial.C (c l.1)) := by
      unfold sg
      rw [MvPolynomial.aeval_X]
      rfl
    have hd : sg c (MvPolynomial.pderiv i (MvPolynomial.X l)) = Polynomial.monomial 0 (MvPolynomial.pderiv i (MvPolynomial.X l)) := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs
      · rw [map_one]; rfl
      · rw [map_zero, map_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hp, hd, hX, mul_sub, map_sub,
      mD_mul, mD_mul, MvPolynomial.pderiv_C, map_zero, mul_zero, add_zero]
    ring

theorem La_deriv (c : Fin 3 → ℂ) (i : Fin 3) (n : ℕ) (hn : 0 < n) (s : ℤ) (g : Polynomial R) :
    MvPolynomial.pderiv (i, n) (La (yy c) s g) = La (yy c) s (mD (i, n) g) + (c i / n) • La (yy c) (s + n) g := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add, smul_add]; abel
  | h_monomial d x =>
    rw [mD_mono, La_mono, La_mono, La_mono, Derivation.leibniz, E_deriv c i n hn, smul_eq_mul, smul_eq_mul,
      show (d : ℤ) - (s + n) = d - s - n by ring, mul_smul_comm, mul_comm x]

/-- 振動子の部分の U_s（定義）。c' は置きかえの係数、c は指数の係数 -/
noncomputable def vo (c' c : Fin 3 → ℂ) (s : ℤ) : Module.End ℂ R := (La (yy c) s).comp (sg c').toLinearMap

theorem vo_apply (c' c : Fin 3 → ℂ) (s : ℤ) (f : R) : vo c' c s f = La (yy c) s (sg c' f) := rfl

theorem vo_op (c' c : Fin 3 → ℂ) (a b : Fin 3) (hab : c' a = c b) (n s : ℤ) (hn : n ≠ 0) (f : R) :
    op a b n (vo c' c s f) = vo c' c s (op a b n f) + c b • vo c' c (s + n) f := by
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have hX : sg c' (MvPolynomial.X (a, l)) = Polynomial.monomial 0 (MvPolynomial.X (a, l))
        - Polynomial.monomial l (MvPolynomial.C (c' a)) := by
      unfold sg
      rw [MvPolynomial.aeval_X]
      rfl
    simp only [op, if_neg (not_lt.mpr h.le), if_pos h, LinearMap.mulLeft_apply, vo_apply]
    rw [show (- -(l : ℤ)).toNat = l by omega, map_mul, hX, mul_comm (_ - _), mul_sub, map_sub, La_shift, La_shift, hab,
      MvPolynomial.smul_eq_C_mul, ← sub_eq_add_neg, Nat.cast_zero, sub_zero]
    ring
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = (l : ℤ) := ⟨n.toNat, by omega⟩
    have hl : 0 < l := by omega
    have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    simp only [op, if_pos h, LinearMap.smul_apply, Derivation.coeFn_coe, vo_apply, map_smul, Int.toNat_ofNat]
    rw [La_deriv c b l hl, sg_deriv, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp

theorem vo_fin (c' c : Fin 3 → ℂ) (f : R) : ∃ N : ℤ, ∀ s, N ≤ s → vo c' c s f = 0 := by
  refine ⟨(sg c' f).natDegree + 1, fun s hs => ?_⟩
  rw [vo_apply]
  unfold La
  rw [Polynomial.lsum_apply, Polynomial.sum_def]
  refine sum_eq_zero fun d hd => ?_
  have := Polynomial.le_natDegree_of_mem_supp d hd
  rw [LinearMap.mulLeft_apply, E_neg _ (by omega), zero_mul]

/-! ### 番号 0 の作用素を入れた空間 -/

/-- 空間（略記） -/
abbrev Sp := ℤ →₀ R

/-- 番号 0 では数 z をかける（定義） -/
noncomputable def mo (a b : Fin 3) (z : ℂ) (m : ℤ) : Module.End ℂ R := if m = 0 then z • 1 else op a b m

/-- 番号 0 の値が t ごとに q ずつ増える振動子（定義） -/
noncomputable def J (a b : Fin 3) (q : ℂ) (m : ℤ) : Module.End ℂ Sp :=
  Finsupp.lsum ℂ fun t : ℤ => (Finsupp.lsingle t).comp (mo a b (t * q) m)

theorem J_single (a b : Fin 3) (q : ℂ) (m t : ℤ) (f : R) :
    J a b q m (Finsupp.single t f) = Finsupp.single t (mo a b (t * q) m f) := by
  unfold J
  rw [Finsupp.lsum_single]
  rfl

/-- U_s（定義） -/
noncomputable def Ux (c' c : Fin 3 → ℂ) (s : ℤ) : Module.End ℂ Sp :=
  Finsupp.lsum ℂ fun t : ℤ => (Finsupp.lsingle (t + 1)).comp (vo c' c s)

theorem Ux_single (c' c : Fin 3 → ℂ) (s t : ℤ) (f : R) :
    Ux c' c s (Finsupp.single t f) = Finsupp.single (t + 1) (vo c' c s f) := by
  unfold Ux
  rw [Finsupp.lsum_single]
  rfl

theorem fin_ext (F : ℤ → Module.End ℂ Sp) (hF : ∀ t f, ∃ N : ℤ, ∀ l, N ≤ l → F l (Finsupp.single t f) = 0) (v : Sp) :
    ∃ N : ℤ, ∀ l, N ≤ l → F l v = 0 := by
  induction v using Finsupp.induction_linear with
  | h0 => exact ⟨0, fun l _ => map_zero _⟩
  | hadd f g hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨M, hM⟩ := hg
    exact ⟨max N M, fun l hl => by
      rw [map_add, hN l (le_trans (le_max_left _ _) hl), hM l (le_trans (le_max_right _ _) hl), add_zero]⟩
  | hsingle t f => exact hF t f

theorem J_fin (a b : Fin 3) (q : ℂ) (v : Sp) : ∃ N : ℤ, ∀ l, N ≤ l → J a b q l v = 0 := by
  refine fin_ext _ (fun t f => ?_) v
  obtain ⟨N, hN⟩ := op_fin a b f
  refine ⟨max N 1, fun l hl => ?_⟩
  rw [J_single]
  unfold mo
  rw [if_neg (by omega), hN l (by omega), Finsupp.single_zero]

theorem mo_comm (a b c d : Fin 3) (z z' : ℂ) (m n : ℤ) : mo a b z m * mo c d z' n = mo c d z' n * mo a b z m
    + (if m + n = 0 ∧ ((0 < m ∧ b = c) ∨ (m < 0 ∧ a = d)) then (m : ℂ) else 0) • 1 := by
  unfold mo
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, if_neg (by omega), zero_smul, add_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, if_neg (by omega), zero_smul, add_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    · rw [if_neg hm, if_neg hn, op_comm]

theorem J_comm (a b c d : Fin 3) (q q' : ℂ) (m n : ℤ) : J a b q m * J c d q' n = J c d q' n * J a b q m
    + (if m + n = 0 ∧ ((0 < m ∧ b = c) ∨ (m < 0 ∧ a = d)) then (m : ℂ) else 0) • 1 := by
  refine Finsupp.lhom_ext fun t f => ?_
  have := LinearMap.congr_fun (mo_comm a b c d (t * q) (t * q') m n) f
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply] at this ⊢
  rw [J_single, J_single, J_single, J_single, this, Finsupp.single_add, Finsupp.smul_single]

theorem J_Ux (c' c : Fin 3 → ℂ) (a b : Fin 3) (hab : c' a = c b) (n s : ℤ) :
    J a b (c b) n * Ux c' c s = Ux c' c s * J a b (c b) n + c b • Ux c' c (s + n) := by
  refine Finsupp.lhom_ext fun t f => ?_
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [Ux_single, J_single, J_single, Ux_single, Ux_single, Finsupp.smul_single, ← Finsupp.single_add]
  congr 1
  unfold mo
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, if_pos rfl, add_zero]
    simp only [LinearMap.smul_apply, LinearMap.one_apply, map_smul]
    push_cast
    module
  · rw [if_neg hn, if_neg hn, vo_op c' c a b hab n s hn]

theorem grav_model (A B D : ℂ) : Grav (J 0 1 A) (J 1 0 B) (J 2 2 D) := by
  have z : ∀ m n : ℤ, (if m + n = 0 ∧ ((0 < m ∧ True) ∨ (m < 0 ∧ True)) then (m : ℂ) else 0)
      = if m + n = 0 then (m : ℂ) else 0 := fun m n => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact if_congr ⟨fun h => h.1, fun h => ⟨h, (lt_or_gt_of_ne hm).elim (fun h => Or.inr ⟨h, trivial⟩)
        (fun h => Or.inl ⟨h, trivial⟩)⟩⟩ rfl rfl
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, J_fin 0 1 A, J_fin 1 0 B,
    ⟨fun m n => ?_, J_fin 2 2 D⟩⟩
  · rw [J_comm]; simp
  · rw [J_comm]; simp
  · rw [J_comm, ← z]; simp
  · rw [J_comm]; simp
  · rw [J_comm]; simp
  · rw [J_comm, ← z]; simp

theorem Ux_ne (c' c : Fin 3 → ℂ) : Ux c' c 0 ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (Finsupp.single 0 1)
  have h2 : vo c' c 0 1 = 1 := by
    rw [vo_apply, map_one, show (1 : Polynomial R) = Polynomial.monomial 0 1 from rfl, La_mono]
    simp [E, e]
  rw [Ux_single, h2, LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.mp h1)

/-- 任意の電荷 A, B, D で、`Grav` と `GVert` をみたす 0 でない作用素の族がある -/
theorem vertex_model (A B D : ℂ) : ∃ j k w U : ℤ → Module.End ℂ Sp,
    Grav j k w ∧ GVert j k w U A B D ∧ ∃ r, U r ≠ 0 := by
  refine ⟨J 0 1 A, J 1 0 B, J 2 2 D, Ux ![A, B, D] ![B, A, D], grav_model A B D, ⟨?_, ?_, ?_, ?_⟩, 0, Ux_ne _ _⟩
  · exact J_Ux ![A, B, D] ![B, A, D] 0 1 rfl
  · exact J_Ux ![A, B, D] ![B, A, D] 1 0 rfl
  · exact J_Ux ![A, B, D] ![B, A, D] 2 2 rfl
  · refine fun v => fin_ext _ (fun t f => ?_) v
    obtain ⟨N, hN⟩ := vo_fin ![A, B, D] ![B, A, D] f
    exact ⟨N, fun s hs => by rw [Ux_single, hN s hs, Finsupp.single_zero]⟩

end CFT.VertM
