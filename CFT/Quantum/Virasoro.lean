/-
  XV.13 の部品（B）：無限個の振動子から作った L_n の交換関係と、中心項。

  複素ベクトル空間 V の上の作用素 a_n（n ∈ ℤ）が
    [a_m, a_n] = m δ_{m+n,0}、どの v でも、十分大きい n で a_n v = 0
  をみたすとき（`Osc`）、L_n = ½Σ_k :a_{n−k}a_k:（番号の大きいほうを右に置く）は v ごとに有限和で、
    [L_n, a_m] = −m a_{n+m}、
    [L_m, L_n] = (m − n)L_{m+n} + (m³ − m)/12 · δ_{m+n,0}。
  モードを有限個に切る近似は使わない。これは Virasoro 代数としてよく知られている関係で、新しい結果ではない。
  範囲：代数だけ（内積、完備化、場の定義域は扱わない）。
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.Vir -- 再+

open Function Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem lin_finsum (f : Module.End ℂ V) {g : ℤ → V} (hg : (support g).Finite) : f (∑ᶠ k, g k) = ∑ᶠ k, f (g k) :=
  f.toAddMonoidHom.map_finsum hg

/-- 振動子の関係（定義） -/
structure Osc (a : ℤ → Module.End ℂ V) : Prop where
  comm : ∀ m n, a m * a n = a n * a m + (if m + n = 0 then (m : ℂ) else 0) • (1 : Module.End ℂ V)
  fin : ∀ v, ∃ N : ℤ, ∀ k, N ≤ k → a k v = 0

/-- 番号の大きいほうを右に置いた積（定義） -/
def No (a : ℤ → Module.End ℂ V) (i j : ℤ) : Module.End ℂ V := if i ≤ j then a i * a j else a j * a i

theorem No_symm (a : ℤ → Module.End ℂ V) (i j : ℤ) : No a i j = No a j i := by
  unfold No
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.le, if_neg (not_le.mpr h)]
  · subst h; rfl
  · rw [if_neg (not_le.mpr h), if_pos h.le]

theorem prod_eq {a : ℤ → Module.End ℂ V} (h : Osc a) (p q : ℤ) :
    a p * a q = No a p q + (if p + q = 0 ∧ q < p then (p : ℂ) else 0) • (1 : Module.End ℂ V) := by
  unfold No
  by_cases hp : p ≤ q
  · rw [if_pos hp, if_neg (fun h => absurd h.2 (not_lt.mpr hp)), zero_smul, add_zero]
  · rw [if_neg hp, h.comm p q]
    congr 2
    exact if_congr ⟨fun e => ⟨e, not_le.mp hp⟩, fun e => e.1⟩ rfl rfl

/-- どの v でも、和の項は有限個を除いて 0 -/
theorem No_supp {a : ℤ → Module.End ℂ V} (h : Osc a) (n : ℤ) (v : V) :
    (support fun k => No a (n - k) k v).Finite := by
  obtain ⟨N, hN⟩ := h.fin v
  refine (Set.finite_Ioo (n - N) N).subset fun k hk => ?_
  by_contra hc
  apply hk
  have hc' : ¬(n - N < k ∧ k < N) := hc
  show No a (n - k) k v = 0
  unfold No
  by_cases hp : n - k ≤ k
  · rw [if_pos hp, LinearMap.mul_apply, hN k (by omega), map_zero]
  · rw [if_neg hp, LinearMap.mul_apply, hN (n - k) (by omega), map_zero]

theorem No_supp_smul {a : ℤ → Module.End ℂ V} (h : Osc a) (n : ℤ) (v : V) (c : ℤ → ℂ) :
    (support fun k => c k • No a (n - k) k v).Finite :=
  (No_supp h n v).subset fun k hk hz => hk (by
    have : No a (n - k) k v = 0 := hz
    show c k • No a (n - k) k v = 0
    rw [this, smul_zero])

/-- L_n = ½Σ_k :a_{n−k}a_k:（定義） -/
noncomputable def L {a : ℤ → Module.End ℂ V} (h : Osc a) (n : ℤ) : Module.End ℂ V where
  toFun v := (1 / 2 : ℂ) • ∑ᶠ k, No a (n - k) k v
  map_add' v w := by
    simp only [map_add]
    rw [finsum_add_distrib (No_supp h n v) (No_supp h n w), smul_add]
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    rw [← smul_finsum' c (No_supp h n v), smul_comm]

theorem L_apply {a : ℤ → Module.End ℂ V} (h : Osc a) (n : ℤ) (v : V) :
    L h n v = (1 / 2 : ℂ) • ∑ᶠ k, No a (n - k) k v := rfl

theorem triple {a : ℤ → Module.End ℂ V} (h : Osc a) (i j m : ℤ) :
    a i * a j * a m = a m * (a i * a j) + (if j + m = 0 then (j : ℂ) else 0) • a i
      + (if i + m = 0 then (i : ℂ) else 0) • a j := by
  rw [mul_assoc, h.comm j m, mul_add, ← mul_assoc, h.comm i m, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    one_mul, mul_assoc]
  abel

theorem No_comm {a : ℤ → Module.End ℂ V} (h : Osc a) (i j m : ℤ) :
    No a i j * a m = a m * No a i j + (if j + m = 0 then (j : ℂ) else 0) • a i
      + (if i + m = 0 then (i : ℂ) else 0) • a j := by
  unfold No
  by_cases hp : i ≤ j
  · rw [if_pos hp]; exact triple h i j m
  · rw [if_neg hp, triple h j i m]; abel

/-- [L_n, a_m] = −m a_{n+m} -/
theorem L_a {a : ℤ → Module.End ℂ V} (h : Osc a) (n m : ℤ) : L h n * a m = a m * L h n - (m : ℂ) • a (n + m) := by
  ext v
  have pt : ∀ k, No a (n - k) k (a m v) = a m (No a (n - k) k v)
      + ((if k + m = 0 then (k : ℂ) else 0) • a (n - k) v
        + (if n - k + m = 0 then ((n - k : ℤ) : ℂ) else 0) • a k v) := fun k => by
    have := LinearMap.congr_fun (No_comm h (n - k) k m) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
    rw [this, add_assoc]
  have s1 : (support fun k => a m (No a (n - k) k v)).Finite :=
    (No_supp h n v).subset fun k hk hz => hk (by
      have : No a (n - k) k v = 0 := hz
      show a m (No a (n - k) k v) = 0
      rw [this, map_zero])
  have s2 : (support fun k : ℤ => (if k + m = 0 then (k : ℂ) else 0) • a (n - k) v).Finite :=
    (Set.finite_singleton (-m)).subset fun k hk => by
      by_contra hc
      apply hk
      have : ¬(k + m = 0) := fun e => hc (by simp only [Set.mem_singleton_iff]; omega)
      simp [this]
  have s3 : (support fun k : ℤ => (if n - k + m = 0 then ((n - k : ℤ) : ℂ) else 0) • a k v).Finite :=
    (Set.finite_singleton (n + m)).subset fun k hk => by
      by_contra hc
      apply hk
      have : ¬(n - k + m = 0) := fun e => hc (by simp only [Set.mem_singleton_iff]; omega)
      simp only [this, if_false, zero_smul]
  have e2 : ∑ᶠ k : ℤ, (if k + m = 0 then (k : ℂ) else 0) • a (n - k) v = -(m : ℂ) • a (n + m) v := by
    rw [finsum_eq_single _ (-m) (fun k hk => by
      have : ¬(k + m = 0) := fun e => hk (by omega)
      simp [this])]
    rw [if_pos (by omega), sub_neg_eq_add]
    push_cast
    rfl
  have e3 : ∑ᶠ k : ℤ, (if n - k + m = 0 then ((n - k : ℤ) : ℂ) else 0) • a k v = -(m : ℂ) • a (n + m) v := by
    rw [finsum_eq_single _ (n + m) (fun k hk => by
      have : ¬(n - k + m = 0) := fun e => hk (by omega)
      simp only [this, if_false, zero_smul])]
    rw [if_pos (by omega), show n - (n + m) = -m by ring]
    push_cast
    rfl
  simp only [LinearMap.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [L_apply, L_apply, finsum_congr pt, finsum_add_distrib s1 ((s2.union s3).subset (support_add _ _)),
    finsum_add_distrib s2 s3, e2, e3, map_smul, lin_finsum (a m) (No_supp h n v)]
  module

/-- 中心項の係数（定義） -/
def D (m i j : ℤ) : ℂ :=
  if m + i + j = 0 then (if i < 0 ∧ j < 0 then (i : ℂ) * j else if 0 < i ∧ 0 < j then -((i : ℂ) * j) else 0) else 0

theorem D_symm (m i j : ℤ) : D m i j = D m j i := by
  unfold D
  split_ifs <;> first | (exfalso; omega) | ring

theorem D_eq {m i j : ℤ} (hij : i ≤ j) :
    -(i : ℂ) * (if (m + i) + j = 0 ∧ j < m + i then ((m + i : ℤ) : ℂ) else 0)
      - (j : ℂ) * (if i + (m + j) = 0 ∧ m + j < i then (i : ℂ) else 0) = D m i j := by
  unfold D
  by_cases h0 : m + i + j = 0
  · have hm : m = -i - j := by omega
    subst hm
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · rw [if_neg (fun h => h0 (by omega)), if_neg (fun h => h0 (by omega)), if_neg h0]
    ring

theorem L_prod {a : ℤ → Module.End ℂ V} (h : Osc a) (m i j : ℤ) :
    L h m * (a i * a j) = a i * a j * L h m - (i : ℂ) • (a (m + i) * a j) - (j : ℂ) • (a i * a (m + j)) := by
  rw [← mul_assoc, L_a, sub_mul, mul_assoc (a i) (L h m) (a j), L_a, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

theorem L_No_le {a : ℤ → Module.End ℂ V} (h : Osc a) (m : ℤ) {i j : ℤ} (hij : i ≤ j) :
    L h m * No a i j = No a i j * L h m - (i : ℂ) • No a (m + i) j - (j : ℂ) • No a i (m + j)
      + D m i j • (1 : Module.End ℂ V) := by
  have e : No a i j = a i * a j := by unfold No; rw [if_pos hij]
  rw [e, L_prod h, prod_eq h (m + i) j, prod_eq h i (m + j), ← D_eq hij]
  module

theorem L_No {a : ℤ → Module.End ℂ V} (h : Osc a) (m i j : ℤ) :
    L h m * No a i j = No a i j * L h m - (i : ℂ) • No a (m + i) j - (j : ℂ) • No a i (m + j)
      + D m i j • (1 : Module.End ℂ V) := by
  rcases le_total i j with hij | hij
  · exact L_No_le h m hij
  · rw [No_symm a i j, L_No_le h m hij, D_symm m j i, No_symm a (m + i) j, No_symm a i (m + j)]
    abel

/-! ### 中心項の和 -/

theorem rs (A : ℂ) (n : ℕ) : ∑ t ∈ range n, (t : ℂ) * (A - t) = A * n * (n - 1) / 2 - (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem D_supp (m n : ℤ) : (support fun k => D m (n - k) k).Finite := by
  refine (Set.finite_Icc (min (-m) 0) (max (-m) 0)).subset fun k hk => ?_
  by_contra hc
  apply hk
  have hc' : ¬(min (-m) 0 ≤ k ∧ k ≤ max (-m) 0) := hc
  show D m (n - k) k = 0
  unfold D
  split_ifs <;> first | (exfalso; omega) | rfl

theorem D_sum (m n : ℤ) : ∑ᶠ k, D m (n - k) k = if m + n = 0 then ((m : ℂ) ^ 3 - m) / 6 else 0 := by
  by_cases h0 : m + n = 0
  · rw [if_pos h0]
    have hn : n = -m := by omega
    subst hn
    obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
    · have hs : (support fun k => D (M : ℤ) (-(M : ℤ) - k) k) ⊆ ((range M).image fun t : ℕ => -(t : ℤ) : Finset ℤ) := by
        intro k hk
        simp only [coe_image, Set.mem_image, mem_coe, mem_range]
        refine ⟨(-k).toNat, ?_, ?_⟩
        all_goals
          by_contra hc
          apply hk
          show D (M : ℤ) (-(M : ℤ) - k) k = 0
          unfold D
          split_ifs <;> first | (exfalso; omega) | rfl
      rw [finsum_eq_sum_of_support_subset _ hs, sum_image (fun a _ b _ hab => by
        have : -(a : ℤ) = -(b : ℤ) := hab
        omega)]
      have e : ∀ t ∈ range M, D (M : ℤ) (-(M : ℤ) - -(t : ℤ)) (-(t : ℤ)) = (t : ℂ) * ((M : ℂ) - t) := by
        intro t ht
        have ht' := mem_range.mp ht
        unfold D
        rcases Nat.eq_zero_or_pos t with rfl | tp
        · simp
        · rw [if_pos (by omega), if_pos (by omega)]
          push_cast
          ring
      rw [sum_congr rfl e, rs]
      push_cast
      ring
    · have hs : (support fun k => D (-(M : ℤ)) (- -(M : ℤ) - k) k) ⊆ ((range M).image fun t : ℕ => (t : ℤ) : Finset ℤ) := by
        intro k hk
        simp only [coe_image, Set.mem_image, mem_coe, mem_range]
        refine ⟨k.toNat, ?_, ?_⟩
        all_goals
          by_contra hc
          apply hk
          show D (-(M : ℤ)) (- -(M : ℤ) - k) k = 0
          unfold D
          split_ifs <;> first | (exfalso; omega) | rfl
      rw [finsum_eq_sum_of_support_subset _ hs, sum_image (fun a _ b _ hab => by
        have : (a : ℤ) = (b : ℤ) := hab
        omega)]
      have e : ∀ t ∈ range M, D (-(M : ℤ)) (- -(M : ℤ) - (t : ℤ)) (t : ℤ) = -((t : ℂ) * ((M : ℂ) - t)) := by
        intro t ht
        have ht' := mem_range.mp ht
        unfold D
        rcases Nat.eq_zero_or_pos t with rfl | tp
        · simp
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
          push_cast
          ring
      rw [sum_congr rfl e, sum_neg_distrib, rs]
      push_cast
      ring
  · rw [if_neg h0]
    have : (fun k => D m (n - k) k) = fun _ => 0 := funext fun k => by
      unfold D
      rw [if_neg (by omega)]
    rw [this, finsum_zero]

/-- Virasoro の関係：[L_m, L_n] = (m − n)L_{m+n} + (m³ − m)/12 · δ_{m+n,0} -/
theorem virasoro {a : ℤ → Module.End ℂ V} (h : Osc a) (m n : ℤ) :
    L h m * L h n = L h n * L h m + ((m : ℂ) - n) • L h (m + n)
      + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0) • (1 : Module.End ℂ V) := by
  ext v
  let g : ℤ → V := fun k => ((k : ℂ) - m) • No a (m + n - k) k v
  have pt : ∀ k, L h m (No a (n - k) k v) = No a (n - k) k (L h m v)
      + (-((n : ℂ) - k) • No a (m + n - k) k v + (-(g (k + m)) + D m (n - k) k • v)) := fun k => by
    have := LinearMap.congr_fun (L_No h m (n - k) k) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply] at this
    rw [this]
    have e1 : m + (n - k) = m + n - k := by ring
    have e2 : g (k + m) = (k : ℂ) • No a (n - k) (m + k) v := by
      show (((k + m : ℤ) : ℂ) - m) • No a (m + n - (k + m)) (k + m) v = _
      rw [show m + n - (k + m) = n - k by ring, add_comm k m]
      push_cast
      congr 1
      ring
    rw [e1, e2]
    push_cast
    module
  have s1 := No_supp h n (L h m v)
  have s2 := No_supp_smul h (m + n) v (fun k => -((n : ℂ) - k))
  have sg : (support g).Finite := No_supp_smul h (m + n) v (fun k => (k : ℂ) - m)
  have s3 : (support fun k => -(g (k + m))).Finite := by
    have : (support fun k => g (k + m)).Finite :=
      sg.preimage (f := fun k => k + m) (fun x _ y _ hxy => by
        have : x + m = y + m := hxy
        omega)
    refine this.subset fun k hk hz => hk ?_
    have : g (k + m) = 0 := hz
    show -(g (k + m)) = 0
    rw [this, neg_zero]
  have s4 : (support fun k => D m (n - k) k • v).Finite :=
    (D_supp m n).subset fun k hk hz => hk (by
      have : D m (n - k) k = 0 := hz
      show D m (n - k) k • v = 0
      rw [this, zero_smul])
  have t3 : ∑ᶠ k, -(g (k + m)) = -∑ᶠ k, g k := by
    rw [finsum_neg_distrib]
    congr 1
    exact finsum_comp_equiv (Equiv.addRight m) (f := g)
  have t4 : ∑ᶠ k, D m (n - k) k • v = (∑ᶠ k, D m (n - k) k) • v := (finsum_smul' (D_supp m n) v).symm
  have t23 : ∑ᶠ k : ℤ, -((n : ℂ) - k) • No a (m + n - k) k v + -∑ᶠ k, g k
      = ((m : ℂ) - n) • ∑ᶠ k, No a (m + n - k) k v := by
    rw [← finsum_neg_distrib, ← finsum_add_distrib s2 (by simpa [support_neg'] using sg),
      smul_finsum' _ (No_supp h (m + n) v)]
    refine finsum_congr fun k => ?_
    show -((n : ℂ) - k) • No a (m + n - k) k v + -(((k : ℂ) - m) • No a (m + n - k) k v) = _
    module
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply]
  rw [L_apply h n v, map_smul, lin_finsum (L h m) (No_supp h n v), finsum_congr pt,
    finsum_add_distrib s1 ((s2.union ((s3.union s4).subset (support_add _ _))).subset (support_add _ _)),
    finsum_add_distrib s2 ((s3.union s4).subset (support_add _ _)), finsum_add_distrib s3 s4, t3, t4, D_sum,
    ← add_assoc (∑ᶠ k : ℤ, -((n : ℂ) - k) • No a (m + n - k) k v), t23, L_apply h n (L h m v), L_apply h (m + n) v]
  by_cases h0 : m + n = 0
  · rw [if_pos h0, if_pos h0]; module
  · rw [if_neg h0, if_neg h0]; module

end CFT.Vir
