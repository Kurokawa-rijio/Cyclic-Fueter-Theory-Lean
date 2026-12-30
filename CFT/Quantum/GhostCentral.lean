/-
  XV.13 の部品（B）：ゴースト b, c の中心電荷 −26 と、片方の向き・U = 0 で余分な項が 0 になること。

  {b_m, c_n} = δ_{m+n,0}、{b,b} = {c,c} = 0 と、どの v でも十分大きい n で b_n v = c_n v = 0 をみたす作用素（`BC`）から
    L^g_n = Σ_l (n + l) :b_{n−l}c_l:
  を作ると、[L^g_m, L^g_n] = (m − n)L^g_{m+n} + (−13m³ + m)/6·δ_{m+n,0} となり、中心電荷は −26 である（`ghost_central`）。
  拘束のモード T_n（c = 3 − 24pq）が c = 26 のとき、T_n + L^g_n − δ_{n,0} は
    [𝒯_m, 𝒯_n] = (m − n)𝒯_{m+n}
  と、余分な項なしで閉じる（`anomaly_free`）。α では α = −23ħ/(24π) にあたる（`central_alpha`）。
  仮定をみたす具体的な作用素が、外積代数の上にある（`ghost_model`、`full_model`）。
  この計算と 26 という数は弦理論でよく知られたもので、新しい結果ではない。
  左右両方の向きは `BothSidesClosed` にある。
  範囲：U = 0 の代数だけ。BRST 演算子と物理的状態は扱わない。
-/
import CFT.Quantum.VertexWeight
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option maxHeartbeats 1000000

namespace CFT.Ghost -- 再+++

open Function Finset CFT.Vir CFT.GravC CFT.VertW

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ゴーストの関係（定義） -/
structure BC (b c : ℤ → Module.End ℂ V) : Prop where
  bb : ∀ m n, b m * b n = -(b n * b m)
  cc : ∀ m n, c m * c n = -(c n * c m)
  bc : ∀ m n, b m * c n = -(c n * b m) + (if m + n = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ V)
  finb : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → b l v = 0
  finc : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → c l v = 0

/-- 番号の大きいほうを右に置いた積（入れかえで符号が変わる）（定義） -/
def Nb (b c : ℤ → Module.End ℂ V) (i l : ℤ) : Module.End ℂ V := if i ≤ l then b i * c l else -(c l * b i)

/-- 順序の違いで出る数（定義） -/
def ee (i l : ℤ) : ℂ := if i + l = 0 ∧ l < i then 1 else 0

variable {b c : ℤ → Module.End ℂ V}

theorem Nb_eq (h : BC b c) (i l : ℤ) : Nb b c i l = b i * c l - ee i l • (1 : Module.End ℂ V) := by
  unfold Nb ee
  by_cases hp : i ≤ l
  · rw [if_pos hp, if_neg (fun h => absurd h.2 (not_lt.mpr hp)), zero_smul, sub_zero]
  · rw [if_neg hp, h.bc i l]
    have : (if i + l = 0 ∧ l < i then (1 : ℂ) else 0) = if i + l = 0 then 1 else 0 :=
      if_congr ⟨fun h => h.1, fun h => ⟨h, not_le.mp hp⟩⟩ rfl rfl
    rw [this]
    abel

theorem Nb_supp (h : BC b c) (n : ℤ) (v : V) : (support fun l => Nb b c (n - l) l v).Finite := by
  obtain ⟨N, hN⟩ := h.finb v
  obtain ⟨M, hM⟩ := h.finc v
  refine (Set.finite_Ioo (n - max N M) (max N M)).subset fun l hl => ?_
  by_contra hc
  apply hl
  have hc' : ¬(n - max N M < l ∧ l < max N M) := hc
  show Nb b c (n - l) l v = 0
  unfold Nb
  by_cases hp : n - l ≤ l
  · rw [if_pos hp, LinearMap.mul_apply, hM l (by omega), map_zero]
  · rw [if_neg hp, LinearMap.neg_apply, LinearMap.mul_apply, hN (n - l) (by omega), map_zero, neg_zero]

theorem Nb_supp' (h : BC b c) (n : ℤ) (v : V) (f : ℤ → ℂ) : (support fun l => f l • Nb b c (n - l) l v).Finite :=
  (Nb_supp h n v).subset fun l hl hz => hl (by
    have : Nb b c (n - l) l v = 0 := hz
    show f l • Nb b c (n - l) l v = 0
    rw [this, smul_zero])

/-- L^g_n（定義） -/
noncomputable def Lg (h : BC b c) (n : ℤ) : Module.End ℂ V where
  toFun v := ∑ᶠ l : ℤ, ((n : ℂ) + l) • Nb b c (n - l) l v
  map_add' v w := by
    simp only [map_add, smul_add]
    exact finsum_add_distrib (Nb_supp' h n v _) (Nb_supp' h n w _)
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply]
    rw [smul_finsum' r (Nb_supp' h n v _)]
    exact finsum_congr fun l => smul_comm _ _ _

theorem Lg_apply (h : BC b c) (n : ℤ) (v : V) : Lg h n v = ∑ᶠ l : ℤ, ((n : ℂ) + l) • Nb b c (n - l) l v := rfl

theorem Nb_b (h : BC b c) (i l k : ℤ) :
    Nb b c i l * b k = b k * Nb b c i l + (if k + l = 0 then (1 : ℂ) else 0) • b i := by
  have e1 : b i * c l * b k = b k * (b i * c l) + (if k + l = 0 then (1 : ℂ) else 0) • b i := by
    have h1 : c l * b k = -(b k * c l) + (if k + l = 0 then (1 : ℂ) else 0) • 1 := by rw [h.bc k l]; abel
    rw [mul_assoc, h1, mul_add, mul_neg, ← mul_assoc, h.bb i k, neg_mul, neg_neg, mul_smul_comm, mul_one, mul_assoc]
  rw [Nb_eq h, sub_mul, mul_sub, e1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem Nb_c (h : BC b c) (i l k : ℤ) :
    Nb b c i l * c k = c k * Nb b c i l - (if i + k = 0 then (1 : ℂ) else 0) • c l := by
  have e1 : b i * c l * c k = c k * (b i * c l) - (if i + k = 0 then (1 : ℂ) else 0) • c l := by
    rw [mul_assoc, h.cc l k, mul_neg, ← mul_assoc, h.bc i k, add_mul, neg_mul, smul_mul_assoc, one_mul, mul_assoc]
    abel
  rw [Nb_eq h, sub_mul, mul_sub, e1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem single_supp (f : ℤ → ℂ) (g : ℤ → V) (a : ℤ) (p : ℤ → Prop) [DecidablePred p] (hp : ∀ l, p l → l = a) :
    (support fun l => (if p l then f l else 0) • g l).Finite :=
  (Set.finite_singleton a).subset fun l hl => by
    by_contra hc
    apply hl
    show (if p l then f l else 0) • g l = 0
    rw [if_neg (fun h => hc (hp l h)), zero_smul]

/-- [L^g_n, b_k] = (n − k)b_{n+k} -/
theorem Lg_b (h : BC b c) (n k : ℤ) : Lg h n * b k = b k * Lg h n + ((n : ℂ) - k) • b (n + k) := by
  ext v
  have pt : ∀ l : ℤ, ((n : ℂ) + l) • Nb b c (n - l) l (b k v) = b k (((n : ℂ) + l) • Nb b c (n - l) l v)
      + (if k + l = 0 then (n : ℂ) + l else 0) • b (n - l) v := fun l => by
    have := LinearMap.congr_fun (Nb_b h (n - l) l k) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
    rw [this, smul_add, map_smul, smul_smul, mul_ite, mul_one, mul_zero]
  have s0 := Nb_supp' h n v (fun l => (n : ℂ) + l)
  have s1 : (support fun l : ℤ => b k (((n : ℂ) + l) • Nb b c (n - l) l v)).Finite := s0.subset fun l hl hz => hl (by
    have : ((n : ℂ) + l) • Nb b c (n - l) l v = 0 := hz
    show b k (((n : ℂ) + l) • Nb b c (n - l) l v) = 0
    rw [this, map_zero])
  have s2 := single_supp (fun l => (n : ℂ) + l) (fun l => b (n - l) v) (-k) (fun l => k + l = 0) (fun l h => by omega)
  have e2 : ∑ᶠ l : ℤ, (if k + l = 0 then (n : ℂ) + l else 0) • b (n - l) v = ((n : ℂ) - k) • b (n + k) v := by
    rw [finsum_eq_single _ (-k) (fun l hl => by rw [if_neg (by omega), zero_smul]), if_pos (by omega), sub_neg_eq_add]
    push_cast
    rfl
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [Lg_apply, finsum_congr pt, finsum_add_distrib s1 s2, e2, Lg_apply, lin_finsum (b k) s0]

/-- [L^g_n, c_k] = −(2n + k)c_{n+k} -/
theorem Lg_c (h : BC b c) (n k : ℤ) : Lg h n * c k = c k * Lg h n - (2 * (n : ℂ) + k) • c (n + k) := by
  ext v
  have pt : ∀ l : ℤ, ((n : ℂ) + l) • Nb b c (n - l) l (c k v) = c k (((n : ℂ) + l) • Nb b c (n - l) l v)
      + (if n - l + k = 0 then -((n : ℂ) + l) else 0) • c l v := fun l => by
    have := LinearMap.congr_fun (Nb_c h (n - l) l k) v
    simp only [LinearMap.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at this
    rw [this, smul_sub, map_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    split_ifs <;> ring
  have s0 := Nb_supp' h n v (fun l => (n : ℂ) + l)
  have s1 : (support fun l : ℤ => c k (((n : ℂ) + l) • Nb b c (n - l) l v)).Finite := s0.subset fun l hl hz => hl (by
    have : ((n : ℂ) + l) • Nb b c (n - l) l v = 0 := hz
    show c k (((n : ℂ) + l) • Nb b c (n - l) l v) = 0
    rw [this, map_zero])
  have s2 := single_supp (fun l => -((n : ℂ) + l)) (fun l => c l v) (n + k) (fun l => n - l + k = 0) (fun l h => by omega)
  have e2 : ∑ᶠ l : ℤ, (if n - l + k = 0 then -((n : ℂ) + l) else 0) • c l v = -((2 * (n : ℂ) + k) • c (n + k) v) := by
    rw [finsum_eq_single _ (n + k) (fun l hl => by rw [if_neg (by omega), zero_smul]), if_pos (by omega), ← neg_smul]
    congr 1
    push_cast
    ring
  simp only [LinearMap.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [Lg_apply, finsum_congr pt, finsum_add_distrib s1 s2, e2, Lg_apply, lin_finsum (c k) s0, ← sub_eq_add_neg]

/-- 中心項の係数（定義） -/
def Dg (m i l : ℤ) : ℂ :=
  if m + i + l = 0 then ((m : ℂ) - i) * ((if l < m + i then 1 else 0) - (if m + l < i then 1 else 0)) else 0

theorem Dg_eq (m i l : ℤ) : ((m : ℂ) - i) * ee (m + i) l - (2 * (m : ℂ) + l) * ee i (m + l) = Dg m i l := by
  unfold Dg ee
  by_cases h0 : m + i + l = 0
  · have hl : l = -m - i := by omega
    subst hl
    rw [if_pos h0]
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · rw [if_neg (fun h => h0 (by omega)), if_neg (fun h => h0 (by omega)), if_neg h0]
    ring

theorem Lg_Nb (h : BC b c) (m i l : ℤ) : Lg h m * Nb b c i l = Nb b c i l * Lg h m + ((m : ℂ) - i) • Nb b c (m + i) l
    - (2 * (m : ℂ) + l) • Nb b c i (m + l) + Dg m i l • (1 : Module.End ℂ V) := by
  have e1 : Lg h m * (b i * c l) = b i * c l * Lg h m + ((m : ℂ) - i) • (b (m + i) * c l)
      - (2 * (m : ℂ) + l) • (b i * c (m + l)) := by
    rw [← mul_assoc, Lg_b, add_mul, mul_assoc (b i) (Lg h m) (c l), Lg_c, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  rw [Nb_eq h i l, Nb_eq h (m + i) l, Nb_eq h i (m + l), mul_sub, sub_mul, e1, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, ← Dg_eq]
  module

/-! ### 中心項の和 -/

theorem rs2 (A : ℂ) (n : ℕ) : ∑ t ∈ range n, (((t : ℂ) + 1) ^ 2 - A * (t + 1) - 2 * A ^ 2)
    = n * (n + 1) * (2 * n + 1) / 6 - A * (n * (n + 1)) / 2 - 2 * A ^ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem rs3 (A : ℂ) (n : ℕ) : ∑ t ∈ range n, -((t : ℂ) ^ 2 - A * t - 2 * A ^ 2)
    = -((n - 1) * n * (2 * n - 1) / 6 - A * ((n - 1) * n) / 2 - 2 * A ^ 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem Dg_supp (m n : ℤ) : (support fun l : ℤ => ((n : ℂ) + l) * Dg m (n - l) l).Finite := by
  refine (Set.finite_Icc (min (-m) 0 - |m|) (max (-m) 0 + |m|)).subset fun l hl => ?_
  by_contra hc
  apply hl
  have hc' : ¬(min (-m) 0 - |m| ≤ l ∧ l ≤ max (-m) 0 + |m|) := hc
  show ((n : ℂ) + l) * Dg m (n - l) l = 0
  have : Dg m (n - l) l = 0 := by
    unfold Dg
    rcases abs_cases m with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hc' <;>
      split_ifs <;> first | (exfalso; omega) | simp
  rw [this, mul_zero]

theorem Dg_sum (m n : ℤ) : ∑ᶠ l : ℤ, ((n : ℂ) + l) * Dg m (n - l) l
    = if m + n = 0 then (-13 * (m : ℂ) ^ 3 + m) / 6 else 0 := by
  by_cases h0 : m + n = 0
  · rw [if_pos h0]
    have hn : n = -m := by omega
    subst hn
    obtain ⟨M, rfl | rfl⟩ := m.eq_nat_or_neg
    · have hs : (support fun l : ℤ => (((-(M : ℤ) : ℤ) : ℂ) + l) * Dg (M : ℤ) (-(M : ℤ) - l) l)
          ⊆ ((range M).image fun t : ℕ => -((t : ℤ) + 1) : Finset ℤ) := by
        intro l hl
        simp only [coe_image, Set.mem_image, mem_coe, mem_range]
        refine ⟨(-l - 1).toNat, ?_, ?_⟩
        all_goals
          by_contra hc
          apply hl
          show (((-(M : ℤ) : ℤ) : ℂ) + l) * Dg (M : ℤ) (-(M : ℤ) - l) l = 0
          have : Dg (M : ℤ) (-(M : ℤ) - l) l = 0 := by
            unfold Dg
            split_ifs <;> first | (exfalso; omega) | simp
          rw [this, mul_zero]
      rw [finsum_eq_sum_of_support_subset _ hs, sum_image (fun x _ y _ hxy => by
        have : -((x : ℤ) + 1) = -((y : ℤ) + 1) := hxy
        omega)]
      have e : ∀ t ∈ range M, (((-(M : ℤ) : ℤ) : ℂ) + ((-((t : ℤ) + 1) : ℤ) : ℂ)) * Dg (M : ℤ) (-(M : ℤ) - -((t : ℤ) + 1)) (-((t : ℤ) + 1))
          = ((t : ℂ) + 1) ^ 2 - M * (t + 1) - 2 * (M : ℂ) ^ 2 := by
        intro t ht
        have ht' := mem_range.mp ht
        unfold Dg
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        push_cast
        ring
      rw [sum_congr rfl e, rs2]
      push_cast
      ring
    · have hs : (support fun l : ℤ => (((- -(M : ℤ) : ℤ) : ℂ) + l) * Dg (-(M : ℤ)) (- -(M : ℤ) - l) l)
          ⊆ ((range M).image fun t : ℕ => (t : ℤ) : Finset ℤ) := by
        intro l hl
        simp only [coe_image, Set.mem_image, mem_coe, mem_range]
        refine ⟨l.toNat, ?_, ?_⟩
        all_goals
          by_contra hc
          apply hl
          show (((- -(M : ℤ) : ℤ) : ℂ) + l) * Dg (-(M : ℤ)) (- -(M : ℤ) - l) l = 0
          have : Dg (-(M : ℤ)) (- -(M : ℤ) - l) l = 0 := by
            unfold Dg
            split_ifs <;> first | (exfalso; omega) | simp
          rw [this, mul_zero]
      rw [finsum_eq_sum_of_support_subset _ hs, sum_image (fun x _ y _ hxy => by
        have : (x : ℤ) = (y : ℤ) := hxy
        omega)]
      have e : ∀ t ∈ range M, (((- -(M : ℤ) : ℤ) : ℂ) + (((t : ℤ) : ℤ) : ℂ)) * Dg (-(M : ℤ)) (- -(M : ℤ) - (t : ℤ)) (t : ℤ)
          = -((t : ℂ) ^ 2 - M * t - 2 * (M : ℂ) ^ 2) := by
        intro t ht
        have ht' := mem_range.mp ht
        unfold Dg
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        push_cast
        ring
      rw [sum_congr rfl e, rs3]
      push_cast
      ring
  · rw [if_neg h0]
    have : (fun l : ℤ => ((n : ℂ) + l) * Dg m (n - l) l) = fun _ => 0 := funext fun l => by
      unfold Dg
      rw [if_neg (by omega), mul_zero]
    rw [this, finsum_zero]

/-- XV.13 の部品：ゴーストの中心電荷は −26 -/
theorem ghost_central (h : BC b c) : IsVir (Lg h) (-26) (1 / 6) := by
  intro m n
  have hd : (if m + n = 0 then (-26 : ℂ) / 12 * (m : ℂ) ^ 3 + 1 / 6 * m else 0)
      = if m + n = 0 then (-13 * (m : ℂ) ^ 3 + m) / 6 else 0 := by split_ifs <;> ring
  rw [hd, ← Dg_sum]
  ext v
  let g : ℤ → V := fun l => (((n : ℂ) + l - m) * ((m : ℂ) + l)) • Nb b c (m + n - l) l v
  have pt : ∀ l : ℤ, Lg h m (((n : ℂ) + l) • Nb b c (n - l) l v) = ((n : ℂ) + l) • Nb b c (n - l) l (Lg h m v)
      + ((((n : ℂ) + l) * ((m : ℂ) - (n - l))) • Nb b c (m + n - l) l v
        + (-(g (l + m)) + (((n : ℂ) + l) * Dg m (n - l) l) • v)) := fun l => by
    have := LinearMap.congr_fun (Lg_Nb h m (n - l) l) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply] at this
    have e2 : g (l + m) = (((n : ℂ) + l) * (2 * (m : ℂ) + l)) • Nb b c (n - l) (m + l) v := by
      show (((n : ℂ) + ((l + m : ℤ) : ℂ) - m) * ((m : ℂ) + ((l + m : ℤ) : ℂ))) • Nb b c (m + n - (l + m)) (l + m) v = _
      rw [show m + n - (l + m) = n - l by ring, add_comm l m]
      push_cast
      congr 1
      ring
    rw [map_smul, this, e2, show m + (n - l) = m + n - l by ring]
    push_cast
    module
  have s1 := Nb_supp' h n (Lg h m v) (fun l => (n : ℂ) + l)
  have s2 := Nb_supp' h (m + n) v (fun l => ((n : ℂ) + l) * ((m : ℂ) - (n - l)))
  have sg : (support g).Finite := Nb_supp' h (m + n) v (fun l => ((n : ℂ) + l - m) * ((m : ℂ) + l))
  have s3 : (support fun l => -(g (l + m))).Finite := by
    have : (support fun l => g (l + m)).Finite :=
      sg.preimage (f := fun l => l + m) (fun x _ y _ hxy => by
        have : x + m = y + m := hxy
        omega)
    refine this.subset fun l hl hz => hl ?_
    have : g (l + m) = 0 := hz
    show -(g (l + m)) = 0
    rw [this, neg_zero]
  have s4 : (support fun l : ℤ => (((n : ℂ) + l) * Dg m (n - l) l) • v).Finite :=
    (Dg_supp m n).subset fun l hl hz => hl (by
      have : ((n : ℂ) + l) * Dg m (n - l) l = 0 := hz
      show (((n : ℂ) + l) * Dg m (n - l) l) • v = 0
      rw [this, zero_smul])
  have t3 : ∑ᶠ l, -(g (l + m)) = -∑ᶠ l, g l := by
    rw [finsum_neg_distrib]
    congr 1
    exact finsum_comp_equiv (Equiv.addRight m) (f := g)
  have t4 : ∑ᶠ l : ℤ, (((n : ℂ) + l) * Dg m (n - l) l) • v = (∑ᶠ l : ℤ, ((n : ℂ) + l) * Dg m (n - l) l) • v :=
    (finsum_smul' (Dg_supp m n) v).symm
  have t23 : ∑ᶠ l : ℤ, (((n : ℂ) + l) * ((m : ℂ) - (n - l))) • Nb b c (m + n - l) l v + -∑ᶠ l, g l
      = ((m : ℂ) - n) • Lg h (m + n) v := by
    rw [← finsum_neg_distrib, ← finsum_add_distrib s2 (by simpa [support_neg'] using sg), Lg_apply,
      smul_finsum' _ (Nb_supp' h (m + n) v _)]
    refine finsum_congr fun l => ?_
    show _ + -((((n : ℂ) + l - m) * ((m : ℂ) + l)) • Nb b c (m + n - l) l v) = _
    push_cast
    module
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply]
  rw [Lg_apply h n v, lin_finsum (Lg h m) (Nb_supp' h n v _), finsum_congr pt,
    finsum_add_distrib s1 ((s2.union ((s3.union s4).subset (support_add _ _))).subset (support_add _ _)),
    finsum_add_distrib s2 ((s3.union s4).subset (support_add _ _)), finsum_add_distrib s3 s4, t3, t4,
    ← add_assoc (∑ᶠ l : ℤ, (((n : ℂ) + l) * ((m : ℂ) - (n - l))) • Nb b c (m + n - l) l v), t23, Lg_apply h n (Lg h m v)]
  abel

theorem Lg_commute (h : BC b c) (Y : Module.End ℂ V) (hb : ∀ l, Y * b l = b l * Y) (hc : ∀ l, Y * c l = c l * Y) (n : ℤ) :
    Y * Lg h n = Lg h n * Y := by
  have hN : ∀ i l, Y * Nb b c i l = Nb b c i l * Y := fun i l => by
    rw [Nb_eq h, mul_sub, sub_mul, ← mul_assoc, hb, mul_assoc, hc, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  ext v
  rw [LinearMap.mul_apply, LinearMap.mul_apply, Lg_apply, Lg_apply, lin_finsum Y (Nb_supp' h n v _)]
  refine finsum_congr fun l => ?_
  rw [map_smul]
  congr 1
  exact LinearMap.congr_fun (hN (n - l) l) v

/-- XV.13 の部品：c = 26 なら、ゴーストを足した拘束は余分な項なしで閉じる -/
theorem anomaly_free {j k w : ℤ → Module.End ℂ V} (g : Grav j k w) (h : BC b c)
    (cm : ∀ x ∈ ({j, k, w} : Set (ℤ → Module.End ℂ V)), ∀ m n, b m * x n = x n * b m ∧ c m * x n = x n * c m)
    {p q : ℂ} (hc : 3 - 24 * (p * q) = 26) (m n : ℤ) :
    let 𝒯 : ℤ → Module.End ℂ V := fun n => T g p q (-(p * q)) n + Lg h n + (if n = 0 then (-1 : ℂ) else 0) • 1
    𝒯 m * 𝒯 n = 𝒯 n * 𝒯 m + ((m : ℂ) - n) • 𝒯 (m + n) := by
  intro 𝒯
  have h1 : IsVir (T g p q (-(p * q))) 26 (-26 / 12) := fun m n => by
    rw [gravity_central g p q m n, hc]
    congr 2
    split_ifs <;> ring
  have cT : ∀ m n, T g p q (-(p * q)) m * Lg h n = Lg h n * T g p q (-(p * q)) m := fun m n => by
    have key : ∀ x ∈ ({j, k, w} : Set (ℤ → Module.End ℂ V)), ∀ l, Lg h n * x l = x l * Lg h n := fun x hx l =>
      (Lg_commute h (x l) (fun i => (cm x hx i l).1.symm) (fun i => (cm x hx i l).2.symm) n).symm
    exact (T_commute g p q _ (Lg h n) (key j (by simp)) (key k (by simp)) (key w (by simp)) m).symm
  have h2 := isVir_shift (isVir_add h1 (ghost_central h) cT) (-1) m n
  have z : (if m + n = 0 then ((26 : ℂ) + -26) / 12 * (m : ℂ) ^ 3 + (-26 / 12 + 1 / 6 - 2 * -1) * m else 0) = 0 := by
    split_ifs <;> ring
  rw [z, zero_smul, add_zero] at h2
  exact h2

/-! ### 具体的な模型 -/

/-- 外積代数（変数は b と c の、負または 0 の番号。使わない変数 (true, 0) を一つ含む）（略記） -/
abbrev M0 := (Bool × ℕ) →₀ ℂ
abbrev Ext := CliffordAlgebra (0 : QuadraticForm ℂ M0)

/-- e_i をかける（定義）、e_i を取りのぞく（定義） -/
noncomputable def We (i : Bool × ℕ) : Module.End ℂ Ext := LinearMap.mulLeft ℂ (CliffordAlgebra.ι 0 (Finsupp.single i 1))
noncomputable def Ke (i : Bool × ℕ) : Module.End ℂ Ext := CliffordAlgebra.contractLeft (Finsupp.lapply i)

theorem We_We (i l : Bool × ℕ) : We i * We l = -(We l * We i) := by
  ext x
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := (0 : QuadraticForm ℂ M0)) (Finsupp.single i 1) (Finsupp.single l 1)
  have h0 : QuadraticMap.polar (0 : QuadraticForm ℂ M0) (Finsupp.single i 1) (Finsupp.single l 1) = 0 := by
    simp [QuadraticMap.polar]
  rw [h0, map_zero] at h
  simp only [We, LinearMap.mul_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero, ← add_mul, h, zero_mul]

theorem Ke_Ke (i l : Bool × ℕ) : Ke i * Ke l = -(Ke l * Ke i) := by
  ext x
  simp only [Ke, LinearMap.mul_apply, LinearMap.neg_apply]
  exact CliffordAlgebra.contractLeft_comm _ _ _

theorem Ke_We (i l : Bool × ℕ) : Ke i * We l = -(We l * Ke i) + (if i = l then (1 : ℂ) else 0) • 1 := by
  ext x
  simp only [Ke, We, LinearMap.mul_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.one_apply, LinearMap.mulLeft_apply]
  rw [CliffordAlgebra.contractLeft_ι_mul, Finsupp.lapply_apply, Finsupp.single_apply]
  have : (if l = i then (1 : ℂ) else 0) = if i = l then 1 else 0 := if_congr eq_comm rfl rfl
  rw [this]
  abel

theorem We_Ke (i l : Bool × ℕ) : We i * Ke l = -(Ke l * We i) + (if i = l then (1 : ℂ) else 0) • 1 := by
  rw [Ke_We l i]
  have : (if l = i then (1 : ℂ) else 0) = if i = l then 1 else 0 := if_congr eq_comm rfl rfl
  rw [this]
  abel

theorem Ke_fin (s : Bool) (x : Ext) : ∃ N : ℕ, ∀ n, N ≤ n → Ke (s, n) x = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact ⟨0, fun n _ => CliffordAlgebra.contractLeft_algebraMap _ _ _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun n hn => by
      rw [map_add, hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn), add_zero]⟩
  | ι_mul x m hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨max N ((m.support.sup fun i => i.2) + 1), fun n hn => ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 : m (s, n) = 0 := by
      by_contra hne
      have h3 : n ≤ m.support.sup fun i => i.2 :=
        Finset.le_sup (f := fun i : Bool × ℕ => i.2) (Finsupp.mem_support_iff.mpr hne)
      have := le_trans (le_max_right _ _) hn
      omega
    unfold Ke at *
    rw [CliffordAlgebra.contractLeft_ι_mul, h1, mul_zero, sub_zero, Finsupp.lapply_apply, h2, zero_smul]

/-- 具体的な b, c（定義） -/
noncomputable def bM (n : ℤ) : Module.End ℂ Ext := if n < 0 then We (true, (-n).toNat) else Ke (false, n.toNat)
noncomputable def cM (n : ℤ) : Module.End ℂ Ext := if n ≤ 0 then We (false, (-n).toNat) else Ke (true, n.toNat)

theorem ghost_model : BC bM cM := by
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun v => ?_, fun v => ?_⟩
  · unfold bM
    split_ifs
    · exact We_We _ _
    · rw [We_Ke]; simp
    · rw [Ke_We]; simp
    · exact Ke_Ke _ _
  · unfold cM
    split_ifs
    · exact We_We _ _
    · rw [We_Ke]; simp
    · rw [Ke_We]; simp
    · exact Ke_Ke _ _
  · unfold bM cM
    by_cases hm : m < 0 <;> by_cases hn : n ≤ 0
    · rw [if_pos hm, if_pos hn, if_neg (by omega), zero_smul, add_zero]; exact We_We _ _
    · rw [if_pos hm, if_neg hn, We_Ke]
      congr 2
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have := (Prod.ext_iff.mp h).2
        simp only at this
        omega
      · rw [show (-m).toNat = n.toNat by omega]
    · rw [if_neg hm, if_pos hn, Ke_We]
      congr 2
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have := (Prod.ext_iff.mp h).2
        simp only at this
        omega
      · rw [show (-n).toNat = m.toNat by omega]
    · rw [if_neg hm, if_neg hn, if_neg (by omega), zero_smul, add_zero]; exact Ke_Ke _ _
  · obtain ⟨N, hN⟩ := Ke_fin false v
    exact ⟨N, fun l hl => by unfold bM; rw [if_neg (by omega), hN _ (by omega)]⟩
  · obtain ⟨N, hN⟩ := Ke_fin true v
    exact ⟨max N 1, fun l hl => by unfold cM; rw [if_neg (by omega), hN _ (by omega)]⟩

/-! ### 重力とゴーストを合わせた模型 -/

open scoped TensorProduct

variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]

/-- 左の因子、右の因子に働かせる（定義） -/
noncomputable def lf (X : Module.End ℂ V1) : Module.End ℂ (V1 ⊗[ℂ] V2) := TensorProduct.map X LinearMap.id
noncomputable def rf (X : Module.End ℂ V2) : Module.End ℂ (V1 ⊗[ℂ] V2) := TensorProduct.map LinearMap.id X

theorem lf_mul (X Y : Module.End ℂ V1) : (lf X * lf Y : Module.End ℂ (V1 ⊗[ℂ] V2)) = lf (X * Y) :=
  TensorProduct.ext' fun x y => rfl
theorem rf_mul (X Y : Module.End ℂ V2) : (rf X * rf Y : Module.End ℂ (V1 ⊗[ℂ] V2)) = rf (X * Y) :=
  TensorProduct.ext' fun x y => rfl
theorem lf_rf (X : Module.End ℂ V1) (Y : Module.End ℂ V2) : (rf Y * lf X : Module.End ℂ (V1 ⊗[ℂ] V2)) = lf X * rf Y :=
  TensorProduct.ext' fun x y => rfl
theorem lf_add (X Y : Module.End ℂ V1) (r : ℂ) :
    (lf (X + r • (1 : Module.End ℂ V1)) : Module.End ℂ (V1 ⊗[ℂ] V2)) = lf X + r • 1 + 0 * lf Y := by
  rw [zero_mul, add_zero]
  refine TensorProduct.ext' fun x y => ?_
  show (X x + r • x) ⊗ₜ[ℂ] y = X x ⊗ₜ[ℂ] y + r • (x ⊗ₜ[ℂ] y)
  rw [TensorProduct.add_tmul, TensorProduct.smul_tmul']
theorem rf_neg_add (X : Module.End ℂ V2) (r : ℂ) :
    (rf (-X + r • (1 : Module.End ℂ V2)) : Module.End ℂ (V1 ⊗[ℂ] V2)) = -rf X + r • 1 := by
  refine TensorProduct.ext' fun x y => ?_
  show x ⊗ₜ[ℂ] (-X y + r • y) = -(x ⊗ₜ[ℂ] X y) + r • (x ⊗ₜ[ℂ] y)
  rw [TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
theorem rf_neg (X : Module.End ℂ V2) : (rf (-X) : Module.End ℂ (V1 ⊗[ℂ] V2)) = -rf X :=
  TensorProduct.ext' fun x y => TensorProduct.tmul_neg x (X y)

theorem fin_t (F : ℤ → Module.End ℂ (V1 ⊗[ℂ] V2)) (hF : ∀ x y, ∃ N : ℤ, ∀ l, N ≤ l → F l (x ⊗ₜ[ℂ] y) = 0) (v : V1 ⊗[ℂ] V2) :
    ∃ N : ℤ, ∀ l, N ≤ l → F l v = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, fun l _ => map_zero _⟩
  | tmul x y => exact hF x y
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun l hl => by
      rw [map_add, hN l (le_trans (le_max_left _ _) hl), hM l (le_trans (le_max_right _ _) hl), add_zero]⟩

theorem fin_l {X : ℤ → Module.End ℂ V1} (h : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → X l v = 0) (v : V1 ⊗[ℂ] V2) :
    ∃ N : ℤ, ∀ l, N ≤ l → (lf (X l) : Module.End ℂ (V1 ⊗[ℂ] V2)) v = 0 :=
  fin_t _ (fun x y => by
    obtain ⟨N, hN⟩ := h x
    refine ⟨N, fun l hl => ?_⟩
    show X l x ⊗ₜ[ℂ] y = 0
    rw [hN l hl, TensorProduct.zero_tmul]) v
theorem fin_r {X : ℤ → Module.End ℂ V2} (h : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → X l v = 0) (v : V1 ⊗[ℂ] V2) :
    ∃ N : ℤ, ∀ l, N ≤ l → (rf (X l) : Module.End ℂ (V1 ⊗[ℂ] V2)) v = 0 :=
  fin_t _ (fun x y => by
    obtain ⟨N, hN⟩ := h y
    refine ⟨N, fun l hl => ?_⟩
    show x ⊗ₜ[ℂ] X l y = 0
    rw [hN l hl, TensorProduct.tmul_zero]) v

/-- `anomaly_free` の仮定は、任意の `Grav` と `BC` のテンソル積でみたされる -/
theorem full_model {j k w : ℤ → Module.End ℂ V1} (g : Grav j k w) {b c : ℤ → Module.End ℂ V2} (h : BC b c) :
    Grav (V := V1 ⊗[ℂ] V2) (fun n => lf (j n)) (fun n => lf (k n)) (fun n => lf (w n)) ∧
    BC (V := V1 ⊗[ℂ] V2) (fun n => rf (b n)) (fun n => rf (c n)) ∧
    ∀ (X : Module.End ℂ V1) (Y : Module.End ℂ V2), (rf Y * lf X : Module.End ℂ (V1 ⊗[ℂ] V2)) = lf X * rf Y := by
  refine ⟨⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fin_l g.finj, fin_l g.fink,
    ⟨fun m n => ?_, fin_l g.ww.fin⟩⟩, ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fin_r h.finb, fin_r h.finc⟩, lf_rf⟩
  · rw [lf_mul, lf_mul, g.jj]
  · rw [lf_mul, lf_mul, g.kk]
  · rw [lf_mul, lf_mul, g.jk, lf_add _ 0, zero_mul, add_zero]
  · rw [lf_mul, lf_mul, g.jw]
  · rw [lf_mul, lf_mul, g.kw]
  · rw [lf_mul, lf_mul, g.ww.comm, lf_add _ 0, zero_mul, add_zero]
  · rw [rf_mul, rf_mul, h.bb, rf_neg]
  · rw [rf_mul, rf_mul, h.cc, rf_neg]
  · rw [rf_mul, rf_mul, h.bc, rf_neg_add]

end CFT.Ghost
