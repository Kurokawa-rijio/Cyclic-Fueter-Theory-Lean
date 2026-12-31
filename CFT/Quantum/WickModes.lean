/-
  XV.13 の部品（B）：周期 1 の円の上の、質量 0 の自由場のモードの計算（`WickFock`・`WickProduct` の準備）。

  二組の振動子 a_n, b_n（零モード a₀ = b₀ を共有）について、W(y) を消滅部分 P（右の状態に作用、v ごとに有限和）と
  生成部分 Q（左の状態に作用、l ごとに有限和）に分け、:Wᵏ: = Σ C(k,j) Qʲ ⊗ Pᵏ⁻ʲ の行列要素と、L_n との交換子を計算する。
  * `rel_L`：[L_m, W(y)] は e^{−2πimy} × (a の側の微分) で、並べかえで出る数は −γ²(m + 1)e^{−2πimy}。
  * `core2`・`core4`：:W²:, :W⁴: との交換子（余分な項は k(k−1)/2 × 数 × :Wᵏ⁻²:）。
  * `TF_comm`：三角多項式 ξ から作った t[ξ] の交換関係。中心項は i/(24π)∫ηξ‴ の ±1 倍。
  範囲：代数だけ（内積、完備化は扱わない）。よく知られている計算で、新しい結果ではない。
-/
import CFT.Quantum.GravityCentral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option maxHeartbeats 1000000

namespace CFT.WickF

open Function Finset CFT.Vir

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ### 指数関数 -/

/-- e^{2πikx}（定義） -/
noncomputable def ex (k : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k * x)

/-- 2πi（定義） -/
noncomputable def tpi : ℂ := 2 * Real.pi * Complex.I

theorem tpi_ne : tpi ≠ 0 := by
  unfold tpi
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

theorem ex_zero (x : ℝ) : ex 0 x = 1 := by simp [ex]

theorem ex_add (j k : ℤ) (x : ℝ) : ex (j + k) x = ex j x * ex k x := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ex_neg (k : ℤ) (x : ℝ) : ex k (-x) = ex (-k) x := by
  unfold ex
  congr 1
  push_cast
  ring

theorem ex_inv (k : ℤ) (x : ℝ) : ex k x * ex (-k) x = 1 := by rw [← ex_add, add_neg_cancel, ex_zero]

theorem ex_deriv (k : ℤ) (x : ℝ) : HasDerivAt (ex k) (tpi * k * ex k x) x := by
  have h := ((hasDerivAt_id x).ofReal_comp.const_mul (2 * Real.pi * Complex.I * k : ℂ)).cexp
  refine HasDerivAt.congr_deriv (f := ex k) h ?_
  show Complex.exp (2 * Real.pi * Complex.I * k * x) * (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ)) = _
  unfold tpi ex
  push_cast
  ring

theorem ex_int (k : ℤ) : ∫ x in (0 : ℝ)..1, ex k x = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · subst h
    simp [ex_zero]
  · rw [if_neg h]
    have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := mul_ne_zero tpi_ne (Int.cast_ne_zero.mpr h)
    unfold ex
    rw [integral_exp_mul_complex hc]
    have e1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ) : ℂ) = k * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [e1]
    simp

/-! ### 局所有限な作用素の和 -/

/-- v ごとに、有限個を除いて 0（定義） -/
def LF (A : ℕ → Module.End ℂ V) : Prop := ∀ v, ∃ N : ℕ, ∀ k, N ≤ k → A k v = 0

theorem LF.supp {A : ℕ → Module.End ℂ V} (h : LF A) (c : ℕ → ℂ) (v : V) : (support fun k => c k • A k v).Finite := by
  obtain ⟨N, hN⟩ := h v
  refine (Set.finite_lt_nat N).subset fun k hk => ?_
  by_contra hc
  exact hk (by
    show c k • A k v = 0
    rw [hN k (not_lt.mp hc), smul_zero])

/-- Σ c_k A_k（v ごとに有限和、定義） -/
noncomputable def S {A : ℕ → Module.End ℂ V} (h : LF A) (c : ℕ → ℂ) : Module.End ℂ V where
  toFun v := ∑ᶠ k, c k • A k v
  map_add' v w := by
    simp only [map_add, smul_add]
    exact finsum_add_distrib (h.supp c v) (h.supp c w)
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply]
    rw [smul_finsum' r (h.supp c v)]
    exact finsum_congr fun k => smul_comm _ _ _

theorem S_sum {A : ℕ → Module.End ℂ V} (h : LF A) (c : ℕ → ℂ) {v : V} {N : ℕ} (hN : ∀ k, N ≤ k → A k v = 0) :
    S h c v = ∑ k ∈ range N, c k • A k v := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  by_contra hc
  have hc' : N ≤ k := by simpa using hc
  exact hk (by
    show c k • A k v = 0
    rw [hN k hc', smul_zero])

theorem S_congr {A G : ℕ → Module.End ℂ V} (hA : LF A) (hG : LF G) {c d : ℕ → ℂ} (h : ∀ k, c k • A k = d k • G k) : S hA c = S hG d :=
  LinearMap.ext fun v => finsum_congr fun k => LinearMap.congr_fun (h k) v

theorem S_comm {A G : ℕ → Module.End ℂ V} (hA : LF A) (hG : LF G) {E : Module.End ℂ V} {c e : ℕ → ℂ}
    (h : ∀ k, c k • (E * A k) = c k • (A k * E) + e k • G k) : E * S hA c = S hA c * E + S hG e := by
  apply LinearMap.ext
  intro v
  obtain ⟨N1, h1⟩ := hA v
  obtain ⟨N2, h2⟩ := hA (E v)
  obtain ⟨N3, h3⟩ := hG v
  show E (S hA c v) = S hA c (E v) + S hG e v
  rw [S_sum hA c (N := N1 + N2 + N3) (fun k hk => h1 k (by omega)), S_sum hA c (N := N1 + N2 + N3) (fun k hk => h2 k (by omega)),
    S_sum hG e (N := N1 + N2 + N3) (fun k hk => h3 k (by omega)), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact LinearMap.congr_fun (h k) v

theorem S_smul {A : ℕ → Module.End ℂ V} (hA : LF A) (r : ℂ) (c : ℕ → ℂ) : S hA (fun k => r * c k) = r • S hA c := by
  apply LinearMap.ext
  intro v
  obtain ⟨N, h⟩ := hA v
  show S hA _ v = r • S hA c v
  rw [S_sum hA _ h, S_sum hA _ h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _

theorem lf_single (j : ℕ) : LF fun k : ℕ => (if k = j then 1 else 0 : Module.End ℂ V) := fun v => ⟨j + 1, fun k hk => by
  show (if k = j then 1 else 0 : Module.End ℂ V) v = 0
  rw [if_neg (by omega)]
  rfl⟩

/-- 数だけの交換子 -/
theorem S_comm1 {A : ℕ → Module.End ℂ V} (hA : LF A) {E : Module.End ℂ V} {c : ℕ → ℂ} (j : ℕ) (r : ℂ)
    (h : ∀ k, c k • (E * A k) = c k • (A k * E) + (if k = j then r else 0) • (1 : Module.End ℂ V)) : E * S hA c = S hA c * E + r • (1 : Module.End ℂ V) := by
  rw [S_comm hA (lf_single j) (e := fun _ => r) fun k => by
    rw [h k]
    split_ifs <;> simp]
  congr 1
  apply LinearMap.ext
  intro v
  show ∑ᶠ k, r • (if k = j then 1 else 0 : Module.End ℂ V) v = r • v
  rw [finsum_eq_single _ j fun k hk => by rw [if_neg hk]; simp, if_pos rfl]
  rfl

theorem S_comm0 {A : ℕ → Module.End ℂ V} (hA : LF A) {E : Module.End ℂ V} (c : ℕ → ℂ) (h : ∀ k, E * A k = A k * E) :
    E * S hA c = S hA c * E := by
  have := S_comm1 hA (E := E) (c := c) 0 0 fun k => by rw [h k]; simp
  rw [this, zero_smul, add_zero]

theorem S_commS {A G : ℕ → Module.End ℂ V} (hA : LF A) (hG : LF G) (c d : ℕ → ℂ) (h : ∀ i k, A i * G k = G k * A i) :
    S hA c * S hG d = S hG d * S hA c :=
  S_comm0 hG d fun k => (S_comm0 hA c fun i => (h i k).symm).symm

/-! ### 振動子の半分の和 -/

variable {a b : ℤ → Module.End ℂ V}

theorem LFo (h : Osc a) (m : ℤ) : LF fun k : ℕ => a (m + k) := fun v => by
  obtain ⟨N, hN⟩ := h.fin v
  exact ⟨(N - m).toNat, fun k hk => hN _ (by omega)⟩

/-- Σ_{k≥1} a_k e^{2πikx}/k（定義） -/
noncomputable def Af (h : Osc a) (x : ℝ) : Module.End ℂ V := S (LFo h 1) fun k => ex (1 + k) x * ((1 + k : ℤ) : ℂ)⁻¹

/-- Σ_{k≥m} a_k e^{2πikx}（定義） -/
noncomputable def Hf (h : Osc a) (m : ℤ) (x : ℝ) : Module.End ℂ V := S (LFo h m) fun k => ex (m + k) x

theorem k_ne (k : ℕ) : ((1 + k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)

theorem Hf_step (h : Osc a) (m : ℤ) (x : ℝ) : Hf h m x = ex m x • a m + Hf h (m + 1) x := by
  apply LinearMap.ext
  intro v
  obtain ⟨N, hN⟩ := LFo h m v
  show S _ _ v = ex m x • a m v + S _ _ v
  rw [S_sum (LFo h m) _ (N := N + 1) fun k hk => hN k (by omega), S_sum (LFo h (m + 1)) _ (N := N) fun k hk => by
    have := hN (k + 1) (by omega)
    beta_reduce at this ⊢
    rw [← this]
    congr 2
    push_cast
    ring, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + 1 + k by push_cast; ring]

theorem L_Af (h : Osc a) (m : ℤ) (x : ℝ) : L h m * Af h x = Af h x * L h m - ex (-m) x • Hf h (m + 1) x := by
  have := S_comm (LFo h 1) (LFo h (m + 1)) (E := L h m) (c := fun k => ex (1 + k) x * ((1 + k : ℤ) : ℂ)⁻¹)
    (e := fun k => -ex (-m) x * ex (m + 1 + k) x) fun k => by
      have e1 : ex (1 + k) x = ex (-m) x * ex (m + 1 + k) x := by
        rw [← ex_add]
        congr 1
        ring
      have hk := k_ne k
      rw [L_a, smul_sub, smul_smul, show m + (1 + (k : ℤ)) = m + 1 + k by ring, mul_assoc, inv_mul_cancel₀ hk, mul_one, e1]
      module
  rw [S_smul] at this
  unfold Af Hf
  rw [this]
  module

theorem a_Af (h : Osc a) (j : ℤ) (x : ℝ) : a j * Af h x = Af h x * a j + (if j < 0 then -ex (-j) x else 0) • (1 : Module.End ℂ V) := by
  refine S_comm1 (LFo h 1) (-j - 1).toNat _ fun k => ?_
  beta_reduce
  rw [h.comm j (1 + k), smul_add, smul_smul]
  congr 2
  by_cases hj : j + (1 + (k : ℤ)) = 0
  · have hk := k_ne k
    have e : j = -(1 + (k : ℤ)) := by omega
    rw [if_pos hj, if_pos (by omega), if_pos (by omega), show -j = 1 + (k : ℤ) by omega]
    have ec : (j : ℂ) = -((1 + k : ℤ) : ℂ) := by
      rw [e]
      push_cast
      ring
    rw [ec, mul_neg, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  · rw [if_neg hj, mul_zero]
    by_cases hj0 : j < 0
    · rw [if_neg (by omega)]
    · rw [if_neg hj0, ite_self]

theorem Hf_Af (h : Osc a) {m : ℤ} (hm : 0 ≤ m) (x y : ℝ) : Hf h m x * Af h y = Af h y * Hf h m x :=
  S_commS _ _ _ _ fun i k => by
    rw [h.comm, if_neg (by omega), zero_smul, add_zero]

theorem Af_X (h : Osc a) {X : Module.End ℂ V} (hX : ∀ k, k ≠ 0 → a k * X = X * a k) (x : ℝ) : X * Af h x = Af h x * X :=
  S_comm0 _ _ fun k => (hX _ (by omega)).symm

theorem Hf_X (h : Osc a) {X : Module.End ℂ V} (hX : ∀ k, k ≠ 0 → a k * X = X * a k) {m : ℤ} (hm : 1 ≤ m) (x : ℝ) : X * Hf h m x = Hf h m x * X :=
  S_comm0 _ _ fun k => (hX _ (by omega)).symm

/-- [a_k, X] = δ_{k0} なら [L_n, X] = a_n -/
theorem L_X (h : Osc a) {X : Module.End ℂ V} (hX : ∀ k, a k * X = X * a k + (if k = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ V)) (n : ℤ) :
    L h n * X = X * L h n + a n := by
  have tr : ∀ i j, a i * a j * X = X * (a i * a j) + (if j = 0 then (1 : ℂ) else 0) • a i + (if i = 0 then (1 : ℂ) else 0) • a j := fun i j => by
    rw [mul_assoc, hX j, mul_add, ← mul_assoc, hX i, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, mul_assoc]
    abel
  have hN : ∀ i j, No a i j * X = X * No a i j + ((if j = 0 then (1 : ℂ) else 0) • a i + (if i = 0 then (1 : ℂ) else 0) • a j) := fun i j => by
    unfold No
    split_ifs with hp <;> rw [tr] <;> simp_all <;> abel
  apply LinearMap.ext
  intro v
  have s1 : (support fun k => X (No a (n - k) k v)).Finite := (No_supp h n v).subset fun k hk hz => hk (by
    have : No a (n - k) k v = 0 := hz
    show X (No a (n - k) k v) = 0
    rw [this, map_zero])
  have s2 : (support fun k : ℤ => (if k = 0 then (1 : ℂ) else 0) • a (n - k) v).Finite :=
    (Set.finite_singleton (0 : ℤ)).subset fun k hk => by
      by_contra hc
      have : ¬(k = 0) := hc
      exact hk (by simp [this])
  have s3 : (support fun k : ℤ => (if n - k = 0 then (1 : ℂ) else 0) • a k v).Finite :=
    (Set.finite_singleton n).subset fun k hk => by
      by_contra hc
      have : ¬(n - k = 0) := fun e => hc (by simp only [Set.mem_singleton_iff]; omega)
      exact hk (by simp only [this, if_false, zero_smul])
  have e2 : ∑ᶠ k : ℤ, (if k = 0 then (1 : ℂ) else 0) • a (n - k) v = a n v := by
    rw [finsum_eq_single _ 0 fun k hk => by simp [hk]]
    simp
  have e3 : ∑ᶠ k : ℤ, (if n - k = 0 then (1 : ℂ) else 0) • a k v = a n v := by
    rw [finsum_eq_single _ n fun k hk => by
      have : ¬(n - k = 0) := fun e => hk (by omega)
      simp only [this, if_false, zero_smul]]
    simp
  show L h n (X v) = X (L h n v) + a n v
  have e0 : ∑ᶠ k, No a (n - k) k (X v) = ∑ᶠ k, (X (No a (n - k) k v) + ((if k = 0 then (1 : ℂ) else 0) • a (n - k) v + (if n - k = 0 then (1 : ℂ) else 0) • a k v)) :=
    finsum_congr fun k => LinearMap.congr_fun (hN (n - k) k) v
  rw [L_apply, L_apply, map_smul, lin_finsum X (No_supp h n v), e0, finsum_add_distrib s1 ((s2.union s3).subset (support_add _ _)), finsum_add_distrib s2 s3, e2, e3]
  module

/-! ### 左右の状態の組 -/

variable {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ]

variable (V Λ) in
/-- 二組の振動子（零モードを共有）と、左の状態への（転置の）作用。a′_n は a_{−n} の転置、X′ は W の零モードの転置（定義） -/
structure Two where
  a : ℤ → Module.End ℂ V
  b : ℤ → Module.End ℂ V
  a' : ℤ → Module.End ℂ Λ
  b' : ℤ → Module.End ℂ Λ
  X' : Module.End ℂ Λ
  B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ
  ha : Osc a
  hb : Osc b
  ha' : Osc a'
  hb' : Osc b'
  ab : ∀ m n, a m * b n = b n * a m
  ab' : ∀ m n, a' m * b' n = b' n * a' m
  z0 : a 0 = b 0
  aX : ∀ k, a' k * X' = X' * a' k + (if k = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ Λ)
  bX : ∀ k, b' k * X' = X' * b' k + (if k = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ Λ)
  tra : ∀ n l v, B (a' n l) v = B l (a (-n) v)
  trb : ∀ n l v, B (b' n l) v = B l (b (-n) v)

namespace Two

variable (D : Two V Λ)

/-- 向きの入れかえ（定義） -/
def swap : Two V Λ where
  a := D.b
  b := D.a
  a' := D.b'
  b' := D.a'
  X' := D.X'
  B := D.B
  ha := D.hb
  hb := D.ha
  ha' := D.hb'
  hb' := D.ha'
  ab m n := (D.ab n m).symm
  ab' m n := (D.ab' n m).symm
  z0 := D.z0.symm
  aX := D.bX
  bX := D.aX
  tra := D.trb
  trb := D.tra

/-- W(y) の消滅部分（定義） -/
noncomputable def P (γ : ℂ) (y : ℝ) : Module.End ℂ V := γ • (Af D.ha y + Af D.hb (-y))

/-- W(y) の零モードと生成部分の、左の状態への作用（定義） -/
noncomputable def Q (γ : ℂ) (y : ℝ) : Module.End ℂ Λ := γ • (D.X' - Af D.ha' (-y) - Af D.hb' y)

theorem P_swap (γ : ℂ) (y : ℝ) : D.swap.P γ (-y) = D.P γ y := by
  show γ • (Af D.hb (-y) + Af D.ha (- -y)) = γ • (Af D.ha y + Af D.hb (-y))
  rw [neg_neg, add_comm]

theorem Q_swap (γ : ℂ) (y : ℝ) : D.swap.Q γ (-y) = D.Q γ y := by
  show γ • (D.X' - Af D.hb' (- -y) - Af D.ha' (-y)) = γ • (D.X' - Af D.ha' (-y) - Af D.hb' y)
  rw [neg_neg, sub_right_comm]

theorem a_P (γ : ℂ) (y : ℝ) (j : ℤ) : D.a j * D.P γ y = D.P γ y * D.a j + (γ * if j < 0 then -ex (-j) y else 0) • (1 : Module.End ℂ V) := by
  have h1 := a_Af D.ha j y
  have h2 : D.a j * Af D.hb (-y) = Af D.hb (-y) * D.a j := S_comm0 _ _ fun k => D.ab _ _
  unfold P
  rw [mul_smul_comm, mul_add, h1, h2, smul_mul_assoc, add_mul]
  module

theorem a_Q (γ : ℂ) (y : ℝ) (j : ℤ) : D.Q γ y * D.a' (-j) = D.a' (-j) * D.Q γ y + (γ * if j < 0 then 0 else -ex (-j) y) • (1 : Module.End ℂ Λ) := by
  have h1 := a_Af D.ha' (-j) (-y)
  have h2 : D.a' (-j) * Af D.hb' y = Af D.hb' y * D.a' (-j) := S_comm0 _ _ fun k => D.ab' _ _
  have h3 := D.aX (-j)
  have e : (if j < 0 then (0 : ℂ) else -ex (-j) y) = (if -j < 0 then -ex (- -j) (-y) else 0) - (if -j = 0 then (1 : ℂ) else 0) := by
    rcases lt_trichotomy j 0 with h | h | h
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), sub_zero]
    · subst h
      simp [ex_zero]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), sub_zero, ex_neg, neg_neg]
  rw [e]
  unfold Q
  rw [mul_smul_comm, mul_sub, mul_sub, h1, h2, h3, smul_mul_assoc, sub_mul, sub_mul]
  module

/-- L_m と W の交換子で出る和を、a の側の微分と有限個の項に分けた形（定義） -/
def Phi (γ : ℂ) (y : ℝ) (m : ℤ) : Prop := ∃ (F : Module.End ℂ V) (F' : Module.End ℂ Λ) (f1 f2 : ℂ),
    Hf D.ha (m + 1) y = Hf D.ha 0 y + F ∧ Hf D.ha' (-m) (-y) = Hf D.ha' 1 (-y) - F' ∧
    F * D.P γ y = D.P γ y * F + f1 • (1 : Module.End ℂ V) ∧ D.Q γ y * F' = F' * D.Q γ y + f2 • (1 : Module.End ℂ Λ) ∧
    f1 + f2 = γ * (m + 1) ∧ ∀ l v, D.B (F' l) v = D.B l (F v)

theorem phi (γ : ℂ) (y : ℝ) (m : ℤ) : D.Phi γ y m := by
  have one : ∀ j : ℤ, ex j y * (γ * if j < 0 then -ex (-j) y else 0) + ex j y * (γ * if j < 0 then 0 else -ex (-j) y) = -γ := fun j => by
    have := ex_inv j y
    split_ifs
    · linear_combination -γ * this
    · linear_combination -γ * this
  refine Int.inductionOn' (C := D.Phi γ y) m (-1) ?_ (fun k _ ih => ?_) (fun k _ ih => ?_)
  · refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, fun l v => ?_⟩
    · rw [add_zero]
      rfl
    · rw [sub_zero]
      rfl
    · simp
    · simp
    · simp
    · simp
  · obtain ⟨F, F', f1, f2, h1, h2, h3, h4, h5, h6⟩ := ih
    have s1 := Hf_step D.ha (k + 1) y
    have s2 := Hf_step D.ha' (-(k + 1)) (-y)
    rw [show -(k + 1) + 1 = -k by ring, ex_neg, neg_neg] at s2
    have p := D.a_P γ y (k + 1)
    have q := D.a_Q γ y (k + 1)
    refine ⟨F - ex (k + 1) y • D.a (k + 1), F' - ex (k + 1) y • D.a' (-(k + 1)), f1 - ex (k + 1) y * (γ * if k + 1 < 0 then -ex (-(k + 1)) y else 0),
      f2 - ex (k + 1) y * (γ * if k + 1 < 0 then 0 else -ex (-(k + 1)) y), ?_, ?_, ?_, ?_, ?_, fun l v => ?_⟩
    · rw [← add_sub_assoc, ← h1, s1]
      abel
    · rw [s2, h2]
      abel
    · rw [sub_mul, mul_sub, h3, smul_mul_assoc, p, mul_smul_comm]
      module
    · rw [sub_mul, mul_sub, h4, mul_smul_comm, q, smul_mul_assoc]
      module
    · push_cast
      linear_combination h5 - one (k + 1)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h6, D.tra, neg_neg]
  · obtain ⟨F, F', f1, f2, h1, h2, h3, h4, h5, h6⟩ := ih
    have s1 := Hf_step D.ha k y
    have s2 := Hf_step D.ha' (-k) (-y)
    rw [ex_neg, neg_neg] at s2
    have p := D.a_P γ y k
    have q := D.a_Q γ y k
    refine ⟨F + ex k y • D.a k, F' + ex k y • D.a' (-k), f1 + ex k y * (γ * if k < 0 then -ex (-k) y else 0),
      f2 + ex k y * (γ * if k < 0 then 0 else -ex (-k) y), ?_, ?_, ?_, ?_, ?_, fun l v => ?_⟩
    · rw [sub_add_cancel, s1, h1]
      abel
    · rw [show -(k - 1) = -k + 1 by ring]
      rw [h2] at s2
      rw [← sub_sub, s2]
      abel
    · rw [add_mul, mul_add, h3, smul_mul_assoc, p, mul_smul_comm]
      module
    · rw [add_mul, mul_add, h4, mul_smul_comm, q, smul_mul_assoc]
      module
    · push_cast
      linear_combination h5 + one k
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h6, D.tra, neg_neg]

end Two

/-! ### 交換子の形 -/

/-- T（右）と T′（左）が W = Q + P と交換するときの形。x は微分の係数、f は並べかえで出る数（定義） -/
def Rel (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P J : Module.End ℂ V) (Q J' : Module.End ℂ Λ) (T : Module.End ℂ V) (T' : Module.End ℂ Λ) (x f : ℂ) : Prop :=
  ∃ (F : Module.End ℂ V) (F' : Module.End ℂ Λ) (f1 f2 : ℂ), T * P = P * T + x • J + F ∧ Q * T' = T' * Q + x • J' - F' ∧
    F * P = P * F + f1 • (1 : Module.End ℂ V) ∧ Q * F' = F' * Q + f2 • (1 : Module.End ℂ Λ) ∧ f1 + f2 = f ∧
    (∀ l v, B (F' l) v = B l (F v)) ∧ ∀ l v, B (T' l) v = B l (T v)

section rel

variable {B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ} {P J : Module.End ℂ V} {Q J' : Module.End ℂ Λ} {T T1 T2 : Module.End ℂ V} {T' T1' T2' : Module.End ℂ Λ}
  {x f x1 f1 x2 f2 : ℂ}

theorem Rel.zero : Rel B P J Q J' 0 0 0 0 :=
  ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem Rel.one : Rel B P J Q J' 1 1 0 0 :=
  ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem Rel.add (h1 : Rel B P J Q J' T1 T1' x1 f1) (h2 : Rel B P J Q J' T2 T2' x2 f2) : Rel B P J Q J' (T1 + T2) (T1' + T2') (x1 + x2) (f1 + f2) := by
  obtain ⟨F, F', p, q, a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨G, G', r, s, b1, b2, b3, b4, b5, b6, b7⟩ := h2
  refine ⟨F + G, F' + G', p + r, q + s, ?_, ?_, ?_, ?_, ?_, fun l v => ?_, fun l v => ?_⟩
  · rw [add_mul, mul_add, a1, b1]; module
  · rw [add_mul, mul_add, a2, b2]; module
  · rw [add_mul, mul_add, a3, b3]; module
  · rw [add_mul, mul_add, a4, b4]; module
  · rw [← a5, ← b5]; ring
  · simp only [LinearMap.add_apply, map_add, a6, b6]
  · simp only [LinearMap.add_apply, map_add, a7, b7]

theorem Rel.smul (h1 : Rel B P J Q J' T T' x f) (r : ℂ) : Rel B P J Q J' (r • T) (r • T') (r * x) (r * f) := by
  obtain ⟨F, F', p, q, a1, a2, a3, a4, a5, a6, a7⟩ := h1
  refine ⟨r • F, r • F', r * p, r * q, ?_, ?_, ?_, ?_, ?_, fun l v => ?_, fun l v => ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, a1]; module
  · rw [smul_mul_assoc, mul_smul_comm, a2]; module
  · rw [smul_mul_assoc, mul_smul_comm, a3]; module
  · rw [smul_mul_assoc, mul_smul_comm, a4]; module
  · rw [← a5]; ring
  · simp only [LinearMap.smul_apply, map_smul, a6]
  · simp only [LinearMap.smul_apply, map_smul, a7]

/-- :W²: の行列要素（定義） -/
def W2 (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P : Module.End ℂ V) (Q : Module.End ℂ Λ) (l : Λ) (v : V) : ℂ :=
  B l (P (P v)) + 2 * B (Q l) (P v) + B (Q (Q l)) v

/-- :W⁴: の行列要素（定義） -/
def W4 (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P : Module.End ℂ V) (Q : Module.End ℂ Λ) (l : Λ) (v : V) : ℂ :=
  B l (P (P (P (P v)))) + 4 * B (Q l) (P (P (P v))) + 6 * B (Q (Q l)) (P (P v)) + 4 * B (Q (Q (Q l))) (P v) + B (Q (Q (Q (Q l)))) v

/-- 2:JW: の行列要素（定義） -/
def N1 (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P J : Module.End ℂ V) (Q J' : Module.End ℂ Λ) (l : Λ) (v : V) : ℂ :=
  2 * (B l (J (P v)) + B (Q l) (J v) + B (J' l) (P v) + B (J' (Q l)) v)

/-- 4:JW³: の行列要素（定義） -/
def N2 (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P J : Module.End ℂ V) (Q J' : Module.End ℂ Λ) (l : Λ) (v : V) : ℂ :=
  4 * (B l (J (P (P (P v)))) + 3 * B (Q l) (J (P (P v))) + 3 * B (Q (Q l)) (J (P v)) + B (Q (Q (Q l))) (J v)
    + B (J' l) (P (P (P v))) + 3 * B (J' (Q l)) (P (P v)) + 3 * B (J' (Q (Q l))) (P v) + B (J' (Q (Q (Q l)))) v)

theorem pw {F : Module.End ℂ V} (hT : T * P = P * T + x • J + F) (v : V) : P (T v) = T (P v) - x • J v - F v := by
  have : T (P v) = P (T v) + x • J v + F v := LinearMap.congr_fun hT v
  rw [this]
  abel

/-- [T, :W²:] = x · 2:JW: − f -/
theorem core2 (h : Rel B P J Q J' T T' x f) (hJ : P * J = J * P) (hJ' : Q * J' = J' * Q) (l : Λ) (v : V) :
    W2 B P Q (T' l) v - W2 B P Q l (T v) = x * N1 B P J Q J' l v - f * B l v := by
  obtain ⟨F, F', p, q, a1, a2, a3, a4, rfl, a6, a7⟩ := h
  have b1 : ∀ v, P (T v) = T (P v) - x • J v - F v := pw a1
  have b2 : ∀ l, Q (T' l) = T' (Q l) + x • J' l - F' l := fun l => LinearMap.congr_fun a2 l
  have b3 : ∀ v, P (F v) = F (P v) - p • v := fun v => by
    have : F (P v) = P (F v) + p • v := LinearMap.congr_fun a3 v
    rw [this]
    abel
  have b4 : ∀ l, Q (F' l) = F' (Q l) + q • l := fun l => LinearMap.congr_fun a4 l
  have b5 : ∀ v, P (J v) = J (P v) := fun v => LinearMap.congr_fun hJ v
  have b6 : ∀ l, Q (J' l) = J' (Q l) := fun l => LinearMap.congr_fun hJ' l
  unfold W2 N1
  simp only [b1, b2, b3, b4, b5, b6, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a6, a7]
  ring

/-- [T, :W⁴:] = x · 4:JW³: − 6f:W²: -/
theorem core4 (h : Rel B P J Q J' T T' x f) (hJ : P * J = J * P) (hJ' : Q * J' = J' * Q) (l : Λ) (v : V) :
    W4 B P Q (T' l) v - W4 B P Q l (T v) = x * N2 B P J Q J' l v - 6 * f * W2 B P Q l v := by
  obtain ⟨F, F', p, q, a1, a2, a3, a4, rfl, a6, a7⟩ := h
  have b1 : ∀ v, P (T v) = T (P v) - x • J v - F v := pw a1
  have b2 : ∀ l, Q (T' l) = T' (Q l) + x • J' l - F' l := fun l => LinearMap.congr_fun a2 l
  have b3 : ∀ v, P (F v) = F (P v) - p • v := fun v => by
    have : F (P v) = P (F v) + p • v := LinearMap.congr_fun a3 v
    rw [this]
    abel
  have b4 : ∀ l, Q (F' l) = F' (Q l) + q • l := fun l => LinearMap.congr_fun a4 l
  have b5 : ∀ v, P (J v) = J (P v) := fun v => LinearMap.congr_fun hJ v
  have b6 : ∀ l, Q (J' l) = J' (Q l) := fun l => LinearMap.congr_fun hJ' l
  unfold W4 W2 N2
  simp only [b1, b2, b3, b4, b5, b6, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a6, a7]
  ring

end rel

/-! ### L_m と W -/

namespace Two

variable (D : Two V Λ)

theorem tr_No (i j : ℤ) (l : Λ) (v : V) : D.B (No D.a' i j l) v = D.B l (No D.a (-i) (-j) v) := by
  rw [No_symm D.a (-i) (-j)]
  unfold No
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos (by omega)]
    simp only [LinearMap.mul_apply, D.tra]
  · rw [if_neg h, if_neg (by omega)]
    simp only [LinearMap.mul_apply, D.tra]

theorem tr_L (m : ℤ) (l : Λ) (v : V) : D.B (L D.ha' (-m) l) v = D.B l (L D.ha m v) := by
  rw [L_apply, L_apply, map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  have e1 : D.B (∑ᶠ k, No D.a' (-m - k) k l) v = ∑ᶠ k, D.B (No D.a' (-m - k) k l) v :=
    (D.B.flip v).toAddMonoidHom.map_finsum (No_supp D.ha' (-m) l)
  have e2 : D.B l (∑ᶠ k, No D.a (m - k) k v) = ∑ᶠ k, D.B l (No D.a (m - k) k v) :=
    (D.B l).toAddMonoidHom.map_finsum (No_supp D.ha m v)
  rw [e1, e2, ← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k => ?_
  rw [tr_No, Equiv.neg_apply, neg_neg, show -(-m - -k) = m - k by ring]

theorem rel_L (γ : ℂ) (y : ℝ) (m : ℤ) :
    Rel D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) (L D.ha m) (L D.ha' (-m)) (-γ * ex (-m) y) (-γ ^ 2 * ((m + 1) * ex (-m) y)) := by
  obtain ⟨F, F', f1, f2, h1, h2, h3, h4, h5, h6⟩ := D.phi γ y m
  refine ⟨(-γ * ex (-m) y) • F, (-γ * ex (-m) y) • F', (-γ * ex (-m) y) * f1, (-γ * ex (-m) y) * f2, ?_, ?_, ?_, ?_, ?_, fun l v => ?_, D.tr_L m⟩
  · have e1 := L_Af D.ha m y
    have e2 : L D.ha m * Af D.hb (-y) = Af D.hb (-y) * L D.ha m := S_comm0 _ _ fun k => (GravC.L_commute D.ha _ (fun j => (D.ab _ _).symm) m).symm
    unfold P
    rw [mul_smul_comm, mul_add, e1, e2, h1, smul_mul_assoc, add_mul]
    module
  · have e1 := L_Af D.ha' (-m) (-y)
    have e2 : L D.ha' (-m) * Af D.hb' y = Af D.hb' y * L D.ha' (-m) := S_comm0 _ _ fun k => (GravC.L_commute D.ha' _ (fun j => (D.ab' _ _).symm) (-m)).symm
    have e3 := L_X D.ha' D.aX (-m)
    have e4 := Hf_step D.ha' (-m) (-y)
    have e5 := ex_inv m y
    rw [ex_neg, neg_neg, h2] at e4
    rw [ex_neg, neg_neg] at e1
    have e6 : ex (-m) y • (ex m y • D.a' (-m) + Hf D.ha' (-m + 1) (-y)) = D.a' (-m) + ex (-m) y • Hf D.ha' (-m + 1) (-y) := by
      rw [smul_add, smul_smul, mul_comm, e5, one_smul]
    rw [← e4] at e6
    unfold Q
    rw [mul_smul_comm, smul_mul_assoc, sub_mul, sub_mul, mul_sub, mul_sub, e1, e2, e3]
    have e7 : D.a' (-m) = ex (-m) y • (Hf D.ha' 1 (-y) - F') - ex (-m) y • Hf D.ha' (-m + 1) (-y) := by rw [e6]; abel
    rw [e7]
    module
  · rw [smul_mul_assoc, mul_smul_comm, h3]; module
  · rw [smul_mul_assoc, mul_smul_comm, h4]; module
  · linear_combination (-γ * ex (-m) y) * h5
  · simp only [LinearMap.smul_apply, map_smul, h6]

theorem J_P (γ : ℂ) (y : ℝ) : D.P γ y * Hf D.ha 0 y = Hf D.ha 0 y * D.P γ y := by
  have h1 := Hf_Af D.ha le_rfl y y
  have h2 : Hf D.ha 0 y * Af D.hb (-y) = Af D.hb (-y) * Hf D.ha 0 y := S_commS _ _ _ _ fun i k => D.ab _ _
  unfold P
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, h2]

theorem J_Q (γ : ℂ) (y : ℝ) : D.Q γ y * Hf D.ha' 1 (-y) = Hf D.ha' 1 (-y) * D.Q γ y := by
  have h1 := Hf_Af D.ha' zero_le_one (-y) (-y)
  have h2 : Hf D.ha' 1 (-y) * Af D.hb' y = Af D.hb' y * Hf D.ha' 1 (-y) := S_commS _ _ _ _ fun i k => D.ab' _ _
  have h3 := Hf_X D.ha' (X := D.X') (fun k hk => by rw [D.aX, if_neg hk, zero_smul, add_zero]) le_rfl (-y)
  unfold Q
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_sub, sub_mul, sub_mul, h1, h2, h3]

end Two

/-! ### 三角多項式 -/

/-- Σ c_n (2πin)ʲ e^{2πinx}（定義） -/
noncomputable def evk (j : ℕ) (x : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun n => (tpi * n) ^ j * ex n x

theorem evk_single (j : ℕ) (x : ℝ) (n : ℤ) (t : ℂ) : evk j x (Finsupp.single n t) = t * ((tpi * n) ^ j * ex n x) :=
  Finsupp.linearCombination_single ℂ t n

theorem evk_deriv (j : ℕ) (c : ℤ →₀ ℂ) (x : ℝ) : HasDerivAt (fun x => evk j x c) (evk (j + 1) x c) x := by
  induction c using Finsupp.induction_linear with
  | h0 => simpa using hasDerivAt_const x (0 : ℂ)
  | hadd c d hc hd =>
    simp only [map_add]
    exact hc.add hd
  | hsingle n t =>
    simp only [evk_single]
    refine (((ex_deriv n x).const_mul ((tpi * n) ^ j)).const_mul t).congr_deriv ?_
    ring

theorem evk_cont (j : ℕ) (c : ℤ →₀ ℂ) : Continuous fun x => evk j x c :=
  continuous_iff_continuousAt.mpr fun x => (evk_deriv j c x).continuousAt

theorem ex_cont (n : ℤ) : Continuous (ex n) := continuous_iff_continuousAt.mpr fun x => (ex_deriv n x).continuousAt

theorem evk_coef (c : ℤ →₀ ℂ) (m : ℤ) : ∫ x in (0 : ℝ)..1, evk 0 x c * ex (-m) x = c m := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd c d hc hd =>
    simp only [map_add, add_mul, Finsupp.add_apply]
    rw [intervalIntegral.integral_add (((evk_cont 0 c).mul (ex_cont _)).intervalIntegrable _ _)
      (((evk_cont 0 d).mul (ex_cont _)).intervalIntegrable _ _), hc, hd]
  | hsingle n t =>
    have e : ∀ x, evk 0 x (Finsupp.single n t) * ex (-m) x = t * ex (n + -m) x := fun x => by
      rw [evk_single, ex_add]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, ex_int, Finsupp.single_apply]
    by_cases h : n = m
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]

theorem evk_inj {c d : ℤ →₀ ℂ} (h : ∀ x, evk 0 x c = evk 0 x d) : c = d := by
  ext m
  rw [← evk_coef c m, ← evk_coef d m]
  simp only [h]

/-- ηξ′ − ξη′ の係数（定義） -/
noncomputable def br : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun n => Finsupp.linearCombination ℂ fun m => Finsupp.single (n + m) (tpi * ((n : ℂ) - m))

theorem br_single (n m : ℤ) (s t : ℂ) : br (Finsupp.single n s) (Finsupp.single m t) = s • t • Finsupp.single (n + m) (tpi * ((n : ℂ) - m)) := by
  unfold br
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single]

/-- ∫ηξ‴ の値（定義） -/
noncomputable def K0 : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun n => Finsupp.linearCombination ℂ fun m => if n + m = 0 then (tpi * n) ^ 3 else 0

theorem K0_single (n m : ℤ) (s t : ℂ) : K0 (Finsupp.single n s) (Finsupp.single m t) = s * (t * if n + m = 0 then (tpi * n) ^ 3 else 0) := by
  unfold K0
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single]
  rfl

/-- 双線形な恒等式は、単項式で確かめればよい -/
theorem bil {p : (ℤ →₀ ℂ) → (ℤ →₀ ℂ) → Prop} (z1 : ∀ d, p 0 d) (z2 : ∀ c, p c 0) (a1 : ∀ c c' d, p c d → p c' d → p (c + c') d)
    (a2 : ∀ c d d', p c d → p c d' → p c (d + d')) (s : ∀ n m s t, p (Finsupp.single n s) (Finsupp.single m t)) (c d : ℤ →₀ ℂ) : p c d := by
  induction c using Finsupp.induction_linear with
  | h0 => exact z1 d
  | hadd c c' h h' => exact a1 _ _ _ h h'
  | hsingle n s' =>
    induction d using Finsupp.induction_linear with
    | h0 => exact z2 _
    | hadd d d' h h' => exact a2 _ _ _ h h'
    | hsingle m t => exact s n m s' t

theorem br_ev (c d : ℤ →₀ ℂ) (x : ℝ) : evk 0 x (br c d) = evk 0 x d * evk 1 x c - evk 0 x c * evk 1 x d := by
  refine bil (p := fun c d => evk 0 x (br c d) = evk 0 x d * evk 1 x c - evk 0 x c * evk 1 x d) (fun d => by simp) (fun c => by simp) (fun c c' d h h' => ?_)
    (fun c d d' h h' => ?_) (fun n m s t => ?_) c d
  · simp only [map_add, LinearMap.add_apply, h, h']
    ring
  · simp only [map_add, h, h']
    ring
  · beta_reduce
    rw [br_single, map_smul, map_smul, evk_single, evk_single, evk_single, evk_single, evk_single, ex_add, smul_eq_mul, smul_eq_mul]
    ring

theorem K0_int (c d : ℤ →₀ ℂ) : ∫ x in (0 : ℝ)..1, evk 0 x d * evk 3 x c = K0 c d := by
  refine bil (p := fun c d => ∫ x in (0 : ℝ)..1, evk 0 x d * evk 3 x c = K0 c d) (fun d => by simp) (fun c => by simp) (fun c c' d h h' => ?_)
    (fun c d d' h h' => ?_) (fun n m s t => ?_) c d
  · simp only [map_add, mul_add, LinearMap.add_apply]
    rw [intervalIntegral.integral_add (((evk_cont 0 d).mul (evk_cont 3 c)).intervalIntegrable _ _)
      (((evk_cont 0 d).mul (evk_cont 3 c')).intervalIntegrable _ _), h, h']
  · simp only [map_add, add_mul]
    rw [intervalIntegral.integral_add (((evk_cont 0 d).mul (evk_cont 3 c)).intervalIntegrable _ _)
      (((evk_cont 0 d').mul (evk_cont 3 c)).intervalIntegrable _ _), h, h']
  · have e : ∀ x, evk 0 x (Finsupp.single m t) * evk 3 x (Finsupp.single n s) = s * t * (tpi * n) ^ 3 * ex (n + m) x := fun x => by
      rw [evk_single, evk_single, ex_add]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, ex_int, K0_single]
    split_ifs <;> ring

/-! ### t[ξ] -/

/-- 中心項を m³/12 だけにした L_n（定義） -/
noncomputable def Ls (h : Osc a) (n : ℤ) : Module.End ℂ V := L h n + (if n = 0 then -1 / 24 else 0 : ℂ) • (1 : Module.End ℂ V)

theorem Ls_vir (h : Osc a) (m n : ℤ) : Ls h m * Ls h n = Ls h n * Ls h m + ((m : ℂ) - n) • Ls h (m + n)
    + (if m + n = 0 then (m : ℂ) ^ 3 / 12 else 0) • (1 : Module.End ℂ V) := by
  have := GravC.isVir_shift (GravC.isVir_L h) (-1 / 24) m n
  refine this.trans ?_
  congr 2
  split_ifs <;> ring

/-- t[ξ] = −2πie Σ ξ_n L_{−en}（e = ±1 は向き、定義） -/
noncomputable def TF (h : Osc a) (e : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] Module.End ℂ V :=
  (-(tpi * e)) • Finsupp.linearCombination ℂ fun n => Ls h (-(e * n))

theorem TF_single (h : Osc a) (e n : ℤ) (t : ℂ) : TF h e (Finsupp.single n t) = (-(tpi * e)) • t • Ls h (-(e * n)) := by
  unfold TF
  rw [LinearMap.smul_apply, Finsupp.linearCombination_single]

/-- i/(24π)（定義） -/
noncomputable def z0 : ℂ := Complex.I / (24 * Real.pi)

theorem z0_tpi : z0 * tpi = -1 / 12 := by
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold z0 tpi
  field_simp
  linear_combination (24 * Real.pi : ℂ) * Complex.I_mul_I

/-- [t[ξ], t[η]] = t[ηξ′ − ξη′] + e·(i/24π)∫ηξ‴ -/
theorem TF_comm (h : Osc a) {e : ℤ} (he : e * e = 1) (c d : ℤ →₀ ℂ) :
    TF h e c * TF h e d = TF h e d * TF h e c + TF h e (br c d) + (e * z0 * K0 c d) • (1 : Module.End ℂ V) := by
  refine bil (p := fun c d => TF h e c * TF h e d = TF h e d * TF h e c + TF h e (br c d) + (e * z0 * K0 c d) • (1 : Module.End ℂ V))
    (fun d => by simp) (fun c => by simp) (fun c c' d h h' => ?_) (fun c d d' h h' => ?_) (fun n m s t => ?_) c d
  · simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
    module
  · simp only [map_add, add_mul, mul_add, h, h']
    module
  · have hc : (e : ℂ) * e = 1 := by exact_mod_cast he
    have hs : TF h e (Finsupp.single (n + m) (tpi * ((n : ℂ) - m))) = (-(tpi * e) * (tpi * ((n : ℂ) - m))) • Ls h (-(e * n) + -(e * m)) := by
      rw [TF_single, smul_smul, show -(e * (n + m)) = -(e * n) + -(e * m) by ring]
    have hv := Ls_vir h (-(e * n)) (-(e * m))
    have hk : (if -(e * n) + -(e * m) = 0 then ((-(e * n) : ℤ) : ℂ) ^ 3 / 12 else 0) = if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0 := by
      have hi : -(e * n) + -(e * m) = 0 ↔ n + m = 0 := by
        constructor
        · intro h0
          have : e * e * (n + m) = 0 := by linear_combination -e * h0
          rwa [he, one_mul] at this
        · intro h0
          linear_combination -e * h0
      simp only [hi]
      split_ifs
      · push_cast
        linear_combination (-(e : ℂ) * n ^ 3 / 12) * hc
      · rfl
    have hz := z0_tpi
    beta_reduce
    rw [br_single, map_smul, map_smul, hs, K0_single, TF_single, TF_single]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [hv, hk]
    have hq : ∀ r : ℂ, ((-(e * n) : ℤ) : ℂ) - ((-(e * m) : ℤ) : ℂ) = -(e : ℂ) * ((n : ℂ) - m) := fun r => by
      push_cast
      ring
    rw [hq 0]
    have hcen : tpi ^ 2 * (if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0) = e * z0 * if n + m = 0 then (tpi * n) ^ 3 else 0 := by
      split_ifs
      · linear_combination (-(e : ℂ) * tpi ^ 2 * n ^ 3) * hz
      · ring
    simp only [smul_add, smul_smul]
    rw [show e * z0 * (s * (t * if n + m = 0 then (tpi * n) ^ 3 else 0)) = s * t * (tpi ^ 2 * (if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0)) by
      rw [hcen]; ring]
    have hc2 : ∀ r : ℂ, (e : ℂ) * ((e : ℂ) * r) = r := fun r => by rw [← mul_assoc, hc, one_mul]
    have g1 : -(tpi * e) * (t * (-(tpi * e) * (s * (if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0))))
        = s * t * (tpi ^ 2 * (if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0)) := by
      linear_combination (s * t * tpi ^ 2 * (if n + m = 0 then -(e : ℂ) * (n : ℂ) ^ 3 / 12 else 0)) * hc
    have g2 : -(tpi * e) * (t * (-(tpi * e) * (s * (-(e : ℂ) * ((n : ℂ) - m))))) = s * (t * (-(tpi * e) * (tpi * ((n : ℂ) - m)))) := by
      linear_combination (-(s * t * tpi ^ 2 * e * ((n : ℂ) - m))) * hc
    have g3 : ∀ r r' : ℂ, r = r' → ∀ E : Module.End ℂ V, r • E = r' • E := fun r r' h E => by rw [h]
    rw [g3 _ _ g1, g3 _ _ g2]
    module

theorem TF_commute (ha : Osc a) (hb : Osc b) (h : ∀ m n, a m * b n = b n * a m) (e e' : ℤ) (c d : ℤ →₀ ℂ) :
    TF ha e c * TF hb e' d = TF hb e' d * TF ha e c := by
  refine bil (p := fun c d => TF ha e c * TF hb e' d = TF hb e' d * TF ha e c) (fun d => by simp) (fun c => by simp) (fun c c' d h h' => ?_)
    (fun c d d' h h' => ?_) (fun n m s t => ?_) c d
  · simp only [map_add, add_mul, mul_add, h, h']
  · simp only [map_add, add_mul, mul_add, h, h']
  · have k := GravC.L_commute hb (L ha (-(e * n))) (fun j => (GravC.L_commute ha (b j) (fun i => (h i j).symm) _).symm) (-(e' * m))
    beta_reduce
    rw [TF_single, TF_single]
    simp only [smul_mul_assoc, mul_smul_comm]
    unfold Ls
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, k]
    module

/-- t[ξ] と W の交換子の形。x = 2πieγξ、f = γ²(2πieξ − ξ′) -/
theorem Two.rel_TF (D : Two V Λ) (γ : ℂ) {e : ℤ} (he : e * e = 1) {x y : ℝ} (hx : ∀ n, ex (e * n) x = ex n y) (c : ℤ →₀ ℂ) :
    Rel D.B (D.P γ x) (Hf D.ha 0 x) (D.Q γ x) (Hf D.ha' 1 (-x)) (TF D.ha e c) (TF D.ha' (-e) (-c))
      (tpi * e * γ * evk 0 y c) (γ ^ 2 * (tpi * e * evk 0 y c - evk 1 y c)) := by
  induction c using Finsupp.induction_linear with
  | h0 => simpa using Rel.zero
  | hadd c d h h' =>
    have := h.add h'
    simp only [map_add, map_neg, neg_add]
    simp only [map_neg] at this
    convert this using 1 <;> ring
  | hsingle n t =>
    have hc : (e : ℂ) * e = 1 := by exact_mod_cast he
    have h1 := ((D.rel_L γ x (-(e * n))).add ((Rel.one).smul (if -(e * n) = 0 then -1 / 24 else 0))).smul (-(tpi * e) * t)
    rw [neg_neg, hx] at h1
    have e1 : TF D.ha e (Finsupp.single n t) = (-(tpi * e) * t) • (L D.ha (-(e * n)) + (if -(e * n) = 0 then -1 / 24 else 0 : ℂ) • (1 : Module.End ℂ V)) := by
      rw [TF_single, smul_smul]
      rfl
    have e2 : TF D.ha' (-e) (-Finsupp.single n t) = (-(tpi * e) * t) • (L D.ha' (e * n) + (if -(e * n) = 0 then -1 / 24 else 0 : ℂ) • (1 : Module.End ℂ Λ)) := by
      rw [map_neg, TF_single, smul_smul, ← neg_smul, show -(-e * n) = e * n by ring]
      unfold Ls
      simp only [neg_eq_zero]
      congr 1
      push_cast
      ring
    rw [e1, e2, evk_single, evk_single]
    convert h1 using 1
    · ring
    · push_cast
      linear_combination (γ ^ 2 * t * tpi * n * ex n y) * hc

end CFT.WickF
