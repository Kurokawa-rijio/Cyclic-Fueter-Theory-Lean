/-
  XV.13 の部品（B）：モードの代数の U_s と、関数の上の U(θ) が同じものであること。

  `VertexModel` の作用素 vo s（左右それぞれの U_s の振動子の部分）は多項式を多項式に移す。これを、番号の大きい所が 0 の点 x で
  評価して w^s（|w| = 1）をかけて足しあわせると、すべての s についての和が収束して
    Σ_s w^s (U_s f)(x) = exp(Σ_n y_n(x) w^{−n}/n) · f(x_{i,n} − c′_i w^n)
  になる（`vo_gen`）。左右を合わせると、`PointSplit` の U(θ)（ζ = 1）と一致する（`bridge`）。
  つまり、`VertexWeight`・`TwoSided` の g¹ の式に出る U と、`PointSplit` の g² の式に出る U は、多項式の状態への作用が一致する。
  範囲：一つの U の作用だけ。積 UU′ をモードの和で書くこと、違う電荷とゴーストを含む共通の空間は、ここでは示していない。
-/
import CFT.Quantum.VertexModel
import CFT.Quantum.PointSplit
import CFT.Quantum.NeckSeries

set_option maxHeartbeats 1000000

namespace CFT.MBridge -- 再+

open Finset CFT.VertM CFT.NeckS

/-! ### 漸化式から指数関数へ -/

/-- 漸化式（定義）：(m+1)ε_{m+1} = Σ_k η_{k+1}ε_{m−k} -/
def Rec (η ε : ℕ → ℂ) : Prop := ε 0 = 1 ∧ ∀ m : ℕ, ((m : ℂ) + 1) * ε (m + 1) = ∑ k ∈ range (m + 1), η (k + 1) * ε (m - k)

theorem sum_le_M {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) {M : ℕ} (hM : ∀ k, M ≤ k → g k = 0) (N : ℕ) :
    ∑ k ∈ range N, g k ≤ ∑ k ∈ range M, g k := by
  rcases le_total N M with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset.mpr h) fun k _ _ => hg k
  · exact (sum_subset (range_subset.mpr h) fun k _ hk => hM k (by simpa using hk)).ge

theorem rec_bound {η ε : ℕ → ℂ} (h : Rec η ε) {M : ℕ} (hM : ∀ k, M ≤ k → η (k + 1) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖ε m‖ ≤ C * (1 / 2) ^ m := by
  obtain ⟨M0, hM0⟩ : ∃ M0, M0 = ∑ k ∈ range M, ‖η (k + 1)‖ * 2 ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := exists_nat_ge M0
  refine ⟨∑ m ∈ range (L + 1), ‖ε m‖ * 2 ^ m, sum_nonneg fun m _ => by positivity, fun m => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ m ∈ range (L + 1), ‖ε m‖ * 2 ^ m := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun m _ => by positivity
  rw [← hC]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ L
    · have h1 : ‖ε m‖ * 2 ^ m ≤ C := by
        rw [hC]
        exact single_le_sum (f := fun m => ‖ε m‖ * 2 ^ m) (fun k _ => by positivity) (mem_range.mpr (by omega))
      calc ‖ε m‖ = ‖ε m‖ * 2 ^ m * (1 / 2) ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h1 := congrArg norm (h.2 n)
      rw [norm_mul, nn] at h1
      have h2 : ‖∑ k ∈ range (n + 1), η (k + 1) * ε (n - k)‖ ≤ C * (1 / 2) ^ (n + 1) * M0 := by
        calc _ ≤ ∑ k ∈ range (n + 1), ‖η (k + 1) * ε (n - k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ range (n + 1), C * (1 / 2) ^ (n + 1) * (‖η (k + 1)‖ * 2 ^ (k + 1)) := by
              refine sum_le_sum fun k hk => ?_
              have hk' : k ≤ n := by have := mem_range.mp hk; omega
              rw [norm_mul]
              have e : C * (1 / 2) ^ (n - k) = C * (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (k + 1) := by
                have h4 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ (n - k) * (1 / 2) ^ (k + 1) := by
                  rw [← pow_add]; congr 1; omega
                have h5 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
                rw [h4]
                linear_combination (-(C * (1 / 2) ^ (n - k))) * h5
              calc _ ≤ ‖η (k + 1)‖ * (C * (1 / 2) ^ (n - k)) := mul_le_mul_of_nonneg_left (ih (n - k) (by omega)) (norm_nonneg _)
                _ = _ := by rw [e]; ring
          _ = C * (1 / 2) ^ (n + 1) * ∑ k ∈ range (n + 1), ‖η (k + 1)‖ * 2 ^ (k + 1) := by rw [mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [hM0]
              exact sum_le_M (fun k => by positivity) (fun k hk => by rw [hM k hk, norm_zero, zero_mul]) (n + 1)
      have h3 : M0 ≤ (n : ℝ) + 1 := hL.trans (by exact_mod_cast (by omega : L ≤ n + 1))
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hn
      calc ((n : ℝ) + 1) * ‖ε (n + 1)‖ ≤ C * (1 / 2) ^ (n + 1) * M0 := h1.trans_le h2
        _ ≤ C * (1 / 2) ^ (n + 1) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring

/-- k だけずらした列（定義） -/
def shk (b : ℕ → ℂ) (k m : ℕ) : ℂ := if k ≤ m then b (m - k) else 0

theorem shk_pg {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ m, ‖b m‖ ≤ C) (k : ℕ) : PG (shk b k) :=
  ⟨C, 0, hC, fun n => by
    unfold shk
    split_ifs
    · simpa using hb _
    · simpa using hC⟩

theorem S_shk {b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ m, ‖b m‖ ≤ C) {w : ℝ} (hw : |w| < 1) : ∀ k, (w : ℂ) ^ k * S b w = S (shk b k) w
  | 0 => by
    have : shk b 0 = b := funext fun m => by simp [shk]
    rw [this]; simp
  | k + 1 => by
    rw [pow_succ', mul_assoc, S_shk hC hb hw k]
    refine S_mul (shk_pg hC hb (k + 1)) hw (by simp [shk]) fun n => ?_
    unfold shk
    by_cases h : k ≤ n
    · rw [if_pos h, if_pos (by omega), show n + 1 - (k + 1) = n - k by omega]
    · rw [if_neg h, if_neg (by omega)]

theorem rec_exp {η b : ℕ → ℂ} (h : Rec η b) {M : ℕ} (hM : ∀ k, M ≤ k → η (k + 1) = 0) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ m, ‖b m‖ ≤ C)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) : S b τ = Complex.exp (∑ k ∈ range M, η (k + 1) * (τ : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
  have pg : PG b := ⟨C, 0, hC, fun n => by simpa using hb n⟩
  -- 微分方程式
  have ode : ∀ w : ℝ, |w| < 1 → S (dc b) w = (∑ k ∈ range M, η (k + 1) * (w : ℂ) ^ k) * S b w := fun w hw => by
    have s1 : HasSum (fun m => ∑ k ∈ range M, η (k + 1) * (shk b k m * (w : ℂ) ^ m)) (∑ k ∈ range M, η (k + 1) * S (shk b k) w) :=
      hasSum_sum fun k _ => (hs (shk_pg hC hb k) hw).mul_left _
    have s2 := (hs pg.der hw).unique (hcongr s1 fun m => ?_)
    · rw [s2, sum_mul]
      exact sum_congr rfl fun k _ => by rw [← S_shk hC hb hw k]; ring
    · have e : dc b m = ∑ k ∈ range M, η (k + 1) * shk b k m := by
        have h2 : ∑ k ∈ range (m + 1), η (k + 1) * b (m - k) = ∑ k ∈ range (m + 1), η (k + 1) * shk b k m :=
          sum_congr rfl fun k hk => by
            have := mem_range.mp hk
            unfold shk
            rw [if_pos (by omega)]
        show ((m : ℂ) + 1) * b (m + 1) = _
        rw [h.2 m, h2]
        have e1 : ∑ k ∈ range (m + 1), η (k + 1) * shk b k m = ∑ k ∈ range (max M (m + 1)), η (k + 1) * shk b k m :=
          sum_subset (range_subset.mpr (le_max_right _ _)) fun k _ hk => by
            have : ¬(k ≤ m) := fun h' => hk (mem_range.mpr (by omega))
            unfold shk
            rw [if_neg this, mul_zero]
        have e2 : ∑ k ∈ range M, η (k + 1) * shk b k m = ∑ k ∈ range (max M (m + 1)), η (k + 1) * shk b k m :=
          sum_subset (range_subset.mpr (le_max_left _ _)) fun k _ hk => by rw [hM k (by simpa using hk), zero_mul]
        rw [e1, e2]
      rw [e, sum_mul]
      exact sum_congr rfl fun k _ => by ring
  have dP : ∀ w : ℝ, HasDerivAt (fun w : ℝ => ∑ k ∈ range M, η (k + 1) * (w : ℂ) ^ (k + 1) / ((k : ℂ) + 1))
      (∑ k ∈ range M, η (k + 1) * (w : ℂ) ^ k) w := fun w => by
    refine HasDerivAt.sum fun k _ => ?_
    have := (((hasDerivAt_pow (k + 1) (w : ℂ)).comp_ofReal).const_mul (η (k + 1))).div_const ((k : ℂ) + 1)
    refine this.congr_deriv ?_
    have := n1 k
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have dF : ∀ w : ℝ, |w| < 1 → HasDerivAt (fun w : ℝ => S b w * Complex.exp (-∑ k ∈ range M, η (k + 1) * (w : ℂ) ^ (k + 1) / ((k : ℂ) + 1))) 0 w :=
    fun w hw => by
      refine ((S_deriv pg hw).mul (HasDerivAt.cexp (dP w).neg)).congr_deriv ?_
      rw [ode w hw]
      ring
  have ab : ∀ w ∈ Set.Icc 0 τ, |w| < 1 := fun w hw => by rw [abs_of_nonneg hw.1]; exact lt_of_le_of_lt hw.2 h1
  have cst := constant_of_has_deriv_right_zero (a := 0) (b := τ)
    (fun w hw => (dF w (ab w hw)).continuousAt.continuousWithinAt)
    (fun w hw => (dF w (ab w ⟨hw.1, hw.2.le⟩)).hasDerivWithinAt) τ ⟨h0, le_rfl⟩
  have z : S b 0 * Complex.exp (-∑ k ∈ range M, η (k + 1) * ((0 : ℝ) : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) = 1 := by
    rw [S_zero, h.1, one_mul]
    have : ∑ k ∈ range M, η (k + 1) * ((0 : ℝ) : ℂ) ^ (k + 1) / ((k : ℂ) + 1) = 0 := sum_eq_zero fun k _ => by simp
    rw [this, neg_zero, Complex.exp_zero]
  beta_reduce at cst
  rw [z, Complex.exp_neg] at cst
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp cst

theorem rec_sum {η ε : ℕ → ℂ} (h : Rec η ε) {M : ℕ} (hM : ∀ k, M ≤ k → η (k + 1) = 0) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    HasSum (fun m => ε m * t ^ m) (Complex.exp (∑ k ∈ range M, η (k + 1) * t ^ (k + 1) / ((k : ℂ) + 1))) := by
  obtain ⟨C, hC, hb⟩ := rec_bound h hM
  have r' : Rec (fun k => η k * (3 / 2 * t) ^ k) (fun m => ε m * (3 / 2 * t) ^ m) := by
    refine ⟨by simp [h.1], fun m => ?_⟩
    beta_reduce
    rw [← mul_assoc, h.2 m, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have : m + 1 = (k + 1) + (m - k) := by have := mem_range.mp hk; omega
    nth_rewrite 1 [this]
    rw [pow_add]
    ring
  have b' : ∀ m, ‖ε m * (3 / 2 * t) ^ m‖ ≤ C := fun m => by
    have e : ‖(3 / 2 * t : ℂ)‖ ≤ 3 / 2 := by
      rw [norm_mul]
      have : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      rw [this]; linarith
    rw [norm_mul, norm_pow]
    calc _ ≤ C * (1 / 2) ^ m * (3 / 2) ^ m := mul_le_mul (hb m) (pow_le_pow_left₀ (norm_nonneg _) e m) (by positivity) (by positivity)
      _ = C * (3 / 4) ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hC
      _ = C := mul_one C
  have key := rec_exp r' (fun k hk => by beta_reduce; rw [hM k hk, zero_mul]) hC b' (τ := 2 / 3) (by norm_num) (by norm_num)
  have sm := hs (⟨C, 0, hC, fun n => by simpa using b' n⟩ : PG fun m => ε m * (3 / 2 * t) ^ m) (w := 2 / 3) (by rw [abs_of_pos] <;> norm_num)
  rw [key] at sm
  have e0 : (3 / 2 * t : ℂ) * ((2 / 3 : ℝ) : ℂ) = t := by push_cast; ring
  have e1 : ∑ k ∈ range M, η (k + 1) * (3 / 2 * t) ^ (k + 1) * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k : ℂ) + 1)
      = ∑ k ∈ range M, η (k + 1) * t ^ (k + 1) / ((k : ℂ) + 1) := sum_congr rfl fun k _ => by rw [mul_assoc (η (k + 1)), ← mul_pow, e0]
  beta_reduce at sm
  rw [e1] at sm
  exact hcongr sm fun m => by rw [mul_assoc, ← mul_pow, e0]

/-! ### 多項式の評価 -/

/-- 点 x での値（略記） -/
noncomputable abbrev ev (x : Fin 3 × ℕ → ℂ) : R →ₐ[ℂ] ℂ := MvPolynomial.aeval x

/-- η_n = Σ_i c_i x_{i,n}（定義） -/
noncomputable def et (c : Fin 3 → ℂ) (x : Fin 3 × ℕ → ℂ) (n : ℕ) : ℂ := ∑ i, c i * x (i, n)

theorem ev_yy (c : Fin 3 → ℂ) (x : Fin 3 × ℕ → ℂ) (n : ℕ) : ev x (yy c n) = et c x n := by
  unfold yy et
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, MvPolynomial.aeval_X, smul_eq_mul]

theorem E_nat (y : ℕ → R) (m : ℕ) : E y (m : ℤ) = e y m := by
  unfold E
  rw [if_neg (by omega), Int.toNat_ofNat]

theorem ev_rec (c : Fin 3 → ℂ) (x : Fin 3 × ℕ → ℂ) : Rec (et c x) (fun m => ev x (e (yy c) m)) := by
  refine ⟨by simp [e], fun m => ?_⟩
  have h := congrArg (ev x) (E_rec (yy c) ((m + 1 : ℕ) : ℤ) (m + 1) le_rfl)
  rw [map_smul, map_sum, E_nat, smul_eq_mul] at h
  push_cast at h
  rw [h]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := by have := mem_range.mp hk; omega
  rw [map_mul, ev_yy, show (m : ℤ) + 1 - (k + 1) = ((m - k : ℕ) : ℤ) by push_cast [hk']; ring, E_nat]

/-- Σ_s w^s E_{d−s}(x) = w^d exp(Σ η_n w^{−n}/n) -/
theorem E_gen (c : Fin 3 → ℂ) {x : Fin 3 × ℕ → ℂ} {M : ℕ} (hx : ∀ i n, M ≤ n → x (i, n + 1) = 0) {w : ℂ} (hw : ‖w‖ = 1) (d : ℤ) :
    HasSum (fun s : ℤ => ev x (E (yy c) (d - s)) * w ^ s)
      (w ^ d * Complex.exp (∑ k ∈ range M, et c x (k + 1) * w⁻¹ ^ (k + 1) / ((k : ℂ) + 1))) := by
  have w0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; exact zero_ne_one hw
  have h := (rec_sum (ev_rec c x) (M := M) (fun k hk => by
    unfold et; exact sum_eq_zero fun i _ => by rw [hx i k hk, mul_zero]) (t := w⁻¹) (by rw [norm_inv, hw, inv_one])).mul_left (w ^ d)
  have inj : Function.Injective fun m : ℕ => d - (m : ℤ) := fun a b hab => by
    have : d - (a : ℤ) = d - (b : ℤ) := hab
    omega
  refine (Function.Injective.hasSum_iff inj fun s hs => ?_).mp (hcongr h fun m => ?_)
  · have : d - s < 0 := by
      by_contra hc
      exact hs ⟨(d - s).toNat, by show d - (((d - s).toNat : ℕ) : ℤ) = s; omega⟩
    rw [E_neg _ this, map_zero, zero_mul]
  · show ev x (E (yy c) (d - (d - (m : ℤ)))) * w ^ (d - (m : ℤ)) = _
    rw [sub_sub_cancel, E_nat, zpow_sub₀ w0, zpow_natCast, inv_pow]
    ring

/-- 多項式 g(u) の、u = w、係数を x で評価した値（略記） -/
noncomputable abbrev Ph (x : Fin 3 × ℕ → ℂ) (w : ℂ) (g : Polynomial R) : ℂ := g.eval₂ (ev x).toRingHom w

theorem La_gen (c : Fin 3 → ℂ) {x : Fin 3 × ℕ → ℂ} {M : ℕ} (hx : ∀ i n, M ≤ n → x (i, n + 1) = 0) {w : ℂ} (hw : ‖w‖ = 1) (g : Polynomial R) :
    HasSum (fun s : ℤ => ev x (La (yy c) s g) * w ^ s)
      (Complex.exp (∑ k ∈ range M, et c x (k + 1) * w⁻¹ ^ (k + 1) / ((k : ℂ) + 1)) * Ph x w g) := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq =>
    have h := hp.add hq
    rw [← mul_add, ← Polynomial.eval₂_add] at h
    have e : (fun s : ℤ => ev x (La (yy c) s (p + q)) * w ^ s)
        = fun s : ℤ => ev x (La (yy c) s p) * w ^ s + ev x (La (yy c) s q) * w ^ s := funext fun s => by rw [map_add, map_add, add_mul]
    rw [e]
    exact h
  | h_monomial d r =>
    have h := (E_gen c hx hw (d : ℤ)).mul_right (ev x r)
    have e : (fun s : ℤ => ev x (La (yy c) s (Polynomial.monomial d r)) * w ^ s)
        = fun s : ℤ => ev x (E (yy c) ((d : ℤ) - s)) * w ^ s * ev x r := funext fun s => by rw [La_mono, map_mul]; ring
    have v : Ph x w (Polynomial.monomial d r) = ev x r * w ^ d := Polynomial.eval₂_monomial _ _
    rw [e, v]
    convert h using 1
    rw [zpow_natCast]
    ring

theorem Ph_sg (c' : Fin 3 → ℂ) (x : Fin 3 × ℕ → ℂ) (w : ℂ) (f : R) :
    Ph x w (sg c' f) = ev (fun i => x i - c' i.1 * w ^ i.2) f := by
  have hC : ∀ r : ℂ, Ph x w (sg c' (MvPolynomial.C r)) = r := fun r => by
    have : sg c' (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      unfold sg
      rw [MvPolynomial.aeval_C]
      rfl
    rw [this]
    show Polynomial.eval₂ _ _ _ = _
    rw [Polynomial.eval₂_C]
    show ev x (MvPolynomial.C r) = r
    rw [MvPolynomial.aeval_C]
    rfl
  induction f using MvPolynomial.induction_on with
  | h_C r => rw [hC, MvPolynomial.aeval_C]; rfl
  | h_add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact Polynomial.eval₂_add _ _
  | h_X p i hp =>
    rw [map_mul, map_mul, ← hp]
    have e1 : Ph x w (sg c' p * sg c' (MvPolynomial.X i)) = Ph x w (sg c' p) * Ph x w (sg c' (MvPolynomial.X i)) := Polynomial.eval₂_mul _ _
    rw [e1]
    congr 1
    have hX : sg c' (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) - Polynomial.monomial i.2 (MvPolynomial.C (c' i.1)) := by
      unfold sg
      rw [MvPolynomial.aeval_X]
    rw [hX, MvPolynomial.aeval_X]
    show Polynomial.eval₂ _ _ _ = _
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_monomial]
    show ev x (MvPolynomial.X i) - ev x (MvPolynomial.C (c' i.1)) * w ^ i.2 = _
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rfl

/-- モードの和は、頂点作用素の関数としての形に等しい -/
theorem vo_gen (c' c : Fin 3 → ℂ) {x : Fin 3 × ℕ → ℂ} {M : ℕ} (hx : ∀ i n, M ≤ n → x (i, n + 1) = 0) {w : ℂ} (hw : ‖w‖ = 1) (f : R) :
    HasSum (fun s : ℤ => ev x (vo c' c s f) * w ^ s)
      (Complex.exp (∑ k ∈ range M, et c x (k + 1) * w⁻¹ ^ (k + 1) / ((k : ℂ) + 1)) * ev (fun i => x i - c' i.1 * w ^ i.2) f) := by
  have h := La_gen c hx hw (sg c' f)
  rw [Ph_sg] at h
  exact h

/-! ### 左右を合わせる -/

open CFT.PSplit CFT.UComm

/-- `PointSplit` の変数 x を、多項式の変数の値に直す（定義）。使われない変数 x_{a,0} には 0 を入れる -/
def pt (x : Xs) (s : Bool) (i : Fin 3 × ℕ) : ℂ := match i.2 with
  | 0 => 0
  | n + 1 => x s i.1 n

/-- 使われない変数 x_{a,0} を含まない（定義） -/
def Nx (f : R) : Prop := ∀ z z' : Fin 3 × ℕ → ℂ, (∀ a n, z (a, n + 1) = z' (a, n + 1)) → ev z f = ev z' f

/-- 多項式 f（左）、g（右）と運動量の関数 χ から作る関数（定義） -/
noncomputable def Ffg (f g : R) (χ : (Fin 3 → ℂ) → ℂ) : St → ℂ := fun y => ev (pt y.1 true) f * ev (pt y.1 false) g * χ y.2

theorem ph_inv (s : Bool) (θ : ℝ) : (ph (!s) θ)⁻¹ = ph s θ := by
  have h : ph true θ * ph false θ = 1 := by
    unfold ph
    rw [if_pos rfl, if_neg (by simp), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  cases s
  · exact inv_eq_of_mul_eq_one_right h
  · exact inv_eq_of_mul_eq_one_left h

theorem one_side (c : Fin 3 → ℂ) {M : ℕ} {x : Xs} (hx : Fs M x) (θ : ℝ) (s : Bool) {f : R} (hf : Nx f) :
    HasSum (fun r : ℤ => ev (pt x s) (vo c (ca c) r f) * ph (!s) θ ^ r)
      (Complex.exp (∑ a, ∑ n ∈ range M, uu c 1 θ s a n * x s a n) * ev (pt (x + vv c 1 θ) s) f) := by
  have h := vo_gen c (ca c) (x := pt x s) (M := M) (fun i n hn => hx s i n hn) (ph_norm (!s) θ) f
  convert h using 2
  · congr 1
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [ph_inv]
    unfold et
    rw [sum_mul, sum_div]
    refine sum_congr rfl fun a _ => ?_
    show uu c 1 θ s a n * x s a n = ca c a * x s a n * ph s θ ^ (n + 1) / ((n : ℂ) + 1)
    unfold uu
    push_cast
    rw [one_pow]
    ring
  · refine hf _ _ fun a n => ?_
    show (x + vv c 1 θ) s a n = x s a n - c a * ph (!s) θ ^ (n + 1)
    simp only [Pi.add_apply]
    unfold vv
    push_cast
    rw [one_pow]
    ring

theorem prod_sum {a b : ℤ → ℂ} {A B : ℂ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun q : ℤ × ℤ => a q.1 * b q.2) (A * B) := by
  have na : Summable fun i => ‖a i‖ := ha.summable.norm
  have nb : Summable fun i => ‖b i‖ := hb.summable.norm
  have hs : Summable fun q : ℤ × ℤ => a q.1 * b q.2 := summable_mul_of_summable_norm na nb
  exact HasSum.mul ha hb hs

/-- XV.13 の部品：`PointSplit` の U(θ)（ζ = 1）は、モード U_{r,r′} = vo r ⊗ vo r′ の、位相をつけた全部の和に等しい -/
theorem bridge (c : Fin 3 → ℂ) {M : ℕ} {x : Xs} (hx : Fs M x) (θ : ℝ) {f g : R} (hf : Nx f) (hg : Nx g) (χ : (Fin 3 → ℂ) → ℂ) (p : Fin 3 → ℂ) :
    HasSum (fun q : ℤ × ℤ => (ev (pt x true) (vo c (ca c) q.1 f) * ph false θ ^ q.1)
        * (ev (pt x false) (vo c (ca c) q.2 g) * ph true θ ^ q.2) * χ (p - c))
      (Uz c 1 θ (Ffg f g χ) (x, p)) := by
  have h1 := one_side c hx θ true hf
  have h2 := one_side c hx θ false hg
  rw [Bool.not_true] at h1
  rw [Bool.not_false] at h2
  have v : Uz c 1 θ (Ffg f g χ) (x, p)
      = (Complex.exp (∑ a, ∑ n ∈ range M, uu c 1 θ true a n * x true a n) * ev (pt (x + vv c 1 θ) true) f)
        * (Complex.exp (∑ a, ∑ n ∈ range M, uu c 1 θ false a n * x false a n) * ev (pt (x + vv c 1 θ) false) g) * χ (p - c) := by
    unfold Uz Ffg
    simp only
    rw [(ex_tsum c hx 1 θ).2]
    unfold Ex
    rw [Fintype.sum_bool, Complex.exp_add]
    ring
  rw [v]
  exact (prod_sum h1 h2).mul_right (χ (p - c))

end CFT.MBridge
