/-
  XV.13 の部品（B）：W の正規順序の積どうしの積 :Wᵐ:(y) :Wⁿ:(y′)（二点の縮約と、減衰 ζ → 1 の極限）。
  * `cut_limit`：`RD` は、モードを N 個で切った本物の作用素の積の行列要素の、N → ∞ の極限（0 ≤ ζ < 1）。零モードの性質 `Zero` を仮定する。
  * `RD_symm`：二つの因子の入れかえについて対称。
  * `II_symm`・`II_lim`：連続な重みをかけた :W²ⁱ: :W²ʲ:（i, j = 0, 1, 2）の二重積分は、ζ < 1 で二つの順序が等しく、ζ → 1 の極限が存在して一致する。
  範囲：行列要素ごとの式。U の重力側の因子との組み合わせ（U どうしの積の g² の項の全体）はまだ入れていない。内積、完備化は扱わない。
-/
import CFT.Quantum.WickModes
import CFT.Quantum.PointSplit
import Mathlib.Data.Complex.ExponentialBounds

set_option maxHeartbeats 1000000

namespace CFT.WickF

open Function Finset CFT.Vir Filter Topology

/-! ### 正規順序の積とその漸化式 -/

section alg

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ]

/-- :Wᵇ: の行列要素（漸化式による定義） -/
noncomputable def M0 (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P : Module.End ℂ V) (Q : Module.End ℂ Λ) : ℕ → Λ → V → ℂ
  | 0 => fun l v => B l v
  | b + 1 => fun l v => M0 B P Q b (Q l) v + M0 B P Q b l (P v)

/-- :WᵃW′ᵇ: の行列要素（漸化式による定義） -/
noncomputable def M (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P P' : Module.End ℂ V) (Q Q' : Module.End ℂ Λ) (b : ℕ) : ℕ → Λ → V → ℂ
  | 0 => M0 B P' Q' b
  | a + 1 => fun l v => M B P P' Q Q' b a (Q l) v + M B P P' Q Q' b a l (P v)

variable {B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ} {P P' : Module.End ℂ V} {Q Q' : Module.End ℂ Λ}

theorem M_right (hP : P * P' = P' * P) (hQ : Q * Q' = Q' * Q) (b a : ℕ) (l : Λ) (v : V) :
    M B P P' Q Q' (b + 1) a l v = M B P P' Q Q' b a (Q' l) v + M B P P' Q Q' b a l (P' v) := by
  induction a generalizing l v with
  | zero => rfl
  | succ a ih =>
    have e1 : P (P' v) = P' (P v) := LinearMap.congr_fun hP v
    have e2 : Q (Q' l) = Q' (Q l) := LinearMap.congr_fun hQ l
    show M B P P' Q Q' (b + 1) a (Q l) v + M B P P' Q Q' (b + 1) a l (P v)
      = (M B P P' Q Q' b a (Q (Q' l)) v + M B P P' Q Q' b a (Q' l) (P v)) + (M B P P' Q Q' b a (Q l) (P' v) + M B P P' Q Q' b a l (P (P' v)))
    rw [ih, ih, e1, e2]
    ring

theorem M_zero (a : ℕ) (l : Λ) (v : V) : M B P P' Q Q' 0 a l v = M0 B P Q a l v := by
  induction a generalizing l v with
  | zero => rfl
  | succ a ih =>
    show M B P P' Q Q' 0 a (Q l) v + M B P P' Q Q' 0 a l (P v) = M0 B P Q a (Q l) v + M0 B P Q a l (P v)
    rw [ih, ih]

theorem M_symm (hP : P * P' = P' * P) (hQ : Q * Q' = Q' * Q) (b a : ℕ) (l : Λ) (v : V) : M B P P' Q Q' b a l v = M B P' P Q' Q a b l v := by
  induction a generalizing l v with
  | zero => rw [M_zero]; rfl
  | succ a ih =>
    rw [M_right hP.symm hQ.symm, ← ih, ← ih]
    rfl

/-- 縮約の数 k! C(m,k) C(n,k)（定義） -/
def cc (m n k : ℕ) : ℕ := k.factorial * m.choose k * n.choose k

theorem cc_symm (m n k : ℕ) : cc m n k = cc n m k := by unfold cc; ring

theorem cc_big {m k : ℕ} (h : m < k) (n : ℕ) : cc m n k = 0 := by
  unfold cc
  rw [Nat.choose_eq_zero_of_lt h]
  ring

theorem cc_zero (m n : ℕ) : cc m n 0 = 1 := by simp [cc]

theorem cc_succ (m n k : ℕ) : (cc (m + 1) n (k + 1) : ℂ) = cc m n (k + 1) + n * cc m (n - 1) k := by
  unfold cc
  cases n with
  | zero => simp
  | succ n =>
    have h : (((n + 1) * n.choose k : ℕ) : ℂ) = (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℂ) := congrArg _ (Nat.succ_mul_choose_eq n k)
    rw [Nat.choose_succ_succ m k, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast at h ⊢
    linear_combination (-((k.factorial : ℂ) * m.choose k)) * h

/-- 縮約をすべて入れた積（定義。本物の作用素の積の極限であることは `cut_limit`） -/
noncomputable def R (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) (P P' : Module.End ℂ V) (Q Q' : Module.End ℂ Λ) (G : ℂ) (m n : ℕ) (l : Λ) (v : V) : ℂ :=
  ∑ k ∈ range (m + 1), (cc m n k : ℂ) * G ^ k * M B P P' Q Q' (n - k) (m - k) l v

theorem R_big (G : ℂ) {m n K : ℕ} (hK : m + 1 ≤ K) (l : Λ) (v : V) :
    R B P P' Q Q' G m n l v = ∑ k ∈ range K, (cc m n k : ℂ) * G ^ k * M B P P' Q Q' (n - k) (m - k) l v := by
  unfold R
  refine Finset.sum_subset (Finset.range_subset.mpr hK) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [cc_big (by omega)]
  simp

/-- 二つの因子の入れかえ -/
theorem R_symm (hP : P * P' = P' * P) (hQ : Q * Q' = Q' * Q) (G : ℂ) (m n : ℕ) (l : Λ) (v : V) : R B P P' Q Q' G m n l v = R B P' P Q' Q G n m l v := by
  rw [R_big G (K := m + n + 1) (by omega), R_big G (K := m + n + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by rw [cc_symm, M_symm hP hQ]

theorem R_succ (G : ℂ) (m n : ℕ) (l : Λ) (v : V) : R B P P' Q Q' G (m + 1) n l v
    = R B P P' Q Q' G m n (Q l) v + R B P P' Q Q' G m n l (P v) + n * G * R B P P' Q Q' G m (n - 1) l v := by
  have e0 : R B P P' Q Q' G m n (Q l) v + R B P P' Q Q' G m n l (P v)
      = ∑ k ∈ range (m + 2), (cc m n k : ℂ) * G ^ k * M B P P' Q Q' (n - k) (m + 1 - k) l v := by
    rw [Finset.sum_range_succ, cc_big (by omega : m < m + 1), Nat.cast_zero, zero_mul, zero_mul, add_zero]
    unfold R
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show m + 1 - k = (m - k) + 1 by omega]
    show _ = _ * (M B P P' Q Q' (n - k) (m - k) (Q l) v + M B P P' Q Q' (n - k) (m - k) l (P v))
    ring
  rw [e0]
  unfold R
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (m + 1), Finset.mul_sum, cc_zero, cc_zero, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cc_succ, Nat.add_sub_add_right, show n - (k + 1) = n - 1 - k by omega]
  ring

/-! ### 本物の作用素の積 -/

/-- 作用素としての :Wᵐ:（W = q + p、q を左、p を右に。定義） -/
def wop (p q : Module.End ℂ V) : ℕ → Module.End ℂ V
  | 0 => 1
  | m + 1 => q * wop p q m + wop p q m * p

theorem p_wop {p p' q' : Module.End ℂ V} {G : ℂ} (h1 : p * q' = q' * p + G • (1 : Module.End ℂ V)) (h2 : p * p' = p' * p) (n : ℕ) :
    p * wop p' q' n = wop p' q' n * p + (n * G) • wop p' q' (n - 1) := by
  induction n with
  | zero =>
    show p * 1 = 1 * p + ((0 : ℕ) * G : ℂ) • _
    simp
  | succ n ih =>
    have e : ((n : ℂ) * G) • (q' * wop p' q' (n - 1) + wop p' q' (n - 1) * p') = (n * G) • wop p' q' n := by
      cases n with
      | zero => simp
      | succ n => rfl
    show p * (q' * wop p' q' n + wop p' q' n * p') = (q' * wop p' q' n + wop p' q' n * p') * p + (((n + 1 : ℕ) : ℂ) * G) • wop p' q' n
    have a1 : p * (q' * wop p' q' n) = q' * wop p' q' n * p + (n * G) • (q' * wop p' q' (n - 1)) + G • wop p' q' n := by
      rw [← mul_assoc, h1, add_mul, mul_assoc, ih, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
    have a2 : p * (wop p' q' n * p') = wop p' q' n * p' * p + (n * G) • (wop p' q' (n - 1) * p') := by
      rw [← mul_assoc, ih, add_mul, mul_assoc, h2, ← mul_assoc, smul_mul_assoc]
    rw [smul_add] at e
    rw [mul_add, a1, a2, add_mul]
    push_cast
    rw [add_mul (n : ℂ), add_smul, ← e, one_mul]
    abel

/-- Wick の定理：:Wᵐ: と :W′ⁿ: の作用素の積の行列要素は `R` -/
theorem wick_op {p p' q q' : Module.End ℂ V} {G : ℂ} (h1 : p * q' = q' * p + G • (1 : Module.End ℂ V)) (h2 : p * p' = p' * p)
    (hQ : ∀ l v, B (Q l) v = B l (q v)) (hQ' : ∀ l v, B (Q' l) v = B l (q' v)) (m n : ℕ) (l : Λ) (v : V) :
    B l ((wop p q m * wop p' q' n) v) = R B p p' Q Q' G m n l v := by
  have z : ∀ n l v, B l (wop p' q' n v) = M0 B p' Q' n l v := fun n => by
    induction n with
    | zero => exact fun l v => rfl
    | succ n ih =>
      intro l v
      show B l (q' (wop p' q' n v) + wop p' q' n (p' v)) = M0 B p' Q' n (Q' l) v + M0 B p' Q' n l (p' v)
      rw [map_add, ← hQ', ih, ih]
  induction m generalizing n l v with
  | zero =>
    unfold R
    rw [Finset.sum_range_one, cc_zero, Nat.cast_one, pow_zero, one_mul, one_mul]
    exact z n l v
  | succ m ih =>
    have e : p (wop p' q' n v) = wop p' q' n (p v) + ((n : ℂ) * G) • wop p' q' (n - 1) v := LinearMap.congr_fun (p_wop h1 h2 n) v
    have i1 := ih n (Q l) v
    have i2 := ih n l (p v)
    have i3 := ih (n - 1) l v
    rw [LinearMap.mul_apply] at i1 i2 i3
    rw [R_succ, ← i1, ← i2, ← i3, hQ]
    show B l (q (wop p q m (wop p' q' n v)) + wop p q m (p (wop p' q' n v))) = _
    rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
    ring

/-! ### 極限と連続性 -/

theorem M_ev {pN pN' : ℕ → Module.End ℂ V} {qN qN' : ℕ → Module.End ℂ Λ} (h1 : ∀ u, ∀ᶠ N in atTop, pN N u = P u) (h2 : ∀ u, ∀ᶠ N in atTop, pN' N u = P' u)
    (h3 : ∀ u, ∀ᶠ N in atTop, qN N u = Q u) (h4 : ∀ u, ∀ᶠ N in atTop, qN' N u = Q' u) (b a : ℕ) (l : Λ) (v : V) :
    ∀ᶠ N in atTop, M B (pN N) (pN' N) (qN N) (qN' N) b a l v = M B P P' Q Q' b a l v := by
  have z : ∀ b l v, ∀ᶠ N in atTop, M0 B (pN' N) (qN' N) b l v = M0 B P' Q' b l v := fun b => by
    induction b with
    | zero => exact fun l v => Eventually.of_forall fun N => rfl
    | succ b ih =>
      intro l v
      filter_upwards [h4 l, h2 v, ih (Q' l) v, ih l (P' v)] with N e1 e2 e3 e4
      show M0 B (pN' N) (qN' N) b (qN' N l) v + M0 B (pN' N) (qN' N) b l (pN' N v) = _
      rw [e1, e2, e3, e4]
      rfl
  induction a generalizing l v with
  | zero => exact z b l v
  | succ a ih =>
    filter_upwards [h3 l, h1 v, ih (Q l) v, ih l (P v)] with N e1 e2 e3 e4
    show M B (pN N) (pN' N) (qN N) (qN' N) b a (qN N l) v + M B (pN N) (pN' N) (qN N) (qN' N) b a l (pN N v) = _
    rw [e1, e2, e3, e4]
    rfl

theorem R_tendsto {pN pN' : ℕ → Module.End ℂ V} {qN qN' : ℕ → Module.End ℂ Λ} {GN : ℕ → ℂ} {G : ℂ} (h1 : ∀ u, ∀ᶠ N in atTop, pN N u = P u)
    (h2 : ∀ u, ∀ᶠ N in atTop, pN' N u = P' u) (h3 : ∀ u, ∀ᶠ N in atTop, qN N u = Q u) (h4 : ∀ u, ∀ᶠ N in atTop, qN' N u = Q' u)
    (hG : Tendsto GN atTop (𝓝 G)) (m n : ℕ) (l : Λ) (v : V) :
    Tendsto (fun N => R B (pN N) (pN' N) (qN N) (qN' N) (GN N) m n l v) atTop (𝓝 (R B P P' Q Q' G m n l v)) := by
  unfold R
  refine tendsto_finset_sum _ fun k _ => (tendsto_const_nhds.mul (hG.pow k)).mul ?_
  exact Tendsto.congr' ((M_ev h1 h2 h3 h4 _ _ l v).mono fun N h => h.symm) tendsto_const_nhds

variable {X : Type*} [TopologicalSpace X]

/-- 連続な係数の有限和（定義） -/
inductive CV : (X → V) → Prop
  | zero : CV (fun _ => 0)
  | smul {c : X → ℂ} (h : Continuous c) (v : V) : CV (fun x => c x • v)
  | add {u w : X → V} (h : CV u) (k : CV w) : CV (fun x => u x + w x)

theorem CV.const (v : V) : CV (fun _ : X => v) := by
  simpa using CV.smul (X := X) (c := fun _ => 1) continuous_const v

theorem CV.sum {ι : Type*} (s : Finset ι) {u : ι → X → V} (h : ∀ i, CV (u i)) : CV (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CV.zero
  | insert hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

theorem CV.csmul {u : X → V} (h : CV u) {d : X → ℂ} (hd : Continuous d) : CV (fun x => d x • u x) := by
  induction h with
  | zero => simpa using CV.zero
  | smul hc v => simpa only [mul_smul] using CV.smul (hd.mul hc) v
  | add _ _ i1 i2 => simpa only [smul_add] using i1.add i2

theorem CV.op {u : X → V} (h : CV u) (A : Module.End ℂ V) : CV (fun x => A (u x)) := by
  induction h with
  | zero => simpa using CV.zero
  | smul hc v => simpa only [map_smul] using CV.smul hc (A v)
  | add _ _ i1 i2 => simpa only [map_add] using i1.add i2

theorem CV.S {A : ℕ → Module.End ℂ V} (h : LF A) {c : X → ℕ → ℂ} (hc : ∀ k, Continuous fun x => c x k) {u : X → V} (hu : CV u) :
    CV (fun x => S h (c x) (u x)) := by
  induction hu with
  | zero => simpa using CV.zero
  | @smul d hd v =>
    obtain ⟨N, hN⟩ := h v
    have := CV.sum (range N) fun k => CV.smul (hd.mul (hc k)) (A k v)
    convert this using 2
    rw [map_smul, S_sum h _ hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_smul _ _ _).symm
  | add _ _ i1 i2 => simpa only [map_add] using i1.add i2

theorem CV.pair (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) {l : X → Λ} {u : X → V} (hl : CV l) (hu : CV u) : Continuous fun x => B (l x) (u x) := by
  induction hl with
  | zero => simpa using continuous_const
  | smul hc l =>
    induction hu with
    | zero => simpa using continuous_const
    | smul hd v =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact hd.mul (hc.mul continuous_const)
    | add _ _ i1 i2 =>
      simp only [map_add]
      exact i1.add i2
  | add _ _ i1 i2 =>
    simp only [map_add, LinearMap.add_apply]
    exact i1.add i2

theorem M_cont {p p' : X → Module.End ℂ V} {q q' : X → Module.End ℂ Λ} (h1 : ∀ u : X → V, CV u → CV fun x => p x (u x))
    (h2 : ∀ u : X → V, CV u → CV fun x => p' x (u x)) (h3 : ∀ u : X → Λ, CV u → CV fun x => q x (u x)) (h4 : ∀ u : X → Λ, CV u → CV fun x => q' x (u x))
    (b a : ℕ) {l : X → Λ} {v : X → V} (hl : CV l) (hv : CV v) : Continuous fun x => M B (p x) (p' x) (q x) (q' x) b a (l x) (v x) := by
  have z : ∀ b, ∀ {l : X → Λ} {v : X → V}, CV l → CV v → Continuous fun x => M0 B (p' x) (q' x) b (l x) (v x) := fun b => by
    induction b with
    | zero => exact fun hl hv => hl.pair B hv
    | succ b ih => exact fun hl hv => (ih (h4 _ hl) hv).add (ih hl (h2 _ hv))
  induction a generalizing l v with
  | zero => exact z b hl hv
  | succ a ih => exact (ih (h3 _ hl) hv).add (ih hl (h1 _ hv))

end alg

/-! ### 減衰をつけた W -/

/-- ζ^{k+1}e^{±2πi(k+1)y}/(k+1)（定義） -/
noncomputable def ck (ζ y : ℝ) (k : ℕ) : ℂ := (ζ : ℂ) ^ (k + 1) * ex (1 + k) y * ((1 + k : ℤ) : ℂ)⁻¹

/-- `ck` の指数の符号を逆にしたもの（定義） -/
noncomputable def dk (ζ y : ℝ) (k : ℕ) : ℂ := (ζ : ℂ) ^ (k + 1) * ex (-(1 + k)) y * ((1 + k : ℤ) : ℂ)⁻¹

theorem ck_cont (k : ℕ) : Continuous fun q : ℝ × ℝ => ck q.1 q.2 k :=
  (((Complex.continuous_ofReal.comp continuous_fst).pow _).mul ((ex_cont _).comp continuous_snd)).mul continuous_const

theorem dk_cont (k : ℕ) : Continuous fun q : ℝ × ℝ => dk q.1 q.2 k :=
  (((Complex.continuous_ofReal.comp continuous_fst).pow _).mul ((ex_cont _).comp continuous_snd)).mul continuous_const

/-- 縮約 G = 2γ² ln|1 − ζ²e^{2πit}|（定義） -/
noncomputable def Gz (γ : ℂ) (ζ t : ℝ) : ℂ := γ ^ 2 * ((2 * Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ : ℝ) : ℂ)

theorem ex_norm (k : ℤ) (t : ℝ) : ‖ex k t‖ = 1 := by
  unfold ex
  rw [show (2 * Real.pi * Complex.I * k * t : ℂ) = ((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ex_conj (k : ℤ) (t : ℝ) : (starRingEnd ℂ) (ex k t) = ex (-k) t := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast
  ring

theorem ex_pow (t : ℝ) (k : ℕ) : ex 1 t ^ k = ex k t := by
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem Gz_neg (γ : ℂ) (ζ t : ℝ) : Gz γ ζ (-t) = Gz γ ζ t := by
  unfold Gz
  have : ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 (-t)‖ = ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ := by
    rw [ex_neg, ← ex_conj, ← RCLike.norm_conj (1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t), map_sub, map_one, map_mul, Complex.conj_ofReal]
  rw [this]

/-- 縮約の級数の和 -/
theorem G_sum (γ : ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (y y' : ℝ) :
    Tendsto (fun N => γ ^ 2 * -∑ k ∈ range N, ((1 + k : ℤ) : ℂ) * (ck ζ y k * dk ζ y' k + dk ζ y k * ck ζ y' k)) atTop (𝓝 (Gz γ ζ (y - y'))) := by
  obtain ⟨w, hw⟩ : ∃ w, w = ((ζ ^ 2 : ℝ) : ℂ) * ex 1 (y - y') := ⟨_, rfl⟩
  have wn : ‖w‖ < 1 := by
    rw [hw, norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have k1 := PSplit.logs wn
  have k2 := Complex.hasSum_conj'.mpr k1
  have e : ∀ k : ℕ, ((1 + k : ℤ) : ℂ) * (ck ζ y k * dk ζ y' k + dk ζ y k * ck ζ y' k)
      = w ^ (k + 1) / ((k : ℂ) + 1) + (starRingEnd ℂ) (w ^ (k + 1) / ((k : ℂ) + 1)) := fun k => by
    have hk := k_ne k
    have a1 : w ^ (k + 1) = ((ζ : ℂ) ^ (k + 1)) ^ 2 * (ex (1 + k) y * ex (-(1 + k)) y') := by
      rw [hw, mul_pow, ex_pow, ← ex_neg (1 + k) y']
      have : ex ((k + 1 : ℕ) : ℤ) (y - y') = ex (1 + k) y * ex (1 + k) (-y') := by
        unfold ex
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this]
      push_cast
      ring
    have a2 : (starRingEnd ℂ) (w ^ (k + 1)) = ((ζ : ℂ) ^ (k + 1)) ^ 2 * (ex (-(1 + k)) y * ex (1 + k) y') := by
      rw [a1, map_mul, map_mul, map_pow, map_pow, Complex.conj_ofReal, ex_conj, ex_conj, neg_neg]
    have a3 : ((k : ℂ) + 1) = ((1 + k : ℤ) : ℂ) := by push_cast; ring
    rw [map_div₀, a2, a1, map_add, Complex.conj_natCast, map_one, a3]
    unfold ck dk
    generalize ((1 + k : ℤ) : ℂ) = r at hk ⊢
    field_simp
    ring
  have s : HasSum (fun k : ℕ => ((1 + k : ℤ) : ℂ) * (ck ζ y k * dk ζ y' k + dk ζ y k * ck ζ y' k)) (-((2 * Real.log ‖1 - w‖ : ℝ) : ℂ)) := by
    refine PSplit.hcg ?_ e
    have := k1.add k2
    rwa [map_neg, ← neg_add, PSplit.log_pair] at this
  have t := (s.tendsto_sum_nat.neg).const_mul (γ ^ 2)
  rw [neg_neg, hw] at t
  exact t

namespace Two

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ] (D : Two V Λ)

/-- 減衰をつけた消滅部分（定義） -/
noncomputable def Pz (γ : ℂ) (ζ y : ℝ) : Module.End ℂ V := γ • (S (LFo D.ha 1) (ck ζ y) + S (LFo D.hb 1) (dk ζ y))

/-- 減衰をつけた生成部分と零モード（左の状態への作用、定義） -/
noncomputable def Qz (γ : ℂ) (ζ y : ℝ) : Module.End ℂ Λ := γ • (D.X' - S (LFo D.ha' 1) (dk ζ y) - S (LFo D.hb' 1) (ck ζ y))

theorem P_one' (γ : ℂ) (y : ℝ) : D.Pz γ 1 y = D.P γ y := by
  have e1 : ck 1 y = fun k : ℕ => ex (1 + k) y * ((1 + k : ℤ) : ℂ)⁻¹ := funext fun k => by simp [ck]
  have e2 : dk 1 y = fun k : ℕ => ex (1 + k) (-y) * ((1 + k : ℤ) : ℂ)⁻¹ := funext fun k => by rw [ex_neg]; simp [dk]
  unfold Pz P Af
  rw [e1, e2]

theorem Q_one' (γ : ℂ) (y : ℝ) : D.Qz γ 1 y = D.Q γ y := by
  have e1 : ck 1 y = fun k : ℕ => ex (1 + k) y * ((1 + k : ℤ) : ℂ)⁻¹ := funext fun k => by simp [ck]
  have e2 : dk 1 y = fun k : ℕ => ex (1 + k) (-y) * ((1 + k : ℤ) : ℂ)⁻¹ := funext fun k => by rw [ex_neg]; simp [dk]
  unfold Qz Q Af
  rw [e1, e2]

theorem Pz_comm (γ : ℂ) (ζ y y' : ℝ) : D.Pz γ ζ y * D.Pz γ ζ y' = D.Pz γ ζ y' * D.Pz γ ζ y := by
  have h1 := S_commS (LFo D.ha 1) (LFo D.ha 1) (ck ζ y) (ck ζ y') fun i k => by rw [D.ha.comm, if_neg (by omega), zero_smul, add_zero]
  have h2 := S_commS (LFo D.hb 1) (LFo D.hb 1) (dk ζ y) (dk ζ y') fun i k => by rw [D.hb.comm, if_neg (by omega), zero_smul, add_zero]
  have h3 := S_commS (LFo D.ha 1) (LFo D.hb 1) (ck ζ y) (dk ζ y') fun i k => D.ab _ _
  have h4 := S_commS (LFo D.hb 1) (LFo D.ha 1) (dk ζ y) (ck ζ y') fun i k => (D.ab _ _).symm
  unfold Pz
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, h1, h2, h3, h4]
  module

theorem Qz_comm (γ : ℂ) (ζ y y' : ℝ) : D.Qz γ ζ y * D.Qz γ ζ y' = D.Qz γ ζ y' * D.Qz γ ζ y := by
  have h1 := S_commS (LFo D.ha' 1) (LFo D.ha' 1) (dk ζ y) (dk ζ y') fun i k => by rw [D.ha'.comm, if_neg (by omega), zero_smul, add_zero]
  have h2 := S_commS (LFo D.hb' 1) (LFo D.hb' 1) (ck ζ y) (ck ζ y') fun i k => by rw [D.hb'.comm, if_neg (by omega), zero_smul, add_zero]
  have h3 := S_commS (LFo D.ha' 1) (LFo D.hb' 1) (dk ζ y) (ck ζ y') fun i k => D.ab' _ _
  have h4 := S_commS (LFo D.hb' 1) (LFo D.ha' 1) (ck ζ y) (dk ζ y') fun i k => (D.ab' _ _).symm
  have x1 : ∀ c, D.X' * S (LFo D.ha' 1) c = S (LFo D.ha' 1) c * D.X' := fun c => S_comm0 _ _ fun k => by
    rw [D.aX, if_neg (by omega), zero_smul, add_zero]
  have x2 : ∀ c, D.X' * S (LFo D.hb' 1) c = S (LFo D.hb' 1) c * D.X' := fun c => S_comm0 _ _ fun k => by
    rw [D.bX, if_neg (by omega), zero_smul, add_zero]
  unfold Qz
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, h1, h2, h3, h4, x1, x2]
  module

/-- W の零モード X₀ の、右の状態への作用（`Two` の X′ の転置）についての性質（定義） -/
structure Zero (X : Module.End ℂ V) : Prop where
  aX : ∀ k, k ≠ 0 → D.a k * X = X * D.a k
  bX : ∀ k, k ≠ 0 → D.b k * X = X * D.b k
  tr : ∀ l v, D.B (D.X' l) v = D.B l (X v)

/-- N 個で切った消滅部分（定義） -/
noncomputable def pN (γ : ℂ) (ζ y : ℝ) (N : ℕ) : Module.End ℂ V := γ • ∑ k ∈ range N, (ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k))

/-- N 個で切った零モードと生成部分。右の状態に作用する本物の作用素（定義） -/
noncomputable def qN (X : Module.End ℂ V) (γ : ℂ) (ζ y : ℝ) (N : ℕ) : Module.End ℂ V :=
  γ • (X - ∑ k ∈ range N, (dk ζ y k • D.a (-(1 + k)) + ck ζ y k • D.b (-(1 + k))))

/-- `qN` の転置（定義） -/
noncomputable def qN' (γ : ℂ) (ζ y : ℝ) (N : ℕ) : Module.End ℂ Λ :=
  γ • (D.X' - ∑ k ∈ range N, (dk ζ y k • D.a' (1 + k) + ck ζ y k • D.b' (1 + k)))

theorem qN_tr {X : Module.End ℂ V} (h : D.Zero X) (γ : ℂ) (ζ y : ℝ) (N : ℕ) (l : Λ) (v : V) : D.B (D.qN' γ ζ y N l) v = D.B l (D.qN X γ ζ y N v) := by
  unfold qN qN'
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply, map_smul, map_sub, map_sum, map_add, h.tr, D.tra, D.trb]

theorem pN_ev (γ : ℂ) (ζ y : ℝ) (u : V) : ∀ᶠ N in atTop, D.pN γ ζ y N u = D.Pz γ ζ y u := by
  obtain ⟨N1, h1⟩ := LFo D.ha 1 u
  obtain ⟨N2, h2⟩ := LFo D.hb 1 u
  filter_upwards [eventually_ge_atTop (N1 + N2)] with N hN
  show (γ • ∑ k ∈ range N, (ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k)) : Module.End ℂ V) u
    = γ • (S (LFo D.ha 1) (ck ζ y) u + S (LFo D.hb 1) (dk ζ y) u)
  rw [S_sum (LFo D.ha 1) _ (N := N) fun k hk => h1 k (by omega), S_sum (LFo D.hb 1) _ (N := N) fun k hk => h2 k (by omega), ← Finset.sum_add_distrib]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply]

theorem qN_ev (γ : ℂ) (ζ y : ℝ) (u : Λ) : ∀ᶠ N in atTop, D.qN' γ ζ y N u = D.Qz γ ζ y u := by
  obtain ⟨N1, h1⟩ := LFo D.ha' 1 u
  obtain ⟨N2, h2⟩ := LFo D.hb' 1 u
  filter_upwards [eventually_ge_atTop (N1 + N2)] with N hN
  show (γ • (D.X' - ∑ k ∈ range N, (dk ζ y k • D.a' (1 + k) + ck ζ y k • D.b' (1 + k))) : Module.End ℂ Λ) u
    = γ • (D.X' u - S (LFo D.ha' 1) (dk ζ y) u - S (LFo D.hb' 1) (ck ζ y) u)
  rw [S_sum (LFo D.ha' 1) _ (N := N) fun k hk => h1 k (by omega), S_sum (LFo D.hb' 1) _ (N := N) fun k hk => h2 k (by omega), sub_sub, ← Finset.sum_add_distrib]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply]

theorem sum_comm1 {A C : ℕ → Module.End ℂ V} {g : ℕ → ℂ} (N : ℕ) (h : ∀ i j, A i * C j = C j * A i + (if i = j then g i else 0) • (1 : Module.End ℂ V)) :
    (∑ i ∈ range N, A i) * ∑ j ∈ range N, C j = (∑ j ∈ range N, C j) * (∑ i ∈ range N, A i) + (∑ i ∈ range N, g i) • (1 : Module.End ℂ V) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := range N) (t := range N) (f := fun j i => C j * A i), Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [h]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_smul, Finset.sum_ite_eq, if_pos hi]

theorem pq_comm {X : Module.End ℂ V} (h : D.Zero X) (γ : ℂ) (ζ y y' : ℝ) (N : ℕ) : D.pN γ ζ y N * D.qN X γ ζ y' N = D.qN X γ ζ y' N * D.pN γ ζ y N
    + (γ ^ 2 * -∑ k ∈ range N, ((1 + k : ℤ) : ℂ) * (ck ζ y k * dk ζ y' k + dk ζ y k * ck ζ y' k)) • (1 : Module.End ℂ V) := by
  have s := sum_comm1 (A := fun k : ℕ => ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k)) (C := fun k : ℕ => dk ζ y' k • D.a (-(1 + k)) + ck ζ y' k • D.b (-(1 + k)))
    (g := fun k : ℕ => ((1 + k : ℤ) : ℂ) * (ck ζ y k * dk ζ y' k + dk ζ y k * ck ζ y' k)) N fun i j => by
      have a1 := D.ha.comm (1 + i) (-(1 + j))
      have a2 := D.hb.comm (1 + i) (-(1 + j))
      have a3 := D.ab (1 + i) (-(1 + j))
      have a4 := D.ab (-(1 + j)) (1 + i)
      beta_reduce
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, a1, a2, a3, ← a4]
      by_cases hij : i = j
      · subst hij
        rw [if_pos (by ring), if_pos rfl]
        module
      · rw [if_neg (by omega), if_neg hij]
        module
  have x : (∑ k ∈ range N, (ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k))) * X = X * ∑ k ∈ range N, (ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h.aX (1 + k) (by omega), h.bX (1 + k) (by omega)]
  unfold pN qN
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, x, s]
  module

theorem pp_comm (γ : ℂ) (ζ y y' : ℝ) (N : ℕ) : D.pN γ ζ y N * D.pN γ ζ y' N = D.pN γ ζ y' N * D.pN γ ζ y N := by
  have s := sum_comm1 (A := fun k : ℕ => ck ζ y k • D.a (1 + k) + dk ζ y k • D.b (1 + k)) (C := fun k : ℕ => ck ζ y' k • D.a (1 + k) + dk ζ y' k • D.b (1 + k))
    (g := fun _ => 0) N fun i j => by
      have a1 : D.a (1 + i) * D.a (1 + j) = D.a (1 + j) * D.a (1 + i) := by rw [D.ha.comm, if_neg (by omega), zero_smul, add_zero]
      have a2 : D.b (1 + i) * D.b (1 + j) = D.b (1 + j) * D.b (1 + i) := by rw [D.hb.comm, if_neg (by omega), zero_smul, add_zero]
      have a3 := D.ab (1 + i) (1 + j)
      have a4 := D.ab (1 + j) (1 + i)
      beta_reduce
      rw [ite_self, zero_smul, add_zero]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, a1, a2, a3, a4]
      module
  rw [Finset.sum_const_zero, zero_smul, add_zero] at s
  unfold pN
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, s]

/-- :Wᵐ:(y) :Wⁿ:(y′) の行列要素（減衰 ζ、定義） -/
noncomputable def RD (γ : ℂ) (ζ : ℝ) (m n : ℕ) (y y' : ℝ) (l : Λ) (v : V) : ℂ :=
  R D.B (D.Pz γ ζ y) (D.Pz γ ζ y') (D.Qz γ ζ y) (D.Qz γ ζ y') (Gz γ ζ (y - y')) m n l v

/-- `RD` は、モードを N 個で切った本物の作用素の積の、N → ∞ の極限 -/
theorem cut_limit {X : Module.End ℂ V} (h : D.Zero X) (γ : ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (m n : ℕ) (y y' : ℝ) (l : Λ) (v : V) :
    Tendsto (fun N => D.B l ((wop (D.pN γ ζ y N) (D.qN X γ ζ y N) m * wop (D.pN γ ζ y' N) (D.qN X γ ζ y' N) n) v)) atTop (𝓝 (D.RD γ ζ m n y y' l v)) := by
  have t := R_tendsto (B := D.B) (D.pN_ev γ ζ y) (D.pN_ev γ ζ y') (D.qN_ev γ ζ y) (D.qN_ev γ ζ y') (G_sum γ h0 h1 y y') m n l v
  refine t.congr fun N => ?_
  exact (wick_op (D.pq_comm h γ ζ y y' N) (D.pp_comm γ ζ y y' N) (D.qN_tr h γ ζ y N) (D.qN_tr h γ ζ y' N) m n l v).symm

/-- 二つの因子の入れかえについて対称 -/
theorem RD_symm (γ : ℂ) (ζ : ℝ) (m n : ℕ) (y y' : ℝ) (l : Λ) (v : V) : D.RD γ ζ m n y y' l v = D.RD γ ζ n m y' y l v := by
  unfold RD
  rw [R_symm (D.Pz_comm γ ζ y y') (D.Qz_comm γ ζ y y'), show y' - y = -(y - y') by ring, Gz_neg]

theorem M_joint (γ : ℂ) (b a : ℕ) (l : Λ) (v : V) :
    Continuous fun q : ℝ × ℝ × ℝ => M D.B (D.Pz γ q.1 q.2.1) (D.Pz γ q.1 q.2.2) (D.Qz γ q.1 q.2.1) (D.Qz γ q.1 q.2.2) b a l v := by
  have m1 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have m2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2) := by fun_prop
  have p : ∀ {s : ℝ × ℝ × ℝ → ℝ × ℝ}, Continuous s → ∀ u : ℝ × ℝ × ℝ → V, CV u → CV fun q => D.Pz γ (s q).1 (s q).2 (u q) := fun {s} hs u hu =>
    ((hu.S (LFo D.ha 1) (c := fun q => ck (s q).1 (s q).2) fun k => (ck_cont k).comp hs).add
      (hu.S (LFo D.hb 1) (c := fun q => dk (s q).1 (s q).2) fun k => (dk_cont k).comp hs)).csmul continuous_const
  have r : ∀ {s : ℝ × ℝ × ℝ → ℝ × ℝ}, Continuous s → ∀ u : ℝ × ℝ × ℝ → Λ, CV u → CV fun q => D.Qz γ (s q).1 (s q).2 (u q) := fun {s} hs u hu => by
    have := (((hu.op D.X').add ((hu.S (LFo D.ha' 1) (c := fun q => dk (s q).1 (s q).2) fun k => (dk_cont k).comp hs).csmul (continuous_const (y := (-1 : ℂ))))).add
      ((hu.S (LFo D.hb' 1) (c := fun q => ck (s q).1 (s q).2) fun k => (ck_cont k).comp hs).csmul (continuous_const (y := (-1 : ℂ))))).csmul (continuous_const (y := γ))
    convert this using 2
    unfold Qz
    simp only [LinearMap.smul_apply, LinearMap.sub_apply]
    module
  exact M_cont (B := D.B) (p m1) (p m2) (r m1) (r m2) b a (CV.const l) (CV.const v)

end Two

/-! ### 縮約の評価 -/

/-- |t|^{−1/3}（定義） -/
noncomputable def hk (t : ℝ) : ℝ := |t| ^ (-(1 / 3) : ℝ)

theorem hk_nn (t : ℝ) : 0 ≤ hk t := Real.rpow_nonneg (abs_nonneg t) _

theorem hk_int (a b : ℝ) : IntervalIntegrable hk MeasureTheory.volume a b := by
  have h1 : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 3) : ℝ)) MeasureTheory.volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun x : ℝ => (-x) ^ (-(1 / 3) : ℝ)) MeasureTheory.volume a b := by
    have := (h1 (-a) (-b)).comp_sub_left 0
    simpa using this
  have e : hk = fun x : ℝ => 2 / 3 * (x ^ (-(1 / 3) : ℝ) + (-x) ^ (-(1 / 3) : ℝ)) := by
    have key : ∀ x : ℝ, 0 < x → (-x) ^ (-(1 / 3) : ℝ) = x ^ (-(1 / 3) : ℝ) / 2 := fun x hx => by
      rw [Real.rpow_def_of_neg (by linarith), Real.log_neg_eq_log, Real.rpow_def_of_pos hx, show (-(1 / 3) : ℝ) * Real.pi = -(Real.pi / 3) by ring,
        Real.cos_neg, Real.cos_pi_div_three]
      ring
    funext x
    unfold hk
    rcases lt_trichotomy x 0 with h | h | h
    · have := key (-x) (by linarith)
      rw [neg_neg] at this
      rw [abs_of_neg h, this]
      ring
    · subst h
      rw [abs_zero, neg_zero, Real.zero_rpow (by norm_num)]
      ring
    · rw [abs_of_pos h, key x h]
      ring
  rw [e]
  exact ((h1 a b).add h2).const_mul _

/-- 上からの評価に使う関数（定義） -/
noncomputable def Hb (t : ℝ) : ℝ := hk t + hk (t - 1) + hk (t + 1)

theorem Hb_nn (t : ℝ) : 0 ≤ Hb t := add_nonneg (add_nonneg (hk_nn _) (hk_nn _)) (hk_nn _)

theorem Hb_int (y : ℝ) : IntervalIntegrable (fun y' => Hb (y - y')) MeasureTheory.volume 0 1 := by
  have h : ∀ c : ℝ, IntervalIntegrable (fun y' => hk (c - y')) MeasureTheory.volume 0 1 := fun c => by
    have := (hk_int (c - 0) (c - 1)).comp_sub_left c
    simpa using this
  have e : (fun y' => Hb (y - y')) = fun y' => hk (y - y') + hk (y - 1 - y') + hk (y + 1 - y') := funext fun y' => by
    unfold Hb
    rw [show y - y' - 1 = y - 1 - y' by ring, show y - y' + 1 = y + 1 - y' by ring]
  rw [e]
  exact ((h y).add (h (y - 1))).add (h (y + 1))

/-- y によらない上界 -/
theorem Hb_bd {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : ∫ y' in (0 : ℝ)..1, Hb (y - y') ≤ 3 * ∫ t in (-3 : ℝ)..3, hk t := by
  have h : ∀ c : ℝ, IntervalIntegrable (fun y' => hk (c - y')) MeasureTheory.volume 0 1 := fun c => by
    have := (hk_int (c - 0) (c - 1)).comp_sub_left c
    simpa using this
  have b : ∀ c : ℝ, -1 ≤ c → c ≤ 2 → ∫ y' in (0 : ℝ)..1, hk (c - y') ≤ ∫ t in (-3 : ℝ)..3, hk t := fun c h1 h2 => by
    rw [intervalIntegral.integral_comp_sub_left hk c]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun t => hk_nn t) (hk_int _ _)
  have e : (fun y' => Hb (y - y')) = fun y' => hk (y - y') + hk (y - 1 - y') + hk (y + 1 - y') := funext fun y' => by
    unfold Hb
    rw [show y - y' - 1 = y - 1 - y' by ring, show y - y' + 1 = y + 1 - y' by ring]
  rw [e, intervalIntegral.integral_add ((h y).add (h (y - 1))) (h (y + 1)), intervalIntegral.integral_add (h y) (h (y - 1))]
  have b1 := b y (by linarith [hy.1]) (by linarith [hy.2])
  have b2 := b (y - 1) (by linarith [hy.1]) (by linarith [hy.2])
  have b3 := b (y + 1) (by linarith [hy.1]) (by linarith [hy.2])
  linarith

/-- |1 − ζ²e^{2πit}| の下からの評価 -/
theorem low {ζ t : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (hne : t ≠ 0) :
    0 < ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ ∧ ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ ^ (-(1 / 3) : ℝ) ≤ Hb t := by
  have hp := Real.pi_pos
  have n1 := hk_nn t
  have n2 := hk_nn (t - 1)
  have n3 := hk_nn (t + 1)
  have key : ∃ u : ℝ, 0 < u ∧ u ≤ ‖1 - ex 1 t‖ / 2 ∧ u ^ (-(1 / 3) : ℝ) ≤ Hb t := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hs : -(2 * Real.pi * t) ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by nlinarith, by nlinarith [ht.1]⟩
      have e : PSplit.ee (0 + -(2 * Real.pi * t)) 0 = ex 1 t := by
        unfold PSplit.ee ex
        congr 1
        push_cast
        ring
      have c := PSplit.chord _ 0 hs
      rw [e] at c
      rcases PSplit.sin_low hs with g | g
      · refine ⟨-t, by linarith, ?_, ?_⟩
        · rw [show 1 / Real.pi * -(2 * Real.pi * t) = -(2 * t) by field_simp; ring] at g
          linarith
        · have : hk t = (-t) ^ (-(1 / 3) : ℝ) := by unfold hk; rw [abs_of_neg h]
          unfold Hb
          linarith
      · refine ⟨t + 1, by linarith [ht.1], ?_, ?_⟩
        · rw [show 1 / Real.pi * (2 * Real.pi - -(2 * Real.pi * t)) = 2 * (t + 1) by field_simp; ring] at g
          linarith [ht.1]
        · have : hk (t + 1) = (t + 1) ^ (-(1 / 3) : ℝ) := by unfold hk; rw [abs_of_pos (by linarith [ht.1])]
          unfold Hb
          linarith
    · have hs : 2 * Real.pi * (1 - t) ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by nlinarith [ht.2], by nlinarith⟩
      have e : PSplit.ee (0 + 2 * Real.pi * (1 - t)) 0 = ex 1 t := by
        unfold PSplit.ee ex
        rw [show Complex.I * ((0 - (0 + 2 * Real.pi * (1 - t)) : ℝ) : ℂ) = 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * t - 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      have c := PSplit.chord _ 0 hs
      rw [e] at c
      rcases PSplit.sin_low hs with g | g
      · refine ⟨1 - t, by linarith [ht.2], ?_, ?_⟩
        · rw [show 1 / Real.pi * (2 * Real.pi * (1 - t)) = 2 * (1 - t) by field_simp; ring] at g
          linarith [ht.2]
        · have : hk (t - 1) = (1 - t) ^ (-(1 / 3) : ℝ) := by unfold hk; rw [abs_of_neg (by linarith [ht.2]), neg_sub]
          unfold Hb
          linarith
      · refine ⟨t, h, ?_, ?_⟩
        · rw [show 1 / Real.pi * (2 * Real.pi - 2 * Real.pi * (1 - t)) = 2 * t by field_simp; ring] at g
          linarith
        · have : hk t = t ^ (-(1 / 3) : ℝ) := by unfold hk; rw [abs_of_pos h]
          unfold Hb
          linarith
  obtain ⟨u, u0, u1, u2⟩ := key
  have l := u1.trans (PSplit.half_le h0 h1 (ex 1 t) (ex_norm 1 t))
  exact ⟨u0.trans_le l, (Real.rpow_le_rpow_of_nonpos u0 l (by norm_num)).trans u2⟩

theorem log_pow {x : ℝ} (h0 : 0 < x) (h2 : x ≤ 2) (k : ℕ) : |Real.log x| ^ k ≤ (3 ^ k * k.factorial + 2) * x ^ (-(1 / 3) : ℝ) := by
  have p : 0 < x ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos h0 _
  have kf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rcases le_total x 1 with h | h
  · have hl : Real.log x ≤ 0 := Real.log_nonpos h0.le h
    have e := Real.pow_div_factorial_le_exp (x := -Real.log x / 3) (by linarith) k
    rw [show -Real.log x / 3 = Real.log x * (-(1 / 3)) by ring, ← Real.rpow_def_of_pos h0, div_le_iff₀ kf] at e
    have a : |Real.log x| ^ k = 3 ^ k * (Real.log x * (-(1 / 3))) ^ k := by
      rw [← mul_pow, abs_of_nonpos hl]
      congr 1
      ring
    have t3 : (0 : ℝ) < 3 ^ k := by positivity
    rw [a]
    nlinarith [mul_le_mul_of_nonneg_left e t3.le]
  · have hl : 0 ≤ Real.log x := Real.log_nonneg h
    have hl2 : Real.log x ≤ 1 := (Real.log_le_log h0 h2).trans (by linarith [Real.log_two_lt_d9])
    have a : |Real.log x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rwa [abs_of_nonneg hl])
    have b : x ^ (-1 : ℝ) ≤ x ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_neg_one] at b
    have c : (1 / 2 : ℝ) ≤ x⁻¹ := by
      rw [one_div]
      exact inv_anti₀ h0 h2
    have d : 0 ≤ (3 : ℝ) ^ k * k.factorial * x ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith

theorem x_le {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (t : ℝ) : ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem x_ne {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (t : ℝ) : ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ ≠ 0 := fun h => by
  have h2 : ‖((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ = 1 := by rw [← sub_eq_zero.mp (norm_eq_zero.mp h), norm_one]
  rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  nlinarith

/-- 対数の特異性までの評価（定義） -/
def Bd (F : ℝ → ℝ → ℝ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ y y' : ℝ, 0 ≤ ζ → ζ < 1 → y ∈ Set.Ioo (0 : ℝ) 1 → y' ∈ Set.Ioo (0 : ℝ) 1 → y ≠ y' → ‖F ζ y y'‖ ≤ C * Hb (y - y')

theorem Bd.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ → ℂ} (h : ∀ i, Bd (F i)) : Bd fun ζ y y' => ∑ i ∈ s, F i ζ y y' := by
  choose C h0 h1 using h
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ => h0 i, fun ζ y y' a b c d e => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i ζ y y' a b c d e)

theorem Bd.mul {F : ℝ → ℝ → ℝ → ℂ} (h : Bd F) {g : ℝ × ℝ × ℝ → ℂ} (hg : Continuous g) : Bd fun ζ y y' => g (ζ, y, y') * F ζ y y' := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).exists_bound_of_continuousOn hg.continuousOn
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK (0, 0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  refine ⟨K * C, mul_nonneg K0 h0, fun ζ y y' a b c d e => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hK (ζ, y, y') ⟨⟨a, b.le⟩, ⟨c.1.le, c.2.le⟩, ⟨d.1.le, d.2.le⟩⟩) (h1 ζ y y' a b c d e) (norm_nonneg _) K0

theorem G_bd (γ : ℂ) (k : ℕ) : Bd fun ζ y y' => Gz γ ζ (y - y') ^ k := by
  refine ⟨(‖γ ^ 2‖ * 2) ^ k * (3 ^ k * k.factorial + 2), by positivity, fun ζ y y' a b c d e => ?_⟩
  obtain ⟨p, q⟩ := low a b.le (t := y - y') ⟨by linarith [c.1, d.2], by linarith [c.2, d.1]⟩ (sub_ne_zero.mpr e)
  have r := log_pow p (x_le a b.le _) k
  have e1 : ‖Gz γ ζ (y - y') ^ k‖ = (‖γ ^ 2‖ * 2) ^ k * |Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 (y - y')‖| ^ k := by
    unfold Gz
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two, ← mul_assoc, mul_pow]
  rw [e1, mul_assoc]
  refine mul_le_mul_of_nonneg_left (r.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left q (by positivity)

theorem G_cont (γ : ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) : Continuous fun q : ℝ × ℝ => Gz γ ζ (q.1 - q.2) := by
  have c : Continuous fun q : ℝ × ℝ => ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 (q.1 - q.2)‖ :=
    (continuous_const.sub (continuous_const.mul ((ex_cont 1).comp (continuous_fst.sub continuous_snd)))).norm
  unfold Gz
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (c.log fun q => x_ne h0 h1 _)))

theorem G_lim (γ : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (hne : t ≠ 0) : Tendsto (fun ζ => Gz γ ζ t) (𝓝 1) (𝓝 (Gz γ 1 t)) := by
  have c : Continuous fun ζ : ℝ => ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖ :=
    (continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul continuous_const)).norm
  have l := (c.continuousAt (x := 1)).log (low zero_le_one le_rfl ht hne).1.ne'
  have l' : Tendsto (fun ζ : ℝ => Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ex 1 t‖) (𝓝 1) (𝓝 (Real.log ‖1 - (((1 : ℝ) ^ 2 : ℝ) : ℂ) * ex 1 t‖)) := l
  exact ((Complex.continuous_ofReal.tendsto _).comp (l'.const_mul 2)).const_mul (γ ^ 2)

/-! ### 二重積分の極限 -/

theorem swap01 {F : ℝ → ℝ → ℂ} (h : Continuous fun q : ℝ × ℝ => F q.1 q.2) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F x y := by
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine MeasureTheory.integral_integral_swap (f := F) ?_
  rw [MeasureTheory.Measure.prod_restrict]
  have i : MeasureTheory.IntegrableOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact i.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- 対数の特異性をもつ関数の、二重積分の極限（優収束） -/
theorem dl {F : ℝ → ℝ → ℝ → ℂ} {F1 : ℝ → ℝ → ℂ} (hc : ∀ ζ, 0 ≤ ζ → ζ < 1 → Continuous fun q : ℝ × ℝ => F ζ q.1 q.2) (hb : Bd F)
    (hl : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ y' ∈ Set.Ioo (0 : ℝ) 1, y ≠ y' → Tendsto (fun ζ => F ζ y y') (𝓝[<] 1) (𝓝 (F1 y y'))) :
    Tendsto (fun ζ => ∫ y in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, F ζ y y') (𝓝[<] 1) (𝓝 (∫ y in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, F1 y y')) := by
  obtain ⟨C, C0, hC⟩ := hb
  have ev := PSplit.ev1
  have ne : ∀ c : ℝ, ∀ᵐ s : ℝ, s ≠ c := fun c => by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  have bI : ∀ y, IntervalIntegrable (fun y' => C * Hb (y - y')) MeasureTheory.volume 0 1 := fun y => (Hb_int y).const_mul C
  have io : ∀ {s : ℝ}, s ∈ Set.uIoc (0 : ℝ) 1 → s ≠ 1 → s ∈ Set.Ioo (0 : ℝ) 1 := fun {s} hs h1 => by
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact ⟨hs.1, lt_of_le_of_ne hs.2 h1⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * (3 * ∫ t in (-3 : ℝ)..3, hk t)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [ev] with ζ h
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y y' => F ζ y y') (hc ζ h.1 h.2) 0 1).aestronglyMeasurable
  · filter_upwards [ev] with ζ h
    filter_upwards [ne 1] with y y1 hy
    have hy' := io hy y1
    have b := intervalIntegral.norm_integral_le_of_norm_le (f := fun y' => F ζ y y') (g := fun y' => C * Hb (y - y')) (a := 0) (b := 1) (μ := MeasureTheory.volume)
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (by
        filter_upwards [ne 1, ne y] with y' a1 a2 a3
        exact hC ζ y y' h.1 h.2 hy' (io a3 a1) a2.symm)) (bI y)
    refine b.trans ?_
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun y' _ => mul_nonneg C0 (Hb_nn _)), intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (Hb_bd ⟨hy'.1.le, hy'.2.le⟩) C0
  · filter_upwards [ne 1] with y y1 hy
    have hy' := io hy y1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y' => C * Hb (y - y')) ?_ ?_ (bI y) ?_
    · filter_upwards [ev] with ζ h
      exact ((hc ζ h.1 h.2).comp (by fun_prop : Continuous fun y' : ℝ => (y, y'))).aestronglyMeasurable
    · filter_upwards [ev] with ζ h
      filter_upwards [ne 1, ne y] with y' a1 a2 a3
      exact hC ζ y y' h.1 h.2 hy' (io a3 a1) a2.symm
    · filter_upwards [ne 1, ne y] with y' a1 a2 a3
      exact hl y hy' y' (io a3 a1) a2.symm

namespace Two

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ] (D : Two V Λ)

theorem RD_bd (γ : ℂ) (m n : ℕ) (l : Λ) (v : V) : Bd fun ζ y y' => D.RD γ ζ m n y y' l v := by
  have h : ∀ k, Bd fun ζ y y' => (cc m n k * M D.B (D.Pz γ ζ y) (D.Pz γ ζ y') (D.Qz γ ζ y) (D.Qz γ ζ y') (n - k) (m - k) l v) * Gz γ ζ (y - y') ^ k := fun k =>
    (G_bd γ k).mul (g := fun q => cc m n k * M D.B (D.Pz γ q.1 q.2.1) (D.Pz γ q.1 q.2.2) (D.Qz γ q.1 q.2.1) (D.Qz γ q.1 q.2.2) (n - k) (m - k) l v)
      (continuous_const.mul (D.M_joint γ (n - k) (m - k) l v))
  have s := Bd.sum (range (m + 1)) h
  have e : (fun ζ y y' => D.RD γ ζ m n y y' l v) = fun ζ y y' => ∑ k ∈ range (m + 1),
      (cc m n k * M D.B (D.Pz γ ζ y) (D.Pz γ ζ y') (D.Qz γ ζ y) (D.Qz γ ζ y') (n - k) (m - k) l v) * Gz γ ζ (y - y') ^ k := by
    funext ζ y y'
    unfold RD R
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact s

theorem RD_cont (γ : ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (m n : ℕ) (l : Λ) (v : V) : Continuous fun q : ℝ × ℝ => D.RD γ ζ m n q.1 q.2 l v := by
  have h : ∀ k, Continuous fun q : ℝ × ℝ => (cc m n k : ℂ) * Gz γ ζ (q.1 - q.2) ^ k
      * M D.B (D.Pz γ ζ q.1) (D.Pz γ ζ q.2) (D.Qz γ ζ q.1) (D.Qz γ ζ q.2) (n - k) (m - k) l v := fun k => by
    have a := (G_cont γ h0 h1).pow k
    have g : Continuous fun q : ℝ × ℝ => (ζ, q.1, q.2) := continuous_const.prod_mk (continuous_fst.prod_mk continuous_snd)
    have b := (D.M_joint γ (n - k) (m - k) l v).comp g
    exact (continuous_const.mul a).mul b
  have s := continuous_finset_sum (range (m + 1)) fun k _ => h k
  exact s

theorem RD_lim (γ : ℂ) (m n : ℕ) {y y' : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hy' : y' ∈ Set.Ioo (0 : ℝ) 1) (hne : y ≠ y') (l : Λ) (v : V) :
    Tendsto (fun ζ => D.RD γ ζ m n y y' l v) (𝓝[<] 1) (𝓝 (D.RD γ 1 m n y y' l v)) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  unfold RD R
  refine tendsto_finset_sum _ fun k _ => (tendsto_const_nhds.mul ((G_lim γ ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩ (sub_ne_zero.mpr hne)).pow k)).mul ?_
  exact ((D.M_joint γ (n - k) (m - k) l v).comp (by fun_prop : Continuous fun ζ : ℝ => (ζ, y, y'))).tendsto 1

/-- 重み c, d をかけた二重積分（定義） -/
noncomputable def II (γ : ℂ) (c d : Fin 3 → ℝ → ℂ) (ζ : ℝ) (l : Λ) (v : V) : ℂ :=
  ∫ y in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, ∑ i, ∑ j, c i y * d j y' * D.RD γ ζ (2 * (i : ℕ)) (2 * (j : ℕ)) y y' l v

variable {c d : Fin 3 → ℝ → ℂ}

theorem II_cont (γ : ℂ) (hc : ∀ i, Continuous (c i)) (hd : ∀ i, Continuous (d i)) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (l : Λ) (v : V) :
    Continuous fun q : ℝ × ℝ => ∑ i, ∑ j, c i q.1 * d j q.2 * D.RD γ ζ (2 * (i : ℕ)) (2 * (j : ℕ)) q.1 q.2 l v :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (((hc i).comp continuous_fst).mul ((hd j).comp continuous_snd)).mul (D.RD_cont γ h0 h1 _ _ l v)

/-- ζ < 1 で、二つの順序は等しい -/
theorem II_symm (γ : ℂ) (hc : ∀ i, Continuous (c i)) (hd : ∀ i, Continuous (d i)) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (l : Λ) (v : V) :
    D.II γ c d ζ l v = D.II γ d c ζ l v := by
  unfold II
  rw [swap01 (F := fun y y' => ∑ i, ∑ j, c i y * d j y' * D.RD γ ζ (2 * (i : ℕ)) (2 * (j : ℕ)) y y' l v) (D.II_cont γ hc hd h0 h1 l v)]
  refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun y' _ => ?_
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.RD_symm]
  ring

/-- ζ → 1 の極限は存在し、二つの順序で一致する -/
theorem II_lim (γ : ℂ) (hc : ∀ i, Continuous (c i)) (hd : ∀ i, Continuous (d i)) (l : Λ) (v : V) :
    Tendsto (fun ζ => D.II γ c d ζ l v) (𝓝[<] 1) (𝓝 (D.II γ c d 1 l v)) ∧ Tendsto (fun ζ => D.II γ d c ζ l v) (𝓝[<] 1) (𝓝 (D.II γ c d 1 l v)) := by
  have t : Tendsto (fun ζ => D.II γ c d ζ l v) (𝓝[<] 1) (𝓝 (D.II γ c d 1 l v)) := by
    refine dl (F := fun ζ y y' => ∑ i, ∑ j, c i y * d j y' * D.RD γ ζ (2 * (i : ℕ)) (2 * (j : ℕ)) y y' l v) (fun ζ h0 h1 => D.II_cont γ hc hd h0 h1 l v) ?_ ?_
    · exact Bd.sum _ fun i => Bd.sum _ fun j => (D.RD_bd γ (2 * (i : ℕ)) (2 * (j : ℕ)) l v).mul (g := fun q => c i q.2.1 * d j q.2.2)
        (((hc i).comp (continuous_fst.comp continuous_snd)).mul ((hd j).comp (continuous_snd.comp continuous_snd)))
    · intro y hy y' hy' hne
      exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (D.RD_lim γ _ _ hy hy' hne l v).const_mul _
  exact ⟨t, t.congr' (PSplit.ev1.mono fun ζ h => D.II_symm γ hc hd h.1 h.2 l v)⟩

end Two

end CFT.WickF
