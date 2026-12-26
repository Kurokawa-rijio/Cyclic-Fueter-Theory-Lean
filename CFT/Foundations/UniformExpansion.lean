/-
  一様な 2 次の展開（VII.4 の道具）。

  Ex F F₀ F₁ F₂：F(t, x) = F₀(x) + tF₁(x) + t²F₂(x) + O(t³)（x について一様、F_i は有界）。
  和・積・平方根・逆数・指数関数・積分で閉じる。
-/
import Mathlib.Data.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner

namespace CFT

open Finset MeasureTheory

variable {X : Type*}

/-- 一様な 2 次の展開（定義） -/
structure Ex (F : ℝ → X → ℝ) (F0 F1 F2 : X → ℝ) : Prop where
  b0 : ∃ C, ∀ x, |F0 x| ≤ C
  b1 : ∃ C, ∀ x, |F1 x| ≤ C
  b2 : ∃ C, ∀ x, |F2 x| ≤ C
  err : ∃ C τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ x, |F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)| ≤ C * |t| ^ 3

namespace Ex

variable {F G : ℝ → X → ℝ} {F0 F1 F2 G0 G1 G2 : X → ℝ}

theorem const {f : X → ℝ} (h : ∃ C, ∀ x, |f x| ≤ C) : Ex (fun _ => f) f (fun _ => 0) (fun _ => 0) :=
  ⟨h, ⟨0, by simp⟩, ⟨0, by simp⟩, 0, 1, one_pos, le_rfl, by simp⟩

theorem num (c : ℝ) : Ex (fun _ (_ : X) => c) (fun _ => c) (fun _ => 0) (fun _ => 0) := const ⟨|c|, fun _ => le_rfl⟩

theorem congr (h : Ex F F0 F1 F2) (h0 : ∀ x, F0 x = G0 x) (h1 : ∀ x, F1 x = G1 x) (h2 : ∀ x, F2 x = G2 x) : Ex F G0 G1 G2 := by
  rw [← funext h0, ← funext h1, ← funext h2]
  exact h

theorem congrF (h : Ex F F0 F1 F2) (hF : ∀ t x, G t x = F t x) : Ex G F0 F1 F2 := by
  rw [show G = F from funext fun t => funext fun x => hF t x]
  exact h

theorem bdd_add {f g : X → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) (hg : ∃ C, ∀ x, |g x| ≤ C) : ∃ C, ∀ x, |f x + g x| ≤ C := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun x => (abs_add _ _).trans (add_le_add (ha x) (hb x))⟩

theorem bdd_mul {f g : X → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) (hg : ∃ C, ∀ x, |g x| ≤ C) : ∃ C, ∀ x, |f x * g x| ≤ C := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a * b, fun x => by rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))⟩

theorem add (hF : Ex F F0 F1 F2) (hG : Ex G G0 G1 G2) :
    Ex (fun t x => F t x + G t x) (fun x => F0 x + G0 x) (fun x => F1 x + G1 x) (fun x => F2 x + G2 x) := by
  refine ⟨bdd_add hF.b0 hG.b0, bdd_add hF.b1 hG.b1, bdd_add hF.b2 hG.b2, ?_⟩
  obtain ⟨a, τ, h1, h1', ha⟩ := hF.err
  obtain ⟨b, σ, h2, _, hb⟩ := hG.err
  refine ⟨a + b, min τ σ, lt_min h1 h2, (min_le_left _ _).trans h1', fun t ht x => ?_⟩
  have e1 := ha t (ht.trans (min_le_left _ _)) x
  have e2 := hb t (ht.trans (min_le_right _ _)) x
  have e : F t x + G t x - (F0 x + G0 x + t * (F1 x + G1 x) + t ^ 2 * (F2 x + G2 x))
      = (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) + (G t x - (G0 x + t * G1 x + t ^ 2 * G2 x)) := by ring
  rw [e, add_mul]
  exact (abs_add _ _).trans (add_le_add e1 e2)

/-- 補題（軽）：展開をもつ関数は、t が小さいとき一様に有界 -/
theorem bdd (hF : Ex F F0 F1 F2) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → ∀ x, |F t x| ≤ C := by
  obtain ⟨c0, h0⟩ := hF.b0
  obtain ⟨c1, h1⟩ := hF.b1
  obtain ⟨c2, h2⟩ := hF.b2
  obtain ⟨c, τ, ht, ht', h⟩ := hF.err
  refine ⟨|c0| + |c1| + |c2| + |c|, τ, by positivity, ht, fun t hτ x => ?_⟩
  have t1 : |t| ≤ 1 := hτ.trans ht'
  have a0 : |F0 x| ≤ |c0| := (h0 x).trans (le_abs_self _)
  have a1 : |t * F1 x| ≤ |c1| := by
    rw [abs_mul]
    calc |t| * |F1 x| ≤ 1 * |c1| := mul_le_mul t1 ((h1 x).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
      _ = |c1| := one_mul _
  have a2 : |t ^ 2 * F2 x| ≤ |c2| := by
    rw [abs_mul, abs_pow]
    calc |t| ^ 2 * |F2 x| ≤ 1 * |c2| :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) t1) ((h2 x).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
      _ = |c2| := one_mul _
  have a3 : |F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)| ≤ |c| := by
    refine (h t hτ x).trans ?_
    calc c * |t| ^ 3 ≤ |c| * 1 := mul_le_mul (le_abs_self _) (pow_le_one₀ (abs_nonneg _) t1) (by positivity) (abs_nonneg _)
      _ = |c| := mul_one _
  have e : F t x = F0 x + t * F1 x + t ^ 2 * F2 x + (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) := by ring
  rw [e]
  refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add a0 a1)) a2)) a3)

theorem mul (hF : Ex F F0 F1 F2) (hG : Ex G G0 G1 G2) :
    Ex (fun t x => F t x * G t x) (fun x => F0 x * G0 x) (fun x => F0 x * G1 x + F1 x * G0 x)
      (fun x => F0 x * G2 x + F1 x * G1 x + F2 x * G0 x) := by
  refine ⟨bdd_mul hF.b0 hG.b0, bdd_add (bdd_mul hF.b0 hG.b1) (bdd_mul hF.b1 hG.b0),
    bdd_add (bdd_add (bdd_mul hF.b0 hG.b2) (bdd_mul hF.b1 hG.b1)) (bdd_mul hF.b2 hG.b0), ?_⟩
  obtain ⟨a, τ, h1, h1', ha⟩ := hF.err
  obtain ⟨b, σ, h2, _, hb⟩ := hG.err
  obtain ⟨A, τ', hA0, h3, hA⟩ := hF.bdd
  obtain ⟨p0, hp0⟩ := hG.b0
  obtain ⟨p1, hp1⟩ := hG.b1
  obtain ⟨p2, hp2⟩ := hG.b2
  obtain ⟨r, hr⟩ := bdd_add (bdd_mul hF.b1 hG.b2) (bdd_mul hF.b2 hG.b1)
  obtain ⟨r', hr'⟩ := bdd_mul hF.b2 hG.b2
  refine ⟨|A * b| + |a| * (|p0| + |p1| + |p2|) + |r| + |r'|, min (min τ σ) τ', lt_min (lt_min h1 h2) h3,
    ((min_le_left _ _).trans (min_le_left _ _)).trans h1', fun t ht x => ?_⟩
  have t1 : |t| ≤ 1 := ht.trans (((min_le_left _ _).trans (min_le_left _ _)).trans h1')
  have e1 := ha t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) x
  have e2 := hb t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))) x
  have e3 := hA t (ht.trans (min_le_right _ _)) x
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have q : |G0 x + t * G1 x + t ^ 2 * G2 x| ≤ |p0| + |p1| + |p2| := by
    have a1 : |t * G1 x| ≤ |p1| := by
      rw [abs_mul]
      calc |t| * |G1 x| ≤ 1 * |p1| := mul_le_mul t1 ((hp1 x).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
        _ = |p1| := one_mul _
    have a2 : |t ^ 2 * G2 x| ≤ |p2| := by
      rw [abs_mul, abs_pow]
      calc |t| ^ 2 * |G2 x| ≤ 1 * |p2| :=
            mul_le_mul (pow_le_one₀ (abs_nonneg _) t1) ((hp2 x).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
        _ = |p2| := one_mul _
    exact (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add ((hp0 x).trans (le_abs_self _)) a1)) a2)
  have e : F t x * G t x - (F0 x * G0 x + t * (F0 x * G1 x + F1 x * G0 x) + t ^ 2 * (F0 x * G2 x + F1 x * G1 x + F2 x * G0 x))
      = F t x * (G t x - (G0 x + t * G1 x + t ^ 2 * G2 x)) + (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) * (G0 x + t * G1 x + t ^ 2 * G2 x)
        + t ^ 3 * (F1 x * G2 x + F2 x * G1 x) + t ^ 4 * (F2 x * G2 x) := by ring
  have b1 : |F t x * (G t x - (G0 x + t * G1 x + t ^ 2 * G2 x))| ≤ |A * b| * |t| ^ 3 := by
    rw [abs_mul]
    calc |F t x| * |G t x - (G0 x + t * G1 x + t ^ 2 * G2 x)| ≤ A * (b * |t| ^ 3) := mul_le_mul e3 e2 (abs_nonneg _) hA0
      _ = A * b * |t| ^ 3 := by ring
      _ ≤ |A * b| * |t| ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) ht3
  have b2 : |(F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) * (G0 x + t * G1 x + t ^ 2 * G2 x)| ≤ |a| * (|p0| + |p1| + |p2|) * |t| ^ 3 := by
    rw [abs_mul]
    calc |F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)| * |G0 x + t * G1 x + t ^ 2 * G2 x| ≤ (|a| * |t| ^ 3) * (|p0| + |p1| + |p2|) :=
          mul_le_mul (e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht3)) q (abs_nonneg _) (by positivity)
      _ = |a| * (|p0| + |p1| + |p2|) * |t| ^ 3 := by ring
  have b3 : |t ^ 3 * (F1 x * G2 x + F2 x * G1 x)| ≤ |r| * |t| ^ 3 := by
    rw [abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hr x).trans (le_abs_self _)) ht3
  have b4 : |t ^ 4 * (F2 x * G2 x)| ≤ |r'| * |t| ^ 3 := by
    rw [abs_mul, abs_pow, mul_comm]
    refine mul_le_mul ((hr' x).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
    calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left t1 ht3
      _ = |t| ^ 3 := mul_one _
  rw [e]
  refine (abs_add _ _).trans ((add_le_add ((abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
  ring

theorem smul (c : ℝ) (hF : Ex F F0 F1 F2) : Ex (fun t x => c * F t x) (fun x => c * F0 x) (fun x => c * F1 x) (fun x => c * F2 x) :=
  ((num c).mul hF).congr (fun _ => rfl) (fun _ => by ring) fun _ => by ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → X → ℝ} {F0 F1 F2 : ι → X → ℝ} (h : ∀ i ∈ s, Ex (F i) (F0 i) (F1 i) (F2 i)) :
    Ex (fun t x => ∑ i ∈ s, F i t x) (fun x => ∑ i ∈ s, F0 i x) (fun x => ∑ i ∈ s, F1 i x) (fun x => ∑ i ∈ s, F2 i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using num (X := X) 0
  | insert hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- 指数関数 e^{tb} -/
theorem exp (b : ℝ) : Ex (fun t (_ : X) => Real.exp (t * b)) (fun _ => 1) (fun _ => b) (fun _ => b ^ 2 / 2) := by
  refine ⟨⟨1, by simp⟩, ⟨|b|, fun _ => le_rfl⟩, ⟨|b ^ 2 / 2|, fun _ => le_rfl⟩, |b| ^ 3, 1 / (1 + |b|), by positivity,
    (div_le_one (by positivity)).mpr (by linarith [abs_nonneg b]), fun t ht x => ?_⟩
  have h1 : |t * b| ≤ 1 := by
    rw [abs_mul]
    calc |t| * |b| ≤ 1 / (1 + |b|) * |b| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = |b| / (1 + |b|) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 := Real.exp_bound h1 (n := 3) (by norm_num)
  have h3 : ∑ m ∈ range 3, (t * b) ^ m / (m.factorial : ℝ) = 1 + t * b + t ^ 2 * (b ^ 2 / 2) := by
    simp [sum_range_succ, Nat.factorial]
    ring
  rw [h3] at h2
  refine h2.trans ?_
  have h4 : 0 ≤ |t * b| ^ 3 := by positivity
  calc |t * b| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) ≤ |t * b| ^ 3 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ h4
        norm_num [Nat.factorial]
    _ = |b| ^ 3 * |t| ^ 3 := by rw [abs_mul]; ring

/-- 補題（軽）：1 で始まる展開は、t が小さいとき 1/2 以上 -/
theorem half {F1 F2 : X → ℝ} (h1 : ∃ C, ∀ x, |F1 x| ≤ C) (h2 : ∃ C, ∀ x, |F2 x| ≤ C) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ t, |t| ≤ τ → ∀ x, 1 / 2 ≤ 1 + t * F1 x + t ^ 2 * F2 x := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨1 / (2 * (1 + |a| + |b|)), by positivity, (div_le_one (by positivity)).mpr (by linarith [abs_nonneg a, abs_nonneg b]), fun t ht x => ?_⟩
  have t1 : |t| ≤ 1 := ht.trans ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg a, abs_nonneg b]))
  have e1 : |t * F1 x + t ^ 2 * F2 x| ≤ |t| * (1 + |a| + |b|) := by
    have k1 : |t * F1 x| ≤ |t| * |a| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((ha x).trans (le_abs_self _)) (abs_nonneg _)
    have k2 : |t ^ 2 * F2 x| ≤ |t| * |b| := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul ?_ ((hb x).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
      calc |t| ^ 2 = |t| * |t| := sq _
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg _)
        _ = |t| := mul_one _
    refine (abs_add _ _).trans ?_
    linarith [abs_nonneg t]
  have e2 : |t| * (1 + |a| + |b|) ≤ 1 / 2 := by
    calc |t| * (1 + |a| + |b|) ≤ 1 / (2 * (1 + |a| + |b|)) * (1 + |a| + |b|) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have := neg_abs_le (t * F1 x + t ^ 2 * F2 x)
  linarith

/-- 逆数 -/
theorem inv {F1 F2 : X → ℝ} (hF : Ex F (fun _ => 1) F1 F2) :
    Ex (fun t x => (F t x)⁻¹) (fun _ => 1) (fun x => -F1 x) (fun x => F1 x ^ 2 - F2 x) := by
  have g1 : ∃ C, ∀ x, |-F1 x| ≤ C := by simpa only [abs_neg] using hF.b1
  have g2 : ∃ C, ∀ x, |F1 x ^ 2 - F2 x| ≤ C := by
    simpa only [sq, sub_eq_add_neg] using bdd_add (bdd_mul hF.b1 hF.b1) (by simpa only [abs_neg] using hF.b2 : ∃ C, ∀ x, |-F2 x| ≤ C)
  have one : ∃ C, ∀ x : X, |(fun _ => (1 : ℝ)) x| ≤ C := ⟨1, by simp⟩
  let P : ℝ → X → ℝ := fun t x => 1 + t * -F1 x + t ^ 2 * (F1 x ^ 2 - F2 x)
  have hP : Ex P (fun _ => 1) (fun x => -F1 x) (fun x => F1 x ^ 2 - F2 x) := ⟨one, g1, g2, 0, 1, one_pos, le_rfl, by simp [P]⟩
  refine ⟨one, g1, g2, ?_⟩
  obtain ⟨c, τ, h1, h1', hc⟩ := (hF.mul hP).err
  obtain ⟨a, σ, h2, _, ha⟩ := hF.err
  obtain ⟨ρ, h3, _, hρ⟩ := half hF.b1 hF.b2
  refine ⟨4 * |c|, min (min τ σ) (min ρ (1 / (4 * (1 + |a|)))), lt_min (lt_min h1 h2) (lt_min h3 (by positivity)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans h1', fun t ht x => ?_⟩
  have t1 : |t| ≤ 1 := ht.trans (((min_le_left _ _).trans (min_le_left _ _)).trans h1')
  have e1 := hc t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) x
  have e2 := ha t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))) x
  have e3 := hρ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) x
  have e4 : |t| ≤ 1 / (4 * (1 + |a|)) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e5 : a * |t| ^ 3 ≤ 1 / 4 := by
    have k : |t| ^ 3 ≤ |t| := by
      calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) t1) (abs_nonneg _)
        _ = |t| := mul_one _
    calc a * |t| ^ 3 ≤ (1 + |a|) * |t| :=
          mul_le_mul (by linarith [le_abs_self a]) k (by positivity) (by positivity)
      _ ≤ (1 + |a|) * (1 / (4 * (1 + |a|))) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hF4 : 1 / 4 ≤ F t x := by
    have := neg_abs_le (F t x - (1 + t * F1 x + t ^ 2 * F2 x))
    linarith
  have hpos : 0 < F t x := by linarith
  have e6 : |F t x * P t x - 1| ≤ |c| * |t| ^ 3 := by
    have k : (1 : ℝ) * 1 + t * (1 * -F1 x + F1 x * 1) + t ^ 2 * (1 * (F1 x ^ 2 - F2 x) + F1 x * -F1 x + F2 x * 1) = 1 := by ring
    rw [k] at e1
    exact e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have e7 : (F t x)⁻¹ - (1 + t * -F1 x + t ^ 2 * (F1 x ^ 2 - F2 x)) = -(F t x * P t x - 1) * (F t x)⁻¹ := by
    show (F t x)⁻¹ - P t x = _
    field_simp
  rw [e7, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hpos)]
  have e8 : (F t x)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  calc |F t x * P t x - 1| * (F t x)⁻¹ ≤ (|c| * |t| ^ 3) * 4 := mul_le_mul e6 e8 (inv_nonneg.mpr hpos.le) (by positivity)
    _ = 4 * |c| * |t| ^ 3 := by ring

/-- 平方根 -/
theorem sqrt {F1 F2 : X → ℝ} (hF : Ex F (fun _ => 1) F1 F2) (h0 : ∀ t x, 0 ≤ F t x) :
    Ex (fun t x => √(F t x)) (fun _ => 1) (fun x => F1 x / 2) (fun x => F2 x / 2 - F1 x ^ 2 / 8) := by
  have g1 : ∃ C, ∀ x, |F1 x / 2| ≤ C := by
    simpa only [div_eq_mul_inv] using bdd_mul hF.b1 (⟨|(2 : ℝ)⁻¹|, fun _ => le_rfl⟩ : ∃ C, ∀ _x : X, |(2 : ℝ)⁻¹| ≤ C)
  have g2 : ∃ C, ∀ x, |F2 x / 2 - F1 x ^ 2 / 8| ≤ C := by
    have a1 := bdd_mul hF.b2 (⟨|(2 : ℝ)⁻¹|, fun _ => le_rfl⟩ : ∃ C, ∀ _x : X, |(2 : ℝ)⁻¹| ≤ C)
    have a2 := bdd_mul (bdd_mul hF.b1 hF.b1) (⟨|-(8 : ℝ)⁻¹|, fun _ => le_rfl⟩ : ∃ C, ∀ _x : X, |-(8 : ℝ)⁻¹| ≤ C)
    obtain ⟨C, hC⟩ := bdd_add a1 a2
    exact ⟨C, fun x => by
      rw [show F2 x / 2 - F1 x ^ 2 / 8 = F2 x * (2 : ℝ)⁻¹ + F1 x * F1 x * -(8 : ℝ)⁻¹ by ring]
      exact hC x⟩
  have one : ∃ C, ∀ x : X, |(fun _ => (1 : ℝ)) x| ≤ C := ⟨1, by simp⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ → X → ℝ, P = fun t x => 1 + t * (F1 x / 2) + t ^ 2 * (F2 x / 2 - F1 x ^ 2 / 8) := ⟨_, rfl⟩
  have hP : Ex P (fun _ => 1) (fun x => F1 x / 2) (fun x => F2 x / 2 - F1 x ^ 2 / 8) := ⟨one, g1, g2, 0, 1, one_pos, le_rfl, by simp [hPd]⟩
  refine ⟨one, g1, g2, ?_⟩
  obtain ⟨c, τ, h1, h1', hc⟩ := (hP.mul hP).err
  obtain ⟨a, σ, h2, _, ha⟩ := hF.err
  obtain ⟨ρ, h3, _, hρ⟩ := half g1 g2
  refine ⟨2 * (|a| + |c|), min (min τ σ) ρ, lt_min (lt_min h1 h2) h3,
    ((min_le_left _ _).trans (min_le_left _ _)).trans h1', fun t ht x => ?_⟩
  have e1 := hc t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))) x
  have e2 := ha t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))) x
  have e3 : 1 / 2 ≤ P t x := by rw [hPd]; exact hρ t (ht.trans (min_le_right _ _)) x
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have hs := Real.sqrt_nonneg (F t x)
  have hq := Real.mul_self_sqrt (h0 t x)
  have e4 : |F t x - P t x * P t x| ≤ (|a| + |c|) * |t| ^ 3 := by
    have k : (1 : ℝ) * 1 + t * (1 * (F1 x / 2) + F1 x / 2 * 1) + t ^ 2 * (1 * (F2 x / 2 - F1 x ^ 2 / 8) + F1 x / 2 * (F1 x / 2) + (F2 x / 2 - F1 x ^ 2 / 8) * 1)
        = 1 + t * F1 x + t ^ 2 * F2 x := by ring
    rw [k] at e1
    have e : F t x - P t x * P t x = (F t x - (1 + t * F1 x + t ^ 2 * F2 x)) - (P t x * P t x - (1 + t * F1 x + t ^ 2 * F2 x)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (e2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht3))
      (e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht3))).trans (le_of_eq ?_))
    ring
  have e5 : F t x - P t x * P t x = (√(F t x) - P t x) * (√(F t x) + P t x) := by linear_combination -hq
  have e6 : 1 / 2 ≤ √(F t x) + P t x := by linarith
  rw [e5, abs_mul, abs_of_pos (show 0 < √(F t x) + P t x by linarith)] at e4
  have hPx : 1 + t * (F1 x / 2) + t ^ 2 * (F2 x / 2 - F1 x ^ 2 / 8) = P t x := by rw [hPd]
  rw [hPx]
  have e7 : |√(F t x) - P t x| * (1 / 2) ≤ |√(F t x) - P t x| * (√(F t x) + P t x) := mul_le_mul_of_nonneg_left e6 (abs_nonneg _)
  linarith

/-- 積分 -/
theorem integral [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hF : Ex F F0 F1 F2) (i : ∀ t, Integrable (F t) μ)
    (i0 : Integrable F0 μ) (i1 : Integrable F1 μ) (i2 : Integrable F2 μ) :
    Ex (fun t (_ : Unit) => ∫ x, F t x ∂μ) (fun _ => ∫ x, F0 x ∂μ) (fun _ => ∫ x, F1 x ∂μ) (fun _ => ∫ x, F2 x ∂μ) := by
  refine ⟨⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, ?_⟩
  obtain ⟨c, τ, h1, h1', hc⟩ := hF.err
  refine ⟨c * (μ Set.univ).toReal, τ, h1, h1', fun t ht _ => ?_⟩
  have e : ∫ x, F t x ∂μ - (∫ x, F0 x ∂μ + t * ∫ x, F1 x ∂μ + t ^ 2 * ∫ x, F2 x ∂μ)
      = ∫ x, (F t x - (F0 x + t * F1 x + t ^ 2 * F2 x)) ∂μ := by
    have j1 : Integrable (fun x => t * F1 x) μ := i1.const_mul t
    have j2 : Integrable (fun x => t ^ 2 * F2 x) μ := i2.const_mul _
    have j3 : Integrable (fun x => F0 x + t * F1 x) μ := i0.add j1
    have j4 : Integrable (fun x => F0 x + t * F1 x + t ^ 2 * F2 x) μ := j3.add j2
    rw [integral_sub (i t) j4, integral_add j3 j2, integral_add i0 j1, integral_mul_left, integral_mul_left]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => hc t ht x)).trans (le_of_eq ?_)
  ring

end Ex

end CFT
