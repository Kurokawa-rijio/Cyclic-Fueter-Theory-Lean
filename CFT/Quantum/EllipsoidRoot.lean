/-
  n 乗根の 2 次の展開（VII.4 の道具、`root_expand`）：f = 1 + vt² + O(t³) なら f^{1/n} = 1 + (v/n)t² + O(t³)。
-/
import CFT.Quantum.EllipsoidArea

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- 補題（軽）：(1 + x)^n = 1 + nx + O(x²)（0 ≤ x ≤ 1） -/
theorem pow_near (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |(1 + x) ^ n - (1 + n * x)| ≤ C * x ^ 2 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun x _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨n + 2 * C, by positivity, fun x h0 h1 => ?_⟩
    have e : (1 + x) ^ (n + 1) - (1 + ((n + 1 : ℕ) : ℝ) * x) = n * x ^ 2 + (1 + x) * ((1 + x) ^ n - (1 + n * x)) := by push_cast; ring
    rw [e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul (1 + x), abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * x ^ 2)]
    have a := h x h0 h1
    have a2 : (1 + x) * |(1 + x) ^ n - (1 + n * x)| ≤ 2 * (C * x ^ 2) := mul_le_mul (by linarith) a (abs_nonneg _) zero_le_two
    linarith

/-- 補題（軽）：p ≥ 1、y ≥ 0 なら |y − p| ≤ |y^{n+1} − p^{n+1}| -/
theorem root_near (n : ℕ) {y p : ℝ} (hy : 0 ≤ y) (hp : 1 ≤ p) : |y - p| ≤ |y ^ (n + 1) - p ^ (n + 1)| := by
  have h1 : 1 ≤ p ^ n := one_le_pow₀ hp
  rcases le_total y p with h | h
  · have h2 : y ^ n ≤ p ^ n := pow_le_pow_left hy h n
    have h3 : y ^ (n + 1) ≤ p ^ (n + 1) := pow_le_pow_left hy h _
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), pow_succ, pow_succ]
    have h4 := mul_le_mul_of_nonneg_right h2 hy
    have h5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ p - y)
    linarith
  · have h2 : p ^ n ≤ y ^ n := pow_le_pow_left (by linarith) h n
    have h3 : p ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left (by linarith) h _
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), pow_succ, pow_succ]
    have h4 := mul_le_mul_of_nonneg_right h2 hy
    have h5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ y - p)
    linarith

/-- 数の列の展開を Ex の形にする -/
theorem ex_of {f : ℝ → ℝ} {a c : ℝ} (h : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |f t - (a + c * t ^ 2)| ≤ C * |t| ^ 3) :
    Ex (fun t (_ : Unit) => f t) (fun _ => a) (fun _ => 0) (fun _ => c) := by
  obtain ⟨C, τ, -, hτ, h⟩ := h
  refine ⟨⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩, C, min τ 1, lt_min hτ one_pos, min_le_right _ _, fun t ht _ => ?_⟩
  rw [mul_zero, add_zero, mul_comm (t ^ 2)]
  exact h t (ht.trans (min_le_left _ _))

/-- 補題（中）：(V/V₀)^{1/(n+1)} の展開 -/
theorem root_expand {f : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (hf : ∀ t, 0 ≤ f t)
    (h : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |f t - (1 + v * t ^ 2)| ≤ C * |t| ^ 3) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |f t ^ (((n + 1 : ℕ) : ℝ)⁻¹) - (1 + v / (n + 1 : ℕ) * t ^ 2)| ≤ C * |t| ^ 3 := by
  obtain ⟨C, τ, hC, hτ, h⟩ := h
  obtain ⟨D, hD, hp⟩ := pow_near (n + 1)
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set k := v / (n + 1 : ℕ)
  have hk : 0 ≤ k := by positivity
  refine ⟨C + D * k ^ 2, min τ (1 / (1 + k)), by positivity, by positivity, fun t ht => ?_⟩
  have a1 := h t (ht.trans (min_le_left _ _))
  have t0 := abs_nonneg t
  have t2 : |t| ≤ 1 / (1 + k) := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at t2
  have t1 : |t| ≤ 1 := by nlinarith
  have ts : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have x0 : 0 ≤ k * t ^ 2 := by positivity
  have x1 : k * t ^ 2 ≤ 1 := by rw [ts]; nlinarith [mul_nonneg hk t0]
  have a2 := hp _ x0 x1
  have e1 : (f t ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (n + 1) = f t := Real.rpow_inv_natCast_pow (hf t) (Nat.succ_ne_zero n)
  have e2 : 1 + ((n + 1 : ℕ) : ℝ) * (k * t ^ 2) = 1 + v * t ^ 2 := by simp only [k]; field_simp; ring
  rw [e2] at a2
  refine (root_near n (Real.rpow_nonneg (hf t) _) (by linarith : (1 : ℝ) ≤ 1 + k * t ^ 2)).trans ?_
  rw [e1]
  have e3 : f t - (1 + k * t ^ 2) ^ (n + 1) = (f t - (1 + v * t ^ 2)) - ((1 + k * t ^ 2) ^ (n + 1) - (1 + v * t ^ 2)) := by ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  have t4 : (k * t ^ 2) ^ 2 ≤ k ^ 2 * |t| ^ 3 := by
    rw [mul_pow, ts]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc (|t| ^ 2) ^ 2 = |t| ^ 4 := by ring
      _ ≤ |t| ^ 3 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have := mul_le_mul_of_nonneg_left t4 hD
  linarith

end CFT.EllipsoidSphere
