/-
  多項式 × e^{−j|f|} で押さえられる関数の類（VI.8-B の道具）。

  Dm I j F：η ∈ I で一様に |F(η, f)| ≤ K(1 + |f|)^k e^{−j|f|}（ある k、K で）。和と積で閉じる。
  j ≥ 2 なら |F| ≤ K′e^{−|f|}（`Dm.two`）。微分と積分の交換の条件を、一つ一つ計算せずに確かめるために使う。
-/
import CFT.Quantum.ModulatedFlux

namespace CFT.ModEnergy

/-- 多項式 × e^{−j|f|} で押さえられる（定義） -/
def Dm (I : Set ℝ) (j : ℕ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ η ∈ I, ∀ f, |F η f| ≤ K * (1 + |f|) ^ k * Real.exp (-|f|) ^ j

variable {I : Set ℝ} {i j : ℕ} {F G : ℝ → ℝ → ℝ}

theorem one_le_x (f : ℝ) : 1 ≤ 1 + |f| := by linarith [abs_nonneg f]

theorem Dm.add (h : Dm I j F) (h' : Dm I j G) : Dm I j fun η f => F η f + G η f := by
  obtain ⟨k, K, h0, h⟩ := h
  obtain ⟨k', K', h0', h'⟩ := h'
  refine ⟨k + k', K + K', by positivity, fun η hη f => ?_⟩
  have hx := one_le_x f
  have hE : 0 ≤ Real.exp (-|f|) ^ j := by positivity
  have p1 : (1 + |f|) ^ k ≤ (1 + |f|) ^ (k + k') := pow_le_pow_right₀ hx (Nat.le_add_right _ _)
  have p2 : (1 + |f|) ^ k' ≤ (1 + |f|) ^ (k + k') := pow_le_pow_right₀ hx (Nat.le_add_left _ _)
  calc |F η f + G η f| ≤ |F η f| + |G η f| := abs_add _ _
    _ ≤ K * (1 + |f|) ^ k * Real.exp (-|f|) ^ j + K' * (1 + |f|) ^ k' * Real.exp (-|f|) ^ j := add_le_add (h η hη f) (h' η hη f)
    _ ≤ K * (1 + |f|) ^ (k + k') * Real.exp (-|f|) ^ j + K' * (1 + |f|) ^ (k + k') * Real.exp (-|f|) ^ j :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 h0) hE) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p2 h0') hE)
    _ = _ := by ring

theorem Dm.mul (h : Dm I i F) (h' : Dm I j G) : Dm I (i + j) fun η f => F η f * G η f := by
  obtain ⟨k, K, h0, h⟩ := h
  obtain ⟨k', K', h0', h'⟩ := h'
  refine ⟨k + k', K * K', by positivity, fun η hη f => ?_⟩
  rw [abs_mul]
  have hx : 0 ≤ 1 + |f| := by positivity
  calc |F η f| * |G η f| ≤ (K * (1 + |f|) ^ k * Real.exp (-|f|) ^ i) * (K' * (1 + |f|) ^ k' * Real.exp (-|f|) ^ j) :=
        mul_le_mul (h η hη f) (h' η hη f) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem Dm.param {c : ℝ → ℝ} {C : ℝ} (h : ∀ η ∈ I, |c η| ≤ C) : Dm I 0 fun η _ => c η :=
  ⟨0, |C|, abs_nonneg _, fun η hη f => by rw [pow_zero, pow_zero, mul_one, mul_one]; exact (h η hη).trans (le_abs_self C)⟩

theorem Dm.num (c : ℝ) : Dm I 0 fun _ _ => c := Dm.param (c := fun _ => c) (C := |c|) fun _ _ => le_rfl

theorem Dm.f : Dm I 0 fun _ f => f :=
  ⟨1, 1, zero_le_one, fun η _ f => by rw [pow_one, pow_zero, one_mul, mul_one]; linarith [abs_nonneg f]⟩

theorem Dm.wave {C : ℝ} (hC : 0 ≤ C) (h : ∀ η f, |F η f| ≤ C * Real.exp (-|f|)) : Dm I 1 F :=
  ⟨0, C, hC, fun η _ f => by rw [pow_zero, pow_one, mul_one]; exact h η f⟩

/-- 係数（多項式）を掛けても j は変わらない -/
theorem Dm.cmul (h : Dm I 0 F) (h' : Dm I j G) : Dm I j fun η f => F η f * G η f := by
  have := h.mul h'
  rwa [zero_add] at this

theorem Dm.sq (h : Dm I 0 F) : Dm I 0 fun η f => F η f ^ 2 := by simpa only [_root_.sq] using h.cmul h

theorem Dm.neg (h : Dm I j F) : Dm I j fun η f => -F η f := by
  obtain ⟨k, K, h0, h⟩ := h
  exact ⟨k, K, h0, fun η hη f => by rw [abs_neg]; exact h η hη f⟩

theorem Dm.sub (h : Dm I j F) (h' : Dm I j G) : Dm I j fun η f => F η f - G η f := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Dm.congr (h : Dm I j F) (e : ∀ η f, G η f = F η f) : Dm I j G := by
  obtain ⟨k, K, h0, h⟩ := h
  exact ⟨k, K, h0, fun η hη f => by rw [e]; exact h η hη f⟩

theorem Dm.V : Dm I 0 fun _ f => V f := (((Dm.num 1).sub Dm.f.sq).sq).congr fun _ _ => rfl
theorem Dm.V1 : Dm I 0 fun _ f => V1 f := (((Dm.num 4).cmul (Dm.f.cmul Dm.f.sq)).sub ((Dm.num 4).cmul Dm.f)).congr fun _ f => by unfold ModEnergy.V1; ring

/-- 補題（中）：(1 + |f|)^k e^{−2|f|} ≤ k!·e·e^{−|f|} -/
theorem poly_exp' (k : ℕ) (f : ℝ) : (1 + |f|) ^ k * Real.exp (-|f|) ^ 2 ≤ k.factorial * Real.exp 1 * Real.exp (-|f|) := by
  have h := Real.pow_div_factorial_le_exp (1 + |f|) (by positivity) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk, Real.exp_add] at h
  have e2 : Real.exp |f| * Real.exp (-|f|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.exp (-|f|)))
  calc _ ≤ Real.exp 1 * Real.exp |f| * k.factorial * Real.exp (-|f|) ^ 2 := h2
    _ = k.factorial * Real.exp 1 * Real.exp (-|f|) * (Real.exp |f| * Real.exp (-|f|)) := by ring
    _ = _ := by rw [e2, mul_one]

/-- 定理（中）：j = 2 なら一様に K′e^{−|f|} 以下 -/
theorem Dm.two (h : Dm I 2 F) : ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ I, ∀ f, |F η f| ≤ K * Real.exp (-|f|) := by
  obtain ⟨k, K, h0, h⟩ := h
  refine ⟨K * (k.factorial * Real.exp 1), by positivity, fun η hη f => (h η hη f).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (poly_exp' k f) h0

end CFT.ModEnergy
