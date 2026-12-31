/-
  XV.13 の部品（C）：W = 0 に止めた拘束の、0 でない厳密な解（首の状態）。

  `ShiftRep` の表現で、状態を「汎関数 G に数を対応させる線形な写像」とみる。配位が一定（φ₊ = p、φ₋ = X₀ − p、
  つまり X′ = 0、P_ρ = 0）で V(X₀) = 0 なら、そこでの値をとる写像 G ↦ G(φ₊, φ₋) は、すべての汎関数 G について
    (T₊[ξ] + U[ξ])G ↦ 0、 (T₋[ξ] − U[ξ])G ↦ 0
  をみたす（`neck_solves`）。0 ではない（E ↦ E(φ) ≠ 0）。U は近似していない。
  W = 0 の古典のポテンシャルが 0 になるのは X = ℓ²/2、つまり首 r = ℓ のときだけ（`potential_zero`、G = 1）。
  逆に、V(X₀) ≠ 0 の一定の配位は解を与えない（`only_neck`）。
  実際のポテンシャル（W = 0）を入れた形は `neck_headline`。
  範囲：W = 0 に止め、T± に μ の項を入れない理論での解。W を動かした理論（`ShiftMatter`）の解ではない。
  解は一つではない（p は決まらない）。`only_neck` は一定の配位の中だけの主張で、ほかの型の解を排除しない。
  この状態は規格化できる関数ではなく、δ 関数の型の状態。内積は定めていない。
-/
import CFT.Quantum.ShiftRep
import CFT.Quantum.FreeFieldForm

namespace CFT.ShiftRep

open Filter Topology MeasureTheory Set

/-- 一定の配位（定義） -/
def cst (p X₀ : ℂ) : Cf := (fun _ => p, fun _ => X₀ - p)

theorem tp_cst {ξ ξ1 ξ2 ξ3 : ℝ → ℂ} (h : Tst ξ ξ1 ξ2 ξ3) (s p : ℂ) (b : ℝ → ℂ) (G : Cf → ℂ) : Tp s ξ ξ2 G (fun _ => p, b) = 0 := by
  have e : (∫ x in (0 : ℝ)..1, ξ2 x * p) = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.d1 x) ((ctn h.d2).intervalIntegrable _ _),
      h.a1, h.b1, sub_zero, zero_mul]
  unfold Tp
  simp only [deriv_const', mul_zero, add_zero]
  rw [e]
  simp

theorem u_cst (κ : ℂ) {V : ℂ → ℂ} {X₀ : ℂ} (hV : V X₀ = 0) (η : ℝ → ℂ) (G : Cf → ℂ) (p : ℂ) : U κ V η G (cst p X₀) = 0 := by
  unfold U cst
  simp [hV]

/-- XV.13 の部品：V(X₀) = 0 なら、一定の配位での値をとる写像は、すべての拘束をみたす 0 でない状態 -/
theorem neck_solves (κ s : ℂ) {V : ℂ → ℂ} {X₀ : ℂ} (hV : V X₀ = 0) (p : ℂ) :
    (∀ (G : Cf → ℂ) (ξ ξ1 ξ2 ξ3 : ℝ → ℂ), Tst ξ ξ1 ξ2 ξ3 →
      Tp s ξ ξ2 G (cst p X₀) + U κ V ξ G (cst p X₀) = 0 ∧ Tm (-s) ξ ξ2 G (cst p X₀) - U κ V ξ G (cst p X₀) = 0) ∧
    ∀ f g : ℝ → ℂ, E f g (cst p X₀) ≠ 0 := by
  refine ⟨fun G ξ ξ1 ξ2 ξ3 h => ⟨?_, ?_⟩, fun f g => ?_⟩
  · rw [u_cst κ hV]
    unfold cst
    rw [tp_cst h, add_zero]
  · rw [u_cst κ hV]
    show Tp (-s) ξ ξ2 (fun ψ => G ψ.swap) (fun _ => X₀ - p, fun _ => p) - 0 = 0
    rw [tp_cst h, sub_zero]
  · unfold E
    exact Complex.exp_ne_zero _

/-- 逆に、すべての拘束をみたす一定の配位では V(X₀) = 0 -/
theorem only_neck (κ s : ℂ) {V : ℂ → ℂ} {X₀ : ℂ} (p : ℂ)
    (h : ∀ (G : Cf → ℂ) (ξ ξ1 ξ2 ξ3 : ℝ → ℂ), Tst ξ ξ1 ξ2 ξ3 → Tp s ξ ξ2 G (cst p X₀) + U κ V ξ G (cst p X₀) = 0) : V X₀ = 0 := by
  have T : Tst (fun x : ℝ => (x : ℂ) ^ 2 * (1 - x) ^ 2) (fun x => 2 * (x : ℂ) - 6 * x ^ 2 + 4 * x ^ 3) (fun x => 2 - 12 * (x : ℂ) + 12 * x ^ 2)
      (fun x => -12 + 24 * (x : ℂ)) := by
    have i : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x => by simpa using (hasDerivAt_id x).ofReal_comp
    have q : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * x) x := fun x => by
      have := (i x).mul (i x)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · show (y : ℂ) ^ 2 = y * y
        ring
      · ring
    have c : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) ^ 3) (3 * (x : ℂ) ^ 2) x := fun x => by
      have := (q x).mul (i x)
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · show (y : ℂ) ^ 3 = y ^ 2 * y
        ring
      · ring
    have o : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) ^ 2) (-2 * (1 - (x : ℂ))) x := fun x => by
      have k := (i x).const_sub 1
      have := k.mul k
      refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · show (1 - (y : ℂ)) ^ 2 = (1 - y) * (1 - y)
        ring
      · ring
    constructor
    · intro x
      refine ((q x).mul (o x)).congr_deriv ?_
      ring
    · intro x
      refine ((((i x).const_mul 2).sub ((q x).const_mul 6)).add ((c x).const_mul 4)).congr_deriv ?_
      ring
    · intro x
      refine ((((i x).const_mul 12).const_sub 2).add ((q x).const_mul 12)).congr_deriv ?_
      ring
    · fun_prop
    all_goals norm_num
  have k := h (fun _ => 1) _ _ _ _ T
  have t : Tp s (fun x : ℝ => (x : ℂ) ^ 2 * (1 - x) ^ 2) (fun x => 2 - 12 * (x : ℂ) + 12 * x ^ 2) (fun _ => 1) (cst p X₀) = 0 := tp_cst T s p _ _
  rw [t, zero_add] at k
  have e : U κ V (fun x : ℝ => (x : ℂ) ^ 2 * (1 - x) ^ 2) (fun _ => 1) (cst p X₀) = V X₀ * (1 / 30 : ℂ) := by
    unfold U cst
    have I : (∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ 2) = 1 / 30 := by
      have : (fun x : ℝ => x ^ 2 * (1 - x) ^ 2) = fun x => x ^ 2 - 2 * x ^ 3 + x ^ 4 := funext fun x => by ring
      rw [this, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
      norm_num
    have J : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ 2 * (1 - x) ^ 2) = 1 / 30 := by
      have : (fun x : ℝ => (x : ℂ) ^ 2 * (1 - x) ^ 2) = fun x : ℝ => ((x ^ 2 * (1 - x) ^ 2 : ℝ) : ℂ) := funext fun x => by push_cast; ring
      rw [this, intervalIntegral.integral_ofReal, I]
      push_cast
      ring
    rw [← J, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show (x : ℂ) ^ 2 * (1 - x) ^ 2 * V (p + (X₀ - p)) * 1 = _
    rw [show p + (X₀ - p) = X₀ by ring]
    ring
  rw [e] at k
  rcases mul_eq_zero.mp k with h1 | h1
  · exact h1
  · norm_num at h1

/-- W = 0 の古典のポテンシャルが 0 になるのは、首 X = ℓ²/2（r = ℓ）のときだけ -/
theorem potential_zero {l X : ℝ} (hX : 0 < X) (ρ : ℝ) : FreeField.Upot l ρ X 0 = 0 ↔ X = l ^ 2 / 2 := by
  have h1 : Real.exp (2 * ρ) / √(2 * X) ≠ 0 := by positivity
  unfold FreeField.Upot
  rw [mul_eq_zero, or_iff_right h1]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    have hl : l ^ 2 ≠ 0 := by
      intro h0
      rw [h, h0] at hX
      norm_num at hX
    rw [h]
    field_simp
    ring

/-- W = 0 での V（X の関数、定義。q は定数の因子） -/
noncomputable def V0 (l : ℝ) (q X : ℂ) : ℂ := q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (-(1 / 2) + l ^ 2 / (4 * X))

/-- `V0` は、実の X > 0 で古典のポテンシャル（の q 倍）を e^{2ρ} で割ったもの -/
theorem V0_real (l : ℝ) (q : ℂ) {X : ℝ} (hX : 0 < X) (ρ : ℝ) : Complex.exp (2 * ρ) * V0 l q X = q * (FreeField.Upot l ρ X 0 : ℝ) := by
  have h2 : (0 : ℝ) < 2 * X := by positivity
  have r : Complex.exp (-(1 / 2) * Complex.log (2 * (X : ℂ))) = ((√(2 * X))⁻¹ : ℝ) := by
    rw [show (2 * (X : ℂ)) = ((2 * X : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2.le,
      show (-(1 / 2) * ((Real.log (2 * X) : ℝ) : ℂ)) = ((-(1 / 2) * Real.log (2 * X) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2.le, Real.rpow_def_of_pos h2]
    congr 1
    ring
  unfold V0 FreeField.Upot
  rw [r]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- XV.13 の部品：首 r = ℓ（X = ℓ²/2）は、W = 0 の拘束を U の近似なしで全部みたす 0 でない状態を与える -/
theorem neck_headline {l : ℝ} (hl : l ≠ 0) (κ s q p : ℂ) :
    (∀ (G : Cf → ℂ) (ξ ξ1 ξ2 ξ3 : ℝ → ℂ), Tst ξ ξ1 ξ2 ξ3 →
      Tp s ξ ξ2 G (cst p (l ^ 2 / 2)) + U κ (V0 l q) ξ G (cst p (l ^ 2 / 2)) = 0 ∧
        Tm (-s) ξ ξ2 G (cst p (l ^ 2 / 2)) - U κ (V0 l q) ξ G (cst p (l ^ 2 / 2)) = 0) ∧
    ∀ f g : ℝ → ℂ, E f g (cst p (l ^ 2 / 2)) ≠ 0 := by
  refine neck_solves κ s ?_ p
  have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  unfold V0
  rw [show (-(1 / 2) + (l : ℂ) ^ 2 / (4 * (l ^ 2 / 2))) = 0 by field_simp; ring, mul_zero]

end CFT.ShiftRep
