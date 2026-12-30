/-
  II.5（10 の一つめ）：一般の点では、独立な両立条件はちょうど 2 本。

  左核の元 w₁, w₂（`w1`・`w2`）で、どの f, E でも w₁·Sys(x, f, E) = C₁(x, f)、w₂·Sys(x, f, E) = C₂(x, f)（`w1_val`・`w2_val`）。
  e_k B = 0 の解の直線の上で C₁, C₂ が一次従属なら終結式 `FF` は 0（`res6_dep`）。だから D ≠ 0、FF ≠ 0 の点では、C₁, C₂ は
  e_k B = 0 をみたす f の上の関数として一次独立（`C12_li`）。「高々 2 本」（`cond_rank`）と合わせて、ちょうど 2 本（`cond_rank_eq`）。
  実の点では、そういう点を含む ℝ⁷ の開集合 U で、λ が相異なる B = 0 の点の中で稠密なものがある（`ii5_exactly_two`。証明で使う U は D ≠ 0、FF ≠ 0、Δ ≠ 0 の点の全体）。
  「独立」は、e_k B = 0 をみたす f の上の関数としての一次独立の意味。C₁ = C₂ = 0 が解をもつという意味ではない（U では共通の解はない。`ii5_generic`）。
-/
import CFT.Cartan.SecondStageGeneric

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section Field

variable {K : Type*} [Field K]

/-- 計算（中）：C₁ は、E を入れた式で書いても同じ -/
theorem id1 {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) {R0 R2 g3 g4 g5 g6 T3 T4 T5 T6 a0 a1 a2 a3 c0 c1 c2 c3 R0' R2' T3' T4' T5' T6' : K}
    (h0 : R0' = R0 + (g3 * (-(p⁻¹^2*r^2)*a2) + g4 * (p⁻¹*q*a3) + g5 * (-(r⁻¹*p)*a0) + g6 * (q⁻¹*r*a1)))
    (h2 : R2' = R2 + (g3 * c0 + g4 * c1 + g5 * c2 + g6 * c3))
    (h3 : T3' = T3 + (a0 - -(p⁻¹^2*r^2)*c2)) (h4 : T4' = T4 + (a1 - p⁻¹*q*c3)) (h5 : T5' = T5 + (a2 - -(r⁻¹*p)*c0)) (h6 : T6' = T6 + (a3 - q⁻¹*r*c1)) :
    p * R0' - r * R2' + p*p⁻¹^2*r^2 * g3 * T5' - q * g4 * T6' + r⁻¹*p^2 * g5 * T3' - p*q⁻¹*r * g6 * T4'
      = p * R0 - r * R2 + p*p⁻¹^2*r^2 * g3 * T5 - q * g4 * T6 + r⁻¹*p^2 * g5 * T3 - p*q⁻¹*r * g6 * T4 := by
  have k := elim1 hp hq hr (R0 := R0 - R0') (R2 := R2 - R2') (T3 := T3 - T3') (T4 := T4 - T4') (T5 := T5 - T5') (T6 := T6 - T6')
    (g3 := g3) (g4 := g4) (g5 := g5) (g6 := g6) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
    (by rw [h0]; ring) (by rw [h2]; ring) (by rw [h3]; ring) (by rw [h4]; ring) (by rw [h5]; ring) (by rw [h6]; ring)
  linear_combination -k

theorem id2 {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) {R1 R2 g3 g4 g5 g6 T3 T4 T5 T6 b0 b1 b2 b3 c0 c1 c2 c3 R1' R2' T3' T4' T5' T6' : K}
    (h1 : R1' = R1 + (g3 * (p⁻¹*r*b3) + g4 * (p⁻¹^2*q^2*b2) + g5 * (-(q⁻¹*p)*b1) + g6 * (-(r⁻¹*q)*b0)))
    (h2 : R2' = R2 + (g3 * c0 + g4 * c1 + g5 * c2 + g6 * c3))
    (h3 : T3' = T3 + (b0 - p⁻¹*r*c3)) (h4 : T4' = T4 + (b1 - p⁻¹^2*q^2*c2)) (h5 : T5' = T5 + (b2 - -(q⁻¹*p)*c1)) (h6 : T6' = T6 + (b3 - -(r⁻¹*q)*c0)) :
    p * R1' + q * R2' - r * g3 * T6' - p⁻¹*q^2 * g4 * T5' + q⁻¹*p^2 * g5 * T4' + r⁻¹*q*p * g6 * T3'
      = p * R1 + q * R2 - r * g3 * T6 - p⁻¹*q^2 * g4 * T5 + q⁻¹*p^2 * g5 * T4 + r⁻¹*q*p * g6 * T3 := by
  have k := elim2 hp hq hr (R1 := R1 - R1') (R2 := R2 - R2') (T3 := T3 - T3') (T4 := T4 - T4') (T5 := T5 - T5') (T6 := T6 - T6')
    (g3 := g3) (g4 := g4) (g5 := g5) (g6 := g6) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3)
    (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring) (by rw [h4]; ring) (by rw [h5]; ring) (by rw [h6]; ring)
  linear_combination -k

/-- 左核の元 w₁、w₂（定義） -/
def w1 (x : Fin 7 → K) : Row → K
  | .inl 1 => (x 1 - x 2)⁻¹*(x 0 - x 1)^2 * gC x / (2 * (x 0 - x 1) ^ 5)
  | .inl 4 => -((x 0 - x 1)*(x 0 - x 2)⁻¹*(x 1 - x 2) * gD x) / (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2)
  | .inl 7 => (x 0 - x 1)*(x 0 - x 1)⁻¹^2*(x 1 - x 2)^2 * gA x / (x 1 - x 2)
  | .inl 10 => -((x 0 - x 2) * gB x) / ((x 0 - x 2) ^ 2 * (x 1 - x 2))
  | .inr (0, 0) => x 0 - x 1
  | .inr (2, 2) => -(x 1 - x 2)
  | _ => 0
def w2 (x : Fin 7 → K) : Row → K
  | .inl 2 => (x 1 - x 2)⁻¹*(x 0 - x 2)*(x 0 - x 1) * gD x / (2 * (x 0 - x 1) ^ 4)
  | .inl 5 => (x 0 - x 2)⁻¹*(x 0 - x 1)^2 * gC x / (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2)
  | .inl 8 => -((x 0 - x 1)⁻¹*(x 0 - x 2)^2 * gB x) / (x 0 - x 2)
  | .inl 11 => -((x 1 - x 2) * gA x) / ((x 0 - x 2) * (x 1 - x 2) ^ 2)
  | .inr (1, 1) => x 0 - x 1
  | .inr (2, 2) => x 0 - x 2
  | _ => 0

theorem dt_w1 (x : Fin 7 → K) (s : Row → K) : dt (w1 x) s = (x 0 - x 1) * s (.inr (0, 0)) - (x 1 - x 2) * s (.inr (2, 2))
    + (x 0 - x 1)*(x 0 - x 1)⁻¹^2*(x 1 - x 2)^2 * gA x / (x 1 - x 2) * s (.inl 7)
    + -((x 0 - x 2) * gB x) / ((x 0 - x 2) ^ 2 * (x 1 - x 2)) * s (.inl 10)
    + (x 1 - x 2)⁻¹*(x 0 - x 1)^2 * gC x / (2 * (x 0 - x 1) ^ 5) * s (.inl 1)
    + -((x 0 - x 1)*(x 0 - x 2)⁻¹*(x 1 - x 2) * gD x) / (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2) * s (.inl 4) := by
  unfold dt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, w1, zero_mul, add_zero, zero_add]
  ring

theorem dt_w2 (x : Fin 7 → K) (s : Row → K) : dt (w2 x) s = (x 0 - x 1) * s (.inr (1, 1)) + (x 0 - x 2) * s (.inr (2, 2))
    + -((x 1 - x 2) * gA x) / ((x 0 - x 2) * (x 1 - x 2) ^ 2) * s (.inl 11)
    + -((x 0 - x 1)⁻¹*(x 0 - x 2)^2 * gB x) / (x 0 - x 2) * s (.inl 8)
    + (x 0 - x 2)⁻¹*(x 0 - x 1)^2 * gC x / (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2) * s (.inl 5)
    + (x 1 - x 2)⁻¹*(x 0 - x 2)*(x 0 - x 1) * gD x / (2 * (x 0 - x 1) ^ 4) * s (.inl 2) := by
  unfold dt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [sum12, Fin.sum_univ_three, w2, zero_mul, add_zero, zero_add]
  ring

/-- 計算（中）：一次従属なら終結式は 0 -/
theorem res6_dep {s t a b c a' b' c' : K} (h1 : s * a + t * a' = 0) (h2 : s * b + t * b' = 0) (h3 : s * c + t * c' = 0) (h : res6 a b c a' b' c' ≠ 0) :
    s = 0 ∧ t = 0 := by
  constructor
  · refine (mul_eq_zero.1 (show s * res6 a b c a' b' c' = 0 from ?_)).resolve_right h
    have v : s * (a * c' - a' * c) = 0 := by linear_combination c' * h1 - a' * h3
    have u : s * (a * b' - a' * b) = 0 := by linear_combination b' * h1 - a' * h2
    unfold res6
    linear_combination (a * c' - a' * c) * v - (b * c' - b' * c) * u
  · refine (mul_eq_zero.1 (show t * res6 a b c a' b' c' = 0 from ?_)).resolve_right h
    have v : t * (a * c' - a' * c) = 0 := by linear_combination a * h3 - c * h1
    have u : t * (a * b' - a' * b) = 0 := by linear_combination a * h2 - b * h1
    unfold res6
    linear_combination (a * c' - a' * c) * v - (b * c' - b' * c) * u

/-- Cramer の公式 -/
theorem cramer3 (a b c w : Fin 3 → K) {i : K} (h : i * dt3 a b c = 1) (k : Fin 3) :
    i * dt3 w b c * a k + i * dt3 a w c * b k + i * dt3 a b w * c k = w k := by
  unfold dt3 at h ⊢
  fin_cases k
  · show i * _ * a 0 + i * _ * b 0 + i * _ * c 0 = w 0
    linear_combination w 0 * h
  · show i * _ * a 1 + i * _ * b 1 + i * _ * c 1 = w 1
    linear_combination w 1 * h
  · show i * _ * a 2 + i * _ * b 2 + i * _ * c 2 = w 2
    linear_combination w 2 * h

/-- e_k B = 0 の解の直線（f₃ = s、定義） -/
def fl (x : Fin 7 → K) (s : K) : Fin 4 → K :=
  ![(Dd (pt x 0))⁻¹ * dt3 (wv (pt x 0) s) (M1 (pt x 0)) (M2 (pt x 0)), (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (wv (pt x 0) s) (M2 (pt x 0)),
    (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (M1 (pt x 0)) (wv (pt x 0) s), s]

theorem fl_pt (x : Fin 7 → K) (s : K) : pt x (fl x s) = gs (pt x 0) (Dd (pt x 0))⁻¹ s := rfl

theorem fl_L {x : Fin 7 → K} (hD : Dd (pt x 0) ≠ 0) (s : K) (k : Fin 3) : Lw (pt x (fl x s)) k = 0 := by
  have h : (Dd (pt x 0))⁻¹ * dt3 (wv (pt x 0) s) (M1 (pt x 0)) (M2 (pt x 0)) * M0 (pt x 0) k
      + (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (wv (pt x 0) s) (M2 (pt x 0)) * M1 (pt x 0) k
      + (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (M1 (pt x 0)) (wv (pt x 0) s) * M2 (pt x 0) k = wv (pt x 0) s k :=
    cramer3 (M0 (pt x 0)) (M1 (pt x 0)) (M2 (pt x 0)) (wv (pt x 0) s) (inv_mul_cancel₀ hD) k
  have e : wv (pt x 0) s k = -(Lm (pt x 0) k + s * M3 (pt x 0) k) := rfl
  refine (Lw_lin (pt x 0) (fl x s 0) (fl x s 1) (fl x s 2) (fl x s 3) k).trans ?_
  show Lm (pt x 0) k + (Dd (pt x 0))⁻¹ * dt3 (wv (pt x 0) s) (M1 (pt x 0)) (M2 (pt x 0)) * M0 (pt x 0) k
    + (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (wv (pt x 0) s) (M2 (pt x 0)) * M1 (pt x 0) k
    + (Dd (pt x 0))⁻¹ * dt3 (M0 (pt x 0)) (M1 (pt x 0)) (wv (pt x 0) s) * M2 (pt x 0) k + s * M3 (pt x 0) k = 0
  linear_combination h + e

variable [CharZero K] [Algebra ℚ K]

/-- 定理（重）：どの f, E でも w₁·Sys = C₁ -/
theorem w1_val {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) : dt (w1 x) (Sys x f E) = Cc1 (pt x f) := by
  obtain ⟨hp, hq, hr⟩ := hx
  have two : (2 : K) ≠ 0 := two_ne_zero
  have n1 : Sys x f E (.inl 1) = _ := T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n4 : Sys x f E (.inl 4) = _ := T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n7 : Sys x f E (.inl 7) = _ := T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n10 : Sys x f E (.inl 10) = _ := T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have c : dt (w1 x) (Sys x f E) = (x 0 - x 1) * Rw (pt x f) E 0 0 - (x 1 - x 2) * Rw (pt x f) E 2 2
      + (x 0 - x 1)*(x 0 - x 1)⁻¹^2*(x 1 - x 2)^2 * gA x * Tw (pt x f) E 0 2 5 - (x 0 - x 2) * gB x * Tw (pt x f) E 0 2 6
      + (x 1 - x 2)⁻¹*(x 0 - x 1)^2 * gC x * Tw (pt x f) E 0 2 3 - (x 0 - x 1)*(x 0 - x 2)⁻¹*(x 1 - x 2) * gD x * Tw (pt x f) E 0 2 4 := by
    rw [dt_w1, n1, n4, n7, n10, dcan hr, dcan (mul_ne_zero (pow_ne_zero 2 hq) hr), dcan (mul_ne_zero two (pow_ne_zero 5 hp)),
      dcan (mul_ne_zero (mul_ne_zero two (pow_ne_zero 4 hp)) (pow_ne_zero 2 hr))]
    show (x 0 - x 1) * Rw (pt x f) E 0 0 - (x 1 - x 2) * Rw (pt x f) E 2 2 + _ * Tw (pt x f) E 0 2 5 + _ * Tw (pt x f) E 0 2 6 + _ * Tw (pt x f) E 0 2 3
      + _ * Tw (pt x f) E 0 2 4 = _
    ring
  rw [c, ← GB3 x f, ← GB4 x f, ← GB5 x f, ← GB6 x f]
  have R0 := Rw_e (pt x f) E 0 0
  have R2 := Rw_e (pt x f) E 2 2
  have t3 := Tw_02 (pt x f) E 3
  have t4 := Tw_02 (pt x f) E 4
  have t5 := Tw_02 (pt x f) E 5
  have t6 := Tw_02 (pt x f) E 6
  simp only [De, mul_zero, zero_add] at R0 R2 t3 t4 t5 t6
  exact id1 hp hq hr R0 R2 t3 t4 t5 t6

/-- 定理（重）：どの f, E でも w₂·Sys = C₂ -/
theorem w2_val {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) : dt (w2 x) (Sys x f E) = Cc2 (pt x f) := by
  obtain ⟨hp, hq, hr⟩ := hx
  have two : (2 : K) ≠ 0 := two_ne_zero
  have n2 : Sys x f E (.inl 2) = _ := T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n5 : Sys x f E (.inl 5) = _ := T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n8 : Sys x f E (.inl 8) = _ := T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have n11 : Sys x f E (.inl 11) = _ := T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have c : dt (w2 x) (Sys x f E) = (x 0 - x 1) * Rw (pt x f) E 1 1 + (x 0 - x 2) * Rw (pt x f) E 2 2
      - (x 1 - x 2) * gA x * Tw (pt x f) E 1 2 6 - (x 0 - x 1)⁻¹*(x 0 - x 2)^2 * gB x * Tw (pt x f) E 1 2 5
      + (x 0 - x 2)⁻¹*(x 0 - x 1)^2 * gC x * Tw (pt x f) E 1 2 4 + (x 1 - x 2)⁻¹*(x 0 - x 2)*(x 0 - x 1) * gD x * Tw (pt x f) E 1 2 3 := by
    rw [dt_w2, n2, n5, n8, n11, dcan (mul_ne_zero hq (pow_ne_zero 2 hr)), dcan hq,
      dcan (mul_ne_zero (mul_ne_zero two (pow_ne_zero 5 hp)) (pow_ne_zero 2 hr)), dcan (mul_ne_zero two (pow_ne_zero 4 hp))]
    show (x 0 - x 1) * Rw (pt x f) E 1 1 + (x 0 - x 2) * Rw (pt x f) E 2 2 + _ * Tw (pt x f) E 1 2 6 + _ * Tw (pt x f) E 1 2 5 + _ * Tw (pt x f) E 1 2 4
      + _ * Tw (pt x f) E 1 2 3 = _
    ring
  rw [c, ← GB3 x f, ← GB4 x f, ← GB5 x f, ← GB6 x f]
  have R1 := Rw_e (pt x f) E 1 1
  have R2 := Rw_e (pt x f) E 2 2
  have t3 := Tw_12 (pt x f) E 3
  have t4 := Tw_12 (pt x f) E 4
  have t5 := Tw_12 (pt x f) E 5
  have t6 := Tw_12 (pt x f) E 6
  simp only [De, mul_zero, zero_add] at R1 R2 t3 t4 t5 t6
  exact id2 hp hq hr R1 R2 t3 t4 t5 t6

/-- E によらない一次結合は左核の元 -/
theorem mem_LK_of {x : Fin 7 → K} (hx : Dist x) {w : Row → K} {c : K} (h : ∀ E, dt w (Sys x 0 E) = c) : w ∈ LK x := by
  refine mem_LK.mpr fun j => ?_
  have a : dt w (Sys x 0 (fun k i => if (k, i) = j then 1 else 0)) = dt w (AE x (fun k i => if (k, i) = j then 1 else 0)) + dt w (Sys x 0 0) := by
    rw [← dt_add]
    exact congrArg _ (funext fun ρ => Sys_affine hx 0 _ ρ)
  rw [h, h] at a
  exact self_eq_add_left.mp a

theorem w1_mem {x : Fin 7 → K} (hx : Dist x) : w1 x ∈ LK x := mem_LK_of hx (w1_val hx 0)
theorem w2_mem {x : Fin 7 → K} (hx : Dist x) : w2 x ∈ LK x := mem_LK_of hx (w2_val hx 0)

/-- 種類：定理（重）。D ≠ 0、FF ≠ 0 の点では、C₁, C₂ は e_k B = 0 をみたす f の上の関数として一次独立 -/
theorem C12_li {x : Fin 7 → K} (hx : Dist x) (hD : Dd (pt x 0) ≠ 0) (hF : FF (pt x 0) (Dd (pt x 0))⁻¹ ≠ 0) :
    LinearIndependent K ![cond x ⟨w1 x, w1_mem hx⟩, cond x ⟨w2 x, w2_mem hx⟩] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e : ∀ u, s * Cc1 (gs (pt x 0) (Dd (pt x 0))⁻¹ u) + t * Cc2 (gs (pt x 0) (Dd (pt x 0))⁻¹ u) = 0 := fun u => by
    have k : s * dt (w1 x) (Sys x (fl x u) 0) + t * dt (w2 x) (Sys x (fl x u) 0) = 0 := congrFun h ⟨fl x u, fl_L hD u⟩
    rw [w1_val hx, w2_val hx, fl_pt] at k
    exact k
  have e0 := e 0
  have e1 := e 1
  have e2 := e (-1)
  exact res6_dep (by linear_combination 2 * e0) (by linear_combination e1 - e2) (by linear_combination e1 + e2 - 2 * e0) hF

/-- 種類：定理（重）。B = 0、階数 12、D ≠ 0、FF ≠ 0 の点では、独立な両立条件はちょうど 2 本 -/
theorem cond_rank_eq {x : Fin 7 → K} (hx : Dist x) (hB : BjX x = 0) (h12 : Dlt x ≠ 0) (hD : Dd (pt x 0) ≠ 0) (hF : FF (pt x 0) (Dd (pt x 0))⁻¹ ≠ 0) :
    Module.finrank K (LinearMap.range (cond x)) = 2 := by
  refine le_antisymm (cond_rank hx hB h12) ?_
  have m : ∀ i, (![cond x ⟨w1 x, w1_mem hx⟩, cond x ⟨w2 x, w2_mem hx⟩] : Fin 2 → _) i ∈ LinearMap.range (cond x) := fun i => by
    fin_cases i
    · exact LinearMap.mem_range_self _ _
    · exact LinearMap.mem_range_self _ _
  have c := (li_sub (C12_li hx hD hF) m).fintype_card_le_finrank
  rwa [Fintype.card_fin] at c

end Field

/-- 種類：定理（重・主、II.5）。ℝ⁷ の開集合 U で、λ が相異なる B = 0 の実の点の中で稠密なものがあって、U の B = 0 の点では、係数行列の階数は 12、
    独立な両立条件はちょうど 2 本で、具体的な C₁, C₂（左核の元 w₁, w₂）が一次独立 -/
theorem ii5_exactly_two : ∃ U : Set (Fin 7 → ℝ), IsOpen U ∧
    (∀ x : Fin 7 → ℝ, Dist x → BjX x = 0 → x ∈ closure (U ∩ {y | Dist y ∧ BjX y = 0})) ∧
    ∀ x ∈ U, BjX x = 0 → (Amat x).rank = 12 ∧ Module.finrank ℝ (LinearMap.range (cond x)) = 2 ∧
      ∃ h1 : w1 x ∈ LK x, ∃ h2 : w2 x ∈ LK x, LinearIndependent ℝ ![cond x ⟨w1 x, h1⟩, cond x ⟨w2 x, h2⟩] := by
  refine ⟨GenU ∩ {y | Dlt y ≠ 0}, GenU_open.inter gen_open, fun x hx hB => ?_, fun x hx hB => ?_⟩
  · refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨o, os, oo, xo⟩ := mem_nhds_iff.1 hs
    obtain ⟨y, yo, yG, yS⟩ := mem_closure_iff.1 (bad_dense hx hB) o oo xo
    obtain ⟨z, ⟨zo, zG⟩, z1, z2, z3⟩ := mem_closure_iff.1 (gen_dense yS.1 yS.2) (o ∩ GenU) (oo.inter GenU_open) ⟨yo, yG⟩
    exact ⟨z, os zo, ⟨zG, z3⟩, z1, z2⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
    exact ⟨(rank_iff h1).mpr h4, cond_rank_eq h1 hB h4 h2 h3, w1_mem h1, w2_mem h1, C12_li h1 h2 h3⟩

/-! ### 仮定をみたす例（有理点 x*） -/

theorem xstar_D : Dlt xstar ≠ 0 := (rank_iff xstar_spec.1).mp xstar_spec.2.2

theorem cond_rank_eq_nonempty : hyp% cond_rank_eq :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, xstar, xstar_spec.1, xstar_spec.2.1, xstar_D, eliminant_star.1, eliminant_star.2, trivial⟩

theorem C12_li_nonempty : hyp% C12_li :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, xstar, xstar_spec.1, eliminant_star.1, eliminant_star.2, trivial⟩

end CFT.Cartan.Jet

