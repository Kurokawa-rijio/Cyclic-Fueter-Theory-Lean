import CFT.Quantum.CasimirAbel

/-!
# 帽子の上のモードの断熱展開（V.7 の部品）

共形結合のスカラー場のモード χ″ + ω²χ = 0（ω² = n² + m²a²）を χ = (2W)^(-1/2) exp(−i∫W) と置く。
W = ω + ε²w₂ + ε⁴w₄（ε は時間微分の回数を数える）が方程式を ε⁶ の誤差でみたすように w₂、w₄ が決まり、
モードのエネルギー ½(|χ′|² + ω²|χ|²) は ω/2 + ε²E₂ + ε⁴E₄ + O(ε⁶) になる。
文字：a₁, a₂, … は a の微分、b = m²、u = 1/ω。
-/

open Real

namespace CFT.AdiabaticMode

/-! ### 1. モードの振幅と W の方程式 -/

/-- 補題（中）：振幅 A = (2W)^(-1/2) の微分 -/
theorem amp_d1 {W W1 : ℝ → ℝ} {t : ℝ} (h : HasDerivAt W (W1 t) t) (h0 : 0 < W t) :
    HasDerivAt (fun s => (√(2 * W s))⁻¹) (-((√(2 * W t))⁻¹ * W1 t / (2 * W t))) t := by
  have hs : 0 < √(2 * W t) := Real.sqrt_pos.mpr (by linarith)
  have hq : √(2 * W t) ^ 2 = 2 * W t := Real.sq_sqrt (by linarith)
  refine (((h.const_mul 2).sqrt (by positivity)).inv hs.ne').congr_deriv ?_
  rw [hq]
  field_simp
  ring

/-- 定理（中）：χ = A e^(−iθ)（θ′ = W）が χ″ + ω²χ = 0 をみたすことは A″ + (ω² − W²)A = 0 と同じで
    （虚部の式 2A′W + AW′ = 0 は A の形から自動でみたされる）、これは
    4W⁴ − 4ω²W² + 2WW″ − 3W′² = 0 と同値。エネルギー ½(A′² + W²A² + ω²A²) は (4W⁴ + W′² + 4ω²W²)/(16W³) -/
theorem mode_iff {W W1 : ℝ → ℝ} {W2 ω t : ℝ} (h : ∀ s, HasDerivAt W (W1 s) s) (h1 : HasDerivAt W1 W2 t)
    (h0 : ∀ s, 0 < W s) :
    ∃ A1 : ℝ → ℝ, ∃ A2 : ℝ, (∀ s, HasDerivAt (fun s => (√(2 * W s))⁻¹) (A1 s) s) ∧ HasDerivAt A1 A2 t ∧
      2 * A1 t * W t + (√(2 * W t))⁻¹ * W1 t = 0 ∧
      (A2 + (ω ^ 2 - W t ^ 2) * (√(2 * W t))⁻¹ = 0
        ↔ 4 * W t ^ 4 - 4 * ω ^ 2 * W t ^ 2 + (2 * W t * W2 - 3 * W1 t ^ 2) = 0) ∧
      16 * W t ^ 3 * (1 / 2 * (A1 t ^ 2 + W t ^ 2 * ((√(2 * W t))⁻¹) ^ 2 + ω ^ 2 * ((√(2 * W t))⁻¹) ^ 2))
        = 4 * W t ^ 4 + W1 t ^ 2 + 4 * ω ^ 2 * W t ^ 2 := by
  have hW := h0 t
  have hs : 0 < √(2 * W t) := Real.sqrt_pos.mpr (by linarith)
  have hq : √(2 * W t) ^ 2 = 2 * W t := Real.sq_sqrt (by linarith)
  have hi : ((√(2 * W t))⁻¹) ^ 2 = (2 * W t)⁻¹ := by rw [inv_pow, hq]
  have hA : 0 < (√(2 * W t))⁻¹ := inv_pos.mpr hs
  refine ⟨fun s => -((√(2 * W s))⁻¹ * W1 s / (2 * W s)), _, fun s => amp_d1 (h s) (h0 s),
    (((amp_d1 (h t) hW).mul h1).div ((h t).const_mul 2) (by positivity)).neg, ?_, ?_, ?_⟩
  · beta_reduce
    generalize (√(2 * W t))⁻¹ = A
    field_simp <;> ring
  · beta_reduce
    generalize (√(2 * W t))⁻¹ = A at hA
    have e : -(((-(A * W1 t / (2 * W t)) * W1 t + A * W2) * (2 * W t) - A * W1 t * (2 * W1 t)) / (2 * W t) ^ 2)
        + (ω ^ 2 - W t ^ 2) * A
        = -(A / (4 * W t ^ 2)) * (4 * W t ^ 4 - 4 * ω ^ 2 * W t ^ 2 + (2 * W t * W2 - 3 * W1 t ^ 2)) := by
      field_simp <;> ring
    rw [e, mul_eq_zero]
    refine ⟨fun k => k.resolve_left ?_, Or.inr⟩
    have : 0 < A / (4 * W t ^ 2) := by positivity
    linarith
  · beta_reduce
    rw [neg_sq, div_pow, mul_pow, hi]
    field_simp <;> ring

/-! ### 2. 展開の係数 -/

/-- ω′（定義） -/
def o1 (a a1 b u : ℝ) : ℝ := a*a1*b*u
/-- ω″（定義） -/
def o2 (a a1 a2 b u : ℝ) : ℝ := -a^2*a1^2*b^2*u^3 + u*(a*a2*b + a1^2*b)
/-- w₂（定義） -/
noncomputable def w2 (a a1 a2 b u : ℝ) : ℝ := 5*a^2*a1^2*b^2*u^5/8 + u^3*(-a*a2*b/4 - a1^2*b/4)
/-- w₂′（定義） -/
noncomputable def w21 (a a1 a2 a3 b u : ℝ) : ℝ := -25*a^3*a1^3*b^3*u^7/8 + u^5*(2*a^2*a1*a2*b^2 + 2*a*a1^3*b^2) + u^3*(-a*a3*b/4 - 3*a1*a2*b/4)
/-- w₂″（定義） -/
noncomputable def w22 (a a1 a2 a3 a4 b u : ℝ) : ℝ := 175*a^4*a1^4*b^4*u^9/8 + u^7*(-155*a^3*a1^2*a2*b^3/8 - 155*a^2*a1^4*b^3/8) + u^5*(11*a^2*a1*a3*b^2/4 + 2*a^2*a2^2*b^2 + 49*a*a1^2*a2*b^2/4 + 2*a1^4*b^2) + u^3*(-a*a4*b/4 - a1*a3*b - 3*a2^2*b/4)
/-- w₄（定義） -/
noncomputable def w4 (a a1 a2 a3 a4 b u : ℝ) : ℝ := -1105*a^4*a1^4*b^4*u^11/128 + u^9*(221*a^3*a1^2*a2*b^3/32 + 221*a^2*a1^4*b^3/32) + u^7*(-7*a^2*a1*a3*b^2/8 - 19*a^2*a2^2*b^2/32 - 61*a*a1^2*a2*b^2/16 - 19*a1^4*b^2/32) + u^5*(a*a4*b/16 + a1*a3*b/4 + 3*a2^2*b/16)
/-- 2 次のエネルギー E₂（定義） -/
noncomputable def E2 (a a1 b u : ℝ) : ℝ := a^2*a1^2*b^2*u^5/16
/-- 4 次のエネルギー E₄（定義） -/
noncomputable def E4 (a a1 a2 a3 b u : ℝ) : ℝ := -105*a^4*a1^4*b^4*u^11/256 + u^9*(7*a^3*a1^2*a2*b^3/32 + 7*a^2*a1^4*b^3/32) + u^7*(-a^2*a1*a3*b^2/32 + a^2*a2^2*b^2/64 - a*a1^2*a2*b^2/16 + a1^4*b^2/64)

/-- 定理（中）：ω = √(x² + b a²) の微分は o1、o2 で、u = 1/ω の微分は −u²ω′ -/
theorem omega_deriv {a a1 : ℝ → ℝ} {a2 b x t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : HasDerivAt a1 a2 t)
    (h0 : ∀ s, 0 < x ^ 2 + b * a s ^ 2) :
    (∀ s, HasDerivAt (fun s => √(x ^ 2 + b * a s ^ 2)) (o1 (a s) (a1 s) b (√(x ^ 2 + b * a s ^ 2))⁻¹) s) ∧
    (∀ s, HasDerivAt (fun s => (√(x ^ 2 + b * a s ^ 2))⁻¹) (-(b * a s * a1 s * (√(x ^ 2 + b * a s ^ 2))⁻¹ ^ 3)) s) ∧
    HasDerivAt (fun s => o1 (a s) (a1 s) b (√(x ^ 2 + b * a s ^ 2))⁻¹) (o2 (a t) (a1 t) a2 b (√(x ^ 2 + b * a t ^ 2))⁻¹) t := by
  have k1 : ∀ s, HasDerivAt (fun s => √(x ^ 2 + b * a s ^ 2)) (o1 (a s) (a1 s) b (√(x ^ 2 + b * a s ^ 2))⁻¹) s := fun s => by
    have hs : 0 < √(x ^ 2 + b * a s ^ 2) := Real.sqrt_pos.mpr (h0 s)
    refine ((((h s).pow 2).const_mul b).const_add (x ^ 2) |>.sqrt (h0 s).ne').congr_deriv ?_
    unfold o1
    field_simp
    ring
  have k2 : ∀ s, HasDerivAt (fun s => (√(x ^ 2 + b * a s ^ 2))⁻¹) (-(b * a s * a1 s * (√(x ^ 2 + b * a s ^ 2))⁻¹ ^ 3)) s :=
    fun s => by
    have hs : 0 < √(x ^ 2 + b * a s ^ 2) := Real.sqrt_pos.mpr (h0 s)
    refine ((k1 s).inv hs.ne').congr_deriv ?_
    unfold o1
    field_simp
    ring
  refine ⟨k1, k2, ?_⟩
  unfold o1 o2
  refine ((((h t).mul h1).mul_const b).mul (k2 t)).congr_deriv ?_
  ring

/-- 定理（中）：w₂ の微分は w₂′、w₂″ -/
theorem w2_deriv {a a1 a2 a3 u : ℝ → ℝ} {a4 b t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s)
    (h2 : ∀ s, HasDerivAt a2 (a3 s) s) (h3 : HasDerivAt a3 a4 t)
    (hu : ∀ s, HasDerivAt u (-(b * a s * a1 s * u s ^ 3)) s) :
    (∀ s, HasDerivAt (fun s => w2 (a s) (a1 s) (a2 s) b (u s)) (w21 (a s) (a1 s) (a2 s) (a3 s) b (u s)) s) ∧
    HasDerivAt (fun s => w21 (a s) (a1 s) (a2 s) (a3 s) b (u s)) (w22 (a t) (a1 t) (a2 t) (a3 t) a4 b (u t)) t := by
  constructor
  · intro s
    have e : (fun s => w2 (a s) (a1 s) (a2 s) b (u s)) = fun s =>
        5 / 8 * b ^ 2 * (a s ^ 2 * a1 s ^ 2 * u s ^ 5) - b / 4 * ((a s * a2 s + a1 s ^ 2) * u s ^ 3) := by
      funext s; unfold w2; ring
    rw [e]
    refine (((((h s).pow 2).mul ((h1 s).pow 2)).mul ((hu s).pow 5)).const_mul (5 / 8 * b ^ 2)
      |>.sub ((((h s).mul (h2 s)).add ((h1 s).pow 2)).mul ((hu s).pow 3) |>.const_mul (b / 4))).congr_deriv ?_
    unfold w21; push_cast; ring
  · have e : (fun s => w21 (a s) (a1 s) (a2 s) (a3 s) b (u s)) = fun s =>
        -25 / 8 * b ^ 3 * (a s ^ 3 * a1 s ^ 3 * u s ^ 7) + 2 * b ^ 2 * ((a s ^ 2 * (a1 s * a2 s) + a s * a1 s ^ 3) * u s ^ 5)
          - b / 4 * ((a s * a3 s + 3 * (a1 s * a2 s)) * u s ^ 3) := by
      funext s; unfold w21; ring
    rw [e]
    refine (((((h t).pow 3).mul ((h1 t).pow 3)).mul ((hu t).pow 7)).const_mul (-25 / 8 * b ^ 3)
      |>.add (((((h t).pow 2).mul ((h1 t).mul (h2 t))).add ((h t).mul ((h1 t).pow 3))).mul ((hu t).pow 5) |>.const_mul (2 * b ^ 2))
      |>.sub (((h t).mul h3).add (((h1 t).mul (h2 t)).const_mul 3) |>.mul ((hu t).pow 3) |>.const_mul (b / 4))).congr_deriv ?_
    unfold w22; push_cast; ring

set_option maxHeartbeats 2000000 in
/-- 定理（重）：W = ω + ε²w₂ + ε⁴w₄ は、時間微分に ε を一つずつつけた W の方程式を ε⁶ × （ε の連続関数）の誤差で
    みたし、エネルギーは同じ誤差で ω/2 + ε²E₂ + ε⁴E₄ になる。q₁、q₂ は w₄ の微分で、値によらない -/
theorem wkb_expansion (a a1 a2 a3 a4 b u : ℝ) (hu : u ≠ 0) (q1 q2 : ℝ) :
    ∃ R1 R2 : ℝ → ℝ, Continuous R1 ∧ Continuous R2 ∧ ∀ ε : ℝ,
      let W := u⁻¹ + ε ^ 2 * w2 a a1 a2 b u + ε ^ 4 * w4 a a1 a2 a3 a4 b u
      let W1 := o1 a a1 b u + ε ^ 2 * w21 a a1 a2 a3 b u + ε ^ 4 * q1
      let W2 := o2 a a1 a2 b u + ε ^ 2 * w22 a a1 a2 a3 a4 b u + ε ^ 4 * q2
      4 * W ^ 4 - 4 * u⁻¹ ^ 2 * W ^ 2 + ε ^ 2 * (2 * W * W2 - 3 * W1 ^ 2) = ε ^ 6 * R1 ε ∧
      4 * W ^ 4 + ε ^ 2 * W1 ^ 2 + 4 * u⁻¹ ^ 2 * W ^ 2
        - 16 * W ^ 3 * (u⁻¹ / 2 + ε ^ 2 * E2 a a1 b u + ε ^ 4 * E4 a a1 a2 a3 b u) = ε ^ 6 * R2 ε := by
  have h2 : -3 * o1 a a1 b u ^ 2 + 2 * o2 a a1 a2 b u * u⁻¹ + 8 * w2 a a1 a2 b u * u⁻¹ ^ 3 = 0 := by
    unfold o1 o2 w2; field_simp; ring
  have h4 : -6 * o1 a a1 b u * w21 a a1 a2 a3 b u + 2 * o2 a a1 a2 b u * w2 a a1 a2 b u + 20 * w2 a a1 a2 b u ^ 2 * u⁻¹ ^ 2
      + 2 * w22 a a1 a2 a3 a4 b u * u⁻¹ + 8 * w4 a a1 a2 a3 a4 b u * u⁻¹ ^ 3 = 0 := by
    unfold o1 o2 w2 w21 w22 w4; field_simp; ring
  have k2 : -16 * E2 a a1 b u * u⁻¹ ^ 3 + o1 a a1 b u ^ 2 = 0 := by
    unfold o1 E2; field_simp; ring
  have k4 : -48 * E2 a a1 b u * w2 a a1 a2 b u * u⁻¹ ^ 2 - 16 * E4 a a1 a2 a3 b u * u⁻¹ ^ 3
      + 2 * o1 a a1 b u * w21 a a1 a2 a3 b u + 4 * w2 a a1 a2 b u ^ 2 * u⁻¹ ^ 2 = 0 := by
    unfold o1 w2 w21 E2 E4; field_simp; ring
  generalize w2 a a1 a2 b u = p at h2 h4 k4
  generalize w4 a a1 a2 a3 a4 b u = q at h4
  generalize o1 a a1 b u = o1 at h2 h4 k2 k4
  generalize o2 a a1 a2 b u = o2 at h2 h4
  generalize w21 a a1 a2 a3 b u = p1 at h4 k4
  generalize w22 a a1 a2 a3 a4 b u = p2 at h4
  generalize E2 a a1 b u = F2 at k2 k4
  generalize E4 a a1 a2 a3 b u = F4 at k4
  generalize u⁻¹ = ω at h2 h4 k2 k4
  refine ⟨fun ε => -6*o1*q1 + 2*o2*q + 16*p^3*ω + 2*p*p2 + 16*p*q^3*ε^8 + 40*p*q*ω^2 - 3*p1^2 + 4*q^4*ε^10 + 2*q2*ω + ε^6*(24*p^2*q^2 + 16*q^3*ω) + ε^4*(16*p^3*q + 48*p*q^2*ω + 2*q*q2 - 3*q1^2) + ε^2*(4*p^4 + 48*p^2*q*ω + 2*p*q2 - 6*p1*q1 + 2*p2*q + 20*q^2*ω^2), fun ε => -48*F2*p^2*ω - 48*F2*q*ω^2 - 48*F4*p*ω^2 + 2*o1*q1 + 8*p^3*ω + 8*p*q*ω^2 + p1^2 + ε^10*(-16*F4*q^3 + 4*q^4) + ε^8*(-16*F2*q^3 - 48*F4*p*q^2 + 16*p*q^3) + ε^6*(-48*F2*p*q^2 - 48*F4*p^2*q - 48*F4*q^2*ω + 24*p^2*q^2 + 8*q^3*ω) + ε^4*(-48*F2*p^2*q - 48*F2*q^2*ω - 16*F4*p^3 - 96*F4*p*q*ω + 16*p^3*q + 24*p*q^2*ω + q1^2) + ε^2*(-16*F2*p^3 - 96*F2*p*q*ω - 48*F4*p^2*ω - 48*F4*q*ω^2 + 4*p^4 + 24*p^2*q*ω + 2*p1*q1 + 4*q^2*ω^2), by fun_prop, by fun_prop, fun ε => ?_⟩
  dsimp only
  constructor
  · linear_combination ε ^ 2 * h2 + ε ^ 4 * h4
  · linear_combination ε ^ 2 * k2 + ε ^ 4 * k4

end CFT.AdiabaticMode
