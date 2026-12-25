import CFT.Quantum.DiracStressCap

/-!
# 質量 m のベクトル場の縦波と、最小結合のスカラー場のモードの断熱展開（V.7 の部品）

S³ の上の κ² = n² − 1 のモード。どちらも L = ½Z²(β′² − Ω²β²)、Ω² = n² − 1 + m²a² の形で、
縦波は Z² = κ²m²a²/Ω²（A₀ は拘束で消える）、最小結合のスカラーは Z = a。q = Zβ は q″ + (Ω² − Z″/Z)q = 0 をみたす。
S³ の曲率の 1 は 2 次に数える：Ω² = ω² − ε²、ω² = n² + m²a²。文字：i = 1/a、u = 1/ω。
-/

open Real

namespace CFT.VectorMode

/-- 定理（中）：縦波のラグランジアン ½κ²(β′ − α)² + ½M²(α² − κ²β²)（α = A₀、M = ma）は、α について停留させると
    ½Z²(β′² − Ω²β²)、Z² = κ²M²/Ω²、Ω² = κ² + M² になる（α についての平方完成） -/
theorem longitudinal {κ M : ℝ} (h : κ ^ 2 + M ^ 2 ≠ 0) (b1 β α : ℝ) :
    1 / 2 * κ ^ 2 * (b1 - α) ^ 2 + 1 / 2 * M ^ 2 * (α ^ 2 - κ ^ 2 * β ^ 2)
      = 1 / 2 * (κ ^ 2 * M ^ 2 / (κ ^ 2 + M ^ 2)) * (b1 ^ 2 - (κ ^ 2 + M ^ 2) * β ^ 2)
        + 1 / 2 * (κ ^ 2 + M ^ 2) * (α - κ ^ 2 * b1 / (κ ^ 2 + M ^ 2)) ^ 2 := by
  field_simp
  ring

/-- 展開の係数がみたす 4 つの式（定義）：W の方程式の ε²・ε⁴ の係数と、エネルギーの ε²・ε⁴ の係数 -/
structure IsExp (w p q p1 p2 O1 O2 g0 g2 G1 G2 E2 E4 : ℝ) : Prop where
  c2 : 4*G1*w^2 - 3*O1^2 + 2*O2*w + 4*g0^2*w^2 + 8*p*w^3 + 4*w^2 = 0
  c4 : 8*G1*p*w + 4*G2*w^2 - 6*O1*p1 + 2*O2*p + 8*g0^2*p*w + 8*g0*g2*w^2 + 20*p^2*w^2 + 8*p*w + 2*p2*w + 8*q*w^3 = 0
  d2 : -16*E2*w^3 + O1^2 + 4*O1*g0*w + 4*g0^2*w^2 - 4*w^2 = 0
  d4 : -48*E2*p*w^2 - 16*E4*w^3 + 4*O1*g0*p + 4*O1*g2*w + 2*O1*p1 + 8*g0^2*p*w + 8*g0*g2*w^2 + 4*g0*p1*w + 4*p^2*w^2 - 8*p*w = 0

set_option maxHeartbeats 4000000 in
/-- 定理（重）：係数の式がみたされれば、W = w + ε²p + ε⁴q は
    4W⁴ − 4(w² − ε² − ε²(G′ + G²))W² + ε²(2WW″ − 3W′²) = O(ε⁶)（G = Z′/Z）を、
    モードのエネルギー（|q|² = 1/(2W)）は w/2 + ε²E₂ + ε⁴E₄ + O(ε⁶) をみたす。誤差は ε⁶ × 連続関数。
    q₁, q₂, g₄, G₄ は高次の項の値で、任意 -/
theorem IsExp.expansion {w p q p1 p2 O1 O2 g0 g2 G1 G2 E2 E4 : ℝ} (H : IsExp w p q p1 p2 O1 O2 g0 g2 G1 G2 E2 E4)
    (q1 q2 g4 G4 : ℝ) :
    ∃ R1 R2 : ℝ → ℝ, Continuous R1 ∧ Continuous R2 ∧ ∀ ε : ℝ,
      let W := w + ε ^ 2 * p + ε ^ 4 * q
      let W1 := O1 + ε ^ 2 * p1 + ε ^ 4 * q1
      let W2 := O2 + ε ^ 2 * p2 + ε ^ 4 * q2
      let G := g0 + ε ^ 2 * g2 + ε ^ 4 * g4
      let Gd := G1 + ε ^ 2 * G2 + ε ^ 4 * G4
      4 * W ^ 4 - 4 * (w ^ 2 - ε ^ 2 - ε ^ 2 * (Gd + G ^ 2)) * W ^ 2 + ε ^ 2 * (2 * W * W2 - 3 * W1 ^ 2) = ε ^ 6 * R1 ε ∧
      4 * W ^ 4 + 4 * W ^ 2 * (w ^ 2 - ε ^ 2) + ε ^ 2 * W1 ^ 2 + 4 * ε ^ 2 * G * W1 * W + 4 * ε ^ 2 * G ^ 2 * W ^ 2
        - 16 * W ^ 3 * (w / 2 + ε ^ 2 * E2 + ε ^ 4 * E4) = ε ^ 6 * R2 ε := by
  obtain ⟨h2, h4, k2, k4⟩ := H
  refine ⟨fun ε => 4*G1*p^2 + 8*G1*q*w + 8*G2*p*w + 4*G4*w^2 - 6*O1*q1 + 2*O2*q + 4*g0^2*p^2 + 8*g0^2*q*w + 16*g0*g2*p*w + 8*g0*g4*w^2 + 4*g2^2*w^2 + 4*g4^2*q^2*ε^12 + 16*p^3*w + 4*p^2 + 2*p*p2 + 40*p*q*w^2 - 3*p1^2 + 8*q*w + 2*q2*w + ε^10*(8*g2*g4*q^2 + 8*g4^2*p*q + 4*q^4) + ε^8*(4*G4*q^2 + 8*g0*g4*q^2 + 4*g2^2*q^2 + 16*g2*g4*p*q + 4*g4^2*p^2 + 8*g4^2*q*w + 16*p*q^3) + ε^6*(4*G2*q^2 + 8*G4*p*q + 8*g0*g2*q^2 + 16*g0*g4*p*q + 8*g2^2*p*q + 8*g2*g4*p^2 + 16*g2*g4*q*w + 8*g4^2*p*w + 24*p^2*q^2 + 16*q^3*w) + ε^4*(4*G1*q^2 + 8*G2*p*q + 4*G4*p^2 + 8*G4*q*w + 4*g0^2*q^2 + 16*g0*g2*p*q + 8*g0*g4*p^2 + 16*g0*g4*q*w + 4*g2^2*p^2 + 8*g2^2*q*w + 16*g2*g4*p*w + 4*g4^2*w^2 + 16*p^3*q + 48*p*q^2*w + 4*q^2 + 2*q*q2 - 3*q1^2) + ε^2*(8*G1*p*q + 4*G2*p^2 + 8*G2*q*w + 8*G4*p*w + 8*g0^2*p*q + 8*g0*g2*p^2 + 16*g0*g2*q*w + 16*g0*g4*p*w + 8*g2^2*p*w + 8*g2*g4*w^2 + 4*p^4 + 48*p^2*q*w + 8*p*q + 2*p*q2 - 6*p1*q1 + 2*p2*q + 20*q^2*w^2), fun ε => -48*E2*p^2*w - 48*E2*q*w^2 - 48*E4*p*w^2 + 4*O1*g0*q + 4*O1*g2*p + 4*O1*g4*w + 2*O1*q1 + 4*g0^2*p^2 + 8*g0^2*q*w + 16*g0*g2*p*w + 8*g0*g4*w^2 + 4*g0*p*p1 + 4*g0*q1*w + 4*g2^2*w^2 + 4*g2*p1*w + 4*g4^2*q^2*ε^12 + 8*p^3*w - 4*p^2 + 8*p*q*w^2 + p1^2 - 8*q*w + ε^10*(-16*E4*q^3 + 8*g2*g4*q^2 + 8*g4^2*p*q + 4*q^4) + ε^8*(-16*E2*q^3 - 48*E4*p*q^2 + 8*g0*g4*q^2 + 4*g2^2*q^2 + 16*g2*g4*p*q + 4*g4^2*p^2 + 8*g4^2*q*w + 4*g4*q*q1 + 16*p*q^3) + ε^6*(-48*E2*p*q^2 - 48*E4*p^2*q - 48*E4*q^2*w + 8*g0*g2*q^2 + 16*g0*g4*p*q + 8*g2^2*p*q + 8*g2*g4*p^2 + 16*g2*g4*q*w + 4*g2*q*q1 + 8*g4^2*p*w + 4*g4*p*q1 + 4*g4*p1*q + 24*p^2*q^2 + 8*q^3*w) + ε^4*(-48*E2*p^2*q - 48*E2*q^2*w - 16*E4*p^3 - 96*E4*p*q*w + 4*O1*g4*q + 4*g0^2*q^2 + 16*g0*g2*p*q + 8*g0*g4*p^2 + 16*g0*g4*q*w + 4*g0*q*q1 + 4*g2^2*p^2 + 8*g2^2*q*w + 16*g2*g4*p*w + 4*g2*p*q1 + 4*g2*p1*q + 4*g4^2*w^2 + 4*g4*p*p1 + 4*g4*q1*w + 16*p^3*q + 24*p*q^2*w - 4*q^2 + q1^2) + ε^2*(-16*E2*p^3 - 96*E2*p*q*w - 48*E4*p^2*w - 48*E4*q*w^2 + 4*O1*g2*q + 4*O1*g4*p + 8*g0^2*p*q + 8*g0*g2*p^2 + 16*g0*g2*q*w + 16*g0*g4*p*w + 4*g0*p*q1 + 4*g0*p1*q + 8*g2^2*p*w + 8*g2*g4*w^2 + 4*g2*p*p1 + 4*g2*q1*w + 4*g4*p1*w + 4*p^4 + 24*p^2*q*w - 8*p*q + 2*p1*q1 + 4*q^2*w^2), by fun_prop, by fun_prop, fun ε => ?_⟩
  dsimp only
  constructor
  · linear_combination ε ^ 2 * h2 + ε ^ 4 * h4
  · linear_combination ε ^ 2 * k2 + ε ^ 4 * k4

/-- 定理（中）：G = Z′/Z についての、エネルギーの式。q = Zβ、|q|² = 1/(2W)、q′ = −(iW + W′/(2W))q のとき、
    ½Z²(|β′|² + Ω²|β|²) = ½(|q′ − Gq|² + Ω²|q|²) の 16W³ 倍 -/
theorem energy_form {W W1 G Om2 : ℝ} (h : W ≠ 0) :
    16 * W ^ 3 * (1 / 2 * ((W ^ 2 + (W1 / (2 * W) + G) ^ 2) * (1 / (2 * W)) + Om2 * (1 / (2 * W))))
      = 4 * W ^ 4 + 4 * W ^ 2 * Om2 + W1 ^ 2 + 4 * G * W1 * W + 4 * G ^ 2 * W ^ 2 := by
  field_simp
  ring

/-! ### 係数 -/

def o1 (a a1 m u : ℝ) : ℝ := a*a1*m^2*u
def o2 (a a1 a2 m u : ℝ) : ℝ := -a^2*a1^2*m^4*u^3 + u*(a*a2*m^2 + a1^2*m^2)
/-- 最小結合のスカラー：Z′/Z の 0 次（定義） -/
noncomputable def sg0 (a a1 i m u : ℝ) : ℝ := a1*i
/-- 最小結合のスカラー：その微分（定義） -/
noncomputable def sG1 (a a1 a2 i m u : ℝ) : ℝ := -a1^2*i^2 + a2*i
/-- 最小結合のスカラー：W の 2 次（定義） -/
noncomputable def sp (a a1 a2 i m u : ℝ) : ℝ := 5*a^2*a1^2*m^4*u^5/8 + u^3*(-a*a2*m^2/4 - a1^2*m^2/4) + u*(-a2*i/2 - 1/2)
/-- 最小結合のスカラー：その微分（定義） -/
noncomputable def sp1 (a a1 a2 a3 i m u : ℝ) : ℝ := -25*a^3*a1^3*m^6*u^7/8 + u^5*(2*a^2*a1*a2*m^4 + 2*a*a1^3*m^4) + u^3*(a*a1*a2*i*m^2/2 + a*a1*m^2/2 - a*a3*m^2/4 - 3*a1*a2*m^2/4) + u*(a1*a2*i^2/2 - a3*i/2)
/-- 最小結合のスカラー：その 2 階微分（定義） -/
noncomputable def sp2 (a a1 a2 a3 a4 i m u : ℝ) : ℝ := 175*a^4*a1^4*m^8*u^9/8 + u^7*(-155*a^3*a1^2*a2*m^6/8 - 155*a^2*a1^4*m^6/8) + u^5*(-3*a^2*a1^2*a2*i*m^4/2 - 3*a^2*a1^2*m^4/2 + 11*a^2*a1*a3*m^4/4 + 2*a^2*a2^2*m^4 + 49*a*a1^2*a2*m^4/4 + 2*a1^4*m^4) + u^3*(-a*a1^2*a2*i^2*m^2 + a*a1*a3*i*m^2 + a*a2^2*i*m^2/2 + a*a2*m^2/2 - a*a4*m^2/4 + a1^2*a2*i*m^2/2 + a1^2*m^2/2 - a1*a3*m^2 - 3*a2^2*m^2/4) + u*(-a1^2*a2*i^3 + a1*a3*i^2 + a2^2*i^2/2 - a4*i/2)
/-- 最小結合のスカラー：W の 4 次（定義） -/
noncomputable def sq (a a1 a2 a3 a4 i m u : ℝ) : ℝ := -1105*a^4*a1^4*m^8*u^11/128 + u^9*(221*a^3*a1^2*a2*m^6/32 + 221*a^2*a1^4*m^6/32) + u^7*(25*a^2*a1^2*a2*i*m^4/16 + 25*a^2*a1^2*m^4/16 - 7*a^2*a1*a3*m^4/8 - 19*a^2*a2^2*m^4/32 - 61*a*a1^2*a2*m^4/16 - 19*a1^4*m^4/32) + u^5*(5*a*a1^2*a2*i^2*m^2/8 - 5*a*a1*a3*i*m^2/8 - 3*a*a2^2*i*m^2/8 - 3*a*a2*m^2/8 + a*a4*m^2/16 - 3*a1^2*a2*i*m^2/8 - 3*a1^2*m^2/8 + a1*a3*m^2/4 + 3*a2^2*m^2/16) + u^3*(a1^2*a2*i^3/4 - a1*a3*i^2/4 - a2^2*i^2/4 - a2*i/4 + a4*i/8 - 1/8)
/-- 最小結合のスカラー：エネルギーの 2 次（定義） -/
noncomputable def sE2 (a a1 i m u : ℝ) : ℝ := a^2*a1^2*m^4*u^5/16 + a*a1^2*i*m^2*u^3/4 + u*(a1^2*i^2/4 - 1/4)
/-- 最小結合のスカラー：エネルギーの 4 次（定義） -/
noncomputable def sE4 (a a1 a2 a3 i m u : ℝ) : ℝ := -105*a^4*a1^4*m^8*u^11/256 + u^9*(-35*a^3*a1^4*i*m^6/32 + 7*a^3*a1^2*a2*m^6/32 + 7*a^2*a1^4*m^6/32) + u^7*(-5*a^2*a1^4*i^2*m^4/32 + 5*a^2*a1^2*a2*i*m^4/8 + 5*a^2*a1^2*m^4/32 - a^2*a1*a3*m^4/32 + a^2*a2^2*m^4/64 + 5*a*a1^4*i*m^4/8 - a*a1^2*a2*m^4/16 + a1^4*m^4/64) + u^5*(a*a1^2*a2*i^2*m^2/2 + 3*a*a1^2*i*m^2/8 - a*a1*a3*i*m^2/8 + a*a2^2*i*m^2/16 + a1^4*i^2*m^2/16 - a1^2*a2*i*m^2/8) + u^3*(a1^2*a2*i^3/4 + a1^2*i^2/8 - a1*a3*i^2/8 + a2^2*i^2/16 - 1/16)
/-- 縦波：Z′/Z の 0 次（定義） -/
noncomputable def lg0 (a a1 i m u : ℝ) : ℝ := -a*a1*m^2*u^2 + a1*i
/-- 縦波：その微分（定義） -/
noncomputable def lG1 (a a1 a2 i m u : ℝ) : ℝ := 2*a^2*a1^2*m^4*u^4 - a1^2*i^2 + a2*i + u^2*(-a*a2*m^2 - a1^2*m^2)
/-- 縦波：Z′/Z の 2 次（定義） -/
noncomputable def lg2 (a a1 i m u : ℝ) : ℝ := -a*a1*m^2*u^4
/-- 縦波：その微分（定義） -/
noncomputable def lG2 (a a1 a2 i m u : ℝ) : ℝ := 4*a^2*a1^2*m^4*u^6 + u^4*(-a*a2*m^2 - a1^2*m^2)
/-- 縦波：W の 2 次（定義） -/
noncomputable def lp (a a1 a2 i m u : ℝ) : ℝ := -7*a^2*a1^2*m^4*u^5/8 + u^3*(a*a1^2*i*m^2 + a*a2*m^2/4 + a1^2*m^2/4) + u*(-a2*i/2 - 1/2)
/-- 縦波：その微分（定義） -/
noncomputable def lp1 (a a1 a2 a3 i m u : ℝ) : ℝ := 35*a^3*a1^3*m^6*u^7/8 + u^5*(-3*a^2*a1^3*i*m^4 - 5*a^2*a1*a2*m^4/2 - 5*a*a1^3*m^4/2) + u^3*(-a*a1^3*i^2*m^2 + 5*a*a1*a2*i*m^2/2 + a*a1*m^2/2 + a*a3*m^2/4 + a1^3*i*m^2 + 3*a1*a2*m^2/4) + u*(a1*a2*i^2/2 - a3*i/2)
/-- 縦波：その 2 階微分（定義） -/
noncomputable def lp2 (a a1 a2 a3 a4 i m u : ℝ) : ℝ := -245*a^4*a1^4*m^8*u^9/8 + u^7*(15*a^3*a1^4*i*m^6 + 205*a^3*a1^2*a2*m^6/8 + 205*a^2*a1^4*m^6/8) + u^5*(6*a^2*a1^4*i^2*m^4 - 33*a^2*a1^2*a2*i*m^4/2 - 3*a^2*a1^2*m^4/2 - 13*a^2*a1*a3*m^4/4 - 5*a^2*a2^2*m^4/2 - 9*a*a1^4*i*m^4 - 59*a*a1^2*a2*m^4/4 - 5*a1^4*m^4/2) + u^3*(2*a*a1^4*i^3*m^2 - 6*a*a1^2*a2*i^2*m^2 + 3*a*a1*a3*i*m^2 + 5*a*a2^2*i*m^2/2 + a*a2*m^2/2 + a*a4*m^2/4 - 2*a1^4*i^2*m^2 + 11*a1^2*a2*i*m^2/2 + a1^2*m^2/2 + a1*a3*m^2 + 3*a2^2*m^2/4) + u*(-a1^2*a2*i^3 + a1*a3*i^2 + a2^2*i^2/2 - a4*i/2)
/-- 縦波：W の 4 次（定義） -/
noncomputable def lq (a a1 a2 a3 a4 i m u : ℝ) : ℝ := 1463*a^4*a1^4*m^8*u^11/128 + u^9*(-49*a^3*a1^4*i*m^6/8 - 273*a^3*a1^2*a2*m^6/32 - 273*a^2*a1^4*m^6/32) + u^7*(-11*a^2*a1^4*i^2*m^4/4 + 97*a^2*a1^2*a2*i*m^4/16 - 35*a^2*a1^2*m^4/16 + a^2*a1*a3*m^4 + 21*a^2*a2^2*m^4/32 + 3*a*a1^4*i*m^4 + 69*a*a1^2*a2*m^4/16 + 21*a1^4*m^4/32) + u^5*(-a*a1^4*i^3*m^2/2 + 19*a*a1^2*a2*i^2*m^2/8 + 3*a*a1^2*i*m^2/2 - 9*a*a1*a3*i*m^2/8 - 5*a*a2^2*i*m^2/8 + 3*a*a2*m^2/8 - a*a4*m^2/16 + a1^4*i^2*m^2/2 - 11*a1^2*a2*i*m^2/8 + 3*a1^2*m^2/8 - a1*a3*m^2/4 - 3*a2^2*m^2/16) + u^3*(a1^2*a2*i^3/4 - a1*a3*i^2/4 - a2^2*i^2/4 - a2*i/4 + a4*i/8 - 1/8)
/-- 縦波：エネルギーの 2 次（定義） -/
noncomputable def lE2 (a a1 i m u : ℝ) : ℝ := a^2*a1^2*m^4*u^5/16 - a*a1^2*i*m^2*u^3/4 + u*(a1^2*i^2/4 - 1/4)
/-- 縦波：エネルギーの 4 次（定義） -/
noncomputable def lE4 (a a1 a2 a3 i m u : ℝ) : ℝ := -105*a^4*a1^4*m^8*u^11/256 + u^9*(35*a^3*a1^4*i*m^6/32 + 7*a^3*a1^2*a2*m^6/32 + 7*a^2*a1^4*m^6/32) + u^7*(-5*a^2*a1^4*i^2*m^4/32 - 5*a^2*a1^2*a2*i*m^4/8 + 5*a^2*a1^2*m^4/32 - a^2*a1*a3*m^4/32 + a^2*a2^2*m^4/64 - 5*a*a1^4*i*m^4/8 - a*a1^2*a2*m^4/16 + a1^4*m^4/64) + u^5*(-a*a1^4*i^3*m^2/2 + a*a1^2*a2*i^2*m^2/4 - 3*a*a1^2*i*m^2/8 + a*a1*a3*i*m^2/8 - a*a2^2*i*m^2/16 + 3*a1^4*i^2*m^2/16 + a1^2*a2*i*m^2/8) + u^3*(a1^2*a2*i^3/4 + a1^2*i^2/8 - a1*a3*i^2/8 + a2^2*i^2/16 - 1/16)

section
variable {a a1 a2 a3 i u : ℝ → ℝ} {a4 m t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s)
  (h2 : ∀ s, HasDerivAt a2 (a3 s) s) (h3 : HasDerivAt a3 a4 t) (hi : ∀ s, HasDerivAt i (-(a1 s * i s ^ 2)) s)
  (hu : ∀ s, HasDerivAt u (-(m ^ 2 * a s * a1 s * u s ^ 3)) s)
include h h1 h2 h3 hi hu

theorem sg0_deriv : HasDerivAt (fun s => sg0 (a s) (a1 s) (i s) m (u s)) (sG1 (a t) (a1 t) (a2 t) (i t) m (u t)) t := by
  have e : (fun s => sg0 (a s) (a1 s) (i s) m (u s)) = fun s => (1) * (a1 s ^ 1 * i s ^ 1) := by
    funext s; unfold sg0; ring
  rw [e]
  refine ((((h1 t).pow 1).mul ((hi t).pow 1)).const_mul (1)).congr_deriv ?_
  unfold sG1
  push_cast
  ring
theorem sp_deriv : HasDerivAt (fun s => sp (a s) (a1 s) (a2 s) (i s) m (u s)) (sp1 (a t) (a1 t) (a2 t) (a3 t) (i t) m (u t)) t := by
  have e : (fun s => sp (a s) (a1 s) (a2 s) (i s) m (u s)) = fun s => (-1/2) * u s ^ 1 + (-1/2) * ((a2 s ^ 1 * i s ^ 1) * u s ^ 1) + (-m^2/4) * (a1 s ^ 2 * u s ^ 3) + (-m^2/4) * ((a s ^ 1 * a2 s ^ 1) * u s ^ 3) + (5*m^4/8) * ((a s ^ 2 * a1 s ^ 2) * u s ^ 5) := by
    funext s; unfold sp; ring
  rw [e]
  refine (((((((hu t).pow 1).const_mul (-1/2)).add
      (((((h2 t).pow 1).mul ((hi t).pow 1)).mul ((hu t).pow 1)).const_mul (-1/2))).add
      ((((h1 t).pow 2).mul ((hu t).pow 3)).const_mul (-m^2/4))).add
      (((((h t).pow 1).mul ((h2 t).pow 1)).mul ((hu t).pow 3)).const_mul (-m^2/4))).add
      (((((h t).pow 2).mul ((h1 t).pow 2)).mul ((hu t).pow 5)).const_mul (5*m^4/8))).congr_deriv ?_
  unfold sp1
  push_cast
  ring
theorem sp1_deriv : HasDerivAt (fun s => sp1 (a s) (a1 s) (a2 s) (a3 s) (i s) m (u s)) (sp2 (a t) (a1 t) (a2 t) (a3 t) a4 (i t) m (u t)) t := by
  have e : (fun s => sp1 (a s) (a1 s) (a2 s) (a3 s) (i s) m (u s)) = fun s => (-1/2) * ((a3 s ^ 1 * i s ^ 1) * u s ^ 1) + (m^2/2) * ((a s ^ 1 * a1 s ^ 1) * u s ^ 3) + (1/2) * (((a1 s ^ 1 * a2 s ^ 1) * i s ^ 2) * u s ^ 1) + (2*m^4) * ((a s ^ 1 * a1 s ^ 3) * u s ^ 5) + (-25*m^6/8) * ((a s ^ 3 * a1 s ^ 3) * u s ^ 7) + (-3*m^2/4) * ((a1 s ^ 1 * a2 s ^ 1) * u s ^ 3) + (-m^2/4) * ((a s ^ 1 * a3 s ^ 1) * u s ^ 3) + (2*m^4) * (((a s ^ 2 * a1 s ^ 1) * a2 s ^ 1) * u s ^ 5) + (m^2/2) * ((((a s ^ 1 * a1 s ^ 1) * a2 s ^ 1) * i s ^ 1) * u s ^ 3) := by
    funext s; unfold sp1; ring
  rw [e]
  refine ((((((((((((h3.pow 1).mul ((hi t).pow 1)).mul ((hu t).pow 1)).const_mul (-1/2)).add
      (((((h t).pow 1).mul ((h1 t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2/2))).add
      ((((((h1 t).pow 1).mul ((h2 t).pow 1)).mul ((hi t).pow 2)).mul ((hu t).pow 1)).const_mul (1/2))).add
      (((((h t).pow 1).mul ((h1 t).pow 3)).mul ((hu t).pow 5)).const_mul (2*m^4))).add
      (((((h t).pow 3).mul ((h1 t).pow 3)).mul ((hu t).pow 7)).const_mul (-25*m^6/8))).add
      (((((h1 t).pow 1).mul ((h2 t).pow 1)).mul ((hu t).pow 3)).const_mul (-3*m^2/4))).add
      (((((h t).pow 1).mul (h3.pow 1)).mul ((hu t).pow 3)).const_mul (-m^2/4))).add
      ((((((h t).pow 2).mul ((h1 t).pow 1)).mul ((h2 t).pow 1)).mul ((hu t).pow 5)).const_mul (2*m^4))).add
      (((((((h t).pow 1).mul ((h1 t).pow 1)).mul ((h2 t).pow 1)).mul ((hi t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2/2))).congr_deriv ?_
  unfold sp2
  push_cast
  ring
theorem lg0_deriv : HasDerivAt (fun s => lg0 (a s) (a1 s) (i s) m (u s)) (lG1 (a t) (a1 t) (a2 t) (i t) m (u t)) t := by
  have e : (fun s => lg0 (a s) (a1 s) (i s) m (u s)) = fun s => (1) * (a1 s ^ 1 * i s ^ 1) + (-m^2) * ((a s ^ 1 * a1 s ^ 1) * u s ^ 2) := by
    funext s; unfold lg0; ring
  rw [e]
  refine (((((h1 t).pow 1).mul ((hi t).pow 1)).const_mul (1)).add
      (((((h t).pow 1).mul ((h1 t).pow 1)).mul ((hu t).pow 2)).const_mul (-m^2))).congr_deriv ?_
  unfold lG1
  push_cast
  ring
theorem lg2_deriv : HasDerivAt (fun s => lg2 (a s) (a1 s) (i s) m (u s)) (lG2 (a t) (a1 t) (a2 t) (i t) m (u t)) t := by
  have e : (fun s => lg2 (a s) (a1 s) (i s) m (u s)) = fun s => (-m^2) * ((a s ^ 1 * a1 s ^ 1) * u s ^ 4) := by
    funext s; unfold lg2; ring
  rw [e]
  refine (((((h t).pow 1).mul ((h1 t).pow 1)).mul ((hu t).pow 4)).const_mul (-m^2)).congr_deriv ?_
  unfold lG2
  push_cast
  ring
theorem lp_deriv : HasDerivAt (fun s => lp (a s) (a1 s) (a2 s) (i s) m (u s)) (lp1 (a t) (a1 t) (a2 t) (a3 t) (i t) m (u t)) t := by
  have e : (fun s => lp (a s) (a1 s) (a2 s) (i s) m (u s)) = fun s => (-1/2) * u s ^ 1 + (-1/2) * ((a2 s ^ 1 * i s ^ 1) * u s ^ 1) + (m^2/4) * (a1 s ^ 2 * u s ^ 3) + (-7*m^4/8) * ((a s ^ 2 * a1 s ^ 2) * u s ^ 5) + (m^2/4) * ((a s ^ 1 * a2 s ^ 1) * u s ^ 3) + (m^2) * (((a s ^ 1 * a1 s ^ 2) * i s ^ 1) * u s ^ 3) := by
    funext s; unfold lp; ring
  rw [e]
  refine ((((((((hu t).pow 1).const_mul (-1/2)).add
      (((((h2 t).pow 1).mul ((hi t).pow 1)).mul ((hu t).pow 1)).const_mul (-1/2))).add
      ((((h1 t).pow 2).mul ((hu t).pow 3)).const_mul (m^2/4))).add
      (((((h t).pow 2).mul ((h1 t).pow 2)).mul ((hu t).pow 5)).const_mul (-7*m^4/8))).add
      (((((h t).pow 1).mul ((h2 t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2/4))).add
      ((((((h t).pow 1).mul ((h1 t).pow 2)).mul ((hi t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2))).congr_deriv ?_
  unfold lp1
  push_cast
  ring
theorem lp1_deriv : HasDerivAt (fun s => lp1 (a s) (a1 s) (a2 s) (a3 s) (i s) m (u s)) (lp2 (a t) (a1 t) (a2 t) (a3 t) a4 (i t) m (u t)) t := by
  have e : (fun s => lp1 (a s) (a1 s) (a2 s) (a3 s) (i s) m (u s)) = fun s => (-1/2) * ((a3 s ^ 1 * i s ^ 1) * u s ^ 1) + (m^2) * ((a1 s ^ 3 * i s ^ 1) * u s ^ 3) + (m^2/2) * ((a s ^ 1 * a1 s ^ 1) * u s ^ 3) + (1/2) * (((a1 s ^ 1 * a2 s ^ 1) * i s ^ 2) * u s ^ 1) + (-5*m^4/2) * ((a s ^ 1 * a1 s ^ 3) * u s ^ 5) + (m^2/4) * ((a s ^ 1 * a3 s ^ 1) * u s ^ 3) + (3*m^2/4) * ((a1 s ^ 1 * a2 s ^ 1) * u s ^ 3) + (35*m^6/8) * ((a s ^ 3 * a1 s ^ 3) * u s ^ 7) + (-m^2) * (((a s ^ 1 * a1 s ^ 3) * i s ^ 2) * u s ^ 3) + (-3*m^4) * (((a s ^ 2 * a1 s ^ 3) * i s ^ 1) * u s ^ 5) + (-5*m^4/2) * (((a s ^ 2 * a1 s ^ 1) * a2 s ^ 1) * u s ^ 5) + (5*m^2/2) * ((((a s ^ 1 * a1 s ^ 1) * a2 s ^ 1) * i s ^ 1) * u s ^ 3) := by
    funext s; unfold lp1; ring
  rw [e]
  refine (((((((((((((((h3.pow 1).mul ((hi t).pow 1)).mul ((hu t).pow 1)).const_mul (-1/2)).add
      (((((h1 t).pow 3).mul ((hi t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2))).add
      (((((h t).pow 1).mul ((h1 t).pow 1)).mul ((hu t).pow 3)).const_mul (m^2/2))).add
      ((((((h1 t).pow 1).mul ((h2 t).pow 1)).mul ((hi t).pow 2)).mul ((hu t).pow 1)).const_mul (1/2))).add
      (((((h t).pow 1).mul ((h1 t).pow 3)).mul ((hu t).pow 5)).const_mul (-5*m^4/2))).add
      (((((h t).pow 1).mul (h3.pow 1)).mul ((hu t).pow 3)).const_mul (m^2/4))).add
      (((((h1 t).pow 1).mul ((h2 t).pow 1)).mul ((hu t).pow 3)).const_mul (3*m^2/4))).add
      (((((h t).pow 3).mul ((h1 t).pow 3)).mul ((hu t).pow 7)).const_mul (35*m^6/8))).add
      ((((((h t).pow 1).mul ((h1 t).pow 3)).mul ((hi t).pow 2)).mul ((hu t).pow 3)).const_mul (-m^2))).add
      ((((((h t).pow 2).mul ((h1 t).pow 3)).mul ((hi t).pow 1)).mul ((hu t).pow 5)).const_mul (-3*m^4))).add
      ((((((h t).pow 2).mul ((h1 t).pow 1)).mul ((h2 t).pow 1)).mul ((hu t).pow 5)).const_mul (-5*m^4/2))).add
      (((((((h t).pow 1).mul ((h1 t).pow 1)).mul ((h2 t).pow 1)).mul ((hi t).pow 1)).mul ((hu t).pow 3)).const_mul (5*m^2/2))).congr_deriv ?_
  unfold lp2
  push_cast
  ring

end

/-- 定理（中）：縦波の Z′/Z = a′/a − m²aa′/(ω² − ε²) の展開 -/
theorem long_log (a a1 i m u ε : ℝ) (hu : u ≠ 0) :
    ((u⁻¹) ^ 2 - ε ^ 2) * (lg0 a a1 i m u + ε ^ 2 * lg2 a a1 i m u + ε ^ 4 * (-(m ^ 2 * a * a1 * u ^ 6)) - a1 * i) + m ^ 2 * a * a1
      = ε ^ 6 * (m ^ 2 * a * a1 * u ^ 6) := by
  unfold lg0 lg2
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- 定理（重）：最小結合のスカラー場の係数 -/
theorem scalar_exp (a a1 a2 a3 a4 i m u : ℝ) (hu : u ≠ 0) (hi : a * i = 1) : IsExp (u⁻¹) (sp a a1 a2 i m u) (sq a a1 a2 a3 a4 i m u) (sp1 a a1 a2 a3 i m u) (sp2 a a1 a2 a3 a4 i m u) (o1 a a1 m u) (o2 a a1 a2 m u) (sg0 a a1 i m u) (0) (sG1 a a1 a2 i m u) (0) (sE2 a a1 i m u) (sE4 a a1 a2 a3 i m u) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hi
  have e : i = a⁻¹ := eq_inv_of_mul_eq_one_right hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [o1, o2, sg0, sG1, sp, sp1, sp2, sq, sE2, sE4]
    rw [e]
    field_simp
    ring

set_option maxHeartbeats 8000000 in
/-- 定理（重）：縦波の係数 -/
theorem long_exp (a a1 a2 a3 a4 i m u : ℝ) (hu : u ≠ 0) (hi : a * i = 1) : IsExp (u⁻¹) (lp a a1 a2 i m u) (lq a a1 a2 a3 a4 i m u) (lp1 a a1 a2 a3 i m u) (lp2 a a1 a2 a3 a4 i m u) (o1 a a1 m u) (o2 a a1 a2 m u) (lg0 a a1 i m u) (lg2 a a1 i m u) (lG1 a a1 a2 i m u) (lG2 a a1 a2 i m u) (lE2 a a1 i m u) (lE4 a a1 a2 a3 i m u) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hi
  have e : i = a⁻¹ := eq_inv_of_mul_eq_one_right hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [o1, o2, lg0, lG1, lp, lp1, lp2, lq, lE2, lE4, lg2, lG2]
    rw [e]
    field_simp
    ring

/-- 縦波とスカラーの差、2 次（定義） -/
noncomputable def d2 (a1 m u : ℝ) : ℝ := -a1^2*m^2*u^3/2
/-- 縦波とスカラーの差、4 次（定義） -/
noncomputable def d4 (a a1 a2 a3 m u : ℝ) : ℝ := 35*a^2*a1^4*m^6*u^9/16 + u^7*(-5*a*a1^2*a2*m^4/4 - 5*a1^4*m^4/4) + u^5*(-3*a1^2*m^2/4 + a1*a3*m^2/4 - a2^2*m^2/8 - 3*a1^4*m^2/(8*a^2))

set_option maxHeartbeats 8000000 in
/-- 定理（中）：縦波とスカラーのエネルギーの差は、2 次・4 次とも質量を含む項だけになる -/
theorem diff_energy (a a1 a2 a3 i m u : ℝ) (hi : a * i = 1) :
    lE2 a a1 i m u - sE2 a a1 i m u = d2 a1 m u ∧
    lE4 a a1 a2 a3 i m u - sE4 a a1 a2 a3 i m u = d4 a a1 a2 a3 m u := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hi
  have e : i = a⁻¹ := eq_inv_of_mul_eq_one_right hi
  constructor
  · unfold lE2 sE2 d2; rw [e]; field_simp; ring
  · unfold lE4 sE4 d4; rw [e]; field_simp; ring

end CFT.VectorMode
