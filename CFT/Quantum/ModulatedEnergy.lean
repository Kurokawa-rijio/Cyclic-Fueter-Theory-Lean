/-
  四次の振動子の波束が古典の軌道に沿うこと：変調エネルギーの各点の恒等式（VI.8-B の道具）。

  波 u = a + ib は ∂_ηu = (i/2ε)(h_f − ε)u をみたす。h_f = −ε²∂_f² + V、V = (1 − f²)²、w = h_fu = m + in（構造 `Wave`）。
  古典の軌道：c′ = −P、P′ = V′(c)/2。y = f − c として
    g = ε²|∂_fu|² − 2Pp + P²ρ + Wρ、W = V(f) − V(c) − V′(c)y + 3y² = y²(1 + (y + 2c)² + 2c²)
  定理（`dens_deriv`）：∂_ηg = ∂_f(flux) − P(V′(f) − V′(c) − V″(c)y)ρ − 6y(p − Pρ)
  定理（`rest_le`）：右辺の残りは (4|P| + 3)g 以下。
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace CFT.ModEnergy

/-- V = (1 − f²)²（定義） -/
def V (f : ℝ) : ℝ := (1 - f ^ 2) ^ 2
/-- V′ = 4f³ − 4f（定義） -/
def V1 (f : ℝ) : ℝ := 4 * f ^ 3 - 4 * f

theorem V_deriv (f : ℝ) : HasDerivAt V (V1 f) f := by
  have h0 : HasDerivAt (fun f : ℝ => 1 - f ^ 2) (-(2 * f)) f := by simpa using (hasDerivAt_pow 2 f).const_sub 1
  have h : HasDerivAt (fun f : ℝ => (1 - f ^ 2) ^ 2) _ f := h0.pow 2
  refine h.congr_deriv ?_
  unfold V1
  push_cast
  ring

/-- ∂_ηu = (i/2ε)(h_f − ε)u をみたす波の、実部と虚部での形（定義）。u = a + ib、∂_fu = a1 + ib1、h_fu = m + in、∂_f(h_fu) = m1 + in1 -/
structure Wave (ε : ℝ) (a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ) : Prop where
  fa : ∀ η f, HasDerivAt (a η) (a1 η f) f
  fb : ∀ η f, HasDerivAt (b η) (b1 η f) f
  fa1 : ∀ η f, HasDerivAt (a1 η) ((V f * a η f - m η f) / ε ^ 2) f
  fb1 : ∀ η f, HasDerivAt (b1 η) ((V f * b η f - n η f) / ε ^ 2) f
  fm : ∀ η f, HasDerivAt (m η) (m1 η f) f
  fn : ∀ η f, HasDerivAt (n η) (n1 η f) f
  ta : ∀ η f, HasDerivAt (fun η => a η f) (-(n η f - ε * b η f) / (2 * ε)) η
  tb : ∀ η f, HasDerivAt (fun η => b η f) ((m η f - ε * a η f) / (2 * ε)) η
  ta1 : ∀ η f, HasDerivAt (fun η => a1 η f) (-(n1 η f - ε * b1 η f) / (2 * ε)) η
  tb1 : ∀ η f, HasDerivAt (fun η => b1 η f) ((m1 η f - ε * a1 η f) / (2 * ε)) η

variable {ε : ℝ} {a b a1 b1 m n m1 n1 : ℝ → ℝ → ℝ}

/-- W = y²(1 + (y + 2c)² + 2c²)（定義） -/
def W (c f : ℝ) : ℝ := (f - c) ^ 2 * (1 + (f - c + 2 * c) ^ 2 + 2 * c ^ 2)

theorem W_eq (c f : ℝ) : W c f = V f - V c - V1 c * (f - c) + 3 * (f - c) ^ 2 := by unfold W V V1; ring

theorem W_ge (c f : ℝ) : (f - c) ^ 2 ≤ W c f := by
  unfold W
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg (f - c + 2 * c), sq_nonneg c])

theorem rem_le (c f : ℝ) : |V1 f - V1 c - (12 * c ^ 2 - 4) * (f - c)| ≤ 4 * W c f := by
  have e : V1 f - V1 c - (12 * c ^ 2 - 4) * (f - c) = (f - c) ^ 2 * (4 * (f - c + 2 * c) + 4 * c) := by unfold V1; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
  unfold W
  have h : |4 * (f - c + 2 * c) + 4 * c| ≤ 4 * (1 + (f - c + 2 * c) ^ 2 + 2 * c ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f - c + 2 * c + 1), sq_nonneg (f - c + 2 * c - 1), sq_nonneg (c + 1), sq_nonneg (c - 1), sq_nonneg c]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (f - c))
  linarith

/-- 変調エネルギーの密度 g（定義） -/
def dens (ε c P : ℝ) (a b a1 b1 f : ℝ) : ℝ :=
  ε ^ 2 * (a1 ^ 2 + b1 ^ 2) - 2 * P * (ε * (a * b1 - b * a1)) + P ^ 2 * (a ^ 2 + b ^ 2) + W c f * (a ^ 2 + b ^ 2)

/-- 流れの項（定義） -/
noncomputable def flux (ε c P : ℝ) (a b a1 b1 m n f : ℝ) : ℝ :=
  -ε * (a1 * n - b1 * m) - 2 * P * (1 / 2 * (a * m + b * n) - 1 / 2 * V f * (a ^ 2 + b ^ 2) + 1 / 2 * ε ^ 2 * (a1 ^ 2 + b1 ^ 2))
    + (P ^ 2 - V c - V1 c * (f - c) + 3 * (f - c) ^ 2) * (ε * (a * b1 - b * a1))

/-- 残りの項（定義） -/
def rest (ε c P : ℝ) (a b a1 b1 f : ℝ) : ℝ :=
  -(P * (V1 f - V1 c - (12 * c ^ 2 - 4) * (f - c)) * (a ^ 2 + b ^ 2)) - 6 * (f - c) * (ε * (a * b1 - b * a1) - P * (a ^ 2 + b ^ 2))

/-- 補題（中）：g = |εu′ の側 − P u|² + Wρ の形で 0 以上。(εb1 − Pa)² + (εa1 + Pb)² + Wρ -/
theorem dens_sq (ε c P a b a1 b1 f : ℝ) : dens ε c P a b a1 b1 f = (ε * b1 - P * a) ^ 2 + (ε * a1 + P * b) ^ 2 + W c f * (a ^ 2 + b ^ 2) := by
  unfold dens
  ring

/-- 定理（中・主）：残りの項は (4|P| + 3)g 以下 -/
theorem rest_le (ε c P a b a1 b1 f : ℝ) : |rest ε c P a b a1 b1 f| ≤ (4 * |P| + 3) * dens ε c P a b a1 b1 f := by
  have h1 := rem_le c f
  have h2 := W_ge c f
  have hr : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hW : 0 ≤ W c f := (sq_nonneg _).trans h2
  have e : ε * (a * b1 - b * a1) - P * (a ^ 2 + b ^ 2) = a * (ε * b1 - P * a) - b * (ε * a1 + P * b) := by ring
  unfold rest
  rw [e, dens_sq]
  set X := ε * b1 - P * a
  set Y := ε * a1 + P * b
  set y := f - c
  set R := V1 f - V1 c - (12 * c ^ 2 - 4) * y
  have k1 : |P * R * (a ^ 2 + b ^ 2)| ≤ 4 * |P| * (W c f * (a ^ 2 + b ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    calc |P| * |R| * (a ^ 2 + b ^ 2) ≤ |P| * (4 * W c f) * (a ^ 2 + b ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hr
      _ = _ := by ring
  have k2 : |6 * y * (a * X - b * Y)| ≤ 3 * (X ^ 2 + Y ^ 2 + W c f * (a ^ 2 + b ^ 2)) := by
    have k3 : y ^ 2 * (a ^ 2 + b ^ 2) ≤ W c f * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right h2 hr
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (X + y * a), sq_nonneg (Y - y * b), sq_nonneg (X - y * a), sq_nonneg (Y + y * b)]
  have k4 : 0 ≤ 4 * |P| * (X ^ 2 + Y ^ 2) := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-- 定理（重・主）：∂_ηg = ∂_f(flux) + rest -/
theorem dens_deriv (hε : ε ≠ 0) (h : Wave ε a b a1 b1 m n m1 n1) {c P : ℝ → ℝ} (hc : ∀ η, HasDerivAt c (-P η) η)
    (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η) (η f : ℝ) : ∃ J : ℝ,
    HasDerivAt (fun f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f) J f ∧
    HasDerivAt (fun η => dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) (J + rest ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) η := by
  have hy : HasDerivAt (fun f : ℝ => f - c η) 1 f := (hasDerivAt_id f).sub_const _
  have q1 := h.fa η f
  have q2 := h.fb η f
  have q3 := h.fa1 η f
  have q4 := h.fb1 η f
  have q5 := h.fm η f
  have q6 := h.fn η f
  have p0 : HasDerivAt (fun f => a η f * b1 η f - b η f * a1 η f) _ f := (q1.mul q4).sub (q2.mul q3)
  have p1 : HasDerivAt (fun f => a1 η f * n η f - b1 η f * m η f) _ f := (q3.mul q6).sub (q4.mul q5)
  have p2 : HasDerivAt (fun f => a η f * m η f + b η f * n η f) _ f := (q1.mul q5).add (q2.mul q6)
  have p3 : HasDerivAt (fun f => a η f ^ 2 + b η f ^ 2) _ f := (q1.pow 2).add (q2.pow 2)
  have p4 : HasDerivAt (fun f => a1 η f ^ 2 + b1 η f ^ 2) _ f := (q3.pow 2).add (q4.pow 2)
  have p5 : HasDerivAt (fun f => 1 / 2 * V f * (a η f ^ 2 + b η f ^ 2)) _ f := ((V_deriv f).const_mul (1 / 2)).mul p3
  have p6 : HasDerivAt (fun f => 1 / 2 * (a η f * m η f + b η f * n η f) - 1 / 2 * V f * (a η f ^ 2 + b η f ^ 2) + 1 / 2 * ε ^ 2 * (a1 η f ^ 2 + b1 η f ^ 2)) _ f :=
    ((p2.const_mul (1 / 2)).sub p5).add (p4.const_mul (1 / 2 * ε ^ 2))
  have p7 : HasDerivAt (fun f => (f - c η) ^ 2) _ f := hy.pow 2
  have p8 : HasDerivAt (fun f => P η ^ 2 - V (c η) - V1 (c η) * (f - c η) + 3 * (f - c η) ^ 2) _ f :=
    ((hy.const_mul (V1 (c η))).const_sub (P η ^ 2 - V (c η))).add (p7.const_mul 3)
  have F : HasDerivAt (fun f => flux ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) (m η f) (n η f) f) _ f :=
    ((p1.const_mul (-ε)).sub (p6.const_mul (2 * P η))).add (p8.mul (p0.const_mul ε))
  refine ⟨_, F, ?_⟩
  have r1 := h.ta η f
  have r2 := h.tb η f
  have r3 := h.ta1 η f
  have r4 := h.tb1 η f
  have hcy : HasDerivAt (fun η => f - c η) (-(-P η)) η := (hc η).const_sub f
  have g0 : HasDerivAt (fun η => f - c η + 2 * c η) _ η := hcy.add ((hc η).const_mul 2)
  have g1 : HasDerivAt (fun η => (f - c η) ^ 2) _ η := hcy.pow 2
  have g2 : HasDerivAt (fun η => (f - c η + 2 * c η) ^ 2) _ η := g0.pow 2
  have g3 : HasDerivAt (fun η => c η ^ 2) _ η := (hc η).pow 2
  have g4 : HasDerivAt (fun η => 1 + (f - c η + 2 * c η) ^ 2 + 2 * c η ^ 2) _ η := (g2.const_add 1).add (g3.const_mul 2)
  have g5 : HasDerivAt (fun η => W (c η) f) _ η := g1.mul g4
  have g6 : HasDerivAt (fun η => a η f ^ 2 + b η f ^ 2) _ η := (r1.pow 2).add (r2.pow 2)
  have g7 : HasDerivAt (fun η => a1 η f ^ 2 + b1 η f ^ 2) _ η := (r3.pow 2).add (r4.pow 2)
  have g8 : HasDerivAt (fun η => a η f * b1 η f - b η f * a1 η f) _ η := (r1.mul r4).sub (r2.mul r3)
  have g9 : HasDerivAt (fun η => P η ^ 2) _ η := (hP η).pow 2
  have G : HasDerivAt (fun η => dens ε (c η) (P η) (a η f) (b η f) (a1 η f) (b1 η f) f) _ η :=
    (((g7.const_mul (ε ^ 2)).sub (((hP η).const_mul 2).mul (g8.const_mul ε))).add (g9.mul g6)).add (g5.mul g6)
  refine G.congr_deriv ?_
  unfold rest W V V1
  push_cast
  field_simp
  ring

end CFT.ModEnergy
