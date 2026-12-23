/-
  鍵 K1（XV.1 の残りの節）：共形の枠の重力の密度の運動項の符号は負。

  sin²χ(6Ω² − 6Ω□̂Ω) = sin²χ(−6Ω_η² + 6Ω_χ² + 6Ω²) + ∂_η(6 sin²χ ΩΩ_η) − ∂_χ(6 sin²χ ΩΩ_χ)
  を実際の C² 級関数 Ω(η, χ) で示す。右辺の第一項は静的宇宙 ℝ × S³ の上の自由場（質量項つき）の
  ラグランジアンで、時間微分の項 −6Ω_η² の係数が負（ふつうの場と逆符号）。残りは全微分。
  全微分の項は偏微分の値を具体的に与え、`HasDerivAt` で実際の微分であることを示す。
  その Euler–Lagrange の式 ∂_η(∂L/∂Ω_η) + ∂_χ(∂L/∂Ω_χ) = ∂L/∂Ω は □̂Ω = Ω。
-/
import CFT.Quantum.ConformalFrameTheorem

namespace CFT.ConformalEinstein

open Real Set CFT.DAlembert CFT.TraceKey

/-- 自由場のラグランジアン密度 L = sin²χ(−6Ω_η² + 6Ω_χ² + 6Ω²)（定義）。sin θ の因子は除いてある -/
noncomputable def freeL (s O Oe Oc : ℝ) : ℝ := s ^ 2 * (-6 * Oe ^ 2 + 6 * Oc ^ 2 + 6 * O ^ 2)

/-- XV.1 の運動項（定理・中）：Einstein–Hilbert の密度は、負の運動項をもつ自由場のラグランジアンと全微分の和。
    dη, dχ は 6 sin²χ ΩΩ_η の η 微分と 6 sin²χ ΩΩ_χ の χ 微分の値で、実際の微分である。
    また Ω_η² の係数は −6 sin²χ < 0。仮定：Ω は帯で C² 級、sin θ ≠ 0 -/
theorem eh_density_negative_kinetic (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) :
    ∃ dη dχ : ℝ,
      HasDerivAt (fun t : ℝ => 6 * sin χ ^ 2 * (Ω (t, χ) * pE Ω (t, χ))) dη η ∧
      HasDerivAt (fun t : ℝ => 6 * (sin t * sin t) * (Ω (η, t) * pC Ω (η, t))) dχ χ ∧
      sin χ ^ 2 * (6 * Ω (η, χ) ^ 2 - 6 * Ω (η, χ) * boxOmega Ω (η, χ) θ)
        = freeL (sin χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) + dη - dχ ∧
      -6 * sin χ ^ 2 < 0 := by
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi h0 h1
  have hm : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have hlE : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η :=
    (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
  have hlC : HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ :=
    (hasDerivAt_const χ η).prod (hasDerivAt_id' χ)
  have e1 : HasDerivAt (fun t : ℝ => Ω (t, χ)) (pE Ω (η, χ)) η :=
    curve_deriv hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η hlE hm
  have e2 : HasDerivAt (fun t : ℝ => pE Ω (t, χ)) (pEE Ω (η, χ)) η :=
    curve_deriv2 hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η hlE hm
  have c1 : HasDerivAt (fun t : ℝ => Ω (η, t)) (pC Ω (η, χ)) χ :=
    curve_deriv hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ hlC hm
  have c2 : HasDerivAt (fun t : ℝ => pC Ω (η, t)) (pCC Ω (η, χ)) χ :=
    curve_deriv2 hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ hlC hm
  refine ⟨_, _, (e1.mul e2).const_mul (6 * sin χ ^ 2),
    (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).const_mul 6).mul (c1.mul c2), ?_, ?_⟩
  · have hb : boxOmega Ω (η, χ) θ = -pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * cos χ / sin χ * pC Ω (η, χ) :=
      boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs.ne' hθ
    have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    rw [hb]
    unfold freeL
    linear_combination (-12 * sin χ * cos χ * Ω (η, χ) * pC Ω (η, χ)) * hi
  · have := pow_pos hs 2
    linarith

/-- XV.1 の Euler–Lagrange の式（定理・中）：自由場のラグランジアン L = sin²χ(−6Ω_η² + 6Ω_χ² + 6Ω²) の
    Euler–Lagrange の式 ∂_η(−12 sin²χ Ω_η) + ∂_χ(12 sin²χ Ω_χ) = 12 sin²χ Ω は □̂Ω = Ω と同値。
    左辺の微分は実際の微分。仮定：Ω は帯で C² 級、sin θ ≠ 0 -/
theorem free_field_euler_lagrange (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) :
    ∃ dη dχ : ℝ,
      HasDerivAt (fun t : ℝ => -12 * sin χ ^ 2 * pE Ω (t, χ)) dη η ∧
      HasDerivAt (fun t : ℝ => 12 * (sin t * sin t) * pC Ω (η, t)) dχ χ ∧
      (dη + dχ = 12 * sin χ ^ 2 * Ω (η, χ) ↔ boxOmega Ω (η, χ) θ = Ω (η, χ)) := by
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi h0 h1
  have hm : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have hlE : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η :=
    (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
  have hlC : HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ :=
    (hasDerivAt_const χ η).prod (hasDerivAt_id' χ)
  have e2 : HasDerivAt (fun t : ℝ => pE Ω (t, χ)) (pEE Ω (η, χ)) η :=
    curve_deriv2 hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η hlE hm
  have c2 : HasDerivAt (fun t : ℝ => pC Ω (η, t)) (pCC Ω (η, χ)) χ :=
    curve_deriv2 hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ hlC hm
  refine ⟨_, _, e2.const_mul (-12 * sin χ ^ 2),
    (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).const_mul 12).mul c2, ?_⟩
  have hb : boxOmega Ω (η, χ) θ = -pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * cos χ / sin χ * pC Ω (η, χ) :=
    boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs.ne' hθ
  have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have key : ∀ X : ℝ, X = boxOmega Ω (η, χ) θ →
      -12 * sin χ ^ 2 * pEE Ω (η, χ)
        + (12 * (cos χ * sin χ + sin χ * cos χ) * pC Ω (η, χ) + 12 * (sin χ * sin χ) * pCC Ω (η, χ))
        = 12 * sin χ ^ 2 * X := by
    intro X hX
    rw [hX, hb]
    linear_combination (-24 * sin χ * cos χ * pC Ω (η, χ)) * hi
  rw [key _ rfl]
  constructor
  · intro h
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs.ne')) h
  · intro h
    rw [h]

end CFT.ConformalEinstein
