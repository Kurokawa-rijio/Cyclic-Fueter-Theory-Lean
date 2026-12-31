/-
  XV.13 の部品（B）：重力の部分を正規順序で書かない表現（`ShiftRep`）での、W を含む U の候補。

  この表現では X と ρ の部分は余分な項を出さないので、残るのは W の分 c = 1 だけ。補正 α による −24πα/ħ と消し合う
  条件は α = ħ/24π（`alpha_iff`）。ただし T± に (α/2)∫ξ′ δ/δφ± を足しておく（`ShiftRep` の T± には、この項がない）。
  ρ と X の間の縮約（`EntropyPole.WeightEq` の ∂ρ∂X の項）は手計算では出ない（Lean では未証明）。このとき重みの式は
    ∂ρU + α ∂_X U − (ħ/4π) ∂²U/∂φ² = 2U
  になる（`WeightS`、ここでは定義）。初期値を ρ = 0 での古典の U とする実の解を閉じた形で与える（`Us`、`us_weight`）：
    U = (e^{2ρ}/√(2Y))(−½ + ℓ²Q/(4Y))、 Y = X − ħρ/24π、 Q = 1 − 2(W² + τ) + W⁴ + 6τW² + 3τ²、 τ = ħρ/(4πℓ²)。
  ħ → 0 で古典の U になる（`us_limit`）。
  範囲：0 < Y の所だけ（ρ < 24πX/ħ）。ρ = 0 を基準に選ぶことは一つの選択。ρ を作用素としたときの U の定義は、まだない。W を量子化した拘束の代数から `WeightS` を導くことは、ここでは示していない。
-/
import CFT.Quantum.EntropyPole
import CFT.Quantum.FreeFieldForm

namespace CFT.ShiftPot

open Filter Topology

/-- 余分な項が消える条件 -/
theorem alpha_iff {hb al : ℝ} (hh : hb ≠ 0) : 1 - 24 * Real.pi * al / hb = 0 ↔ al = hb / (24 * Real.pi) := by
  have := Real.pi_ne_zero
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp

/-- この表現での重みの式（定義） -/
def WeightS (hb : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ρ X φ : ℝ) : Prop :=
  deriv (fun s => U s X φ) ρ + hb / (24 * Real.pi) * deriv (fun s => U ρ s φ) X
    - hb / (4 * Real.pi) * deriv (fun p => deriv (fun s => U ρ X s) p) φ = 2 * U ρ X φ

/-- (1 − W²)² の補正（定義。φ = √2 ℓ W） -/
noncomputable def Q (hb l ρ φ : ℝ) : ℝ :=
  1 - 2 * (φ ^ 2 / (2 * l ^ 2) + hb * ρ / (4 * Real.pi * l ^ 2))
    + ((φ ^ 2 / (2 * l ^ 2)) ^ 2 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (φ ^ 2 / (2 * l ^ 2)) + 3 * (hb * ρ / (4 * Real.pi * l ^ 2)) ^ 2)

/-- 補正した X（定義） -/
noncomputable def Y (hb ρ X : ℝ) : ℝ := X - hb / (24 * Real.pi) * ρ

/-- W を含む U（定義） -/
noncomputable def Us (hb l ρ X φ : ℝ) : ℝ :=
  Real.exp (2 * ρ) * ((√(2 * Y hb ρ X))⁻¹ * (-(1 / 2) + l ^ 2 * Q hb l ρ φ / (4 * Y hb ρ X)))

theorem us_weight {l : ℝ} (hl : l ≠ 0) (hb ρ X φ : ℝ) (hY : 0 < Y hb ρ X) : WeightS hb (Us hb l) ρ X φ := by
  have hpi := Real.pi_ne_zero
  have dA : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => (√(2 * y))⁻¹) (-(1 / (2 * √(2 * y)) * 2) / √(2 * y) ^ 2) y := fun y hy => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    have h2 := (Real.hasDerivAt_sqrt (x := 2 * y) (by positivity)).comp y h1
    exact h2.inv (Real.sqrt_ne_zero'.mpr (mul_pos two_pos hy))
  obtain ⟨A1, hA⟩ : ∃ A1, HasDerivAt (fun y => (√(2 * y))⁻¹) A1 (Y hb ρ X) := ⟨_, dA _ hY⟩
  have dB : HasDerivAt (fun y : ℝ => y⁻¹) (-(Y hb ρ X ^ 2)⁻¹) (Y hb ρ X) := hasDerivAt_inv hY.ne'
  have yr : HasDerivAt (fun s => Y hb s X) (-(hb / (24 * Real.pi))) ρ := by
    have := ((hasDerivAt_id ρ).const_mul (hb / (24 * Real.pi))).const_sub X
    simpa using this
  have yx : HasDerivAt (fun s => Y hb ρ s) 1 X := (hasDerivAt_id X).sub_const _
  have qr : HasDerivAt (fun s => Q hb l s φ) (-2 * (hb / (4 * Real.pi * l ^ 2)) + 6 * (hb / (4 * Real.pi * l ^ 2)) * (φ ^ 2 / (2 * l ^ 2))
      + 6 * (hb / (4 * Real.pi * l ^ 2)) ^ 2 * ρ) ρ := by
    have t : HasDerivAt (fun s : ℝ => hb * s / (4 * Real.pi * l ^ 2)) (hb / (4 * Real.pi * l ^ 2)) ρ := by
      have := ((hasDerivAt_id ρ).const_mul hb).div_const (4 * Real.pi * l ^ 2)
      simpa using this
    have := ((t.const_add (φ ^ 2 / (2 * l ^ 2))).const_mul 2).const_sub 1 |>.add
      ((((t.const_mul 6).mul_const (φ ^ 2 / (2 * l ^ 2))).const_add ((φ ^ 2 / (2 * l ^ 2)) ^ 2)).add ((t.pow 2).const_mul 3))
    refine this.congr_deriv ?_
    push_cast
    ring
  have qp : ∀ p : ℝ, HasDerivAt (fun p => Q hb l ρ p) (-2 * (p / l ^ 2) + p ^ 3 / l ^ 4 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (p / l ^ 2)) p := fun p => by
    have t : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * l ^ 2)) (p / l ^ 2) p := by
      have := (hasDerivAt_pow 2 p).div_const (2 * l ^ 2)
      refine this.congr_deriv ?_
      field_simp
      ring
    have := ((t.add_const (hb * ρ / (4 * Real.pi * l ^ 2))).const_mul 2).const_sub 1 |>.add
      (((t.pow 2).add (t.const_mul (6 * (hb * ρ / (4 * Real.pi * l ^ 2))))).add_const (3 * (hb * ρ / (4 * Real.pi * l ^ 2)) ^ 2))
    refine this.congr_deriv ?_
    push_cast
    field_simp
    ring
  have qpp : HasDerivAt (fun p => -2 * (p / l ^ 2) + p ^ 3 / l ^ 4 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (p / l ^ 2))
      (-2 * (1 / l ^ 2) + 3 * φ ^ 2 / l ^ 4 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (1 / l ^ 2)) φ := by
    have t : HasDerivAt (fun p : ℝ => p / l ^ 2) (1 / l ^ 2) φ := (hasDerivAt_id φ).div_const _
    have := ((t.const_mul (-2)).add ((hasDerivAt_pow 3 φ).div_const (l ^ 4))).add (t.const_mul (6 * (hb * ρ / (4 * Real.pi * l ^ 2))))
    refine this.congr_deriv ?_
    norm_num
  have ex : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * ρ)) ρ := by
    have := ((hasDerivAt_id ρ).const_mul 2).exp
    refine this.congr_deriv ?_
    simp [mul_comm]
  have eU : ∀ s x p, Us hb l s x p = Real.exp (2 * s) * ((√(2 * Y hb s x))⁻¹ * (-(1 / 2) + l ^ 2 / 4 * Q hb l s p * (Y hb s x)⁻¹)) := fun s x p => by
    unfold Us
    congr 3
    rw [div_eq_mul_inv, mul_inv]
    ring
  have d1 := ex.mul ((hA.comp ρ yr).mul (((qr.const_mul (l ^ 2 / 4)).mul (dB.comp ρ yr)).const_add (-(1 / 2))))
  have d2 := (((hA.comp X yx).mul (((dB.comp X yx).const_mul (l ^ 2 / 4 * Q hb l ρ φ)).const_add (-(1 / 2))))).const_mul (Real.exp (2 * ρ))
  have d3 : ∀ p, HasDerivAt (fun s => Us hb l ρ X s) (Real.exp (2 * ρ) * ((√(2 * Y hb ρ X))⁻¹ *
      (l ^ 2 / 4 * (-2 * (p / l ^ 2) + p ^ 3 / l ^ 4 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (p / l ^ 2)) * (Y hb ρ X)⁻¹))) p := fun p => by
    rw [show (fun s => Us hb l ρ X s) = _ from funext fun s => eU ρ X s]
    exact ((((((qp p).const_mul (l ^ 2 / 4)).mul_const _).const_add _).const_mul _).const_mul _)
  have d4 : HasDerivAt (fun p => Real.exp (2 * ρ) * ((√(2 * Y hb ρ X))⁻¹ *
      (l ^ 2 / 4 * (-2 * (p / l ^ 2) + p ^ 3 / l ^ 4 + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (p / l ^ 2)) * (Y hb ρ X)⁻¹)))
      (Real.exp (2 * ρ) * ((√(2 * Y hb ρ X))⁻¹ * (l ^ 2 / 4 * (-2 * (1 / l ^ 2) + 3 * φ ^ 2 / l ^ 4
        + 6 * (hb * ρ / (4 * Real.pi * l ^ 2)) * (1 / l ^ 2)) * (Y hb ρ X)⁻¹))) φ :=
    (((qpp.const_mul (l ^ 2 / 4)).mul_const _).const_mul _).const_mul _
  have E1 : deriv (fun s => Us hb l s X φ) ρ = _ := (d1.congr_of_eventuallyEq (Eventually.of_forall fun s => eU s X φ)).deriv
  have E2 : deriv (fun s => Us hb l ρ s φ) X = _ := (d2.congr_of_eventuallyEq (Eventually.of_forall fun s => eU ρ s φ)).deriv
  have E3 : (fun p => deriv (fun s => Us hb l ρ X s) p) = _ := funext fun p => (d3 p).deriv
  unfold WeightS
  rw [E1, E2, E3, d4.deriv, eU]
  simp only [Function.comp]
  generalize (√(2 * Y hb ρ X))⁻¹ = S
  generalize Real.exp (2 * ρ) = e
  generalize Y hb ρ X = y at *
  have hy := hY.ne'
  field_simp
  ring

/-- ħ → 0 で古典の U になる -/
theorem us_limit (l ρ X W : ℝ) (hl : l ≠ 0) (hX : 0 < X) :
    Tendsto (fun hb => Us hb l ρ X (√2 * l * W)) (𝓝 0) (𝓝 (FreeField.Upot l ρ X W)) := by
  have hpi := Real.pi_ne_zero
  have y0 : Y 0 ρ X = X := by simp [Y]
  have cY : ContinuousAt (fun hb => Y hb ρ X) 0 := by unfold Y; fun_prop
  have cQ : ContinuousAt (fun hb => Q hb l ρ (√2 * l * W)) 0 := by unfold Q; fun_prop
  have c : ContinuousAt (fun hb => Us hb l ρ X (√2 * l * W)) 0 := by
    unfold Us
    refine continuousAt_const.mul (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul cY)).inv₀ ?_).mul
      (continuousAt_const.add ((continuousAt_const.mul cQ).div (continuousAt_const.mul cY) ?_)))
    · show √(2 * Y 0 ρ X) ≠ 0
      rw [y0]
      positivity
    · rw [y0]
      positivity
  have e : Us 0 l ρ X (√2 * l * W) = FreeField.Upot l ρ X W := by
    unfold Us FreeField.Upot
    have q : Q 0 l ρ (√2 * l * W) = (1 - W ^ 2) ^ 2 := by
      unfold Q
      have : (√2 * l * W) ^ 2 / (2 * l ^ 2) = W ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        field_simp
      rw [this]
      ring
    rw [y0, q, div_eq_mul_inv]
    ring
  rw [← e]
  exact c

end CFT.ShiftPot
