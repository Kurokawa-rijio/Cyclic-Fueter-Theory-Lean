/-
  XV.8 (a)(b) の古典の部分の後半：シンプレクティック形式と、拘束・ゲージの方向の同値。
  定義と拘束の線形化は `CapPhaseSpace`。
-/
import CFT.Quantum.CapPhaseSpace

set_option maxHeartbeats 3000000

open Real Set MeasureTheory
open CFT.DAlembert CFT.CapLinear CFT.Canon CFT.NeckIsometry

namespace CFT.CapPhase -- 再+

/-! ### 3. シンプレクティック形式とゲージの方向 -/

/-- 場の変分 δz = d/dε capS（定義） -/
noncomputable def dZ (l : ℝ) (A : V6) : Fld := fun k x =>
  ![l * (A 0 + A 1 * cos x), l * (A 0 + A 1 * cos x) * sin x, A 2 * sin x ^ 2, -(l * (A 3 + A 4 * cos x) * sin x ^ 2),
    -(2 * (l * (A 3 + A 4 * cos x)) * sin x), 2 * l ^ 2 * (A 5 * sin x ^ 2)] k

theorem dZ_is_deriv (l η : ℝ) (A : V6) (k : Fin 6) (x : ℝ) : HasDerivAt (fun e => capS l η A e k x) (dZ l A k x) 0 := by
  have h : ∀ a b : ℝ, HasDerivAt (fun e : ℝ => a + e * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hO := (h (cos η) (A 0 + A 1 * cos x)).const_mul l
  have hD := (h (-sin η) (A 3 + A 4 * cos x)).const_mul l
  fin_cases k
  · exact hO
  · exact hO.mul_const (sin x)
  · exact h (cos x) (A 2 * sin x ^ 2)
  · exact (hD.mul_const (sin x ^ 2)).neg
  · exact ((hD.const_mul 2).mul_const (sin x)).neg
  · have h5 := (h 0 (A 5 * sin x ^ 2)).const_mul (2 * l ^ 2)
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)
    show 2 * l ^ 2 * (e * (A 5 * sin x ^ 2)) = 2 * l ^ 2 * (0 + e * (A 5 * sin x ^ 2))
    rw [zero_add]

/-- シンプレクティック形式 ω(A, B) = ∫₀^π Σ (δ_A P δ_B Q − δ_B P δ_A Q) dχ（定義） -/
noncomputable def om6 (l : ℝ) (A B : V6) : ℝ :=
  ∫ x in (0 : ℝ)..π, ((dZ l A 3 x * dZ l B 0 x - dZ l B 3 x * dZ l A 0 x) + (dZ l A 4 x * dZ l B 1 x - dZ l B 4 x * dZ l A 1 x)
    + (dZ l A 5 x * dZ l B 2 x - dZ l B 5 x * dZ l A 2 x))

/-- 補題（中）：∫ sin²(a + b cos + c cos²) + d sin⁴ の値 -/
theorem trig_integral (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..π, (sin x ^ 2 * (a + b * cos x + c * cos x ^ 2) + d * sin x ^ 4)
      = a * (π / 2) + c * (π / 8) + d * (3 * π / 8) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) π, HasDerivAt (fun x => a * (x / 2 - sin x * cos x / 2) + b * (sin x ^ 3 / 3)
      + c * (x / 8 - sin x * cos x / 8 + sin x ^ 3 * cos x / 4)
      + d * (3 * x / 8 - 3 * (sin x * cos x) / 8 - sin x ^ 3 * cos x / 4))
      (sin x ^ 2 * (a + b * cos x + c * cos x ^ 2) + d * sin x ^ 4) x := by
    intro x _
    have hx := sin_sq_add_cos_sq x
    have h1 := (hasDerivAt_id' x)
    have h2 := (hasDerivAt_sin x).mul (hasDerivAt_cos x)
    have h3 := (hasDerivAt_sin x).pow 3
    have h4 := h3.mul (hasDerivAt_cos x)
    refine (((((h1.div_const 2).sub (h2.div_const 2)).const_mul a).add ((h3.div_const 3).const_mul b)).add
      (((((h1.div_const 8).sub (h2.div_const 8)).add (h4.div_const 4))).const_mul c) |>.add
      ((((h1.const_mul 3).div_const 8).sub ((h2.const_mul 3).div_const 8) |>.sub (h4.div_const 4)).const_mul d)).congr_deriv ?_
    norm_num
    linear_combination (-(a / 2) - c / 8 * (1 + 2 * sin x ^ 2) - d / 8 * (3 - 2 * sin x ^ 2) - d * sin x ^ 2) * hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sin_pi, cos_pi, sin_zero, cos_zero]
  ring

/-- 計算（中）：ω の値 -/
theorem om6_eq (l : ℝ) (A B : V6) : om6 l A B = π * l ^ 2 * (-(3 / 2) * (A 3 * B 0 - B 3 * A 0)
    - 3 / 8 * (A 4 * B 1 - B 4 * A 1) + 3 / 4 * (A 5 * B 2 - B 5 * A 2)) := by
  have h := trig_integral (-(3 * l ^ 2) * (A 3 * B 0 - B 3 * A 0))
    (-(3 * l ^ 2) * (A 3 * B 1 + A 4 * B 0 - B 3 * A 1 - B 4 * A 0)) (-(3 * l ^ 2) * (A 4 * B 1 - B 4 * A 1))
    (2 * l ^ 2 * (A 5 * B 2 - B 5 * A 2))
  unfold om6
  rw [show (π * l ^ 2 * (-(3 / 2) * (A 3 * B 0 - B 3 * A 0) - 3 / 8 * (A 4 * B 1 - B 4 * A 1)
    + 3 / 4 * (A 5 * B 2 - B 5 * A 2))) = _ from (by ring : _ = -(3 * l ^ 2) * (A 3 * B 0 - B 3 * A 0) * (π / 2)
      + -(3 * l ^ 2) * (A 4 * B 1 - B 4 * A 1) * (π / 8) + 2 * l ^ 2 * (A 5 * B 2 - B 5 * A 2) * (3 * π / 8)), ← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show ((-(l * (A 3 + A 4 * cos x) * sin x ^ 2)) * (l * (B 0 + B 1 * cos x))
      - (-(l * (B 3 + B 4 * cos x) * sin x ^ 2)) * (l * (A 0 + A 1 * cos x)))
    + ((-(2 * (l * (A 3 + A 4 * cos x)) * sin x)) * (l * (B 0 + B 1 * cos x) * sin x)
      - (-(2 * (l * (B 3 + B 4 * cos x)) * sin x)) * (l * (A 0 + A 1 * cos x) * sin x))
    + ((2 * l ^ 2 * (A 5 * sin x ^ 2)) * (B 2 * sin x ^ 2) - (2 * l ^ 2 * (B 5 * sin x ^ 2)) * (A 2 * sin x ^ 2)) = _
  ring

/-- ゲージの方向 aξ₀ + bξ₁ + gξ₂ の、時刻 η の切り口のデータ（定義） -/
noncomputable def gv (η a b g : ℝ) : V6 :=
  ![-a * sin η, b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η), -b * cos η + g * sin η,
    -a * cos η, -b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η)), b * sin η + g * cos η]

/-- 計算（中）：`gv` は、X.11 のゲージの方向 `modeF`・`modeW`（帽子を動かす三つの共形 Killing ベクトル場の作用）の切り口 -/
theorem gv_is_mode (η a b g x : ℝ) :
    modeF a b g (η, x) = gv η a b g 0 + gv η a b g 1 * cos x ∧ pE (modeF a b g) (η, x) = gv η a b g 3 + gv η a b g 4 * cos x ∧
    modeW b g (η, x) = gv η a b g 2 * sin x ^ 2 ∧ pE (modeW b g) (η, x) = gv η a b g 5 * sin x ^ 2 := by
  obtain ⟨-, -, h⟩ := mode_partials a b g
  obtain ⟨⟨h1, -⟩, h2, -⟩ := h η x
  refine ⟨?_, ?_, ?_, ?_⟩
  · show -a * sin η + b * (cos x * (cos η * cos η - sin η * sin η)) - g * (cos x * (2 * sin η * cos η))
      = -a * sin η + (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η)) * cos x
    ring
  · rw [h1]
    show _ = -a * cos η + (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * cos x
    ring
  · show -b * (cos η * (sin x * sin x)) + g * (sin η * (sin x * sin x)) = (-b * cos η + g * sin η) * sin x ^ 2
    ring
  · rw [h2]
    show _ = (b * sin η + g * cos η) * sin x ^ 2
    ring

/-- 線形化した拘束を重み (N, N^χ) = (Ωξ^η, ξ^χ)、ξ = aξ₀ + bξ₁ + gξ₂ で積分したもの（定義） -/
noncomputable def Cxi (l η a b g : ℝ) (A : V6) : ℝ :=
  ∫ x in (0 : ℝ)..π, (l * cos η * spanA a b g η x * deriv (fun e => Hd l (capS l η A e) x) 0
    + spanB b g η x * deriv (fun e => Kd (capS l η A e) x) 0)

/-- 定理（重）：積分した拘束はシンプレクティック形式に等しい：C_ξ[A] = ω(A, δ_ξ)。仮定：ℓ ≠ 0、cos η ≠ 0 -/
theorem Cxi_eq_om6 {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (a b g : ℝ) (A : V6) :
    Cxi l η a b g A = om6 l A (gv η a b g) := by
  have hη := cos_sq_add_sin_sq η
  have h := trig_integral (-(3 * l ^ 2) * a * K0 η A)
    (-(3 * l ^ 2) * (a * K1 η A + (b * sin η + g * cos η) * K0 η A)) (-(3 * l ^ 2) * (b * sin η + g * cos η) * K1 η A)
    (-(l ^ 2) * (b * cos η - g * sin η) * K2 η A)
  have e1 : Cxi l η a b g A = ∫ x in (0 : ℝ)..π, (sin x ^ 2 * (-(3 * l ^ 2) * a * K0 η A
      + -(3 * l ^ 2) * (a * K1 η A + (b * sin η + g * cos η) * K0 η A) * cos x
      + -(3 * l ^ 2) * (b * sin η + g * cos η) * K1 η A * cos x ^ 2) + -(l ^ 2) * (b * cos η - g * sin η) * K2 η A * sin x ^ 4) := by
    unfold Cxi
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ π := compl_mem_ae_iff.2 (measure_singleton π)
    filter_upwards [hne] with x hx hI
    rw [uIoc_of_le pi_pos.le] at hI
    have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hI.1 (lt_of_le_of_ne hI.2 hx)).ne'
    obtain ⟨h1, h2⟩ := constraints_linearized hl hc A hs
    rw [h1.deriv, h2.deriv]
    unfold spanA spanB
    field_simp
    ring
  rw [e1, h, om6_eq]
  show _ = π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
    - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
      - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
    + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2))
  unfold K0 K1 K2
  ring

/-- 定理（重）：拘束・三つの C_ξ・ゲージの方向の同値。仮定：ℓ ≠ 0、cos η ≠ 0。
    (1) すべての χ ∈ (0, π) で線形化した H、H_x が 0 (2) すべての ξ で C_ξ[A] = 0
    (3) ω についてゲージの方向と直交 (4) A はゲージの方向 -/
theorem constraint_iff_gauge {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) (A : V6) :
    ((∀ x ∈ Ioo 0 π, HasDerivAt (fun e => Hd l (capS l η A e) x) 0 0 ∧ HasDerivAt (fun e => Kd (capS l η A e) x) 0 0)
      ↔ ∃ a b g, A = gv η a b g) ∧
    ((∀ a b g, Cxi l η a b g A = 0) ↔ ∃ a b g, A = gv η a b g) ∧
    ((∀ a b g, om6 l A (gv η a b g) = 0) ↔ ∃ a b g, A = gv η a b g) := by
  have hη := cos_sq_add_sin_sq η
  have hpl : π * l ^ 2 ≠ 0 := mul_ne_zero pi_ne_zero (pow_ne_zero 2 hl)
  have kg : (K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0) → ∃ a b g, A = gv η a b g := by
    rintro ⟨k0, k1, k2⟩
    unfold K0 at k0
    unfold K1 at k1
    unfold K2 at k2
    refine ⟨-(sin η * A 0 + cos η * A 3), -cos η * A 2 + sin η * A 5, sin η * A 2 + cos η * A 5, ?_⟩
    funext i
    fin_cases i
    · show A 0 = -(-(sin η * A 0 + cos η * A 3)) * sin η
      linear_combination (cos η) * k0 - A 0 * hη
    · show A 1 = (-cos η * A 2 + sin η * A 5) * (cos η * cos η - sin η * sin η)
        - (sin η * A 2 + cos η * A 5) * (2 * sin η * cos η)
      linear_combination (cos η / 2) * k1 + (sin η / 2) * k2 + (-A 1 + cos η * A 2 + sin η * A 5) * hη
    · show A 2 = -(-cos η * A 2 + sin η * A 5) * cos η + (sin η * A 2 + cos η * A 5) * sin η
      linear_combination (-A 2) * hη
    · show A 3 = -(-(sin η * A 0 + cos η * A 3)) * cos η
      linear_combination (-sin η) * k0 - A 3 * hη
    · show A 4 = -(-cos η * A 2 + sin η * A 5) * (4 * (sin η * cos η))
        - (sin η * A 2 + cos η * A 5) * (2 * (cos η * cos η - sin η * sin η))
      linear_combination (-sin η) * k1 + (cos η) * k2 + (-A 4 - 2 * sin η * A 2 + 2 * cos η * A 5) * hη
    · show A 5 = (-cos η * A 2 + sin η * A 5) * sin η + (sin η * A 2 + cos η * A 5) * cos η
      linear_combination (-A 5) * hη
  have gk : (∃ a b g, A = gv η a b g) → K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0 := by
    rintro ⟨a, b, g, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show cos η * (-a * sin η) - sin η * (-a * cos η) = 0
      ring
    · show 2 * cos η * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        - sin η * (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) + 2 * (-b * cos η + g * sin η) = 0
      linear_combination (2 * b * cos η - 2 * g * sin η) * hη
    · show 2 * sin η * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        + cos η * (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) + 2 * (b * sin η + g * cos η) = 0
      linear_combination (-2 * b * sin η - 2 * g * cos η) * hη
  have ok : (∀ a b g, om6 l A (gv η a b g) = 0) → K0 η A = 0 ∧ K1 η A = 0 ∧ K2 η A = 0 := by
    intro h
    have v : ∀ a b g, om6 l A (gv η a b g) = π * l ^ 2 * (-(3 / 2) * a * K0 η A
        - 3 / 8 * ((b * sin η + g * cos η) * K1 η A + (b * cos η - g * sin η) * K2 η A)) := by
      intro a b g
      rw [om6_eq]
      show π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
        - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
          - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
        + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2)) = _
      unfold K0 K1 K2
      ring
    have z : ∀ a b g, -(3 / 2) * a * K0 η A
        - 3 / 8 * ((b * sin η + g * cos η) * K1 η A + (b * cos η - g * sin η) * K2 η A) = 0 := fun a b g =>
      (mul_eq_zero.1 ((v a b g).symm.trans (h a b g))).resolve_left hpl
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(2 / 3)) * z 1 0 0
    · linear_combination (-(8 / 3)) * z 0 (sin η) (cos η) - K1 η A * hη
    · linear_combination (-(8 / 3)) * z 0 (cos η) (-sin η) - K2 η A * hη
  have go : (∃ a b g, A = gv η a b g) → ∀ a b g, om6 l A (gv η a b g) = 0 := by
    intro h a b g
    obtain ⟨k0, k1, k2⟩ := gk h
    unfold K0 at k0
    unfold K1 at k1
    unfold K2 at k2
    rw [om6_eq]
    show π * l ^ 2 * (-(3 / 2) * (A 3 * (-a * sin η) - (-a * cos η) * A 0)
      - 3 / 8 * (A 4 * (b * (cos η * cos η - sin η * sin η) - g * (2 * sin η * cos η))
        - (-b * (4 * (sin η * cos η)) - g * (2 * (cos η * cos η - sin η * sin η))) * A 1)
      + 3 / 4 * (A 5 * (-b * cos η + g * sin η) - (b * sin η + g * cos η) * A 2)) = 0
    linear_combination (π * l ^ 2 * (-(3 / 2) * a)) * k0 + (π * l ^ 2 * (-(3 / 8)) * (b * sin η + g * cos η)) * k1
      + (π * l ^ 2 * (-(3 / 8)) * (b * cos η - g * sin η)) * k2
  refine ⟨⟨fun h => kg ?_, fun h x hx => ?_⟩, ⟨fun h => kg (ok fun a b g => ?_), fun h a b g => ?_⟩,
    ⟨fun h => kg (ok h), go⟩⟩
  · have key : ∀ x ∈ Ioo 0 π, K0 η A + cos x * K1 η A = 0 ∧ K2 η A = 0 := by
      intro x hx
      have hs : sin x ≠ 0 := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
      obtain ⟨h1, h2⟩ := constraints_linearized hl hc A hs
      have u1 := h1.unique (h x hx).1
      have u2 := h2.unique (h x hx).2
      refine ⟨(mul_eq_zero.1 u1).resolve_left (neg_ne_zero.2 (div_ne_zero ?_ hc)), (mul_eq_zero.1 u2).resolve_left
        (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 3 hs)))⟩
      exact mul_ne_zero (mul_ne_zero three_ne_zero hl) (pow_ne_zero 2 hs)
    have a1 := (key (π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    have a2 := (key (π / 3) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1
    rw [cos_pi_div_two, zero_mul, add_zero] at a1
    rw [cos_pi_div_three, a1.1, zero_add] at a2
    exact ⟨a1.1, (mul_eq_zero.1 a2).resolve_left (by norm_num), a1.2⟩
  · obtain ⟨k0, k1, k2⟩ := gk h
    obtain ⟨h1, h2⟩ := constraints_linearized hl hc A (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    rw [k0, k1, mul_zero, add_zero, mul_zero] at h1
    rw [k2, mul_zero] at h2
    exact ⟨h1, h2⟩
  · rw [← Cxi_eq_om6 hl hc]
    exact h a b g
  · rw [Cxi_eq_om6 hl hc]
    exact go h a b g

/-- ゲージの方向は 3 次元で、互いに ω で直交し、ω は 6 次元の上で非退化（定理・中）。
    だから拘束面をゲージで割った空間は 1 点 -/
theorem gauge_lagrangian {l η : ℝ} (hl : l ≠ 0) (hc : cos η ≠ 0) :
    (∀ a b g, gv η a b g = 0 → a = 0 ∧ b = 0 ∧ g = 0) ∧
    (∀ a b g a' b' g', om6 l (gv η a b g) (gv η a' b' g') = 0) ∧
    (∀ A : V6, (∀ B, om6 l A B = 0) → A = 0) := by
  have hη := cos_sq_add_sin_sq η
  have hpl : π * l ^ 2 ≠ 0 := mul_ne_zero pi_ne_zero (pow_ne_zero 2 hl)
  refine ⟨fun a b g h => ?_, fun a b g => ?_, fun A h => ?_⟩
  · have h0 : -a * sin η = 0 := congrFun h 0
    have h3 : -a * cos η = 0 := congrFun h 3
    have h2 : -b * cos η + g * sin η = 0 := congrFun h 2
    have h5 : b * sin η + g * cos η = 0 := congrFun h 5
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-sin η) * h0 - (cos η) * h3 - a * hη
    · linear_combination (-cos η) * h2 + (sin η) * h5 - b * hη
    · linear_combination (sin η) * h2 + (cos η) * h5 - g * hη
  · exact (constraint_iff_gauge hl hc (gv η a b g)).2.2.2 ⟨a, b, g, rfl⟩
  · have v : ∀ B : V6, -(3 / 2) * (A 3 * B 0 - B 3 * A 0) - 3 / 8 * (A 4 * B 1 - B 4 * A 1)
        + 3 / 4 * (A 5 * B 2 - B 5 * A 2) = 0 := fun B =>
      (mul_eq_zero.1 ((om6_eq l A B).symm.trans (h B))).resolve_left hpl
    funext i
    fin_cases i
    · have k : -(3 / 2) * (A 3 * 0 - 1 * A 0) - 3 / 8 * (A 4 * 0 - 0 * A 1)
        + 3 / 4 * (A 5 * 0 - 0 * A 2) = 0 := v ![0, 0, 0, 1, 0, 0]
      show A 0 = 0
      linarith
    · have k : -(3 / 2) * (A 3 * 0 - 0 * A 0) - 3 / 8 * (A 4 * 0 - 1 * A 1)
        + 3 / 4 * (A 5 * 0 - 0 * A 2) = 0 := v ![0, 0, 0, 0, 1, 0]
      show A 1 = 0
      linarith
    · have k : -(3 / 2) * (A 3 * 0 - 0 * A 0) - 3 / 8 * (A 4 * 0 - 0 * A 1)
        + 3 / 4 * (A 5 * 0 - 1 * A 2) = 0 := v ![0, 0, 0, 0, 0, 1]
      show A 2 = 0
      linarith
    · have k : -(3 / 2) * (A 3 * 1 - 0 * A 0) - 3 / 8 * (A 4 * 0 - 0 * A 1)
        + 3 / 4 * (A 5 * 0 - 0 * A 2) = 0 := v ![1, 0, 0, 0, 0, 0]
      show A 3 = 0
      linarith
    · have k : -(3 / 2) * (A 3 * 0 - 0 * A 0) - 3 / 8 * (A 4 * 1 - 0 * A 1)
        + 3 / 4 * (A 5 * 0 - 0 * A 2) = 0 := v ![0, 1, 0, 0, 0, 0]
      show A 4 = 0
      linarith
    · have k : -(3 / 2) * (A 3 * 0 - 0 * A 0) - 3 / 8 * (A 4 * 0 - 0 * A 1)
        + 3 / 4 * (A 5 * 1 - 0 * A 2) = 0 := v ![0, 0, 1, 0, 0, 0]
      show A 5 = 0
      linarith

end CFT.CapPhase
