/-
  鍵 K5（XI.6）：負の宇宙定数の空間で、自由エネルギーと温度の式を方程式と作用から導く。

  * 静的球対称な計量で G_ij + Λg_ij = 0（16 成分）⇔ 1/A² = 1 − 2m/r − Λr²/3、NA = 定数。
    遠方の半径 L は Λ = −3/L² で決まり、f = 1 − 2m/r + r²/L²。
  * 地平線の半径 h：m = h(1 + h²/L²)/2。Euclid の計量で、円周 β√f の、固有の長さあたりの
    増え方が地平線で 2π になる（円錐の特異点がない）⇔ β = 4πh/(1 + 3h²/L²)。
  * Euclid の作用 −(1/16πG)∫√g(R − 2Λ) − (1/8πG)∮√h K を r = R で切り、同じ境界の計量をもつ
    m = 0 の空間の作用を引くと、R → ∞ で βF、F = (h/4G)(1 − h²/L²) に近づく。
  * I = βF から dI = (m/G)dβ、β·m/G − I = πh²/G（面積/4G）。

  L が何から生じるか（量子応力の働き）は、ここでは扱わない。
-/
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Spherical.OmegaLastItems
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace CFT.HawkingPage

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.QuarticMaxwell Real Set Filter Topology

/-! ### 静的な解に共通の微分の関係 -/

/-- 共通の補題（中）：r > a で 1/A² = φ、NA = C のとき、N, A の微分は φ の微分で書ける。
    仮定：N, A は微分できて零でなく、N は 2 回微分でき、φ′ = φ1、φ1′ = φ2 -/
theorem lapse_jets (a C : ℝ) (N A φ φ1 φ2 : ℝ → ℝ)
    (hN0 : ∀ r, a < r → N r ≠ 0) (hA0 : ∀ r, a < r → A r ≠ 0)
    (hN : ∀ r, a < r → DifferentiableAt ℝ N r) (hA : ∀ r, a < r → DifferentiableAt ℝ A r)
    (hN' : ∀ r, a < r → DifferentiableAt ℝ (deriv N) r)
    (h1 : ∀ r, a < r → HasDerivAt φ (φ1 r) r) (h2 : ∀ r, a < r → HasDerivAt φ1 (φ2 r) r)
    (hf : ∀ r, a < r → ((A r) ^ 2)⁻¹ = φ r ∧ N r * A r = C) (r : ℝ) (hr : a < r) :
    (A r) ^ 2 * φ r = 1 ∧ deriv N r = N r * (A r) ^ 2 * φ1 r / 2 ∧
      deriv A r = -((A r) ^ 3 * φ1 r) / 2 ∧
      deriv (deriv N) r = N r * (A r) ^ 2 * φ2 r / 2 - N r * (A r) ^ 4 * φ1 r ^ 2 / 4 := by
  have hA2 : ∀ r, a < r → (A r) ^ 2 * φ r = 1 := fun r hr => by
    rw [← (hf r hr).1]; exact mul_inv_cancel₀ (pow_ne_zero 2 (hA0 r hr))
  have hNN : ∀ r, a < r → N r * N r = C ^ 2 * φ r := fun r hr => by
    rw [← (hf r hr).2]
    linear_combination (-(N r) ^ 2) * hA2 r hr
  have hev : ∀ r, a < r → ∀ᶠ x in 𝓝 r, a < x := fun r hr => Ioi_mem_nhds hr
  have hd1 : ∀ r, a < r → deriv N r * N r + N r * deriv N r = C ^ 2 * φ1 r := by
    intro r hr
    have k1 := (hN r hr).hasDerivAt.mul (hN r hr).hasDerivAt
    have k2 := ((h1 r hr).const_mul (C ^ 2)).congr_of_eventuallyEq
      (f₁ := fun x => N x * N x) ((hev r hr).mono fun x hx => hNN x hx)
    exact k1.unique k2
  have hd2 : deriv N r * deriv N r + N r * deriv (deriv N) r = C ^ 2 * φ2 r / 2 := by
    have k1 := (hN r hr).hasDerivAt.mul (hN' r hr).hasDerivAt
    have k2 := (((h2 r hr).const_mul (C ^ 2)).div_const 2).congr_of_eventuallyEq
      (f₁ := fun x => N x * deriv N x) ((hev r hr).mono fun x hx => by
        show N x * deriv N x = C ^ 2 * φ1 x / 2
        linear_combination (hd1 x hx) / 2)
    exact k1.unique k2
  have hdA : deriv N r * A r + N r * deriv A r = 0 := by
    have k1 := (hN r hr).hasDerivAt.mul (hA r hr).hasDerivAt
    have k2 := (hasDerivAt_const r C).congr_of_eventuallyEq
      (f₁ := fun x => N x * A x) ((hev r hr).mono fun x hx => (hf x hx).2)
    exact k1.unique k2
  have hn := hN0 r hr
  have hC : C ^ 2 = (N r) ^ 2 * (A r) ^ 2 := by rw [← (hf r hr).2]; ring1
  have e1 : deriv N r = N r * (A r) ^ 2 * φ1 r / 2 := by
    refine mul_left_cancel₀ hn ?_
    have h := hd1 r hr
    rw [hC] at h
    linear_combination h / 2
  refine ⟨hA2 r hr, e1, ?_, ?_⟩
  · refine mul_left_cancel₀ hn ?_
    rw [e1] at hdA
    linear_combination hdA
  · refine mul_left_cancel₀ hn ?_
    rw [hC, e1] at hd2
    linear_combination hd2

/-! ### 宇宙定数のある Einstein 方程式 -/

/-- f(r) = 1 − 2m/r − Λr²/3（定義） -/
noncomputable def lamF (m Λ r : ℝ) : ℝ := 1 - 2 * m / r - Λ * r ^ 2 / 3

/-- f′ の式（定義） -/
noncomputable def lamF1 (m Λ r : ℝ) : ℝ := 2 * m / r ^ 2 - 2 * Λ * r / 3

/-- f″ の式（定義） -/
noncomputable def lamF2 (m Λ r : ℝ) : ℝ := -(4 * m / r ^ 3) - 2 * Λ / 3

/-- 計算（軽）：f′。仮定：r ≠ 0 -/
theorem lamF_deriv (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (lamF m Λ) (lamF1 m Λ r) r := by
  have h1 := inv_pow_deriv (2 * m) 0 hr
  have h2 := ((hasDerivAt_pow 2 r).const_mul Λ).div_const 3
  have hf : lamF m Λ = fun x : ℝ => 1 - 2 * m / x ^ (0 + 1) - Λ * x ^ 2 / 3 := by
    funext x
    simp only [lamF, zero_add, pow_one]
  rw [hf]
  refine ((h1.const_sub 1).sub h2).congr_deriv ?_
  unfold lamF1
  norm_num
  ring1

/-- 計算（軽）：f″。仮定：r ≠ 0 -/
theorem lamF1_deriv (m Λ : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (lamF1 m Λ) (lamF2 m Λ r) r := by
  have h1 := inv_pow_deriv (2 * m) 1 hr
  have h2 := ((hasDerivAt_id' r).const_mul (2 * Λ)).div_const 3
  refine (h1.sub h2).congr_deriv ?_
  unfold lamF2
  norm_num
  ring1

/-- r > a での宇宙定数つきの真空の Einstein 方程式 G_ij + Λg_ij = 0 の全成分（定義） -/
def SolvesLam (Λ : ℝ) (N A : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ r, a < r → ∀ θ : ℝ, sin θ ≠ 0 → ∀ i j : Fin 4,
    einF N A r (sin θ) (cos θ) i j + Λ * diagMetric (sphH (N r) (A r) r (sin θ)) i j = 0

/-- 補題（軽）：8π·(−Λ/8π) = −Λ -/
theorem vac_energy (Λ : ℝ) : 8 * π * 1 * (-(Λ / (8 * π))) = -Λ := by
  have := pi_ne_zero
  field_simp
  ring1

/-- 宇宙定数つきの解（定理・重）：G_ij + Λg_ij = 0 の 16 成分 ⇔ 1/A² = 1 − 2m/r − Λr²/3、NA = 定数。
    仮定：a ≥ 0、r > a で N, A は零でなく微分でき、N は 2 回微分できる -/
theorem lam_iff (Λ a : ℝ) (ha : 0 ≤ a) (N A : ℝ → ℝ)
    (hN0 : ∀ r, a < r → N r ≠ 0) (hA0 : ∀ r, a < r → A r ≠ 0)
    (hN : ∀ r, a < r → DifferentiableAt ℝ N r) (hA : ∀ r, a < r → DifferentiableAt ℝ A r)
    (hN' : ∀ r, a < r → DifferentiableAt ℝ (deriv N) r) :
    SolvesLam Λ N A a ↔ ∃ m C : ℝ, C ≠ 0 ∧ ∀ r, a < r →
      ((A r) ^ 2)⁻¹ = lamF m Λ r ∧ N r * A r = C := by
  have hr0 : ∀ r, a < r → r ≠ 0 := fun r hr => (lt_of_le_of_lt ha hr).ne'
  have hv := vac_energy Λ
  generalize -(Λ / (8 * π)) = v at hv
  constructor
  · intro hS
    have hsin : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
    have hcomp : ∀ r, a < r → ∀ i j : Fin 4,
        einTab (N r) (A r) r (sin (π / 2)) (deriv N r) (deriv A r) (deriv (deriv N) r) i j
          + Λ * diagMetric (sphH (N r) (A r) r (sin (π / 2))) i j = 0 := by
      intro r hr i j
      have h := hS r hr (π / 2) hsin i j
      unfold einF at h
      rw [einsteinOf_sphJet (hN := hN0 r hr) (hA := hA0 r hr) (hR := hr0 r hr) (hs := hsin),
        einSph_static] at h
      exact h
    have htt : ∀ r, a < r → (A r) ^ 3 - A r + 2 * deriv A r * r
        = -(8 * π * 1) * v * (A r) ^ 3 * r ^ 2 := fun r hr => by
      refine tt_reduce 1 (N r) (A r) r (deriv A r) v (hN0 r hr) (hA0 r hr) (hr0 r hr) ?_
      have h : ((A r) ^ 3 * (N r) ^ 2 - A r * (N r) ^ 2 + 2 * deriv A r * (N r) ^ 2 * r)
          / ((A r) ^ 3 * r ^ 2) + Λ * -(N r) ^ 2 = 0 := hcomp r hr 0 0
      linear_combination h + (N r) ^ 2 * hv
    have hrr : ∀ r, a < r → -((A r) ^ 2 * N r) + N r + 2 * deriv N r * r
        = 8 * π * 1 * (A r) ^ 2 * v * N r * r ^ 2 := fun r hr => by
      refine rr_reduce 1 (N r) (A r) r (deriv N r) v (hN0 r hr) (hr0 r hr) ?_
      have h : -((A r) ^ 2 * (N r) ^ 3 - (N r) ^ 3 - 2 * (N r) ^ 2 * deriv N r * r)
          / ((N r) ^ 3 * r ^ 2) + Λ * (A r) ^ 2 = 0 := hcomp r hr 1 1
      linear_combination h - (A r) ^ 2 * hv
    have hNA : ∀ r, a < r → HasDerivAt (fun x => N x * A x) 0 r := fun r hr =>
      ((hN r hr).hasDerivAt.mul (hA r hr).hasDerivAt).congr_deriv
        (lapse_reduce 1 (N r) (A r) r (deriv N r) (deriv A r) v (hr0 r hr) (htt r hr) (hrr r hr))
    have hu : ∀ r, a < r → HasDerivAt
        (fun x => x * (1 - (A x * A x)⁻¹) - Λ * x ^ 3 / 3) 0 r := by
      intro r hr
      have hA2 := (hA r hr).hasDerivAt.mul (hA r hr).hasDerivAt
      have hAA : A r * A r ≠ 0 := mul_ne_zero (hA0 r hr) (hA0 r hr)
      have h2 := ((hasDerivAt_id' r).mul ((hA2.inv hAA).const_sub 1)).sub
        (((hasDerivAt_pow 3 r).const_mul Λ).div_const 3)
      refine h2.congr_deriv ?_
      have ht := htt r hr
      have hA3 : (A r) ^ 3 * ((A r) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 (hA0 r hr))
      have e1 : 1 * (1 - (A r * A r)⁻¹)
          + r * -(-(deriv A r * A r + A r * deriv A r) / (A r * A r) ^ 2)
          = ((A r) ^ 3 - A r + 2 * deriv A r * r) * ((A r) ^ 3)⁻¹ := by
        have hAr := hA0 r hr
        field_simp
        ring1
      have e2 : -(8 * π * 1) * v * (A r) ^ 3 * r ^ 2 * ((A r) ^ 3)⁻¹ = Λ * r ^ 2 := by
        linear_combination (-(8 * π * 1) * v * r ^ 2) * hA3 - r ^ 2 * hv
      rw [ht, e2] at e1
      show 1 * (1 - (A r * A r)⁻¹) + r * -(-(deriv A r * A r + A r * deriv A r) / (A r * A r) ^ 2)
        - Λ * (((3 : ℕ) : ℝ) * r ^ (3 - 1)) / 3 = 0
      rw [e1]
      norm_num
      ring1
    have ha1 : a < a + 1 := by linarith
    refine ⟨((a + 1) * (1 - (A (a + 1) * A (a + 1))⁻¹) - Λ * (a + 1) ^ 3 / 3) / 2,
      N (a + 1) * A (a + 1), mul_ne_zero (hN0 _ ha1) (hA0 _ ha1),
      fun r hr => ⟨?_, const_on_Ioi hNA hr ha1⟩⟩
    have hc := const_on_Ioi hu hr ha1
    beta_reduce at hc
    rw [← hc, pow_two]
    generalize (A r * A r)⁻¹ = x
    have hr' := hr0 r hr
    unfold lamF
    field_simp
    ring1
  · rintro ⟨m, C, _, hf⟩ r hr θ hθ i j
    have hr' := hr0 r hr
    obtain ⟨hφ, e1, eA, e2⟩ := lapse_jets a C N A (lamF m Λ) (lamF1 m Λ) (lamF2 m Λ) hN0 hA0 hN hA hN'
      (fun r hr => lamF_deriv m Λ (hr0 r hr)) (fun r hr => lamF1_deriv m Λ (hr0 r hr)) hf r hr
    have ode : 1 - lamF m Λ r - r * lamF1 m Λ r = -(8 * π * 1) * v * r ^ 2 := by
      have : -(8 * π * 1) * v * r ^ 2 = Λ * r ^ 2 := by linear_combination (-r ^ 2) * hv
      rw [this]
      unfold lamF lamF1
      field_simp
      ring1
    have ang : r ^ 2 * lamF2 m Λ r / 2 + r * lamF1 m Λ r = 8 * π * 1 * (r ^ 2 * v) := by
      have : 8 * π * 1 * (r ^ 2 * v) = -(Λ * r ^ 2) := by linear_combination r ^ 2 * hv
      rw [this]
      unfold lamF1 lamF2
      field_simp
      ring1
    obtain ⟨c0, c1, c2⟩ := components_of_profile 1 (N r) (A r) r (deriv N r) (deriv A r)
      (deriv (deriv N) r) (lamF m Λ r) (lamF1 m Λ r) (lamF2 m Λ r) v (r ^ 2 * v)
      (hN0 r hr) (hA0 r hr) hr' hφ e1 eA e2 ode ang
    unfold einF
    rw [einsteinOf_sphJet (hN := hN0 r hr) (hA := hA0 r hr) (hR := hr') (hs := hθ), einSph_static]
    have z : (0 : ℝ) + Λ * 0 = 0 := by ring1
    have k0 : (A r ^ 3 * N r ^ 2 - A r * N r ^ 2 + 2 * deriv A r * N r ^ 2 * r) / (A r ^ 3 * r ^ 2)
        + Λ * -N r ^ 2 = 0 := by rw [c0]; linear_combination (-(N r) ^ 2) * hv
    have k1 : -(A r ^ 2 * N r ^ 3 - N r ^ 3 - 2 * N r ^ 2 * deriv N r * r) / (N r ^ 3 * r ^ 2)
        + Λ * A r ^ 2 = 0 := by rw [c1]; linear_combination (A r) ^ 2 * hv
    have k2 : r * (A r * N r ^ 2 * deriv N r + A r * N r ^ 2 * deriv (deriv N) r * r
        - deriv A r * N r ^ 3 - deriv A r * N r ^ 2 * deriv N r * r) / (A r ^ 3 * N r ^ 3)
        + Λ * r ^ 2 = 0 := by rw [c2]; linear_combination r ^ 2 * hv
    have k3 : sin θ ^ 2 * (r * (A r * N r ^ 2 * deriv N r + A r * N r ^ 2 * deriv (deriv N) r * r
        - deriv A r * N r ^ 3 - deriv A r * N r ^ 2 * deriv N r * r) / (A r ^ 3 * N r ^ 3))
        + Λ * (r ^ 2 * sin θ ^ 2) = 0 := by linear_combination sin θ ^ 2 * k2
    fin_cases i <;> fin_cases j
    exacts [k0, z, z, z, z, k1, z, z, z, z, k2, z, z, z, z, k3]

/-- 補題（中）：f > 0 の範囲では N = √f、A = 1/√f が実際に解。仮定：a ≥ 0 -/
theorem sqrt_solvesLam (m Λ a : ℝ) (ha : 0 ≤ a) (hpos : ∀ r, a < r → 0 < lamF m Λ r) :
    SolvesLam Λ (fun r => √(lamF m Λ r)) (fun r => (√(lamF m Λ r))⁻¹) a := by
  have hr0 : ∀ r, a < r → r ≠ 0 := fun r hr => (lt_of_le_of_lt ha hr).ne'
  have hs0 : ∀ r, a < r → √(lamF m Λ r) ≠ 0 := fun r hr => (sqrt_pos.2 (hpos r hr)).ne'
  have hd : ∀ r, a < r → HasDerivAt (fun r => √(lamF m Λ r))
      (lamF1 m Λ r / (2 * √(lamF m Λ r))) r := fun r hr =>
    (lamF_deriv m Λ (hr0 r hr)).sqrt (hpos r hr).ne'
  refine (lam_iff Λ a ha _ _ hs0 (fun r hr => inv_ne_zero (hs0 r hr))
    (fun r hr => (hd r hr).differentiableAt)
    (fun r hr => ((hd r hr).inv (hs0 r hr)).differentiableAt) ?_).2
    ⟨m, 1, one_ne_zero, fun r hr => ⟨?_, mul_inv_cancel₀ (hs0 r hr)⟩⟩
  · intro r hr
    have hq := (lamF1_deriv m Λ (hr0 r hr)).div ((hd r hr).const_mul 2)
      (mul_ne_zero two_ne_zero (hs0 r hr))
    have hev : (deriv fun r => √(lamF m Λ r)) =ᶠ[𝓝 r]
        fun r => lamF1 m Λ r / (2 * √(lamF m Λ r)) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact (hd x hx).deriv
    exact (hq.congr_of_eventuallyEq hev).differentiableAt
  · show ((√(lamF m Λ r))⁻¹ ^ 2)⁻¹ = _
    rw [inv_pow, inv_inv, sq_sqrt (hpos r hr).le]

/-! ### スカラー曲率 -/

/-- 実際の関数 N(r)、A(r) のスカラー曲率（定義） -/
noncomputable def scalF (N A : ℝ → ℝ) (r s c : ℝ) : ℝ :=
  scalarOf (diagInv (sphH (N r) (A r) r s)) (ricciOf
    (sphJet (N r) (A r) r s c 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).chr2
    (sphJet (N r) (A r) r s c 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).dchr2)

/-- 補題（中）：解の上ではスカラー曲率は 4Λ。仮定：r > a ≥ 0、N, A ≠ 0、sin θ ≠ 0 -/
theorem scal_of_solves {Λ a r θ : ℝ} {N A : ℝ → ℝ} (hS : SolvesLam Λ N A a) (hr : a < r) (ha : 0 ≤ a)
    (hN : N r ≠ 0) (hA : A r ≠ 0) (hθ : sin θ ≠ 0) :
    scalF N A r (sin θ) (cos θ) = 4 * Λ := by
  have hr' : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
  have hh : ∀ i, sphH (N r) (A r) r (sin θ) i ≠ 0 := by
    intro i
    fin_cases i
    exacts [neg_ne_zero.2 (pow_ne_zero 2 hN), pow_ne_zero 2 hA, pow_ne_zero 2 hr',
      mul_ne_zero (pow_ne_zero 2 hr') (pow_ne_zero 2 hθ)]
  have htr := scalarOf_einsteinOf_diagInv (sphH (N r) (A r) r (sin θ)) hh
    (sphJet (N r) (A r) r (sin θ) (cos θ) 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).chr2
    (sphJet (N r) (A r) r (sin θ) (cos θ) 0 (deriv N r) 0 (deriv A r) 0 1
      0 0 (deriv (deriv N) r) 0 0 (deriv (deriv A) r) 0 0 0).dchr2
  have hL : scalarOf (diagInv (sphH (N r) (A r) r (sin θ))) (einF N A r (sin θ) (cos θ)) = -4 * Λ := by
    rw [scalarOf_diagInv]
    have ht : ∀ i, (sphH (N r) (A r) r (sin θ) i)⁻¹ * einF N A r (sin θ) (cos θ) i i = -Λ := by
      intro i
      have h := hS r hr θ hθ i i
      rw [diagMetric_diag] at h
      have h' : einF N A r (sin θ) (cos θ) i i = -Λ * sphH (N r) (A r) r (sin θ) i := by
        linear_combination h
      rw [h', mul_comm, mul_assoc, mul_inv_cancel₀ (hh i), mul_one]
    simp only [ht]
    rw [Fin.sum_univ_four]
    ring1
  have hL' : (1 - ((4 : ℕ) : ℝ) / 2) * scalF N A r (sin θ) (cos θ) = -4 * Λ := htr.symm.trans hL
  norm_num at hL'
  linarith

/-! ### 地平線と温度 -/

/-- 計算（軽）：Λ = −3/L² では f = 1 − 2m/r + r²/L² -/
theorem lamF_ads (m L r : ℝ) : lamF m (-3 / L ^ 2) r = 1 - 2 * m / r + r ^ 2 / L ^ 2 := by
  unfold lamF; ring1

/-- 地平線の半径 h に対する質量 m = h(1 + h²/L²)/2（定義） -/
noncomputable def mOf (L h : ℝ) : ℝ := h * (1 + h ^ 2 / L ^ 2) / 2

/-- 計算（中）：f(h) = 0 ⇔ m = h(1 + h²/L²)/2。仮定：h ≠ 0 -/
theorem horizon_mass (m L : ℝ) {h : ℝ} (hh : h ≠ 0) : lamF m (-3 / L ^ 2) h = 0 ↔ m = mOf L h := by
  have e : lamF m (-3 / L ^ 2) h * h = 2 * (mOf L h - m) := by
    have h1 : 2 * m / h * h = 2 * m := div_mul_cancel₀ _ hh
    rw [lamF_ads]
    unfold mOf
    linear_combination -h1
  constructor
  · intro h0
    rw [h0, zero_mul] at e
    linarith
  · intro h0
    have h1 : 2 * (mOf L h - m) = 0 := by rw [h0]; ring1
    rw [h1] at e
    exact (mul_eq_zero.1 e).resolve_right hh

/-- 計算（中）：f(r) = (r − h)(1 + (r² + rh + h²)/L²)/r > 0（r > h）。仮定：L, h > 0 -/
theorem ads_pos {L h r : ℝ} (hL : 0 < L) (hh : 0 < h) (hr : h < r) :
    0 < lamF (mOf L h) (-3 / L ^ 2) r := by
  have hr0 : 0 < r := hh.trans hr
  have e : lamF (mOf L h) (-3 / L ^ 2) r
      = (r - h) * (1 + (r ^ 2 + r * h + h ^ 2) / L ^ 2) / r := by
    rw [lamF_ads]
    unfold mOf
    have := hr0.ne'
    have := hL.ne'
    field_simp
    ring1
  rw [e]
  exact div_pos (mul_pos (sub_pos.2 hr) (by positivity)) hr0

/-- 計算（軽）：f′(h) = (1 + 3h²/L²)/h。仮定：L, h ≠ 0 -/
theorem horizon_slope {L h : ℝ} (hL : L ≠ 0) (hh : h ≠ 0) :
    lamF1 (mOf L h) (-3 / L ^ 2) h = (1 + 3 * h ^ 2 / L ^ 2) / h := by
  unfold lamF1 mOf
  field_simp
  ring1

/-- 温度（定理・中）：Euclid の計量 f dτ² + dr²/f + … で、周期 β の円の長さ β√f の、固有の長さ
    ds = dr/√f あたりの増え方 √f·d(β√f)/dr が地平線で 2π になる（円錐の特異点がない）
    ⇔ β = 4πh/(1 + 3h²/L²)、つまり T = (1 + 3h²/L²)/(4πh)。仮定：L, h > 0 -/
theorem temperature_iff {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (β : ℝ) :
    Tendsto (fun r => √(lamF (mOf L h) (-3 / L ^ 2) r)
        * deriv (fun x => β * √(lamF (mOf L h) (-3 / L ^ 2) x)) r) (𝓝[>] h) (𝓝 (2 * π))
      ↔ β = 4 * π * h / (1 + 3 * h ^ 2 / L ^ 2) := by
  have hk : 0 < 1 + 3 * h ^ 2 / L ^ 2 := by positivity
  have hc : ContinuousAt (fun r => β * lamF1 (mOf L h) (-3 / L ^ 2) r / 2) h :=
    ((lamF1_deriv _ _ hh.ne').continuousAt.const_smul β).div_const 2
  have hlim : Tendsto (fun r => √(lamF (mOf L h) (-3 / L ^ 2) r)
        * deriv (fun x => β * √(lamF (mOf L h) (-3 / L ^ 2) x)) r) (𝓝[>] h)
      (𝓝 (β * ((1 + 3 * h ^ 2 / L ^ 2) / h) / 2)) := by
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi h))
    rw [horizon_slope hL.ne' hh.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : h < r := hr
    have hp := ads_pos hL hh hr'
    have hs := (sqrt_pos.2 hp).ne'
    rw [(((lamF_deriv (mOf L h) (-3 / L ^ 2) (hh.trans hr').ne').sqrt hp.ne').const_mul β).deriv]
    field_simp
    ring1
  have hkey : β * ((1 + 3 * h ^ 2 / L ^ 2) / h) / 2 = 2 * π
      ↔ β = 4 * π * h / (1 + 3 * h ^ 2 / L ^ 2) := by
    rw [eq_div_iff hk.ne', div_eq_iff two_ne_zero, mul_div_assoc', div_eq_iff hh.ne']
    constructor <;> intro h0 <;> linear_combination h0
  rw [← hkey]
  constructor
  · intro h2
    exact tendsto_nhds_unique hlim h2
  · intro h2
    rw [← h2]; exact hlim

/-! ### Euclid の作用 -/

/-- 体積の項（定義）：−(1/16πG)·β·(2π∫sin θ dθ)·∫(R − 2Λ)r²dr。Sc はスカラー曲率 -/
noncomputable def bulkI (G Λ β : ℝ) (Sc : ℝ → ℝ) (r0 R : ℝ) : ℝ :=
  -(1 / (16 * π * G)) * (β * (2 * π * ∫ θ in (0 : ℝ)..π, sin θ)) * ∫ r in r0..R, (Sc r - 2 * Λ) * r ^ 2

/-- 境界の項（定義）：−(1/8πG)·β·(2π∫sin θ dθ)·√f R²K、K = 2√f/R + f′/(2√f)。
    K が外曲率であることは `CFT.GHY.extrinsic_curvature` -/
noncomputable def bdryI (G β fR f1 R : ℝ) : ℝ :=
  -(1 / (8 * π * G)) * (β * (2 * π * ∫ θ in (0 : ℝ)..π, sin θ))
    * (√fR * R ^ 2 * (2 * √fR / R + f1 / (2 * √fR)))

/-- r = R で切り、m = 0 の空間（周期 β√(f/f₀)、同じ境界の計量）の作用を引いた作用（定義）。
    スカラー曲率は計量から計算したもの（sin θ = 1 で代表） -/
noncomputable def hpAction (G L h β R : ℝ) : ℝ :=
  (bulkI G (-3 / L ^ 2) β (fun r => scalF (fun x => √(lamF (mOf L h) (-3 / L ^ 2) x))
        (fun x => (√(lamF (mOf L h) (-3 / L ^ 2) x))⁻¹) r 1 0) h R
      + bdryI G β (lamF (mOf L h) (-3 / L ^ 2) R) (lamF1 (mOf L h) (-3 / L ^ 2) R) R)
    - (bulkI G (-3 / L ^ 2) (β * √(lamF (mOf L h) (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R))
          (fun r => scalF (fun x => √(lamF 0 (-3 / L ^ 2) x))
            (fun x => (√(lamF 0 (-3 / L ^ 2) x))⁻¹) r 1 0) 0 R
      + bdryI G (β * √(lamF (mOf L h) (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R))
          (lamF 0 (-3 / L ^ 2) R) (lamF1 0 (-3 / L ^ 2) R) R)

/-- 補題（中）：スカラー曲率が 4Λ のとき、体積の項は (β/2GL²)(R³ − r0³)。
    仮定：G, L ≠ 0、r0 ≤ R -/
theorem bulk_eval {G L β r0 R : ℝ} (hG : G ≠ 0) (hL : L ≠ 0) (hR : r0 ≤ R) (Sc : ℝ → ℝ)
    (hSc : ∀ r, r0 < r → Sc r = 4 * (-3 / L ^ 2)) :
    bulkI G (-3 / L ^ 2) β Sc r0 R = β / (2 * G * L ^ 2) * (R ^ 3 - r0 ^ 3) := by
  have hπ := pi_ne_zero
  have h1 : ∫ r in r0..R, (Sc r - 2 * (-3 / L ^ 2)) * r ^ 2
      = ∫ r in r0..R, (-6 / L ^ 2) * r ^ 2 := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    show (Sc r - 2 * (-3 / L ^ 2)) * r ^ 2 = (-6 / L ^ 2) * r ^ 2
    rw [hSc r hr.1]; ring1
  have h2 : ∫ r in r0..R, (-6 / L ^ 2) * r ^ 2 = (-6 / L ^ 2) * ((R ^ 3 - r0 ^ 3) / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h3 : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by
    rw [integral_sin, cos_zero, cos_pi]; norm_num
  unfold bulkI
  rw [h1, h2, h3]
  field_simp
  ring1

/-- 補題（中）：境界の項は −(β/2G)(2Rf + R²f′/2)。仮定：G, R ≠ 0、f > 0 -/
theorem bdry_eval {G β fR f1 R : ℝ} (hG : G ≠ 0) (hR : R ≠ 0) (hf : 0 < fR) :
    bdryI G β fR f1 R = -(β / (2 * G)) * (2 * R * fR + R ^ 2 * f1 / 2) := by
  have hπ := pi_ne_zero
  have hs : √fR ≠ 0 := (sqrt_pos.2 hf).ne'
  have hsq : √fR ^ 2 = fR := sq_sqrt hf.le
  have h3 : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by
    rw [integral_sin, cos_zero, cos_pi]; norm_num
  have key : ∀ t : ℝ, t ≠ 0 →
      t * R ^ 2 * (2 * t / R + f1 / (2 * t)) = 2 * R * t ^ 2 + R ^ 2 * f1 / 2 := by
    intro t ht
    field_simp
    ring1
  have h4 := key _ hs
  unfold bdryI
  rw [h3, h4, hsq]
  field_simp
  ring1

/-- 補題（中）：R³(1 − √(f/f₀)) → mL²（R → ∞）。仮定：L > 0 -/
theorem redshift_limit {m L : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hpos : ∀ᶠ R in atTop, 0 < lamF m (-3 / L ^ 2) R) :
    Tendsto (fun R : ℝ => R ^ 3 * (1 - √(lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R)))
      atTop (𝓝 (m * L ^ 2)) := by
  have hL2 : 0 < 1 / L ^ 2 := by positivity
  have hc : ContinuousAt (fun i : ℝ => 2 * m / (i ^ 2 + 1 / L ^ 2)
      / (1 + √(1 - 2 * m * i ^ 3 / (i ^ 2 + 1 / L ^ 2)))) 0 := by
    have hd : ContinuousAt (fun i : ℝ => i ^ 2 + 1 / L ^ 2) 0 := by fun_prop
    have hd0 : (0 : ℝ) ^ 2 + 1 / L ^ 2 ≠ 0 := by
      rw [zero_pow two_ne_zero, zero_add]; exact hL2.ne'
    have h1 : ContinuousAt (fun i : ℝ => 2 * m / (i ^ 2 + 1 / L ^ 2)) 0 :=
      continuousAt_const.div hd hd0
    have hn : ContinuousAt (fun i : ℝ => 2 * m * i ^ 3) 0 := by fun_prop
    have h2 : ContinuousAt (fun i : ℝ => 1 + √(1 - 2 * m * i ^ 3 / (i ^ 2 + 1 / L ^ 2))) 0 :=
      continuousAt_const.add
        (continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hn.div hd hd0)))
    exact h1.div h2 (by positivity)
  have hv : 2 * m / ((0 : ℝ) ^ 2 + 1 / L ^ 2)
      / (1 + √(1 - 2 * m * (0 : ℝ) ^ 3 / ((0 : ℝ) ^ 2 + 1 / L ^ 2))) = m * L ^ 2 := by
    have e : 1 - 2 * m * (0 : ℝ) ^ 3 / ((0 : ℝ) ^ 2 + 1 / L ^ 2) = 1 := by
      rw [zero_pow three_ne_zero, mul_zero, zero_div, sub_zero]
    rw [e, sqrt_one, zero_pow two_ne_zero, zero_add]
    have := hL.ne'
    field_simp
    ring1
  have ht := hc.tendsto
  rw [hv] at ht
  refine (ht.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with R hR hfR
  have hR' := hR.ne'
  have hf0 : lamF 0 (-3 / L ^ 2) R = R ^ 2 * (R⁻¹ ^ 2 + 1 / L ^ 2) := by
    rw [lamF_ads]
    have := hL.ne'
    field_simp
    ring1
  have hfm : lamF m (-3 / L ^ 2) R = lamF 0 (-3 / L ^ 2) R - 2 * m / R := by
    rw [lamF_ads, lamF_ads]; ring1
  have hden : 0 < R⁻¹ ^ 2 + 1 / L ^ 2 := by positivity
  have hf0p : 0 < lamF 0 (-3 / L ^ 2) R := by rw [hf0]; positivity
  have hrat : lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R
      = 1 - 2 * m * R⁻¹ ^ 3 / (R⁻¹ ^ 2 + 1 / L ^ 2) := by
    rw [hfm, sub_div, div_self hf0p.ne', hf0]
    congr 1
    rw [div_div, div_eq_div_iff (by positivity) hden.ne']
    have e : R⁻¹ ^ 3 * R ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR', one_pow]
    linear_combination (-2 * m * (R⁻¹ ^ 2 + 1 / L ^ 2)) * e
  show 2 * m / (R⁻¹ ^ 2 + 1 / L ^ 2) / (1 + √(1 - 2 * m * R⁻¹ ^ 3 / (R⁻¹ ^ 2 + 1 / L ^ 2)))
    = R ^ 3 * (1 - √(lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R))
  have hnn : 0 ≤ lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R := (div_pos hfR hf0p).le
  have hy2 := sq_sqrt hnn
  have hy0 := Real.sqrt_nonneg (lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R)
  rw [← hrat]
  generalize √(lamF m (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R) = y at hy2 hy0
  rw [hrat] at hy2
  have hy1 : 1 + y ≠ 0 := by linarith
  rw [div_eq_iff hy1, div_eq_iff hden.ne']
  have e : R⁻¹ ^ 3 * R ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR', one_pow]
  have h5 : 2 * m * R⁻¹ ^ 3 / (R⁻¹ ^ 2 + 1 / L ^ 2) * (R⁻¹ ^ 2 + 1 / L ^ 2) = 2 * m * R⁻¹ ^ 3 :=
    div_mul_cancel₀ _ hden.ne'
  linear_combination (-2 * m) * e + R ^ 3 * (R⁻¹ ^ 2 + 1 / L ^ 2) * hy2 - R ^ 3 * h5

/-- 自由エネルギー（定理・重）：背景を引いた Euclid の作用は、R → ∞ で βF、
    F = (h/4G)(1 − h²/L²) に近づく。仮定：G, L, h > 0。
    極限は β を任意にとっても成り立つが、β が `bOf L h` と違うときの円錐の特異点の寄与は含まない -/
theorem action_limit {G L h : ℝ} (hG : 0 < G) (hL : 0 < L) (hh : 0 < h) (β : ℝ) :
    Tendsto (hpAction G L h β) atTop (𝓝 (β * (h / (4 * G) * (1 - h ^ 2 / L ^ 2)))) := by
  have hm : 0 < mOf L h := by unfold mOf; positivity
  have hpos : ∀ r, h < r → 0 < lamF (mOf L h) (-3 / L ^ 2) r := fun r hr => ads_pos hL hh hr
  have hpos0 : ∀ r, 0 < r → 0 < lamF 0 (-3 / L ^ 2) r := fun r hr => by
    rw [lamF_ads, mul_zero, zero_div, sub_zero]; positivity
  have hsc : ∀ (m a : ℝ), 0 ≤ a → (∀ r, a < r → 0 < lamF m (-3 / L ^ 2) r) → ∀ r, a < r →
      scalF (fun x => √(lamF m (-3 / L ^ 2) x)) (fun x => (√(lamF m (-3 / L ^ 2) x))⁻¹) r 1 0
        = 4 * (-3 / L ^ 2) := by
    intro m a ha hp r hr
    have hs := (sqrt_pos.2 (hp r hr)).ne'
    have h := scal_of_solves (θ := π / 2) (sqrt_solvesLam m (-3 / L ^ 2) a ha hp) hr ha hs
      (inv_ne_zero hs) (by rw [sin_pi_div_two]; exact one_ne_zero)
    rwa [sin_pi_div_two, cos_pi_div_two] at h
  have hD := redshift_limit hL hm
    ((eventually_gt_atTop h).mono fun r hr => hpos r hr)
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun R : ℝ =>
      β / (2 * G * L ^ 2) * (R ^ 3 * (1 - √(lamF (mOf L h) (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R))
          - h ^ 3)
        - β / (2 * G) * (2 * (R ^ 3 * (1 - √(lamF (mOf L h) (-3 / L ^ 2) R
              / lamF 0 (-3 / L ^ 2) R))) * R⁻¹ ^ 2 - 3 * mOf L h
          + 3 * (R ^ 3 * (1 - √(lamF (mOf L h) (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R))) / L ^ 2))
      atTop (𝓝 (β / (2 * G * L ^ 2) * (mOf L h * L ^ 2 - h ^ 3)
        - β / (2 * G) * (2 * (mOf L h * L ^ 2) * 0 ^ 2 - 3 * mOf L h
          + 3 * (mOf L h * L ^ 2) / L ^ 2))) :=
    ((hD.sub_const (h ^ 3)).const_mul _).sub
      (((((hD.const_mul 2).mul (hi.pow 2)).sub_const _).add ((hD.const_mul 3).div_const _)).const_mul _)
  have hval : β / (2 * G * L ^ 2) * (mOf L h * L ^ 2 - h ^ 3)
        - β / (2 * G) * (2 * (mOf L h * L ^ 2) * 0 ^ 2 - 3 * mOf L h
          + 3 * (mOf L h * L ^ 2) / L ^ 2) = β * (h / (4 * G) * (1 - h ^ 2 / L ^ 2)) := by
    have := hL.ne'
    have := hG.ne'
    unfold mOf
    field_simp
    ring1
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop h] with R hR
  have hR0 : 0 < R := hh.trans hR
  have hR' := hR0.ne'
  unfold hpAction
  rw [bulk_eval hG.ne' hL.ne' hR.le _ (hsc (mOf L h) h hh.le hpos),
    bulk_eval hG.ne' hL.ne' hR0.le _ (hsc 0 0 le_rfl hpos0),
    bdry_eval hG.ne' hR' (hpos R hR), bdry_eval hG.ne' hR' (hpos0 R hR0)]
  generalize √(lamF (mOf L h) (-3 / L ^ 2) R / lamF 0 (-3 / L ^ 2) R) = y
  have e1 : 2 * R * lamF (mOf L h) (-3 / L ^ 2) R + R ^ 2 * lamF1 (mOf L h) (-3 / L ^ 2) R / 2
      = 2 * R - 3 * mOf L h + 3 * R ^ 3 / L ^ 2 := by
    unfold lamF lamF1
    have := hL.ne'
    field_simp
    ring1
  have e2 : 2 * R * lamF 0 (-3 / L ^ 2) R + R ^ 2 * lamF1 0 (-3 / L ^ 2) R / 2
      = 2 * R + 3 * R ^ 3 / L ^ 2 := by
    unfold lamF lamF1
    have := hL.ne'
    field_simp
    ring1
  rw [e1, e2]
  have := hL.ne'
  have := hG.ne'
  field_simp
  ring1

/-! ### 熱力学 -/

/-- 周期 β(h) = 4πh/(1 + 3h²/L²)（定義） -/
noncomputable def bOf (L h : ℝ) : ℝ := 4 * π * h / (1 + 3 * h ^ 2 / L ^ 2)

/-- 自由エネルギーの差 F(h) = (h/4G)(1 − h²/L²)（定義）。作用の極限であることは `action_limit` -/
noncomputable def fOf (G L h : ℝ) : ℝ := h / (4 * G) * (1 - h ^ 2 / L ^ 2)

/-- 熱力学（定理・中）：I = βF を h で動かすと dI = (m/G)dβ（エネルギーは m/G）、
    エントロピー β·m/G − I = πh²/G（面積 4πh² の 1/4G）。仮定：G, L > 0、h > 0 -/
theorem thermodynamics {G L h : ℝ} (hG : 0 < G) (hL : 0 < L) (hh : 0 < h) :
    ∃ b' : ℝ, HasDerivAt (bOf L) b' h ∧
      HasDerivAt (fun x => bOf L x * fOf G L x) (mOf L h / G * b') h ∧
      bOf L h * (mOf L h / G) - bOf L h * fOf G L h = 4 * π * h ^ 2 / (4 * G) := by
  have hk : 1 + 3 * h ^ 2 / L ^ 2 ≠ 0 := by positivity
  have hL' := hL.ne'
  have hG' := hG.ne'
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
    refine (hasDerivAt_pow 2 h).congr_deriv ?_
    norm_num
  have h1 : HasDerivAt (fun x : ℝ => 1 + 3 * x ^ 2 / L ^ 2) (3 * (2 * h) / L ^ 2) h :=
    ((hpow.const_mul 3).div_const (L ^ 2)).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 4 * π * x) (4 * π * 1) h := (hasDerivAt_id' h).const_mul (4 * π)
  have hb := h2.div h1 hk
  have h3 : HasDerivAt (fun x : ℝ => x / (4 * G)) (1 / (4 * G)) h := (hasDerivAt_id' h).div_const _
  have h4 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / L ^ 2) (-(2 * h / L ^ 2)) h :=
    (hpow.div_const (L ^ 2)).const_sub 1
  refine ⟨_, hb, (hb.mul (h3.mul h4)).congr_deriv ?_, ?_⟩
  · unfold mOf
    have hk2 : L ^ 2 + 3 * h ^ 2 ≠ 0 := by positivity
    field_simp
    ring1
  · unfold bOf mOf fOf
    have hk2 : L ^ 2 + 3 * h ^ 2 ≠ 0 := by positivity
    field_simp
    ring1

/-- XI.6 の組立て（定理・重）：Λ = −3/L² の空間で
    (1) 静的球対称な真空解は f = 1 − 2m/r + r²/L² だけ（16 成分）。
    (2) 地平線 h をもつ解は m = h(1 + h²/L²)/2 で、r > h で f > 0、実際に方程式をみたす。
    (3) 円錐の特異点がない ⇔ β = 4πh/(1 + 3h²/L²)、T = 1/β = (1 + 3h²/L²)/(4πh)。
    (4) 背景（m = 0）を引いた Euclid の作用 → βF、F = (h/4G)(1 − h²/L²)。
    (5) dI = (m/G)dβ、エントロピーは 4πh²/(4G)。
    (6) F < 0 ⇔ h > L。転移 h = L の温度は 1/(πL)。
    仮定：G, L > 0。L を生む量子応力は扱わない -/
theorem xi6_headline (G L : ℝ) (hG : 0 < G) (hL : 0 < L) :
    (∀ (a : ℝ), 0 ≤ a → ∀ N A : ℝ → ℝ, (∀ r, a < r → N r ≠ 0) → (∀ r, a < r → A r ≠ 0) →
      (∀ r, a < r → DifferentiableAt ℝ N r) → (∀ r, a < r → DifferentiableAt ℝ A r) →
      (∀ r, a < r → DifferentiableAt ℝ (deriv N) r) →
      (SolvesLam (-3 / L ^ 2) N A a ↔ ∃ m C : ℝ, C ≠ 0 ∧ ∀ r, a < r →
        ((A r) ^ 2)⁻¹ = 1 - 2 * m / r + r ^ 2 / L ^ 2 ∧ N r * A r = C)) ∧
    ∀ h, 0 < h →
      (∀ m, 1 - 2 * m / h + h ^ 2 / L ^ 2 = 0 ↔ m = mOf L h) ∧
      (∀ r, h < r → 0 < 1 - 2 * mOf L h / r + r ^ 2 / L ^ 2) ∧
      SolvesLam (-3 / L ^ 2) (fun r => √(1 - 2 * mOf L h / r + r ^ 2 / L ^ 2))
        (fun r => (√(1 - 2 * mOf L h / r + r ^ 2 / L ^ 2))⁻¹) h ∧
      (∀ β, Tendsto (fun r => √(lamF (mOf L h) (-3 / L ^ 2) r)
          * deriv (fun x => β * √(lamF (mOf L h) (-3 / L ^ 2) x)) r) (𝓝[>] h) (𝓝 (2 * π))
        ↔ β = bOf L h) ∧
      (bOf L h)⁻¹ = (1 + 3 * h ^ 2 / L ^ 2) / (4 * π * h) ∧
      Tendsto (hpAction G L h (bOf L h)) atTop
        (𝓝 (bOf L h * (h / (4 * G) * (1 - h ^ 2 / L ^ 2)))) ∧
      (∃ b' : ℝ, HasDerivAt (bOf L) b' h ∧
        HasDerivAt (fun x => bOf L x * fOf G L x) (mOf L h / G * b') h ∧
        bOf L h * (mOf L h / G) - bOf L h * fOf G L h = 4 * π * h ^ 2 / (4 * G)) ∧
      (h / (4 * G) * (1 - h ^ 2 / L ^ 2) < 0 ↔ L < h) ∧ (bOf L L)⁻¹ = 1 / (π * L) := by
  have hinv : ∀ x, 0 < x → (bOf L x)⁻¹ = (1 + 3 * x ^ 2 / L ^ 2) / (4 * π * x) := fun x _ => by
    unfold bOf; exact inv_div _ _
  have hfun : ∀ m, (fun r => 1 - 2 * m / r + r ^ 2 / L ^ 2) = lamF m (-3 / L ^ 2) := fun m => by
    funext r; exact (lamF_ads m L r).symm
  refine ⟨fun a ha N A h1 h2 h3 h4 h5 => ?_, fun h hh => ⟨fun m => ?_, fun r hr => ?_, ?_,
    fun β => temperature_iff hL hh β, hinv h hh, action_limit hG hL hh _, thermodynamics hG hL hh,
    CFT.OL.ol_hp_sign h L G hh hL hG, ?_⟩⟩
  · simp only [← lamF_ads]
    exact lam_iff (-3 / L ^ 2) a ha N A h1 h2 h3 h4 h5
  · rw [← lamF_ads]; exact horizon_mass m L hh.ne'
  · rw [← lamF_ads]; exact ads_pos hL hh hr
  · simp only [← lamF_ads]
    exact sqrt_solvesLam (mOf L h) (-3 / L ^ 2) h hh.le fun r hr => ads_pos hL hh hr
  · rw [hinv L hL]; exact CFT.OL.ol_hp_temperature L hL.ne'

end CFT.HawkingPage
