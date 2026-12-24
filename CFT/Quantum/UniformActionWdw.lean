/-
  XV.8 (c)：一様等方な部分の Wheeler–DeWitt 方程式を、4 次元の Einstein–Hilbert + Yang–Mills の作用から導く。

  計量 g = Ω(η)²(−dη² + dΩ₃²)、ゲージ場 A = (1 + f(η))e（`UniformEYM`）、Ω = ℓx、ℓ² = 4πG/g²、β = 3π²/g²。
  1. 作用の密度 √−g R/(16πG) − √−g F²/(4g²) を S³ の上で積分すると
       β[(x² − x′²) + (f′² − (1 − f²)²)] + d/dη(βxx′)（`uniform_action`）
  2. 正準形式：p_x = −2βx′、p_f = 2βf′、H = (p_f² − p_x²)/(4β) + β((1 − f²)² − x²)。
     H = 0 は 4 次元の方程式の拘束 Ω′² + Ω² = ℓ²(f′² + (1 − f²)²)（`uniform_hamiltonian`）
  3. p → −iħ∂（p² → −ħ²∂²、x と f は平らな超空間の直交座標）で、
     HΨ = 0 ⇔ ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ、ε = ħ/(2β) = ħg²/(6π²)（`wdw_from_action`）
  重力の作用は面積半径 r = Ω sin χ の自由な波動で、運動項の符号は負（`gravity_free_wave_negative`）。
-/
import CFT.Quantum.UniformEinsteinYangMills
import CFT.Quantum.ConformalFrameKinetic
import CFT.Quantum.CapLinearizedEquations
import CFT.Quantum.UniformModeStates
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option maxHeartbeats 3000000

namespace CFT.UniformEYM

open Real Set Filter Topology MeasureTheory
open CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.DAlembert CFT.ConformalEinstein CFT.TraceKey

/-- F²（計算・重）：一様な場の F^a_{μν}F^{aμν} = 6((f² − 1)² − f′²)/Ω⁴ -/
theorem ymFsq_uniform (O S s K F1 : ℝ) (hS : S ≠ 0) (hs : s ≠ 0) (e : Fin 3 → Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then (![1, S * S, S * S * s * s] : Fin 3 → ℝ) i else 0) :
    ymFsq (diagInv (sphH O O (O * S) s)) (fun a i j => uFt K F1 e a i j) = (6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4 := by
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold ymFsq
  have h1 : ∀ i, ∑ j, diagInv (sphH O O (O * S) s) i j
        * ymK (diagInv (sphH O O (O * S) s)) (fun a i j => uFt K F1 e a i j) i j
      = (sphH O O (O * S) s i)⁻¹ * ∑ k, (sphH O O (O * S) s k)⁻¹ * qT K F1 ![1, S * S, S * S * s * s] i k := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [ymK_uniform _ K F1 e _ o i i, diagInv_diag, if_pos rfl]
    · intro j _ hj
      rw [diagInv_offdiag _ (Ne.symm hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  show (-O ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (0) + (O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + ((O * S) ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s))) + (O ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + (O ^ 2)⁻¹ * (0) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S * s * s)))) + ((O * S) ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (1))) + ((O * S) ^ 2)⁻¹ * (0) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (S * S * s * s)))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (1))) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (0))
    = (6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4
  linear_combination (-2*O⁻¹ ^ 4*(S*S⁻¹ + 1)*(F1 ^ 2*s⁻¹ ^ 2*s ^ 2 + F1 ^ 2 - K ^ 2*S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s ^ 2 - 2*K ^ 2*s⁻¹ ^ 2*s ^ 2 - K ^ 2)) * hSi + (-2*O⁻¹ ^ 4*(F1 ^ 2 - 2*K ^ 2)*(s⁻¹*s + 1)) * hsi

/-- √−g（定義）：対角成分の積から -/
noncomputable def sqg (Om : ℝ → ℝ) (η χ θ : ℝ) : ℝ :=
  Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Om η) (sin χ) (sin θ))

/-- 4 次元の作用の密度 √−g[R/(16πG) − F²/(4g²)]（定義）。R は実際の微分から計算したスカラー曲率、F は実際の場の強さ -/
noncomputable def dens (G g : ℝ) (Om f : ℝ → ℝ) (η χ θ φ : ℝ) : ℝ :=
  sqg Om η χ θ * scalOmega (liftO Om) (η, χ) θ / (16 * π * G)
    - sqg Om η χ θ * ymFsq (diagInv (sphH (Om η) (Om η) (Om η * sin χ) (sin θ))) (fun a i j => uF f a i j η χ θ φ) / (4 * g ^ 2)

/-- S³ の上で積分した作用の密度（定義） -/
noncomputable def lagS3 (G g : ℝ) (Om f : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ χ in Ioo 0 π, ∫ θ in Ioo 0 π, ∫ φ in Ioo 0 (2 * π), dens G g Om f η χ θ φ

/-- 密度の値（計算・重） -/
theorem dens_eq (G g : ℝ) {Om f : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) {η χ θ φ f1 : ℝ} (hf : HasDerivAt f f1 η) (hO : 0 < Om η)
    (hχ : χ ∈ Ioo 0 π) (hθ : θ ∈ Ioo 0 π) : dens G g Om f η χ θ φ
      = sin χ ^ 2 * sin θ * ((6 * Om η ^ 2 + 6 * Om η * deriv (deriv Om) η) / (16 * π * G)
          + (6 * f1 ^ 2 - 6 * (1 - f η ^ 2) ^ 2) / (4 * g ^ 2)) := by
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi hχ.1 hχ.2
  have ht : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨hc, -, p2, p3, -, p5⟩ := liftO_partials hOm η χ hχ.1 hχ.2
  have h1 : sqg Om η χ θ * scalOmega (liftO Om) (η, χ) θ
      = sin χ ^ 2 * sin θ * (6 * Om η ^ 2 - 6 * Om η * boxOmega (liftO Om) (η, χ) θ) :=
    CFT.ConformalScalarCurvature.eh_density_coordinate_volume (liftO Om (η, χ)) (jetO (liftO Om) (η, χ)) (jetQ (liftO Om) (η, χ))
      (sin χ) (cos χ) (sin θ) (cos θ) hO hs ht (sin_sq_add_cos_sq χ)
  have hb : boxOmega (liftO Om) (η, χ) θ
      = -pEE (liftO Om) (η, χ) + pCC (liftO Om) (η, χ) + 2 * cos χ / sin χ * pC (liftO Om) (η, χ) :=
    boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs.ne' ht.ne'
  rw [p2, p3, p5] at hb
  have hF : (fun (a : Fin 3) (i j : Fin 4) => uF f a i j η χ θ φ)
      = fun a i j => uFt (f η ^ 2 - 1) f1 (fun i b => frame i b χ θ φ) a i j := by
    funext a i j
    exact uF_eq hf χ θ φ a i j
  have h2 : sqg Om η χ θ = Om η ^ 4 * sin χ ^ 2 * sin θ :=
    CFT.ConformalScalarCurvature.sqrt_neg_diagProd _ _ _ hO.le hs.le ht.le
  unfold dens
  rw [h1, hb, hF, ymFsq_uniform (Om η) (sin χ) (sin θ) _ _ hs.ne' ht.ne' _ (frame_orth χ θ φ), h2]
  have hi : Om η ^ 4 * (Om η)⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hO.ne', one_pow]
  have e : Om η ^ 4 * sin χ ^ 2 * sin θ * ((6 * (f η ^ 2 - 1) ^ 2 - 6 * f1 ^ 2) * (Om η)⁻¹ ^ 4)
      = sin χ ^ 2 * sin θ * (6 * (f η ^ 2 - 1) ^ 2 - 6 * f1 ^ 2) := by
    linear_combination (sin χ ^ 2 * sin θ * (6 * (f η ^ 2 - 1) ^ 2 - 6 * f1 ^ 2)) * hi
  rw [e]
  ring

/-- S³ の体積の因子（計算・中）：∫∫∫ sin²χ sin θ C = 2π²C -/
theorem sphere_volume (C : ℝ) :
    ∫ χ in Ioo 0 π, ∫ θ in Ioo 0 π, ∫ _φ in Ioo 0 (2 * π), sin χ ^ 2 * sin θ * C = 2 * π ^ 2 * C := by
  have hp := pi_pos
  have h1 : ∀ c : ℝ, ∫ _φ in Ioo 0 (2 * π), c = 2 * π * c := fun c => by
    rw [setIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h2 : ∀ c : ℝ, ∫ θ in Ioo 0 π, 2 * π * (c * sin θ * C) = 4 * π * c * C := fun c => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le]
    have e : (fun θ => 2 * π * (c * sin θ * C)) = fun θ => (2 * π * c * C) * sin θ := funext fun θ => by ring
    rw [e, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
    ring
  simp_rw [h1, h2]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le]
  have e : (fun χ => 4 * π * sin χ ^ 2 * C) = fun χ => (4 * π * C) * sin χ ^ 2 := funext fun χ => by ring
  rw [e, intervalIntegral.integral_const_mul, integral_sin_sq, sin_zero, sin_pi]
  ring

/-- 一様な系のラグランジアン（定理・重）：4 次元の作用の密度を S³ の上で積分すると
    β[(x² − x′²) + (f′² − (1 − f²)²)] と全微分 d/dη(βxx′) の和。
    仮定：Ω = ℓx、x, f は C² 級、x(η) > 0、ℓ > 0、G, g ≠ 0、ℓ² = 4πG/g² -/
theorem uniform_action {G g l : ℝ} (hG : G ≠ 0) (hg : g ≠ 0) (hl : 0 < l) (hs : l ^ 2 = 4 * π * G / g ^ 2) {x f : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hf : ContDiff ℝ 2 f) {η : ℝ} (h0 : 0 < x η) :
    ∃ d : ℝ, HasDerivAt (fun η => 3 * π ^ 2 / g ^ 2 * (x η * deriv x η)) d η ∧
      lagS3 G g (fun η => l * x η) f η
        = 3 * π ^ 2 / g ^ 2 * ((x η ^ 2 - deriv x η ^ 2) + (deriv f η ^ 2 - (1 - f η ^ 2) ^ 2)) + d := by
  have x1 : ∀ t, HasDerivAt x (deriv x t) t := fun t => (hx.differentiable (by norm_num) t).hasDerivAt
  have hD : ContDiff ℝ 1 (deriv x) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) x by rw [one_add_one_eq_two]; exact hx)).2.2
  have x2 : HasDerivAt (deriv x) (deriv (deriv x) η) η := (hD.differentiable le_rfl η).hasDerivAt
  have hOm : ContDiff ℝ 2 fun η => l * x η := contDiff_const.mul hx
  have o1 : deriv (fun η => l * x η) = fun η => l * deriv x η := funext fun t => ((x1 t).const_mul l).deriv
  have o2 : deriv (deriv fun η => l * x η) η = l * deriv (deriv x) η := by
    rw [o1]
    exact (x2.const_mul l).deriv
  have f1 : HasDerivAt f (deriv f η) η := (hf.differentiable (by norm_num) η).hasDerivAt
  refine ⟨_, ((x1 η).mul x2).const_mul _, ?_⟩
  have e : lagS3 G g (fun η => l * x η) f η = ∫ χ in Ioo 0 π, ∫ θ in Ioo 0 π, ∫ _φ in Ioo 0 (2 * π),
      sin χ ^ 2 * sin θ * ((6 * (l * x η) ^ 2 + 6 * (l * x η) * (l * deriv (deriv x) η)) / (16 * π * G)
          + (6 * deriv f η ^ 2 - 6 * (1 - f η ^ 2) ^ 2) / (4 * g ^ 2)) := by
    unfold lagS3
    refine setIntegral_congr_fun measurableSet_Ioo fun χ hχ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    show dens G g (fun η => l * x η) f η χ θ φ = _
    rw [dens_eq G g hOm f1 (mul_pos hl h0) hχ hθ, o2]
  rw [e, sphere_volume]
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hk : l ^ 2 / G = 4 * π / g ^ 2 := by
    rw [hs, div_div, mul_comm (g ^ 2) G, mul_comm (4 * π) G, mul_div_mul_left _ _ hG]
  have hp : π ≠ 0 := pi_ne_zero
  have e2 : (6 * (l * x η) ^ 2 + 6 * (l * x η) * (l * deriv (deriv x) η)) / (16 * π * G)
      = l ^ 2 / G * (6 * (x η ^ 2 + x η * deriv (deriv x) η) / (16 * π)) := by
    field_simp
    ring
  rw [e2, hk]
  field_simp
  ring

/-- 正準形式（定理・中）：L = β[(x² − x′²) + (f′² − (1 − f²)²)] で p_x = ∂L/∂x′ = −2βx′、p_f = ∂L/∂f′ = 2βf′、
    p_x x′ + p_f f′ − L = (p_f² − p_x²)/(4β) + β((1 − f²)² − x²)。
    それが 0 ⇔ 4 次元の方程式の拘束 Ω′² + Ω² = ℓ²(f′² + (1 − f²)²)（`uniform_eym_iff`）、Ω = ℓx。仮定：β, ℓ ≠ 0 -/
theorem uniform_hamiltonian {β l : ℝ} (hβ : β ≠ 0) (hl : l ≠ 0) (x f v w : ℝ) :
    HasDerivAt (fun v => β * ((x ^ 2 - v ^ 2) + (w ^ 2 - (1 - f ^ 2) ^ 2))) (-(2 * β * v)) v ∧
    HasDerivAt (fun w => β * ((x ^ 2 - v ^ 2) + (w ^ 2 - (1 - f ^ 2) ^ 2))) (2 * β * w) w ∧
    -(2 * β * v) * v + 2 * β * w * w - β * ((x ^ 2 - v ^ 2) + (w ^ 2 - (1 - f ^ 2) ^ 2))
      = ((2 * β * w) ^ 2 - (-(2 * β * v)) ^ 2) / (4 * β) + β * ((1 - f ^ 2) ^ 2 - x ^ 2) ∧
    (((2 * β * w) ^ 2 - (-(2 * β * v)) ^ 2) / (4 * β) + β * ((1 - f ^ 2) ^ 2 - x ^ 2) = 0 ↔
      (l * v) ^ 2 + (l * x) ^ 2 = l ^ 2 * (w ^ 2 + (1 - f ^ 2) ^ 2)) := by
  have e : ((2 * β * w) ^ 2 - (-(2 * β * v)) ^ 2) / (4 * β) + β * ((1 - f ^ 2) ^ 2 - x ^ 2)
      = β * (w ^ 2 + (1 - f ^ 2) ^ 2 - (v ^ 2 + x ^ 2)) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_pow 2 v).const_sub (x ^ 2)).add_const (w ^ 2 - (1 - f ^ 2) ^ 2)).const_mul β)
    refine h.congr_deriv ?_
    norm_num
    ring
  · have h := ((((hasDerivAt_pow 2 w).sub_const ((1 - f ^ 2) ^ 2)).const_add (x ^ 2 - v ^ 2)).const_mul β)
    refine h.congr_deriv ?_
    norm_num
    ring
  · rw [e]
    ring
  · rw [e]
    have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
    constructor
    · intro h
      have k := (mul_eq_zero.1 h).resolve_left hβ
      linear_combination (-(l ^ 2)) * k
    · intro h
      have k : l ^ 2 * (w ^ 2 + (1 - f ^ 2) ^ 2 - (v ^ 2 + x ^ 2)) = 0 := by linear_combination -h
      rw [(mul_eq_zero.1 k).resolve_left hl2, mul_zero]

/-- 量子化したハミルトニアン（定義）：p_x² → −ħ²∂_x²、p_f² → −ħ²∂_f² -/
noncomputable def hOp (h β : ℝ) (Ψ : ℝ → ℝ → ℝ) (x f : ℝ) : ℝ :=
  (-(h ^ 2) * deriv (deriv fun f => Ψ x f) f - -(h ^ 2) * deriv (deriv fun x => Ψ x f) x) / (4 * β)
    + β * ((1 - f ^ 2) ^ 2 - x ^ 2) * Ψ x f

/-- Wheeler–DeWitt 方程式（定理・中）：β = 3π²/g²、ε = ħg²/(6π²) で ε = ħ/(2β)、
    HΨ = 0 ⇔ ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ。仮定：g ≠ 0。
    微分は `deriv` で書いてあるので、x と f のそれぞれについて 2 回微分できる Ψ で読む -/
theorem wdw_from_action {g : ℝ} (hg : g ≠ 0) (h : ℝ) (Ψ : ℝ → ℝ → ℝ) (x f : ℝ) :
    h * g ^ 2 / (6 * π ^ 2) = h / (2 * (3 * π ^ 2 / g ^ 2)) ∧
    (hOp h (3 * π ^ 2 / g ^ 2) Ψ x f = 0 ↔
      (h * g ^ 2 / (6 * π ^ 2)) ^ 2 * (deriv (deriv fun x => Ψ x f) x - deriv (deriv fun f => Ψ x f) f)
        = (x ^ 2 - CFT.UniformStates.pot f) * Ψ x f) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hb : 3 * π ^ 2 / g ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hp)) (pow_ne_zero 2 hg)
  have e1 : h * g ^ 2 / (6 * π ^ 2) = h / (2 * (3 * π ^ 2 / g ^ 2)) := by
    rw [show 2 * (3 * π ^ 2 / g ^ 2) = 6 * π ^ 2 / g ^ 2 by ring, div_div_eq_mul_div]
  refine ⟨e1, ?_⟩
  rw [e1]
  unfold hOp CFT.UniformStates.pot
  generalize 3 * π ^ 2 / g ^ 2 = β at hb ⊢
  generalize deriv (deriv fun x => Ψ x f) x = a
  generalize deriv (deriv fun f => Ψ x f) f = b
  have e2 : (-(h ^ 2) * b - -(h ^ 2) * a) / (4 * β) + β * ((1 - f ^ 2) ^ 2 - x ^ 2) * Ψ x f
      = β * ((h / (2 * β)) ^ 2 * (a - b) - (x ^ 2 - (1 - f ^ 2) ^ 2) * Ψ x f) := by
    field_simp
    ring
  rw [e2, mul_eq_zero, or_iff_right hb, sub_eq_zero]

/-- 重力の作用（定理・重）：√−g R = sin θ·6r(r_ηη − r_χχ)、r = Ω sin χ は面積半径。
    6r(r_ηη − r_χχ) = −6(r_η² − r_χ²) + ∂_η(6rr_η) − ∂_χ(6rr_χ)：r の自由な波動で、運動項 r_η² の係数は −6 < 0。
    仮定：Ω は帯で C² 級、Ω > 0 -/
theorem gravity_free_wave_negative {Ω : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω strip) {η χ θ : ℝ} (h0 : 0 < χ) (h1 : χ < π)
    (hθ : θ ∈ Ioo 0 π) (hO : 0 < Ω (η, χ)) :
    Real.sqrt (-CFT.ConformalScalarCurvature.diagProd (Ω (η, χ)) (sin χ) (sin θ)) * scalOmega Ω (η, χ) θ
      = sin θ * (6 * areaR Ω (η, χ) * (pEE (areaR Ω) (η, χ) - pCC (areaR Ω) (η, χ))) ∧
    ∃ dη dχ : ℝ, HasDerivAt (fun t : ℝ => 6 * (areaR Ω (t, χ) * pE (areaR Ω) (t, χ))) dη η ∧
      HasDerivAt (fun t : ℝ => 6 * (areaR Ω (η, t) * pC (areaR Ω) (η, t))) dχ χ ∧
      6 * areaR Ω (η, χ) * (pEE (areaR Ω) (η, χ) - pCC (areaR Ω) (η, χ))
        = -6 * (pE (areaR Ω) (η, χ) ^ 2 - pC (areaR Ω) (η, χ) ^ 2) + dη - dχ := by
  have hs : 0 < sin χ := sin_pos_of_pos_of_lt_pi h0 h1
  have ht : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hm : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have hR : ContDiffOn ℝ 2 (areaR Ω) strip := hΩ.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hlE : HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η := (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
  have hlC : HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ := (hasDerivAt_const χ η).prod (hasDerivAt_id' χ)
  constructor
  · obtain ⟨-, -, a3, -, a5⟩ := CFT.CapLinear.areaR_partials isOpen_strip hΩ hm
    have k := (xv1_conformal_frame_at 1 Ω (fun _ => 0) hΩ η χ θ h0 h1 hθ.1 hθ.2 hO).1
    have hb : boxOmega Ω (η, χ) θ = -pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * cos χ / sin χ * pC Ω (η, χ) :=
      boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs.ne' ht.ne'
    rw [k, hb, a3, a5]
    show _ = sin θ * (6 * (Ω (η, χ) * sin χ) * _)
    field_simp
    ring
  · have e1 : HasDerivAt (fun t : ℝ => areaR Ω (t, χ)) (pE (areaR Ω) (η, χ)) η :=
      curve_deriv hR (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η hlE hm
    have e2 : HasDerivAt (fun t : ℝ => pE (areaR Ω) (t, χ)) (pEE (areaR Ω) (η, χ)) η :=
      curve_deriv2 hR (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η hlE hm
    have c1 : HasDerivAt (fun t : ℝ => areaR Ω (η, t)) (pC (areaR Ω) (η, χ)) χ :=
      curve_deriv hR (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ hlC hm
    have c2 : HasDerivAt (fun t : ℝ => pC (areaR Ω) (η, t)) (pCC (areaR Ω) (η, χ)) χ :=
      curve_deriv2 hR (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ hlC hm
    refine ⟨_, _, (e1.mul e2).const_mul 6, (c1.mul c2).const_mul 6, ?_⟩
    ring

end CFT.UniformEYM
