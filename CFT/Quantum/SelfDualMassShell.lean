/-
  XII.7：帽子の自己双対接続 A^a = c e^a（c = 1 + iΩ′/Ω、XII.3）の大きさと位相は、質量殻と量子半球の式になる。

  帽子 Ω = ℓ cos η（|η| < π/2）と質量 m > 0 について、p = m tan η、E = √(m² + p²)、ζ = arsinh(tan η) とおくと
    m c = m − ip、 |m c| = E、 arg c = −η、
    Ω/ℓ = cos η = 1/cosh ζ = m/E、 Ω′/Ω = −sinh ζ = −p/m、
    Q(p n) = (m/E, pn/E) = (cos η, sin η n)（n は単位ベクトル、Q は I.5 の開いた上半球への全単射 `qmap`）。
  η ↦ p は (−π/2, π/2) から ℝ への全単射で、η = 0 は頂点（静止）、η → ±π/2 で Q(p n) は赤道の点 (0, ±n) に近づく。
  「質量・運動量・エネルギー」という読みは、m c = m − ip の実部・虚部（符号は逆）・大きさの対応として述べる（物理の同一視は主張しない）。
  m は帽子からは決まらない正の定数、p は m tan η で定義した量。固有時間 τ での ȧ、赤道への極限、自己双対接続との同定は `xii7_full`。
-/
import CFT.Quantum.SelfDualUniform
import CFT.Geometry.OpenHemisphereBijection
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option maxHeartbeats 1000000

namespace CFT.SelfDualShell

open Real Filter Topology CFT.SelfDual4

/-- 帽子の半径の関数（定義） -/
noncomputable def capO (l : ℝ) : ℝ → ℝ := fun t => l * cos t

/-- 対応する運動量 p = m tan η（定義） -/
noncomputable def pOf (m η : ℝ) : ℝ := m * tan η

/-- エネルギー E = √(m² + p²)（定義） -/
noncomputable def eOf (m η : ℝ) : ℝ := sqrt (m ^ 2 + pOf m η ^ 2)

/-- 計算（中）：E = m/cos η -/
theorem eOf_eq {m η : ℝ} (hm : 0 < m) (hc : 0 < cos η) : eOf m η = m / cos η := by
  have h1 := sin_sq_add_cos_sq η
  have e : m ^ 2 + pOf m η ^ 2 = (m / cos η) ^ 2 := by
    unfold pOf
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination m ^ 2 * h1
  unfold eOf
  rw [e]
  exact sqrt_sq (by positivity)

/-- 計算（中）：c = 1 − i tan η -/
theorem cc_cap {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    deriv (capO l) η / capO l η = -tan η ∧ cc (capO l) η = 1 + Complex.I * ((-tan η : ℝ) : ℂ) := by
  have d : deriv (capO l) η = l * -sin η := ((hasDerivAt_cos η).const_mul l).deriv
  have h1 : deriv (capO l) η / capO l η = -tan η := by
    rw [d, tan_eq_sin_div_cos]
    unfold capO
    rw [mul_div_mul_left _ _ hl.ne', neg_div]
  refine ⟨h1, ?_⟩
  have e : cc (capO l) η = 1 + Complex.I * ((deriv (capO l) η / capO l η : ℝ) : ℂ) := rfl
  rw [e, h1]

/-- 計算（中）：cosh(arsinh(tan η)) = 1/cos η -/
theorem cosh_zeta {η : ℝ} (hc : 0 < cos η) : cosh (arsinh (tan η)) = 1 / cos η := by
  have h1 := sin_sq_add_cos_sq η
  rw [cosh_arsinh]
  have e : 1 + tan η ^ 2 = (1 / cos η) ^ 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [e]
  exact sqrt_sq (by positivity)

/-- 見出し XII.7（定理・重）。ℓ, m > 0。帽子 Ω = ℓ cos η の自己双対接続の係数 c = 1 + iΩ′/Ω について、|η| < π/2 で
    (1) Ω/ℓ = cos η = 1/cosh ζ = m/E、Ω′/Ω = −sinh ζ = −p/m（ζ = arsinh(tan η)、p = m tan η、E = √(m² + p²)）
    (2) m c の実部は m、虚部は −p、大きさは E、位相は −η。E² = p² + m²
    (3) 単位ベクトル n について Q(p n) = (cos η, sin η n)
    (4) η ↦ p は (−π/2, π/2) から ℝ への全単射。η = 0 で p = 0、E = m。η → π/2 で p/E → 1、m/E → 0 -/
theorem xii7_headline {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    (∀ η ∈ Set.Ioo (-(π / 2)) (π / 2),
      (capO l η / l = cos η ∧ cos η = 1 / cosh (arsinh (tan η)) ∧ cos η = m / eOf m η ∧
        deriv (capO l) η / capO l η = -sinh (arsinh (tan η)) ∧ deriv (capO l) η / capO l η = -(pOf m η / m)) ∧
      (((m : ℂ) * cc (capO l) η).re = m ∧ ((m : ℂ) * cc (capO l) η).im = -pOf m η ∧
        Complex.abs ((m : ℂ) * cc (capO l) η) = eOf m η ∧ Complex.arg ((m : ℂ) * cc (capO l) η) = -η ∧
        eOf m η ^ 2 = pOf m η ^ 2 + m ^ 2) ∧
      ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 →
        CFT.QBij.qmap m (fun i => pOf m η * n i) = (cos η, fun i => sin η * n i)) ∧
    Set.BijOn (pOf m) (Set.Ioo (-(π / 2)) (π / 2)) Set.univ ∧
    (pOf m 0 = 0 ∧ eOf m 0 = m) ∧
    Tendsto (fun η => pOf m η / eOf m η) (𝓝[<] (π / 2)) (𝓝 1) ∧ Tendsto (fun η => m / eOf m η) (𝓝[<] (π / 2)) (𝓝 0) := by
  have hpi := pi_pos
  have key : ∀ η ∈ Set.Ioo (-(π / 2)) (π / 2), m / eOf m η = cos η ∧ pOf m η / eOf m η = sin η := fun η hη => by
    have hc := cos_pos_of_mem_Ioo hη
    rw [eOf_eq hm hc]
    unfold pOf
    rw [tan_eq_sin_div_cos]
    constructor <;> field_simp
  have hev : ∀ᶠ η in 𝓝[<] (π / 2), η ∈ Set.Ioo (-(π / 2)) (π / 2) := Ioo_mem_nhdsLT (by linarith)
  refine ⟨fun η hη => ?_, ?_, ?_, ?_, ?_⟩
  · have hc := cos_pos_of_mem_Ioo hη
    obtain ⟨h1, h2⟩ := cc_cap hl hc
    obtain ⟨-, -, h3⟩ := cap_phase hl hη
    obtain ⟨k1, k2⟩ := key η hη
    have hcc : (m : ℂ) * cc (capO l) η = (m : ℂ) + ((-pOf m η : ℝ) : ℂ) * Complex.I := by
      rw [h2]
      unfold pOf
      push_cast
      ring
    refine ⟨⟨mul_div_cancel_left₀ _ hl.ne', by rw [cosh_zeta hc, one_div_one_div], k1.symm, by rw [h1, sinh_arsinh],
      by rw [h1]; unfold pOf; rw [mul_div_cancel_left₀ _ hm.ne']⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun n hn => ?_⟩
    · rw [hcc]
      simp
    · rw [hcc]
      simp
    · rw [hcc, Complex.abs_apply, Complex.normSq_add_mul_I]
      unfold eOf
      rw [neg_sq]
    · rw [Complex.arg_real_mul _ hm]
      exact h3
    · unfold eOf
      rw [sq_sqrt (by positivity)]
      ring
    · have e : CFT.QBij.En m (fun i => pOf m η * n i) = eOf m η := by
        have e2 : ∑ i, (pOf m η * n i) ^ 2 = pOf m η ^ 2 := by
          simp only [mul_pow]
          rw [← Finset.mul_sum, hn, mul_one]
        unfold CFT.QBij.En eOf
        rw [e2]
      unfold CFT.QBij.qmap
      rw [e, k1]
      refine Prod.ext rfl (funext fun i => ?_)
      show pOf m η * n i / eOf m η = sin η * n i
      rw [mul_div_right_comm, k2]
  · refine ⟨fun _ _ => Set.mem_univ _, fun a ha b hb h => ?_, fun p _ => ?_⟩
    · exact injOn_tan ha hb (mul_left_cancel₀ hm.ne' h)
    · refine ⟨arctan (p / m), arctan_mem_Ioo _, ?_⟩
      unfold pOf
      rw [tan_arctan]
      field_simp
  · have h0 : pOf m 0 = 0 := by unfold pOf; rw [tan_zero, mul_zero]
    refine ⟨h0, ?_⟩
    unfold eOf
    rw [h0, sq (0 : ℝ), mul_zero, add_zero]
    exact sqrt_sq hm.le
  · have h : Tendsto sin (𝓝[<] (π / 2)) (𝓝 1) := by
      have := (continuous_sin.tendsto (π / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
      rwa [sin_pi_div_two] at this
    refine h.congr' ?_
    filter_upwards [hev] with η hη
    exact (key η hη).2.symm
  · have h : Tendsto cos (𝓝[<] (π / 2)) (𝓝 0) := by
      have := (continuous_cos.tendsto (π / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
      rwa [cos_pi_div_two] at this
    refine h.congr' ?_
    filter_upwards [hev] with η hη
    exact (key η hη).1.symm

/-- 見出し XII.7 の全体（組立て定理・重）。`xii7_headline` に次を加えたもの。
    (1) 枠の Levi-Civita のスピン接続は `stO` ただ一つで（sin χ ≠ 0、sin θ ≠ 0）、c はその自己双対の部分の係数：sd(ω)^a = c e^a
    (2) 固有時間 τ = ℓ sin η（dτ = Ω dη）で見た半径 a(τ) = √(ℓ² − τ²) について、a(τ(η)) = Ω(η)、da/dτ = −sinh ζ
    (3) 頂点 Q(0) = (1, 0)、赤道への極限：η → π/2 で Q(p n) → (0, n)、η → −π/2 で Q(p n) → (0, −n)。
        だから帽子の一生の後半 0 ≤ η < π/2（a が ℓ から 0 へ）は、頂点から赤道へ向かう -/
theorem xii7_full {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    (type_of% (xii7_headline hl hm)) ∧
    (∀ η ∈ Set.Ioo (-(π / 2)) (π / 2), ∀ χ θ φ : ℝ, sin χ ≠ 0 → sin θ ≠ 0 → ∀ ω : Fin 4 → Fin 4 → Fin 4 → ℝ,
      CFT.NeckSpin.IsLeviCivita (dE (capO l) η χ θ φ) (fun A μ => uE (capO l) A μ η χ θ φ) ω ↔
        ω = fun A B μ => stO (capO l) A B μ η χ θ φ) ∧
    (∀ (η χ θ φ : ℝ) (a : Fin 3) (μ : Fin 4),
      sd (fun A B => stO (capO l) A B μ η χ θ φ) a = cc (capO l) η * ((eX μ a χ θ φ : ℝ) : ℂ)) ∧
    (∀ η ∈ Set.Ioo (-(π / 2)) (π / 2), HasDerivAt (fun t => l * sin t) (capO l η) η ∧
      sqrt (l ^ 2 - (l * sin η) ^ 2) = capO l η ∧
      HasDerivAt (fun s => sqrt (l ^ 2 - s ^ 2)) (-sinh (arsinh (tan η))) (l * sin η)) ∧
    (CFT.QBij.qmap m 0 = (1, 0) ∧ ∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 →
      Tendsto (fun η => CFT.QBij.qmap m (fun i => pOf m η * n i)) (𝓝[<] (π / 2)) (𝓝 (0, n)) ∧
      Tendsto (fun η => CFT.QBij.qmap m (fun i => pOf m η * n i)) (𝓝[>] (-(π / 2))) (𝓝 (0, -n))) := by
  have hpi := pi_pos
  refine ⟨xii7_headline hl hm, fun η hη χ θ φ hS hs ω => lc_iff (((hasDerivAt_cos η).const_mul l).differentiableAt)
    (mul_pos hl (cos_pos_of_mem_Ioo hη)).ne' hS hs φ ω, fun η χ θ φ a μ => sd_connection (capO l) a μ η χ θ φ, fun η hη => ?_, ?_, fun n hn => ?_⟩
  · have hc := cos_pos_of_mem_Ioo hη
    have e : l ^ 2 - (l * sin η) ^ 2 = (l * cos η) ^ 2 := by
      have := sin_sq_add_cos_sq η
      linear_combination -(l ^ 2) * this
    have hs : sqrt (l ^ 2 - (l * sin η) ^ 2) = l * cos η := by
      rw [e]
      exact sqrt_sq (by positivity)
    refine ⟨(hasDerivAt_sin η).const_mul l, hs, ?_⟩
    have h0 : l ^ 2 - (l * sin η) ^ 2 ≠ 0 := by
      rw [e]
      positivity
    refine ((((hasDerivAt_pow 2 (l * sin η)).const_sub (l ^ 2))).sqrt h0).congr_deriv ?_
    rw [hs, sinh_arsinh, tan_eq_sin_div_cos]
    push_cast
    field_simp
    ring
  · have e : CFT.QBij.En m 0 = m := by
      unfold CFT.QBij.En
      simp [sqrt_sq hm.le]
    unfold CFT.QBij.qmap
    rw [e]
    refine Prod.ext (div_self hm.ne') (funext fun i => ?_)
    show (0 : ℝ) / m = 0
    exact zero_div m
  · have key : ∀ η ∈ Set.Ioo (-(π / 2)) (π / 2), (cos η, fun i => sin η * n i) = CFT.QBij.qmap m (fun i => pOf m η * n i) :=
      fun η hη => (((xii7_headline hl hm).1 η hη).2.2 n hn).symm
    have cont : Continuous fun η : ℝ => ((cos η, fun i => sin η * n i) : ℝ × (Fin 3 → ℝ)) :=
      continuous_cos.prod_mk (continuous_pi fun i => continuous_sin.mul continuous_const)
    constructor
    · have h := (cont.tendsto (π / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))
      have e : ((cos (π / 2), fun i => sin (π / 2) * n i) : ℝ × (Fin 3 → ℝ)) = (0, n) := by simp
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -(π / 2) < π / 2 by linarith)] with η hη
      exact key η hη
    · have h := (cont.tendsto (-(π / 2))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (-(π / 2))))
      have e : ((cos (-(π / 2)), fun i => sin (-(π / 2)) * n i) : ℝ × (Fin 3 → ℝ)) = (0, -n) := by
        refine Prod.ext (by simp) (funext fun i => ?_)
        simp
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show -(π / 2) < π / 2 by linarith)] with η hη
      exact key η hη

end CFT.SelfDualShell

