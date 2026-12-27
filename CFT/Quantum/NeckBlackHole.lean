/-
  IX.14 の段 4：4 次元の極限に近いブラックホールと首、永遠のブラックホール、接合の位置。

  磁荷を固定する：r₊r₋ = ℓ²、f = (r − r₊)(r − r₋)/r²。r₊ = ℓ + δ。
  * `rn_neck_limit`：δ = λx₀、r = ℓ + λx、t = τ/λ とし、x を固定して λ → 0 とすると、計量の成分は
    f/λ² → (x² − x₀²)/ℓ²、λ²/f → ℓ²/(x² − x₀²)、r² → ℓ²、面積の変化は (r² − ℓ²)/λ → 2ℓx。
  * `neck_chart`：首の座標（長さの単位 ℓ）で X = cos t cosh z、η = artanh(tan t/sinh z) とおくと、cos t > 0、|sin t| < cos t sinh z の領域
    （X > 1 の外側のうち、首の座標が覆う部分）で
    −(X² − 1)dη² + dX²/(X² − 1) = −dt² + cos²t dz²。対称な dilaton B cos t cosh z は B·X。
    つまり、首の対称な dilaton は、上の極限のブラックホール（x = x₀X、地平線 X = 1）の r² の変化 2ℓx に比例する。
    反対側の外側、内側、地平線、分岐面を含む全体は `NeckEternal`。
  * `rn_to_chart`・`rn_to_disk`：x = x₀X、τ = ℓ²η/x₀ での書きかえと、Euclid 化した円板 x = x₀cosh ρ、τ = ℓ²θ/x₀。
  * `rn_thermo`：4 次元のブラックホールの T = f′(r₊)/(4π)、S = πr₊²/G、M = (r₊ + r₋)/(2G) について、近似なしに
    S − πℓ²/G = (4π²r₊³/G)T、M − ℓ/G = 8π²r₊⁵/(G(2ℓ + δ)²)·T²。
  * `rn_schwarzian`：δ → 0 で (S − πℓ²/G)/T → 4π²C、(M − ℓ/G)/T² → 2π²C、C = ℓ³/G。
  * `boundary_coupling`：円板の境界で φ_b ε → 2ℓ³ = φ_r。φ は r² − ℓ² の λ の 1 次の係数で、円板の時刻は τ。
    作用は λC∫Sch dτ で、t = τ/λ（β_τ = λβ_t）だから λ·2π²C/β_τ = 2π²C/β_t となり、λ は消える（`lam_cancels`）。
    C = φ_r/(2G) = ℓ³/G（`coupling_value`）は、4 次元の側（`rn_schwarzian`）と同じ値。
  * `temperature_scaled`：T/λ → x₀/(2πℓ²) = 1/β_τ。`rn_free_energy`：(S − S₀)/T − (M − M₀)/T² → 2π²C。
  * `junction_from_length`：首の半分の長さ L = ∫_{u_c}^{π/2} ℓ du/sin u から sin u_c = 1/cosh(L/ℓ)。
  * `long_neck`：円板の半径 ρ_b = L/ℓ では ε = β/(2π sinh(L/ℓ)) で、β を固定すると L → ∞ と ε → 0 は同じこと。
    sin u_c = 1/cosh ρ_b は、時間対称な切り口 t = 0 での対応（ほかの時刻では、u 一定の線と ρ 一定の線は違う）。
  範囲：RN の計量が Einstein–Yang–Mills の解であること、S = 面積/4G、T = f′/(4π)、M の式は、ここでは定義として使う
  （S = 面積/4G と、円錐の特異点がない周期を温度と読むことは、入力または条件つき。IX.13・IX.21 の台帳を参照）。
  「r² の変化」は面積の変化の 1/(4π)。ħ = k_B = 1。質量は無限遠で測った値（M₀ = ℓ/G）。
  極限の順序は λ → 0 が先で、そのあと ε → 0（境界の r² の変化 λφ_r/ε が ℓ² より十分小さい範囲）。L は首の中心から接合までの長さ。見出しは `LongNeckHeadline`。
-/
import CFT.Quantum.SchwarzianDiskAction

namespace CFT.NeckBH

open Real Filter Topology

/-- f(r) = (r − r₊)(r − r₋)/r²、r₋ = ℓ²/r₊（定義） -/
noncomputable def fRN (l rp r : ℝ) : ℝ := (r - rp) * (r - l ^ 2 / rp) / r ^ 2

/-! ### 首の極限 -/

theorem fRN_scaled {l lam x x0 : ℝ} (hp : l + lam * x0 ≠ 0) :
    fRN l (l + lam * x0) (l + lam * x) = lam ^ 2 * ((x - x0) * (l * (x + x0) + lam * x * x0) / ((l + lam * x0) * (l + lam * x) ^ 2)) := by
  unfold fRN
  have e : l + lam * x - l ^ 2 / (l + lam * x0) = lam * (l * (x + x0) + lam * x * x0) / (l + lam * x0) := by
    field_simp
    ring
  rw [e]
  by_cases h : l + lam * x = 0
  · rw [h]
    simp
  · field_simp
    ring

theorem scaled_tendsto {l : ℝ} (hl : 0 < l) (x x0 : ℝ) :
    Tendsto (fun lam : ℝ => (x - x0) * (l * (x + x0) + lam * x * x0) / ((l + lam * x0) * (l + lam * x) ^ 2)) (𝓝[≠] 0) (𝓝 ((x ^ 2 - x0 ^ 2) / l ^ 2)) := by
  have hl' := hl.ne'
  have c : ContinuousAt (fun lam : ℝ => (x - x0) * (l * (x + x0) + lam * x * x0) / ((l + lam * x0) * (l + lam * x) ^ 2)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hl']
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have e : (x - x0) * (l * (x + x0) + 0 * x * x0) / ((l + 0 * x0) * (l + 0 * x) ^ 2) = (x ^ 2 - x0 ^ 2) / l ^ 2 := by
    simp only [zero_mul, add_zero]
    field_simp
    ring
  rwa [e] at t

/-- 極限に近い RN の首の極限 -/
theorem rn_neck_limit {l : ℝ} (hl : 0 < l) {x x0 : ℝ} (hx : x ^ 2 ≠ x0 ^ 2) :
    Tendsto (fun lam => fRN l (l + lam * x0) (l + lam * x) / lam ^ 2) (𝓝[≠] 0) (𝓝 ((x ^ 2 - x0 ^ 2) / l ^ 2)) ∧
    Tendsto (fun lam => lam ^ 2 / fRN l (l + lam * x0) (l + lam * x)) (𝓝[≠] 0) (𝓝 (l ^ 2 / (x ^ 2 - x0 ^ 2))) ∧
    Tendsto (fun lam => (l + lam * x) ^ 2) (𝓝[≠] 0) (𝓝 (l ^ 2)) ∧
    Tendsto (fun lam => ((l + lam * x) ^ 2 - l ^ 2) / lam) (𝓝[≠] 0) (𝓝 (2 * l * x)) := by
  have hl' := hl.ne'
  have t := scaled_tendsto hl x x0
  have ev : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), l + lam * x0 ≠ 0 := by
    have c : ContinuousAt (fun lam : ℝ => l + lam * x0) 0 := by fun_prop
    exact (c.eventually_ne (by simpa using hl')).filter_mono nhdsWithin_le_nhds
  have a : Tendsto (fun lam => fRN l (l + lam * x0) (l + lam * x) / lam ^ 2) (𝓝[≠] 0) (𝓝 ((x ^ 2 - x0 ^ 2) / l ^ 2)) := by
    refine t.congr' ?_
    filter_upwards [ev, self_mem_nhdsWithin] with lam h1 h2
    rw [fRN_scaled h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 h2)]
  refine ⟨a, ?_, ?_, ?_⟩
  · have b := a.inv₀ (div_ne_zero (sub_ne_zero.mpr hx) (pow_ne_zero 2 hl'))
    simpa only [inv_div] using b
  · have c : ContinuousAt (fun lam : ℝ => (l + lam * x) ^ 2) 0 := by fun_prop
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  · have c : ContinuousAt (fun lam : ℝ => 2 * l * x + lam * x ^ 2) 0 := by fun_prop
    have h := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam h2
    have h3 : lam ≠ 0 := h2
    field_simp
    ring

/-! ### 首の座標と永遠のブラックホール -/

/-- X = cos t cosh z（定義） -/
noncomputable def Xc (t z : ℝ) : ℝ := cos t * cosh z

/-- η = artanh(sin t/(cos t sinh z))（定義） -/
noncomputable def eta (t z : ℝ) : ℝ := (Real.log (cos t * sinh z + sin t) - Real.log (cos t * sinh z - sin t)) / 2

theorem D_eq (t z : ℝ) : (cos t * sinh z + sin t) * (cos t * sinh z - sin t) = Xc t z ^ 2 - 1 := by
  unfold Xc
  linear_combination (-(cos t) ^ 2) * Real.cosh_sq z - Real.sin_sq_add_cos_sq t

theorem hasDerivAt_eta {f g f1 g1 : ℝ → ℝ} {s : ℝ} (hf : HasDerivAt f (f1 s) s) (hg : HasDerivAt g (g1 s) s) (h1 : 0 < f s + g s) (h2 : 0 < f s - g s) :
    HasDerivAt (fun v => (Real.log (f v + g v) - Real.log (f v - g v)) / 2) ((f s * g1 s - g s * f1 s) / ((f s + g s) * (f s - g s))) s := by
  refine ((((hf.add hg).log h1.ne').sub ((hf.sub hg).log h2.ne')).div_const 2).congr_deriv ?_
  have a := h1.ne'
  have b := h2.ne'
  field_simp
  ring

/-- 首の計量 = ブラックホールの計量。t, z, X, η は長さの単位 ℓ で測る -/
theorem neck_chart {t z : ℝ} (hc : 0 < cos t) (h : |sin t| < cos t * sinh z) :
    1 < Xc t z ∧
    ∃ Xt Xz ηt ηz : ℝ, HasDerivAt (fun s => Xc s z) Xt t ∧ HasDerivAt (fun s => Xc t s) Xz z ∧
      HasDerivAt (fun s => eta s z) ηt t ∧ HasDerivAt (fun s => eta t s) ηz z ∧
      -(Xc t z ^ 2 - 1) * ηt ^ 2 + Xt ^ 2 / (Xc t z ^ 2 - 1) = -1 ∧
      -(Xc t z ^ 2 - 1) * (ηt * ηz) + Xt * Xz / (Xc t z ^ 2 - 1) = 0 ∧
      -(Xc t z ^ 2 - 1) * ηz ^ 2 + Xz ^ 2 / (Xc t z ^ 2 - 1) = cos t ^ 2 := by
  obtain ⟨a, b⟩ := abs_lt.mp h
  have h1 : 0 < cos t * sinh z + sin t := by linarith
  have h2 : 0 < cos t * sinh z - sin t := by linarith
  have hD : 0 < Xc t z ^ 2 - 1 := D_eq t z ▸ mul_pos h1 h2
  have ds : HasDerivAt (fun s => cos s * sinh z) (-sin t * sinh z) t := (Real.hasDerivAt_cos t).mul_const _
  have dz : HasDerivAt (fun s => cos t * sinh s) (cos t * cosh z) z := (Real.hasDerivAt_sinh z).const_mul _
  have e1 := hasDerivAt_eta (f1 := fun s => -sin s * sinh z) (g1 := fun s => cos s) ds (Real.hasDerivAt_sin t) h1 h2
  have e2 := hasDerivAt_eta (f1 := fun s => cos t * cosh s) (g := fun _ => sin t) (g1 := fun _ => 0) dz (hasDerivAt_const z (sin t)) h1 h2
  rw [D_eq] at e1 e2
  have cs := Real.cosh_sq z
  have sc := Real.sin_sq_add_cos_sq t
  have hX : 1 < Xc t z := by
    have : 0 < Xc t z := mul_pos hc (Real.cosh_pos z)
    nlinarith
  refine ⟨hX, -sin t * cosh z, cos t * sinh z, _, _, (Real.hasDerivAt_cos t).mul_const _, (Real.hasDerivAt_cosh z).const_mul _, e1, e2, ?_, ?_, ?_⟩
  · have n : cos t * sinh z * cos t - sin t * (-sin t * sinh z) = sinh z := by linear_combination sinh z * sc
    have k : (-sin t * cosh z) ^ 2 - sinh z ^ 2 = -(Xc t z ^ 2 - 1) := by
      unfold Xc
      linear_combination cosh z ^ 2 * sc - cs + 2 * cs
    beta_reduce
    rw [n]
    generalize Xc t z ^ 2 - 1 = D at hD k ⊢
    have := hD.ne'
    have q : -D * (sinh z / D) ^ 2 + (-sin t * cosh z) ^ 2 / D = ((-sin t * cosh z) ^ 2 - sinh z ^ 2) / D := by
      field_simp
      ring
    rw [q, k, neg_div, div_self this]
  · have n : cos t * sinh z * cos t - sin t * (-sin t * sinh z) = sinh z := by linear_combination sinh z * sc
    beta_reduce
    rw [n]
    generalize Xc t z ^ 2 - 1 = D at hD ⊢
    have := hD.ne'
    field_simp
    ring
  · have k : (cos t * sinh z) ^ 2 - (sin t * (cos t * cosh z)) ^ 2 = cos t ^ 2 * (Xc t z ^ 2 - 1) := by
      unfold Xc
      linear_combination (-(cos t ^ 2)) * cs - cos t ^ 2 * cosh z ^ 2 * sc
    beta_reduce
    generalize Xc t z ^ 2 - 1 = D at hD k ⊢
    have := hD.ne'
    have q : -D * ((cos t * sinh z * 0 - sin t * (cos t * cosh z)) / D) ^ 2 + (cos t * sinh z) ^ 2 / D
        = ((cos t * sinh z) ^ 2 - (sin t * (cos t * cosh z)) ^ 2) / D := by
      field_simp
      ring
    rw [q, k, mul_div_assoc, div_self this, mul_one]

/-- 首の極限のブラックホールは、x = x₀X、τ = ℓ²η/x₀ で上の形（ℓ² 倍）になる -/
theorem rn_to_chart {l x0 X : ℝ} (hl : l ≠ 0) (h0 : x0 ≠ 0) (hX : X ^ 2 - 1 ≠ 0) :
    ((x0 * X) ^ 2 - x0 ^ 2) / l ^ 2 * (l ^ 2 / x0) ^ 2 = l ^ 2 * (X ^ 2 - 1) ∧
    l ^ 2 / ((x0 * X) ^ 2 - x0 ^ 2) * x0 ^ 2 = l ^ 2 * (1 / (X ^ 2 - 1)) := by
  have e : (x0 * X) ^ 2 - x0 ^ 2 = x0 ^ 2 * (X ^ 2 - 1) := by ring
  rw [e]
  constructor <;> field_simp <;> ring

/-- Euclid 化すると、x = x₀cosh ρ、τ = ℓ²θ/x₀ で円板 ℓ²(dρ² + sinh²ρ dθ²) になる。θ の周期 2π は τ の周期 2πℓ²/x₀ -/
theorem rn_to_disk {l x0 ρ : ℝ} (hl : l ≠ 0) (h0 : x0 ≠ 0) (hρ : sinh ρ ≠ 0) :
    ((x0 * cosh ρ) ^ 2 - x0 ^ 2) / l ^ 2 * (l ^ 2 / x0) ^ 2 = l ^ 2 * sinh ρ ^ 2 ∧
    l ^ 2 / ((x0 * cosh ρ) ^ 2 - x0 ^ 2) * (x0 * sinh ρ) ^ 2 = l ^ 2 := by
  have e : (x0 * cosh ρ) ^ 2 - x0 ^ 2 = x0 ^ 2 * sinh ρ ^ 2 := by linear_combination x0 ^ 2 * Real.cosh_sq ρ
  rw [e]
  constructor <;> field_simp <;> ring

/-- 円板の境界での面積の変化（λ の 1 次の係数）φ_b = 2ℓx₀cosh ρ_b、sinh ρ_b = β/(2πε)、β = 2πℓ²/x₀：φ_b ε → 2ℓ³ -/
theorem boundary_coupling {l x0 : ℝ} (hl : 0 < l) (h0 : 0 < x0) :
    Tendsto (fun ε => 2 * l * x0 * cosh (arsinh (2 * π * l ^ 2 / x0 / (2 * π * ε))) * ε) (𝓝[>] 0) (𝓝 (2 * l ^ 3)) := by
  have p := Real.pi_pos
  have b0 : 0 < l ^ 2 / x0 := by positivity
  have c : ContinuousAt (fun ε : ℝ => 2 * l * x0 * √(ε ^ 2 + (l ^ 2 / x0) ^ 2)) 0 := by fun_prop
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e : 2 * l * x0 * √((0 : ℝ) ^ 2 + (l ^ 2 / x0) ^ 2) = 2 * l ^ 3 := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq b0.le]
    field_simp
    ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have q : 1 + (2 * π * l ^ 2 / x0 / (2 * π * ε)) ^ 2 = (ε ^ 2 + (l ^ 2 / x0) ^ 2) / ε ^ 2 := by
    field_simp
    ring
  rw [Real.cosh_arsinh, q, Real.sqrt_div (by positivity), Real.sqrt_sq hε0.le]
  have := hε0.ne'
  field_simp
  ring

/-! ### 4 次元のブラックホールの熱力学 -/

/-- 温度 T = f′(r₊)/(4π)（定義） -/
noncomputable def TRN (l rp : ℝ) : ℝ := deriv (fRN l rp) rp / (4 * π)

/-- エントロピー S = πr₊²/G（定義） -/
noncomputable def SRN (G rp : ℝ) : ℝ := π * rp ^ 2 / G

/-- 質量 M = (r₊ + r₋)/(2G)（定義） -/
noncomputable def MRN (G l rp : ℝ) : ℝ := (rp + l ^ 2 / rp) / (2 * G)

theorem TRN_eq {l rp : ℝ} (hp : rp ≠ 0) : TRN l rp = (rp ^ 2 - l ^ 2) / (4 * π * rp ^ 3) := by
  have h : HasDerivAt (fRN l rp) ((rp - l ^ 2 / rp) / rp ^ 2) rp := by
    have a := (((hasDerivAt_id rp).sub_const rp).mul ((hasDerivAt_id rp).sub_const (l ^ 2 / rp))).div (hasDerivAt_pow 2 rp) (pow_ne_zero 2 hp)
    refine a.congr_deriv ?_
    simp only [id, sub_self, zero_mul, add_zero, one_mul, sub_zero]
    field_simp
    ring
  unfold TRN
  rw [h.deriv]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- 近似なしの関係 -/
theorem rn_thermo {G l δ : ℝ} (hG : G ≠ 0) (hl : 0 < l) (hδ : 0 < δ) :
    0 < TRN l (l + δ) ∧
    SRN G (l + δ) - π * l ^ 2 / G = 4 * π ^ 2 * (l + δ) ^ 3 / G * TRN l (l + δ) ∧
    MRN G l (l + δ) - l / G = 8 * π ^ 2 * (l + δ) ^ 5 / (G * (2 * l + δ) ^ 2) * TRN l (l + δ) ^ 2 := by
  have hp : 0 < l + δ := by linarith
  have hp' := hp.ne'
  have h2 : 2 * l + δ ≠ 0 := by positivity
  have p := Real.pi_pos
  have p' := p.ne'
  rw [TRN_eq hp']
  have e : (l + δ) ^ 2 - l ^ 2 = δ * (2 * l + δ) := by ring
  rw [e]
  refine ⟨by positivity, ?_, ?_⟩
  · unfold SRN
    field_simp
    ring
  · unfold MRN
    field_simp
    ring

/-- δ → 0 で (S − πℓ²/G)/T → 4π²C、(M − ℓ/G)/T² → 2π²C、C = ℓ³/G -/
theorem rn_schwarzian {G l : ℝ} (hG : G ≠ 0) (hl : 0 < l) :
    Tendsto (fun δ => TRN l (l + δ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ => (SRN G (l + δ) - π * l ^ 2 / G) / TRN l (l + δ)) (𝓝[>] 0) (𝓝 (4 * π ^ 2 * (l ^ 3 / G))) ∧
    Tendsto (fun δ => (MRN G l (l + δ) - l / G) / TRN l (l + δ) ^ 2) (𝓝[>] 0) (𝓝 (2 * π ^ 2 * (l ^ 3 / G))) := by
  have hl' := hl.ne'
  have p' := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have c : ContinuousAt (fun δ : ℝ => ((l + δ) ^ 2 - l ^ 2) / (4 * π * (l + δ) ^ 3)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp [hl', p']
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero, sub_self, zero_div] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : (0 : ℝ) < δ := hδ
    exact (TRN_eq (by positivity)).symm
  · have c : ContinuousAt (fun δ : ℝ => 4 * π ^ 2 * (l + δ) ^ 3 / G) 0 := by fun_prop
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have e : 4 * π ^ 2 * (l + 0) ^ 3 / G = 4 * π ^ 2 * (l ^ 3 / G) := by ring
    rw [e] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨a, b, -⟩ := rn_thermo hG hl hδ
    rw [b, mul_div_cancel_right₀ _ a.ne']
  · have c : ContinuousAt (fun δ : ℝ => 8 * π ^ 2 * (l + δ) ^ 5 / (G * (2 * l + δ) ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp [hl', hG]
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have e : 8 * π ^ 2 * (l + 0) ^ 5 / (G * (2 * l + 0) ^ 2) = 2 * π ^ 2 * (l ^ 3 / G) := by
      simp only [add_zero]
      field_simp
      ring
    rw [e] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨a, -, b⟩ := rn_thermo hG hl hδ
    rw [b, mul_div_cancel_right₀ _ (pow_ne_zero 2 a.ne')]

/-- T/λ → x₀/(2πℓ²)：首の極限の時刻 τ で測った温度は、円板の θ の周期 2π から出る 1/β_τ と同じ -/
theorem temperature_scaled {l : ℝ} (hl : 0 < l) (x0 : ℝ) :
    Tendsto (fun lam => TRN l (l + lam * x0) / lam) (𝓝[≠] 0) (𝓝 (x0 / (2 * π * l ^ 2))) := by
  have hl' := hl.ne'
  have p' := Real.pi_ne_zero
  have c : ContinuousAt (fun lam : ℝ => x0 * (2 * l + lam * x0) / (4 * π * (l + lam * x0) ^ 3)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hl', p']
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have e : x0 * (2 * l + 0 * x0) / (4 * π * (l + 0 * x0) ^ 3) = x0 / (2 * π * l ^ 2) := by
    simp only [zero_mul, add_zero]
    field_simp
    ring
  rw [e] at t
  have ev : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), l + lam * x0 ≠ 0 := by
    have c : ContinuousAt (fun lam : ℝ => l + lam * x0) 0 := by fun_prop
    exact (c.eventually_ne (by simpa using hl')).filter_mono nhdsWithin_le_nhds
  refine t.congr' ?_
  filter_upwards [ev, self_mem_nhdsWithin] with lam h1 h2
  have h3 : lam ≠ 0 := h2
  rw [TRN_eq h1]
  field_simp
  ring

/-- λ は消える -/
theorem lam_cancels {lam C βt : ℝ} (h : lam ≠ 0) : lam * (2 * π ^ 2 * C / (lam * βt)) = 2 * π ^ 2 * C / βt := by
  rw [← mul_div_assoc, mul_div_mul_left _ _ h]

/-- G₂ = G/(4π)、φ₀ = ℓ²、φ_r = 2ℓ³ のとき φ₀/(4G₂) = πℓ²/G、φ_r/(8πG₂) = φ_r/(2G) = ℓ³/G -/
theorem coupling_value {G l : ℝ} (hG : G ≠ 0) (φr : ℝ) :
    l ^ 2 / (4 * (G / (4 * π))) = π * l ^ 2 / G ∧ φr / (8 * π * (G / (4 * π))) = φr / (2 * G) ∧ 2 * l ^ 3 / (2 * G) = l ^ 3 / G := by
  have p' := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- (S − S₀)/T − (M − M₀)/T² → 2π²C：4 次元の自由エネルギーの主要項は円板の鞍点の値と同じ -/
theorem rn_free_energy {G l : ℝ} (hG : G ≠ 0) (hl : 0 < l) :
    Tendsto (fun δ => (SRN G (l + δ) - π * l ^ 2 / G) / TRN l (l + δ) - (MRN G l (l + δ) - l / G) / TRN l (l + δ) ^ 2) (𝓝[>] 0)
      (𝓝 (2 * π ^ 2 * (l ^ 3 / G))) := by
  obtain ⟨-, a, b⟩ := rn_schwarzian hG hl
  have c := a.sub b
  have e : 4 * π ^ 2 * (l ^ 3 / G) - 2 * π ^ 2 * (l ^ 3 / G) = 2 * π ^ 2 * (l ^ 3 / G) := by ring
  rwa [e] at c

/-! ### 接合の位置 -/

/-- 大域座標の計量 (ℓ²/sin²u)(−dτ² + du²) の τ 一定の線で、首の中心 u = π/2 から u_c までの長さが L なら
sinh(L/ℓ) = cot u_c、sin u_c = 1/cosh(L/ℓ) -/
theorem junction_from_length {l uc L : ℝ} (hl : l ≠ 0) (h0 : 0 < uc) (h1 : uc ≤ π / 2) (hL : L = ∫ u in uc..(π / 2), l / sin u) :
    sinh (L / l) = cos uc / sin uc ∧ sin uc = 1 / cosh (L / l) := by
  have hpi := Real.pi_pos
  have pos : ∀ u ∈ Set.uIcc uc (π / 2), 0 < sin u := fun u hu => by
    rw [Set.uIcc_of_le h1] at hu
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  have d : ∀ u ∈ Set.uIcc uc (π / 2), HasDerivAt (fun v => -(l * arsinh (cos v / sin v))) (l / sin u) u := fun u hu => by
    have s := pos u hu
    have a := ((Real.hasDerivAt_cos u).div (Real.hasDerivAt_sin u) s.ne')
    have b := ((Real.hasDerivAt_arsinh (cos u / sin u)).comp u a).const_mul l |>.neg
    refine b.congr_deriv ?_
    have r : √(1 + (cos u / sin u) ^ 2) = 1 / sin u := by
      have : 1 + (cos u / sin u) ^ 2 = (1 / sin u) ^ 2 := by
        have := s.ne'
        field_simp
      rw [this, Real.sqrt_sq (by positivity)]
    rw [r]
    have s' := s.ne'
    field_simp
    linear_combination l * sin u ^ 2 * Real.sin_sq_add_cos_sq u
  have ci : ContinuousOn (fun u => l / sin u) (Set.uIcc uc (π / 2)) :=
    continuousOn_const.div Real.continuous_sin.continuousOn fun u hu => (pos u hu).ne'
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable
  rw [← hL, Real.cos_pi_div_two, zero_div, Real.arsinh_zero, mul_zero, neg_zero, zero_sub, neg_neg] at i
  have s := pos uc Set.left_mem_uIcc
  have e : L / l = arsinh (cos uc / sin uc) := by rw [i, mul_div_cancel_left₀ _ hl]
  rw [e, Real.sinh_arsinh, Real.cosh_arsinh]
  refine ⟨rfl, ?_⟩
  have : 1 + (cos uc / sin uc) ^ 2 = (1 / sin uc) ^ 2 := by
    have := s.ne'
    field_simp
  rw [this, Real.sqrt_sq (by positivity), one_div_one_div]

/-- 円板の半径 ρ_b = L/ℓ の境界では ε = β/(2π sinh(L/ℓ))。L → ∞ で ε → 0⁺ -/
theorem long_neck {l β : ℝ} (hl : 0 < l) (hβ : 0 < β) :
    (∀ L : ℝ, 0 < L → 0 < β / (2 * π * sinh (L / l)) ∧ arsinh (β / (2 * π * (β / (2 * π * sinh (L / l))))) = L / l) ∧
    Tendsto (fun L => β / (2 * π * sinh (L / l))) atTop (𝓝[>] 0) := by
  have p := Real.pi_pos
  have sp : ∀ L : ℝ, 0 < L → 0 < sinh (L / l) := fun L hL => Real.sinh_pos_iff.mpr (div_pos hL hl)
  refine ⟨fun L hL => ?_, ?_⟩
  · have s := sp L hL
    refine ⟨by positivity, ?_⟩
    have e : β / (2 * π * (β / (2 * π * sinh (L / l)))) = sinh (L / l) := by
      have := s.ne'
      field_simp
      ring
    rw [e, Real.arsinh_sinh]
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have a : Tendsto (fun L : ℝ => sinh (L / l)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hl)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
        exact Real.self_le_sinh_iff.mpr (div_nonneg hL hl.le)
      exact tendsto_const_nhds.div_atTop (a.const_mul_atTop (by positivity))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have := sp L hL
      show (0 : ℝ) < β / (2 * π * sinh (L / l))
      positivity

end CFT.NeckBH
