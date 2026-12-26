/-
  厳密な解 Ψ = N Σc_iφ_{ν_i}(x)χ_i(f) と、その二つの部分（VI.8-B の道具）。

  Ψ = Ψ₀ + Ψ_r（`psiT_split`）。Ψ₀ = ∫_{−π}^{π}ψ_ηdη、Ψ_r は半直線の部分で、x ≥ 0 で
  ∫|Ψ_r(x, f)|²df ≤ 4N²e^{−x²/ε}e^{−R²/2ε}（`psir_f`）。
-/
import CFT.Quantum.PacketRay
import CFT.Quantum.PacketExpect

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε R : ℝ} {ι : Type}

/-- 係数 c_i（定義） -/
noncomputable def ci' (α β : ι → ℝ) (i : ι) : ℂ := α i + β i * I

/-- 厳密な解（定義） -/
noncomputable def psiT (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℂ :=
  Nx ε R * ∑ i ∈ s, ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * S.χ i q.2

/-- 半直線の部分（定義） -/
noncomputable def psir (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℂ :=
  ∑ i ∈ s, (Nx ε R * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra ε (R / 2) (nu ε S.E i) q.1) * S.χ i q.2

/-- 定理（中・主）：Ψ = Ψ₀ + Ψ_r -/
theorem psiT_split (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) :
    psiT R S s α β q = sup nu0 (psi R S s α β) q + psir R S s α β q := by
  have e0 : sup nu0 (psi R S s α β) q = ∑ i ∈ s, Nx ε R * ci' α β i * ci ε (R / 2) (nu ε S.E i) q.1 * S.χ i q.2 := by
    have e1 : ∀ η, psi R S s α β η q = ∑ i ∈ s, (Nx ε R * ci' α β i * S.χ i q.2) * (ck ε (zc (R / 2) η) q.1 * ph (nu ε S.E i) η) := fun η => by
      unfold psi Xw
      rw [uw_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold gm ci' ph
      push_cast
      ring
    have ii : ∀ i ∈ s, Integrable (fun η => (Nx ε R * ci' α β i * S.χ i q.2) * (ck ε (zc (R / 2) η) q.1 * ph (nu ε S.E i) η)) nu0 := fun i _ => by
      have hc : Continuous fun η => ck ε (zc (R / 2) η) q.1 * ph (nu ε S.E i) η :=
        ((hk_cont ε (R / 2)).comp (continuous_const.prod_mk continuous_id)).mul (ph_cont _)
      exact (continuous_const.mul hc).integrableOn_Ioc
    unfold sup
    rw [integral_congr_ae (Eventually.of_forall e1), integral_finset_sum _ ii]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_left]
    unfold ci nu0
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    ring
  rw [e0]
  unfold psiT psir ph0
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- 補題（中）：係数つきの和の大きさ -/
theorem coef_sq (S : Eig ε ι) (s : Finset ι) (g : ι → ℂ) : ∫ f, ‖∑ i ∈ s, g i * S.χ i f‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h := uw_norm S s (fun i => (g i).re) (fun i => (g i).im) 0
  have e : ∀ f, uw S s (fun i => (g i).re) (fun i => (g i).im) 0 f = ∑ i ∈ s, g i * S.χ i f := fun f => by
    rw [uw_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gm
    rw [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, re_add_im]
  simp only [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_eq_abs, Complex.sq_abs, normSq_apply]
  ring

/-- 定理（中・主）：半直線の部分の、f についての大きさ -/
theorem psir_f (hε : 0 < ε) (hR : 0 < R) (h1 : ε ≤ (R / 2) ^ 2) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ f, ‖psir R S s α β (x, f)‖ ^ 2 ≤ 4 * Nx ε R ^ 2 * (Real.exp (-(x ^ 2 / (2 * ε))) * Real.exp (-((R / 2) ^ 2 / ε))) ^ 2 := by
  refine (le_of_eq (coef_sq S s fun i => (Nx ε R : ℂ) * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra ε (R / 2) (nu ε S.E i) x)).trans ?_
  set T := Real.exp (-(x ^ 2 / (2 * ε))) * Real.exp (-((R / 2) ^ 2 / ε))
  have b : ∀ i ∈ s, ‖(Nx ε R : ℂ) * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra ε (R / 2) (nu ε S.E i) x‖ ^ 2
      ≤ (α i ^ 2 + β i ^ 2) * (4 * Nx ε R ^ 2 * T ^ 2) := fun i _ => by
    have r := ra_small hε (by positivity : 0 < R / 2) h1 (nu_ge S hε i) hx
    have r2 := pow_le_pow_left₀ (norm_nonneg _) r 2
    have c : ‖ci' α β i‖ ^ 2 = α i ^ 2 + β i ^ 2 := by
      unfold ci'; rw [Complex.norm_eq_abs, Complex.sq_abs, normSq_add_mul_I]
    have sn : ‖-(2 * (Real.sin (Real.pi * nu ε S.E i) : ℂ))‖ ^ 2 ≤ 4 := by
      rw [norm_neg, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, _root_.sq_abs]
      norm_num
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * nu ε S.E i), sq_nonneg (Real.cos (Real.pi * nu ε S.E i))]
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, c, norm_real, Real.norm_eq_abs, _root_.sq_abs]
    have k := mul_le_mul sn r2 (sq_nonneg _) (by norm_num)
    have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ Nx ε R ^ 2 * (α i ^ 2 + β i ^ 2))
    linarith
  refine (Finset.sum_le_sum b).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hs

end CFT.WavePacket
