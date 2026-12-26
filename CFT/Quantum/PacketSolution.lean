/-
  Ψ = N Σc_iφ_{ν_i}(x)χ_i(f) は、平面全体で C² 級の厳密な解である（VI.8-B の道具）。

  ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ（`psiT_sol`）。
-/
import CFT.Quantum.PacketState

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent

variable {ε R : ℝ} {ι : Type}

/-- 補題（軽）：2 回微分できて 2 階の微分が連続なら C² 級 -/
theorem c2_of {g g1 g2 : ℝ → ℂ} (h0 : ∀ x, HasDerivAt g (g1 x) x) (h1 : ∀ x, HasDerivAt g1 (g2 x) x) (h2 : Continuous g2) : ContDiff ℝ 2 g := by
  have e0 : deriv g = g1 := funext fun x => (h0 x).deriv
  have e1 : deriv g1 = g2 := funext fun x => (h1 x).deriv
  have k1 : ContDiff ℝ 1 g1 := contDiff_one_iff_deriv.2 ⟨fun x => (h1 x).differentiableAt, by rw [e1]; exact h2⟩
  have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f₂ := g)).2 ⟨fun x => (h0 x).differentiableAt, by simp, by rw [e0]; exact k1⟩
  rwa [one_add_one_eq_two] at this

theorem ph_c2 (hε : 0 < ε) {r : ℝ} (hr : 0 < r) (ν : ℝ) : ContDiff ℝ 2 (ph0 ε r ν) := by
  refine c2_of (ph0_deriv hε hr) (ph1_deriv hε hr) ?_
  have hε' : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hε.ne')
  have c0 : Continuous (ph0 ε r ν) := continuous_iff_continuousAt.2 fun x => (ph0_deriv hε hr x).continuousAt
  have e : ph2 ε r ν = fun x : ℝ => ((x : ℂ) ^ 2 * ph0 ε r ν x - (2 * ν + 1) * ε * ph0 ε r ν x) / ε ^ 2 := funext fun x => by
    rw [eq_div_iff hε']
    linear_combination -(phi_eq (ν := ν) hε hr x)
  rw [e]
  exact (((continuous_ofReal.pow 2).mul c0).sub (continuous_const.mul c0)).div_const _

/-- χ_i を複素数値で見たもの（定義） -/
noncomputable def xc (S : Eig ε ι) (i : ι) (f : ℝ) : ℂ := S.χ i f
noncomputable def xc1 (S : Eig ε ι) (i : ι) (f : ℝ) : ℂ := S.χ1 i f
noncomputable def xc2 (S : Eig ε ι) (i : ι) (f : ℝ) : ℂ := ((V f - S.E i) / ε ^ 2 * S.χ i f : ℝ)

theorem xc_d (S : Eig ε ι) (i : ι) (f : ℝ) : HasDerivAt (xc S i) (xc1 S i f) f := (S.d0 i f).ofReal_comp
theorem xc1_d (S : Eig ε ι) (i : ι) (f : ℝ) : HasDerivAt (xc1 S i) (xc2 S i f) f := (S.d1 i f).ofReal_comp
theorem xc_c2 (S : Eig ε ι) (i : ι) : ContDiff ℝ 2 (xc S i) :=
  c2_of (xc_d S i) (xc1_d S i) (continuous_ofReal.comp (((V_cont.sub continuous_const).div_const _).mul (S.cont i)))

/-- 定理（中）：C² 級 -/
theorem psiT_c2 (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : ContDiff ℝ 2 (psiT R S s α β) := by
  have hr : 0 < R / 2 := by positivity
  exact contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_const.mul ((ph_c2 hε hr _).comp contDiff_fst)).mul ((xc_c2 S i).comp contDiff_snd))

/-- 定理（重・主）：厳密な解 -/
theorem psiT_sol (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) :
    (ε : ℂ) ^ 2 * (deriv (deriv fun x => psiT R S s α β (x, q.2)) q.1 - deriv (deriv fun f => psiT R S s α β (q.1, f)) q.2)
      = ((q.1 ^ 2 - CFT.UniformStates.pot q.2 : ℝ) : ℂ) * psiT R S s α β q := by
  have hr : 0 < R / 2 := by positivity
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have x1 : ∀ x, HasDerivAt (fun x => psiT R S s α β (x, q.2)) (Nx ε R * ∑ i ∈ s, ci' α β i * ph1 ε (R / 2) (nu ε S.E i) x * xc S i q.2) x := fun x =>
    (HasDerivAt.sum fun i _ => ((ph0_deriv hε hr x).const_mul (ci' α β i)).mul_const (xc S i q.2)).const_mul _
  have x2 : ∀ x, HasDerivAt (fun x => (Nx ε R : ℂ) * ∑ i ∈ s, ci' α β i * ph1 ε (R / 2) (nu ε S.E i) x * xc S i q.2)
      (Nx ε R * ∑ i ∈ s, ci' α β i * ph2 ε (R / 2) (nu ε S.E i) x * xc S i q.2) x := fun x =>
    (HasDerivAt.sum fun i _ => ((ph1_deriv hε hr x).const_mul (ci' α β i)).mul_const (xc S i q.2)).const_mul _
  have f1 : ∀ f, HasDerivAt (fun f => psiT R S s α β (q.1, f)) (Nx ε R * ∑ i ∈ s, ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * xc1 S i f) f := fun f =>
    (HasDerivAt.sum fun i _ => (xc_d S i f).const_mul (ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1)).const_mul _
  have f2 : ∀ f, HasDerivAt (fun f => (Nx ε R : ℂ) * ∑ i ∈ s, ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * xc1 S i f)
      (Nx ε R * ∑ i ∈ s, ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * xc2 S i f) f := fun f =>
    (HasDerivAt.sum fun i _ => (xc1_d S i f).const_mul (ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1)).const_mul _
  have ex : deriv (fun x => psiT R S s α β (x, q.2)) = _ := funext fun x => (x1 x).deriv
  have ef : deriv (fun f => psiT R S s α β (q.1, f)) = _ := funext fun f => (f1 f).deriv
  rw [ex, ef, (x2 q.1).deriv, (f2 q.2).deriv]
  unfold psiT
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, mul_left_comm _ (Nx ε R : ℂ)]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p := phi_eq (ν := nu ε S.E i) hε hr q.1
  have hn : (2 * (nu ε S.E i : ℂ) + 1) * ε = S.E i := by
    unfold nu
    push_cast
    field_simp
    ring
  rw [hn] at p
  have hx : (ε : ℂ) ^ 2 * xc2 S i q.2 = (V q.2 - S.E i) * xc S i q.2 := by
    unfold xc2 xc
    push_cast
    field_simp
  show (ε : ℂ) ^ 2 * (ci' α β i * ph2 ε (R / 2) (nu ε S.E i) q.1 * xc S i q.2 - ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * xc2 S i q.2)
    = ((q.1 ^ 2 - V q.2 : ℝ) : ℂ) * (ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * xc S i q.2)
  push_cast
  linear_combination -(ci' α β i * xc S i q.2) * p - ci' α β i * ph0 ε (R / 2) (nu ε S.E i) q.1 * hx

end CFT.WavePacket
