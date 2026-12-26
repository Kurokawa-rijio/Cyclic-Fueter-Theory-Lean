/-
  半直線の部分は、x ≥ 0 で指数的に小さい（VI.8-B の道具）。

  （1）固有値は 0 以上（`Eig.E_nonneg`）
  （2）ν ≥ −1/2、ε ≤ r²、x ≥ 0 なら |ρ_ν(x)| ≤ e^{−x²/2ε}e^{−r²/ε}（`ra_small`）
-/
import CFT.Quantum.PacketSpread
import CFT.Quantum.CoherentSolution

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent

variable {ε : ℝ} {ι : Type}

/-- 定理（中）：固有値は 0 以上 -/
theorem E_nonneg (S : Eig ε ι) (hε : ε ≠ 0) (i : ι) : 0 ≤ S.E i := by
  classical
  have dχ : De 1 (S.χ i) := De.of (S.D0 i) (S.b0 i)
  have dχ1 : De 1 (S.χ1 i) := De.of (S.D0 i) (S.b1 i)
  have c0 := S.cont i
  have c1 : Continuous (S.χ1 i) := continuous_iff_continuousAt.2 fun f => (S.d1 i f).continuousAt
  have i1 : Integrable fun f => ε ^ 2 * S.χ1 i f ^ 2 + V f * S.χ i f ^ 2 := by
    refine De.int ?_ ((continuous_const.mul (c1.pow 2)).add (V_cont.mul (c0.pow 2)))
    exact ((Dm.wk (Dm.num (ε ^ 2)) (dχ1.mul11 dχ1)).add (Dm.wk Dm.V (dχ.mul11 dχ))).congr fun _ f => by ring
  have i2 : Integrable fun f => S.E i * (S.χ i f * S.χ i f) := ((dχ.mul11 dχ).int (c0.mul c0)).const_mul _
  have hd : ∀ f, HasDerivAt (fun f => ε ^ 2 * (S.χ i f * S.χ1 i f)) ((ε ^ 2 * S.χ1 i f ^ 2 + V f * S.χ i f ^ 2) - S.E i * (S.χ i f * S.χ i f)) f := fun f => by
    refine (((S.d0 i f).mul (S.d1 i f)).const_mul (ε ^ 2)).congr_deriv ?_
    field_simp
    ring
  have lim := De.lim (Dm.wk (Dm.num (ε ^ 2)) (dχ.mul11 dχ1) : De 2 fun f => ε ^ 2 * (S.χ i f * S.χ1 i f))
  have ft := integral_of_hasDerivAt_of_tendsto hd (i1.sub i2) lim.2 lim.1
  rw [integral_sub i1 i2, integral_mul_left, S.orth_int, if_pos rfl, mul_one] at ft
  have : 0 ≤ ∫ f, (ε ^ 2 * S.χ1 i f ^ 2 + V f * S.χ i f ^ 2) := integral_nonneg fun f => add_nonneg (by positivity) (mul_nonneg (V_nonneg f) (sq_nonneg _))
  linarith

theorem nu_ge (S : Eig ε ι) (hε : 0 < ε) (i : ι) : -(1 / 2) ≤ nu ε S.E i := by
  unfold nu
  rw [le_div_iff₀ (by positivity)]
  linarith [E_nonneg S hε.ne' i]

variable {r ν : ℝ}

/-- 定理（中・主）：半直線の部分の評価 -/
theorem ra_small (hε : 0 < ε) (hr : 0 < r) (h1 : ε ≤ r ^ 2) (hν : -(1 / 2) ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    ‖ra ε r ν x‖ ≤ Real.exp (-(x ^ 2 / (2 * ε))) * Real.exp (-(r ^ 2 / ε)) := by
  have q1 : 1 ≤ r ^ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have b : ∀ τ ∈ Ioi (0 : ℝ), ‖1 * ck ε (rz r τ) x * rw' ν τ‖ ≤ Real.exp (-(x ^ 2 / (2 * ε))) * Real.exp (-(r ^ 2 / ε)) * Real.exp (-τ) := fun τ hτ => by
    have t0 : 0 < τ := hτ
    rw [one_mul, norm_mul, ray_abs, rw_abs, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : 1 + 2 * τ ≤ Real.exp τ ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (2 * τ)
      push_cast
      linarith
    have e2 : (-x ^ 2 / 2 - 2 * x * (r * Real.exp τ) - (r * Real.exp τ) ^ 2) / ε
        = -(x ^ 2 / (2 * ε)) - 2 * x * (r * Real.exp τ) / ε - r ^ 2 / ε * Real.exp τ ^ 2 := by field_simp; ring
    have e3 : 0 ≤ 2 * x * (r * Real.exp τ) / ε := by positivity
    have e4 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ r ^ 2 / ε)
    have e5 := mul_le_mul_of_nonneg_right q1 t0.le
    have e6 := mul_le_mul_of_nonneg_right hν t0.le
    rw [e2]
    linarith
  have iE : IntegrableOn (fun τ : ℝ => Real.exp (-(x ^ 2 / (2 * ε))) * Real.exp (-(r ^ 2 / ε)) * Real.exp (-τ)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  unfold ra
  refine (norm_integral_le_of_norm_le iE (ae_restrict_of_forall_mem measurableSet_Ioi b)).trans (le_of_eq ?_)
  rw [integral_mul_left, integral_exp_neg_Ioi_zero, mul_one]

end CFT.WavePacket
