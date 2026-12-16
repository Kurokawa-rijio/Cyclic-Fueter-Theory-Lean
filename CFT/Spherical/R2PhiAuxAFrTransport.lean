import CFT.Spherical.R2PhiAuxAFactors

/-
  PHI-0.94-d2b1b1b5b1a2a1a1:
  3因子のうち F_r = (r/r₀)² ≤ 1 を、拘束 C_v の輸送で閉じる。

  q := r_v/Ω と置くと、拘束
    C_v := r_vv − (Ω_v/Ω)·r_v + 2W_v²/r
  （`CFT.WedgePropagation.wedgeCv` の jet 読み）に対して厳密に
    q_v = C_v/Ω − 2W_v²/(rΩ)
  なので、C_v = 0・r > 0・Ω > 0 のもと q_v ≤ 0。帽子では
  r_v(u,0) ≡ 0（E2-2c-2 `e2_ray_rv_eq_zero`、C¹ 仮定つき）なので
  q(u,0) = 0、よって q ≤ 0、r_v = Ωq ≤ 0、r は v について非増加で
  r(u,v) ≤ r(u,0)、すなわち F_r ≤ 1。区間認定は不要で、残る入力は
  C_v = 0（拘束伝播）と r, Ω > 0 と帽子の r_v = 0 のみ。
  格子診断（float、証明ではない）: 帽子 Rv 最大絶対値 6.0e-18、
  Rv 最大 9.3e-19（全域 ≤ 0）、C_v 残差最大 3.8e-6、F_r 最大 1。
  検証 `phi094_auxa_fr_検証スクリプト` 全 PASS。
  本モジュールは恒等式・符号・単調性・組立てのみを主張する。
-/

open Set

namespace CFT.R2PhiAuxAFrTransport

/-- q = r_v/Ω の v 微分の厳密式:
    (r_vv·Ω − r_v·Ω_v)/Ω² = C_v/Ω − 2W_v²/(rΩ)。 -/
theorem q_deriv_eq {rv rvv Om Ov r Wv : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    (rvv * Om - rv * Ov) / Om ^ 2
      = (rvv - Ov / Om * rv + 2 * Wv ^ 2 / r) / Om
        - 2 * Wv ^ 2 / (r * Om) := by
  field_simp
  ring

/-- 拘束 C_v = 0 のもと q_v = −2W_v²/(rΩ) ≤ 0（r, Ω > 0）。 -/
theorem q_deriv_nonpos {rv rvv Om Ov r Wv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r)
    (hCv : rvv - Ov / Om * rv + 2 * Wv ^ 2 / r = 0) :
    (rvv * Om - rv * Ov) / Om ^ 2 ≤ 0 := by
  rw [q_deriv_eq hOm.ne' hr.ne', hCv]
  simp only [zero_div, zero_sub]
  exact neg_nonpos.mpr (div_nonneg (by positivity) (mul_pos hr hOm).le)

/-- 輸送: q の微分が (0,v) で非正で q(0) = 0 なら q(v) ≤ 0。 -/
theorem q_nonpos_of_deriv_nonpos {q : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hcont : ContinuousOn q (Icc (0:ℝ) v))
    (hdiff : DifferentiableOn ℝ q (interior (Icc (0:ℝ) v)))
    (hderiv : ∀ t ∈ interior (Icc (0:ℝ) v), deriv q t ≤ 0)
    (hq0 : q 0 = 0) :
    q v ≤ 0 := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) v) hcont hdiff hderiv
  have hle := hanti (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  rw [hq0] at hle
  exact hle

/-- q = r_v/Ω ≤ 0、Ω > 0 なら r_v ≤ 0。 -/
theorem rv_nonpos_of_q_nonpos {rv Om : ℝ} (hOm : 0 < Om)
    (hq : rv / Om ≤ 0) : rv ≤ 0 := by
  by_contra h
  push_neg at h
  exact absurd (div_pos h hOm) (not_lt.mpr hq)

/-- r の v 切片の微分が (0,v) で非正なら r(v) ≤ r(0)。 -/
theorem r_le_cap_of_deriv_nonpos {r : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hcont : ContinuousOn r (Icc (0:ℝ) v))
    (hdiff : DifferentiableOn ℝ r (interior (Icc (0:ℝ) v)))
    (hderiv : ∀ t ∈ interior (Icc (0:ℝ) v), deriv r t ≤ 0) :
    r v ≤ r 0 := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) v) hcont hdiff hderiv
  exact hanti (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv

/-- 組立て: 0 < r ≤ r₀ なら F_r = (r/r₀)² ≤ 1（20回 `fr_le_one`）。 -/
theorem fr_le_one_of_r_le_cap {r r0 : ℝ} (hr : 0 < r) (hle : r ≤ r0) :
    (r / r0) ^ 2 ≤ 1 :=
  CFT.R2PhiAuxAFactors.fr_le_one hr hle

end CFT.R2PhiAuxAFrTransport
