import CFT.Spherical.R2PhiAuxAMassE

/-
  PHI-0.94 の単調性入力のうち T3 := ΩW(1−W²)/(2r²W_u)
  （= (log W_u)_v）の u 増加を、v 方向の輸送方程式へ帰着する。
  s := 1−W²、E := 1 + 2r_u r_v/Ω とし、場の方程式
  W_uv = ΩWs/(2r²)、r_uv = Ω(s²−r²)/(2r³) − r_u r_v/r、
  ∂_v(Ω_u/Ω) = −2r_uv/r − Ωs²/r⁴ を使う。

  D := Q − P、Q := W_u(1−3W²)/(Ws) − 2r_u/r、
  P := W_uu/W_u − Ω_u/Ω と置くと (log T3)_u = D であり、
  ∂_v P = T3·D + Ω(2s²−r²E)/r⁴、
  ∂_v Q = Ω(1−3W²)/(2r²) − W_u W_v(3W⁴+1)/(W²s²)
          − Ω(2s²−r²E)/r⁴ + Ω(s²+r²E−r²)/r⁴、
  したがって輸送方程式
  ∂_v D + T3·D = Ω(1−3W²)/(2r²) − W_u W_v(3W⁴+1)/(W²s²)
                 + Ω(−3s²+3r²E−r²)/r⁴ =: RHS
  が成り立つ。Misner–Sharp 型の括弧 2s²−r²E は符号 − で
  二度現れる（相殺はしない）。

  帽子 v = 0（θ = u/√2、W = sin θ、r = s = Ω = cos²θ、
  W_u = cos θ/√2、W_uu = −sin θ/2、r_u/r = Ω_u/Ω = −√2 tan θ）
  では P = tan θ/√2、
  D(u,0) = (1−3sin²θ)/(√2 sin θ cos θ) + 3 tan θ/√2
  （帯 u ∈ [0.87, 0.885] の診断では D(u,0) ∈ [1.489, 1.501]、
  RHS ∈ [−2.246, −0.599]、∫|RHS| dv ≤ 1.077、
  D の帯内最小は隅 (0.885, 0.885) の 0.206）。

  積分因子は exp(∫₀^v T3 dt) = W_u(u,v)/W_u(u,0) であり、
  μ := W_u(u,v)/W_u(u,0) ∈ (0, 4/3] と
  |∫₀^v μ·RHS dt| ≤ ∫|RHS| dv < D(u,0) が立てば
  D(u,v) ≥ (3/4)(D(u,0) − ∫|RHS| dv) > 0、すなわち
  T3 の u 増加が従う。残る認定は RHS の帯プロファイル
  （∫|RHS| dv の上界）と μ ≤ 4/3（F_Wu の bound）である。
  検証記録 全 PASS（恒等式は厳密、格子は診断）。
-/

namespace CFT.R2PhiAuxAT3Transport

/-- (log T3)_u = D := Q − P の商微分形。 -/
theorem log_t3_u_eq {W Om r Wu ru Wuu Ou : ℝ}
    (hW : W ≠ 0) (hs : 1 - W ^ 2 ≠ 0) (hr : r ≠ 0) (hWu : Wu ≠ 0)
    (hOm : Om ≠ 0) :
    Ou / Om + Wu / W - 2 * W * Wu / (1 - W ^ 2) - 2 * ru / r - Wuu / Wu
      = (Wu * (1 - 3 * W ^ 2) / (W * (1 - W ^ 2)) - 2 * ru / r)
        - (Wuu / Wu - Ou / Om) := by
  field_simp
  ring

/-- ∂_v P の分解: W_uuv = W_uv(Ω_u/Ω + Q) と
    ∂_v(Ω_u/Ω) = −2r_uv/r − Ωs²/r⁴ のもと
    ∂_v P = T3·D + Ω(2s²−r²E)/r⁴。 -/
theorem dv_p_decomposition {W Om r Wu Wv ru rv Wuu Ou : ℝ}
    (hW : W ≠ 0) (hs : 1 - W ^ 2 ≠ 0) (hr : r ≠ 0) (hWu : Wu ≠ 0)
    (hOm : Om ≠ 0) :
    (Om * W * (1 - W ^ 2) / (2 * r ^ 2))
        * (Ou / Om + (Wu * (1 - 3 * W ^ 2) / (W * (1 - W ^ 2))
            - 2 * ru / r)) / Wu
      - Wuu * (Om * W * (1 - W ^ 2) / (2 * r ^ 2)) / Wu ^ 2
      - (-2 * (Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3)
            - ru * rv / r) / r - Om * (1 - W ^ 2) ^ 2 / r ^ 4)
    = (Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu))
        * ((Wu * (1 - 3 * W ^ 2) / (W * (1 - W ^ 2)) - 2 * ru / r)
            - (Wuu / Wu - Ou / Om))
      + Om * (2 * (1 - W ^ 2) ^ 2
          - r ^ 2 * (1 + 2 * ru * rv / Om)) / r ^ 4 := by
  field_simp
  ring

/-- ∂_v Q の分解（g = (1−3W²)/(Ws)、g' = −(3W⁴+1)/(W²s²)）。 -/
theorem dv_q_decomposition {W Om r Wu Wv ru rv : ℝ}
    (hW : W ≠ 0) (hs : 1 - W ^ 2 ≠ 0) (hr : r ≠ 0) (hOm : Om ≠ 0) :
    (Om * W * (1 - W ^ 2) / (2 * r ^ 2)) * ((1 - 3 * W ^ 2)
        / (W * (1 - W ^ 2)))
      + Wu * (-(3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2)) * Wv
      - 2 * (Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3)
          - ru * rv / r) / r + 2 * ru * rv / r ^ 2
    = Om * (1 - 3 * W ^ 2) / (2 * r ^ 2)
      - Wu * Wv * (3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2)
      - Om * (2 * (1 - W ^ 2) ^ 2
          - r ^ 2 * (1 + 2 * ru * rv / Om)) / r ^ 4
      + Om * ((1 - W ^ 2) ^ 2
          + r ^ 2 * (1 + 2 * ru * rv / Om) - r ^ 2) / r ^ 4 := by
  field_simp
  ring

/-- 輸送方程式 ∂_v D + T3·D = RHS の Ω 部分の簡約:
    (s²+r²E−r²) − 2(2s²−r²E) = −3s²+3r²E−r²。 -/
theorem rhs_omega_part {s r E : ℝ} :
    (s ^ 2 + r ^ 2 * E - r ^ 2) - 2 * (2 * s ^ 2 - r ^ 2 * E)
      = -3 * s ^ 2 + 3 * r ^ 2 * E - r ^ 2 := by
  ring

/-- RHS ≤ 0 の十分条件: Ω, r > 0、1−3W² ≤ 0、W_u W_v ≥ 0、
    −3s²+3r²E−r² ≤ 0。 -/
theorem rhs_nonpos_of_signs {W Om r Wu Wv E : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hW : W ≠ 0) (hs : 1 - W ^ 2 ≠ 0)
    (h1 : 1 - 3 * W ^ 2 ≤ 0) (hprod : 0 ≤ Wu * Wv)
    (h2 : -3 * (1 - W ^ 2) ^ 2 + 3 * r ^ 2 * E - r ^ 2 ≤ 0) :
    Om * (1 - 3 * W ^ 2) / (2 * r ^ 2)
      - Wu * Wv * (3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2)
      + Om * (-3 * (1 - W ^ 2) ^ 2 + 3 * r ^ 2 * E - r ^ 2) / r ^ 4
      ≤ 0 := by
  have t1 : Om * (1 - 3 * W ^ 2) / (2 * r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hOm) h1) (by positivity)
  have t2 : 0 ≤ Wu * Wv * (3 * W ^ 4 + 1)
      / (W ^ 2 * (1 - W ^ 2) ^ 2) := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg hprod (by positivity)
  have t3 : Om * (-3 * (1 - W ^ 2) ^ 2 + 3 * r ^ 2 * E - r ^ 2)
      / r ^ 4 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hOm) h2) (by positivity)
  linarith

/-- 帽子での D の値の代数形（a = √2、sn = sin θ、cs = cos θ）:
    Q(u,0) − P(u,0) = (1−3sn²)/(a·sn·cs) + 3(sn/cs)/a。 -/
theorem hat_d_value {a sn cs : ℝ} (ha : a ≠ 0) (hsn : sn ≠ 0)
    (hcs : cs ≠ 0) :
    (cs / a) * (1 - 3 * sn ^ 2) / (sn * cs ^ 2)
        + 2 * a * (sn / cs) - (sn / cs) / a
      = (1 - 3 * sn ^ 2) / (a * sn * cs) + 3 * (sn / cs) / a
        + (2 * a - 4 / a) * (sn / cs) := by
  field_simp
  ring

/-- a² = 2 のもと帽子の式は (1−3sn²)/(a·sn·cs) + 3(sn/cs)/a。 -/
theorem hat_d_value_sqrt2 {a sn cs : ℝ} (ha : a ≠ 0) (ha2 : a ^ 2 = 2)
    (hsn : sn ≠ 0) (hcs : cs ≠ 0) :
    (cs / a) * (1 - 3 * sn ^ 2) / (sn * cs ^ 2)
        + 2 * a * (sn / cs) - (sn / cs) / a
      = (1 - 3 * sn ^ 2) / (a * sn * cs) + 3 * (sn / cs) / a := by
  have h : 2 * a - 4 / a = 0 := by
    field_simp
    nlinarith [ha2]
  rw [hat_d_value ha hsn hcs, h]
  simp

/-- 積分因子の組立て: μ ∈ (0, 4/3]、μ·D = D₀ + J、|J| ≤ I < D₀
    なら D ≥ (3/4)(D₀ − I) > 0。 -/
theorem d_pos_of_transport {D D0 J I mu : ℝ}
    (hmu : 0 < mu) (hmu' : mu ≤ 4 / 3)
    (hJ : |J| ≤ I) (hI : I < D0) (hD : mu * D = D0 + J) :
    3 / 4 * (D0 - I) ≤ D ∧ 0 < D := by
  have hJ' : -I ≤ J := neg_le_of_abs_le hJ
  have hpos : 0 < D0 - I := by linarith
  have hmuD : D0 - I ≤ mu * D := by linarith
  constructor
  · have : 3 / 4 * (D0 - I) ≤ 3 / 4 * (mu * D) := by linarith
    have hDpos : 0 < D := by
      by_contra hc
      push_neg at hc
      have : mu * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (le_of_lt hmu) hc
      linarith
    nlinarith [this, hDpos, hmu', hpos]
  · by_contra hc
    push_neg at hc
    have : mu * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt hmu) hc
    linarith

end CFT.R2PhiAuxAT3Transport
