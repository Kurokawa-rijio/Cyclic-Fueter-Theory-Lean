import CFT.Spherical.R2PhiAuxAEndpoint

/-
  PHI-0.94-d2b1b1b5b1a2a1a の細分:
  端点 bound E2 = Q(u,v)/Q(u,0) ≤ 2（Q = r²WW_u/(1-W²)）を3因子に分ける。
    E2 = F_r · F_W · F_Wu,
    F_r = (r/r₀)²,  F_W = [W/(1-W²)]/[W₀/(1-W₀²)],  F_Wu = W_u/W_u0
  （添字0は帽子 v=0 の値）。目標 bound は
    F_r ≤ 1,  F_W ≤ 7/5,  F_Wu ≤ 4/3
  で、積は 28/15 < 2。格子診断（float、証明ではない、u≤v∈[0.87,0.885]）:
  F_r 最大 ≲1（v について非増加）、F_W 最大 1.377637（余裕 0.022363）、
  F_Wu 最大 1.289661（余裕 0.043672）、積最大 1.719762（19回の E2 と一致）。
  新葉: d2b1b1b5b1a2a1a1（F_r≤1、r_v≤0 の輸送）、
        d2b1b1b5b1a2a1a2（F_W≤7/5 端点認定）、
        d2b1b1b5b1a2a1a3（F_Wu≤4/3 端点認定）、いずれも OPEN。
  本モジュールは因子分解と積 bound の代数のみを主張する。
-/

namespace CFT.R2PhiAuxAFactors

/-- 3因子分解: E2 = F_r · F_W · F_Wu。 -/
theorem endpoint_ratio_factorised {r r0 W W0 Wu Wu0 : ℝ}
    (hr0 : r0 ≠ 0) (hW0 : W0 ≠ 0) (hWu0 : Wu0 ≠ 0)
    (hs : (1:ℝ) - W ^ 2 ≠ 0) (hs0 : (1:ℝ) - W0 ^ 2 ≠ 0) :
    (r ^ 2 * W * Wu / (1 - W ^ 2)) / (r0 ^ 2 * W0 * Wu0 / (1 - W0 ^ 2))
      = (r / r0) ^ 2 * ((W / (1 - W ^ 2)) / (W0 / (1 - W0 ^ 2)))
        * (Wu / Wu0) := by
  field_simp
  ring

/-- F_r ≤ 1: 0 < r ≤ r₀ なら (r/r₀)² ≤ 1。 -/
theorem fr_le_one {r r0 : ℝ} (hr : 0 < r) (hle : r ≤ r0) :
    (r / r0) ^ 2 ≤ 1 := by
  have hr0 : 0 < r0 := lt_of_lt_of_le hr hle
  rw [div_pow, div_le_one (by positivity : (0:ℝ) < r0 ^ 2)]
  exact pow_le_pow_left₀ hr.le hle 2

/-- 目標 bound の積: 1 · (7/5) · (4/3) = 28/15 < 2。 -/
theorem target_product_lt_two : (1:ℝ) * (7 / 5) * (4 / 3) = 28 / 15
    ∧ (28:ℝ) / 15 < 2 := by
  constructor <;> norm_num

/-- 組立て: 3因子が目標 bound をみたせば E2 ≤ 28/15 < 2。 -/
theorem endpoint_le_of_factors {Fr FW FWu : ℝ}
    (hFr0 : 0 ≤ Fr) (hFW0 : 0 ≤ FW) (hFWu0 : 0 ≤ FWu)
    (hFr : Fr ≤ 1) (hFW : FW ≤ 7 / 5) (hFWu : FWu ≤ 4 / 3) :
    Fr * FW * FWu ≤ 28 / 15 ∧ Fr * FW * FWu < 2 := by
  have h1 : Fr * FW ≤ 1 * (7 / 5) :=
    mul_le_mul hFr hFW hFW0 (by norm_num)
  have h2 : Fr * FW * FWu ≤ (1 * (7 / 5)) * (4 / 3) :=
    mul_le_mul h1 hFWu hFWu0 (by positivity)
  constructor
  · linarith [h2]
  · linarith [h2]

/-- F_W の対数微分の符号: W_v ≥ 0、0 < W < 1 なら
    T2 = W_v(1+W²)/(W(1-W²)) ≥ 0（F_W は v について非減少の入力）。 -/
theorem t2_nonneg {W Wv : ℝ} (hW : 0 < W) (hW1 : W < 1) (hWv : 0 ≤ Wv) :
    0 ≤ Wv * (1 + W ^ 2) / (W * (1 - W ^ 2)) := by
  apply div_nonneg (by positivity)
  apply mul_nonneg hW.le
  nlinarith [sq_nonneg (W - 1)]

/-- F_Wu の対数微分の符号: Ω, W, 1-W², W_u が正なら
    T3 = ΩW(1-W²)/(2r²W_u) ≥ 0（F_Wu は v について非減少の入力）。 -/
theorem t3_nonneg {Om r W Wu : ℝ} (hOm : 0 ≤ Om) (hr : r ≠ 0)
    (hW : 0 ≤ W) (hs : 0 ≤ (1:ℝ) - W ^ 2) (hWu : 0 < Wu) :
    0 ≤ Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu) := by
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg hOm hW) hs
  · positivity

end CFT.R2PhiAuxAFactors
