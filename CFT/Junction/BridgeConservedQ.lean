/-
  条件 5（橋）の第2段：エネルギーの停留で W を決めると橋はできない（保存量による no-go）

  時間対称な初期データ（ℓ = 1、K = 2ℓ² = 2）で、計量を固定して YM のエネルギー
      E[W] = ∫ ds [2W′² + (1 − W²)²/r²]      （体積要素 4πr² が 1/r² と打ち消し合う）
  を停留させると W″ = −W(1 − W²)/r²（r′ の項は出ない）。拘束
      r″ = ((1 − r′²) − K((1 − W²)²/(2r²) + W′²))/(2r)
  と合わせた (r, r′, W, W′) の系には保存量がある：
      Q = r(r′² − 1 + KW′² − K(1 − W²)²/(2r²))，  dQ/ds = 0      （`bridgeQ_conserved`）
  （A(r)r′² + B + CW′² + D(1 − W²)² の形を仮定して dQ/ds = 0 を課すと一意に決まる。別の検討の結果を
  ここで代数として検算した。物理的には Q = −2(m − 4πG r³ p_r)、m = (r/2)(1 − r′²) は質量、p_r は動径の応力。）
  * 帽子（r = sin s、W = cos s）では Q = 0（`cap_Q_zero`）。正則な中心 r → 0 から出る解は、b によらずすべて Q = 0。
  * 首（BR、r = 1、W = 0）では Q = −2（`neck_Q`）。首のまわりの周期軌道も Q ≈ −2 + 2ε² < 0。
  * Q = 0 で r′ = 0 の点では e_W := W′²/2 − (1 − W²)²/(4r²) = 1/4 > 0（`turning_point_energy`）：W はポテンシャルの
    山 W = ±1 を越える側にいて、首のまわりで振動できない。とくに (r, r′, W) = (1, 0, 0) なら W′² = 1（`equator_slope`）で、
    これは帽子の赤道そのもの。
  結論：Q は保存し、正則な中心側は 0、首側は −2 なので、エネルギーの停留で W を決める限り、帽子から首へ行く解はない
  （近づく解もない）。数値（b = −0.5〜100 の射撃）でも、正則に閉じるのは b = ½（トールマン）だけ。
  したがって橋の W は「固定した計量の上での YM の釣り合い」ではない。経過関数 N を重みに入れると
      dQ/ds = −2K r W′² N′/N
  となり、橋には ∫ r W′² N′/N ds = ½（K = 2）が要る：W′ のある所で外向きに増える経過関数（赤方偏移）が必要。
  この式の導出は別の検討によるもので、数値で確かめた（Lean では示していない）。
-/
import Mathlib

namespace CFT.BridgeQ

/-- 保存量 Q = r(r′² − 1 + KW′² − K(1 − W²)²/(2r²)) -/
noncomputable def bridgeQ (K r r1 W w1 : ℝ) : ℝ :=
  r * (r1 ^ 2 - 1 + K * w1 ^ 2 - K * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))

/-- 保存則：連鎖律で書いた dQ/ds に、拘束の r″ と停留の W″ を代入すると 0 -/
theorem bridgeQ_conserved (K r r1 W w1 : ℝ) (hr : r ≠ 0) :
    r1 * (r1 ^ 2 - 1 + K * w1 ^ 2 - K * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
      + r * (2 * r1 * (((1 - r1 ^ 2) - K * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2) + w1 ^ 2)) / (2 * r))
        + 2 * K * w1 * (-W * (1 - W ^ 2) / r ^ 2)
        + 2 * K * (1 - W ^ 2) * W * w1 / r ^ 2
        + K * (1 - W ^ 2) ^ 2 * r1 / r ^ 3) = 0 := by
  field_simp <;> ring

/-- 帽子（r = s、r′ = c、W = c、W′ = −s、s² + c² = 1）では Q = 0 -/
theorem cap_Q_zero (s c : ℝ) (hs : s ≠ 0) (h : s ^ 2 + c ^ 2 = 1) : bridgeQ 2 s c c (-s) = 0 := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  unfold bridgeQ
  rw [h1]
  have h2 : 2 * (s ^ 2) ^ 2 / (2 * s ^ 2) = s ^ 2 := by
    field_simp <;> ring
  rw [h2]
  have h3 : c ^ 2 - 1 + 2 * (-s) ^ 2 - s ^ 2 = 0 := by linarith
  rw [h3, mul_zero]

/-- 首（r = 1、r′ = 0、W = 0、W′ = 0）では Q = −2 -/
theorem neck_Q : bridgeQ 2 1 0 0 0 = -2 := by
  unfold bridgeQ; norm_num

/-- Q = 0 かつ r′ = 0 の点では e_W = W′²/2 − (1 − W²)²/(4r²) = 1/4（K = 2） -/
theorem turning_point_energy (r W w1 : ℝ) (hr : r ≠ 0) (hQ : bridgeQ 2 r 0 W w1 = 0) :
    w1 ^ 2 / 2 - (1 - W ^ 2) ^ 2 / (4 * r ^ 2) = 1 / 4 := by
  unfold bridgeQ at hQ
  have h0 : (0 : ℝ) ^ 2 - 1 + 2 * w1 ^ 2 - 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) = 0 := by
    rcases mul_eq_zero.mp hQ with h | h
    · exact absurd h hr
    · exact h
  have e : w1 ^ 2 / 2 - (1 - W ^ 2) ^ 2 / (4 * r ^ 2)
      = ((0 : ℝ) ^ 2 - 1 + 2 * w1 ^ 2 - 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) / 4 + 1 / 4 := by
    field_simp <;> ring
  rw [e, h0]
  norm_num

/-- (r, r′, W) = (1, 0, 0) で Q = 0 なら W′² = 1（帽子の赤道） -/
theorem equator_slope (w1 : ℝ) (hQ : bridgeQ 2 1 0 0 w1 = 0) : w1 ^ 2 = 1 := by
  unfold bridgeQ at hQ
  norm_num at hQ
  linarith

/-- 正則な中心側（Q = 0）と首（Q = −2）は Q の値が違う -/
theorem center_neck_differ : bridgeQ 2 1 0 0 0 ≠ 0 := by
  rw [neck_Q]; norm_num

end CFT.BridgeQ
