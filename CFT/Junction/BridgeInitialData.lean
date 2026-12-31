/-
  条件 5（橋）の第1段：時間対称な初期データとしての橋の土台

  時間対称なデータ（外曲率 0、電場 0）では、運動量の拘束とガウスの法則は自動的にみたされ、残る拘束は
  一般のハミルトン拘束 `CFT.E2.e2HamC` だけ（K = 2ℓ²、ℓ² = 4πG/g²）：
      ³R = 2(1 − r′² − 2rr″)/r² = K((1 − W²)²/r⁴ + 2W′²/r²)
  ここで橋の候補を「両端がトールマンの帽子（r = ℓ sin σ、W = cos σ、σ = s/ℓ）、中央が BR の首（r = ℓ、W = 0）の
  滑らかな初期データ (r(s), W(s)) の一パラメータ族」と定める（首の長さ L が族のパラメータ）。この段は、その族の
  両端と、W = r′（スピン接続型）では橋が作れない理由を代数で示す。

  * 帽子は拘束をちょうどみたし、³R = 6/ℓ²（`cap_curvature`・`cap_satisfies`）。
  * 首（BR）は拘束をちょうどみたし、³R = 2/ℓ²（`neck_satisfies`、曲率は `CFT.E2.e2_junction_curv_neck`）。
  * スピン接続型（W = r′、W′ = r″）に限ると、帽子の上の各点で拘束は r″ について
        2ℓ r″ (s + ℓ r″) = 0   すなわち r″ ∈ {0, −sin σ/ℓ}       （`cap_two_roots`、s = sin σ）
    の二根をもち、二根の差は sin σ/ℓ > 0（`roots_separated`）。二根は合流しないので、連続な r″ が一方の根から
    他方へ移ることはできない（中間値の定理。この連続性の議論は Lean では形式化していない）。
    したがって帽子と首を滑らかにつなぐデータでは、どこかで W ≠ r′ でなければならない。そのずれ 2(W − r′) は
    `CFT.QG3b` の「共役とパリティのずれ」と同じ量。接合点（σ = π/2）での二根は既存の
    `CFT.E2.e2_spin_junction_two_values` と一致する。
  * 首のまわりの線形化：W = W′ = r′ = 0、r = ℓ + x では拘束から
        r″ = x(2ℓ + x)/(2(ℓ + x)³) = x/ℓ² − x²(5ℓ² + 6ℓx + 2x²)/(2ℓ²(ℓ + x)³)    （`neck_exact`・`neck_linear`）
    すなわち x″ = x/ℓ²（双曲型）で、首は鞍点。帽子の側から首へは、x ∝ e^{−s/ℓ} の一つの条件で指数的に近づける。
  数値（ℓ = 1、W の尾を一パラメータで与えて継ぎ目 s₁ を射撃）：無限に長い首で s₁* = 1.37933、1.45490、
  1.48915（パラメータ 1, 2, 3）、s = 16 で |r − 1| ≲ 10⁻⁷〜10⁻⁹。有限の首でも根があり、首が長くなると無限の値へ収束。
  ³R は 6 から 2 へ連続に移る。橋の領域で max|W − r′| ≈ 0.07〜0.22。
  この数値の W の継ぎ目は C¹ まで。C^∞ の族の存在は、首の半径 1、つなぎ目が短い場合に
  SmoothDumbbell の exists_smooth_dumbbell で示した。未確認：W は自由なデータ（族は一意でない。エネルギー最小で選ぶのが候補）、時間発展は見ていない。
-/
import CFT.Junction.E2GeneralConstraint

namespace CFT.Bridge

open CFT.E2

/-- 帽子の曲率：r = ℓs、r′ = c、r″ = −s/ℓ（s = sin σ、c = cos σ）で ³R = 6/ℓ² -/
theorem cap_curvature (l s c : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    2 * (1 - c ^ 2 - 2 * (l * s) * (-s / l)) / (l * s) ^ 2 = 6 / l ^ 2 := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [h1]
  field_simp <;> ring

/-- 帽子は拘束をちょうどみたす（W = cos σ、W′ = −sin σ/ℓ） -/
theorem cap_satisfies (l s c : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    e2HamC (2 * l ^ 2) (l * s) c (-s / l) c (-s / l) := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  unfold e2HamC
  rw [cap_curvature l s c hl hs h, h1]
  field_simp <;> ring

/-- 首（BR、r = ℓ、W = 0）は拘束をちょうどみたす -/
theorem neck_satisfies (l : ℝ) (hl : l ≠ 0) : e2HamC (2 * l ^ 2) l 0 0 0 0 := by
  unfold e2HamC
  field_simp <;> ring

/-- スピン接続型の帽子の上の二根：拘束 ⟺ r″ = 0 ∨ r″ = −s/ℓ -/
theorem cap_two_roots (l s c q : ℝ) (hl : l ≠ 0) (hs : s ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    e2HamC (2 * l ^ 2) (l * s) c q c q ↔ q = 0 ∨ q = -s / l := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  have hd : l ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 hs)
  have e : 2 * (1 - c ^ 2 - 2 * (l * s) * q) / (l * s) ^ 2
      - 2 * l ^ 2 * ((1 - c ^ 2) ^ 2 / (l * s) ^ 4 + 2 * q ^ 2 / (l * s) ^ 2)
      = -4 * l * q * (s + l * q) / (l ^ 2 * s ^ 2) := by
    rw [h1]
    field_simp <;> ring
  unfold e2HamC
  rw [← sub_eq_zero, e, div_eq_zero_iff, or_iff_left hd]
  constructor
  · intro h0
    have h2 : l * q * (s + l * q) = 0 := by linear_combination (-1 / 4 : ℝ) * h0
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hl
      · exact Or.inl h4
    · right
      rw [eq_div_iff hl]
      linarith
  · rintro (h2 | h2)
    · rw [h2]; ring
    · have h3 : l * (-s / l) = -s := by
        field_simp <;> ring
      rw [h2, h3]
      ring

/-- 二根の差は s/ℓ で、s > 0、ℓ > 0 なら正（二根は合流しない） -/
theorem roots_separated (l s : ℝ) (hl : 0 < l) (hs : 0 < s) : 0 - (-s / l) = s / l ∧ 0 < s / l := by
  exact ⟨by ring, div_pos hs hl⟩

/-- 首のまわり（W = W′ = r′ = 0、r = ℓ + x）の拘束の解 r″ の厳密な形 -/
theorem neck_exact (l x : ℝ) (hl : l ≠ 0) (hlx : l + x ≠ 0) :
    ((1 - 0 ^ 2) - 2 * l ^ 2 * ((1 - 0 ^ 2) ^ 2 / (2 * (l + x) ^ 2) + 0 ^ 2)) / (2 * (l + x))
      = x * (2 * l + x) / (2 * (l + x) ^ 3) := by
  field_simp <;> ring

/-- 線形化：r″ = x/ℓ² ＋ 二次の残り（首は双曲型の鞍点） -/
theorem neck_linear (l x : ℝ) (hl : l ≠ 0) (hlx : l + x ≠ 0) :
    x * (2 * l + x) / (2 * (l + x) ^ 3) - x / l ^ 2
      = -x ^ 2 * (5 * l ^ 2 + 6 * l * x + 2 * x ^ 2) / (2 * l ^ 2 * (l + x) ^ 3) := by
  field_simp <;> ring

end CFT.Bridge
