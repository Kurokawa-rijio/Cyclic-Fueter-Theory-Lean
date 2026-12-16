/-
  条件 5（橋）の第3段：残る類（W ≠ r′ かつ非定常）に対する必要条件

  既存の排除は二つある。スピン接続型 W = r′ では帽子の上の拘束が二根に分離し
  （`CFT.Bridge.cap_two_roots`）、計量固定で YM エネルギーを停留させる類では保存量
  Q が帽子側で 0、首で −2 と食い違う（`CFT.BridgeQ`）。したがって橋が存在するなら
  W ≠ r′ の場所があり、かつ経過関数 N の重みが効く非定常な類でなければならない。
  この段は存在を主張せず、その類がみたすべき必要条件を代数と積分の形で固定する。

  経過関数で重み付けしたエネルギー ∫ N[2W′² + (1−W²)²/r²] ds の停留は
  W″ = −W(1−W²)/r² − (N′/N)W′ を与え、a := N′/N と置くと保存量の微分は
      dQ/ds = −2K r W′² a
  になる（`bridgeQ_deriv_lapse`）。K = 2 では帽子 Q = 0 から首 Q = −2 への移行に
      ∫ r W′² a ds = 1/2
  が必要であり（`integral_necessity`）、とくに W′ ≠ 0 かつ a > 0 の点が存在する
  （`exists_lapse_growth`）。a ≤ 0 のまま、W′ = 0 のまま、定常（a = 0）のままでは
  移行できない。符号は一方向であり、経過関数は W′ のある所で外向きに増えなければ
  ならない。

  帽子の切片（r = ℓs、r′ = W = c、s² + c² = 1）では拘束は r″ を W′ から一意に決める：
      r″ = −ℓ(W′)²/s   （`cap_constraint_iff`）
  ずれ e := r″ + s/ℓ、d := (W′ − r″) と置くと拘束は
      (d + e)² = (s/ℓ)(2d + e)   （`cap_deviation_eq`）
  と同値で、2d + e ≥ 0 が必要である。軸方向には隙間がある：r″ が帽子の値のまま
  （e = 0）なら d = 0 か d = 2s/ℓ（W′ の符号反転）しかなく、W′ − r″ = 0 のまま
  （d = 0）なら e = 0 か e = s/ℓ しかない。一方、接方向 e = −2d は d ≠ 0 では
  厳密解ではなく、解の曲線は原点でこの接方向に接して曲がる。すなわちずれは
  一方向だけでは小さいまま出発できず、r″ と W′ のずれを連動させなければならない。

  首の点（r = 1、r′ = W = 0、K = 2）では拘束は r″ = −(W′)² を与える
  （`neck_constraint_iff`）：W′ ≠ 0 なら r″ < 0 であり、首の鞍点方向 x″ = x/ℓ²
  とは逆向きに曲がる。

  未解決の核心は変わらない：これらの必要条件をみたす大域解の存在そのもの。
  ここで示すのは必要条件の切り分けまでであり、十分性・存在は主張しない。
-/
import CFT.Junction.BridgeConservedQ
import CFT.Junction.BridgeInitialData

namespace CFT.BridgeLapse

open CFT.E2 CFT.BridgeQ

/-- 経過関数つき停留の方程式：W″ = −W(1−W²)/r² − aW′（a = N′/N）は
    W″ + aW′ + W(1−W²)/r² = 0 に代入すると 0 になる（代数の恒等式。同値の一方向の核） -/
theorem lapse_stationarity (r W w1 a : ℝ) :
    (-W * (1 - W ^ 2) / r ^ 2 - a * w1) + a * w1 + W * (1 - W ^ 2) / r ^ 2 = 0 := by
  ring

/-- 保存量の微分（経過関数つき）：連鎖律に拘束の r″ と停留の W″ を代入すると
    dQ/ds = −2K r W′² a -/
theorem bridgeQ_deriv_lapse (K r r1 W w1 a : ℝ) (hr : r ≠ 0) :
    r1 * (r1 ^ 2 - 1 + K * w1 ^ 2 - K * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
      + r * (2 * r1 * (((1 - r1 ^ 2) - K * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2) + w1 ^ 2)) / (2 * r))
        + 2 * K * w1 * (-W * (1 - W ^ 2) / r ^ 2 - a * w1)
        + 2 * K * (1 - W ^ 2) * W * w1 / r ^ 2
        + K * (1 - W ^ 2) ^ 2 * r1 / r ^ 3)
      = -2 * K * r * w1 ^ 2 * a := by
  field_simp <;> ring

/-- K = 2 の場合：dQ/ds = −4 r W′² a -/
theorem bridgeQ_deriv_lapse_K2 (r r1 W w1 a : ℝ) (hr : r ≠ 0) :
    r1 * (r1 ^ 2 - 1 + 2 * w1 ^ 2 - 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2))
      + r * (2 * r1 * (((1 - r1 ^ 2) - 2 * ((1 - W ^ 2) ^ 2 / (2 * r ^ 2) + w1 ^ 2)) / (2 * r))
        + 2 * 2 * w1 * (-W * (1 - W ^ 2) / r ^ 2 - a * w1)
        + 2 * 2 * (1 - W ^ 2) * W * w1 / r ^ 2
        + 2 * (1 - W ^ 2) ^ 2 * r1 / r ^ 3)
      = -4 * r * w1 ^ 2 * a := by
  have h := bridgeQ_deriv_lapse 2 r r1 W w1 a hr
  linarith [h]

/-- a ≤ 0、K, r > 0 なら −2K r w₁² a ≥ 0（不等式・軽）。
    （解説：これが dQ/ds であることは上の bridgeQ_deriv_lapse による。
    「Q は減らない」という区間での単調性はこの定理の型には入っていない） -/
theorem deriv_nonneg_of_a_nonpos (K r w1 a : ℝ) (hK : 0 < K) (hr : 0 < r)
    (ha : a ≤ 0) : 0 ≤ -2 * K * r * w1 ^ 2 * a := by
  have h1 : 0 ≤ 2 * K * r * w1 ^ 2 := by positivity
  have h2 : (2 * K * r * w1 ^ 2) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 ha
  linarith

/-- a ≥ 0 なら dQ/ds ≤ 0（K, r > 0） -/
theorem deriv_nonpos_of_a_nonneg (K r w1 a : ℝ) (hK : 0 < K) (hr : 0 < r)
    (ha : 0 ≤ a) : -2 * K * r * w1 ^ 2 * a ≤ 0 := by
  have h1 : 0 ≤ 2 * K * r * w1 ^ 2 := by positivity
  have h2 : 0 ≤ (2 * K * r * w1 ^ 2) * a := mul_nonneg h1 ha
  linarith

/-- dQ/ds < 0 ⟺ W′ ≠ 0 かつ a > 0（K, r > 0） -/
theorem deriv_neg_iff (K r w1 a : ℝ) (hK : 0 < K) (hr : 0 < r) :
    -2 * K * r * w1 ^ 2 * a < 0 ↔ w1 ≠ 0 ∧ 0 < a := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simp at h
    · by_contra ha
      push_neg at ha
      exact absurd h (not_lt.mpr (deriv_nonneg_of_a_nonpos K r w1 a hK hr ha))
  · rintro ⟨hw, ha⟩
    have h1 : 0 < 2 * K * r * w1 ^ 2 := by positivity
    have h2 : 0 < (2 * K * r * w1 ^ 2) * a := mul_pos h1 ha
    linarith

/-- dQ/ds = 0 ⟺ W′ = 0 または a = 0（K, r ≠ 0） -/
theorem deriv_eq_zero_iff (K r w1 a : ℝ) (hK : K ≠ 0) (hr : r ≠ 0) :
    -2 * K * r * w1 ^ 2 * a = 0 ↔ w1 = 0 ∨ a = 0 := by
  constructor
  · intro h
    have h1 : (2 * K * r * w1 ^ 2) * a = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left
      have h3 : w1 ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h4 | h4
        · rcases mul_eq_zero.mp h4 with h5 | h5
          · rcases mul_eq_zero.mp h5 with h6 | h6
            · norm_num at h6
            · exact absurd h6 hK
          · exact absurd h5 hr
        · exact h4
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h3
    · exact Or.inr h2
  · rintro (rfl | rfl) <;> simp

/-- 定常（a = 0）では dQ/ds = 0：保存量の no-go に戻る -/
theorem deriv_zero_of_stationary (K r w1 : ℝ) : -2 * K * r * w1 ^ 2 * (0 : ℝ) = 0 := by
  ring

/-- 積分の必要条件：Q の移行 −2 = ∫(−4 r W′² a) なら ∫ r W′² a = 1/2 -/
theorem integral_necessity (r w1 a : ℝ → ℝ) (u v : ℝ)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * a x)) :
    ∫ x in u..v, r x * (w1 x) ^ 2 * a x = 1 / 2 := by
  rw [intervalIntegral.integral_const_mul] at h
  linarith

/-- W′ ≠ 0 かつ a > 0 の点が存在する：経過関数は W′ のある所で増えなければならない -/
theorem exists_lapse_growth (r w1 a : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hr : ∀ x, 0 < r x)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * a x)) :
    ∃ x, 0 < a x ∧ w1 x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hle : ∀ x, r x * (w1 x) ^ 2 * a x ≤ 0 := by
    intro x
    by_cases ha : 0 < a x
    · rw [hcon x ha]
      simp
    · push_neg at ha
      have h1 : 0 ≤ r x * (w1 x) ^ 2 := mul_nonneg (le_of_lt (hr x)) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos h1 ha
  have hInt := integral_necessity r w1 a u v h
  have hnonneg : 0 ≤ ∫ x in u..v, -(r x * (w1 x) ^ 2 * a x) :=
    intervalIntegral.integral_nonneg_of_forall huv (fun x => neg_nonneg.mpr (hle x))
  rw [intervalIntegral.integral_neg, hInt] at hnonneg
  norm_num at hnonneg

/-- a ≤ 0 のままでは Q は 0 から −2 へ移れない -/
theorem no_transition_of_a_nonpos (r w1 a : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hr : ∀ x, 0 < r x) (ha : ∀ x, a x ≤ 0)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * a x)) : False := by
  obtain ⟨x, hax, -⟩ := exists_lapse_growth r w1 a u v huv hr h
  exact absurd hax (not_lt.mpr (ha x))

/-- W′ = 0 のままでは Q は移れない -/
theorem no_transition_of_w1_zero (r w1 a : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hr : ∀ x, 0 < r x) (hw : ∀ x, w1 x = 0)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * a x)) : False := by
  obtain ⟨x, -, hwx⟩ := exists_lapse_growth r w1 a u v huv hr h
  exact hwx (hw x)

/-- 定常（a = 0）のままでは Q は移れない -/
theorem no_transition_stationary (r w1 : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hr : ∀ x, 0 < r x)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * (0 : ℝ))) : False :=
  no_transition_of_a_nonpos r w1 (fun _ => 0) u v huv hr (fun _ => le_refl 0) h

/-- 帽子の切片での拘束の残差の因数分解 -/
theorem cap_residual (l s c q p : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1) :
    2 * (1 - c ^ 2 - 2 * (l * s) * q) / (l * s) ^ 2
      - 2 * l ^ 2 * ((1 - c ^ 2) ^ 2 / (l * s) ^ 4 + 2 * p ^ 2 / (l * s) ^ 2)
      = -4 * (l * p ^ 2 + q * s) / (l * s ^ 2) := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [h1]
  field_simp <;> ring

/-- 帽子の切片では拘束 ⟺ r″ = −ℓ(W′)²/s：r″ は W′ から一意に決まる -/
theorem cap_constraint_iff (l s c q p : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1) :
    e2HamC (2 * l ^ 2) (l * s) c q c p ↔ q = -l * p ^ 2 / s := by
  unfold e2HamC
  rw [← sub_eq_zero, cap_residual l s c q p hl hs h]
  constructor
  · intro h0
    have hd : l * s ^ 2 ≠ 0 := mul_ne_zero hl (pow_ne_zero 2 hs)
    rw [div_eq_zero_iff, or_iff_left hd] at h0
    have h1 : l * p ^ 2 + q * s = 0 := by linarith
    rw [eq_div_iff hs]
    linarith
  · intro hq
    rw [hq]
    field_simp <;> ring

/-- 帽子の切片で拘束をみたせば r″ ≤ 0（ℓ, s > 0） -/
theorem cap_rpp_nonpos (l s c q p : ℝ) (hl : 0 < l) (hs : 0 < s)
    (h : s ^ 2 + c ^ 2 = 1) (hC : e2HamC (2 * l ^ 2) (l * s) c q c p) : q ≤ 0 := by
  rw [(cap_constraint_iff l s c q p (ne_of_gt hl) (ne_of_gt hs) h)] at hC
  rw [hC]
  have h1 : 0 ≤ l * p ^ 2 / s := div_nonneg (mul_nonneg (le_of_lt hl) (sq_nonneg p)) (le_of_lt hs)
  have h2 : -l * p ^ 2 / s = -(l * p ^ 2 / s) := by ring
  rw [h2]
  linarith

/-- 帽子の切片で r″ = 0 ⟺ W′ = 0 -/
theorem cap_rpp_eq_zero_iff (l s c q p : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1) (hC : e2HamC (2 * l ^ 2) (l * s) c q c p) :
    q = 0 ↔ p = 0 := by
  rw [(cap_constraint_iff l s c q p hl hs h)] at hC
  rw [hC]
  constructor
  · intro h0
    have h1 : l * p ^ 2 = 0 := by
      rw [div_eq_zero_iff] at h0
      rcases h0 with h2 | h2
      · linarith
      · exact absurd h2 hs
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hl
    · exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
  · rintro rfl
    simp

/-- ずれの形：r″ = −s/ℓ + e、W′ = −s/ℓ + e + d（d = W′ − r″）での残差 -/
theorem cap_deviation_residual (l s c d e : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1) :
    2 * (1 - c ^ 2 - 2 * (l * s) * (-s / l + e)) / (l * s) ^ 2
      - 2 * l ^ 2 * ((1 - c ^ 2) ^ 2 / (l * s) ^ 4
        + 2 * (-s / l + e + d) ^ 2 / (l * s) ^ 2)
      = -(4 / s ^ 2) * (d + e) ^ 2 + (4 / (l * s)) * (2 * d + e) := by
  have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
  rw [h1]
  field_simp <;> ring

/-- ずれの拘束：ハミルトン拘束が成り立てば (d + e)² = (s/ℓ)(2d + e)（一方向） -/
theorem cap_deviation_eq (l s c d e : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1)
    (hC : e2HamC (2 * l ^ 2) (l * s) c (-s / l + e) c (-s / l + e + d)) :
    (d + e) ^ 2 = (s / l) * (2 * d + e) := by
  unfold e2HamC at hC
  have hres := cap_deviation_residual l s c d e hl hs h
  have h0 : -(4 / s ^ 2) * (d + e) ^ 2 + (4 / (l * s)) * (2 * d + e) = 0 := by
    rw [← hres, hC, sub_self]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp at h0
  have key : 4 * s * (l * (d + e) ^ 2 - s * (2 * d + e)) = 0 := by
    linear_combination -h0
  have key2 : l * (d + e) ^ 2 = s * (2 * d + e) := by
    have h4s : (4 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) hs
    rcases mul_eq_zero.mp key with h3 | h3
    · exact absurd h3 h4s
    · linarith
  rw [div_mul_eq_mul_div, eq_div_iff hl]
  linear_combination key2

/-- ずれの必要条件：2d + e ≥ 0（ℓ, s > 0） -/
theorem cap_deviation_rhs_nonneg (l s c d e : ℝ) (hl : 0 < l) (hs : 0 < s)
    (h : s ^ 2 + c ^ 2 = 1)
    (hC : e2HamC (2 * l ^ 2) (l * s) c (-s / l + e) c (-s / l + e + d)) :
    0 ≤ 2 * d + e := by
  have heq := cap_deviation_eq l s c d e (ne_of_gt hl) (ne_of_gt hs) h hC
  have h1 : 0 ≤ (s / l) * (2 * d + e) := by rw [← heq]; exact sq_nonneg _
  exact nonneg_of_mul_nonneg_right h1 (div_pos hs hl)

/-- ずれの大きさの bound：(d + e)² ≤ (s/ℓ)(2|d| + |e|) -/
theorem cap_deviation_bound (l s c d e : ℝ) (hl : 0 < l) (hs : 0 < s)
    (h : s ^ 2 + c ^ 2 = 1)
    (hC : e2HamC (2 * l ^ 2) (l * s) c (-s / l + e) c (-s / l + e + d)) :
    (d + e) ^ 2 ≤ (s / l) * (2 * |d| + |e|) := by
  have heq := cap_deviation_eq l s c d e (ne_of_gt hl) (ne_of_gt hs) h hC
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (div_pos hs hl))
  calc 2 * d + e ≤ 2 * |d| + |e| := by
        have h1 : d ≤ |d| := le_abs_self d
        have h2 : e ≤ |e| := le_abs_self e
        linarith
    _ = 2 * |d| + |e| := rfl

/-- 軸方向の隙間（W′ 側）：e = 0 なら d = 0 か d = 2s/ℓ（W′ の符号反転） -/
theorem cap_axis_wprime_gap (l s c d : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1)
    (hC : e2HamC (2 * l ^ 2) (l * s) c (-s / l + 0) c (-s / l + 0 + d)) :
    d = 0 ∨ d = 2 * s / l := by
  have heq := cap_deviation_eq l s c d 0 hl hs h hC
  simp only [add_zero] at heq
  have h1 : d * (d - 2 * s / l) = 0 := by
    have : d ^ 2 = (s / l) * (2 * d) := heq
    field_simp at this ⊢
    linarith [this]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · right
    linarith

/-- 軸方向の隙間（r″ 側）：d = 0 なら e = 0 か e = s/ℓ（二根の分離のずれ表示） -/
theorem cap_axis_rpp_gap (l s c e : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1)
    (hC : e2HamC (2 * l ^ 2) (l * s) c (-s / l + e) c (-s / l + e + 0)) :
    e = 0 ∨ e = s / l := by
  have heq := cap_deviation_eq l s c 0 e hl hs h hC
  simp only [zero_add, mul_zero, zero_mul] at heq
  have h1 : e * (e - s / l) = 0 := by
    have : e ^ 2 = (s / l) * e := heq
    field_simp at this ⊢
    linarith [this]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · right
    linarith

/-- 接方向 e = −2d は d ≠ 0 では厳密解でない：解の曲線は曲がる -/
theorem cap_tangent_not_solution (l s c d : ℝ) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : s ^ 2 + c ^ 2 = 1) (hd : d ≠ 0) :
    ¬ e2HamC (2 * l ^ 2) (l * s) c (-s / l + (-2 * d)) c (-s / l + (-2 * d) + d) := by
  intro hC
  have heq := cap_deviation_eq l s c d (-2 * d) hl hs h hC
  have h1 : (d + -2 * d) ^ 2 = d ^ 2 := by ring
  have h2 : (2 : ℝ) * d + -2 * d = 0 := by ring
  rw [h1, h2, mul_zero] at heq
  exact hd (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp heq)

/-- 首の点では拘束 ⟺ r″ = −(W′)²（r = 1、r′ = W = 0、K = 2） -/
theorem neck_constraint_iff (q p : ℝ) :
    e2HamC 2 1 0 q 0 p ↔ q = -p ^ 2 := by
  unfold e2HamC
  norm_num
  constructor <;> intro h <;> linarith

/-- 首の点で拘束をみたせば r″ ≤ 0 -/
theorem neck_rpp_nonpos (q p : ℝ) (hC : e2HamC 2 1 0 q 0 p) : q ≤ 0 := by
  rw [(neck_constraint_iff q p)] at hC
  rw [hC]
  have := sq_nonneg p
  linarith

/-- 首の点で r″ = 0 ⟺ W′ = 0 -/
theorem neck_rpp_eq_zero_iff (q p : ℝ) (hC : e2HamC 2 1 0 q 0 p) :
    q = 0 ↔ p = 0 := by
  rw [(neck_constraint_iff q p)] at hC
  rw [hC]
  constructor
  · intro h0
    have h1 : p ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h1
  · rintro rfl
    simp

/-- 首の点で W′ ≠ 0 なら r″ < 0：鞍点方向とは逆向きに曲がる -/
theorem neck_rpp_neg_of_wprime_ne (q p : ℝ) (hC : e2HamC 2 1 0 q 0 p)
    (hp : p ≠ 0) : q < 0 := by
  rw [(neck_constraint_iff q p)] at hC
  rw [hC]
  have h1 : 0 < p ^ 2 := by positivity
  linarith

/-- 両端の Q の差は −2（帽子 0、首 −2） -/
theorem q_endpoints_diff (s c : ℝ) (hs : s ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    bridgeQ 2 1 0 0 0 - bridgeQ 2 s c c (-s) = -2 := by
  rw [neck_Q, cap_Q_zero s c hs h]
  norm_num

/-- 必要条件の組立て：積分の値 1/2 と、W′ ≠ 0 かつ a > 0 の点の存在 -/
theorem bridge_necessary_conditions (r w1 a : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hr : ∀ x, 0 < r x)
    (h : (-2 : ℝ) = ∫ x in u..v, -4 * (r x * (w1 x) ^ 2 * a x)) :
    (∫ x in u..v, r x * (w1 x) ^ 2 * a x = 1 / 2)
      ∧ ∃ x, 0 < a x ∧ w1 x ≠ 0 :=
  ⟨integral_necessity r w1 a u v h, exists_lapse_growth r w1 a u v huv hr h⟩

end CFT.BridgeLapse
