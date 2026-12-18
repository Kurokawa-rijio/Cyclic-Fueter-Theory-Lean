/-
  地平線正則性と検証付きステップ：合流の区間認定への一段

  n = 3 の静的解の族では、二つの固有値が Λ ≈ 0.2658 で合流して消える。
  固有値条件は赤道でのパリティではなく、赤道の向こうの宇宙地平線での
  正則性である。地平線近傍で摂動は指示指数 ±a（a² = −e^{−2ν_h}ω² > 0）
  の二枝 A·x^a + B·x^{−a} の重ね合わせとなり、正則性は特異枝の係数
  B = 0 と同値である。抽出の組合せの符号を取り違えると正則枝の方を
  抽出してしまうため、符号の同定そのものが命題の一部である。

  この合流を数値診断から区間認定へ格上げするには、背景と摂動の常微分
  方程式を囲いのまま地平線まで伝播する必要がある。その一段として、
  ここでは検証付きステップの核を閉じる。

  * 区間演算の健全性（和・差・符号確定の積・正の区間の逆数）。
  * Picard 型ステップの縮小条件 q = hL < 1、不動点の一意性、反復誤差と
    囲い幅の再帰の閉形式。素朴な Picard ステップには自己写像条件
    hM ≤ R も要るが、Taylor モデルの多項式部分が中心の運動を担うと
    剰余ステップに残る条件は縮小条件だけになる。この差が、素朴な区間
    伝播の幅発散と Taylor モデル伝播の成否を分ける。
  * 原点級数の係数の厳密な区間評価（打ち切り多項式の値の囲いであり、
    真の解との剰余は別の段である）。
  * 合流の標準形 S(t) = (t − t₀)² + δ：δ の符号で二根・二重根・不在が
    決まり、二重根では符号変化が起きない。したがって合流点そのものの
    認定は符号変化による根の認定とは別の型の命題である。

  ここで閉じるのは条件付きの核である。囲いの中心が真の解の上にある
  こと、級数の剰余、摂動ブロックの伝播、地平線での抽出の極限は
  含まれない。数値診断の値は目処であり、証明の代わりにはならない。
-/
import Mathlib

open Set

namespace CFT.HorizonValidatedStep

/-! ## 地平線近傍の二枝と抽出の符号 -/

/-- 正則枝の寄与を `p`、特異枝の寄与を `q` と書く。摂動の値は
`c = p + q`、対数微分の組合せは `x c' = a (p − q)`。 -/
theorem extraction_singular {p q a : ℝ} (ha : a ≠ 0) :
    ((p + q) - a * (p - q) / a) / 2 = q := by
  field_simp

/-- 符号を逆にした組合せは正則枝を抽出する。符号の取り違えは
正則性条件を取り違えることになる。 -/
theorem extraction_regular {p q a : ℝ} (ha : a ≠ 0) :
    ((p + q) + a * (p - q) / a) / 2 = p := by
  field_simp

/-- 正則性（特異枝の係数の消滅）は、抽出量の消滅と同値である。 -/
theorem regularity_iff_extraction_zero {p q a : ℝ} (ha : a ≠ 0) :
    q = 0 ↔ ((p + q) - a * (p - q) / a) / 2 = 0 := by
  rw [extraction_singular ha]

/-- 指示指数の二乗 `a² = −e^{−2ν_h} ω²` は、不安定モード
`ω² < 0` では正である。二枝は実指数で分離する。 -/
theorem indicial_sq_pos {nu om2 : ℝ} (h : om2 < 0) :
    0 < -Real.exp (-2 * nu) * om2 := by
  have hexp : 0 < Real.exp (-2 * nu) := Real.exp_pos _
  nlinarith [mul_pos hexp (neg_pos.mpr h)]

/-- `ω² = 0` では指示指数は消え、二枝は分離しない。 -/
theorem indicial_sq_zero_iff {nu om2 : ℝ} :
    -Real.exp (-2 * nu) * om2 = 0 ↔ om2 = 0 := by
  constructor
  · intro h
    have hexp : Real.exp (-2 * nu) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd (neg_eq_zero.mp h1) hexp
    · exact h2
  · intro h
    rw [h, mul_zero]

/-- 指示指数は符号を除いて一意である。 -/
theorem indicial_sign_unique {a b : ℝ} (h : a ^ 2 = b ^ 2) :
    a = b ∨ a = -b := by
  have : (a - b) * (a + b) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp this with h1 | h2
  · left; linarith [sub_eq_zero.mp h1]
  · right; linarith [eq_neg_of_add_eq_zero_left h2]

/-! ## 区間演算の健全性 -/

theorem mem_Icc_add {x y a b c d : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc c d) : x + y ∈ Icc (a + c) (b + d) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_Icc_sub {x y a b c d : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc c d) : x - y ∈ Icc (a - d) (b - c) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- 非負区間同士の積の囲い。 -/
theorem mem_Icc_mul_nonneg {x y a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) : x * y ∈ Icc (a * c) (b * d) := by
  constructor
  · exact mul_le_mul hx.1 hy.1 hc (le_trans ha hx.1)
  · exact mul_le_mul hx.2 hy.2 (le_trans hc hy.1) (le_trans ha (le_trans hx.1 hx.2))

/-- 正の区間の逆数の囲い。分母の区間が 0 を含まないことが条件である。 -/
theorem mem_Icc_inv_pos {x a b : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    x⁻¹ ∈ Icc b⁻¹ a⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha (le_trans hx.1 hx.2)
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  constructor
  · exact inv_anti₀ hx0 hx.2
  · exact inv_anti₀ ha hx.1

/-- 和の囲い幅は幅の和である。 -/
theorem width_add (a b c d : ℝ) : (b + d) - (a + c) = (b - a) + (d - c) := by
  ring

/-- 中心と半径による囲い：`|x − x₀| ≤ R` は区間への所属と同値である。 -/
theorem mem_Icc_center_radius {x x0 R : ℝ} :
    x ∈ Icc (x0 - R) (x0 + R) ↔ |x - x0| ≤ R := by
  constructor
  · intro h
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  · intro h
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]

/-! ## Picard 型ステップの縮小条件 -/

/-- 縮小条件 `hL < 1` は、ステップ幅の上限 `h < 1/L` と同値である。 -/
theorem contraction_iff {h L : ℝ} (hL : 0 < L) :
    h * L < 1 ↔ h < 1 / L :=
  (lt_div_iff₀ hL).symm

/-- 縮小写像の不動点は高々一つである。 -/
theorem contraction_fixed_unique {α : Type*} [MetricSpace α]
    {T : α → α} {q : ℝ} (hq : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y)
    {x y : α} (hx : T x = x) (hy : T y = y) : x = y := by
  by_contra hne
  have hpos : 0 < dist x y := dist_pos.mpr hne
  have hle : dist x y ≤ q * dist x y := by
    have := hT x y
    rwa [hx, hy] at this
  nlinarith [hle, hpos, hq]

/-- 反復誤差は縮小率の冪で減衰する。 -/
theorem contraction_iterate_le {α : Type*} [PseudoMetricSpace α]
    {T : α → α} {q : ℝ} (hq : 0 ≤ q)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y)
    (x y : α) : ∀ n : ℕ,
    dist (T^[n] x) (T^[n] y) ≤ q ^ n * dist x y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc dist (T (T^[n] x)) (T (T^[n] y))
        ≤ q * dist (T^[n] x) (T^[n] y) := hT _ _
      _ ≤ q * (q ^ n * dist x y) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * dist x y := by ring

/-- 囲い幅の再帰 `w' ≤ q w + r` の不動点は `r / (1 − q)` である。
局所誤差 `r` が毎ステップ入っても、幅はこの水準で飽和する。 -/
theorem width_fixed_point {q r : ℝ} (hq : q ≠ 1) :
    q * (r / (1 - q)) + r = r / (1 - q) := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  field_simp [h1]
  ring

/-- 幅の再帰の閉形式 bound。 -/
theorem width_recursion_bound {w : ℕ → ℝ} {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hstep : ∀ n, w (n + 1) ≤ q * w n + r) :
    ∀ n : ℕ, w n ≤ q ^ n * w 0 + r * ∑ i ∈ Finset.range n, q ^ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : ∑ i ∈ Finset.range (n + 1), q ^ i
        = 1 + q * ∑ i ∈ Finset.range n, q ^ i := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ', pow_zero, Finset.mul_sum]
      rw [add_comm]
    calc w (n + 1) ≤ q * w n + r := hstep n
      _ ≤ q * (q ^ n * w 0 + r * ∑ i ∈ Finset.range n, q ^ i) + r :=
          by linarith [mul_le_mul_of_nonneg_left ih hq]
      _ = q ^ (n + 1) * w 0 + r * ∑ i ∈ Finset.range (n + 1), q ^ i := by
          rw [hsum, pow_succ']; ring

/-- 自己写像条件：半径 `R` の球を保つには `hM ≤ R` が要る。
`M` は箱の上での右辺の大きさの bound である。 -/
theorem self_map_condition {h M R : ℝ} (hM : 0 < M) :
    h * M ≤ R ↔ h ≤ R / M :=
  (le_div_iff₀ hM).symm

/-- 算術の照合（数値・軽）：(1/438)·219 = 1/2 と (1/10000)/247 < 1/438 だけを示す。
    （以下は解説で、自己写像条件の評価そのものはこの定理の型に入っていない）
    Taylor モデルの多項式部分が中心の運動を担うと、剰余ステップの
条件は縮小条件 `hL < 1` だけになる。素朴な Picard ステップでは
自己写像条件がこれよりはるかに強い制限になる場合がある：
`L ≤ 219`、`M ≥ 247`、`R = 1/10000` の規模では、縮小条件は
`h = 1/438` を許すが、自己写像条件は `h ≤ 1/2470000` しか許さない。 -/
theorem taylor_step_scale_example :
    (1 / 438 : ℝ) * 219 = 1 / 2 ∧ (1 / 10000 : ℝ) / 247 < 1 / 438 := by
  constructor <;> norm_num

/-- 一様な Lipschitz bound のもとでのステップ数の粗い上限の形：
ステップ幅 `h` で長さ `S` を覆うには `n h ≥ S` が必要十分である。 -/
theorem step_count_cover {n : ℕ} {h S : ℝ} (hh : 0 < h) :
    S ≤ n * h ↔ S / h ≤ n :=
  (div_le_iff₀ hh).symm

/-! ## 原点級数の係数の区間評価 -/

/-- 背景の原点級数の係数 `β = (Λ + 12α²)/18`。 -/
noncomputable def originBeta (alpha Lam : ℝ) : ℝ := (Lam + 12 * alpha ^ 2) / 18

/-- `n = 1` の厳密モードでは `α = 1/4`、`Λ = 3/4` で `β = 1/12`。 -/
theorem originBeta_n1 : originBeta (1 / 4) (3 / 4) = 1 / 12 := by
  unfold originBeta
  norm_num

/-- `Λ = 13/50`、`α ∈ [5517/10000, 5518/10000]` での `β` の厳密な囲い。
打ち切り級数の係数の囲いであり、真の解との剰余は含まない。 -/
theorem originBeta_enclosure {alpha : ℝ}
    (h1 : 5517 / 10000 ≤ alpha) (h2 : alpha ≤ 5518 / 10000) :
    originBeta alpha (13 / 50) ∈ Icc (217 / 1000) (218 / 1000) := by
  unfold originBeta
  constructor <;> nlinarith [h1, h2, sq_nonneg (alpha - 5517 / 10000),
    sq_nonneg (alpha - 5518 / 10000)]

/-- 級数の `W'` 項 `−2αε` の `α` 依存性：`α` の囲い幅 `δ` は
`W'` の囲い幅 `2εδ` になる。 -/
theorem origin_Wp_width {alpha alpha' eps : ℝ} :
    |(-2 * alpha * eps) - (-2 * alpha' * eps)|
      = 2 * |eps| * |alpha - alpha'| := by
  have : (-2 * alpha * eps) - (-2 * alpha' * eps)
      = -(2 * eps) * (alpha - alpha') := by ring
  rw [this, abs_mul, abs_neg, abs_mul]
  norm_num

/-! ## 合流の標準形 -/

/-- 合流の標準形 `S(t) = (t − t₀)² + δ`。`δ > 0` では根はない。 -/
theorem merger_no_root {t t0 delta : ℝ} (hdelta : 0 < delta) :
    0 < (t - t0) ^ 2 + delta := by
  nlinarith [sq_nonneg (t - t0), hdelta]

/-- `δ = 0` では二重根がちょうど一つあり、符号変化は起きない。 -/
theorem merger_double_root {t t0 : ℝ} :
    (t - t0) ^ 2 = 0 ↔ t = t0 := by
  constructor
  · intro h
    have : t - t0 = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h
    linarith
  · intro h
    rw [h]; norm_num

/-- `δ < 0` では根がちょうど二つある。 -/
theorem merger_two_roots {t t0 delta : ℝ} (hdelta : delta < 0) :
    (t - t0) ^ 2 + delta = 0 ↔
      t = t0 + Real.sqrt (-delta) ∨ t = t0 - Real.sqrt (-delta) := by
  have hsq : Real.sqrt (-delta) ^ 2 = -delta :=
    Real.sq_sqrt (le_of_lt (neg_pos.mpr hdelta))
  constructor
  · intro h
    have hfact : (t - t0 - Real.sqrt (-delta)) *
        (t - t0 + Real.sqrt (-delta)) = 0 := by nlinarith [h, hsq]
    rcases mul_eq_zero.mp hfact with h1 | h2
    · left; linarith [h1]
    · right; linarith [h2]
  · intro h
    rcases h with h | h <;> rw [h] <;> nlinarith [hsq]

/-- 二重根では `S ≥ 0` が全域で成り立つため、符号変化による根の
認定は原理的に使えない。合流点の認定は別の型の命題である。 -/
theorem merger_no_sign_change {t t0 : ℝ} : 0 ≤ (t - t0) ^ 2 :=
  sq_nonneg _

/-- 符号変化があれば根がある（単根側の認定の型）。 -/
theorem root_of_sign_change {S : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn S (Icc a b)) (ha : S a < 0) (hb : 0 < S b) :
    ∃ t ∈ Icc a b, S t = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (S a) (S b) := ⟨le_of_lt ha, le_of_lt hb⟩
  exact intermediate_value_Icc hab hcont hmem

/-- 囲いが符号を確定すれば符号が認定できる。中心値の大きさが
囲い半径より大きいことが条件である。 -/
theorem sign_certified_of_enclosure {s s0 R : ℝ}
    (henc : |s - s0| ≤ R) (hpos : R < s0) : 0 < s := by
  have := neg_abs_le (s - s0)
  rw [abs_le] at henc
  linarith [henc.1, hpos]

theorem sign_certified_of_enclosure_neg {s s0 R : ℝ}
    (henc : |s - s0| ≤ R) (hneg : s0 < -R) : s < 0 := by
  rw [abs_le] at henc
  linarith [henc.2, hneg]

end CFT.HorizonValidatedStep
