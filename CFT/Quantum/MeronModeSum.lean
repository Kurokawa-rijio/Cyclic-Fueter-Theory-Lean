import CFT.Quantum.VectorStressCap

/-!
# メロンの背景のモードの和と、真空のモードの和の差（V.7′ の部品）

静的な宇宙 ℝ × S³ の SU(2) の揺らぎ。メロン（W = 0）の背景の固有値は λ = 2l(l+1) + 2J(J+1) − 2。
n = 1, 2, … で並べ直すと、（ベクトル 3 成分 − スカラー 1 個）の重みは
  2(n² − 4)（λ = n² + 1）、2(n² − 1)（λ = n² − 2）、2n²（λ = n² − 3）、
真空では 6(n² − 1)（λ = n²）。時間方向に ε 離したエネルギーの差は、ε → +0 で (11/4) ln ε + 定数になる。
1/ε⁴ と 1/ε² の項は打ち消す。
-/

open Real Filter Topology

namespace CFT.MeronModeSum

/-- 一つのモードのエネルギー（½ をのぞく、定義）：√λ e^{−ε√λ}。λ < 0 のモードは √λ = 0 なので 0 -/
noncomputable def h (ε l : ℝ) : ℝ := √l * exp (-(ε * √l))

/-! ### 1. 大きい x での展開 -/

/-- 展開の主要部（定義）：e^{−εx}[x + β/(2x) − β²/(8x³) − ε(β/2 + β²/(8x²)) + ε²β²/(8x)] -/
noncomputable def main (ε x β : ℝ) : ℝ :=
  exp (-(ε * x)) * (x + β / (2 * x) - β ^ 2 / (8 * x ^ 3) - ε * (β / 2 + β ^ 2 / (8 * x ^ 2)) + ε ^ 2 * (β ^ 2 / (8 * x)))

/-- 補題（中）：t = √(x² + β) − x の大きさと、t の式 -/
theorem t_facts {x β : ℝ} (hx : 2 ≤ x) (hβ : |β| ≤ 3) :
    ∃ t : ℝ, √(x ^ 2 + β) = x + t ∧ t * (2 * x + t) = β ∧ |t| ≤ 3 / x ∧ |t| ≤ 3 / 2 := by
  have hb := abs_le.mp hβ
  have h0 : 0 ≤ x ^ 2 + β := by nlinarith [hb.1]
  have hs := Real.sqrt_nonneg (x ^ 2 + β)
  have h2 := Real.sq_sqrt h0
  have hx0 : 0 < x := by linarith
  have e : (√(x ^ 2 + β) - x) * (√(x ^ 2 + β) + x) = β := by linear_combination h2
  have k : |√(x ^ 2 + β) - x| ≤ 3 / x := by
    rw [le_div_iff₀ hx0]
    have k1 : |(√(x ^ 2 + β) - x) * (√(x ^ 2 + β) + x)| = |√(x ^ 2 + β) - x| * (√(x ^ 2 + β) + x) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(x ^ 2 + β) + x)]
    rw [e] at k1
    nlinarith [abs_nonneg (√(x ^ 2 + β) - x)]
  refine ⟨√(x ^ 2 + β) - x, by ring, by linear_combination e, k, k.trans ?_⟩
  rw [div_le_div_iff₀ hx0 (by norm_num)]
  linarith

set_option maxHeartbeats 4000000 in
/-- 補題（重）：0 < ε ≤ ½、x ≥ 2、|β| ≤ 3 なら |h − 主要部| ≤ 100/x⁴ -/
theorem h_bound {ε x β : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hx : 2 ≤ x) (hβ : |β| ≤ 3) :
    |h ε (x ^ 2 + β) - main ε x β| ≤ 100 / x ^ 4 := by
  obtain ⟨t, hw, ht, ht1, ht2⟩ := t_facts hx hβ
  have hx0 : 0 < x := by linarith
  have hxn := hx0.ne'
  set i := 1 / x with hi
  have hi0 : 0 < i := by positivity
  have hix : i * x = 1 := by rw [hi]; field_simp
  have hi2 : i ≤ 1 / 2 := by rw [hi]; exact one_div_le_one_div_of_le (by norm_num) hx
  have ht3 : |t| ≤ 3 * i := by rw [hi]; convert ht1 using 1; ring
  set b := β * i / 2 with hb
  have hb3 : |b| ≤ 3 / 2 * i := by
    rw [hb, abs_div, abs_mul, abs_of_pos hi0, abs_two]
    nlinarith [abs_nonneg β]
  -- 厳密な恒等式
  have k0 : t = b - t ^ 2 * i / 2 := by
    rw [hb]; linear_combination (i / 2) * ht - t * hix
  have hbt : b - t = t ^ 2 * i / 2 := by linarith
  -- 指数の部分
  have he : exp (-(ε * (x + t))) = exp (-(ε * x)) * exp (-(ε * t)) := by rw [← exp_add]; congr 1; ring
  set E := exp (-(ε * x)) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, exp_le_one_iff]; nlinarith
  have hEy : (ε * x) * E ≤ 1 := by
    have := Real.add_one_le_exp (ε * x)
    rw [hE, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith
  have hEy2 : (ε * x) ^ 2 * E ≤ 2 := by
    have := Real.quadratic_le_exp_of_nonneg (mul_pos hε hx0).le
    rw [hE, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    nlinarith [mul_pos hε hx0]
  have hu : |-(ε * t)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg t]
  set r := exp (-(ε * t)) - (1 - ε * t + (ε * t) ^ 2 / 2) with hr
  have hr1 : |r| ≤ ε ^ 3 * |t| ^ 3 * (2 / 9) := by
    have h3 := Real.exp_bound hu (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    rw [abs_neg, abs_mul, abs_of_pos hε] at h3
    have e1 : exp (-(ε * t)) - (0 + (-(ε * t)) ^ 0 / ((1 : ℕ) : ℝ) + (-(ε * t)) ^ 1 / (((0 + 1) * 1 : ℕ) : ℝ)
        + (-(ε * t)) ^ 2 / (((1 + 1) * ((0 + 1) * 1) : ℕ) : ℝ)) = r := by
      rw [hr]; push_cast; ring
    rw [e1] at h3
    refine h3.trans (le_of_eq ?_)
    push_cast
    ring
  -- 差の分解
  have hmain : h ε (x ^ 2 + β) - main ε x β
      = E * (t ^ 2 * (b + t) * i ^ 2 / 4) + E * ε * (t ^ 2 * (b + t) * i / 4)
        + E * ε ^ 2 * (-(t ^ 2 * (b + t) / 4) + t ^ 3 / 2) + E * (x + t) * r := by
    have e2 : exp (-(ε * t)) = r + (1 - ε * t + (ε * t) ^ 2 / 2) := by rw [hr]; ring
    have hβ2 : β = 2 * x * b := by rw [hb]; linear_combination (-β) * hix
    unfold h main
    rw [hw, he, e2]
    have m1 : x + β / (2 * x) - β ^ 2 / (8 * x ^ 3) = x + b - b ^ 2 * i / 2 := by
      rw [hβ2, hi]; field_simp; ring
    have m2 : β / 2 + β ^ 2 / (8 * x ^ 2) = x * b + b ^ 2 / 2 := by rw [hβ2]; field_simp; ring
    have m3 : β ^ 2 / (8 * x) = x * b ^ 2 / 2 := by rw [hβ2]; field_simp; ring
    rw [← hE, m1, m2, m3]
    have c0 : x + t - (x + b - b ^ 2 * i / 2) = t ^ 2 * (b + t) * i ^ 2 / 4 := by
      linear_combination (-1 : ℝ) * hbt + (i / 2) * (b + t) * hbt
    have c1 : -(t * (x + t)) + (x * b + b ^ 2 / 2) = t ^ 2 * (b + t) * i / 4 := by
      linear_combination (x + (b + t) / 2) * hbt + (t ^ 2 / 2) * hix
    have c2 : (x + t) * t ^ 2 / 2 - x * b ^ 2 / 2 = -(t ^ 2 * (b + t) / 4) + t ^ 3 / 2 := by
      linear_combination (-(x * (b + t) / 2)) * hbt - (t ^ 2 * (b + t) / 4) * hix
    linear_combination E * c0 + E * ε * c1 + E * ε ^ 2 * c2
  -- 大きさ
  have hbt3 : |b + t| ≤ 9 / 2 * i := (abs_add_le b t).trans (by linarith)
  have hT2 : |t| ^ 2 ≤ 9 * i ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht3 2
    linarith [this, (by ring : (3 * i) ^ 2 = 9 * i ^ 2)]
  have hT3 : |t| ^ 3 ≤ 27 * i ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht3 3
    linarith [this, (by ring : (3 * i) ^ 3 = 27 * i ^ 3)]
  have hq : |t ^ 2 * (b + t)| ≤ 81 / 2 * i ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |t| ^ 2 * |b + t| ≤ (9 * i ^ 2) * (9 / 2 * i) := mul_le_mul hT2 hbt3 (abs_nonneg _) (by positivity)
      _ = 81 / 2 * i ^ 3 := by ring
  have hEe : E * ε ≤ i := by
    have : E * ε = (ε * x) * E * i := by linear_combination (-(E * ε)) * hix
    rw [this]; nlinarith
  have hEe2 : E * ε ^ 2 ≤ 2 * i ^ 2 := by
    have : E * ε ^ 2 = (ε * x) ^ 2 * E * i ^ 2 := by linear_combination (-(E * ε ^ 2) * (i * x + 1)) * hix
    rw [this]; nlinarith [sq_nonneg i]
  have n1 : |E * (t ^ 2 * (b + t) * i ^ 2 / 4)| ≤ 6 * i ^ 4 := by
    rw [abs_mul, abs_of_pos hE0, show t ^ 2 * (b + t) * i ^ 2 / 4 = t ^ 2 * (b + t) * (i ^ 2 / 4) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < i ^ 2 / 4)]
    calc E * (|t ^ 2 * (b + t)| * (i ^ 2 / 4)) ≤ 1 * (81 / 2 * i ^ 3 * (i ^ 2 / 4)) :=
          mul_le_mul hE1 (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity) (by norm_num)
      _ = 81 / 8 * i ^ 4 * i := by ring
      _ ≤ 81 / 8 * i ^ 4 * (1 / 2) := mul_le_mul_of_nonneg_left hi2 (by positivity)
      _ ≤ 6 * i ^ 4 := by nlinarith [pow_pos hi0 4]
  have n2 : |E * ε * (t ^ 2 * (b + t) * i / 4)| ≤ 6 * i ^ 4 := by
    rw [abs_mul, abs_of_pos (mul_pos hE0 hε), show t ^ 2 * (b + t) * i / 4 = t ^ 2 * (b + t) * (i / 4) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < i / 4)]
    calc E * ε * (|t ^ 2 * (b + t)| * (i / 4)) ≤ i * (81 / 2 * i ^ 3 * (i / 4)) :=
          mul_le_mul hEe (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity) hi0.le
      _ = 81 / 8 * i ^ 4 * i := by ring
      _ ≤ 81 / 8 * i ^ 4 * (1 / 2) := mul_le_mul_of_nonneg_left hi2 (by positivity)
      _ ≤ 6 * i ^ 4 := by nlinarith [pow_pos hi0 4]
  have n3 : |E * ε ^ 2 * (-(t ^ 2 * (b + t) / 4) + t ^ 3 / 2)| ≤ 30 * i ^ 4 := by
    have h1 : |-(t ^ 2 * (b + t) / 4) + t ^ 3 / 2| ≤ 24 * i ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_div, abs_pow t 3, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [pow_pos hi0 3]
    rw [abs_mul, abs_of_pos (by positivity : 0 < E * ε ^ 2)]
    calc E * ε ^ 2 * |-(t ^ 2 * (b + t) / 4) + t ^ 3 / 2| ≤ (2 * i ^ 2) * (24 * i ^ 3) :=
          mul_le_mul hEe2 h1 (abs_nonneg _) (by positivity)
      _ = 48 * i ^ 4 * i := by ring
      _ ≤ 48 * i ^ 4 * (1 / 2) := mul_le_mul_of_nonneg_left hi2 (by positivity)
      _ ≤ 30 * i ^ 4 := by nlinarith [pow_pos hi0 4]
  have n4 : |E * (x + t) * r| ≤ 58 * i ^ 4 := by
    have h1 : |x + t| ≤ 2 * x := by
      refine (abs_add_le x t).trans ?_
      rw [abs_of_pos hx0]; linarith
    rw [abs_mul, abs_mul, abs_of_pos hE0]
    calc E * |x + t| * |r| ≤ E * (2 * x) * (ε ^ 3 * (27 * i ^ 3) * (2 / 9)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hE0.le) (hr1.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT3 (by positivity)) (by norm_num)
      _ = (E * ε ^ 2) * ε * (12 * i ^ 2) := by linear_combination (12 * E * ε ^ 3 * i ^ 2) * hix
      _ ≤ (2 * i ^ 2) * (1 / 2) * (12 * i ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hEe2 hε1 hε.le (by positivity)) (by positivity)
      _ ≤ 58 * i ^ 4 := by nlinarith [pow_pos hi0 4]
  rw [hmain, show 100 / x ^ 4 = 100 * i ^ 4 by rw [hi]; field_simp]
  refine (abs_add_le _ _).trans ?_
  have a1 := abs_add_le (E * (t ^ 2 * (b + t) * i ^ 2 / 4) + E * ε * (t ^ 2 * (b + t) * i / 4)) (E * ε ^ 2 * (-(t ^ 2 * (b + t) / 4) + t ^ 3 / 2))
  have a2 := abs_add_le (E * (t ^ 2 * (b + t) * i ^ 2 / 4)) (E * ε * (t ^ 2 * (b + t) * i / 4))
  linarith

/-! ### 2. 重みをつけた項 -/

/-- n 番目の項（定義、x = n）：メロンの重み − 真空の重み（½ をのぞく） -/
noncomputable def B (ε x : ℝ) : ℝ :=
  2 * (x ^ 2 - 4) * h ε (x ^ 2 + 1) + 2 * (x ^ 2 - 1) * h ε (x ^ 2 + -2) + 2 * x ^ 2 * h ε (x ^ 2 + -3)
    - 6 * (x ^ 2 - 1) * h ε (x ^ 2 + 0)

/-- 主要部の和（定義） -/
noncomputable def A (ε x : ℝ) : ℝ :=
  (-8 * x + 4 * ε * x ^ 2 - 11 / 2 / x - 3 / 2 * ε + 7 / 2 * ε ^ 2 * x) * exp (-(ε * x))

set_option maxHeartbeats 4000000 in
/-- 補題（重）：|B − A| ≤ 2000/x² -/
theorem B_bound {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hx : 2 ≤ x) : |B ε x - A ε x| ≤ 2000 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have b1 := h_bound hε hε1 hx (β := 1) (by norm_num)
  have b2 := h_bound hε hε1 hx (β := -2) (by norm_num)
  have b3 := h_bound hε hε1 hx (β := -3) (by norm_num)
  have b4 := h_bound hε hε1 hx (β := 0) (by norm_num)
  set E := exp (-(ε * x)) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, exp_le_one_iff]; nlinarith
  have e : B ε x - A ε x = 2 * (x ^ 2 - 4) * (h ε (x ^ 2 + 1) - main ε x 1) + 2 * (x ^ 2 - 1) * (h ε (x ^ 2 + -2) - main ε x (-2))
      + 2 * x ^ 2 * (h ε (x ^ 2 + -3) - main ε x (-3)) - 6 * (x ^ 2 - 1) * (h ε (x ^ 2 + 0) - main ε x 0)
      + E * (2 / x ^ 3 + 2 * ε / x ^ 2 - 2 * ε ^ 2 / x) := by
    unfold B A main
    rw [← hE]
    field_simp
    ring
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have w : ∀ (c d : ℝ), |c| ≤ 6 * x ^ 2 → |d| ≤ 100 / x ^ 4 → |c * d| ≤ 600 / x ^ 2 := fun c d hc hd => by
    rw [abs_mul]
    calc |c| * |d| ≤ (6 * x ^ 2) * (100 / x ^ 4) := mul_le_mul hc hd (abs_nonneg _) (by positivity)
      _ = 600 / x ^ 2 := by field_simp; ring
  have w' : ∀ (c d : ℝ), |c| ≤ 2 * x ^ 2 → |d| ≤ 100 / x ^ 4 → |c * d| ≤ 200 / x ^ 2 := fun c d hc hd => by
    rw [abs_mul]
    calc |c| * |d| ≤ (2 * x ^ 2) * (100 / x ^ 4) := mul_le_mul hc hd (abs_nonneg _) (by positivity)
      _ = 200 / x ^ 2 := by field_simp; ring
  have c1 := w' (2 * (x ^ 2 - 4)) _ (by rw [abs_of_nonneg (by linarith)]; linarith) b1
  have c2 := w' (2 * (x ^ 2 - 1)) _ (by rw [abs_of_nonneg (by linarith)]; linarith) b2
  have c3 := w' (2 * x ^ 2) _ (by rw [abs_of_nonneg (by positivity)]) b3
  have c4 := w (6 * (x ^ 2 - 1)) _ (by rw [abs_of_nonneg (by linarith)]; linarith) b4
  have hEy : (ε * x) * E ≤ 1 := by
    have := Real.add_one_le_exp (ε * x)
    rw [hE, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith
  have c5 : |E * (2 / x ^ 3 + 2 * ε / x ^ 2 - 2 * ε ^ 2 / x)| ≤ 4 / x ^ 2 := by
    have e5 : E * (2 / x ^ 3 + 2 * ε / x ^ 2 - 2 * ε ^ 2 / x) = (2 * E / x + 2 * (ε * E) - 2 * (ε * ((ε * x) * E))) / x ^ 2 := by
      field_simp; ring
    rw [e5, abs_div, abs_of_pos (by positivity : 0 < x ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have p1 : 0 ≤ 2 * E / x := by positivity
    have p2 : 2 * E / x ≤ 1 := by rw [div_le_one hx0]; linarith
    have p3 : 0 ≤ ε * E := by positivity
    have p4 : ε * E ≤ 1 / 2 := by nlinarith
    have p5 : 0 ≤ ε * ((ε * x) * E) := by positivity
    have p6 : ε * ((ε * x) * E) ≤ 1 / 2 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  rw [e]
  have s1 := abs_add_le (2 * (x ^ 2 - 4) * (h ε (x ^ 2 + 1) - main ε x 1) + 2 * (x ^ 2 - 1) * (h ε (x ^ 2 + -2) - main ε x (-2))
      + 2 * x ^ 2 * (h ε (x ^ 2 + -3) - main ε x (-3)) - 6 * (x ^ 2 - 1) * (h ε (x ^ 2 + 0) - main ε x 0)) (E * (2 / x ^ 3 + 2 * ε / x ^ 2 - 2 * ε ^ 2 / x))
  have s2 := abs_sub (2 * (x ^ 2 - 4) * (h ε (x ^ 2 + 1) - main ε x 1) + 2 * (x ^ 2 - 1) * (h ε (x ^ 2 + -2) - main ε x (-2))
      + 2 * x ^ 2 * (h ε (x ^ 2 + -3) - main ε x (-3))) (6 * (x ^ 2 - 1) * (h ε (x ^ 2 + 0) - main ε x 0))
  have s3 := abs_add_le (2 * (x ^ 2 - 4) * (h ε (x ^ 2 + 1) - main ε x 1) + 2 * (x ^ 2 - 1) * (h ε (x ^ 2 + -2) - main ε x (-2)))
      (2 * x ^ 2 * (h ε (x ^ 2 + -3) - main ε x (-3)))
  have s4 := abs_add_le (2 * (x ^ 2 - 4) * (h ε (x ^ 2 + 1) - main ε x 1)) (2 * (x ^ 2 - 1) * (h ε (x ^ 2 + -2) - main ε x (-2)))
  have q : 2000 / x ^ 2 = 200 / x ^ 2 + 200 / x ^ 2 + 200 / x ^ 2 + 600 / x ^ 2 + 4 / x ^ 2 + 796 / x ^ 2 := by ring
  have q2 : 0 ≤ 796 / x ^ 2 := by positivity
  rw [q]
  linarith

/-- 補題（易）：ε について連続 -/
theorem cont (x : ℝ) : Continuous fun ε : ℝ => B ε x - A ε x := by
  unfold B A h
  fun_prop

/-! ### 3. 主要部の和 -/

set_option maxHeartbeats 1000000 in
/-- 補題（中）：Σ_{n≥1} の幾何級数の和 -/
theorem sums {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun m : ℕ => A ε (m + 1))
      (-8 * (exp (-ε) / (1 - exp (-ε)) ^ 2) + 4 * ε * (exp (-ε) * (1 + exp (-ε)) / (1 - exp (-ε)) ^ 3)
        + 11 / 2 * log (1 - exp (-ε)) - 3 / 2 * ε * (exp (-ε) / (1 - exp (-ε)))
        + 7 / 2 * ε ^ 2 * (exp (-ε) / (1 - exp (-ε)) ^ 2)) := by
  have hr0 : 0 < exp (-ε) := exp_pos _
  have hr1 : exp (-ε) < 1 := by rw [exp_lt_one_iff]; linarith
  have he : ∀ m : ℕ, exp (-(ε * ((m : ℝ) + 1))) = exp (-ε) ^ (m + 1) := fun m => by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hl : |exp (-ε)| < 1 := by rw [abs_of_pos hr0]; exact hr1
  unfold A
  simp only [he]
  generalize exp (-ε) = r at hr0 hr1 hl
  have hn : ‖r‖ < 1 := hl
  have h1r : 1 - r ≠ 0 := by linarith
  have g0 := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
  have g1 : HasSum (fun m : ℕ => ((m : ℝ) + 1) * r ^ (m + 1)) (r / (1 - r) ^ 2) := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one hn
    rw [← hasSum_nat_add_iff' 1] at this
    simpa using this
  have hc : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * r ^ n) ((1 - r)⁻¹ ^ (k + 1)) := fun k => by
    have := hasSum_choose_mul_geometric_of_norm_lt_one' k hn
    simpa [Ring.inverse_eq_inv'] using this
  have g2 : HasSum (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * r ^ (m + 1)) (r * (1 + r) / (1 - r) ^ 3) := by
    have k := (((hc 2).mul_left 2).sub (hc 1)).mul_left r
    convert k using 1
    · funext m
      have c2 : (((m + 2).choose 2 : ℕ) : ℝ) = (m + 2) * (m + 1) / 2 := by
        rw [Nat.cast_choose_two]; push_cast; ring
      have c1 : (((m + 1).choose 1 : ℕ) : ℝ) = m + 1 := by rw [Nat.choose_one_right]; push_cast; ring
      rw [c2, c1]; ring
    · field_simp; ring
  have gl := Real.hasSum_pow_div_log_of_abs_lt_one hl
  have s := ((((g1.mul_left (-8)).add (g2.mul_left (4 * ε))).add (gl.mul_left (-(11 / 2)))).add
    (g0.mul_left (-(3 / 2) * ε))).add (g1.mul_left (7 / 2 * ε ^ 2))
  convert s using 1
  · funext m
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · field_simp
    ring

/-- 主要部の和（定義、`sums` の右辺） -/
noncomputable def SA (ε : ℝ) : ℝ :=
  -8 * (exp (-ε) / (1 - exp (-ε)) ^ 2) + 4 * ε * (exp (-ε) * (1 + exp (-ε)) / (1 - exp (-ε)) ^ 3)
    + 11 / 2 * log (1 - exp (-ε)) - 3 / 2 * ε * (exp (-ε) / (1 - exp (-ε))) + 7 / 2 * ε ^ 2 * (exp (-ε) / (1 - exp (-ε)) ^ 2)

/-- 補題（中）：w = (e^{−ε} − 1 + ε − ε²/2)/ε³ → −1/6 -/
theorem w_lim : Tendsto (fun ε : ℝ => (exp (-ε) - 1 + ε - ε ^ 2 / 2) / ε ^ 3) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
  have h3 := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_pos hy.1]; exact hy.2.le) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
  rw [abs_neg, abs_of_pos hy.1] at h3
  have hy3 : 0 < y ^ 3 := pow_pos hy.1 3
  have e : (exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3 - -1 / 6 = (exp (-y) - 1 + y - y ^ 2 / 2 + y ^ 3 / 6) / y ^ 3 := by
    field_simp; ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hy3, div_le_iff₀ hy3]
  refine le_trans (le_of_eq ?_) (h3.trans ?_)
  · congr 1; push_cast; ring
  · push_cast
    nlinarith [pow_pos hy.1 4]

/-- 定理（中）：主要部の和 − (11/2) ln ε → 8/3 -/
theorem SA_lim : Tendsto (fun ε : ℝ => SA ε - 11 / 2 * log ε) (𝓝[>] 0) (𝓝 (8 / 3)) := by
  have hb : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun y : ℝ => exp (-y)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp hb.neg
    simpa using this
  have hs : Tendsto (fun y : ℝ => 1 - y / 2 - (exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3 * y ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb.div_const 2)).sub (w_lim.mul (hb.pow 2))
    simpa using this
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hs
  have h1 := ((hr.const_mul 4).div (hs.pow 3) (by norm_num)).mul
    (((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (w_lim.mul hb)).add (w_lim.const_mul 2))
  have h2 := ((h1.add (hl.const_mul (11 / 2))).sub ((hr.div hs one_ne_zero).const_mul (3 / 2))).add
    ((hr.div (hs.pow 2) (by norm_num)).const_mul (7 / 2))
  have e : (4 * 1 / 1 ^ 3 * (1 / 2 + -1 / 6 * 0 + 2 * (-1 / 6)) + 11 / 2 * log 1 - 3 / 2 * (1 / 1) + 7 / 2 * (1 / 1 ^ 2) : ℝ) = 8 / 3 := by
    rw [log_one]; norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := hy
  have hr1 : exp (-y) < 1 := by rw [exp_lt_one_iff]; linarith
  have es : 1 - y / 2 - (exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3 * y ^ 2 = (1 - exp (-y)) / y := by field_simp; ring
  have ew : 1 / 2 + (exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3 * y + 2 * ((exp (-y) - 1 + y - y ^ 2 / 2) / y ^ 3)
      = (1 + exp (-y) - 2 * ((1 - exp (-y)) / y)) / y ^ 2 := by field_simp; ring
  have h1r : 0 < 1 - exp (-y) := by linarith
  simp only [Pi.div_apply, Function.comp_apply]
  rw [es, ew, log_div h1r.ne' hy0.ne']
  unfold SA
  generalize log (1 - exp (-y)) = L
  generalize exp (-y) = r at h1r
  have := h1r.ne'
  field_simp
  ring

/-! ### 4. 差の極限 -/

/-- 補題（中）：B の和は収束する -/
theorem summable_diff {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : Summable fun m : ℕ => B ε (m + 1) - A ε (m + 1) := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable fun m : ℕ => 2000 * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2000
  refine Summable.of_norm_bounded _ hs fun m => ?_
  have h := B_bound hε hε1 (x := (m : ℝ) + 2) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [Real.norm_eq_abs]
  push_cast
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, mul_one_div]
  exact h

/-- 定理（重・主）：メロンの背景と真空の、モードの和の差は (11/4) ln ε + 定数。1/ε⁴ と 1/ε² の項はない -/
theorem meron_log : ∃ C : ℝ, (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → Summable fun m : ℕ => B ε (m + 1)) ∧
    Tendsto (fun ε : ℝ => 1 / 2 * ∑' m : ℕ, B ε (m + 1) - 11 / 4 * log ε) (𝓝[>] 0) (𝓝 C) := by
  have hs : Summable fun m : ℕ => 2000 * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2000
  have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy using ⟨hy.1, hy.2.le⟩
  have hc : ∀ x : ℝ, Tendsto (fun ε => B ε x - A ε x) (𝓝[>] 0) (𝓝 (B 0 x - A 0 x)) := fun x =>
    ((cont x).tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ)) (f := fun (ε : ℝ) (m : ℕ) => B ε ((m : ℝ) + 2) - A ε ((m : ℝ) + 2))
    (g := fun m : ℕ => B 0 ((m : ℝ) + 2) - A 0 ((m : ℝ) + 2)) hs (fun m => hc _) (by
      filter_upwards [hI] with ε hε m
      have h := B_bound hε.1 hε.2 (x := (m : ℝ) + 2) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      rw [Real.norm_eq_abs]
      push_cast
      rw [mul_one_div]
      exact h)
  have hsum : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → Summable fun m : ℕ => B ε (m + 1) := fun ε h0 h1 => by
    have := (summable_diff h0 h1).add (sums h0).summable
    simpa using this
  refine ⟨_, hsum, ((((hc 1).add ht).add SA_lim).const_mul (1 / 2)).congr' ?_⟩
  filter_upwards [hI] with ε hε
  have e1 : ∑' m : ℕ, B ε ((m : ℝ) + 1) = ∑' m : ℕ, (B ε ((m : ℝ) + 1) - A ε ((m : ℝ) + 1)) + SA ε := by
    rw [tsum_sub (hsum ε hε.1 hε.2) (sums hε.1).summable, (sums hε.1).tsum_eq]
    unfold SA
    ring
  have e2 : ∑' m : ℕ, (B ε ((m : ℝ) + 1) - A ε ((m : ℝ) + 1))
      = (B ε 1 - A ε 1) + ∑' m : ℕ, (B ε ((m : ℝ) + 2) - A ε ((m : ℝ) + 2)) := by
    rw [tsum_eq_zero_add (summable_diff hε.1 hε.2)]
    have : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := fun m => by push_cast; ring
    simp only [this, Nat.cast_zero, zero_add]
  rw [e1, e2]
  ring

end CFT.MeronModeSum
