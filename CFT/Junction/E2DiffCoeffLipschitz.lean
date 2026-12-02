import CFT.Junction.E2DiffREquation

/-
  E2-2c-16b-3b-2a: rhsR の係数関数の Lipschitz 評価 (row 0)。
  (2026-11-23 19:56 の回)

  16b-3b-2 は係数関数 14 個分の Lipschitz 評価で 1 モジュールに収まらないため
  2a (row 0: rhsR の 5 係数) と 2b (row 1・row 2) に分割した。
  このモジュールは 2a: 一般ツールキット + rhsR の係数 5 個の評価。

  係数関数は e2_rhsR_partial_* の値そのもの (同値補題 e2CoeffR_*_eq_partial)。
  評価はすべて明示的な和の形 |c₁ - c₂| ≤ K₁|Δ₁| + K₂|Δ₂| + … で与える
  (存在量化の L ではない。16b-3b-3 での組立てで和を取るため)。

  検証: sympy (/tmp/e2_2c16b3b2a_check.py) で全 row-0 評価を数値照合済み
  (300 試行 × 5 組 (M, m)、最悪比 < 1)。フロートの桁は証明に使わず、
  Lean の定理が本体。最終段の恒等式は /tmp/probe2.lean で ring により照合済み。

  設定: 2 点とも全座標 |·| ≤ M、分母 |r|, |Om| ≥ m (0 < m, 0 ≤ M)。
  各定理の仮定には下限 (m ≤ |rᵢ|) と上限 (|rᵢ| ≤ M 等) の両方を含める
  (逆冪の評価は上限も要る)。
-/

namespace CFT.E2

/- ## 一般ツールキット: 絶対値・商・冪の差の評価 -/

/-- 冪の差の一般評価 (帰納法)。 -/
theorem e2_abs_pow_sub_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∀ n : ℕ, |a ^ n - b ^ n| ≤ n * M ^ (n - 1) * |a - b| := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      ring
    have h1 : |a * (a ^ n - b ^ n)| ≤ M * (n * M ^ (n - 1) * |a - b|) := by
      have h := mul_le_mul ha ih (abs_nonneg _) hM
      rw [abs_mul]
      exact h
    have h2 : |(a - b) * b ^ n| ≤ |a - b| * M ^ n := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb n) (abs_nonneg _)
    have h3 : M * (n * M ^ (n - 1) * |a - b|) + |a - b| * M ^ n
        = (n + 1 : ℝ) * M ^ (n + 1 - 1) * |a - b| := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hMpow : M * M ^ k = M ^ (k + 1) := (pow_succ' M k).symm
        push_cast
        linear_combination (k + 1 : ℝ) * |a - b| * hMpow
    calc |a ^ (n + 1) - b ^ (n + 1)|
        = |a * (a ^ n - b ^ n) + (a - b) * b ^ n| := by rw [hstep]
      _ ≤ |a * (a ^ n - b ^ n)| + |(a - b) * b ^ n| := abs_add_le _ _
      _ ≤ M * (n * M ^ (n - 1) * |a - b|) + |a - b| * M ^ n := add_le_add h1 h2
      _ = (n + 1 : ℝ) * M ^ (n + 1 - 1) * |a - b| := h3
      _ = ↑(n + 1) * M ^ (n + 1 - 1) * |a - b| := by push_cast; ring

/-- 積の差。 -/
theorem e2_abs_mul_sub_le {a b c d : ℝ} :
    |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
  calc |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]

/-- 商の差。 -/
theorem e2_abs_div_sub_le {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    |a / b - c / d| ≤ |a - c| / |b| + |c| * |b - d| / (|b| * |d|) := by
  have h : a / b - c / d = (a - c) / b + c * (d - b) / (b * d) := by
    field_simp
    ring
  calc |a / b - c / d| = |(a - c) / b + c * (d - b) / (b * d)| := by rw [h]
    _ ≤ |(a - c) / b| + |c * (d - b) / (b * d)| := abs_add_le _ _
    _ = |a - c| / |b| + |c| * |b - d| / (|b| * |d|) := by
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_sub_comm d b]

/-- 逆冪の差 (一般 n)。 -/
theorem e2_abs_inv_pow_sub_le {a b M m : ℝ} (n : ℕ) (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a ^ n - 1 / b ^ n| ≤ n * M ^ (n - 1) / m ^ (2 * n) * |a - b| := by
  have ha' : a ≠ 0 := by
    intro h; rw [h] at ha0; simp at ha0; linarith
  have hb' : b ≠ 0 := by
    intro h; rw [h] at hb0; simp at hb0; linarith
  have h : 1 / a ^ n - 1 / b ^ n = (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    field_simp
  have hpow := e2_abs_pow_sub_le hM hb ha n
  rw [abs_sub_comm b a] at hpow
  have hnum : |b ^ n - a ^ n| ≤ n * M ^ (n - 1) * |a - b| := hpow
  have hden : (0:ℝ) < |a| ^ n * |b| ^ n := by
    apply mul_pos <;> apply pow_pos <;> linarith [abs_pos.mpr ha', abs_pos.mpr hb']
  have hdenlb : m ^ (2 * n) ≤ |a| ^ n * |b| ^ n := by
    rw [show 2 * n = n + n from by ring, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hm) ha0 n)
      (pow_le_pow_left₀ (le_of_lt hm) hb0 n)
      (pow_nonneg (le_of_lt hm) n) (pow_nonneg (abs_nonneg _) n)
  rw [h, abs_div, abs_mul, abs_pow, abs_pow, div_mul_eq_mul_div,
    div_le_div_iff₀ hden (by positivity : (0:ℝ) < m ^ (2 * n))]
  exact mul_le_mul hnum hdenlb (by positivity)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hM _)) (abs_nonneg _))

/-- 二点型の三角不等式。 -/
theorem e2_abs_sub_le {x y : ℝ} : |x - y| ≤ |x| + |y| := by
  have h := abs_add_le x (-y)
  rwa [← sub_eq_add_neg, abs_neg] at h

/-- 定数倍の絶対値。 -/
theorem e2_abs_half_mul {x : ℝ} : |(1 / 2 : ℝ) * x| = (1 / 2) * |x| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]

theorem e2_abs_neg_two_mul {x : ℝ} : |(-2 : ℝ) * x| = 2 * |x| := by
  rw [abs_mul, abs_of_neg (by norm_num : (-2:ℝ) < 0), neg_neg]

theorem e2_abs_three_mul {x : ℝ} : |(3 : ℝ) * x| = 3 * |x| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]

theorem e2_abs_three_mul_div {x y : ℝ} : |3 * x / y| = 3 * |x / y| := by
  rw [abs_div, abs_div, e2_abs_three_mul]
  ring

/-- 逆冪の差の特殊化 (k = 1, 2, 3, 4, 5)。 -/
theorem e2_abs_inv_one_sub_le {a b M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a - 1 / b| ≤ 1 / m ^ 2 * |a - b| := by
  have h := e2_abs_inv_pow_sub_le 1 hm hM ha0 hb0 ha hb
  norm_num at h
  simpa only [one_div] using h

theorem e2_abs_inv_sq_sub_le {a b M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a ^ 2 - 1 / b ^ 2| ≤ 2 * M / m ^ 4 * |a - b| := by
  have h := e2_abs_inv_pow_sub_le 2 hm hM ha0 hb0 ha hb
  norm_num at h
  simpa only [one_div] using h

theorem e2_abs_inv_cube_sub_le {a b M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a ^ 3 - 1 / b ^ 3| ≤ 3 * M ^ 2 / m ^ 6 * |a - b| := by
  have h := e2_abs_inv_pow_sub_le 3 hm hM ha0 hb0 ha hb
  norm_num at h
  simpa only [one_div] using h

theorem e2_abs_inv_pow4_sub_le {a b M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a ^ 4 - 1 / b ^ 4| ≤ 4 * M ^ 3 / m ^ 8 * |a - b| := by
  have h := e2_abs_inv_pow_sub_le 4 hm hM ha0 hb0 ha hb
  norm_num at h
  simpa only [one_div] using h

theorem e2_abs_inv_pow5_sub_le {a b M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (ha0 : m ≤ |a|) (hb0 : m ≤ |b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |1 / a ^ 5 - 1 / b ^ 5| ≤ 5 * M ^ 4 / m ^ 10 * |a - b| := by
  have h := e2_abs_inv_pow_sub_le 5 hm hM ha0 hb0 ha hb
  norm_num at h
  simpa only [one_div] using h

/-- 商の上界。 -/
theorem e2_abs_div_le_of_le {a b A m : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (ha : |a| ≤ A) (hb : m ≤ |b|) : |a| / |b| ≤ A / m := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le hm hb) hm]
  exact mul_le_mul ha hb (le_of_lt hm) hA

theorem e2_abs_div_pow_le_of_le {a b A m : ℝ} (n : ℕ) (hm : 0 < m) (hA : 0 ≤ A)
    (ha : |a| ≤ A) (hb : m ≤ |b|) : |a / b ^ n| ≤ A / m ^ n := by
  rw [abs_div, abs_pow]
  rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hm hb) n) (pow_pos hm n)]
  exact mul_le_mul ha (pow_le_pow_left₀ (le_of_lt hm) hb n)
    (pow_nonneg (le_of_lt hm) n) hA

theorem e2_abs_mul_div_div_le {a b c d A D m : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : |a| ≤ A) (hd : |d| ≤ D) (hb : m ≤ |b|) (hc : m ≤ |c|) :
    |a| * |d| / (|b| * |c|) ≤ (A * D) / (m * m) := by
  rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le hm hb) (lt_of_lt_of_le hm hc)) (mul_pos hm hm)]
  exact mul_le_mul (mul_le_mul ha hd (abs_nonneg _) hA)
    (mul_le_mul hb hc (le_of_lt hm) (abs_nonneg _))
    (mul_nonneg (le_of_lt hm) (le_of_lt hm)) (mul_nonneg hA hD)

theorem e2_abs_inv_pow_le {b m : ℝ} (n : ℕ) (hm : 0 < m) (hb : m ≤ |b|) :
    |1 / b ^ n| ≤ 1 / m ^ n := by
  rw [abs_div, abs_pow, abs_one]
  exact one_div_le_one_div_of_le (pow_pos hm n) (pow_le_pow_left₀ (le_of_lt hm) hb n)

/-- 冪の絶対値の下限。 -/
theorem e2_pow_abs_le {r m : ℝ} (n : ℕ) (hm : 0 < m) (hr : m ≤ |r|) :
    m ^ n ≤ |r ^ n| := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (le_of_lt hm) hr n

/- ## W 多項式の上界と Lipschitz 評価 -/

theorem e2_abs_one_sub_sq_le {W M : ℝ} (hW : |W| ≤ M) :
    |1 - W ^ 2| ≤ 1 + M ^ 2 := by
  calc |1 - W ^ 2| ≤ |1| + |W ^ 2| := e2_abs_sub_le
    _ = 1 + |W| ^ 2 := by rw [abs_one, abs_pow]
    _ ≤ 1 + M ^ 2 := by
        apply add_le_add (le_refl _) _
        exact pow_le_pow_left₀ (abs_nonneg _) hW 2

theorem e2_abs_sq_one_sub_sq_le {W M : ℝ} (hW : |W| ≤ M) :
    |(1 - W ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (e2_abs_one_sub_sq_le hW) 2

theorem e2_abs_W_mul_one_sub_sq_le {W M : ℝ} (hM : 0 ≤ M) (hW : |W| ≤ M) :
    |W * (1 - W ^ 2)| ≤ M + M ^ 3 := by
  calc |W * (1 - W ^ 2)| = |W| * |1 - W ^ 2| := by rw [abs_mul]
    _ ≤ M * (1 + M ^ 2) := mul_le_mul hW (e2_abs_one_sub_sq_le hW) (abs_nonneg _) hM
    _ = M + M ^ 3 := by ring

theorem e2_lip_one_sub_sq {W₁ W₂ M : ℝ} (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| ≤ 2 * M * |W₁ - W₂| := by
  have h : (1 - W₁ ^ 2) - (1 - W₂ ^ 2) = -(W₁ - W₂) * (W₁ + W₂) := by ring
  rw [h, abs_mul, abs_neg]
  calc |W₁ - W₂| * |W₁ + W₂| ≤ |W₁ - W₂| * (|W₁| + |W₂|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |W₁ - W₂| * (M + M) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact add_le_add hW₁ hW₂
    _ = 2 * M * |W₁ - W₂| := by ring

theorem e2_lip_sq_one_sub_sq {W₁ W₂ M : ℝ} (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := by
  have h1 : |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
      ≤ |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * (1 + M ^ 2)
        + (1 + M ^ 2) * |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| := by
    calc |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
        = |((1 - W₁ ^ 2) - (1 - W₂ ^ 2)) * ((1 - W₁ ^ 2) + (1 - W₂ ^ 2))| := by
          congr 1; ring
      _ = |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * |(1 - W₁ ^ 2) + (1 - W₂ ^ 2)| := by rw [abs_mul]
      _ ≤ |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * (1 + M ^ 2)
          + (1 + M ^ 2) * |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| := by
          have hsum : |(1 - W₁ ^ 2) + (1 - W₂ ^ 2)| ≤ (1 + M ^ 2) + (1 + M ^ 2) := by
            calc |(1 - W₁ ^ 2) + (1 - W₂ ^ 2)| ≤ |1 - W₁ ^ 2| + |1 - W₂ ^ 2| := abs_add_le _ _
              _ ≤ (1 + M ^ 2) + (1 + M ^ 2) :=
                  add_le_add (e2_abs_one_sub_sq_le hW₁) (e2_abs_one_sub_sq_le hW₂)
          have h1nn : (0:ℝ) ≤ |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| := abs_nonneg _
          calc |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * |(1 - W₁ ^ 2) + (1 - W₂ ^ 2)|
              ≤ |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * ((1 + M ^ 2) + (1 + M ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum h1nn
            _ = |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * (1 + M ^ 2)
                + (1 + M ^ 2) * |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| := by ring
  have hdiff : |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| ≤ 2 * M * |W₁ - W₂| :=
    e2_lip_one_sub_sq hW₁ hW₂
  calc |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
      ≤ |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| * (1 + M ^ 2)
        + (1 + M ^ 2) * |(1 - W₁ ^ 2) - (1 - W₂ ^ 2)| := h1
    _ ≤ (2 * M * |W₁ - W₂|) * (1 + M ^ 2) + (1 + M ^ 2) * (2 * M * |W₁ - W₂|) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hdiff (by positivity)
        · exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 4 * M * (1 + M ^ 2) * |W₁ - W₂| := by ring

theorem e2_lip_W_mul_one_sub_sq {W₁ W₂ M : ℝ} (hM : 0 ≤ M) (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| ≤ (1 + 3 * M ^ 2) * |W₁ - W₂| := by
  have h1 : W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)
      = (W₁ - W₂) * (1 - (W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2)) := by ring
  rw [h1, abs_mul]
  have h2 : |1 - (W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2)| ≤ 1 + 3 * M ^ 2 := by
    calc |1 - (W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2)| ≤ |1| + |W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2| :=
          e2_abs_sub_le
      _ = 1 + |W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2| := by rw [abs_one]
      _ ≤ 1 + (|W₁ ^ 2| + |W₁ * W₂| + |W₂ ^ 2|) := by
          apply add_le_add (le_refl _) _
          calc |W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2| ≤ |W₁ ^ 2 + W₁ * W₂| + |W₂ ^ 2| := abs_add_le _ _
            _ ≤ (|W₁ ^ 2| + |W₁ * W₂|) + |W₂ ^ 2| := add_le_add (abs_add_le _ _) (le_refl _)
            _ = |W₁ ^ 2| + |W₁ * W₂| + |W₂ ^ 2| := by ring
      _ = 1 + (|W₁| ^ 2 + |W₁| * |W₂| + |W₂| ^ 2) := by rw [abs_pow, abs_mul, abs_pow]
      _ ≤ 1 + (M ^ 2 + M * M + M ^ 2) := by
          apply add_le_add (le_refl _) _
          apply add_le_add
          · exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hW₁ 2)
              (mul_le_mul hW₁ hW₂ (abs_nonneg _) hM)
          · exact pow_le_pow_left₀ (abs_nonneg _) hW₂ 2
      _ = 1 + 3 * M ^ 2 := by ring
  calc |W₁ - W₂| * |1 - (W₁ ^ 2 + W₁ * W₂ + W₂ ^ 2)|
      ≤ |W₁ - W₂| * (1 + 3 * M ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = (1 + 3 * M ^ 2) * |W₁ - W₂| := by ring

/- ## row 0 の係数関数 (e2_rhsR_partial_* の値) -/

/-- rhsR の Om 偏微分 (e2_rhsR_partial_Om の値)。 -/
noncomputable def e2CoeffR_Om (W r : ℝ) : ℝ := (1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r

/-- rhsR の W 偏微分 (e2_rhsR_partial_W の値)。 -/
noncomputable def e2CoeffR_W (Om W r : ℝ) : ℝ := -2 * Om * W * (1 - W ^ 2) / r ^ 3

/-- rhsR の ru 偏微分 (e2_rhsR_partial_ru の値)。 -/
noncomputable def e2CoeffR_ru (rv r : ℝ) : ℝ := -rv / r

/-- rhsR の rv 偏微分 (e2_rhsR_partial_rv の値)。 -/
noncomputable def e2CoeffR_rv (ru r : ℝ) : ℝ := -ru / r

/-- rhsR の r 偏微分 (e2_rhsR_partial_r の値)。 -/
noncomputable def e2CoeffR_r (Om W ru rv r : ℝ) : ℝ :=
  (1 / 2) * Om * (1 / r ^ 2 - 3 * (1 - W ^ 2) ^ 2 / r ^ 4) + ru * rv / r ^ 2

theorem e2CoeffR_Om_eq_partial {Om W ru rv r : ℝ} :
    e2CoeffR_Om W r = deriv (fun x => CFT.Wedge.rhsR x W ru rv r) Om :=
  e2_rhsR_partial_Om.symm

theorem e2CoeffR_W_eq_partial {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    e2CoeffR_W Om W r = deriv (fun x => CFT.Wedge.rhsR Om x ru rv r) W :=
  (e2_rhsR_partial_W hr).symm

theorem e2CoeffR_ru_eq_partial {Om W ru rv r : ℝ} :
    e2CoeffR_ru rv r = deriv (fun x => CFT.Wedge.rhsR Om W x rv r) ru :=
  e2_rhsR_partial_ru.symm

theorem e2CoeffR_rv_eq_partial {Om W ru rv r : ℝ} :
    e2CoeffR_rv ru r = deriv (fun x => CFT.Wedge.rhsR Om W ru x r) rv :=
  e2_rhsR_partial_rv.symm

theorem e2CoeffR_r_eq_partial {Om W ru rv r : ℝ} (hr : r ≠ 0) :
    e2CoeffR_r Om W ru rv r = deriv (fun x => CFT.Wedge.rhsR Om W ru rv x) r :=
  (e2_rhsR_partial_r hr).symm

/- ## row 0 の Lipschitz 評価 -/

/-- cR_Om の Lipschitz 評価。 -/
theorem e2_coeff_R_Om_lip {W₁ r₁ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffR_Om W₁ r₁ - e2CoeffR_Om W₂ r₂|
      ≤ (2 * M * (1 + M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
          + 1 / (2 * m ^ 2)) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hq2 : |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
      ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := e2_lip_sq_one_sub_sq hW₁ hW₂
  have hs1 : |1 / r₁ - 1 / r₂| ≤ 1 / m ^ 2 * |r₁ - r₂| :=
    e2_abs_inv_one_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs1₁ : |1 / r₁| ≤ 1 / m := by
    simpa only [pow_one] using e2_abs_inv_pow_le 1 hm hr₁
  have hq2₂ : |(1 - W₂ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₂
  have hA₂ : |(1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1| ≤ (1 + M ^ 2) ^ 2 / m ^ 2 + 1 := by
    calc |(1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1|
        ≤ |(1 - W₂ ^ 2) ^ 2 / r₂ ^ 2| + |1| := e2_abs_sub_le
      _ = |(1 - W₂ ^ 2) ^ 2 / r₂ ^ 2| + 1 := by rw [abs_one]
      _ ≤ (1 + M ^ 2) ^ 2 / m ^ 2 + 1 := by
          apply add_le_add_right _ 1
          exact e2_abs_div_pow_le_of_le 2 hm (by positivity) hq2₂ hr₂
  -- A := q2/r² - 1 の差
  have hA : |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1 - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1)|
      ≤ (4 * M * (1 + M ^ 2) / m ^ 2) * |W₁ - W₂|
        + ((1 + M ^ 2) ^ 2 * (2 * M / m ^ 4)) * |r₁ - r₂| := by
    have hsub : (1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1 - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1)
        = (1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 := by ring
    rw [hsub]
    have hdiv : |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 2|
        ≤ |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| / |r₁ ^ 2|
          + |(1 - W₂ ^ 2) ^ 2| * |r₁ ^ 2 - r₂ ^ 2| / (|r₁ ^ 2| * |r₂ ^ 2|) :=
      e2_abs_div_sub_le (pow_ne_zero 2 hr₁') (pow_ne_zero 2 hr₂')
    calc |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 2|
        ≤ |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| / |r₁ ^ 2|
          + |(1 - W₂ ^ 2) ^ 2| * |r₁ ^ 2 - r₂ ^ 2| / (|r₁ ^ 2| * |r₂ ^ 2|) := hdiv
      _ ≤ (4 * M * (1 + M ^ 2) * |W₁ - W₂|) / m ^ 2
          + ((1 + M ^ 2) ^ 2 * (2 * M * |r₁ - r₂|)) / (m ^ 2 * m ^ 2) := by
          apply add_le_add
          · exact e2_abs_div_le_of_le (pow_pos hm 2) (by positivity) hq2
              (e2_pow_abs_le 2 hm hr₁)
          · have hpow2 : |r₁ ^ 2 - r₂ ^ 2| ≤ 2 * M * |r₁ - r₂| := by
              have hh := e2_abs_pow_sub_le hM hr₁M hr₂M 2
              norm_num at hh
              exact hh
            exact e2_abs_mul_div_div_le (pow_pos hm 2) (by positivity) (by positivity)
              hq2₂ hpow2 (e2_pow_abs_le 2 hm hr₁) (e2_pow_abs_le 2 hm hr₂)
      _ = (4 * M * (1 + M ^ 2) / m ^ 2) * |W₁ - W₂|
          + ((1 + M ^ 2) ^ 2 * (2 * M / m ^ 4)) * |r₁ - r₂| := by ring
  -- c = (1/2) * A * s1 の差
  have hdef : e2CoeffR_Om W₁ r₁ - e2CoeffR_Om W₂ r₂
      = (1 / 2) * (((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) * (1 / r₁)
        - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1) * (1 / r₂)) := by
    show (1 / 2) * ((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) / r₁
        - (1 / 2) * ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1) / r₂
        = (1 / 2) * (((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) * (1 / r₁)
          - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1) * (1 / r₂))
    ring
  rw [hdef]
  calc |(1 / 2) * (((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) * (1 / r₁)
        - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1) * (1 / r₂))|
      = (1 / 2) * |((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) * (1 / r₁)
        - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1) * (1 / r₂)| := e2_abs_half_mul
    _ ≤ (1 / 2) * (|((1 - W₁ ^ 2) ^ 2 / r₁ ^ 2 - 1) - ((1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1)| * |1 / r₁|
          + |(1 - W₂ ^ 2) ^ 2 / r₂ ^ 2 - 1| * |1 / r₁ - 1 / r₂|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact e2_abs_mul_sub_le
    _ ≤ (1 / 2) * (((4 * M * (1 + M ^ 2) / m ^ 2) * |W₁ - W₂|
          + ((1 + M ^ 2) ^ 2 * (2 * M / m ^ 4)) * |r₁ - r₂|) * (1 / m)
          + ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) * ((1 / m ^ 2) * |r₁ - r₂|)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        apply add_le_add
        · exact mul_le_mul hA hs1₁ (abs_nonneg _)
            (by positivity)
        · exact mul_le_mul hA₂ hs1 (abs_nonneg _) (by positivity)
    _ = (2 * M * (1 + M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
          + 1 / (2 * m ^ 2)) * |r₁ - r₂| := by ring

/-- cR_W の Lipschitz 評価。 -/
theorem e2_coeff_R_W_lip {Om₁ W₁ r₁ Om₂ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffR_W Om₁ W₁ r₁ - e2CoeffR_W Om₂ W₂ r₂|
      ≤ (2 * (M + M ^ 3) / m ^ 3) * |Om₁ - Om₂|
        + (2 * M * (1 + 3 * M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hg : |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| ≤ (1 + 3 * M ^ 2) * |W₁ - W₂| :=
    e2_lip_W_mul_one_sub_sq hM hW₁ hW₂
  have hg₁ : |W₁ * (1 - W₁ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₁
  have hg₂ : |W₂ * (1 - W₂ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₂
  have hs3 : |1 / r₁ ^ 3 - 1 / r₂ ^ 3| ≤ 3 * M ^ 2 / m ^ 6 * |r₁ - r₂| :=
    e2_abs_inv_cube_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs3₁ : |1 / r₁ ^ 3| ≤ 1 / m ^ 3 := e2_abs_inv_pow_le 3 hm hr₁
  -- A := Om * g(W) の差
  have hA : |Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))|
      ≤ (M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
    calc |Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))|
        ≤ |Om₁ - Om₂| * |W₁ * (1 - W₁ ^ 2)| + |Om₂| * |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| :=
          e2_abs_mul_sub_le
      _ ≤ |Om₁ - Om₂| * (M + M ^ 3) + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hg₁ (abs_nonneg _)
          · exact mul_le_mul hOm₂ hg (abs_nonneg _) hM
      _ = (M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by ring
  -- c = -2 * A * s3
  have hdef : e2CoeffR_W Om₁ W₁ r₁ - e2CoeffR_W Om₂ W₂ r₂
      = -2 * ((Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
        - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3)) := by
    show -2 * Om₁ * W₁ * (1 - W₁ ^ 2) / r₁ ^ 3 - -2 * Om₂ * W₂ * (1 - W₂ ^ 2) / r₂ ^ 3
        = -2 * ((Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
          - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3))
    ring
  rw [hdef]
  calc |-2 * ((Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
        - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3))|
      = 2 * |(Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
        - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3)| := e2_abs_neg_two_mul
    _ ≤ 2 * (|Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 3|
          + |Om₂ * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 3 - 1 / r₂ ^ 3|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        exact e2_abs_mul_sub_le
    _ ≤ 2 * (((M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|)) * (1 / m ^ 3)
          + (M * (M + M ^ 3)) * ((3 * M ^ 2 / m ^ 6) * |r₁ - r₂|)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        apply add_le_add
        · exact mul_le_mul hA hs3₁ (abs_nonneg _) (by positivity)
        · have hA₂ : |Om₂ * (W₂ * (1 - W₂ ^ 2))| ≤ M * (M + M ^ 3) := by
            rw [abs_mul]
            exact mul_le_mul hOm₂ hg₂ (abs_nonneg _) hM
          exact mul_le_mul hA₂ hs3 (abs_nonneg _) (by positivity)
    _ = (2 * (M + M ^ 3) / m ^ 3) * |Om₁ - Om₂|
        + (2 * M * (1 + 3 * M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * |r₁ - r₂| := by ring

/-- cR_ru の Lipschitz 評価。 -/
theorem e2_coeff_R_ru_lip {rv₁ r₁ rv₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hrv₁ : |rv₁| ≤ M) (hrv₂ : |rv₂| ≤ M) :
    |e2CoeffR_ru rv₁ r₁ - e2CoeffR_ru rv₂ r₂|
      ≤ (1 / m) * |rv₁ - rv₂| + (M / m ^ 2) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hdef : e2CoeffR_ru rv₁ r₁ - e2CoeffR_ru rv₂ r₂ = -(rv₁ / r₁ - rv₂ / r₂) := by
    show (-rv₁) / r₁ - (-rv₂) / r₂ = -(rv₁ / r₁ - rv₂ / r₂)
    ring
  rw [hdef, abs_neg]
  have hdiv : |rv₁ / r₁ - rv₂ / r₂|
      ≤ |rv₁ - rv₂| / |r₁| + |rv₂| * |r₁ - r₂| / (|r₁| * |r₂|) :=
    e2_abs_div_sub_le hr₁' hr₂'
  calc |rv₁ / r₁ - rv₂ / r₂|
      ≤ |rv₁ - rv₂| / |r₁| + |rv₂| * |r₁ - r₂| / (|r₁| * |r₂|) := hdiv
    _ ≤ |rv₁ - rv₂| / m + (M * |r₁ - r₂|) / (m * m) := by
        apply add_le_add
        · exact e2_abs_div_le_of_le hm (abs_nonneg _) (le_refl _) hr₁
        · exact e2_abs_mul_div_div_le hm hM (abs_nonneg _) hrv₂ (le_refl _) hr₁ hr₂
    _ = (1 / m) * |rv₁ - rv₂| + (M / m ^ 2) * |r₁ - r₂| := by ring

/-- cR_rv の Lipschitz 評価。 -/
theorem e2_coeff_R_rv_lip {ru₁ r₁ ru₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hru₁ : |ru₁| ≤ M) (hru₂ : |ru₂| ≤ M) :
    |e2CoeffR_rv ru₁ r₁ - e2CoeffR_rv ru₂ r₂|
      ≤ (1 / m) * |ru₁ - ru₂| + (M / m ^ 2) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hdef : e2CoeffR_rv ru₁ r₁ - e2CoeffR_rv ru₂ r₂ = -(ru₁ / r₁ - ru₂ / r₂) := by
    show (-ru₁) / r₁ - (-ru₂) / r₂ = -(ru₁ / r₁ - ru₂ / r₂)
    ring
  rw [hdef, abs_neg]
  have hdiv : |ru₁ / r₁ - ru₂ / r₂|
      ≤ |ru₁ - ru₂| / |r₁| + |ru₂| * |r₁ - r₂| / (|r₁| * |r₂|) :=
    e2_abs_div_sub_le hr₁' hr₂'
  calc |ru₁ / r₁ - ru₂ / r₂|
      ≤ |ru₁ - ru₂| / |r₁| + |ru₂| * |r₁ - r₂| / (|r₁| * |r₂|) := hdiv
    _ ≤ |ru₁ - ru₂| / m + (M * |r₁ - r₂|) / (m * m) := by
        apply add_le_add
        · exact e2_abs_div_le_of_le hm (abs_nonneg _) (le_refl _) hr₁
        · exact e2_abs_mul_div_div_le hm hM (abs_nonneg _) hru₂ (le_refl _) hr₁ hr₂
    _ = (1 / m) * |ru₁ - ru₂| + (M / m ^ 2) * |r₁ - r₂| := by ring

/-- cR_r の Lipschitz 評価。 -/
theorem e2_coeff_R_r_lip {Om₁ W₁ ru₁ rv₁ r₁ Om₂ W₂ ru₂ rv₂ r₂ M m : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M)
    (hru₁ : |ru₁| ≤ M) (hru₂ : |ru₂| ≤ M) (hrv₁ : |rv₁| ≤ M) (hrv₂ : |rv₂| ≤ M) :
    |e2CoeffR_r Om₁ W₁ ru₁ rv₁ r₁ - e2CoeffR_r Om₂ W₂ ru₂ rv₂ r₂|
      ≤ ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)) * |Om₁ - Om₂|
        + (6 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
        + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8 + 2 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hq2 : |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
      ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := e2_lip_sq_one_sub_sq hW₁ hW₂
  have hs2 : |1 / r₁ ^ 2 - 1 / r₂ ^ 2| ≤ 2 * M / m ^ 4 * |r₁ - r₂| :=
    e2_abs_inv_sq_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs4 : |1 / r₁ ^ 4 - 1 / r₂ ^ 4| ≤ 4 * M ^ 3 / m ^ 8 * |r₁ - r₂| :=
    e2_abs_inv_pow4_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hq2₂ : |(1 - W₂ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₂
  -- B := 1/r² - 3*q2/r⁴ の差
  have hB : |(1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
        - (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)|
      ≤ (12 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (2 * M / m ^ 4 + 12 * M ^ 3 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by
    have hq2s4 : |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
        ≤ (4 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
          + ((1 + M ^ 2) ^ 2 * (4 * M ^ 3 / m ^ 8)) * |r₁ - r₂| := by
      have hdiv : |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
          ≤ |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| / |r₁ ^ 4|
            + |(1 - W₂ ^ 2) ^ 2| * |r₁ ^ 4 - r₂ ^ 4| / (|r₁ ^ 4| * |r₂ ^ 4|) :=
        e2_abs_div_sub_le (pow_ne_zero 4 hr₁') (pow_ne_zero 4 hr₂')
      calc |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
          ≤ |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| / |r₁ ^ 4|
            + |(1 - W₂ ^ 2) ^ 2| * |r₁ ^ 4 - r₂ ^ 4| / (|r₁ ^ 4| * |r₂ ^ 4|) := hdiv
        _ ≤ (4 * M * (1 + M ^ 2) * |W₁ - W₂|) / m ^ 4
            + ((1 + M ^ 2) ^ 2 * (4 * M ^ 3 * |r₁ - r₂|)) / (m ^ 4 * m ^ 4) := by
            apply add_le_add
            · exact e2_abs_div_le_of_le (pow_pos hm 4) (by positivity) hq2
                (e2_pow_abs_le 4 hm hr₁)
            · have hpow4 : |r₁ ^ 4 - r₂ ^ 4| ≤ 4 * M ^ 3 * |r₁ - r₂| := by
                have hh := e2_abs_pow_sub_le hM hr₁M hr₂M 4
                norm_num at hh
                exact hh
              exact e2_abs_mul_div_div_le (pow_pos hm 4) (by positivity) (by positivity)
                hq2₂ hpow4 (e2_pow_abs_le 4 hm hr₁) (e2_pow_abs_le 4 hm hr₂)
        _ = (4 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
            + ((1 + M ^ 2) ^ 2 * (4 * M ^ 3 / m ^ 8)) * |r₁ - r₂| := by ring
    calc |(1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
          - (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)|
        ≤ |1 / r₁ ^ 2 - 1 / r₂ ^ 2|
          + 3 * |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4| := by
          have h : (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
              - (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)
              = (1 / r₁ ^ 2 - 1 / r₂ ^ 2)
                - 3 * ((1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4) := by ring
          rw [h]
          calc |(1 / r₁ ^ 2 - 1 / r₂ ^ 2)
                - 3 * ((1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)|
              ≤ |1 / r₁ ^ 2 - 1 / r₂ ^ 2|
                + |3 * ((1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)| :=
                e2_abs_sub_le
            _ = |1 / r₁ ^ 2 - 1 / r₂ ^ 2|
                + 3 * |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 - (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4| := by
                rw [e2_abs_three_mul]
      _ ≤ (2 * M / m ^ 4) * |r₁ - r₂|
          + 3 * ((4 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
            + ((1 + M ^ 2) ^ 2 * (4 * M ^ 3 / m ^ 8)) * |r₁ - r₂|) := by
          apply add_le_add hs2 _
          exact mul_le_mul_of_nonneg_left hq2s4 (by norm_num : (0:ℝ) ≤ 3)
      _ = (12 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
          + (2 * M / m ^ 4 + 12 * M ^ 3 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by ring
  -- |B₁| の上界
  have hB₁ : |1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4|
      ≤ 1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4 := by
    calc |1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4|
        ≤ |1 / r₁ ^ 2| + |3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4| := e2_abs_sub_le
      _ = |1 / r₁ ^ 2| + 3 * |(1 - W₁ ^ 2) ^ 2 / r₁ ^ 4| := by rw [e2_abs_three_mul_div]
      _ ≤ 1 / m ^ 2 + 3 * ((1 + M ^ 2) ^ 2 / m ^ 4) := by
          apply add_le_add (e2_abs_inv_pow_le 2 hm hr₁) _
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
          exact e2_abs_div_pow_le_of_le 4 hm (by positivity)
            (e2_abs_sq_one_sub_sq_le hW₁) hr₁
      _ = 1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4 := by ring
  -- ru*rv/r² の差
  have hruv : |ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2|
      ≤ (M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
        + (2 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by
    have hprod : |ru₁ * rv₁ - ru₂ * rv₂| ≤ M * |ru₁ - ru₂| + M * |rv₁ - rv₂| := by
      calc |ru₁ * rv₁ - ru₂ * rv₂|
          ≤ |ru₁ - ru₂| * |rv₁| + |ru₂| * |rv₁ - rv₂| := e2_abs_mul_sub_le
        _ ≤ |ru₁ - ru₂| * M + M * |rv₁ - rv₂| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hrv₁ (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_right hru₂ (abs_nonneg _)
        _ = M * |ru₁ - ru₂| + M * |rv₁ - rv₂| := by ring
    have hdiv : |ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2|
        ≤ |ru₁ * rv₁ - ru₂ * rv₂| / |r₁ ^ 2|
          + |ru₂ * rv₂| * |r₁ ^ 2 - r₂ ^ 2| / (|r₁ ^ 2| * |r₂ ^ 2|) :=
      e2_abs_div_sub_le (pow_ne_zero 2 hr₁') (pow_ne_zero 2 hr₂')
    calc |ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2|
        ≤ |ru₁ * rv₁ - ru₂ * rv₂| / |r₁ ^ 2|
          + |ru₂ * rv₂| * |r₁ ^ 2 - r₂ ^ 2| / (|r₁ ^ 2| * |r₂ ^ 2|) := hdiv
      _ ≤ (M * |ru₁ - ru₂| + M * |rv₁ - rv₂|) / m ^ 2
          + (M ^ 2 * (2 * M * |r₁ - r₂|)) / (m ^ 2 * m ^ 2) := by
          apply add_le_add
          · exact e2_abs_div_le_of_le (pow_pos hm 2) (by positivity) hprod
              (e2_pow_abs_le 2 hm hr₁)
          · have hpow2 : |r₁ ^ 2 - r₂ ^ 2| ≤ 2 * M * |r₁ - r₂| := by
              have hh := e2_abs_pow_sub_le hM hr₁M hr₂M 2
              norm_num at hh
              exact hh
            have hprod₂ : |ru₂ * rv₂| ≤ M ^ 2 := by
              rw [abs_mul]
              calc |ru₂| * |rv₂| ≤ M * M := mul_le_mul hru₂ hrv₂ (abs_nonneg _) hM
                _ = M ^ 2 := by ring
            exact e2_abs_mul_div_div_le (pow_pos hm 2) (by positivity) (by positivity)
              hprod₂ hpow2 (e2_pow_abs_le 2 hm hr₁) (e2_pow_abs_le 2 hm hr₂)
      _ = (M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
          + (2 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by ring
  -- cR_r = (1/2) * Om * B + ru*rv/r² の組立て
  have hdef : e2CoeffR_r Om₁ W₁ ru₁ rv₁ r₁ - e2CoeffR_r Om₂ W₂ ru₂ rv₂ r₂
      = (1 / 2) * ((Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4))
        - (Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)))
        + (ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2) := by
    show (1 / 2) * Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4) + ru₁ * rv₁ / r₁ ^ 2
        - ((1 / 2) * Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4) + ru₂ * rv₂ / r₂ ^ 2)
        = (1 / 2) * ((Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4))
          - (Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)))
          + (ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2)
    ring
  rw [hdef]
  calc |(1 / 2) * ((Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4))
        - (Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)))
        + (ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2)|
      ≤ (1 / 2) * |(Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4))
          - (Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4))|
        + |ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2| := by
        have h1 := abs_add_le ((1 / 2) * ((Om₁ * (1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4))
            - (Om₂ * (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4))))
          (ru₁ * rv₁ / r₁ ^ 2 - ru₂ * rv₂ / r₂ ^ 2)
        rw [e2_abs_half_mul] at h1
        exact h1
    _ ≤ (1 / 2) * (|Om₁ - Om₂| * |1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4|
          + |Om₂| * |(1 / r₁ ^ 2 - 3 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
            - (1 / r₂ ^ 2 - 3 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)|)
        + ((M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
          + (2 * M ^ 3 / m ^ 4) * |r₁ - r₂|) := by
        apply add_le_add _ hruv
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact e2_abs_mul_sub_le
    _ ≤ (1 / 2) * (|Om₁ - Om₂| * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
          + M * ((12 * M * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
            + (2 * M / m ^ 4 + 12 * M ^ 3 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|))
        + ((M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
          + (2 * M ^ 3 / m ^ 4) * |r₁ - r₂|) := by
        apply add_le_add _ (le_refl _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hB₁ (abs_nonneg _)
        · exact mul_le_mul hOm₂ hB (abs_nonneg _) hM
    _ = ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)) * |Om₁ - Om₂|
        + (6 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (M / m ^ 2) * |ru₁ - ru₂| + (M / m ^ 2) * |rv₁ - rv₂|
        + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8 + 2 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by
        ring

end CFT.E2
