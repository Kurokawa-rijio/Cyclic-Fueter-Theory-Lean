/-
  外部依存 C-16（一般スピン合成・一般 CG 係数）の s = 2 最高重み構成と
  一般 s の漸化式核。
  前回（GeneralCGHighestWeight）で J = j₁+j₂−1（s = 1）の最高重み係数と
  重み多重度の数え上げ核を閉じた。本モジュールは一般 CG 理論を引用せず、

    (1) J = j₁+j₂−2（s = 2、j₁, j₂ ≥ 1）の最高重み係数の明示構成：
        重み空間は 3 次元で基底は
          |j₁−2, j₂⟩, |j₁−1, j₂−1⟩, |j₁, j₂−2⟩、
        J₊ 消滅条件は
          c₀√(4j₁−2) + c₁√(2j₂) = 0,
          c₁√(2j₁) + c₂√(4j₂−2) = 0
        で、解は（スカラー倍を除いて一意に）D = (S−1)(2S−1)、S = j₁+j₂ として
          c₀ = √(j₂(2j₂−1)/D),
          c₁ = −√((2j₁−1)(2j₂−1)/D),
          c₂ = √(j₁(2j₁−1)/D)。
        規格化・J₊ 消滅・一意性・符号交代・Casimir 間隔を証明する。
    (2) 一般 s の漸化式核：重み J = S−s の基底
        e_k = |j₁−(s−k), j₂−k⟩（k = 0..s）に対する J₊ 消滅条件は
          c_{t+1}√((t+1)(2j₂−t)) + c_t√((s−t)(2j₁−s+t+1)) = 0
        （t = 0..s−1）であり、係数列は c₀ で決まる（一意性＝重複度高々 1）、
        c₀ = 0 なら全て消え、符号は交代し、二乗比は
          c_{t+1}² (t+1)(2j₂−t) = c_t² (s−t)(2j₁−s+t+1)
        を満たす。これが任意の s への帰納の核になる。

  残り：一般 s の係数の閉形式（漸化式の積の明示と規格化定数の同定）、
  重み基底・昇降作用素そのものの型載せ。
  代数照合：検証記録（sympy 厳密、
  s = 2 具体例と s = 3, 4 の零空間・二乗比公式）。
-/
import Mathlib

namespace CFT.GeneralCGSecond

open Real

variable {j₁ j₂ : ℝ}

/-! ## s = 2 の最高重み係数 -/

/-- 分子の和は分母 D = (S−1)(2S−1)（S = j₁+j₂）に等しい（規格化の算術核）。 -/
theorem cg2_numerator_sum :
    j₂ * (2 * j₂ - 1) + (2 * j₁ - 1) * (2 * j₂ - 1) + j₁ * (2 * j₁ - 1)
      = (j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1) := by ring

/-- J = j₁+j₂−2 最高重み係数の規格化（j₁, j₂ ≥ 1）。 -/
theorem cg2_normalized (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    (sqrt (j₂ * (2 * j₂ - 1) / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))) ^ 2
      + (-sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)
          / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))) ^ 2
      + (sqrt (j₁ * (2 * j₁ - 1)
          / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))) ^ 2 = 1 := by
  have hD : (0:ℝ) < (j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hDnn : (0:ℝ) ≤ (j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1) := le_of_lt hD
  rw [sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hDnn),
    neg_sq,
    sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hDnn),
    sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) hDnn)]
  rw [← add_div, ← add_div, cg2_numerator_sum]
  exact div_self (ne_of_gt hD)

/-- 補助：√(x/D)·√y = √(x·y/D)（x ≥ 0）。 -/
theorem sqrt_div_mul_sqrt {x y D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt (x / D) * sqrt y = sqrt (x * y / D) := by
  rw [sqrt_div hx, div_mul_eq_mul_div, ← sqrt_mul hx,
    ← sqrt_div (mul_nonneg hx hy)]

/-- J₊ 消滅の第一式：c₀√(4j₁−2) + c₁√(2j₂) = 0。
    両項の絶対値はともに √(2j₂(2j₁−1)(2j₂−1)/D)。 -/
theorem cg2_annihilated_first (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    sqrt (j₂ * (2 * j₂ - 1) / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))
        * sqrt (4 * j₁ - 2)
      + (-sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)
          / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))) * sqrt (2 * j₂) = 0 := by
  rw [sqrt_div_mul_sqrt (mul_nonneg (by linarith) (by linarith))
      (by linarith : (0:ℝ) ≤ 4 * j₁ - 2),
    neg_mul,
    sqrt_div_mul_sqrt (mul_nonneg (by linarith) (by linarith))
      (by linarith : (0:ℝ) ≤ 2 * j₂)]
  have harg : j₂ * (2 * j₂ - 1) * (4 * j₁ - 2)
      / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1))
      = (2 * j₁ - 1) * (2 * j₂ - 1) * (2 * j₂)
        / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)) := by
    congr 1; ring
  rw [harg]; ring

/-- J₊ 消滅の第二式：c₁√(2j₁) + c₂√(4j₂−2) = 0。 -/
theorem cg2_annihilated_second (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    (-sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)
        / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))) * sqrt (2 * j₁)
      + sqrt (j₁ * (2 * j₁ - 1) / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))
        * sqrt (4 * j₂ - 2) = 0 := by
  rw [neg_mul,
    sqrt_div_mul_sqrt (mul_nonneg (by linarith) (by linarith))
      (by linarith : (0:ℝ) ≤ 2 * j₁),
    sqrt_div_mul_sqrt (mul_nonneg (by linarith) (by linarith))
      (by linarith : (0:ℝ) ≤ 4 * j₂ - 2)]
  have harg : (2 * j₁ - 1) * (2 * j₂ - 1) * (2 * j₁)
      / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1))
      = j₁ * (2 * j₁ - 1) * (4 * j₂ - 2)
        / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)) := by
    congr 1; ring
  rw [harg]; ring

/-- 符号交代：c₀ > 0、c₁ < 0、c₂ > 0（j₁, j₂ ≥ 1）。 -/
theorem cg2_signs (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    0 < sqrt (j₂ * (2 * j₂ - 1) / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1)))
    ∧ -sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)
        / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1))) < 0
    ∧ 0 < sqrt (j₁ * (2 * j₁ - 1)
        / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1))) := by
  have hD : (0:ℝ) < (j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) hD),
    ?_, sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) hD)⟩
  have : 0 < sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)
      / ((j₁ + j₂ - 1) * (2 * (j₁ + j₂) - 1))) :=
    sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) hD)
  linarith

/-- 一意性：s = 2 の重み空間で J₊ に消されるベクトル (x, y, z)
    （消滅条件2式）は、最高重み係数の分子のスカラー倍に限る。
    すなわち J = j₁+j₂−2 の重複度は高々 1。 -/
theorem cg2_unique (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) (x y z : ℝ)
    (ha : x * sqrt (4 * j₁ - 2) + y * sqrt (2 * j₂) = 0)
    (hb : y * sqrt (2 * j₁) + z * sqrt (4 * j₂ - 2) = 0) :
    ∃ t : ℝ, x = t * sqrt (j₂ * (2 * j₂ - 1))
      ∧ y = -t * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))
      ∧ z = t * sqrt (j₁ * (2 * j₁ - 1)) := by
  have hm : (0:ℝ) < sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)) :=
    sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  refine ⟨-y / sqrt ((2 * j₁ - 1) * (2 * j₂ - 1)), ?_, by field_simp, ?_⟩
  · -- √(2j₂)·√((2j₁−1)(2j₂−1)) = √(4j₁−2)·√(j₂(2j₂−1))
    -- （ともに √(2j₂(2j₁−1)(2j₂−1))）を使って √(2j₂) を消去する
    have hsqrt : sqrt (2 * j₂) * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))
        = sqrt (4 * j₁ - 2) * sqrt (j₂ * (2 * j₂ - 1)) := by
      rw [← sqrt_mul (by linarith : (0:ℝ) ≤ 2 * j₂),
        ← sqrt_mul (by linarith : (0:ℝ) ≤ 4 * j₁ - 2)]
      congr 1; ring
    have key : (x * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))) * sqrt (2 * j₂)
        = (-y * sqrt (j₂ * (2 * j₂ - 1))) * sqrt (2 * j₂) := by
      linear_combination x * hsqrt + sqrt (j₂ * (2 * j₂ - 1)) * ha
    have hne : sqrt (2 * j₂) ≠ 0 :=
      ne_of_gt (sqrt_pos.mpr (by linarith))
    have key2 : x * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))
        = -y * sqrt (j₂ * (2 * j₂ - 1)) :=
      mul_right_cancel₀ hne key
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hm)]
    linear_combination key2
  · have hsqrt : sqrt (2 * j₁) * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))
        = sqrt (4 * j₂ - 2) * sqrt (j₁ * (2 * j₁ - 1)) := by
      rw [← sqrt_mul (by linarith : (0:ℝ) ≤ 2 * j₁),
        ← sqrt_mul (by linarith : (0:ℝ) ≤ 4 * j₂ - 2)]
      congr 1; ring
    have key : (z * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))) * sqrt (2 * j₁)
        = (-y * sqrt (j₁ * (2 * j₁ - 1))) * sqrt (2 * j₁) := by
      linear_combination z * hsqrt + sqrt (j₁ * (2 * j₁ - 1)) * hb
    have hne : sqrt (2 * j₁) ≠ 0 :=
      ne_of_gt (sqrt_pos.mpr (by linarith))
    have key2 : z * sqrt ((2 * j₁ - 1) * (2 * j₂ - 1))
        = -y * sqrt (j₁ * (2 * j₁ - 1)) :=
      mul_right_cancel₀ hne key
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hm)]
    linear_combination key2

/-- Casimir 間隔：J = S−1 と J = S−2 では 2(S−1)。 -/
theorem casimir_gap_second (S : ℝ) :
    (S - 1) * S - (S - 2) * (S - 1) = 2 * (S - 1) := by ring

/-- Casimir 間隔：J = S と J = S−2 では 4S−2。 -/
theorem casimir_gap_top_second (S : ℝ) :
    S * (S + 1) - (S - 2) * (S - 1) = 4 * S - 2 := by ring

/-! ## 一般 s の漸化式核 -/

/-- 抽象漸化式：c_{t+1}·b_t + c_t·a_t = 0（t < s）、b_t ≠ 0、c₀ = 0
    なら c_t = 0（t ≤ s）。最高重み係数の端点が消えれば全体が消える。 -/
theorem recurrence_zero_of_zero {s : ℕ} {a b c : ℕ → ℝ}
    (h : ∀ t < s, c (t + 1) * b t + c t * a t = 0)
    (hb : ∀ t < s, b t ≠ 0) (hc0 : c 0 = 0) :
    ∀ t ≤ s, c t = 0 := by
  intro t
  induction t with
  | zero => intro _; exact hc0
  | succ t ih =>
    intro ht
    have hts : t < s := Nat.lt_of_succ_le ht
    have hct : c t = 0 := ih (le_of_lt hts)
    have := h t hts
    rw [hct, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (hb t hts)

/-- 抽象漸化式の一意性：同じ漸化式を満たす2つの係数列は比例する
    （c_t·d₀ = d_t·c₀、t ≤ s）。すなわち各 J の重複度は高々 1。 -/
theorem recurrence_proportional {s : ℕ} {a b c d : ℕ → ℝ}
    (hc : ∀ t < s, c (t + 1) * b t + c t * a t = 0)
    (hd : ∀ t < s, d (t + 1) * b t + d t * a t = 0)
    (hb : ∀ t < s, b t ≠ 0) :
    ∀ t ≤ s, c t * d 0 = d t * c 0 := by
  intro t
  induction t with
  | zero => intro _; ring
  | succ t ih =>
    intro ht
    have hts : t < s := Nat.lt_of_succ_le ht
    have iht : c t * d 0 = d t * c 0 := ih (le_of_lt hts)
    have key : b t * (c (t + 1) * d 0 - d (t + 1) * c 0) = 0 := by
      linear_combination d 0 * hc t hts - c 0 * hd t hts - a t * iht
    have := (mul_eq_zero.mp key).resolve_left (hb t hts)
    linarith [sub_eq_zero.mp this]

/-- 抽象漸化式の符号交代：a_t, b_t > 0（t < s）、c₀ > 0 なら
    (−1)^t c_t > 0（t ≤ s）。 -/
theorem recurrence_sign_alternating {s : ℕ} {a b c : ℕ → ℝ}
    (h : ∀ t < s, c (t + 1) * b t + c t * a t = 0)
    (ha : ∀ t < s, 0 < a t) (hb : ∀ t < s, 0 < b t) (hc0 : 0 < c 0) :
    ∀ t ≤ s, 0 < (-1 : ℝ) ^ t * c t := by
  intro t
  induction t with
  | zero => intro _; simpa using hc0
  | succ t ih =>
    intro ht
    have hts : t < s := Nat.lt_of_succ_le ht
    have iht : 0 < (-1 : ℝ) ^ t * c t := ih (le_of_lt hts)
    have hprod : 0 < ((-1 : ℝ) ^ (t + 1) * c (t + 1)) * b t := by
      have heq : ((-1 : ℝ) ^ (t + 1) * c (t + 1)) * b t
          = ((-1 : ℝ) ^ t * c t) * a t := by
        have := h t hts
        rw [pow_succ]
        linear_combination -((-1 : ℝ) ^ t) * this
      rw [heq]
      exact mul_pos iht (ha t hts)
    have hprod' : 0 < b t * ((-1 : ℝ) ^ (t + 1) * c (t + 1)) := by
      rw [mul_comm]; exact hprod
    exact pos_of_mul_pos_right hprod' (le_of_lt (hb t hts))

/-- 一般 s の二乗比：J₊ 消滅条件
    c_{t+1}√((t+1)(2j₂−t)) + c_t√((s−t)(2j₁−s+t+1)) = 0 から
    c_{t+1}²·(t+1)(2j₂−t) = c_t²·(s−t)(2j₁−s+t+1)
    （両辺の根号内が非負の場合）。 -/
theorem recurrence_ratio_sq {s t : ℕ} {c : ℕ → ℝ}
    (hB : 0 ≤ ((t : ℝ) + 1) * (2 * j₂ - t))
    (hA : 0 ≤ ((s : ℝ) - t) * (2 * j₁ - s + t + 1))
    (h : c (t + 1) * sqrt (((t : ℝ) + 1) * (2 * j₂ - t))
      + c t * sqrt (((s : ℝ) - t) * (2 * j₁ - s + t + 1)) = 0) :
    (c (t + 1)) ^ 2 * (((t : ℝ) + 1) * (2 * j₂ - t))
      = (c t) ^ 2 * (((s : ℝ) - t) * (2 * j₁ - s + t + 1)) := by
  have heq : c (t + 1) * sqrt (((t : ℝ) + 1) * (2 * j₂ - t))
      = -(c t * sqrt (((s : ℝ) - t) * (2 * j₁ - s + t + 1))) := by
    linarith [h]
  have hsq := congrArg (· ^ 2) heq
  simp only [mul_pow, neg_sq, sq_sqrt hB, sq_sqrt hA] at hsq
  linarith [hsq]

end CFT.GeneralCGSecond
