/-
  外部依存 C-16（一般スピン合成・一般 CG 係数）の一般 s 最高重み係数の
  閉形式。
  前回までで s = 1, 2 の明示係数と一般 s の漸化式核（一意性・符号交代・
  二乗比）を閉じた。本モジュールは一般 CG 理論を引用せず、任意の s について
  最高重み係数を明示構成する。

  設定：a = 2j₁, b = 2j₂（自然数）、s ≤ a, s ≤ b、J = j₁+j₂−s。
  重み J の基底 e_t = |j₁−(s−t), j₂−t⟩（t = 0..s）に対し

      w_t = C(s,t) · C(a−s+t, t) / C(b,t),     W = Σ_{t=0}^{s} w_t,
      c_t = (−1)^t √(w_t / W)

  と置く。証明すること：
    (1) w₀ = 1、w_t > 0（t ≤ s）、二乗比
        w_{t+1}·(t+1)(b−t) = w_t·(s−t)(a−s+t+1)（二項係数の漸化式のみ）；
    (2) Σ c_t² = 1（規格化）、c₀² = 1/W、符号交代 (−1)^t c_t > 0；
    (3) J₊ 消滅 c_{t+1}√((t+1)(b−t)) + c_t√((s−t)(a−s+t+1)) = 0
        （根号内は (t+1)(2j₂−t) と (s−t)(2j₁−s+t+1)）；
    (4) 一意性：消滅条件を満たす任意の係数列は c と比例する
        （前回モジュールの抽象漸化式の一意性を適用。重複度高々 1）；
    (5) 規格化定数の同定の小さい場合：W(s=1) = (a+b)/b、
        W(s=2) = (a+b−2)(a+b−1)/(b(b−1))（前回までの c₀² と一致）、
        一重項の場合 a = b = s では w_t = 1 全て、W = s+1、c_t² = 1/(s+1)；
    (6) Casimir 間隔の一般 s 形。

  残り（正直な記録）：W の閉形式
      W = (a+b−s+1)/(a+b−2s+1) · C(a+b−s, s)/C(b, s)
  は厳密有理数で 819 組（a,b ≤ 12 の全組）確認済みだが、Lean 証明は
  未了（Saalschütz 型の和恒等式。葉 CG-W として残る）。
  重み基底・昇降作用素そのものの型載せも残る。
  代数照合：検証記録
  （厳密有理数、フロート不使用）。
-/
import Mathlib
import CFT.Foundations.GeneralCGSecondHighestWeight

namespace CFT.GeneralCGClosed

open Real Finset

/-- 二乗比の分子列 w_t = C(s,t)·C(a−s+t,t)/C(b,t)（a = 2j₁, b = 2j₂）。 -/
noncomputable def w (a b s t : ℕ) : ℝ :=
  (Nat.choose s t : ℝ) * (Nat.choose (a - s + t) t : ℝ) / (Nat.choose b t : ℝ)

/-- 規格化定数 W = Σ_{t=0}^{s} w_t。 -/
noncomputable def W (a b s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (s + 1), w a b s t

/-- 最高重み係数 c_t = (−1)^t √(w_t/W)。 -/
noncomputable def coeff (a b s t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * sqrt (w a b s t / W a b s)

theorem w_zero (a b s : ℕ) : w a b s 0 = 1 := by
  simp [w]

theorem w_pos {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ≤ s) :
    0 < w a b s t := by
  unfold w
  apply div_pos (mul_pos _ _) _
  · exact_mod_cast Nat.choose_pos ht
  · exact_mod_cast Nat.choose_pos (by omega)
  · exact_mod_cast Nat.choose_pos (le_trans ht hb)

theorem w_nonneg {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ≤ s) :
    0 ≤ w a b s t := le_of_lt (w_pos ha hb ht)

/-- 二項係数の比（実数形）：C(n,t+1)·(t+1) = C(n,t)·(n−t)。 -/
theorem choose_succ_mul_real {n t : ℕ} (ht : t ≤ n) :
    (Nat.choose n (t + 1) : ℝ) * ((t : ℝ) + 1)
      = (Nat.choose n t : ℝ) * ((n : ℝ) - t) := by
  have h := Nat.choose_succ_right_eq n t
  have hcast : ((Nat.choose n (t + 1) * (t + 1) : ℕ) : ℝ)
      = ((Nat.choose n t * (n - t) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub ht] at hcast
  linarith [hcast]

/-- 二乗比：w_{t+1}·(t+1)(b−t) = w_t·(s−t)(a−s+t+1)（t < s ≤ a, s ≤ b）。
    二項係数の漸化式3本のみから従う。 -/
theorem w_ratio {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b) (ht : t < s) :
    w a b s (t + 1) * (((t : ℝ) + 1) * ((b : ℝ) - t))
      = w a b s t * (((s : ℝ) - t) * ((a : ℝ) - s + t + 1)) := by
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hCs : (Nat.choose s (t + 1) : ℝ)
      = (Nat.choose s t : ℝ) * ((s : ℝ) - t) / ((t : ℝ) + 1) := by
    rw [eq_div_iff ht1]; exact choose_succ_mul_real (le_of_lt ht)
  have hCb : (Nat.choose b (t + 1) : ℝ)
      = (Nat.choose b t : ℝ) * ((b : ℝ) - t) / ((t : ℝ) + 1) := by
    rw [eq_div_iff ht1]
    exact choose_succ_mul_real (le_trans (le_of_lt ht) hb)
  have hCa : (Nat.choose (a - s + (t + 1)) (t + 1) : ℝ)
      = (Nat.choose (a - s + t) t : ℝ) * ((a : ℝ) - s + t + 1)
        / ((t : ℝ) + 1) := by
    have h := Nat.succ_mul_choose_eq (a - s + t) t
    have hcast : (((a - s + t).succ * Nat.choose (a - s + t) t : ℕ) : ℝ)
        = ((Nat.choose (a - s + t).succ t.succ * t.succ : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub ha] at hcast
    have hidx : a - s + (t + 1) = (a - s + t).succ := by omega
    rw [hidx, eq_div_iff ht1]
    have hchoose : Nat.choose (a - s + t).succ (t + 1)
        = Nat.choose (a - s + t).succ t.succ := by
      rw [Nat.succ_eq_add_one]
    rw [hchoose]
    linarith [hcast]
  have hCbpos : (Nat.choose b t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (le_trans (le_of_lt ht) hb)).ne'
  have hbt : (b : ℝ) - t ≠ 0 := by
    have : t < b := lt_of_lt_of_le ht hb
    have : (t : ℝ) < b := by exact_mod_cast this
    linarith
  unfold w
  rw [hCs, hCa, hCb]
  field_simp
  ring

theorem one_le_W {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) : 1 ≤ W a b s := by
  have h := Finset.single_le_sum
    (f := fun t => w a b s t)
    (fun t ht => w_nonneg ha hb (by
      have := Finset.mem_range.mp ht; omega))
    (Finset.mem_range.mpr (Nat.succ_pos s))
  simp only [w_zero] at h
  exact h

theorem W_pos {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) : 0 < W a b s :=
  lt_of_lt_of_le one_pos (one_le_W ha hb)

theorem coeff_sq {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ≤ s) :
    (coeff a b s t) ^ 2 = w a b s t / W a b s := by
  unfold coeff
  rw [mul_pow, ← sq_abs ((-1 : ℝ) ^ t)]
  simp [abs_pow, sq_sqrt (div_nonneg (w_nonneg ha hb ht)
    (le_of_lt (W_pos ha hb)))]

/-- 規格化：Σ_{t=0}^{s} c_t² = 1。 -/
theorem coeff_normalized {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    ∑ t ∈ Finset.range (s + 1), (coeff a b s t) ^ 2 = 1 := by
  have hW : W a b s ≠ 0 := ne_of_gt (W_pos ha hb)
  rw [Finset.sum_congr rfl (fun t ht => coeff_sq ha hb (by
    have := Finset.mem_range.mp ht; omega))]
  rw [← Finset.sum_div]
  exact div_self hW

theorem coeff_zero_sq {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    (coeff a b s 0) ^ 2 = 1 / W a b s := by
  rw [coeff_sq ha hb (Nat.zero_le s), w_zero]

/-- 符号交代：(−1)^t c_t > 0（t ≤ s）。 -/
theorem coeff_sign {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ≤ s) :
    0 < (-1 : ℝ) ^ t * coeff a b s t := by
  unfold coeff
  have h1 : (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t * sqrt (w a b s t / W a b s))
      = sqrt (w a b s t / W a b s) := by
    rw [← mul_assoc, ← pow_add]
    simp
  rw [h1]
  exact sqrt_pos.mpr (div_pos (w_pos ha hb ht) (W_pos ha hb))

/-- J₊ 消滅：c_{t+1}√((t+1)(2j₂−t)) + c_t√((s−t)(2j₁−s+t+1)) = 0
    （a = 2j₁, b = 2j₂ と書いた形、t < s）。 -/
theorem coeff_annihilated {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b)
    (ht : t < s) :
    coeff a b s (t + 1) * sqrt (((t : ℝ) + 1) * ((b : ℝ) - t))
      + coeff a b s t
        * sqrt (((s : ℝ) - t) * ((a : ℝ) - s + t + 1)) = 0 := by
  have hW : 0 < W a b s := W_pos ha hb
  have hA : (0:ℝ) ≤ ((t : ℝ) + 1) * ((b : ℝ) - t) := by
    apply mul_nonneg (by positivity)
    have : t < b := lt_of_lt_of_le ht hb
    have : (t : ℝ) < b := by exact_mod_cast this
    linarith
  have hB : (0:ℝ) ≤ ((s : ℝ) - t) * ((a : ℝ) - s + t + 1) := by
    apply mul_nonneg
    · have : (t : ℝ) < s := by exact_mod_cast ht
      linarith
    · have hsa : (s : ℝ) ≤ a := by exact_mod_cast ha
      have ht0 : (0:ℝ) ≤ t := by positivity
      linarith
  have hsqrt : sqrt (w a b s (t + 1) / W a b s)
        * sqrt (((t : ℝ) + 1) * ((b : ℝ) - t))
      = sqrt (w a b s t / W a b s)
        * sqrt (((s : ℝ) - t) * ((a : ℝ) - s + t + 1)) := by
    rw [← sqrt_mul (div_nonneg (w_nonneg ha hb ht) (le_of_lt hW)),
      ← sqrt_mul (div_nonneg (w_nonneg ha hb (le_of_lt ht)) (le_of_lt hW))]
    congr 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, w_ratio ha hb ht]
  unfold coeff
  rw [pow_succ]
  have : (-1 : ℝ) ^ t * -1 * sqrt (w a b s (t + 1) / W a b s)
        * sqrt (((t : ℝ) + 1) * ((b : ℝ) - t))
      = -((-1 : ℝ) ^ t * sqrt (w a b s t / W a b s)
        * sqrt (((s : ℝ) - t) * ((a : ℝ) - s + t + 1))) := by
    linear_combination (-((-1 : ℝ) ^ t)) * hsqrt
  linarith [this]

/-- 一意性：J₊ 消滅条件を満たす任意の係数列 d は c と比例する
    （d_t·c₀ = c_t·d₀、t ≤ s）。すなわち J = j₁+j₂−s の重複度は高々 1。 -/
theorem coeff_unique {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) (d : ℕ → ℝ)
    (hd : ∀ t < s, d (t + 1) * sqrt (((t : ℝ) + 1) * ((b : ℝ) - t))
      + d t * sqrt (((s : ℝ) - t) * ((a : ℝ) - s + t + 1)) = 0) :
    ∀ t ≤ s, d t * coeff a b s 0 = coeff a b s t * d 0 := by
  intro t ht
  exact CFT.GeneralCGSecond.recurrence_proportional
    (a := fun t => sqrt (((s : ℝ) - t) * ((a : ℝ) - s + t + 1)))
    (b := fun t => sqrt (((t : ℝ) + 1) * ((b : ℝ) - t)))
    hd (fun t ht => coeff_annihilated ha hb ht)
    (fun t ht => by
      apply ne_of_gt
      apply sqrt_pos.mpr
      apply mul_pos (by positivity)
      have htb : t < b := lt_of_lt_of_le ht hb
      have : (t : ℝ) < b := by exact_mod_cast htb
      linarith)
    t ht

/-- 規格化定数の s = 1 形：W = (a+b)/b（c₀² = b/(a+b) = j₂/(j₁+j₂)）。 -/
theorem W_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    W a b 1 = ((a : ℝ) + b) / b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold W
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, w_zero]
  have hw1 : w a b 1 1 = (a : ℝ) / b := by
    have hidx : a - 1 + 1 = a := by omega
    unfold w
    rw [hidx]
    simp [Nat.choose_one_right]
  rw [hw1]
  field_simp
  ring

/-- C(n,2)·2 = n(n−1)（実数形）。 -/
theorem choose_two_mul_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := choose_succ_mul_real (n := n) (t := 1) hn
    simp [Nat.choose_one_right] at h
    linarith [h]

/-- 規格化定数の s = 2 形：W = (a+b−2)(a+b−1)/(b(b−1))
    （c₀² = b(b−1)/((a+b−2)(a+b−1))、前回モジュールの係数と一致）。 -/
theorem W_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    W a b 2 = ((a : ℝ) + b - 2) * ((a : ℝ) + b - 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  unfold W
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, w_zero]
  have hw1 : w a b 2 1 = 2 * ((a : ℝ) - 1) / b := by
    unfold w
    have hidx : a - 2 + 1 = a - 1 := by omega
    rw [hidx]
    simp [Nat.choose_one_right]
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
  have hw2 : w a b 2 2 = (a : ℝ) * ((a : ℝ) - 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by
    unfold w
    have hidx : a - 2 + 2 = a := by omega
    rw [hidx]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    have h1 := choose_two_mul_real a
    have h2 := choose_two_mul_real b
    have hA : (Nat.choose a 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
      linarith [h1]
    have hC : (Nat.choose b 2 : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
      linarith [h2]
    rw [hA, hC]
    field_simp
  rw [hw1, hw2]
  field_simp
  ring

/-- 一重項の場合 a = b = s（J = 0）：w_t = 1（t ≤ s）。 -/
theorem w_self {s t : ℕ} (ht : t ≤ s) : w s s s t = 1 := by
  unfold w
  have hidx : s - s + t = t := by omega
  rw [hidx, Nat.choose_self, Nat.cast_one, mul_one]
  exact div_self (by exact_mod_cast (Nat.choose_pos ht).ne')

/-- 一重項の場合：W = s+1、したがって c_t² = 1/(s+1)（全成分等しい大きさ）。 -/
theorem W_self (s : ℕ) : W s s s = (s : ℝ) + 1 := by
  unfold W
  rw [Finset.sum_congr rfl (fun t ht => w_self (by
    have := Finset.mem_range.mp ht; omega))]
  simp

theorem coeff_self_sq {s t : ℕ} (ht : t ≤ s) :
    (coeff s s s t) ^ 2 = 1 / ((s : ℝ) + 1) := by
  rw [coeff_sq (le_refl s) (le_refl s) ht, w_self ht, W_self]

/-- Casimir 間隔の一般 s 形：J = S−s と J = S−s−1 では 2(S−s)。 -/
theorem casimir_gap_general (S s : ℝ) :
    (S - s) * (S - s + 1) - (S - s - 1) * (S - s) = 2 * (S - s) := by ring

/-- Casimir 間隔：J = S と J = S−s では s(2S−s+1)。 -/
theorem casimir_gap_top_general (S s : ℝ) :
    S * (S + 1) - (S - s) * (S - s + 1) = s * (2 * S - s + 1) := by ring

end CFT.GeneralCGClosed
