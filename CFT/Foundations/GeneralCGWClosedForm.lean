/-
  外部依存 C-16（一般スピン合成・一般 CG 係数）の残り葉 CG-W：
  規格化定数 W の閉形式。

  前回モジュール `GeneralCGClosedForm` で、a = 2j₁, b = 2j₂（自然数）、
  s ≤ a, s ≤ b、J = j₁+j₂−s に対し最高重み係数を
  w_t = C(s,t)·C(a−s+t,t)/C(b,t),  W = Σ_{t=0}^{s} w_t,
  c_t = (−1)^t √(w_t/W) と明示構成し、規格化・J₊ 消滅・一意性
  （重複度高々 1）を証明した。残っていたのは Saalschütz 型の和恒等式

      W = (a+b−s+1)/(a+b−2s+1) · C(a+b−s, s)/C(b, s)

  （厳密有理数で 819 組確認済み・Lean 証明未了）である。
  本モジュールはこれを一般 CG 理論も Saalschütz の定理も引用せず、
  a についての強帰納法で証明する。鍵は漸化式（s ≥ 1, a > s）

      W(a,b,s) = W(a−1,b,s) + (s/b)·W(a−1,b−1,s−1)

  で、項別には Pascal 分解 C(a−s+t,t) = C(a−s+t−1,t)+C(a−s+t−1,t−1)
  と二項係数の比 s·C(s−1,t−1) = t·C(s,t), b·C(b−1,t−1) = t·C(b,t)
  のみから従う。閉形式の側も同じ漸化式を満たす：
  F(a−1,b,s) = C(a+b−s,s)/C(b,s)（分子の A と C(A−1,s) の比が相殺）、
  (s/b)·F(a−1,b−1,s−1) = (s/(a+b−2s+1))·C(a+b−s,s)/C(b,s)。
  底の場合 a = s は望遠鏡和：C(s,t)/C(b,t)
  = ((b+1)/(b−s+1))·(C(s,t)/C(b+1,t) − C(s,t+1)/C(b+1,t+1))。
  s = 0 は自明。

  これで一般 s 最高重み係数の二乗 c_t² の閉形式まで閉じる。
  残り（正直な記録）：重み基底・昇降作用素そのものの型載せ
  （係数列のレベルでは閉じたが、テンソル積空間上の作用素としての
  同定は未了）。数え方は核心残りのまま。
  代数照合：検証記録
  （厳密有理数、819 組、フロート不使用）。
-/
import Mathlib
import CFT.Foundations.GeneralCGClosedForm

namespace CFT.GeneralCGW

open Real Finset CFT.GeneralCGClosed

/-- W の閉形式の右辺 F(a,b,s)
    = (a+b−s+1)/(a+b−2s+1) · C(a+b−s,s)/C(b,s)。 -/
noncomputable def Fclosed (a b s : ℕ) : ℝ :=
  ((a : ℝ) + b - s + 1) / ((a : ℝ) + b - 2 * s + 1)
    * ((Nat.choose (a + b - s) s : ℝ) / (Nat.choose b s : ℝ))

theorem Fclosed_pos {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    0 < Fclosed a b s := by
  unfold Fclosed
  apply mul_pos (div_pos _ _) (div_pos _ _)
  · have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ b := by positivity
    linarith
  · have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (s : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  · exact_mod_cast Nat.choose_pos (by omega)
  · exact_mod_cast Nat.choose_pos hb

/-- 二項係数の比（実数形）：n·C(n−1,t−1) = C(n,t)·t（1 ≤ t ≤ n）。 -/
theorem pred_mul_choose_real {n t : ℕ} (ht : 1 ≤ t) (hn : t ≤ n) :
    (n : ℝ) * (Nat.choose (n - 1) (t - 1) : ℝ)
      = (Nat.choose n t : ℝ) * t := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h := Nat.succ_mul_choose_eq n' t'
  have hcast : (((n' + 1) * Nat.choose n' t' : ℕ) : ℝ)
      = ((Nat.choose (n' + 1) (t' + 1) * (t' + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  simp only [Nat.add_sub_cancel]
  push_cast
  linarith [hcast]

/-- 底の場合 a = s の望遠鏡項：
    C(s,t)/C(b,t) = ((b+1)/(b−s+1))·(g_t − g_{t+1}),
    g_t = C(s,t)/C(b+1,t)（t ≤ s ≤ b）。 -/
theorem telescope_term {b s t : ℕ} (hb : s ≤ b) (ht : t ≤ s) :
    (Nat.choose s t : ℝ) / (Nat.choose b t : ℝ)
      = ((b : ℝ) + 1) / ((b : ℝ) - s + 1)
        * ((Nat.choose s t : ℝ) / (Nat.choose (b + 1) t : ℝ)
          - (Nat.choose s (t + 1) : ℝ) / (Nat.choose (b + 1) (t + 1) : ℝ)) := by
  have hCb : (Nat.choose b t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (le_trans ht hb)).ne'
  have hCb1 : (Nat.choose (b + 1) t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hCb1' : (Nat.choose (b + 1) (t + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hden : (b : ℝ) - s + 1 ≠ 0 := by
    have h : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  -- C(b+1,t)·(b+1−t) = (b+1)·C(b,t)
  have h1 : (Nat.choose (b + 1) t : ℝ) * ((b : ℝ) + 1 - t)
      = ((b : ℝ) + 1) * (Nat.choose b t : ℝ) := by
    have h := Nat.choose_mul_succ_eq b t
    have hcast : ((Nat.choose b t * (b + 1) : ℕ) : ℝ)
        = ((Nat.choose (b + 1) t * (b + 1 - t) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : t ≤ b + 1)] at hcast
    push_cast at hcast
    linarith [hcast]
  -- C(s,t+1)·(t+1) = C(s,t)·(s−t)
  have h2 : (Nat.choose s (t + 1) : ℝ) * ((t : ℝ) + 1)
      = (Nat.choose s t : ℝ) * ((s : ℝ) - t) :=
    choose_succ_mul_real ht
  -- C(b+1,t+1)·(t+1) = C(b+1,t)·(b+1−t)
  have h3 : (Nat.choose (b + 1) (t + 1) : ℝ) * ((t : ℝ) + 1)
      = (Nat.choose (b + 1) t : ℝ) * ((b : ℝ) + 1 - t) := by
    have h := choose_succ_mul_real (n := b + 1) (t := t) (by omega)
    push_cast at h
    linarith [h]
  have hb1 : ((b : ℝ) + 1) ≠ 0 := by positivity
  have hterm : (Nat.choose s t : ℝ) / (Nat.choose (b + 1) t : ℝ)
      = ((Nat.choose s t : ℝ) / (Nat.choose b t : ℝ))
        * (((b : ℝ) + 1 - t) / ((b : ℝ) + 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff hCb1 (mul_ne_zero hCb hb1)]
    linear_combination (-(Nat.choose s t : ℝ)) * h1
  have hterm' : (Nat.choose s (t + 1) : ℝ)
        / (Nat.choose (b + 1) (t + 1) : ℝ)
      = ((Nat.choose s t : ℝ) / (Nat.choose b t : ℝ))
        * (((s : ℝ) - t) / ((b : ℝ) + 1)) := by
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hCb1' (mul_ne_zero hCb hb1)]
    apply mul_right_cancel₀ ht1
    linear_combination
      ((Nat.choose b t : ℝ) * ((b : ℝ) + 1)) * h2
        - ((Nat.choose s t : ℝ) * ((s : ℝ) - t)) * h3
        - ((Nat.choose s t : ℝ) * ((s : ℝ) - t)) * h1
  rw [hterm, hterm']
  field_simp
  ring

/-- 望遠鏡和（一般形）。 -/
theorem sum_range_sub_telescope (g : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (g t - g (t + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- 底の場合 a = s：W(s,b,s) = Fclosed s b s（望遠鏡和）。 -/
theorem W_eq_Fclosed_self {b s : ℕ} (hb : s ≤ b) :
    W s b s = Fclosed s b s := by
  have hK : W s b s = ((b : ℝ) + 1) / ((b : ℝ) - s + 1) := by
    have hsum : W s b s
        = ((b : ℝ) + 1) / ((b : ℝ) - s + 1)
          * ∑ t ∈ Finset.range (s + 1),
            ((Nat.choose s t : ℝ) / (Nat.choose (b + 1) t : ℝ)
              - (Nat.choose s (t + 1) : ℝ)
                / (Nat.choose (b + 1) (t + 1) : ℝ)) := by
      rw [Finset.mul_sum]
      unfold W
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hts : t ≤ s := by omega
      have hw : w s b s t
          = (Nat.choose s t : ℝ) / (Nat.choose b t : ℝ) := by
        unfold w
        have h1 : s - s + t = t := by omega
        rw [h1, Nat.choose_self]
        simp
      rw [hw, telescope_term hb hts]
    rw [hsum, sum_range_sub_telescope]
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
  rw [hK]
  unfold Fclosed
  have h1 : s + b - s = b := by omega
  rw [h1]
  have hCb : (Nat.choose b s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hb).ne'
  have hden : (b : ℝ) - s + 1 ≠ 0 := by
    have h : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  have hnum : (s : ℝ) + b - s + 1 = (b : ℝ) + 1 := by ring
  have hden2 : (s : ℝ) + b - 2 * s + 1 = (b : ℝ) - s + 1 := by ring
  rw [hnum, hden2, div_self hCb, mul_one]

/-- 漸化式の項別形（s ≥ 1, a > s, t ≤ s）：Pascal 分解による。 -/
theorem w_recurrence_term {a b s t : ℕ} (hs : 1 ≤ s) (ha : s < a)
    (hb : s ≤ b) (ht : t ≤ s) :
    w a b s t = w (a - 1) b s t
      + (if t = 0 then 0
        else (s : ℝ) / b * w (a - 1) (b - 1) (s - 1) (t - 1)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [w_zero]
  · rw [if_neg ht0]
    have ht1 : 1 ≤ t := by omega
    have hb0 : (b : ℝ) ≠ 0 := by
      have : 0 < b := by omega
      exact_mod_cast this.ne'
    have hCb : (Nat.choose b t : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (le_trans ht hb)).ne'
    have hCb' : (Nat.choose (b - 1) (t - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    -- Pascal: C(a−s+t,t) = C(a−1−s+t,t) + C(a−1−s+t,t−1)
    have hpas : (Nat.choose (a - s + t) t : ℝ)
        = (Nat.choose (a - 1 - s + t) t : ℝ)
          + (Nat.choose (a - 1 - s + t) (t - 1) : ℝ) := by
      have hnat : Nat.choose (a - s + t) t
          = Nat.choose (a - 1 - s + t) t
            + Nat.choose (a - 1 - s + t) (t - 1) := by
        have h := Nat.choose_succ_succ (a - 1 - s + t) (t - 1)
        simp only [Nat.succ_eq_add_one] at h
        have e1 : a - 1 - s + t + 1 = a - s + t := by omega
        have e2 : (t - 1) + 1 = t := by omega
        rw [e1, e2] at h
        exact h.trans (Nat.add_comm _ _)
      exact_mod_cast hnat
    have hs' : (s : ℝ) * (Nat.choose (s - 1) (t - 1) : ℝ)
        = (Nat.choose s t : ℝ) * t :=
      pred_mul_choose_real ht1 ht
    have hb' : (b : ℝ) * (Nat.choose (b - 1) (t - 1) : ℝ)
        = (Nat.choose b t : ℝ) * t :=
      pred_mul_choose_real ht1 (le_trans ht hb)
    have harg : (a - 1) - (s - 1) + (t - 1) = a - 1 - s + t := by omega
    unfold w
    rw [harg, hpas]
    field_simp
    linear_combination
      ((Nat.choose b t : ℝ) * (Nat.choose s t : ℝ)
        * (Nat.choose (a - 1 - s + t) (t - 1) : ℝ)) * hb'
        - ((Nat.choose b t : ℝ) ^ 2
            * (Nat.choose (a - 1 - s + t) (t - 1) : ℝ)) * hs'

/-- W の漸化式（s ≥ 1, a > s）：
    W(a,b,s) = W(a−1,b,s) + (s/b)·W(a−1,b−1,s−1)。 -/
theorem W_recurrence {a b s : ℕ} (hs : 1 ≤ s) (ha : s < a) (hb : s ≤ b) :
    W a b s = W (a - 1) b s
      + (s : ℝ) / b * W (a - 1) (b - 1) (s - 1) := by
  unfold W
  have hterm : ∀ t ∈ Finset.range (s + 1),
      w a b s t = w (a - 1) b s t
        + (if t = 0 then 0
          else (s : ℝ) / b * w (a - 1) (b - 1) (s - 1) (t - 1)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact w_recurrence_term hs ha hb (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero]
  rw [Finset.mul_sum, show s - 1 + 1 = s by omega]
  apply Finset.sum_congr rfl
  intro t ht
  simp

/-- 閉形式の漸化式（s ≥ 1, a > s）：W と同じ漸化式を満たす。 -/
theorem Fclosed_recurrence {a b s : ℕ} (hs : 1 ≤ s) (ha : s < a)
    (hb : s ≤ b) :
    Fclosed a b s = Fclosed (a - 1) b s
      + (s : ℝ) / b * Fclosed (a - 1) (b - 1) (s - 1) := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : 0 < b := by omega
    exact_mod_cast this.ne'
  have hCb : (Nat.choose b s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hb).ne'
  have hCb' : (Nat.choose (b - 1) (s - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hD : (a : ℝ) + b - 2 * s + 1 ≠ 0 := by
    have h1 : (s : ℝ) < a := by exact_mod_cast ha
    have h2 : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  have hD' : (a : ℝ) + b - 2 * s ≠ 0 := by
    have h1 : (s : ℝ) < a := by exact_mod_cast ha
    have h2 : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  -- A = a+b−s についての二項係数の比
  have hA1 : ((a : ℝ) + b - s) * (Nat.choose (a + b - s - 1) s : ℝ)
      = ((a : ℝ) + b - 2 * s) * (Nat.choose (a + b - s) s : ℝ) := by
    have h := Nat.choose_mul_succ_eq (a + b - s - 1) s
    have e1 : a + b - s - 1 + 1 = a + b - s := by omega
    rw [e1] at h
    have hcast : ((Nat.choose (a + b - s - 1) s * (a + b - s) : ℕ) : ℝ)
        = ((Nat.choose (a + b - s) s * (a + b - s - s) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : s ≤ a + b),
      Nat.cast_sub (by omega : s ≤ a + b - s)] at hcast
    push_cast at hcast
    linarith [hcast]
  have hA2 : ((a : ℝ) + b - s) * (Nat.choose (a + b - s - 1) (s - 1) : ℝ)
      = (Nat.choose (a + b - s) s : ℝ) * s := by
    have h := pred_mul_choose_real (n := a + b - s) (t := s) hs (by omega)
    have e1 : a + b - s - 1 = a + b - s - 1 := rfl
    push_cast [Nat.cast_sub (by omega : s ≤ a + b)] at h
    push_cast at h
    linarith [h]
  have hb' : (b : ℝ) * (Nat.choose (b - 1) (s - 1) : ℝ)
      = (Nat.choose b s : ℝ) * s :=
    pred_mul_choose_real hs hb
  -- F(a−1,b,s) = C(a+b−s,s)/C(b,s)
  have hF1 : Fclosed (a - 1) b s
      = (Nat.choose (a + b - s) s : ℝ) / (Nat.choose b s : ℝ) := by
    unfold Fclosed
    have e1 : (a - 1) + b - s = a + b - s - 1 := by omega
    rw [e1]
    have hc : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
    rw [hc, show (a : ℝ) - 1 + b - s + 1 = (a : ℝ) + b - s by ring,
      show (a : ℝ) - 1 + b - 2 * s + 1 = (a : ℝ) + b - 2 * s by ring]
    field_simp
    linear_combination (Nat.choose b s : ℝ) * hA1
  -- (s/b)·F(a−1,b−1,s−1) = (s/(a+b−2s+1))·C(a+b−s,s)/C(b,s)
  have hF2 : (s : ℝ) / b * Fclosed (a - 1) (b - 1) (s - 1)
      = (s : ℝ) / ((a : ℝ) + b - 2 * s + 1)
        * ((Nat.choose (a + b - s) s : ℝ) / (Nat.choose b s : ℝ)) := by
    unfold Fclosed
    have e1 : (a - 1) + (b - 1) - (s - 1) = a + b - s - 1 := by omega
    rw [e1]
    have hc1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
    have hc2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
    have hc3 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs]; simp
    rw [hc1, hc2, hc3,
      show (a : ℝ) - 1 + ((b : ℝ) - 1) - ((s : ℝ) - 1) + 1
        = (a : ℝ) + b - s by ring,
      show (a : ℝ) - 1 + ((b : ℝ) - 1) - 2 * ((s : ℝ) - 1) + 1
        = (a : ℝ) + b - 2 * s + 1 by ring]
    field_simp
    linear_combination
      ((s : ℝ) * ((a : ℝ) + b - 2 * s + 1) * (Nat.choose b s : ℝ)) * hA2
        - ((s : ℝ) * ((a : ℝ) + b - 2 * s + 1)
            * (Nat.choose (a + b - s) s : ℝ)) * hb'
  rw [hF1, hF2]
  unfold Fclosed
  field_simp
  ring

/-- **CG-W 主定理**：規格化定数の閉形式
    W(a,b,s) = (a+b−s+1)/(a+b−2s+1) · C(a+b−s,s)/C(b,s)
    （s ≤ a, s ≤ b）。a についての強帰納法、漸化式と望遠鏡和のみ。 -/
theorem W_closed_form {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    W a b s = Fclosed a b s := by
  induction a using Nat.strong_induction_on generalizing b s with
  | _ a ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · have hW : W a b 0 = 1 := by
        unfold W
        simp [w_zero]
      have hF : Fclosed a b 0 = 1 := by
        unfold Fclosed
        simp only [Nat.cast_zero, sub_zero, mul_zero, Nat.choose_zero_right,
          Nat.cast_one, div_one, mul_one]
        exact div_self (by positivity)
      rw [hW, hF]
    · have hs : 1 ≤ s := by omega
      rcases eq_or_lt_of_le ha with rfl | ha'
      · exact W_eq_Fclosed_self hb
      · rw [W_recurrence hs ha' hb, Fclosed_recurrence hs ha' hb,
          ih (a - 1) (by omega) (by omega) hb,
          ih (a - 1) (by omega) (by omega) (by omega)]

/-- c₀² の閉形式。 -/
theorem coeff_zero_sq_closed {a b s : ℕ} (ha : s ≤ a) (hb : s ≤ b) :
    coeff a b s 0 ^ 2
      = ((a : ℝ) + b - 2 * s + 1) / ((a : ℝ) + b - s + 1)
        * ((Nat.choose b s : ℝ) / (Nat.choose (a + b - s) s : ℝ)) := by
  rw [coeff_zero_sq ha hb, W_closed_form ha hb]
  unfold Fclosed
  have hCb : (Nat.choose b s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hb).ne'
  have hCA : (Nat.choose (a + b - s) s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hD : (a : ℝ) + b - 2 * s + 1 ≠ 0 := by
    have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  have hN : (a : ℝ) + b - s + 1 ≠ 0 := by
    have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ b := by positivity
    intro hzero; linarith
  field_simp

/-- c_t² の閉形式：c_t² = w_t · (c₀² の閉形式の因子)。 -/
theorem coeff_sq_closed {a b s t : ℕ} (ha : s ≤ a) (hb : s ≤ b)
    (ht : t ≤ s) :
    coeff a b s t ^ 2
      = w a b s t
        * (((a : ℝ) + b - 2 * s + 1) / ((a : ℝ) + b - s + 1)
          * ((Nat.choose b s : ℝ)
            / (Nat.choose (a + b - s) s : ℝ))) := by
  rw [coeff_sq ha hb ht, W_closed_form ha hb]
  unfold Fclosed
  have hCb : (Nat.choose b s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hb).ne'
  have hCA : (Nat.choose (a + b - s) s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hD : (a : ℝ) + b - 2 * s + 1 ≠ 0 := by
    have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (s : ℝ) ≤ b := by exact_mod_cast hb
    intro hzero; linarith
  have hN : (a : ℝ) + b - s + 1 ≠ 0 := by
    have h1 : (s : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ b := by positivity
    intro hzero; linarith
  field_simp

end CFT.GeneralCGW
