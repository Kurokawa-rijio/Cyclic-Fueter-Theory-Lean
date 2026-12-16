/-
  C-16 (外部依存の自前化): Q6 一般スピン合成の次元公式と
  カシミール・トレース恒等式 

  命題帳 Q6 の残り「一般の j₁, j₂ の次元公式」を閉じる。
  スピンは既存モジュールと同じく m = 2j (ℕ) で添字付け、
  次元 spinDim m = m + 1、カシミール casimir m = m(m+2)/4。

  合成 m ⊗ n の分解に現れるスピンは
    |m − n|, |m − n| + 2, …, m + n   (min m n + 1 個)
  である。本モジュールはこの列について、外部の Clebsch–Gordan
  一般論を引用せず、列そのものの算術として次を証明する:
  * 次元の和 = (m+1)(n+1)（テンソル積の次元と一致するので、
    この列で次元がちょうど尽きる）;
  * カシミールの次元重み付き和
      Σ dim(k)·casimir(k) = dim(m)·dim(n)·(casimir m + casimir n)
    （全角運動量 J² のトレースが二つの因子の和に分かれることの
    次元・固有値レベルの形）;
  * 列の端点・個数・偶奇・単調性、一重項 (k = 0) が現れるのは
    m = n の場合に限ること。

  証明の核は d = |m − n| と置いた多項式恒等式の m に関する帰納法
  （段の差が追加項にちょうど等しいことを ring で確認）。
  sympy 照合: 検証記録
  （段の差 2 件が恒等的に 0、m,n ≤ 12 の全組で厳密一致）。

  形式化していない内容: 一般の Clebsch–Gordan 係数そのもの、
  表現の既約性、SU(2) 群同型（既存モジュールの留保のまま）。
  ここで閉じたのは「一般の次元公式とトレース恒等式」であり、
  分解の存在そのもの（各 k が重複度 1 で現れること）は
  既存の小さい場合と同様、列の同定として置く。
-/
import CFT.Foundations.Q6AngularMomentumSU2

namespace CFT.Q6General

open Finset CFT.Q6

/-- 合成列の核（差 d 版）: スピン d, d+2, …, d+2m の次元の和は
    spinDim m · spinDim (m+d)。 -/
theorem cg_dim_sum_aux (m d : ℕ) :
    ∑ i ∈ range (m + 1), spinDim (d + 2 * i)
      = spinDim m * spinDim (m + d) := by
  induction m with
  | zero => simp [spinDim]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [spinDim]
    ring

/-- 一般次元公式（m ≤ n 版）: スピン n−m, n−m+2, …, n+m の
    次元の和は (m+1)(n+1)。 -/
theorem cg_dim_sum_of_le {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ range (m + 1), spinDim (n - m + 2 * i)
      = spinDim m * spinDim n := by
  have h1 := cg_dim_sum_aux m (n - m)
  rwa [Nat.add_sub_cancel' h] at h1

/-- 一般次元公式（無条件版）: 列 |m−n|, |m−n|+2, …, m+n
    （min m n + 1 個）の次元の和は (m+1)(n+1)。 -/
theorem cg_dim_sum (m n : ℕ) :
    ∑ i ∈ range (min m n + 1),
        spinDim (max m n - min m n + 2 * i)
      = spinDim m * spinDim n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact cg_dim_sum_of_le h
  · rw [min_eq_right h, max_eq_left h, mul_comm]
    exact cg_dim_sum_of_le h

/-- カシミール・トレース恒等式の核（差 d 版）。 -/
theorem cg_casimir_trace_aux (m d : ℕ) :
    ∑ i ∈ range (m + 1), dimQ (d + 2 * i) * casimir (d + 2 * i)
      = dimQ m * dimQ (m + d) * (casimir m + casimir (m + d)) := by
  induction m with
  | zero => simp [dimQ, casimir]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [dimQ, casimir]
    push_cast
    ring

/-- カシミール・トレース恒等式（m ≤ n 版）:
    Σ dim(k)·casimir(k) = dim(m)·dim(n)·(casimir m + casimir n)。 -/
theorem cg_casimir_trace_of_le {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ range (m + 1),
        dimQ (n - m + 2 * i) * casimir (n - m + 2 * i)
      = dimQ m * dimQ n * (casimir m + casimir n) := by
  have h1 := cg_casimir_trace_aux m (n - m)
  rwa [Nat.add_sub_cancel' h] at h1

/-- カシミール・トレース恒等式（無条件版）。 -/
theorem cg_casimir_trace (m n : ℕ) :
    ∑ i ∈ range (min m n + 1),
        dimQ (max m n - min m n + 2 * i)
          * casimir (max m n - min m n + 2 * i)
      = dimQ m * dimQ n * (casimir m + casimir n) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact cg_casimir_trace_of_le h
  · rw [min_eq_right h, max_eq_left h]
    have h1 := cg_casimir_trace_of_le h
    rw [h1]; ring

/-- 合成列の最初のスピンは |m − n|（m ≤ n では n − m）。 -/
theorem cg_first_of_le {m n : ℕ} (h : m ≤ n) :
    n - m + 2 * 0 = n - m := by simp

/-- 合成列の最後のスピンは m + n（m ≤ n、i = m の項）。 -/
theorem cg_last_of_le {m n : ℕ} (h : m ≤ n) :
    n - m + 2 * m = m + n := by omega

/-- 合成列の項数は min m n + 1。 -/
theorem cg_count (m n : ℕ) :
    (range (min m n + 1)).card = min m n + 1 := by
  simp

/-- 合成列のスピンは m + n と同じ偶奇を持つ（m ≤ n 版）。 -/
theorem cg_parity_of_le {m n i : ℕ} (h : m ≤ n) :
    (n - m + 2 * i) % 2 = (m + n) % 2 := by omega

/-- 合成列は狭義単調（隣接項の差は 2）。 -/
theorem cg_step (d i : ℕ) :
    (d + 2 * (i + 1)) = (d + 2 * i) + 2 := by ring

/-- 一重項（スピン 0）が合成列の先頭に現れるのは m = n のときのみ
    （m ≤ n 版: 先頭 n − m = 0 ⟺ m = n）。 -/
theorem cg_singlet_iff {m n : ℕ} (h : m ≤ n) :
    n - m = 0 ↔ m = n := by omega

/-- 等しいスピンの合成では次元の和が奇数の列 1+3+…+(2m+1) = (m+1)²。 -/
theorem cg_dim_sum_self (m : ℕ) :
    ∑ i ∈ range (m + 1), spinDim (2 * i) = (m + 1) ^ 2 := by
  have h1 := cg_dim_sum_aux m 0
  simp only [zero_add, add_zero, spinDim] at h1
  simp only [spinDim]
  rw [h1]; ring

end CFT.Q6General
