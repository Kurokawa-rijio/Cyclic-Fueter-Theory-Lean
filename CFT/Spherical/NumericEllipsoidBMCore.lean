/-
  楕円体変形と Bartnik–McKinnon 列・葉巻列の解析的核

  このモジュールは、四つの数値的主張のうち初等的に証明できる部分を
  分離して証明する。数値そのものを定理として主張することはしない。
  数値計算から得られた係数や近似値は、仮定として型に明示した場合に
  のみ用い、結論はその仮定のもとでの帰結として述べる。

  * 楕円体（S⁹ の二軸族）:体積を保つ対数変形
    φ = diag(ε/k, …, ε/k, −ε/(10−k), …, −ε/(10−k)) に対して
    tr φ = 0、tr φ² と tr φ³ の正確な形、三次不変量の比が
    k = 1, 9 で最大になること、および二次・三次係数への有理数区間の
    仮定のもとで三次モデル 1 + c₂ tr φ² + c₃ tr φ³ が
    |ε| ≤ 3 の範囲で丸い球（ε = 0）以外に停留点をもたず、
    ε ≠ 0 では 1 より大きいことを証明する。極におけるスカラー曲率の
    正確な式も与え、二点での一致だけでは丸い球は選ばれないこと
    （k = 1、軸比 t² = 7/9 が反例）を明示する。
  * Bartnik–McKinnon 列:比 e^{−π/√3} の有理数区間評価
    （6 < e^{π/√3} < 63/10）を π と √3 の区間評価から証明し、
    質量不足がこの比の幾何級数で与えられるという仮定のもとで
    単調性・極限・不足の比を導く。報告された b_n の近似値の列
    そのものの順序と差の減少も、近似値についての算術として述べる。
  * 葉巻列（Λ を入れた閉じた解）:π√2 の区間評価、報告された
    Λ_n の近似値の順序、Λ_n = 1/4 + d_n（d_n → 0）という形の
    仮定のもとでの極限 1/4、円柱モード cos(s/(√2ℓ)) の周期を証明する。
  * 喉の長さの量子化:一段あたりの伸び πℓ/√3 と節間隔 2πℓ/√3 の
    区間評価、および長さが等差数列で与えられる仮定のもとでの
    増分の一定性を証明する。

  残る入力は各組立て定理の仮定として明示する:楕円体では体積規格化
  全スカラー曲率の展開係数と剰余の評価、Bartnik–McKinnon 列では
  解の存在と質量不足の漸近形そのもの、葉巻列では解の存在と
  Λ_n の値・極限への収束の導出である。
-/
import Mathlib

namespace CFT.NumericEllipsoidBM

open Filter Topology

/-! ## 楕円体の二軸族 -/

/-- 体積を保つ対数変形 φ（k 本の軸に ε/k、10−k 本の軸に −ε/(10−k)）の
    tr φ²。 -/
noncomputable def traceSq (k : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 2 * (1 / k + 1 / (10 - k : ℕ))

/-- 同じ変形の tr φ³。 -/
noncomputable def traceCu (k : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 3 * (1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2)

/-- 二次・三次係数 c₂, c₃ をもつ体積規格化全スカラー曲率の三次モデル。 -/
noncomputable def cubicModel (c₂ c₃ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  1 + c₂ * traceSq k ε + c₃ * traceCu k ε

/-- 三次モデルの停留条件を表す式（ε についての導関数の形）。 -/
noncomputable def cubicStationarity (c₂ c₃ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  2 * c₂ * (1 / k + 1 / (10 - k : ℕ)) * ε
    + 3 * c₃ * (1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2) * ε ^ 2

theorem traceSq_pos {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) {ε : ℝ}
    (hε : ε ≠ 0) : 0 < traceSq k ε := by
  interval_cases k <;> norm_num [traceSq] <;> positivity

/-- 三次不変量は k < 5 で正、k = 5 で零、k > 5 で負（ε > 0 のとき）。
    とくに 6 + 4 分割（k = 4 または 6）では三次項は消えない。 -/
theorem traceCu_sign {ε : ℝ} (hε : 0 < ε) :
    0 < traceCu 4 ε ∧ traceCu 5 ε = 0 ∧ traceCu 6 ε < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [traceCu] <;> positivity

/-- 三次不変量の相対的な大きさ |tr φ³| は tr φ² に対して
    |tr φ³| ≤ (8/9) ε · (tr φ² / ε²) の形で抑えられ、等号は k = 1, 9。
    すなわち三次の項が相対的に最も効くのは k = 1, 9 である。 -/
theorem traceCu_le {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    |(1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2)|
      ≤ 8 / 9 * ((1 / k + 1 / (10 - k : ℕ)) : ℝ) := by
  interval_cases k <;> norm_num [abs_le] <;> constructor <;> norm_num

theorem quadCoeff_pos {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    0 < (1 / k + 1 / (10 - k : ℕ) : ℝ) := by
  interval_cases k <;> norm_num

/-- 係数が c₂ ≥ 7/50、|c₃| ≤ 21/1000 をみたすなら、三次モデルは
    |ε| ≤ 3、ε ≠ 0 で 1 より真に大きい。丸い球はこの範囲で
    三次モデルの唯一の大域的最小点である。 -/
theorem cubicModel_gt_one {c₂ c₃ : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hc₂ : 7 / 50 ≤ c₂) (hc₃ : |c₃| ≤ 21 / 1000)
    {ε : ℝ} (hε : ε ≠ 0) (hε3 : |ε| ≤ 3) :
    1 < cubicModel c₂ c₃ k ε := by
  set q : ℝ := 1 / k + 1 / (10 - k : ℕ) with hq
  set r : ℝ := 1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2 with hr
  have hqpos : 0 < q := quadCoeff_pos hk1 hk9
  have hrle : |r| ≤ 8 / 9 * q := traceCu_le hk1 hk9
  have hfactor : cubicModel c₂ c₃ k ε - 1 = ε ^ 2 * (c₂ * q + c₃ * r * ε) := by
    simp [cubicModel, traceSq, traceCu, hq, hr]; ring
  have hbound : |c₃ * r * ε| ≤ 21 / 1000 * (8 / 9 * q) * 3 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul
      (mul_le_mul hc₃ hrle (abs_nonneg r) (by norm_num)) hε3 (abs_nonneg ε)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hqpos.le))
  have hpos : 0 < c₂ * q + c₃ * r * ε := by
    have h1 : -(21 / 1000 * (8 / 9 * q) * 3) ≤ c₃ * r * ε :=
      neg_le_of_abs_le hbound
    have hc2q : 7 / 50 * q ≤ c₂ * q := mul_le_mul_of_nonneg_right hc₂ hqpos.le
    have e1 : 21 / 1000 * (8 / 9 * q) * 3 = 7 / 125 * q := by ring
    rw [e1] at h1
    generalize c₂ * q = X at hc2q ⊢
    generalize c₃ * r * ε = Y at h1 ⊢
    generalize q = Q at hc2q h1 hqpos
    linarith [hc2q, h1, hqpos]
  have : 0 < cubicModel c₂ c₃ k ε - 1 := by
    rw [hfactor]
    exact mul_pos (sq_pos_of_ne_zero hε) hpos
  linarith

/-- 同じ係数の仮定のもとで、三次モデルの停留条件は |ε| ≤ 3 の範囲で
    ε = 0 のときに限る。 -/
theorem cubicStationarity_eq_zero {c₂ c₃ : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hk9 : k ≤ 9) (hc₂ : 7 / 50 ≤ c₂) (hc₃ : |c₃| ≤ 21 / 1000)
    {ε : ℝ} (hε3 : |ε| ≤ 3) (hstat : cubicStationarity c₂ c₃ k ε = 0) :
    ε = 0 := by
  set q : ℝ := 1 / k + 1 / (10 - k : ℕ) with hq
  set r : ℝ := 1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2 with hr
  have hqpos : 0 < q := quadCoeff_pos hk1 hk9
  have hrle : |r| ≤ 8 / 9 * q := traceCu_le hk1 hk9
  have hfactor : cubicStationarity c₂ c₃ k ε
      = ε * (2 * c₂ * q + 3 * c₃ * r * ε) := by
    simp [cubicStationarity, hq, hr]; ring
  rw [hfactor] at hstat
  rcases mul_eq_zero.mp hstat with h | h
  · exact h
  · exfalso
    have hbound : |3 * c₃ * r * ε| ≤ 3 * (21 / 1000) * (8 / 9 * q) * 3 := by
      have e : |3 * c₃ * r * ε| = 3 * |c₃| * |r| * |ε| := by
        rw [abs_mul, abs_mul, abs_mul]; norm_num
      rw [e]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hc₃ (by norm_num)) hrle
          (abs_nonneg r)
          (mul_nonneg (by norm_num) (by norm_num))) hε3 (abs_nonneg ε)
        (mul_nonneg (mul_nonneg (by norm_num) (by norm_num))
          (mul_nonneg (by norm_num) hqpos.le))
    have h1 : -(3 * (21 / 1000) * (8 / 9 * q) * 3) ≤ 3 * c₃ * r * ε :=
      neg_le_of_abs_le hbound
    have hc2q : 7 / 50 * q ≤ c₂ * q := mul_le_mul_of_nonneg_right hc₂ hqpos.le
    have e1 : 3 * (21 / 1000) * (8 / 9 * q) * 3 = 21 / 125 * q := by ring
    rw [e1] at h1
    have h' : 2 * (c₂ * q) + 3 * c₃ * r * ε = 0 := by linear_combination h
    generalize c₂ * q = X at hc2q h'
    generalize 3 * c₃ * r * ε = Y at h1 h'
    generalize q = Q at hc2q h1 hqpos
    linarith [hc2q, h1, hqpos, h']

/-- k 本の軸が a、10−k 本の軸が b の楕円体について、a 軸の端点における
    スカラー曲率に b² を掛けた量。主曲率は (k−1) 個の 1/a と
    (10−k) 個の a/b² であり、t = a/b と置いた。 -/
noncomputable def poleCurvA (k : ℕ) (t : ℝ) : ℝ :=
  (k - 1 : ℝ) * (k - 2) / t ^ 2 + 2 * (k - 1) * (10 - k : ℕ)
    + (10 - k : ℕ) * (9 - k : ℕ) * t ^ 2

/-- b 軸の端点におけるスカラー曲率に b² を掛けた量。主曲率は
    k 個の b/a² と (9−k) 個の 1/b である。 -/
noncomputable def poleCurvB (k : ℕ) (t : ℝ) : ℝ :=
  k * (k - 1 : ℝ) / t ^ 4 + 2 * k * (9 - k : ℕ) / t ^ 2
    + (9 - k : ℕ) * (8 - k : ℕ)

/-- 丸い球（t = 1）ではどちらの端点でもスカラー曲率は 9·8 = 72。 -/
theorem poleCurv_round {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    poleCurvA k 1 = 72 ∧ poleCurvB k 1 = 72 := by
  interval_cases k <;> norm_num [poleCurvA, poleCurvB]

theorem poleCurvA_pos {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) {t : ℝ}
    (ht : 0 < t) : 0 < poleCurvA k t := by
  interval_cases k <;> simp only [poleCurvA] <;> norm_num <;>
    positivity

/-- k = 1 では二つの端点でのスカラー曲率の一致は丸い球と同値である:
    等式は 72t² = 16/t² + 56、すなわち (t² − 1)(72t² + 16) = 0 になる。 -/
theorem poleCurv_one_eq_iff {t : ℝ} (ht : 0 < t) :
    poleCurvA 1 t = poleCurvB 1 t ↔ t = 1 := by
  simp only [poleCurvA, poleCurvB]
  norm_num
  constructor
  · intro h
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    have hmul : 72 * t ^ 2 * t ^ 2 = 16 + 56 * t ^ 2 := by
      field_simp at h
      linarith [h]
    have hfactor : (t ^ 2 - 1) * (72 * t ^ 2 + 16) = 0 := by
      nlinarith [hmul]
    rcases mul_eq_zero.mp hfactor with h1 | h1
    · have : t ^ 2 = 1 := by linarith
      nlinarith [ht, this, sq_nonneg (t - 1)]
    · nlinarith [sq_pos_of_pos ht]
  · intro h
    rw [h]
    norm_num

/-! ## π/√3 と指数比の区間評価 -/

theorem sqrt3_bounds : 173 / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

theorem sqrt2_bounds : 141 / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

/-- π/√3 の有理数区間評価:9/5 < π/√3 < 183/100。 -/
theorem pi_div_sqrt3_bounds :
    9 / 5 < Real.pi / Real.sqrt 3 ∧ Real.pi / Real.sqrt 3 < 183 / 100 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [lt_div_iff₀ hsqrt]
    nlinarith [Real.pi_gt_d2, sqrt3_bounds.2, hsqrt]
  · rw [div_lt_iff₀ hsqrt]
    nlinarith [Real.pi_lt_d2, sqrt3_bounds.1, hsqrt]

/-- e^{π/√3} の区間評価:6 < e^{π/√3} < 63/10。
    下界は指数関数の Taylor 部分和、上界は剰余評価による。 -/
theorem exp_pi_div_sqrt3_bounds :
    6 < Real.exp (Real.pi / Real.sqrt 3)
      ∧ Real.exp (Real.pi / Real.sqrt 3) < 63 / 10 := by
  have hlow : (6 : ℝ) < Real.exp (9 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 5 by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hup : Real.exp (183 / 100) < 63 / 10 := by
    have h := Real.exp_bound' (show (0 : ℝ) ≤ 183 / 200 by norm_num)
      (show (183 : ℝ) / 200 ≤ 1 by norm_num) (n := 6) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 6, (183 / 200 : ℝ) ^ m / m.factorial)
        + (183 / 200 : ℝ) ^ 6 * (6 + 1) / ((6 : ℕ).factorial * 6) ≤ 5 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hhalf : Real.exp (183 / 200) ≤ 5 / 2 := le_trans h hsum
    have hpos : 0 < Real.exp (183 / 200) := Real.exp_pos _
    have hsplit : Real.exp (183 / 100)
        = Real.exp (183 / 200) * Real.exp (183 / 200) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    nlinarith [hhalf, hpos]
  constructor
  · exact lt_of_lt_of_le hlow
      (Real.exp_le_exp.mpr pi_div_sqrt3_bounds.1.le)
  · exact lt_of_le_of_lt
      (Real.exp_le_exp.mpr pi_div_sqrt3_bounds.2.le) hup

/-- Bartnik–McKinnon 列の質量不足の比 e^{−π/√3}。 -/
noncomputable def bmRatio : ℝ := Real.exp (-(Real.pi / Real.sqrt 3))

theorem bmRatio_bounds : 10 / 63 < bmRatio ∧ bmRatio < 1 / 6 := by
  have h := exp_pi_div_sqrt3_bounds
  have hpos : 0 < Real.exp (Real.pi / Real.sqrt 3) := Real.exp_pos _
  constructor
  · have h1 := one_div_lt_one_div_of_lt hpos h.2
    rw [bmRatio, Real.exp_neg]
    convert h1 using 1 <;> norm_num
  · have h1 := one_div_lt_one_div_of_lt (show (0 : ℝ) < 6 by norm_num) h.1
    rw [bmRatio, Real.exp_neg]
    convert h1 using 1 <;> norm_num

theorem bmRatio_pos : 0 < bmRatio := Real.exp_pos _

theorem bmRatio_lt_one : bmRatio < 1 := lt_trans bmRatio_bounds.2 (by norm_num)

/-! ## 質量不足の幾何級数と b_n の近似値 -/

/-- 質量が M n = Mlim − C·qⁿ（q = e^{−π/√3}、C > 0）の形で与えられる
    なら、M は単調に増加して Mlim に収束し、不足は一段ごとに
    ちょうど q 倍になる。 -/
theorem mass_sequence {Mlim C : ℝ} (hC : 0 < C) :
    Monotone (fun n : ℕ => Mlim - C * bmRatio ^ n)
      ∧ Tendsto (fun n : ℕ => Mlim - C * bmRatio ^ n) atTop (𝓝 Mlim)
      ∧ ∀ n : ℕ, Mlim - (Mlim - C * bmRatio ^ (n + 1))
          = bmRatio * (Mlim - (Mlim - C * bmRatio ^ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    have hpow : bmRatio ^ (n + 1) < bmRatio ^ n := by
      rw [pow_succ]
      nlinarith [mul_pos (pow_pos bmRatio_pos n)
        (sub_pos.mpr bmRatio_lt_one), pow_pos bmRatio_pos n]
    show Mlim - C * bmRatio ^ n ≤ Mlim - C * bmRatio ^ (n + 1)
    nlinarith [hC, hpow]
  · have h : Tendsto (fun n : ℕ => Mlim - C * bmRatio ^ n) atTop
        (𝓝 (Mlim - C * 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one bmRatio_pos.le bmRatio_lt_one))
    simpa using h
  · intro n
    rw [pow_succ]; ring

/-- 報告された b₁,…,b₅ の近似値の列そのものについての算術:
    狭義単調増加で 0.71 未満、差は減少する。これは近似値の列の
    性質であり、解の存在や近似の誤差評価ではない。 -/
theorem b_approx_order :
    (4537 : ℝ) / 10000 < 6517 / 10000 ∧ (6517 : ℝ) / 10000 < 6970 / 10000
      ∧ (6970 : ℝ) / 10000 < 7048 / 10000
      ∧ (7048 : ℝ) / 10000 < 7062 / 10000 ∧ (7062 : ℝ) / 10000 < 71 / 100
      ∧ (7062 : ℝ) / 10000 - 7048 / 10000 < 7048 / 10000 - 6970 / 10000
      ∧ (7048 : ℝ) / 10000 - 6970 / 10000 < 6970 / 10000 - 6517 / 10000
      ∧ (6970 : ℝ) / 10000 - 6517 / 10000 < 6517 / 10000 - 4537 / 10000 := by
  norm_num

/-! ## 葉巻列:Λ_n と円柱モード -/

/-- π√2 の区間評価。静的宇宙一個分の長さ π√2ℓ の係数である。 -/
theorem pi_mul_sqrt2_bounds :
    442 / 100 < Real.pi * Real.sqrt 2 ∧ Real.pi * Real.sqrt 2 < 448 / 100 := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_d2)
      (sub_pos.mpr sqrt2_bounds.1), Real.pi_gt_d2, sqrt2_bounds.1]
  · nlinarith [mul_pos (sub_pos.mpr Real.pi_lt_d2)
      (sub_pos.mpr sqrt2_bounds.2), Real.pi_lt_d2, sqrt2_bounds.2,
      Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- 報告された Λ₁,…,Λ₅ の近似値の列そのものについての算術:
    狭義単調減少で 1/4 より大きく、差は減少する。 -/
theorem lambda_approx_order :
    (3 : ℝ) / 4 > 364244 / 1000000 ∧ (364244 : ℝ) / 1000000 > 293218 / 1000000
      ∧ (293218 : ℝ) / 1000000 > 270328 / 1000000
      ∧ (270328 : ℝ) / 1000000 > 260895 / 1000000
      ∧ (260895 : ℝ) / 1000000 > 1 / 4
      ∧ (3 : ℝ) / 4 - 364244 / 1000000 > 364244 / 1000000 - 293218 / 1000000
      ∧ (364244 : ℝ) / 1000000 - 293218 / 1000000
          > 293218 / 1000000 - 270328 / 1000000
      ∧ (293218 : ℝ) / 1000000 - 270328 / 1000000
          > 270328 / 1000000 - 260895 / 1000000 := by
  norm_num

/-- Λ n = 1/4 + d n で d n > 0、d が単調非増加かつ 0 に収束するなら、
    Λ は単調非増加で 1/4 より大きく、1/4 に収束する。 -/
theorem lambda_sequence {d : ℕ → ℝ} (hdpos : ∀ n, 0 < d n)
    (hdmono : Antitone d) (hdlim : Tendsto d atTop (𝓝 0)) :
    Antitone (fun n => 1 / 4 + d n) ∧ (∀ n, 1 / 4 < 1 / 4 + d n)
      ∧ Tendsto (fun n => 1 / 4 + d n) atTop (𝓝 (1 / 4)) := by
  refine ⟨fun a b hab => by
    show 1 / 4 + d b ≤ 1 / 4 + d a
    linarith [hdmono hab], fun n => by linarith [hdpos n], ?_⟩
  have h : Tendsto (fun n => (1 / 4 : ℝ) + d n) atTop (𝓝 (1 / 4 + 0)) :=
    tendsto_const_nhds.add hdlim
  simpa using h

/-- 中央の円柱（半径 √2ℓ）の YM モード cos(s/(√2ℓ)) は
    周期 2π√2ℓ をもち、半周期 π√2ℓ で符号を変える。
    一段あたりの長さの伸びの漸近値 π√2ℓ は半周期に一致する。 -/
theorem cylinder_mode_period {ℓ : ℝ} (hℓ : ℓ ≠ 0) (s : ℝ) :
    Real.cos ((s + 2 * Real.pi * Real.sqrt 2 * ℓ) / (Real.sqrt 2 * ℓ))
        = Real.cos (s / (Real.sqrt 2 * ℓ))
      ∧ Real.cos ((s + Real.pi * Real.sqrt 2 * ℓ) / (Real.sqrt 2 * ℓ))
        = -Real.cos (s / (Real.sqrt 2 * ℓ)) := by
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hden : Real.sqrt 2 * ℓ ≠ 0 := mul_ne_zero hsqrt hℓ
  constructor
  · have e : (s + 2 * Real.pi * Real.sqrt 2 * ℓ) / (Real.sqrt 2 * ℓ)
        = s / (Real.sqrt 2 * ℓ) + 2 * Real.pi := by
      field_simp; ring
    rw [e, Real.cos_add_two_pi]
  · have e : (s + Real.pi * Real.sqrt 2 * ℓ) / (Real.sqrt 2 * ℓ)
        = s / (Real.sqrt 2 * ℓ) + Real.pi := by
      field_simp; ring
    rw [e, Real.cos_add_pi]

/-! ## 喉の長さの量子化 -/

/-- 一段あたりの喉の伸び πℓ/√3 と節間隔 2πℓ/√3 の区間評価（ℓ > 0）。 -/
theorem throat_step_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) :
    9 / 5 * ℓ < Real.pi / Real.sqrt 3 * ℓ
      ∧ Real.pi / Real.sqrt 3 * ℓ < 183 / 100 * ℓ
      ∧ 18 / 5 * ℓ < 2 * (Real.pi / Real.sqrt 3) * ℓ
      ∧ 2 * (Real.pi / Real.sqrt 3) * ℓ < 366 / 100 * ℓ := by
  have h := pi_div_sqrt3_bounds
  refine ⟨mul_lt_mul_of_pos_right h.1 hℓ, mul_lt_mul_of_pos_right h.2 hℓ,
    by nlinarith [mul_lt_mul_of_pos_right h.1 hℓ],
    by nlinarith [mul_lt_mul_of_pos_right h.2 hℓ]⟩

/-- 喉の長さが L n = L₀ + n·(πℓ/√3) の形で与えられるなら、増分は
    一段ごとにちょうど πℓ/√3 で一定であり、L は狭義単調増加である。 -/
theorem throat_length_sequence {L₀ ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ n : ℕ, (L₀ + (n + 1 : ℕ) * (Real.pi / Real.sqrt 3 * ℓ))
        - (L₀ + n * (Real.pi / Real.sqrt 3 * ℓ))
        = Real.pi / Real.sqrt 3 * ℓ)
      ∧ StrictMono (fun n : ℕ => L₀ + n * (Real.pi / Real.sqrt 3 * ℓ)) := by
  have hstep : 0 < Real.pi / Real.sqrt 3 * ℓ := by
    have h1 := (throat_step_bounds hℓ).1
    linarith [h1, hℓ]
  constructor
  · intro n
    push_cast
    ring
  · intro a b hab
    show L₀ + a * (Real.pi / Real.sqrt 3 * ℓ)
      < L₀ + b * (Real.pi / Real.sqrt 3 * ℓ)
    have hcast : (a : ℝ) < b := by exact_mod_cast hab
    have := mul_lt_mul_of_pos_right hcast hstep
    linarith [this]

/-! ## 組立て -/

/-- X.10-C の解析的核:展開係数への区間仮定のもとで、三次モデルは
    |ε| ≤ 3 で丸い球以外に停留点をもたず、丸い球が唯一の最小点であり、
    三次項の相対的な効きは k = 1, 9 で最大である。係数と剰余の
    導出は仮定として残る。 -/
theorem x10c_headline {c₂ c₃ : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hc₂ : 7 / 50 ≤ c₂) (hc₃ : |c₃| ≤ 21 / 1000) :
    (∀ ε : ℝ, ε ≠ 0 → |ε| ≤ 3 → 1 < cubicModel c₂ c₃ k ε)
      ∧ (∀ ε : ℝ, |ε| ≤ 3 → cubicStationarity c₂ c₃ k ε = 0 → ε = 0)
      ∧ |(1 / (k : ℝ) ^ 2 - 1 / ((10 - k : ℕ) : ℝ) ^ 2)|
          ≤ 8 / 9 * ((1 / k + 1 / (10 - k : ℕ)) : ℝ) :=
  ⟨fun ε hε hε3 => cubicModel_gt_one hk1 hk9 hc₂ hc₃ hε hε3,
   fun ε hε3 hstat => cubicStationarity_eq_zero hk1 hk9 hc₂ hc₃ hε3 hstat,
   traceCu_le hk1 hk9⟩

/-- XIII.5 の解析的核:質量が幾何級数の形で与えられる仮定のもとで、
    質量は単調増加して極限に収束し、不足の比は e^{−π/√3} ∈ (10/63, 1/6)。
    解の存在と漸近形の導出は仮定として残る。 -/
theorem xiii5_headline {M : ℕ → ℝ} {Mlim C : ℝ} (hC : 0 < C)
    (hM : ∀ n, M n = Mlim - C * bmRatio ^ n) :
    Monotone M ∧ Tendsto M atTop (𝓝 Mlim)
      ∧ 10 / 63 < bmRatio ∧ bmRatio < 1 / 6 := by
  have h := mass_sequence (Mlim := Mlim) hC
  refine ⟨?_, ?_, bmRatio_bounds.1, bmRatio_bounds.2⟩
  · intro a b hab
    rw [hM a, hM b]
    exact h.1 hab
  · have : M = fun n => Mlim - C * bmRatio ^ n := funext hM
    rw [this]
    exact h.2.1

/-- XIV.4 の解析的核:Λ n = 1/4 + d n（d n > 0、単調非増加、d n → 0）の
    仮定のもとで Λ n ↓ 1/4 であり、一段の伸びの漸近値の係数 π√2 は
    (442/100, 448/100) にある。解の存在と Λ_n の導出は仮定として残る。 -/
theorem xiv4_headline {Λ d : ℕ → ℝ} (hΛ : ∀ n, Λ n = 1 / 4 + d n)
    (hdpos : ∀ n, 0 < d n) (hdmono : Antitone d)
    (hdlim : Tendsto d atTop (𝓝 0)) :
    Antitone Λ ∧ (∀ n, 1 / 4 < Λ n) ∧ Tendsto Λ atTop (𝓝 (1 / 4))
      ∧ 442 / 100 < Real.pi * Real.sqrt 2
      ∧ Real.pi * Real.sqrt 2 < 448 / 100 := by
  have h := lambda_sequence hdpos hdmono hdlim
  have hfun : Λ = fun n => 1 / 4 + d n := funext hΛ
  refine ⟨hfun ▸ h.1, fun n => hΛ n ▸ h.2.1 n, hfun ▸ h.2.2,
    pi_mul_sqrt2_bounds.1, pi_mul_sqrt2_bounds.2⟩

/-- XIV.6 の解析的核:不足の比の逆数は (6, 63/10) にあり報告値 6.13 を
    含む区間と両立し、喉の長さが等差数列で与えられる仮定のもとで
    増分は πℓ/√3 で一定、節間隔 2πℓ/√3 とともに区間評価をもつ。 -/
theorem xiv6_headline {L : ℕ → ℝ} {L₀ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hL : ∀ n, L n = L₀ + n * (Real.pi / Real.sqrt 3 * ℓ)) :
    6 < Real.exp (Real.pi / Real.sqrt 3)
      ∧ Real.exp (Real.pi / Real.sqrt 3) < 63 / 10
      ∧ (∀ n : ℕ, L (n + 1) - L n = Real.pi / Real.sqrt 3 * ℓ)
      ∧ 9 / 5 * ℓ < Real.pi / Real.sqrt 3 * ℓ
      ∧ Real.pi / Real.sqrt 3 * ℓ < 183 / 100 * ℓ := by
  have h := throat_length_sequence (L₀ := L₀) hℓ
  refine ⟨exp_pi_div_sqrt3_bounds.1, exp_pi_div_sqrt3_bounds.2, ?_,
    (throat_step_bounds hℓ).1, (throat_step_bounds hℓ).2.1⟩
  intro n
  rw [hL (n + 1), hL n]
  exact h.1 n

end CFT.NumericEllipsoidBM
