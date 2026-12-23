/-
  くさびの捕捉、Weyl 不変量の成長、共形平坦な切り口の跳びについて、
  数値計算に頼らずに閉じる解析的な核。

  * くさびでは、拘束から得られる Raychaudhuri 型の符号を定量的な下界に強め、
    両ヌル方向の捕捉、面積半径の単調性、一様な内向き速度のもとでの有限時間の
    零点の存在を示す。波面での跳び 1/√2 には有理数の区間評価を与える。
  * 帽子では、Weyl 不変量 D = N/r²（r = ℓ cos η）について、N の下界から
    D ≥ a/(ℓ² cos²η) を得て、1/cos²η の単調性と η → π/2 での非有界性を示す。
    N が摂動の大きさ ε に比例する範囲では D も ε に比例する。
  * 共形平坦な切り口では、二つの根 0 と −1/ℓ の分離、拘束多項式の符号と
    中点での値、二値しかとらない連続関数の定数性（連続な移行の不存在）、
    拘束多項式が小さい点が二根のどちらかに近いことを示す。
-/
import CFT.Spherical.OmegaCloseItems
import CFT.Junction.RealFunctionClosings
import CFT.Spherical.DumbbellShapeCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real Set

namespace CFT.NumericWedgeWeylJump

/-! ### くさびの捕捉と崩壊の定量的な核 -/

/-- 微分が一様に −c 以下なら、関数は直線 g(0) − cx 以下にある。
    c = 0 の場合が符号だけの捕捉、c > 0 の場合が定量的な内向きの速さである -/
theorem wedge_quantitative_trapped {g g' : ℝ → ℝ} {c : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hderiv : ∀ x, g' x ≤ -c)
    {x : ℝ} (hx : 0 ≤ x) : g x ≤ g 0 - c * x := by
  have hderiv' : ∀ x, HasDerivAt (fun y => g y + c * y) (g' x + c) x := by
    intro x
    have h := (hg x).add ((hasDerivAt_id x).const_mul c)
    convert h using 1
    ring
  have ha : Antitone (fun y => g y + c * y) :=
    antitone_of_deriv_nonpos (fun x => (hderiv' x).differentiableAt)
      (fun x => by rw [(hderiv' x).deriv]; linarith [hderiv x])
  have h := ha hx
  dsimp only at h
  linarith

/-- 両ヌル方向とも波面で r_u/Ω、r_v/Ω が 0 から出て微分が 0 以下なら、
    Ω > 0 のもとでくさびの内部では r_u ≤ 0 かつ r_v ≤ 0（捕捉領域） -/
theorem wedge_both_directions_trapped {gu gu' gv gv' : ℝ → ℝ} {Om ru rv x : ℝ}
    (hgu : ∀ y, HasDerivAt gu (gu' y) y) (hgu' : ∀ y, gu' y ≤ 0) (hgu0 : gu 0 = 0)
    (hgv : ∀ y, HasDerivAt gv (gv' y) y) (hgv' : ∀ y, gv' y ≤ 0) (hgv0 : gv 0 = 0)
    (hx : 0 ≤ x) (hOm : 0 < Om) (hru : ru = Om * gu x) (hrv : rv = Om * gv x) :
    ru ≤ 0 ∧ rv ≤ 0 := by
  have h1 := CFT.OC.oc_trapped hgu hgu' hgu0 hx
  have h2 := CFT.OC.oc_trapped hgv hgv' hgv0 hx
  exact ⟨by rw [hru]; exact mul_nonpos_of_nonneg_of_nonpos hOm.le h1,
    by rw [hrv]; exact mul_nonpos_of_nonneg_of_nonpos hOm.le h2⟩

/-- Raychaudhuri 型の項 −2W_u²/(rΩ) の定量的な上界（負の側への下界）:
    0 < r ≤ R、0 < Ω ≤ M、a ≤ W_u² なら −2W_u²/(rΩ) ≤ −2a/(RM)。
    W_u が下から押さえられ、r と Ω が上から押さえられる範囲では
    捕捉は一様な速さで進む -/
theorem raychaudhuri_quantitative_bound {r Om Wu a R M : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hOm : 0 < Om) (hOmM : Om ≤ M)
    (ha : 0 ≤ a) (haWu : a ≤ Wu ^ 2) :
    -(2 * Wu ^ 2 / (r * Om)) ≤ -(2 * a / (R * M)) := by
  have hR : 0 < R := hr.trans_le hrR
  have hM : 0 < M := hOm.trans_le hOmM
  have hprod : r * Om ≤ R * M :=
    mul_le_mul hrR hOmM hOm.le hR.le
  have hkey : 2 * a / (R * M) ≤ 2 * Wu ^ 2 / (r * Om) := by
    rw [div_le_div_iff (mul_pos hR hM) (mul_pos hr hOm)]
    have h := mul_le_mul haWu hprod (mul_pos hr hOm).le (le_trans ha haWu)
    nlinarith
  linarith

/-- r_u ≤ 0 が続く方向では面積半径は単調に減り、初期値を超えない -/
theorem radius_antitone_of_nonpos_deriv {r r' : ℝ → ℝ}
    (hr : ∀ x, HasDerivAt r (r' x) x) (hderiv : ∀ x, r' x ≤ 0) :
    Antitone r ∧ ∀ {x : ℝ}, 0 ≤ x → r x ≤ r 0 := by
  have ha : Antitone r :=
    antitone_of_deriv_nonpos (fun x => (hr x).differentiableAt)
      (fun x => by rw [(hr x).deriv]; exact hderiv x)
  exact ⟨ha, fun hx => ha hx⟩

/-- 面積半径が一様な速さ c > 0 以上で内向きに動くなら、時刻 r(0)/c までに
    r は 0 に達する。崩壊までの時間の上界は、内向き速度の一様な下界が
    供給されればこの形で閉じる -/
theorem finite_collapse_of_uniform_infall {r r' : ℝ → ℝ} {c : ℝ}
    (hr : ∀ x, HasDerivAt r (r' x) x) (hderiv : ∀ x, r' x ≤ -c)
    (hc : 0 < c) (hr0 : 0 ≤ r 0) :
    r (r 0 / c) ≤ 0 ∧ ∃ x ∈ Icc 0 (r 0 / c), r x = 0 := by
  have hT : 0 ≤ r 0 / c := div_nonneg hr0 hc.le
  have hbound := wedge_quantitative_trapped hr hderiv hT
  have hend : r (r 0 / c) ≤ 0 := by
    have e : c * (r 0 / c) = r 0 := by field_simp [hc.ne']
    linarith
  refine ⟨hend, ?_⟩
  have hcont : Continuous r := continuous_iff_continuousAt.mpr fun x => (hr x).continuousAt
  have hmem : (0 : ℝ) ∈ Icc (r (r 0 / c)) (r 0) := ⟨hend, hr0⟩
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc' hT hcont.continuousOn hmem
  exact ⟨x, hx, hfx⟩

/-- 波面での跳びの大きさ 1/√2 の有理数による区間評価と、その二乗。
    7/10 < 1/√2 < 71/100 であり、(1/√2)² = 1/2 -/
theorem wavefront_jump_rational_bounds :
    7 / 10 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 71 / 100
      ∧ (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs two_ne_zero, one_mul]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  have hlow : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhigh : Real.sqrt 2 < 71 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by rw [heq]; linarith, by rw [heq]; linarith, ?_⟩
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-! ### Weyl 不変量の 1/cos²η 成長の核 -/

/-- 帽子の赤道 r = ℓ cos η では、N ≥ a なら Weyl 不変量 D = N/r² は
    a/(ℓ² cos²η) 以上である。成長率 1/cos²η は、N の下界が供給されれば
    この形で定理になる -/
theorem weyl_D_lower_bound {D N a l η : ℝ} (hl : 0 < l) (hcos : 0 < cos η)
    (ha : a ≤ N) (hD : D = N / (l * cos η) ^ 2) :
    a / (l ^ 2 * cos η ^ 2) ≤ D := by
  have hden : (0 : ℝ) < l ^ 2 * cos η ^ 2 := by positivity
  rw [hD, show (l * cos η) ^ 2 = l ^ 2 * cos η ^ 2 by ring]
  exact (div_le_div_right hden).mpr ha

/-- 1/cos²η は η ∈ [0, π/2) で単調に増え、1 以上である -/
theorem sec_sq_mono {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hle : η₁ ≤ η₂)
    (hη₂ : η₂ < π / 2) :
    1 / cos η₁ ^ 2 ≤ 1 / cos η₂ ^ 2 ∧ 1 ≤ 1 / cos η₂ ^ 2 := by
  have hcos₂ : 0 < cos η₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη₂⟩
  have hcos : cos η₂ ≤ cos η₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hη₁
      (le_trans hη₂.le (by linarith [Real.pi_pos])) hle
  constructor
  · exact one_div_le_one_div_of_le (pow_pos hcos₂ 2)
      (pow_le_pow_left₀ hcos₂.le hcos 2)
  · rw [le_div_iff₀ (pow_pos hcos₂ 2), one_mul]
    exact Real.cos_sq_le_one η₂

/-- 1/cos²η は η → π/2 で非有界である。任意の M に対して
    η ∈ [0, π/2) で 1/cos²η > M となる η がある -/
theorem sec_sq_unbounded (M : ℝ) :
    ∃ η, 0 ≤ η ∧ η < π / 2 ∧ M < 1 / cos η ^ 2 := by
  set t : ℝ := 1 / (|M| + 2) with ht
  have htpos : 0 < t := by
    rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith [abs_nonneg M]
  refine ⟨Real.arccos t, Real.arccos_nonneg t,
    Real.arccos_lt_pi_div_two.mpr htpos, ?_⟩
  have hcos : cos (Real.arccos t) = t :=
    Real.cos_arccos (by linarith [abs_nonneg M, htpos]) ht1
  rw [hcos, ht]
  have hM2 : (|M| + 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < |M| + 2 := by linarith [abs_nonneg M]
    exact this.ne'
  have e : 1 / (1 / (|M| + 2)) ^ 2 = (|M| + 2) ^ 2 := by
    field_simp [hM2]
  rw [e]
  nlinarith [abs_nonneg M, le_abs_self M, sq_nonneg (|M| + 1)]

/-- N と ℓ を固定すれば D = N/(ℓ² cos²η) は η について単調であり、
    二つの時刻の比はちょうど (cos η₁/cos η₂)² である -/
theorem weyl_growth_ratio {N l η₁ η₂ : ℝ} (hN : 0 < N) (hl : 0 < l)
    (hη₁ : 0 ≤ η₁) (hle : η₁ ≤ η₂) (hη₂ : η₂ < π / 2) :
    N / (l ^ 2 * cos η₁ ^ 2) ≤ N / (l ^ 2 * cos η₂ ^ 2)
      ∧ (N / (l ^ 2 * cos η₂ ^ 2)) / (N / (l ^ 2 * cos η₁ ^ 2))
        = (cos η₁ / cos η₂) ^ 2 := by
  have hcos₁ : 0 < cos η₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hle hη₂⟩
  have hcos₂ : 0 < cos η₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη₂⟩
  have hsec := (sec_sq_mono hη₁ hle hη₂).1
  constructor
  · have e₁ : N / (l ^ 2 * cos η₁ ^ 2) = (N / l ^ 2) * (1 / cos η₁ ^ 2) := by
      field_simp [hl.ne', hcos₁.ne']
    have e₂ : N / (l ^ 2 * cos η₂ ^ 2) = (N / l ^ 2) * (1 / cos η₂ ^ 2) := by
      field_simp [hl.ne', hcos₂.ne']
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_left hsec (by positivity)
  · field_simp [hN.ne', hl.ne', hcos₁.ne', hcos₂.ne']
    ring

/-- N が摂動の大きさ ε に比例する範囲では D も ε に比例し、
    D/ε は ε によらない。ε についての線形性はこの形で閉じる -/
theorem weyl_D_linear_in_epsilon {N₁ r ε : ℝ} (hr : r ≠ 0) (hε : ε ≠ 0) :
    (ε * N₁ / r ^ 2) / ε = N₁ / r ^ 2 := by
  field_simp [hr, hε]
  ring

/-! ### 共形平坦な切り口の二根の分離と跳びの核 -/

/-- 二つの根 0 と −1/ℓ は距離 1/ℓ だけ離れ、中点 −1/(2ℓ) はどちらでもない。
    跳びの大きさはちょうど 1/ℓ である -/
theorem two_roots_gap {l y : ℝ} (hl : 0 < l) (hy : y = 0 ∨ y = -1 / l) :
    |y - (-1 / l)| = 1 / l ∨ |y - 0| = 1 / l := by
  have e : (-1 : ℝ) / l = -(1 / l) := by ring
  rcases hy with rfl | rfl
  · left
    rw [e, zero_sub, neg_neg]
    exact abs_of_pos (by positivity : (0 : ℝ) < 1 / l)
  · right
    rw [e, sub_zero, abs_neg]
    exact abs_of_pos (by positivity : (0 : ℝ) < 1 / l)

/-- 中点 −1/(2ℓ) は二根の厳密なあいだにあり、根ではない -/
theorem midpoint_between_roots {l : ℝ} (hl : 0 < l) :
    -1 / l < -1 / (2 * l) ∧ -1 / (2 * l) < 0 := by
  have h : 1 / (2 * l) < 1 / l :=
    one_div_lt_one_div_of_lt hl (by linarith)
  have e1 : (-1 : ℝ) / l = -(1 / l) := by ring
  have e2 : (-1 : ℝ) / (2 * l) = -(1 / (2 * l)) := by ring
  rw [e1, e2]
  constructor <;> linarith [show (0 : ℝ) < 1 / (2 * l) by positivity]

/-- 拘束多項式 P(y) = 2ℓ²y² + 2ℓy は 2ℓ²y(y + 1/ℓ) と因数分解され、
    二根のあいだでは負、外では正、中点では −1/2 である。
    根のあいだに障壁があることが符号で確定する -/
theorem constraint_polynomial_sign {l y : ℝ} (hl : 0 < l) :
    2 * l ^ 2 * y ^ 2 + 2 * l * y = 2 * l ^ 2 * y * (y + 1 / l)
      ∧ (-1 / l < y → y < 0 → 2 * l ^ 2 * y ^ 2 + 2 * l * y < 0)
      ∧ ((y < -1 / l ∨ 0 < y) → 0 < 2 * l ^ 2 * y ^ 2 + 2 * l * y)
      ∧ 2 * l ^ 2 * (-1 / (2 * l)) ^ 2 + 2 * l * (-1 / (2 * l)) = -1 / 2 := by
  have hfact : 2 * l ^ 2 * y ^ 2 + 2 * l * y = 2 * l ^ 2 * y * (y + 1 / l) := by
    field_simp [hl.ne']
    ring
  refine ⟨hfact, ?_, ?_, by field_simp [hl.ne']; ring⟩
  · intro h1 h2
    rw [hfact]
    have h3 : (0 : ℝ) < y + 1 / l := by
      have e : (-1 : ℝ) / l = -(1 / l) := by ring
      linarith
    have h4 : y * (y + 1 / l) < 0 := mul_neg_of_neg_of_pos h2 h3
    have h5 : (0 : ℝ) < 2 * l ^ 2 := by positivity
    calc 2 * l ^ 2 * y * (y + 1 / l) = (2 * l ^ 2) * (y * (y + 1 / l)) := by ring
      _ < 0 := mul_neg_of_pos_of_neg h5 h4
  · intro h
    rw [hfact]
    have h5 : (0 : ℝ) < 2 * l ^ 2 := by positivity
    have h4 : 0 < y * (y + 1 / l) := by
      rcases h with h | h
      · have h3 : y + 1 / l < 0 := by
          have e : (-1 : ℝ) / l = -(1 / l) := by ring
          linarith
        have hy : y < 0 := by
          have h1l : (0 : ℝ) < 1 / l := by positivity
          have e : (-1 : ℝ) / l = -(1 / l) := by ring
          linarith
        exact mul_pos_of_neg_of_neg hy h3
      · have h3 : (0 : ℝ) < y + 1 / l := by
          have : (0 : ℝ) < 1 / l := by positivity
          linarith
        exact mul_pos h h3
    calc (0 : ℝ) < (2 * l ^ 2) * (y * (y + 1 / l)) := mul_pos h5 h4
      _ = 2 * l ^ 2 * y * (y + 1 / l) := by ring

/-- 二値 0 と −1/ℓ しかとらない連続関数は定数である。
    一つの Ω の中で帽子の値 −1/ℓ と首の値 0 を連続につなぐことはできない -/
theorem continuous_two_values_const {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : Continuous f) (hval : ∀ x, f x = 0 ∨ f x = -1 / l) :
    ∀ x y, f x = f y := by
  obtain ⟨hmid1, hmid2⟩ := midpoint_between_roots hl
  have hmid : -1 / l < -1 / (2 * l) ∧ -1 / (2 * l) < 0 := ⟨hmid1, hmid2⟩
  have key : ∀ a b : ℝ, a ≤ b →
      (f a = 0 ∧ f b = -1 / l) ∨ (f a = -1 / l ∧ f b = 0) → False := by
    intro a b hab hcase
    have hmem : (-1 / (2 * l) : ℝ) ∈ Icc (-1 / l) 0 := ⟨hmid.1.le, hmid.2.le⟩
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hsub : Icc (f b) (f a) ⊆ f '' Icc a b :=
        intermediate_value_Icc' hab hf.continuousOn
      rw [ha, hb] at hsub
      obtain ⟨z, -, hfz⟩ := hsub hmem
      rcases hval z with h | h <;> rw [h] at hfz <;> linarith
    · have hsub : Icc (f a) (f b) ⊆ f '' Icc a b :=
        intermediate_value_Icc hab hf.continuousOn
      rw [ha, hb] at hsub
      obtain ⟨z, -, hfz⟩ := hsub hmem
      rcases hval z with h | h <;> rw [h] at hfz <;> linarith
  intro x y
  rcases hval x with hx | hx <;> rcases hval y with hy | hy
  · rw [hx, hy]
  · rcases le_total x y with h | h
    · exact absurd (key x y h (Or.inl ⟨hx, hy⟩)) (not_false)
    · exact absurd (key y x h (Or.inr ⟨hy, hx⟩)) (not_false)
  · rcases le_total x y with h | h
    · exact absurd (key x y h (Or.inr ⟨hx, hy⟩)) (not_false)
    · exact absurd (key y x h (Or.inl ⟨hy, hx⟩)) (not_false)
  · rw [hx, hy]

/-- 跳びの大きさ 1/ℓ は、ℓ ≤ L の範囲では 1/L 以上である。
    跳びが任意に小さくなることはない -/
theorem jump_magnitude_lower {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    1 / L ≤ 1 / l :=
  one_div_le_one_div_of_le hl hL

/-- 拘束多項式の絶対値が δ 以下なら、y は二根 0、−1/ℓ のどちらかから
    √(δ/(2ℓ²)) 以内にある。近似解は根の近くにしかない -/
theorem near_root_of_small_constraint {l y δ : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ)
    (hsmall : |2 * l ^ 2 * y ^ 2 + 2 * l * y| ≤ δ) :
    min |y| |y + 1 / l| ≤ Real.sqrt (δ / (2 * l ^ 2)) := by
  have hfact : 2 * l ^ 2 * y ^ 2 + 2 * l * y = 2 * l ^ 2 * y * (y + 1 / l) := by
    field_simp [hl.ne']
    ring
  have habs : |2 * l ^ 2 * y ^ 2 + 2 * l * y|
      = 2 * l ^ 2 * (|y| * |y + 1 / l|) := by
    rw [hfact]
    rw [show 2 * l ^ 2 * y * (y + 1 / l) = (2 * l ^ 2) * (y * (y + 1 / l)) by ring,
      abs_mul, abs_of_pos (show (0 : ℝ) < 2 * l ^ 2 by positivity), abs_mul]
  have hmin_nonneg : 0 ≤ min |y| |y + 1 / l| :=
    le_min (abs_nonneg y) (abs_nonneg _)
  have hmin_sq : (min |y| |y + 1 / l|) ^ 2 ≤ |y| * |y + 1 / l| := by
    have h := mul_le_mul (min_le_left |y| |y + 1 / l|)
      (min_le_right |y| |y + 1 / l|) hmin_nonneg (abs_nonneg y)
    calc (min |y| |y + 1 / l|) ^ 2
        = min |y| |y + 1 / l| * min |y| |y + 1 / l| := by ring
      _ ≤ |y| * |y + 1 / l| := h
  have hden : (0 : ℝ) < 2 * l ^ 2 := by positivity
  have hle : (min |y| |y + 1 / l|) ^ 2 ≤ δ / (2 * l ^ 2) := by
    rw [le_div_iff₀ hden]
    calc (min |y| |y + 1 / l|) ^ 2 * (2 * l ^ 2)
        ≤ (|y| * |y + 1 / l|) * (2 * l ^ 2) :=
          mul_le_mul_of_nonneg_right hmin_sq hden.le
      _ = |2 * l ^ 2 * y ^ 2 + 2 * l * y| := by rw [habs]; ring
      _ ≤ δ := hsmall
  exact (Real.le_sqrt hmin_nonneg (by positivity)).mpr hle

/-- 組立て:時間対称な切り口の極値球面では Ω_ηη/Ω² は二根のどちらかであり、
    その値が切り口の上で連続に変わるなら定数でなければならない。
    帽子と首のあいだで跳びを連続に消すことはできない -/
theorem xiii4_no_continuous_jump {l Ω0 Ωcc Ωηη : ℝ} {f : ℝ → ℝ}
    (hl : 0 < l) (hne : Ω0 ≠ 0) (htrace : -Ωηη + Ωcc = Ω0)
    (hP : 2 * l ^ 2 * ((Ωcc - Ω0) / Ω0 / Ω0) ^ 2
        + 2 * l * ((Ωcc - Ω0) / Ω0 / Ω0)
        + l ^ 2 * (1 - 0 ^ 2) ^ 2 / l ^ 2 - (1 - 0 ^ 2) = 0)
    (hf : Continuous f) (hval : ∀ x, f x = 0 ∨ f x = -1 / l) :
    (Ωηη / Ω0 ^ 2 = 0 ∨ Ωηη / Ω0 ^ 2 = -1 / l) ∧ ∀ x y, f x = f y :=
  ⟨CFT.RR.rr_conformal_two_values l Ω0 Ωcc Ωηη hl.ne' hne htrace hP,
    continuous_two_values_const hl hf hval⟩

end CFT.NumericWedgeWeylJump
