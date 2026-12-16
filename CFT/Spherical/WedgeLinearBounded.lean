import CFT.Spherical.WedgeLinearOrdersComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
  小分け帳 A1-10.17（矩形での有界性）と A1-10.18（sup bound の
  引き渡し形）の Lean 化。あわせて A1-10.19.3（新モジュール (iii)
  `CFT.Spherical.WedgeLinearBounded`）の中身である。

  矩形 [0,U]×[0,V]（U,V ≥ 0）で U+V < π/√2 のとき：
  - η=(u+v)/√2 ∈ [0,(U+V)/√2] ⊂ [0,π/2)、
    χ=π/2+(v−u)/√2 ∈ (0,π)。
    なお小分け帳の第二条件 |V−U| < π/√2 は、U,V ≥ 0 では
    |V−U| ≤ U+V により第一条件から従う（冗長）。
  - 一様な正の下界が陽に取れる：
      sin χ = cos((v−u)/√2) ≥ cos(max U V/√2) =: s₀ > 0、
      cos η ≥ cos((U+V)/√2) =: c₀ > 0。
    (U,V)=(1,1) では s₀=cos(1/√2)≈0.7602、c₀=cos√2≈0.1559 で、
    区間評価による従来の下界（0.6676・0.1360）より鋭い。
  - 脱特異化恒等式 31 件（`WedgeLinearOrders` 8 件＋
    `WedgeLinearOrdersComplete` 23 件）の各係数について、
    |係数| ≤ M / (s₀・c₀ の冪) という陽的な sup bound を与える。
    M は右辺の正則な閉形式の粗い絶対値 bound（|sin|,|cos| ≤ 1）。
    これが A2 のモード分解・B1 の積分条件へ渡す形である
    （抽象的な「コンパクト上連続ゆえ有界」ではなく定数つき）。

  検証：下界の数値と M の妥当性は
  検証記録 で照合（フロートは診断のみ、
  認定は本モジュールの Lean 証明による）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 800000

/-- 矩形上での sin χ の一様下界 s₀ = cos(max U V/√2)。 -/
noncomputable def rectSinLower (U V : ℝ) : ℝ :=
  Real.cos (max U V / Real.sqrt 2)

/-- 矩形上での cos η の一様下界 c₀ = cos((U+V)/√2)。 -/
noncomputable def rectCosLower (U V : ℝ) : ℝ :=
  Real.cos ((U + V) / Real.sqrt 2)

section RectangleGeometry

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sum_div_sqrt_two_lt {U V : ℝ}
    (hsum : U + V < Real.pi / Real.sqrt 2) :
    (U + V) / Real.sqrt 2 < Real.pi / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  rw [div_lt_iff₀ sqrt_two_pos]
  have heq : Real.pi / 2 * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    rw [eq_div_iff (ne_of_gt sqrt_two_pos)]
    nlinarith [h2, Real.pi_pos]
  rw [heq]
  exact hsum

private lemma max_le_sum {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    max U V ≤ U + V := by
  rcases le_total U V with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma max_div_sqrt_two_lt {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2) :
    max U V / Real.sqrt 2 < Real.pi / 2 :=
  lt_of_le_of_lt
    ((div_le_div_iff_of_pos_right sqrt_two_pos).mpr (max_le_sum hU hV))
    (sum_div_sqrt_two_lt hsum)

private lemma abs_sub_div_sqrt_two_le {U V u v : ℝ}
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |(v - u) / Real.sqrt 2| ≤ max U V / Real.sqrt 2 := by
  rw [abs_div, abs_of_pos sqrt_two_pos]
  apply (div_le_div_iff_of_pos_right sqrt_two_pos).mpr
  rw [abs_le]
  constructor
  · have h1 : u ≤ max U V := le_trans hu.2 (le_max_left U V)
    linarith [hv.1, le_max_right U V]
  · have h1 : v ≤ max U V := le_trans hv.2 (le_max_right U V)
    linarith [hu.1]

/-- η の範囲：0 ≤ η ≤ (U+V)/√2 < π/2（A1-10.17.1 の Lean 版）。 -/
theorem tolmanEta_mem_rect {U V u v : ℝ} (_hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    0 ≤ tolmanEta u v ∧ tolmanEta u v ≤ (U + V) / Real.sqrt 2
      ∧ tolmanEta u v < Real.pi / 2 := by
  have hη : tolmanEta u v = (u + v) / Real.sqrt 2 := rfl
  have hle : tolmanEta u v ≤ (U + V) / Real.sqrt 2 := by
    rw [hη]
    exact (div_le_div_iff_of_pos_right sqrt_two_pos).mpr (by linarith [hu.2, hv.2])
  refine ⟨?_, hle, lt_of_le_of_lt hle (sum_div_sqrt_two_lt hsum)⟩
  rw [hη]
  exact div_nonneg (by linarith [hu.1, hv.1]) (Real.sqrt_nonneg 2)

/-- χ の範囲：0 < χ < π（A1-10.17.1 の Lean 版）。 -/
theorem tolmanChi_mem_rect {U V u v : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    0 < tolmanChi u v ∧ tolmanChi u v < Real.pi := by
  have hχ : tolmanChi u v = Real.pi / 2 + (v - u) / Real.sqrt 2 := rfl
  have habs := abs_lt.mp (lt_of_le_of_lt (abs_sub_div_sqrt_two_le hu hv)
    (max_div_sqrt_two_lt hU hV hsum))
  constructor <;> rw [hχ] <;> linarith [habs.1, habs.2, Real.pi_pos]

/-- s₀ > 0：矩形条件のもとで下界自体が正。 -/
theorem rectSinLower_pos {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2) :
    0 < rectSinLower U V := by
  have hlt := max_div_sqrt_two_lt hU hV hsum
  have hnonneg : 0 ≤ max U V / Real.sqrt 2 :=
    div_nonneg (le_trans hU (le_max_left U V)) (Real.sqrt_nonneg 2)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

/-- c₀ > 0：矩形条件のもとで下界自体が正。 -/
theorem rectCosLower_pos {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2) :
    0 < rectCosLower U V := by
  have hlt := sum_div_sqrt_two_lt hsum
  have hnonneg : 0 ≤ (U + V) / Real.sqrt 2 :=
    div_nonneg (add_nonneg hU hV) (Real.sqrt_nonneg 2)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

/-- sin χ の一様下界：s₀ ≤ sin χ（A1-10.17.2 の陽形・一般矩形版）。 -/
theorem rectSinLower_le_sin_chi {U V u v : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    rectSinLower U V ≤ Real.sin (tolmanChi u v) := by
  have hsin : Real.sin (tolmanChi u v)
      = Real.cos ((v - u) / Real.sqrt 2) := by
    have hχ : tolmanChi u v = (v - u) / Real.sqrt 2 + Real.pi / 2 := by
      unfold tolmanChi; ring
    rw [hχ, Real.sin_add_pi_div_two]
  have hlt := max_div_sqrt_two_lt hU hV hsum
  calc rectSinLower U V
      ≤ Real.cos |(v - u) / Real.sqrt 2| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) (abs_sub_div_sqrt_two_le hu hv)
    _ = Real.cos ((v - u) / Real.sqrt 2) := by rw [Real.cos_abs]
    _ = Real.sin (tolmanChi u v) := hsin.symm

/-- cos η の一様下界：c₀ ≤ cos η（A1-10.17.2 の陽形・一般矩形版）。 -/
theorem rectCosLower_le_cos_eta {U V u v : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    rectCosLower U V ≤ Real.cos (tolmanEta u v) := by
  have hη := tolmanEta_mem_rect hU hV hsum hu hv
  have hlt := sum_div_sqrt_two_lt hsum
  exact Real.cos_le_cos_of_nonneg_of_le_pi hη.1
    (by linarith [Real.pi_pos]) hη.2.1

/-- 矩形上では sin χ > 0 かつ cos η > 0（脱特異化恒等式の仮定が
    矩形全体で満たされる）。 -/
theorem rect_sin_chi_pos_cos_eta_pos {U V u v : ℝ} (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    0 < Real.sin (tolmanChi u v) ∧ 0 < Real.cos (tolmanEta u v) :=
  ⟨lt_of_lt_of_le (rectSinLower_pos hU hV hsum)
      (rectSinLower_le_sin_chi hU hV hsum hu hv),
   lt_of_lt_of_le (rectCosLower_pos hU hV hsum)
      (rectCosLower_le_cos_eta hU hV hsum hu hv)⟩

end RectangleGeometry

section GenericBound

/-- 脱特異化恒等式から sup bound への一般形（A1-10.18 の本体）：
    a·d = r、0 < d₀ ≤ d、|r| ≤ M なら |a| ≤ M/d₀。 -/
theorem abs_le_of_mul_eq {a d d₀ r M : ℝ} (hid : a * d = r)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hr : |r| ≤ M) :
    |a| ≤ M / d₀ := by
  rw [le_div_iff₀ hd₀]
  calc |a| * d₀ ≤ |a| * d :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg a)
    _ = |r| := by
        rw [← abs_of_nonneg (le_trans hd₀.le hd), ← abs_mul, hid]
    _ ≤ M := hr

private lemma abs_sin_le_one' (x : ℝ) : |Real.sin x| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩

private lemma abs_cos_le_one' (x : ℝ) : |Real.cos x| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [Real.one_le_sqrt]; norm_num

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

private lemma abs_sin_div_sqrt_two_le (x : ℝ) :
    |Real.sin x / Real.sqrt 2| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact div_le_one_of_le₀ (le_trans (abs_sin_le_one' x) one_le_sqrt_two)
    (by positivity)

private lemma abs_const_div_sqrt_two_le (c : ℝ) :
    |c / Real.sqrt 2| ≤ |c| := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact div_le_self (abs_nonneg c) one_le_sqrt_two

private lemma abs_sqrt_two_mul_sin_le (x : ℝ) :
    |Real.sqrt 2 * Real.sin x| ≤ 2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  nlinarith [abs_sin_le_one' x, sqrt_two_le_two, abs_nonneg (Real.sin x),
    Real.sqrt_nonneg 2]

end GenericBound

section CoefficientBounds

/- 31 係数すべての陽的 sup bound（A1-10.17＋A1-10.18）。
   各定理：矩形条件のもと |係数| ≤ M/(s₀・c₀ の冪)。 -/

theorem linW_cW_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linW_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)| ≤ 2 / (rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linW_cW_mul_sin_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hs0 2) ?_ ?_
  · exact pow_le_pow_left₀ hs0.le hs 2
  · rw [abs_le]; constructor <;> nlinarith [Real.cos_sq_le_one (tolmanChi u v), sq_nonneg (Real.cos (tolmanChi u v))]

theorem linOm_cW_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)| ≤ 4 / (rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cW_mul_sin_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hs0 2) ?_ ?_
  · exact pow_le_pow_left₀ hs0.le hs 2
  · rw [abs_mul]
    have h := abs_cos_le_one' (tolmanChi u v)
    norm_num
    nlinarith [h, abs_nonneg (Real.cos (tolmanChi u v))]

theorem linR_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linR_cOm (tolmanW u v) (tolmanR u v)| ≤ 1 / (rectCosLower U V ^ 3 * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linR_cOm_mul u v hpos.2.ne' hpos.1.ne') (mul_pos (pow_pos hc0 3) hs0) ?_ ?_
  · exact mul_le_mul (pow_le_pow_left₀ hc0.le hc 3) hs hs0.le (pow_nonneg (le_trans hc0.le hc) 3)
  · rw [abs_le]; constructor <;> nlinarith [Real.sin_sq_le_one (tolmanChi u v), Real.cos_sq_le_one (tolmanEta u v), sq_nonneg (Real.sin (tolmanChi u v)), sq_nonneg (Real.cos (tolmanEta u v))]

theorem linOm_cruv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cruv (tolmanOm u v) (tolmanR u v)| ≤ 2 / (rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cruv_mul_sin u v hpos.2.ne' hpos.1.ne') (hs0) ?_ ?_
  · exact hs
  · rw [abs_mul]
    have h := abs_cos_le_one' (tolmanEta u v)
    norm_num
    nlinarith [h, abs_nonneg (Real.cos (tolmanEta u v))]

theorem linCu_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCu_cOm (tolmanO u v) (tolmanRu u) (tolmanOm u v)| ≤ 1 / (rectCosLower U V ^ 3) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCu_cOm_mul_cos_cube u v hpos.2.ne') (pow_pos hc0 3) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 3
  · rw [abs_mul]
    nlinarith [abs_sin_le_one' (tolmanEta u v), abs_sin_le_one' (Real.sqrt 2 * u), abs_nonneg (Real.sin (tolmanEta u v)), abs_nonneg (Real.sin (Real.sqrt 2 * u))]

theorem linOmP_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOmP_cOm (linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)) (linOm_cruv (tolmanOm u v) (tolmanR u v)) (linR_cOm (tolmanW u v) (tolmanR u v))| ≤ 5 / (rectCosLower U V ^ 2 * rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOmP_cOm_mul u v hpos.2.ne' hpos.1.ne') (mul_pos (pow_pos hc0 2) (pow_pos hs0 2)) ?_ ?_
  · exact mul_le_mul (pow_le_pow_left₀ hc0.le hc 2) (pow_le_pow_left₀ hs0.le hs 2) (pow_nonneg hs0.le 2) (pow_nonneg (le_trans hc0.le hc) 2)
  · rw [abs_le]; constructor <;> nlinarith [Real.sin_sq_le_one (tolmanEta u v), Real.sin_sq_le_one (tolmanChi u v), Real.cos_sq_le_one (tolmanEta u v), sq_nonneg (Real.sin (tolmanEta u v)), sq_nonneg (Real.sin (tolmanChi u v)), sq_nonneg (Real.cos (tolmanEta u v))]

theorem linOmP_cru_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOmP_cru (linOm_cruv (tolmanOm u v) (tolmanR u v)) (linR_cru (tolmanRv v) (tolmanR u v))| ≤ 2 / (rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOmP_cru_mul_sin_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hs0 2) ?_ ?_
  · exact pow_le_pow_left₀ hs0.le hs 2
  · rw [neg_mul, abs_neg]; exact abs_sqrt_two_mul_sin_le (Real.sqrt 2 * v)

theorem linTau_u_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linTau_u (tolmanRv v) (tolmanR u v)| ≤ 1 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linTau_u_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * v)

theorem linOmP_cW_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOmP_cW (linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)) (linOm_cruv (tolmanOm u v) (tolmanR u v)) (linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))| ≤ 8 / (rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOmP_cW_mul_sin_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hs0 2) ?_ ?_
  · exact pow_le_pow_left₀ hs0.le hs 2
  · rw [abs_mul]
    have h := abs_cos_le_one' (tolmanChi u v)
    norm_num
    nlinarith [h, abs_nonneg (Real.cos (tolmanChi u v))]

theorem linOmP_crv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOmP_crv (linOm_cruv (tolmanOm u v) (tolmanR u v)) (linR_crv (tolmanRu u) (tolmanR u v))| ≤ 2 / (rectSinLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOmP_crv_mul_sin_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hs0 2) ?_ ?_
  · exact pow_le_pow_left₀ hs0.le hs 2
  · have h := abs_sin_div_sqrt_two_le (Real.sqrt 2 * u)
    have heq : (-2 * Real.sin (Real.sqrt 2 * u)) / Real.sqrt 2
        = -(2 * (Real.sin (Real.sqrt 2 * u) / Real.sqrt 2)) := by ring
    rw [heq, abs_neg, abs_mul]
    norm_num
    nlinarith [h, abs_nonneg (Real.sin (Real.sqrt 2 * u) / Real.sqrt 2)]

theorem linR_cW_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)| ≤ 2 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linR_cW_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · rw [abs_mul]
    have h := abs_cos_le_one' (tolmanChi u v)
    norm_num
    nlinarith [h, abs_nonneg (Real.cos (tolmanChi u v))]

theorem linW_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linW_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v)| ≤ 1 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linW_cr_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · rw [abs_neg]; exact abs_cos_le_one' (tolmanChi u v)

theorem linR_cru_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linR_cru (tolmanRv v) (tolmanR u v)| ≤ 1 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linR_cru_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * v)

theorem linR_crv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linR_crv (tolmanRu u) (tolmanR u v)| ≤ 1 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linR_crv_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * u)

theorem linOm_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)| ≤ 4 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cr_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · norm_num

theorem linTau_v_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linTau_v (tolmanRu u) (tolmanR u v)| ≤ 1 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linTau_v_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * u)

theorem linCv_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCv_cOm (tolmanO u v) (tolmanRv v) (tolmanOm u v)| ≤ 1 / (rectCosLower U V ^ 3) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCv_cOm_mul_cos_cube u v hpos.2.ne') (pow_pos hc0 3) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 3
  · rw [abs_mul]
    nlinarith [abs_sin_le_one' (tolmanEta u v), abs_sin_le_one' (Real.sqrt 2 * v), abs_nonneg (Real.sin (tolmanEta u v)), abs_nonneg (Real.sin (Real.sqrt 2 * v))]

theorem linW_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linW_cOm (tolmanW u v) (tolmanR u v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linW_cOm_mul_cos_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · rw [abs_div]
    have h := abs_cos_le_one' (tolmanChi u v)
    norm_num
    linarith [h, abs_nonneg (Real.cos (tolmanChi u v))]

theorem linR_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u) (tolmanRv v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linR_cr_mul_cos_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · norm_num

theorem linOm_cOm_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)| ≤ 4 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cOm_mul_cos_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · rw [abs_le]; constructor <;> nlinarith [Real.sin_sq_le_one (tolmanEta u v), sq_nonneg (Real.sin (tolmanEta u v))]

theorem linCu_cOmu_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCu_cOmu (tolmanRu u) (tolmanOm u v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCu_cOmu_mul_cos_sq u v hpos.2.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * u)

theorem linCu_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCu_cr (tolmanWu u v) (tolmanR u v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCu_cr_mul_cos_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · norm_num

theorem linCv_cOmv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCv_cOmv (tolmanRv v) (tolmanOm u v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCv_cOmv_mul_cos_sq u v hpos.2.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · exact abs_sin_div_sqrt_two_le (Real.sqrt 2 * v)

theorem linCv_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCv_cr (tolmanWv u v) (tolmanR u v)| ≤ 1 / (rectCosLower U V ^ 2) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCv_cr_mul_cos_sq u v hpos.2.ne' hpos.1.ne') (pow_pos hc0 2) ?_ ?_
  · exact pow_le_pow_left₀ hc0.le hc 2
  · norm_num

theorem linOm_cOu_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cOu (tolmanO u v) (tolmanOm u v)| ≤ 2 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cOu_mul_cos u v hpos.2.ne') (hc0) ?_ ?_
  · exact hc
  · rw [neg_mul, abs_neg]; exact abs_sqrt_two_mul_sin_le (tolmanEta u v)

theorem linOm_cOv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOm_cOv (tolmanO u v) (tolmanOm u v)| ≤ 2 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOm_cOv_mul_cos u v hpos.2.ne') (hc0) ?_ ?_
  · exact hc
  · rw [neg_mul, abs_neg]; exact abs_sqrt_two_mul_sin_le (tolmanEta u v)

theorem linOmP_cr_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linOmP_cr (linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)) (linOm_cruv (tolmanOm u v) (tolmanR u v)) (linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u) (tolmanRv v))| ≤ 6 / (rectCosLower U V * rectSinLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linOmP_cr_mul u v hpos.2.ne' hpos.1.ne') (mul_pos hc0 hs0) ?_ ?_
  · exact mul_le_mul hc hs hs0.le (le_trans hc0.le hc)
  · norm_num

theorem linCu_cru_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCu_cru (tolmanO u v) (tolmanOm u v)| ≤ 2 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCu_cru_mul_cos u v hpos.2.ne') (hc0) ?_ ?_
  · exact hc
  · exact abs_sqrt_two_mul_sin_le (tolmanEta u v)

theorem linCu_cWu_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCu_cWu (tolmanWu u v) (tolmanR u v)| ≤ 4 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCu_cWu_mul_cos u v hpos.2.ne' hpos.1.ne') (hc0) ?_ ?_
  · exact hc
  · calc |4 / Real.sqrt 2| ≤ |(4:ℝ)| := abs_const_div_sqrt_two_le 4
      _ = 4 := by norm_num

theorem linCv_crv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCv_crv (tolmanO u v) (tolmanOm u v)| ≤ 2 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCv_crv_mul_cos u v hpos.2.ne') (hc0) ?_ ?_
  · exact hc
  · exact abs_sqrt_two_mul_sin_le (tolmanEta u v)

theorem linCv_cWv_abs_le_rect (U V u v : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hsum : U + V < Real.pi / Real.sqrt 2)
    (hu : u ∈ Set.Icc 0 U) (hv : v ∈ Set.Icc 0 V) :
    |linCv_cWv (tolmanWv u v) (tolmanR u v)| ≤ 4 / (rectCosLower U V) := by
  have hpos := rect_sin_chi_pos_cos_eta_pos hU hV hsum hu hv
  have hs0 := rectSinLower_pos hU hV hsum
  have hc0 := rectCosLower_pos hU hV hsum
  have hs := rectSinLower_le_sin_chi hU hV hsum hu hv
  have hc := rectCosLower_le_cos_eta hU hV hsum hu hv
  apply abs_le_of_mul_eq (linCv_cWv_mul_cos u v hpos.2.ne' hpos.1.ne') (hc0) ?_ ?_
  · exact hc
  · have h := abs_const_div_sqrt_two_le (4:ℝ)
    rw [neg_div, abs_neg]; norm_num at h ⊢; exact h

end CoefficientBounds

end CFT.WedgeLinear
