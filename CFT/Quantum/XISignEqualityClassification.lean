/-
  高階補正の符号の分類、帽子の膨張の符号の分類、Higgs で支えた
  首のポテンシャルと二次形式の等号条件

  * F⁴ 補正を受けた極限の条件 p² = r² + 5k/r⁴ のもとで、極限の
    質量 M = r + 2k/r⁵ について p² − M² = k(r⁶ − 4k)/r¹⁰ が
    成り立つ。M > 0 の範囲では、M < p、M = p、p < M はそれぞれ
    k(r⁶ − 4k) の正、零、負と同値であり、等号は k = 0 または
    r⁶ = 4k のときに限る。首の半径については r < p、r = p、
    p < r がそれぞれ k > 0、k = 0、k < 0 と同値である。補正の
    符号が逆（k < 0）なら首は太くなり、M > 0 なら p < M で
    穏やかな弱重力の条件は破れる。
  * 帽子の膨張に比例する量 θ₊ = cot χ − tan η、θ₋ = −cot χ − tan η
    （0 < χ < π/2、0 < η < π/2）について、θ₊ > 0、θ₊ = 0、
    θ₊ < 0 はそれぞれ χ + η < π/2、χ + η = π/2、χ + η > π/2 と
    同値であり、θ₋ は常時負である。固定した χ に対して周辺的に
    捕捉される時刻は η = π/2 − χ の一度だけであり、崩壊
    η = π/2 の前にある。
  * 首のポテンシャル U(W) の二次係数を
    κ = v²/r² − 1/(g²r⁴) とすると、κ ≥ 0（(gv)²r² ≥ 1 と同値）
    なら W = 0 が唯一の大域最小点であり、κ < 0 なら大域最小は
    W² = −κg²r⁴ で達成され、最小値は U(0) − κ²g²r⁴/2 である。
  * 安定の条件の境界 (gv)²ℓ² = 3/4 では、W の二次形式が消える
    のは試験関数が区間上で恒等的に零のときに限る。
-/
import CFT.Quantum.XI3MarginalTrappedAssembly

open Real Set intervalIntegral MeasureTheory Topology

namespace CFT.XISignEquality

/-! ### XI.2 高階補正の符号と穏やかな WGC：完全な分類 -/

/-- 種類：組立て定理（極限の質量と磁荷の大小の完全な分類）。
    強さ：極限の条件 p² = r² + 5k/r⁴ のもとでの代数的な主張。
    F⁴ 補正の係数から k の符号を読む同定、計量関数の形そのもの、
    Wald のエントロピーの補正は入力とする。
    仮定：r > 0、p > 0、p² = r² + 5k/r⁴。
    結論：p² − M² = k(r⁶ − 4k)/r¹⁰（M = r + 2k/r⁵）であり、
    M > 0 なら M < p、M = p、p < M は k(r⁶ − 4k) の正、零、負と
    それぞれ同値で、等号は k = 0 または r⁶ = 4k のときに限る。
    k < 0 なら p < r であり、k = 0 なら M = p = r である。 -/
theorem xi2_extremal_mass_sign_classification (p k r : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 = k * (r ^ 6 - 4 * k) / r ^ 10 ∧
    (0 < r + 2 * k / r ^ 5 →
      ((r + 2 * k / r ^ 5 < p ↔ 0 < k * (r ^ 6 - 4 * k)) ∧
       (r + 2 * k / r ^ 5 = p ↔ k = 0 ∨ r ^ 6 = 4 * k) ∧
       (p < r + 2 * k / r ^ 5 ↔ k * (r ^ 6 - 4 * k) < 0))) ∧
    (k < 0 → p < r) ∧
    (k = 0 → r + 2 * k / r ^ 5 = p ∧ p = r) := by
  have hId : p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 = k * (r ^ 6 - 4 * k) / r ^ 10 := by
    rw [hcrit]
    field_simp [hr.ne']
    ring
  have hden : (0 : ℝ) < r ^ 10 := pow_pos hr 10
  refine ⟨hId, fun hM => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro h
      have hpos : 0 < p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 := by
        have := mul_pos (sub_pos.mpr h)
          (show (0 : ℝ) < p + (r + 2 * k / r ^ 5) by linarith)
        nlinarith
      rw [hId] at hpos
      exact (div_pos_iff_of_pos_right hden).mp hpos
    · intro h
      have hpos : 0 < p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 := by
        rw [hId]
        exact div_pos h hden
      by_contra hcon
      push_neg at hcon
      have := mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ (r + 2 * k / r ^ 5) + p by linarith)
      nlinarith
  · constructor
    · intro h
      have hzero : k * (r ^ 6 - 4 * k) / r ^ 10 = 0 := by
        rw [← hId, h]
        ring
      have hnum : k * (r ^ 6 - 4 * k) = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right hden.ne'
      rcases mul_eq_zero.mp hnum with hk | hk
      · exact Or.inl hk
      · exact Or.inr (by linarith [sub_eq_zero.mp hk])
    · intro h
      have hzero : p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 = 0 := by
        rw [hId]
        rcases h with hk | hk
        · rw [hk]
          simp
        · have : r ^ 6 - 4 * k = 0 := by linarith
          rw [this]
          simp
      have hfact : (p - (r + 2 * k / r ^ 5)) * (p + (r + 2 * k / r ^ 5)) = 0 := by
        nlinarith [hzero]
      rcases mul_eq_zero.mp hfact with h1 | h1
      · linarith [sub_eq_zero.mp h1]
      · linarith
  · constructor
    · intro h
      have hneg : p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 < 0 := by
        have := mul_pos (sub_pos.mpr h)
          (show (0 : ℝ) < (r + 2 * k / r ^ 5) + p by linarith)
        nlinarith
      rw [hId] at hneg
      by_contra hcon
      push_neg at hcon
      have := div_nonneg hcon hden.le
      linarith
    · intro h
      have hneg : p ^ 2 - (r + 2 * k / r ^ 5) ^ 2 < 0 := by
        rw [hId]
        exact div_neg_of_neg_of_pos h hden
      by_contra hcon
      push_neg at hcon
      have := mul_nonneg (sub_nonneg.mpr hcon)
        (show (0 : ℝ) ≤ p + (r + 2 * k / r ^ 5) by linarith)
      nlinarith
  · intro hk
    have hsq : p ^ 2 < r ^ 2 := by
      rw [hcrit]
      have : 5 * k / r ^ 4 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (pow_pos hr 4)
      linarith
    by_contra hcon
    push_neg at hcon
    have := mul_nonneg (sub_nonneg.mpr hcon) (show (0 : ℝ) ≤ p + r by linarith)
    nlinarith
  · intro hk
    rw [hk] at hcrit ⊢
    simp only [mul_zero, zero_div, add_zero] at hcrit ⊢
    have hfact : (p - r) * (p + r) = 0 := by
      nlinarith [hcrit]
    have hpr : p = r := by
      rcases mul_eq_zero.mp hfact with h1 | h1
      · exact sub_eq_zero.mp h1
      · linarith
    exact ⟨by rw [hpr], hpr⟩

/-- 種類：組立て定理（首の半径と磁荷の大小の完全な分類）。
    強さ：極限の条件 p² = r² + 5k/r⁴ のもとでの代数的な主張。
    F⁴ 補正の係数から k の符号を読む同定は入力とする。
    仮定：r > 0、p > 0、p² = r² + 5k/r⁴。
    結論：r < p、r = p、p < r はそれぞれ k > 0、k = 0、k < 0 と
    同値である。 -/
theorem xi2_neck_radius_sign_classification (p k r : ℝ)
    (hr : 0 < r) (hp : 0 < p) (hcrit : p ^ 2 = r ^ 2 + 5 * k / r ^ 4) :
    (r < p ↔ 0 < k) ∧ (r = p ↔ k = 0) ∧ (p < r ↔ k < 0) := by
  obtain ⟨-, -, hkneg, hkzero⟩ :=
    xi2_extremal_mass_sign_classification p k r hr hp hcrit
  refine ⟨⟨fun h => ?_, fun hk => CFT.FixDyn.neck_shrinks p k r hr hp hk hcrit⟩,
    ⟨fun h => ?_, fun hk => (hkzero hk).2.symm⟩,
    ⟨fun h => ?_, hkneg⟩⟩
  · by_contra hcon
    push_neg at hcon
    rcases lt_or_eq_of_le hcon with hk | hk
    · have := hkneg hk
      linarith
    · have := (hkzero hk).2
      linarith
  · by_contra hcon
    rcases lt_or_gt_of_ne hcon with hk | hk
    · have := hkneg hk
      linarith
    · have := CFT.FixDyn.neck_shrinks p k r hr hp hk hcrit
      linarith
  · by_contra hcon
    push_neg at hcon
    rcases eq_or_lt_of_le hcon with hk | hk
    · have := (hkzero hk.symm).2
      linarith
    · have := CFT.FixDyn.neck_shrinks p k r hr hp hk hcrit
      linarith

/-! ### XI.3 宇宙検閲：膨張の符号の完全な分類 -/

/-- 種類：組立て定理（帽子の膨張の符号の三分類）。
    強さ：θ₊ = cot χ − tan η、θ₋ = −cot χ − tan η という形で
    与えた量に対する主張。θ± を計量のヌル膨張として導く段、
    首の球での θ± = 0 の同定、厳密に捕捉された球が幾何学的な
    領域に現れるかは入力とする。
    仮定：0 < χ < π/2、0 < η < π/2。
    結論：θ₊ > 0、θ₊ = 0、θ₊ < 0 はそれぞれ χ + η < π/2、
    χ + η = π/2、χ + η > π/2 と同値であり、θ₋ < 0 である。 -/
theorem xi3_expansion_sign_trichotomy (χ η : ℝ)
    (hχ : 0 < χ) (hχ2 : χ < π / 2) (hη : 0 < η) (hη2 : η < π / 2) :
    (0 < cos χ / sin χ - sin η / cos η ↔ χ + η < π / 2) ∧
    (cos χ / sin χ - sin η / cos η = 0 ↔ χ + η = π / 2) ∧
    (cos χ / sin χ - sin η / cos η < 0 ↔ π / 2 < χ + η) ∧
    -(cos χ / sin χ) - sin η / cos η < 0 := by
  have hsχ : 0 < sin χ := sin_pos_of_pos_of_lt_pi hχ (by linarith [pi_pos])
  have hcχ : 0 < cos χ := cos_pos_of_mem_Ioo ⟨by linarith, hχ2⟩
  have hsη : 0 < sin η := sin_pos_of_pos_of_lt_pi hη (by linarith [pi_pos])
  have hcη : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, hη2⟩
  have hθ : cos χ / sin χ - sin η / cos η
      = cos (χ + η) / (sin χ * cos η) :=
    (CFT.Second.expansion_cap 1 χ η one_ne_zero hsχ.ne' hcη.ne').2
  have hden : (0 : ℝ) < sin χ * cos η := mul_pos hsχ hcη
  have hcospos : 0 < cos (χ + η) ↔ χ + η < π / 2 := by
    constructor
    · intro hc
      by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le hcon with h | h
      · rw [← h, cos_pi_div_two] at hc
        exact lt_irrefl 0 hc
      · have := cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos])
        linarith
    · intro h
      exact cos_pos_of_mem_Ioo ⟨by linarith, h⟩
  have hcosneg : cos (χ + η) < 0 ↔ π / 2 < χ + η := by
    constructor
    · intro hc
      by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le hcon with h | h
      · rw [h, cos_pi_div_two] at hc
        exact lt_irrefl 0 hc
      · have := cos_pos_of_mem_Ioo (show χ + η ∈ Ioo (-(π / 2)) (π / 2)
          from ⟨by linarith, h⟩)
        linarith
    · intro h
      exact cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos])
  have hcoseq : cos (χ + η) = 0 ↔ χ + η = π / 2 := by
    constructor
    · intro hc
      by_contra hcon
      rcases lt_or_gt_of_ne hcon with h | h
      · have := hcospos.mpr h
        linarith
      · have := hcosneg.mpr h
        linarith
    · intro h
      rw [h, cos_pi_div_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hθ, div_pos_iff_of_pos_right hden]
    exact hcospos
  · rw [hθ, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact hcoseq.mp h
      · exact absurd h hden.ne'
    · intro h
      exact Or.inl (hcoseq.mpr h)
  · rw [hθ]
    constructor
    · intro h
      exact hcosneg.mp (by
        by_contra hcon
        push_neg at hcon
        have := div_nonneg hcon hden.le
        linarith)
    · intro h
      exact div_neg_of_neg_of_pos (hcosneg.mpr h) hden
  · have h1 : 0 < cos χ / sin χ := div_pos hcχ hsχ
    have h2 : 0 < sin η / cos η := div_pos hsη hcη
    linarith

/-- 種類：組立て定理（周辺的に捕捉される時刻の一意性と崩壊前であること）。
    強さ：θ₊ = cot χ − tan η という形で与えた量に対する主張。
    θ₊ を計量のヌル膨張として導く段は入力とする。
    仮定：0 < χ < π/2。
    結論：0 < η < π/2 の各時刻で、θ₊ > 0、θ₊ = 0、θ₊ < 0 は
    それぞれ η < π/2 − χ、η = π/2 − χ、η > π/2 − χ と同値で
    あり、周辺的に捕捉される時刻 π/2 − χ は 0 と π/2 の間に
    あって崩壊 η = π/2 の前にある。 -/
theorem xi3_marginal_time_unique_before_collapse (χ : ℝ)
    (hχ : 0 < χ) (hχ2 : χ < π / 2) :
    (∀ η : ℝ, 0 < η → η < π / 2 →
      (0 < cos χ / sin χ - sin η / cos η ↔ η < π / 2 - χ) ∧
      (cos χ / sin χ - sin η / cos η = 0 ↔ η = π / 2 - χ) ∧
      (cos χ / sin χ - sin η / cos η < 0 ↔ π / 2 - χ < η)) ∧
    0 < π / 2 - χ ∧ π / 2 - χ < π / 2 := by
  refine ⟨fun η hη hη2 => ?_, by linarith, by linarith⟩
  obtain ⟨hpos, heq, hneg, -⟩ :=
    xi3_expansion_sign_trichotomy χ η hχ hχ2 hη hη2
  refine ⟨⟨fun h => by linarith [hpos.mp h], fun h => hpos.mpr (by linarith)⟩,
    ⟨fun h => by linarith [heq.mp h], fun h => heq.mpr (by linarith)⟩,
    ⟨fun h => by linarith [hneg.mp h], fun h => hneg.mpr (by linarith)⟩⟩

/-! ### XI.4 首を Higgs 場で支える：最小点の分類と等号条件 -/

/-- 種類：組立て定理（首のポテンシャルの大域最小点の分類）。
    強さ：縮約したポテンシャル U(W) に対する主張。ansatz の
    縮約の無矛盾性と、二次形式の非負性から成長モードの不存在への
    min–max の段は入力とする。
    仮定：g ≠ 0、r ≠ 0。
    結論：二次係数 κ = v²/r² − 1/(g²r⁴) の符号は (gv)²r² と 1 の
    大小と対応する。κ ≥ 0 なら W = 0 が唯一の大域最小点であり、
    κ < 0 ならすべての W で U(W) ≥ U(0) − κ²g²r⁴/2 で、等号は
    W² = −κg²r⁴ のときに限る。 -/
theorem xi4_potential_minimum_classification (g lam v r : ℝ)
    (hg : g ≠ 0) (hr : r ≠ 0) :
    ((0 ≤ v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4) ↔ 1 ≤ (g * v) ^ 2 * r ^ 2) ∧
     (v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4) < 0 ↔ (g * v) ^ 2 * r ^ 2 < 1)) ∧
    (0 ≤ v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4) →
      ∀ W : ℝ, CFT.HiggsNeck.U g lam v 0 v r ≤ CFT.HiggsNeck.U g lam v W v r ∧
        (CFT.HiggsNeck.U g lam v W v r = CFT.HiggsNeck.U g lam v 0 v r → W = 0)) ∧
    (v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4) < 0 →
      (∀ W : ℝ, CFT.HiggsNeck.U g lam v 0 v r
          - (v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4)) ^ 2 * g ^ 2 * r ^ 4 / 2
          ≤ CFT.HiggsNeck.U g lam v W v r) ∧
      ∀ W : ℝ, CFT.HiggsNeck.U g lam v W v r
          = CFT.HiggsNeck.U g lam v 0 v r
            - (v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4)) ^ 2 * g ^ 2 * r ^ 4 / 2 ↔
        W ^ 2 = -(v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4)) * g ^ 2 * r ^ 4) := by
  set κ := v ^ 2 / r ^ 2 - 1 / (g ^ 2 * r ^ 4) with hκdef
  have hden : (0 : ℝ) < g ^ 2 * r ^ 4 := by positivity
  have hκ : κ = ((g * v) ^ 2 * r ^ 2 - 1) / (g ^ 2 * r ^ 4) := by
    rw [hκdef]
    field_simp [hg, hr]
    ring
  have hfact : ∀ W : ℝ, CFT.HiggsNeck.U g lam v W v r
        - CFT.HiggsNeck.U g lam v 0 v r
      = (W ^ 2 + κ * g ^ 2 * r ^ 4) ^ 2 / (2 * g ^ 2 * r ^ 4)
        - κ ^ 2 * g ^ 2 * r ^ 4 / 2 := by
    intro W
    rw [CFT.HiggsNeck.quad_expansion, hκdef]
    field_simp [hg, hr]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hκ]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have := div_neg_of_neg_of_pos (show (g * v) ^ 2 * r ^ 2 - 1 < 0 by linarith)
        hden
      linarith
    · intro h
      exact div_nonneg (by linarith) hden.le
  · rw [hκ]
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have := div_nonneg (show (0 : ℝ) ≤ (g * v) ^ 2 * r ^ 2 - 1 by linarith)
        hden.le
      linarith
    · intro h
      exact div_neg_of_neg_of_pos (by linarith) hden
  · intro hκnn W
    have hdiff : CFT.HiggsNeck.U g lam v W v r - CFT.HiggsNeck.U g lam v 0 v r
        = κ * W ^ 2 + 1 / (2 * g ^ 2 * r ^ 4) * W ^ 4 := by
      rw [hκdef]
      exact CFT.HiggsNeck.quad_expansion g lam v W r
    have hc : (0 : ℝ) < 1 / (2 * g ^ 2 * r ^ 4) := by positivity
    have h1 : 0 ≤ κ * W ^ 2 := mul_nonneg hκnn (sq_nonneg W)
    have h2 : 0 ≤ 1 / (2 * g ^ 2 * r ^ 4) * W ^ 4 :=
      mul_nonneg hc.le (by positivity)
    constructor
    · have hsum := add_nonneg h1 h2
      linarith [hdiff, hsum]
    · intro heq
      have hsum : κ * W ^ 2 + 1 / (2 * g ^ 2 * r ^ 4) * W ^ 4 = 0 := by
        rw [← hdiff, heq]
        ring
      have hW4 : 1 / (2 * g ^ 2 * r ^ 4) * W ^ 4 = 0 :=
        (add_eq_zero_iff_of_nonneg h1 h2).mp hsum |>.2
      rcases mul_eq_zero.mp hW4 with h | h
      · exact absurd h hc.ne'
      · exact pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0) |>.mp h
  · intro _hk
    constructor
    · intro W
      have hsq : 0 ≤ (W ^ 2 + κ * g ^ 2 * r ^ 4) ^ 2 / (2 * g ^ 2 * r ^ 4) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have := hfact W
      linarith
    · intro W
      constructor
      · intro heq
        have hsq : (W ^ 2 + κ * g ^ 2 * r ^ 4) ^ 2 / (2 * g ^ 2 * r ^ 4) = 0 := by
          have := hfact W
          linarith
        have hnum : (W ^ 2 + κ * g ^ 2 * r ^ 4) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hsq).resolve_right (by positivity)
        have hzero : W ^ 2 + κ * g ^ 2 * r ^ 4 = 0 :=
          pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hnum
        linarith
      · intro hW
        have hsq : (W ^ 2 + κ * g ^ 2 * r ^ 4) ^ 2 / (2 * g ^ 2 * r ^ 4) = 0 := by
          have : W ^ 2 + κ * g ^ 2 * r ^ 4 = 0 := by linarith
          rw [this]
          simp
        have := hfact W
        linarith

/-- 種類：組立て定理（安定の条件の境界での二次形式の等号条件）。
    強さ：境界 (gv)²ℓ² = 3/4 での W の二次形式に対する主張。
    ansatz の縮約の無矛盾性と、二次形式の非負性から成長モードの
    不存在への min–max の段は入力とする。
    仮定：(gv)²ℓ² = 3/4、0 < a < b < π、試験関数は区間の両端で
    消える滑らかな関数。
    結論：二次形式が消えるのは、試験関数が区間 [a, b] 上で
    恒等的に零のときに限る。 -/
theorem xi4_bf_bound_equality_minimizer (g v l a b : ℝ)
    (hbound : (g * v) ^ 2 * l ^ 2 = 3 / 4)
    (hab : a < b) (ha : 0 < a) (hb : b < π)
    (h hd : ℝ → ℝ)
    (hh : ∀ u, HasDerivAt h (hd u) u) (hcd : Continuous hd) (hc : Continuous h)
    (ha0 : h a = 0) (hb0 : h b = 0) :
    (∫ u in a..b, ((1 / 2 * cos u * h u / Real.sqrt (sin u)
        + Real.sqrt (sin u) * hd u) ^ 2
      + (-1 + (g * v) ^ 2 * l ^ 2) * (Real.sqrt (sin u) * h u) ^ 2
        / sin u ^ 2) = 0 ↔
    ∀ u ∈ Icc a b, h u = 0) := by
  have hμ : -1 + (g * v) ^ 2 * l ^ 2 = -1 / 4 := by linarith
  have hQ : (∫ u in a..b, ((1 / 2 * cos u * h u / Real.sqrt (sin u)
        + Real.sqrt (sin u) * hd u) ^ 2
      + (-1 + (g * v) ^ 2 * l ^ 2) * (Real.sqrt (sin u) * h u) ^ 2
        / sin u ^ 2))
      = ∫ u in a..b, sin u * (hd u ^ 2 + 1 / 4 * h u ^ 2) := by
    calc (∫ u in a..b, ((1 / 2 * cos u * h u / Real.sqrt (sin u)
            + Real.sqrt (sin u) * hd u) ^ 2
          + (-1 + (g * v) ^ 2 * l ^ 2) * (Real.sqrt (sin u) * h u) ^ 2
            / sin u ^ 2))
        = ∫ u in a..b, ((1 / 2 * cos u * h u / Real.sqrt (sin u)
            + Real.sqrt (sin u) * hd u) ^ 2
          - 1 / 4 * (Real.sqrt (sin u) * h u) ^ 2 / sin u ^ 2) :=
          integral_congr (fun u _ => by rw [hμ]; ring)
      _ = ∫ u in a..b, sin u * (hd u ^ 2 + 1 / 4 * h u ^ 2) :=
          CFT.HiggsNeck.hardy_neck a b h hd hab.le ha hb hh hcd hc ha0 hb0
  have hFcont : Continuous fun u => sin u * (hd u ^ 2 + 1 / 4 * h u ^ 2) := by
    fun_prop
  have hsin : ∀ u ∈ Ioc a b, 0 < sin u := fun u hu =>
    sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
  rw [hQ]
  constructor
  · intro hzero u hu
    by_cases hua : u = a
    · rw [hua]
      exact ha0
    · have huIoc : u ∈ Ioc a b :=
        ⟨lt_of_le_of_ne hu.1 (Ne.symm hua), hu.2⟩
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
          fun u => sin u * (hd u ^ 2 + 1 / 4 * h u ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact mul_nonneg (hsin x hx).le (by positivity)
      have hae : (fun u => sin u * (hd u ^ 2 + 1 / 4 * h u ^ 2))
          =ᵐ[volume.restrict (Ioc a b)] 0 :=
        (integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hnn
          (hFcont.intervalIntegrable a b)).mp hzero
      have heq := (MeasureTheory.Measure.eqOn_Ioc_of_ae_eq volume hae
        hFcont.continuousOn continuousOn_const) huIoc
      simp only [Pi.zero_apply] at heq
      have hsum : hd u ^ 2 + 1 / 4 * h u ^ 2 = 0 :=
        (mul_eq_zero.mp heq).resolve_left (hsin u huIoc).ne'
      have h2 : 1 / 4 * h u ^ 2 = 0 :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg (hd u))
          (by positivity)).mp hsum |>.2
      have : h u ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h1 | h1
        · norm_num at h1
        · exact h1
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp this
  · intro hh0
    have hderiv0 : ∀ u ∈ Ioo a b, hd u = 0 := by
      intro u hu
      have hev : h =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
        exact hh0 x ⟨hx.1.le, hx.2.le⟩
      have h0 : HasDerivAt h 0 u :=
        (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
      exact (hh u).unique h0
    apply integral_zero_ae
    rw [ae_iff]
    refine measure_mono_null (t := {a, b}) ?_ ?_
    · intro x hx
      simp only [mem_setOf_eq, Classical.not_imp] at hx
      by_cases hxa : x = a
      · rw [hxa]
        exact Or.inl rfl
      · by_cases hxb : x = b
        · rw [hxb]
          exact Or.inr rfl
        · exfalso
          apply hx.2
          have hxIoc : x ∈ Ioc a b := by
            have := hx.1
            rwa [uIoc_of_le hab.le] at this
          have hxIoo : x ∈ Ioo a b :=
            ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxb⟩
          rw [hh0 x ⟨hxIoo.1.le, hxIoo.2.le⟩, hderiv0 x hxIoo]
          ring
    · rw [Set.insert_eq]
      exact measure_union_null (measure_singleton a) (measure_singleton b)
end CFT.XISignEquality
