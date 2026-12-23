/-
  各点の水準から積分・開集合の水準への持上げ

  * Jüttner 分布の非相対論極限:p² = mq² の尺度で重み
    e^{−β(√(m² + mq²) − m)} は各点で Maxwell 型 e^{−βq²/2} に収束し、
    m ≥ 1 では m によらない優関数 e^{−β(√(1 + q²) − 1)} に抑えられる。
    β > 0 では優関数が可積分であることまで示し、優収束定理により
    q についての積分も m → ∞ で Maxwell 型の積分に収束する。
    規格化された分布としての収束(不変測度 d³p/E、規格化の
    Bessel 関数、三次元の積分)は入力の側に残る。
  * 帽子と首の倍率の足し算 Ω = A cos η + B/sin u(AB ≠ 0)の否定:
    S = sin u を止めた cos η の相異なる 4 点での点ごとの否定を、
    (η, u) の開集合の上での主張に持ち上げる。開集合の中で
    sin η ≠ 0、sin u ≠ 0、cos u ≠ 0 となる点があれば、u を止めた
    η の区間の中に、sin η ≠ 0 で cos η の値が相異なる 4 点が取れる。
    kl 成分の式、D = (1 − W²)² の微分の式、N₊ − N₋ から出る関係が
    開集合の各点で成り立つことは仮定として置く。これらの関係式が
    EYM の場の方程式から出ることと、ヌルエネルギー条件の破れは
    入力の側に残る。
-/
import CFT.Quantum.NeckDensityPhaseDegreeAssembly
import CFT.Spherical.SemiclassicalThroatAssembly
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace CFT.LiftingSteps

open Real Filter Topology MeasureTheory

/-! ### Jüttner 分布:優関数の可積分性と積分の極限 -/

/-- 種類:補題(優関数の可積分性)。
    強さ:β > 0 で e^{−β(√(1 + q²) − 1)} が q について可積分である
    ことを、(1 + q²)⁻¹ との比較で示す。
    仮定:β > 0。
    結論:優関数は可積分 -/
theorem juttner_bound_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable (fun q : ℝ => Real.exp (-β * (Real.sqrt (1 + q ^ 2) - 1)))
      volume := by
  set c : ℝ := min 1 (β / 2) with hc_def
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcβ : c ≤ β / 2 := min_le_right _ _
  have hbound : ∀ q : ℝ,
      Real.exp (-β * (Real.sqrt (1 + q ^ 2) - 1))
        ≤ (c ^ 2)⁻¹ * ((1 + ‖q‖ ^ 2) ^ (-(2 : ℝ) / 2)) := by
    intro q
    set s : ℝ := Real.sqrt (1 + q ^ 2) with hs_def
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
    have hs2 : s ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : c * s ≤ 1 + β * (s - 1) / 2 := by
      have h := mul_nonneg (sub_nonneg.mpr hcβ) (sub_nonneg.mpr hs1)
      nlinarith
    have hexp : c ^ 2 * (1 + q ^ 2) ≤ Real.exp (β * (s - 1)) := by
      have h1 : (1 + β * (s - 1) / 2) ^ 2 ≤ Real.exp (β * (s - 1)) := by
        have h2 : β * (s - 1) / 2 + 1 ≤ Real.exp (β * (s - 1) / 2) :=
          add_one_le_exp _
        have h3 : (Real.exp (β * (s - 1) / 2)) ^ 2
            = Real.exp (β * (s - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        calc (1 + β * (s - 1) / 2) ^ 2
            ≤ (Real.exp (β * (s - 1) / 2)) ^ 2 :=
              pow_le_pow_left₀
                (by nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hs1)])
                (by linarith) 2
          _ = Real.exp (β * (s - 1)) := h3
      calc c ^ 2 * (1 + q ^ 2) = (c * s) ^ 2 := by rw [← hs2]; ring
        _ ≤ (1 + β * (s - 1) / 2) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hc.le (by linarith)) hcs 2
        _ ≤ Real.exp (β * (s - 1)) := h1
    have hpos : 0 < c ^ 2 * (1 + q ^ 2) :=
      mul_pos (pow_pos hc 2) (by positivity)
    have hnorm : ‖q‖ ^ 2 = q ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    calc Real.exp (-β * (s - 1))
        = 1 / Real.exp (β * (s - 1)) := by
          rw [show -β * (s - 1) = -(β * (s - 1)) by ring, Real.exp_neg,
            one_div]
      _ ≤ 1 / (c ^ 2 * (1 + q ^ 2)) :=
          one_div_le_one_div_of_le hpos hexp
      _ = (c ^ 2)⁻¹ * ((1 + ‖q‖ ^ 2) ^ (-(2 : ℝ) / 2)) := by
          rw [hnorm, show (-(2 : ℝ) / 2) = -1 by norm_num,
            Real.rpow_neg_one, one_div, mul_inv]
  have hint : Integrable
      (fun q : ℝ => (c ^ 2)⁻¹ * ((1 + ‖q‖ ^ 2) ^ (-(2 : ℝ) / 2)))
      volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2) (by simp [Module.finrank_self])).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul
        ((Real.continuous_sqrt.comp
          (continuous_const.add (continuous_id.pow 2))).sub
          continuous_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hbound q

/-- 種類:組立て定理(Jüttner → Maxwell、積分の極限)。
    強さ:p² = mq² の尺度で、重み e^{−β(√(m² + mq²) − m)} の
    q についての積分が m → ∞ で Maxwell 型 e^{−βq²/2} の積分に
    収束することを、各点の極限・優関数・優関数の可積分性から
    優収束定理で持ち上げる。規格化された分布としての収束
    (不変測度 d³p/E、規格化の Bessel 関数、三次元の積分)は
    型には入っていない。
    仮定:β > 0。
    結論:積分は Maxwell 型の積分に収束する -/
theorem juttner_integral_to_maxwell {β : ℝ} (hβ : 0 < β) :
    Tendsto
      (fun m : ℝ => ∫ q : ℝ,
        Real.exp (-β * (Real.sqrt (m ^ 2 + m * q ^ 2) - m)) ∂volume)
      atTop
      (𝓝 (∫ q : ℝ, Real.exp (-β * (q ^ 2 / 2)) ∂volume)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ => Real.exp (-β * (Real.sqrt (1 + q ^ 2) - 1)))
    ?_ ?_ (juttner_bound_integrable hβ) ?_
  · refine Eventually.of_forall fun m => ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul
        ((Real.continuous_sqrt.comp
          (continuous_const.add
            (continuous_const.mul (continuous_id.pow 2)))).sub
          continuous_const))).aestronglyMeasurable
  · refine eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (CFT.IXAssembly.ix27_juttner_dominated_limit_and_q_coordinate
      β q hβ.le).1 m hm
  · refine ae_of_all _ fun q => ?_
    exact CFT.FixThermo.juttner_to_maxwell β q

/-! ### 倍率の足し算の否定:開集合の上での主張 -/

/-- 種類:組立て定理(倍率の足し算の否定、開集合の形)。
    強さ:(η, u) の開集合 U の各点で kl 成分の式、D = (1 − W²)² の
    η 微分と u 微分の式、N₊ − N₋ から出る関係が成り立ち、U の中に
    sin η ≠ 0、sin u ≠ 0、cos u ≠ 0 となる点があれば、矛盾する。
    u を止めた η の区間の中に sin η ≠ 0 で cos η の値が相異なる
    4 点を取り、点ごとの否定に帰着させる。関係式が EYM の場の
    方程式から出ることと、ヌルエネルギー条件の破れは主張に
    含めない。
    仮定:A ≠ 0、B ≠ 0、σ ≠ 0、σ² = 1、U は開集合、
    (η₀, u₀) ∈ U、sin η₀ ≠ 0、sin u₀ ≠ 0、cos u₀ ≠ 0、
    U の各点での関係式。
    結論:False -/
theorem no_superposition_open (A B σ : ℝ) (W We Wu : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (η₀ u₀ : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hσ : σ ≠ 0) (hσ2 : σ ^ 2 = 1)
    (hU : IsOpen U) (hp0 : (η₀, u₀) ∈ U)
    (hsinη : Real.sin η₀ ≠ 0) (hsinu : Real.sin u₀ ≠ 0)
    (hcosu : Real.cos u₀ ≠ 0)
    (hkl : ∀ p ∈ U, (1 - W p ^ 2) ^ 2
      = (Real.sin p.2) ^ 4
        * (2 * A ^ 2 + 4 * A * B * Real.cos p.1 * (1 / Real.sin p.2) ^ 3
          + 2 * B ^ 2 * (1 / Real.sin p.2) ^ 4) / 2)
    (h1 : ∀ p ∈ U, -4 * (W p * (1 - W p ^ 2)) * We p
      = -2 * A * B * Real.sin p.1 * Real.sin p.2)
    (h2 : ∀ p ∈ U, -4 * (W p * (1 - W p ^ 2)) * Wu p
      = 4 * A ^ 2 * (Real.sin p.2) ^ 3 * Real.cos p.2
        + 2 * A * B * Real.cos p.1 * Real.cos p.2)
    (h3 : ∀ p ∈ U, We p * Wu p * Real.sin p.2
      = A * B * Real.sin p.1 * Real.cos p.2) : False := by
  -- u = u₀ を止めた η の近傍で、U の中にとどまり sin η ≠ 0 である範囲
  have hVopen : IsOpen ((fun η : ℝ => (η, u₀)) ⁻¹' U
      ∩ Real.sin ⁻¹' {0}ᶜ) :=
    (hU.preimage (continuous_id.prod_mk continuous_const)).inter
      (isOpen_compl_singleton.preimage Real.continuous_sin)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen η₀ ⟨hp0, hsinη⟩
  set t : ℝ := min δ π / 4 with ht_def
  have ht : 0 < t := div_pos (lt_min hδ pi_pos) (by norm_num)
  have htδ : t ≤ δ / 4 := by
    have := min_le_left δ π
    linarith
  have htπ : t ≤ π / 4 := by
    have := min_le_right δ π
    linarith
  -- 4 点 η₀ + i·t (i = 0, 1, 2, 3) は U の中にとどまり sin ≠ 0
  have hmem : ∀ i : Fin 4,
      (η₀ + (i.val : ℝ) * t, u₀) ∈ U
        ∧ Real.sin (η₀ + (i.val : ℝ) * t) ≠ 0 := by
    intro i
    have hi : (i.val : ℝ) ≤ 3 := by
      have : i.val ≤ 3 := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast this
    have hdist : dist (η₀ + (i.val : ℝ) * t) η₀ < δ := by
      rw [Real.dist_eq]
      have e : η₀ + (i.val : ℝ) * t - η₀ = (i.val : ℝ) * t := by ring
      rw [e, abs_of_nonneg (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hi ht.le
      nlinarith [ht.le, hi, htδ, hδ, hmul]
    exact hball hdist
  -- cos η の値は 4 点で相異なる
  have hcos : ∀ i j : Fin 4, i ≠ j →
      Real.cos (η₀ + (i.val : ℝ) * t)
        ≠ Real.cos (η₀ + (j.val : ℝ) * t) := by
    intro i j hij hEq
    have hi : (i.val : ℝ) ≤ 3 := by
      have : i.val ≤ 3 := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast this
    have hj : (j.val : ℝ) ≤ 3 := by
      have : j.val ≤ 3 := Nat.lt_succ_iff.mp j.isLt
      exact_mod_cast this
    have hab : (i.val : ℝ) ≠ (j.val : ℝ) := by
      intro h
      apply hij
      ext
      exact_mod_cast h
    have hmid_sin :
        Real.sin ((η₀ + (i.val : ℝ) * t + (η₀ + (j.val : ℝ) * t)) / 2)
          ≠ 0 := by
      have e : (η₀ + (i.val : ℝ) * t + (η₀ + (j.val : ℝ) * t)) / 2
          = η₀ + (((i.val : ℝ) + (j.val : ℝ)) / 2) * t := by ring
      rw [e]
      have hdist : dist (η₀ + (((i.val : ℝ) + (j.val : ℝ)) / 2) * t) η₀
          < δ := by
        rw [Real.dist_eq]
        have e2 : η₀ + (((i.val : ℝ) + (j.val : ℝ)) / 2) * t - η₀
            = (((i.val : ℝ) + (j.val : ℝ)) / 2) * t := by ring
        rw [e2, abs_of_nonneg (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right
          (show ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤ 3 by linarith) ht.le
        nlinarith [ht.le, hi, hj, htδ, hδ, hmul]
      exact (hball hdist).2
    have hdiff_sin :
        Real.sin ((η₀ + (i.val : ℝ) * t - (η₀ + (j.val : ℝ) * t)) / 2)
          ≠ 0 := by
      have e : (η₀ + (i.val : ℝ) * t - (η₀ + (j.val : ℝ) * t)) / 2
          = ((i.val : ℝ) - (j.val : ℝ)) * t / 2 := by ring
      rw [e]
      have hne : ((i.val : ℝ) - (j.val : ℝ)) * t / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) ht.ne')
          (by norm_num)
      have hlt : |((i.val : ℝ) - (j.val : ℝ)) * t / 2| < π := by
        have habs : |(i.val : ℝ) - (j.val : ℝ)| ≤ 3 :=
          abs_le.mpr ⟨by
            have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
            have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
            linarith, by
            have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
            have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
            linarith⟩
        have e2 : |((i.val : ℝ) - (j.val : ℝ)) * t / 2|
            = |(i.val : ℝ) - (j.val : ℝ)| * t / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ht]
          simp
        rw [e2]
        have hmul := mul_le_mul_of_nonneg_right habs ht.le
        nlinarith [pi_pos]
      rcases lt_or_gt_of_ne hne with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt h
          (by linarith [abs_lt.mp hlt])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi h
          (by linarith [abs_lt.mp hlt])).ne'
    have h0 := Real.cos_sub_cos (η₀ + (i.val : ℝ) * t)
      (η₀ + (j.val : ℝ) * t)
    rw [hEq, sub_self] at h0
    exact mul_ne_zero (mul_ne_zero (by norm_num) hmid_sin) hdiff_sin
      h0.symm
  -- r = σ(1 − W²) の値は 4 点で相異なる
  have hD : ∀ i : Fin 4,
      (σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2)) ^ 2
        = A ^ 2 * (Real.sin u₀) ^ 4
          + 2 * A * B * Real.cos (η₀ + (i.val : ℝ) * t) * Real.sin u₀
          + B ^ 2 := by
    intro i
    have hsq : (σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2)) ^ 2
        = (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2) ^ 2 := by
      rw [mul_pow, hσ2, one_mul]
    rw [hsq, hkl _ (hmem i).1]
    exact CFT.OQ.oq_D A B _ _ hsinu
  have hr : ∀ i j : Fin 4, i ≠ j →
      σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2)
        ≠ σ * (1 - W (η₀ + (j.val : ℝ) * t, u₀) ^ 2) := by
    intro i j hij hEq
    apply hcos i j hij
    have hsq : (σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2)) ^ 2
        = (σ * (1 - W (η₀ + (j.val : ℝ) * t, u₀) ^ 2)) ^ 2 := by
      rw [hEq]
    rw [hD i, hD j] at hsq
    have hfac : (2 * A * B * Real.sin u₀)
        * (Real.cos (η₀ + (i.val : ℝ) * t)
          - Real.cos (η₀ + (j.val : ℝ) * t)) = 0 := by
      linear_combination hsq
    have hne : (2 : ℝ) * A * B * Real.sin u₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hB) hsinu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  -- 点ごとの否定に帰着させる
  exact CFT.SemiclassicalThroat.no_superposition_pointwise
    A B (Real.sin u₀) (Real.cos u₀) σ
    (fun i => Real.cos (η₀ + (i.val : ℝ) * t))
    (fun i => Real.sin (η₀ + (i.val : ℝ) * t))
    (fun i => σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2))
    (fun i => W (η₀ + (i.val : ℝ) * t, u₀))
    (fun i => We (η₀ + (i.val : ℝ) * t, u₀))
    (fun i => Wu (η₀ + (i.val : ℝ) * t, u₀))
    hsinu hσ hσ2 hA hB hcosu
    (fun i => (hmem i).2)
    hr
    (fun i => hkl _ (hmem i).1)
    (fun i => by
      have h : σ * (σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2))
          = 1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2 := by
        calc σ * (σ * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2))
            = σ ^ 2 * (1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2) := by ring
          _ = 1 - W (η₀ + (i.val : ℝ) * t, u₀) ^ 2 := by
              rw [hσ2, one_mul]
      linear_combination h)
    (fun i => h1 _ (hmem i).1)
    (fun i => h2 _ (hmem i).1)
    (fun i => h3 _ (hmem i).1)

end CFT.LiftingSteps
