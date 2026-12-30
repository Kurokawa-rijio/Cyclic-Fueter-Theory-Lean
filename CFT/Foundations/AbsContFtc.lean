/-
  絶対連続な関数と微積分の基本定理（複素数値、1 次元）。Mathlib v4.15.0 には見当たらないので、ここで証明する。

  * 定義 `ACOn f a b`：任意の ε > 0 に δ > 0 があって、[a, b] の中の互いに重ならない有限個の区間 (u_i, v_i) の長さの和が δ より小さければ
    Σ|f(v_i) − f(u_i)| < ε（教科書の定義）
  * `ac_diff`：絶対連続な関数は、ほとんどいたるところ微分できる（有界変動）
  * `prim_deriv`：可積分な g の不定積分は、ほとんどいたるところ g を微分にもつ（Lebesgue の微分定理）
  * `ac_const`：絶対連続で、ほとんどいたるところ微分が 0 なら定数。
    証明：微分が 0 の点では |D(y) − D(x)| ≤ ε|y − x|、残りの零集合は長さの和が δ より小さい開集合 U で覆い、a から b へ連続帰納法で進む
-/
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter Topology Finset

namespace CFT.AbsCont

set_option maxHeartbeats 1000000

/-- [a, b] の上の絶対連続（定義） -/
def ACOn (f : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (u v : ℕ → ℝ), (∀ i < n, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
    (∀ i < n, ∀ j < n, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
    ∑ i ∈ range n, (v i - u i) < δ → ∑ i ∈ range n, ‖f (v i) - f (u i)‖ < ε

/-- 補題（中）：増分が二つの絶対連続な関数の増分でおさえられれば、絶対連続 -/
theorem ac_comb {f g h : ℝ → ℂ} {a b C : ℝ} (hC : 0 ≤ C) (hf : ACOn f a b) (hg : ACOn g a b)
    (H : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ‖h v - h u‖ ≤ C * (‖f v - f u‖ + ‖g v - g u‖)) : ACOn h a b := by
  intro ε hε
  have e' : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨d1, h1, k1⟩ := hf _ e'
  obtain ⟨d2, h2, k2⟩ := hg _ e'
  refine ⟨min d1 d2, lt_min h1 h2, fun n u v huv hd hs => ?_⟩
  have a1 := k1 n u v huv hd (hs.trans_le (min_le_left _ _))
  have a2 := k2 n u v huv hd (hs.trans_le (min_le_right _ _))
  have a3 : ∑ i ∈ range n, ‖h (v i) - h (u i)‖ ≤ C * (∑ i ∈ range n, ‖f (v i) - f (u i)‖ + ∑ i ∈ range n, ‖g (v i) - g (u i)‖) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i hi => H _ _ (huv i (mem_range.1 hi)).1 (huv i (mem_range.1 hi)).2.1 (huv i (mem_range.1 hi)).2.2
  have a4 : C * (∑ i ∈ range n, ‖f (v i) - f (u i)‖ + ∑ i ∈ range n, ‖g (v i) - g (u i)‖) ≤ C * (ε / (2 * (C + 1)) + ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have a5 : C * (ε / (2 * (C + 1)) + ε / (2 * (C + 1))) = ε * (C / (C + 1)) := by
    field_simp
    ring
  have a6 : C / (C + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

theorem ac_id (a b : ℝ) : ACOn (fun t => (t : ℂ)) a b := fun ε hε => ⟨ε, hε, fun n u v huv _ hs => by
  refine (sum_congr rfl fun i hi => ?_).trans_lt hs
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (huv i (mem_range.1 hi)).2.1)]⟩

/-- 補題（中）：絶対連続なら連続 -/
theorem ac_cont {f : ℝ → ℂ} {a b : ℝ} (h : ACOn f a b) : ContinuousOn f (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, k⟩ := h ε hε
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  have one : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b → q - p < δ → ‖f q - f p‖ < ε := fun p q h1 h2 h3 h4 => by
    have := k 1 (fun _ => p) (fun _ => q) (fun _ _ => ⟨h1, h2, h3⟩) (fun i hi j hj hij => absurd (by omega) hij) (by simpa using h4)
    simpa using this
  rcases le_total x y with hxy | hxy
  · exact one x y hx.1 hxy hy.2 ((le_abs_self _).trans_lt hd)
  · rw [norm_sub_rev]
    exact one y x hy.1 hxy hx.2 (by rw [abs_sub_comm] at hd; exact (le_abs_self _).trans_lt hd)

/-- 補題（中）：積も絶対連続 -/
theorem ac_mul {f g : ℝ → ℂ} {a b : ℝ} (hf : ACOn f a b) (hg : ACOn g a b) : ACOn (fun t => f t * g t) a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ac_cont hf)
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (ac_cont hg)
  refine ac_comb (C := |M| + |N|) (by positivity) hf hg fun u v h1 h2 h3 => ?_
  have b1 : ‖f v‖ ≤ |M| := (hM v ⟨h1.trans h2, h3⟩).trans (le_abs_self _)
  have b2 : ‖g u‖ ≤ |N| := (hN u ⟨h1, h2.trans h3⟩).trans (le_abs_self _)
  have e : f v * g v - f u * g u = f v * (g v - g u) + (f v - f u) * g u := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have c1 := mul_le_mul_of_nonneg_right b1 (norm_nonneg (g v - g u))
  have c2 := mul_le_mul_of_nonneg_left b2 (norm_nonneg (f v - f u))
  have c3 := mul_nonneg (abs_nonneg M) (norm_nonneg (f v - f u))
  have c4 := mul_nonneg (abs_nonneg N) (norm_nonneg (g v - g u))
  nlinarith

/-- 定理（重）：可積分な関数の不定積分は絶対連続 -/
theorem ac_int {g h : ℝ → ℂ} {a b : ℝ} (hg : IntegrableOn g (Set.Icc a b))
    (H : ∀ u v, a ≤ u → u ≤ v → v ≤ b → h v - h u = ∫ t in u..v, g t) : ACOn h a b := by
  intro ε hε
  have fin : ∫⁻ t, (‖g t‖₊ : ENNReal) ∂(volume.restrict (Set.Icc a b)) ≠ ⊤ := hg.2.ne
  obtain ⟨d, hd, k⟩ := exists_pos_setLIntegral_lt_of_measure_lt fin (ENNReal.ofReal_pos.2 hε).ne'
  have m0 : 0 < min d 1 := lt_min hd one_pos
  have mt : min d 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min d 1).toReal, ENNReal.toReal_pos m0.ne' mt, fun n u v huv hdis hs => ?_⟩
  set S := ⋃ i ∈ range n, Set.Ioo (u i) (v i) with hS
  have pd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) fun i => Set.Ioo (u i) (v i) := fun i hi j hj hij =>
    hdis i (mem_range.1 hi) j (mem_range.1 hj) hij
  have sub : S ⊆ Set.Icc a b := iUnion₂_subset fun i hi t ht =>
    ⟨(huv i (mem_range.1 hi)).1.trans ht.1.le, ht.2.le.trans (huv i (mem_range.1 hi)).2.2⟩
  have vS : volume S = ENNReal.ofReal (∑ i ∈ range n, (v i - u i)) := by
    rw [hS, measure_biUnion_finset pd fun i _ => measurableSet_Ioo, ENNReal.ofReal_sum_of_nonneg fun i hi => sub_nonneg.2 (huv i (mem_range.1 hi)).2.1]
    exact sum_congr rfl fun i _ => Real.volume_Ioo
  have small : (volume.restrict (Set.Icc a b)) S < d := by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [vS]
    refine lt_of_lt_of_le ?_ (min_le_left d 1)
    rw [← ENNReal.ofReal_toReal mt]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos m0.ne' mt)).2 hs
  have L := k S small
  have mS : MeasurableSet S := (range n).measurableSet_biUnion fun i _ => measurableSet_Ioo
  rw [Measure.restrict_restrict mS, inter_eq_left.2 sub, hS, lintegral_biUnion_finset pd fun i _ => measurableSet_Ioo] at L
  have one : ∀ i ∈ range n, ENNReal.ofReal ‖h (v i) - h (u i)‖ ≤ ∫⁻ t in Set.Ioo (u i) (v i), (‖g t‖₊ : ENNReal) := fun i hi => by
    obtain ⟨p1, p2, p3⟩ := huv i (mem_range.1 hi)
    rw [H _ _ p1 p2 p3, intervalIntegral.integral_of_le p2, ofReal_norm_eq_coe_nnnorm, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ennnorm_integral_le_lintegral_ennnorm _
  have fin2 := (sum_le_sum one).trans_lt L
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _] at fin2
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 fin2

/-- 定理（重）：絶対連続な関数は、ほとんどいたるところ微分できる -/
theorem ac_diff {f : ℝ → ℂ} {a b : ℝ} (h : ACOn f a b) : ∀ᵐ x : ℝ, x ∈ Set.Ioo a b → DifferentiableAt ℝ f x := by
  obtain ⟨δ, hδ, k⟩ := h 1 one_pos
  have z : volume {x : ℝ | ¬(x ∈ Set.Ioo a b → DifferentiableAt ℝ f x)} = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hx1 : x ∈ Set.Ioo a b := by
      by_contra hn
      exact hx fun h => absurd h hn
    set c := max a (x - δ / 4) with hc
    set d := min b (x + δ / 4) with hd
    have cx : c < x := max_lt hx1.1 (by linarith)
    have xd : x < d := lt_min hx1.2 (by linarith)
    have dc : d - c < δ := by
      have := min_le_right b (x + δ / 4)
      have := le_max_right a (x - δ / 4)
      linarith
    have bv : BoundedVariationOn f (Set.Icc c d) := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine iSup_le ?_
      rintro ⟨n, w, hw, hm⟩
      have s1 := k n w (fun i => w (i + 1))
        (fun i _ => ⟨(le_max_left _ _).trans (hm i).1, hw (Nat.le_succ i), (hm (i + 1)).2.trans (min_le_left _ _)⟩)
        (fun i _ j _ hij => by
          rw [Set.disjoint_left]
          intro t ht ht'
          rcases lt_or_gt_of_ne hij with q | q
          · exact absurd (ht.2.trans_le (hw q)) (not_lt.2 ht'.1.le)
          · exact absurd (ht'.2.trans_le (hw q)) (not_lt.2 ht.1.le))
        (by
          rw [sum_range_sub]
          linarith [(hm n).2, (hm 0).1])
      show ∑ i ∈ range n, edist (f (w (i + 1))) (f (w i)) ≤ 1
      simp only [edist_dist, dist_eq_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal s1.le
    have ae := bv.locallyBoundedVariationOn.ae_differentiableWithinAt measurableSet_Icc
    rw [ae_restrict_iff' measurableSet_Icc] at ae
    refine ⟨Set.Ioo c d ∩ {x : ℝ | ¬(x ∈ Set.Ioo a b → DifferentiableAt ℝ f x)}, inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds cx xd)) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 ae)
    intro hq
    exact hy.2 fun _ => (hq (Ioo_subset_Icc_self hy.1)).differentiableAt (Icc_mem_nhds hy.1.1 hy.1.2)
  exact ae_iff.2 z

/-- 定理（重）：不定積分は、ほとんどいたるところ g を微分にもつ -/
theorem prim_deriv {g : ℝ → ℂ} {a b : ℝ} (hg : IntegrableOn g (Set.Icc a b)) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo a b → HasDerivAt (fun t => ∫ y in a..t, g y) (g x) x := by
  set G := (Set.Icc a b).indicator g with hG
  have iG : Integrable G := (integrable_indicator_iff measurableSet_Icc).2 hg
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) iG.locallyIntegrable 1] with x hx hxI
  have xI : x ∈ Set.Icc a b := Ioo_subset_Icc_self hxI
  rw [hasDerivAt_iff_tendsto_slope]
  have δl : Tendsto (fun t : ℝ => |t - x| / 2) (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Tendsto (fun t : ℝ => |t - x| / 2) (𝓝 x) (𝓝 (|x - x| / 2)) := ((continuous_id.sub continuous_const).abs.div_const 2).tendsto x
      rw [sub_self, abs_zero, zero_div] at c
      exact c.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_Ioi.2 (half_pos (abs_pos.2 (sub_ne_zero.2 ht)))
  have K := hx (l := 𝓝[≠] x) (fun t => (x + t) / 2) (fun t => |t - x| / 2) δl (Eventually.of_forall fun t => by
    rw [Metric.mem_closedBall, Real.dist_eq, one_mul, show x - (x + t) / 2 = -((t - x) / 2) by ring, abs_neg, abs_div, abs_two])
  rw [show G x = g x from indicator_of_mem xI g] at K
  have ii : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b, IntervalIntegrable g volume p q := fun p hp q hq =>
    (hg.mono_set (uIcc_subset_Icc hp hq)).intervalIntegrable
  have avg : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b, p < q → ⨍ y in Set.Icc p q, G y = (q - p)⁻¹ • ∫ y in p..q, g y := fun p hp q hq hpq => by
    rw [setAverage_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hpq.le), integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hpq.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    exact indicator_of_mem (show y ∈ Set.Icc a b from ⟨hp.1.trans hy.1.le, hy.2.trans hq.2⟩) g
  have a1 : a ∈ Set.Icc a b := ⟨le_rfl, xI.1.trans xI.2⟩
  refine K.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hxI.1 hxI.2)] with t ht htI
  have tI : t ∈ Set.Icc a b := Ioo_subset_Icc_self htI
  rw [slope_def_module, intervalIntegral.integral_interval_sub_left (ii a a1 t tI) (ii a a1 x xI), Real.closedBall_eq_Icc]
  rcases lt_or_gt_of_ne (show t ≠ x from ht) with q | q
  · rw [abs_of_neg (sub_neg.2 q), show (x + t) / 2 - -(t - x) / 2 = t by ring, show (x + t) / 2 + -(t - x) / 2 = x by ring, avg t tI x xI q,
      intervalIntegral.integral_symm, smul_neg, ← neg_smul, ← inv_neg, neg_sub]
  · rw [abs_of_pos (sub_pos.2 q), show (x + t) / 2 - (t - x) / 2 = x by ring, show (x + t) / 2 + (t - x) / 2 = t by ring, avg x xI t tI q]

/-- 定理（重）：絶対連続で、ほとんどいたるところ微分が 0 なら定数 -/
theorem ac_const {D : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : ACOn D a b) (h0 : ∀ᵐ x : ℝ, x ∈ Set.Ioo a b → HasDerivAt D 0 x) : D b = D a := by
  have main : ∀ ε > 0, ‖D b - D a‖ ≤ ε * (b - a) + ε := by
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := h ε hε
    set N := {x : ℝ | x ∈ Set.Icc a b ∧ ¬HasDerivAt D 0 x} with hN
    have nN : volume N = 0 := by
      have e : volume {x : ℝ | ¬(x ∈ Set.Icc a b → HasDerivAt D 0 x)} = 0 := by
        refine ae_iff.1 ?_
        have q := (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := a) (b := b)).mem_iff
        filter_upwards [h0, q] with x hx hq hI
        exact hx (hq.2 hI)
      refine measure_mono_null (fun x hx => ?_) e
      exact fun hq => hx.2 (hq hx.1)
    obtain ⟨U, NU, oU, vU⟩ := N.exists_isOpen_lt_of_lt (ENNReal.ofReal δ) (by rw [nN]; exact ENNReal.ofReal_pos.2 hδ)
    -- 点 x の近くでは、増分が小さいか、区間が U に入る
    have gauge : ∀ x ∈ Set.Icc a b, ∃ r > 0, ∀ y, |y - x| < r → ‖D y - D x‖ ≤ ε * |y - x| ∨ uIcc x y ⊆ U := fun x hx => by
      by_cases hd : HasDerivAt D 0 x
      · have o := (hasDerivAt_iff_isLittleO.1 hd).def hε
        obtain ⟨r, hr, q⟩ := Metric.eventually_nhds_iff.1 o
        refine ⟨r, hr, fun y hy => Or.inl ?_⟩
        have := q (show dist y x < r from hy)
        rwa [smul_zero, sub_zero, Real.norm_eq_abs] at this
      · obtain ⟨r, hr, q⟩ := Metric.isOpen_iff.1 oU x (NU ⟨hx, hd⟩)
        refine ⟨r, hr, fun y hy => Or.inr ?_⟩
        have xb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
        have yb : y ∈ Metric.ball x r := hy
        rw [Real.ball_eq_Ioo] at q xb yb
        exact (ordConnected_Ioo.uIcc_subset xb yb).trans q
    let P : ℝ → Prop := fun t => ∃ (n : ℕ) (u v : ℕ → ℝ), (∀ i < n, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ t) ∧
      (∀ i < n, ∀ j < n, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) ∧ (∀ i < n, Set.Ioo (u i) (v i) ⊆ U) ∧
      ‖D t - D a‖ ≤ ε * (t - a) + ∑ i ∈ range n, ‖D (v i) - D (u i)‖
    have step : ∀ s t, a ≤ s → s ≤ t → P s → (‖D t - D s‖ ≤ ε * (t - s) ∨ Set.Icc s t ⊆ U) → P t := by
      rintro s t has hst ⟨n, u, v, p1, p2, p3, p4⟩ hor
      have tri : ‖D t - D a‖ ≤ ‖D t - D s‖ + ‖D s - D a‖ := by
        rw [← sub_add_sub_cancel (D t) (D s) (D a)]
        exact norm_add_le _ _
      rcases hor with q | q
      · exact ⟨n, u, v, fun i hi => ⟨(p1 i hi).1, (p1 i hi).2.1, (p1 i hi).2.2.trans hst⟩, p2, p3, by nlinarith⟩
      · have lt : ∀ i, i < n + 1 → i < n ∨ i = n := fun i hi => by omega
        have eu : ∀ i, i < n → (if i < n then u i else s) = u i := fun i hi => if_pos hi
        have ev : ∀ i, i < n → (if i < n then v i else t) = v i := fun i hi => if_pos hi
        have un : (if n < n then u n else s) = s := if_neg (lt_irrefl n)
        have vn : (if n < n then v n else t) = t := if_neg (lt_irrefl n)
        have dn : ∀ i < n, Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo s t) := fun i hi => by
          rw [Set.disjoint_left]
          intro z hz hz'
          exact absurd (hz.2.trans_le (p1 i hi).2.2) (not_lt.2 hz'.1.le)
        refine ⟨n + 1, fun i => if i < n then u i else s, fun i => if i < n then v i else t, fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_, ?_⟩
        · rcases lt i hi with g | rfl
          · beta_reduce
            rw [eu i g, ev i g]
            exact ⟨(p1 i g).1, (p1 i g).2.1, (p1 i g).2.2.trans hst⟩
          · beta_reduce
            rw [un, vn]
            exact ⟨has, hst, le_rfl⟩
        · beta_reduce
          rcases lt i hi with g | rfl
          · rcases lt j hj with g' | rfl
            · rw [eu i g, ev i g, eu j g', ev j g']
              exact p2 i g j g' hij
            · rw [eu i g, ev i g, un, vn]
              exact dn i g
          · rcases lt j hj with g' | rfl
            · rw [eu j g', ev j g', un, vn]
              exact (dn j g').symm
            · exact absurd rfl hij
        · beta_reduce
          rcases lt i hi with g | rfl
          · rw [eu i g, ev i g]
            exact p3 i g
          · rw [un, vn]
            exact Ioo_subset_Icc_self.trans q
        · rw [sum_range_succ]
          beta_reduce
          rw [un, vn, sum_congr rfl fun i hi => by rw [eu i (mem_range.1 hi), ev i (mem_range.1 hi)]]
          have : ε * (s - a) ≤ ε * (t - a) := mul_le_mul_of_nonneg_left (by linarith) hε.le
          linarith
    have Pa : P a := ⟨0, fun _ => a, fun _ => a, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i), by simp⟩
    let s : Set ℝ := {t | ∀ t' ∈ Set.Icc a t, P t'}
    have all : Set.Icc a b ⊆ s := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
      · refine isClosed_of_closure_subset fun x hx => ?_
        have xI : x ∈ Set.Icc a b := (closure_minimal inter_subset_right isClosed_Icc) hx
        refine ⟨fun t' ht' => ?_, xI⟩
        rcases ht'.2.lt_or_eq with q | rfl
        · obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx (Set.Ioi t') isOpen_Ioi q
          exact y2.1 t' ⟨ht'.1, (show t' < y from y1).le⟩
        · obtain ⟨r, hr, g⟩ := gauge t' xI
          obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx (Metric.ball t' r) Metric.isOpen_ball (Metric.mem_ball_self hr)
          rcases le_total t' y with q | q
          · exact y2.1 t' ⟨ht'.1, q⟩
          · refine step y t' y2.2.1 q (y2.1 y ⟨y2.2.1, le_rfl⟩) ?_
            rcases g y y1 with e | e
            · left
              rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 q)] at e
              exact e
            · right
              rwa [uIcc_of_ge q] at e
      · intro t' ht'
        rw [le_antisymm ht'.2 ht'.1]
        exact Pa
      · rintro x ⟨xs, xI⟩ y hy
        obtain ⟨r, hr, g⟩ := gauge x ⟨xI.1, xI.2.le⟩
        have hy' : x < y := hy
        refine ⟨min y (x + r / 2), fun t' ht' => ?_, lt_min hy' (by linarith), min_le_left _ _⟩
        rcases le_total t' x with q | q
        · exact xs t' ⟨ht'.1, q⟩
        · refine step x t' xI.1 q (xs x ⟨xI.1, le_rfl⟩) ?_
          have w : |t' - x| < r := by
            rw [abs_of_nonneg (sub_nonneg.2 q)]
            linarith [ht'.2.trans (min_le_right _ _)]
          rcases g t' w with e | e
          · left
            rwa [abs_of_nonneg (sub_nonneg.2 q)] at e
          · right
            rwa [uIcc_of_le q] at e
    obtain ⟨n, u, v, p1, p2, p3, p4⟩ := all (right_mem_Icc.2 hab) b (right_mem_Icc.2 hab)
    have pd : Set.PairwiseDisjoint (↑(range n) : Set ℕ) fun i => Set.Ioo (u i) (v i) := fun i hi j hj hij =>
      p2 i (mem_range.1 hi) j (mem_range.1 hj) hij
    have len : ENNReal.ofReal (∑ i ∈ range n, (v i - u i)) < ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi => sub_nonneg.2 (p1 i (mem_range.1 hi)).2.1]
      refine lt_of_eq_of_lt ?_ ((measure_mono (iUnion₂_subset fun i hi => p3 i (mem_range.1 hi)) : volume (⋃ i ∈ range n, Set.Ioo (u i) (v i)) ≤ volume U).trans_lt vU)
      rw [measure_biUnion_finset pd fun i _ => measurableSet_Ioo]
      exact sum_congr rfl fun i _ => Real.volume_Ioo.symm
    have := k n u v p1 p2 ((ENNReal.ofReal_lt_ofReal_iff hδ).1 len)
    linarith
  by_contra hn
  have c0 : 0 < ‖D b - D a‖ := norm_pos_iff.2 (sub_ne_zero.2 hn)
  have w : 0 < b - a + 1 := by linarith
  have := main (‖D b - D a‖ / (2 * (b - a + 1))) (by positivity)
  have e : ‖D b - D a‖ / (2 * (b - a + 1)) * (b - a) + ‖D b - D a‖ / (2 * (b - a + 1)) = ‖D b - D a‖ / 2 := by
    field_simp
    ring
  linarith

/-- 微積分の基本定理（定理・重）：f が [a, b] で絶対連続で、ほとんどいたるところ f′ = g、g が可積分なら f(b) − f(a) = ∫g -/
theorem ac_ftc {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : ACOn f a b) (hg : IntegrableOn g (Set.Icc a b))
    (hd : ∀ᵐ x : ℝ, x ∈ Set.Ioo a b → HasDerivAt f (g x) x) : f b - f a = ∫ t in a..b, g t := by
  have ii : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b, IntervalIntegrable g volume p q := fun p hp q hq =>
    (hg.mono_set (uIcc_subset_Icc hp hq)).intervalIntegrable
  have a1 : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have G : ACOn (fun t => ∫ y in a..t, g y) a b := ac_int hg fun u v h1 h2 h3 =>
    intervalIntegral.integral_interval_sub_left (ii a a1 v ⟨h1.trans h2, h3⟩) (ii a a1 u ⟨h1, h2.trans h3⟩)
  have k := ac_const (D := fun t => f t - ∫ y in a..t, g y) hab (ac_comb (C := 1) zero_le_one h G fun u v _ _ _ => by
    rw [one_mul]
    beta_reduce
    rw [sub_sub_sub_comm]
    exact norm_sub_le _ _) (by
      filter_upwards [hd, prim_deriv hg] with x h1 h2 hx
      exact (HasDerivAt.sub (h1 hx) (h2 hx)).congr_deriv (sub_self _))
  beta_reduce at k
  rw [intervalIntegral.integral_same, sub_zero] at k
  rw [← k]
  ring

end CFT.AbsCont

