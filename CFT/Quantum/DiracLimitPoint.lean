/-
  鍵 K6（V.5）：端点の Dirac 作用素は limit point（Weyl の交代定理は使わない）。

  端点 s = 0 の近く（0 < s < δ）の動径 Dirac 作用素
    H(F, G) = (−G′ + (κ/s + a)G + qF, F′ + (κ/s + a)F + pG)、a, p, q は有界な可測関数
  の最大の定義域（F, G, H(F, G) が L²(0, δ) に入る、局所絶対連続な (F, G) の全体、`MaxDom`）について：
  1. κ ≥ 1/2 なら、最大の定義域の元はすべて s → 0 で F → 0、G → 0（`endpoint_zero`）。
  2. したがって境界形式 F₁G₂* − G₁F₂* → 0（`limitPoint_of_half_le`）。これが端点の limit point の定義（`LimitPointAt`）で、
     この端点で境界条件は要らない。
  3. κ < 1/2 では成り立たない（`not_limitPoint_of_lt_half`、(s^{−κ}, 0) と (0, s^κ) の境界形式は 1）。
  4. Weyl の形：どの λ ∈ ℂ でも、端点の近くで L² の解は定数倍を除いて一つ以下（`weyl_one_dim`、Wronskian が 0）。
  証明：t^κF と t^{−κ}G の増分を H(F, G) の L¹ ノルムで抑える。F の側は 1/s が可積分でないことを使う。
  絶対連続性は「F(b) − F(a) = ∫_a^b f、f は可積分」の形で書き、積の微分の公式もこの形で証明した（`mul_ac`）。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space

namespace CFT.LimitPoint -- 端点の limit point（V.5）

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### 1. 絶対連続な関数の積の公式 -/

/-- 補題（重）：F が f の不定積分、μ が C¹ 級のとき μ(b)F(b) − μ(a)F(a) = ∫_a^b (μ′F + μf)（f は可積分なだけでよい） -/
theorem mul_ac {F f : ℝ → ℂ} {μ μ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hF : ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, f t) (hμ : ∀ x ∈ Icc a b, HasDerivAt μ (μ' x) x)
    (hc : ContinuousOn μ' (Icc a b)) :
    ((μ b : ℝ) : ℂ) * F b - ((μ a : ℝ) : ℂ) * F a
      = ∫ t in a..b, (((μ' t : ℝ) : ℂ) * F t + ((μ t : ℝ) : ℂ) * f t) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have la : a ∈ Icc a b := left_mem_Icc.mpr hab
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a la)
  have cF : ContinuousOn F (Icc a b) := by
    have k := continuousOn_primitive_interval' hf left_mem_uIcc
    rw [hu] at k
    exact (continuousOn_const.add k).congr hF
  have cμ : ContinuousOn (fun t => ((μ t : ℝ) : ℂ)) (Icc a b) := fun x hx =>
    (hμ x hx).ofReal_comp.continuousAt.continuousWithinAt
  have cμ' : ContinuousOn (fun t => ((μ' t : ℝ) : ℂ)) (Icc a b) := Complex.continuous_ofReal.comp_continuousOn hc
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → ℂ, g = fun t => ((μ' t : ℝ) : ℂ) * F t + ((μ t : ℝ) : ℂ) * f t := ⟨_, rfl⟩
  have hg : IntervalIntegrable g volume a b := by
    rw [hgd]
    exact ((cμ'.mul cF).intervalIntegrable_of_Icc hab).add (hf.continuousOn_mul (by rw [hu]; exact cμ))
  have hn : IntervalIntegrable (fun t => ‖f t‖) volume a b := hf.norm
  have sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → uIcc x y ⊆ uIcc a b := fun {x y} hx hy =>
    uIcc_subset_uIcc (by rwa [hu]) (by rwa [hu])
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc x b,
      ‖(((μ y : ℝ) : ℂ) * F y - ∫ t in a..y, g t) - (((μ x : ℝ) : ℂ) * F x - ∫ t in a..x, g t)‖
        ≤ 2 * K * (∫ t in x..y, ‖f t‖) * (y - x) := by
    intro x hx y hy
    have hy' : y ∈ Icc a b := ⟨hx.1.trans hy.1, hy.2⟩
    have fxy := hf.mono_set (sub hx hy')
    have gxy := hg.mono_set (sub hx hy')
    have nxy := hn.mono_set (sub hx hy')
    have eF : ∀ z ∈ Icc x y, F z - F x = ∫ t in x..z, f t := by
      intro z hz
      have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      rw [hF z hz', hF x hx, add_sub_add_left_eq_sub]
      exact integral_interval_sub_left (hf.mono_set (sub la hz')) (hf.mono_set (sub la hx))
    have eg : (∫ t in a..y, g t) - ∫ t in a..x, g t = ∫ t in x..y, g t :=
      integral_interval_sub_left (hg.mono_set (sub la hy')) (hg.mono_set (sub la hx))
    have sxy : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have iμ : IntervalIntegrable (fun t => ((μ' t : ℝ) : ℂ)) volume x y := (cμ'.mono sxy).intervalIntegrable_of_Icc hy.1
    have eμ : ∫ t in x..y, ((μ' t : ℝ) : ℂ) = ((μ y : ℝ) : ℂ) - ((μ x : ℝ) : ℂ) :=
      integral_eq_sub_of_hasDerivAt (f := fun t => ((μ t : ℝ) : ℂ))
        (fun z hz => (hμ z (by rw [uIcc_of_le hy.1] at hz; exact sxy hz)).ofReal_comp) iμ
    have e1 : (((μ y : ℝ) : ℂ) * F y - ∫ t in a..y, g t) - (((μ x : ℝ) : ℂ) * F x - ∫ t in a..x, g t)
        = ∫ t in x..y, ((((μ y : ℝ) : ℂ) - ((μ t : ℝ) : ℂ)) * f t + ((μ' t : ℝ) : ℂ) * (F x - F t)) := by
      have p : (fun t => (((μ y : ℝ) : ℂ) - ((μ t : ℝ) : ℂ)) * f t + ((μ' t : ℝ) : ℂ) * (F x - F t))
          = fun t => (((μ y : ℝ) : ℂ) * f t + ((μ' t : ℝ) : ℂ) * F x) - g t := by
        funext t
        rw [hgd]
        ring1
      rw [p, integral_sub ((fxy.const_mul _).add (iμ.mul_const _)) gxy, integral_add (fxy.const_mul _) (iμ.mul_const _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, eμ, ← eF y ⟨hy.1, le_rfl⟩, ← eg]
      ring1
    have N0 : 0 ≤ ∫ t in x..y, ‖f t‖ := integral_nonneg hy.1 fun t _ => norm_nonneg _
    rw [e1]
    have b1 : ∀ᵐ t ∂volume.restrict (Ι x y), ‖(((μ y : ℝ) : ℂ) - ((μ t : ℝ) : ℂ)) * f t + ((μ' t : ℝ) : ℂ) * (F x - F t)‖
        ≤ K * (y - x) * ‖f t‖ + K * ∫ t in x..y, ‖f t‖ := by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hy.1] at ht
      have ht' : t ∈ Icc x y := ⟨ht.1.le, ht.2⟩
      have m1 : ‖((μ y : ℝ) : ℂ) - ((μ t : ℝ) : ℂ)‖ ≤ K * (y - x) := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := μ) (f' := μ') (s := Icc a b)
          (fun z hz => (hμ z hz).hasDerivWithinAt) hK (convex_Icc a b) (sxy ht') hy'
        refine k.trans (mul_le_mul_of_nonneg_left ?_ hK0)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        linarith [ht.1]
      have m2 : ‖F x - F t‖ ≤ ∫ t in x..y, ‖f t‖ := by
        rw [norm_sub_rev, eF t ht']
        refine (intervalIntegral.norm_integral_le_integral_norm ht'.1).trans ?_
        have hx' : x ∈ Icc a b := hx
        have s := integral_add_adjacent_intervals (hn.mono_set (sub hx (sxy ht'))) (hn.mono_set (sub (sxy ht') hy'))
        have p : 0 ≤ ∫ t in t..y, ‖f t‖ := integral_nonneg ht'.2 fun t _ => norm_nonneg _
        linarith
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right m1 (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hK t (sxy ht')) m2 (norm_nonneg _) hK0
    have ib : IntervalIntegrable (fun t => K * (y - x) * ‖f t‖ + K * ∫ t in x..y, ‖f t‖) volume x y :=
      (nxy.const_mul _).add intervalIntegrable_const
    refine (norm_integral_le_of_norm_le b1 ib).trans ?_
    rw [integral_add (nxy.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have h0 : 0 ≤ K * (y - x) * (∫ t in x..y, ‖f t‖) + (y - x) * (K * ∫ t in x..y, ‖f t‖) :=
      add_nonneg (mul_nonneg (mul_nonneg hK0 (sub_nonneg.mpr hy.1)) N0) (mul_nonneg (sub_nonneg.mpr hy.1) (mul_nonneg hK0 N0))
    rw [abs_of_nonneg h0]
    exact le_of_eq (by ring1)
  have cont : ContinuousOn (fun y => ((μ y : ℝ) : ℂ) * F y - ∫ t in a..y, g t) (Icc a b) := by
    have k := continuousOn_primitive_interval' hg left_mem_uIcc
    rw [hu] at k
    exact (cμ.mul cF).sub k
  have der : ∀ x ∈ Ico a b, HasDerivWithinAt (fun y => ((μ y : ℝ) : ℂ) * F y - ∫ t in a..y, g t) 0 (Ici x) x := by
    intro x hx
    have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
    have hb' : b ∈ Icc a b := right_mem_Icc.mpr hab
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc0
    have k := continuousOn_primitive_interval' (hn.mono_set (sub hx' hb')) left_mem_uIcc
    rw [uIcc_of_le hx.2.le] at k
    have k1 : Tendsto (fun y => ∫ t in x..y, ‖f t‖) (𝓝[Icc x b] x) (𝓝 (∫ t in x..x, ‖f t‖)) := k x ⟨le_rfl, hx.2.le⟩
    rw [integral_same] at k1
    have mem : Icc x b ∈ 𝓝[Ici x] x := Icc_mem_nhdsWithin_Ici ⟨le_rfl, hx.2⟩
    have k2 : Tendsto (fun y => 2 * K * ∫ t in x..y, ‖f t‖) (𝓝[Ici x] x) (𝓝 (2 * K * 0)) :=
      (k1.mono_left (nhdsWithin_le_of_mem mem)).const_mul _
    rw [mul_zero] at k2
    filter_upwards [mem, (tendsto_order.1 k2).2 c hc0] with y hy hyc
    rw [smul_zero, sub_zero]
    refine (key x hx' y hy).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul_of_nonneg_right hyc.le (sub_nonneg.mpr hy.1)
  have fin := constant_of_has_deriv_right_zero cont der b (right_mem_Icc.mpr hab)
  beta_reduce at fin
  rw [integral_same, sub_zero] at fin
  have r : ∫ t in a..b, (((μ' t : ℝ) : ℂ) * F t + ((μ t : ℝ) : ℂ) * f t) = ∫ t in a..b, g t := by rw [hgd]
  rw [r]
  linear_combination fin

/-! ### 2. 端点の評価 -/

/-- F が (0, δ] で局所絶対連続で、微分（ほとんど至るところ）が f（定義、積分の形） -/
def IsAC (δ : ℝ) (F f : ℝ → ℂ) : Prop :=
  ∀ a b, 0 < a → a ≤ b → b ≤ δ → IntervalIntegrable f volume a b ∧ F b - F a = ∫ t in a..b, f t

/-- 補題（中）：F′ + (σ/s)F = k なら b^σF(b) − a^σF(a) = ∫_a^b t^σ k(t) dt -/
theorem weight_ac {δ σ : ℝ} {F k : ℝ → ℂ} (h : IsAC δ F fun s => k s - ((σ / s : ℝ) : ℂ) * F s) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ δ) :
    ((b ^ σ : ℝ) : ℂ) * F b - ((a ^ σ : ℝ) : ℂ) * F a = ∫ t in a..b, ((t ^ σ : ℝ) : ℂ) * k t := by
  have pos : ∀ x ∈ Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  have m := mul_ac (F := F) (f := fun s => k s - ((σ / s : ℝ) : ℂ) * F s) (μ := fun t => t ^ σ) (μ' := fun t => σ * t ^ (σ - 1))
    hab (h a b ha hab hb).1 (fun x hx => by rw [← (h a x ha hx.1 (hx.2.trans hb)).2]; ring1)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (pos x hx).ne'))
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (pos x hx).ne'))
  beta_reduce at m
  rw [m]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have t0 : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos t ht).ne'
  beta_reduce
  rw [Real.rpow_sub_one (pos t ht).ne', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div]
  field_simp
  ring1

/-- 補題（中）：k が (0, δ) で可積分なら ∫₀^b ‖k‖ → 0（b → 0+） -/
theorem tail_small {δ : ℝ} (hδ : 0 < δ) {k : ℝ → ℂ} (hk : IntervalIntegrable k volume 0 δ) :
    Tendsto (fun b => ∫ t in (0 : ℝ)..b, ‖k t‖) (𝓝[>] 0) (𝓝 0) := by
  have c := continuousOn_primitive_interval' hk.norm left_mem_uIcc
  rw [uIcc_of_le hδ.le] at c
  have t : Tendsto (fun b => ∫ t in (0 : ℝ)..b, ‖k t‖) (𝓝[Icc 0 δ] 0) (𝓝 (∫ t in (0 : ℝ)..0, ‖k t‖)) := c 0 ⟨le_rfl, hδ.le⟩
  rw [integral_same] at t
  refine t.mono_left (nhdsWithin_le_of_mem ?_)
  exact mem_of_superset (Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hδ⟩ : (0 : ℝ) ∈ Ico 0 δ)) Ioo_subset_Icc_self

/-- 補題（中）：部分区間の積分は全体以下 -/
theorem part_le {δ : ℝ} {k : ℝ → ℂ} (hk : IntervalIntegrable k volume 0 δ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) :
    ∫ t in a..b, ‖k t‖ ≤ ∫ t in (0 : ℝ)..b, ‖k t‖ := by
  have h0 : 0 ≤ δ := ha.trans (hab.trans hb)
  have s : ∀ {x y : ℝ}, x ∈ Icc 0 δ → y ∈ Icc 0 δ → uIcc x y ⊆ uIcc 0 δ := fun hx hy =>
    uIcc_subset_uIcc (by rwa [uIcc_of_le h0]) (by rwa [uIcc_of_le h0])
  have m0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, h0⟩
  have ma : a ∈ Icc 0 δ := ⟨ha, hab.trans hb⟩
  have mb : b ∈ Icc 0 δ := ⟨ha.trans hab, hb⟩
  have e := integral_add_adjacent_intervals (hk.norm.mono_set (s m0 ma)) (hk.norm.mono_set (s ma mb))
  have p : 0 ≤ ∫ t in (0 : ℝ)..a, ‖k t‖ := integral_nonneg ha fun t _ => norm_nonneg _
  linarith

/-- 補題（重）：G′ − (κ/s)G = k、κ > 0、k は可積分なら G → 0（s → 0+） -/
theorem G_small {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) {G k : ℝ → ℂ} (hk : IntervalIntegrable k volume 0 δ)
    (h : IsAC δ G fun s => k s - ((-κ / s : ℝ) : ℂ) * G s) : Tendsto G (𝓝[>] 0) (𝓝 0) := by
  have bound : ∀ a b, 0 < a → a ≤ b → b ≤ δ → ‖G a‖ ≤ a ^ κ * (b ^ (-κ) * ‖G b‖) + ∫ t in (0 : ℝ)..b, ‖k t‖ := by
    intro a b ha hab hb
    have w := weight_ac h ha hab hb
    have b0 := ha.trans_le hab
    have kab : IntervalIntegrable k volume a b := hk.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hδ.le]; exact ⟨ha.le, hab.trans hb⟩) (by rw [uIcc_of_le hδ.le]; exact ⟨b0.le, hb⟩))
    have ea : a ^ κ * a ^ (-κ) = 1 := by rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    have eaC : ((a ^ κ : ℝ) : ℂ) * ((a ^ (-κ) : ℝ) : ℂ) = 1 := by exact_mod_cast ea
    have e : G a = ((a ^ κ : ℝ) : ℂ) * (((b ^ (-κ) : ℝ) : ℂ) * G b) - ∫ t in a..b, ((a ^ κ * t ^ (-κ) : ℝ) : ℂ) * k t := by
      have p : ∫ t in a..b, ((a ^ κ * t ^ (-κ) : ℝ) : ℂ) * k t = ((a ^ κ : ℝ) : ℂ) * ∫ t in a..b, ((t ^ (-κ) : ℝ) : ℂ) * k t := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ => ?_
        beta_reduce
        rw [Complex.ofReal_mul]
        ring1
      rw [p, ← w]
      linear_combination (-(G a)) * eaC
    have i : ‖∫ t in a..b, ((a ^ κ * t ^ (-κ) : ℝ) : ℂ) * k t‖ ≤ ∫ t in a..b, ‖k t‖ := by
      refine (norm_integral_le_of_norm_le (g := fun t => ‖k t‖) ?_ kab.norm).trans (le_of_eq (abs_of_nonneg
        (integral_nonneg hab fun t _ => norm_nonneg _)))
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hab] at ht
      have t0 : 0 < t := ha.trans ht.1
      have q : a ^ κ * t ^ (-κ) ≤ 1 := by
        rw [Real.rpow_neg t0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos t0 _)]
        exact Real.rpow_le_rpow ha.le ht.1.le hκ.le
      have q0 : 0 ≤ a ^ κ * t ^ (-κ) := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg t0.le _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q0]
      exact mul_le_of_le_one_left (norm_nonneg _) q
    have n1 : ‖((a ^ κ : ℝ) : ℂ) * (((b ^ (-κ) : ℝ) : ℂ) * G b)‖ = a ^ κ * (b ^ (-κ) * ‖G b‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha.le _), abs_of_nonneg (Real.rpow_nonneg b0.le _)]
    have fin : ‖G a‖ ≤ ‖((a ^ κ : ℝ) : ℂ) * (((b ^ (-κ) : ℝ) : ℂ) * G b)‖ + ‖∫ t in a..b, ((a ^ κ * t ^ (-κ) : ℝ) : ℂ) * k t‖ := by
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    rw [n1] at fin
    linarith [part_le hk ha.le hab hb]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun s => hc.trans_le (norm_nonneg _), fun c hc => ?_⟩
  have t := (tendsto_order.1 (tail_small hδ hk)).2 (c / 2) (half_pos hc)
  obtain ⟨b, hb1, hb2⟩ := (t.and (Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hδ⟩ : (0 : ℝ) ∈ Ico 0 δ))).exists
  have p : Tendsto (fun a : ℝ => a ^ κ * (b ^ (-κ) * ‖G b‖)) (𝓝[>] 0) (𝓝 (0 ^ κ * (b ^ (-κ) * ‖G b‖))) :=
    ((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  rw [Real.zero_rpow hκ.ne', zero_mul] at p
  filter_upwards [(tendsto_order.1 p).2 (c / 2) (half_pos hc), Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hb2.1⟩ : (0 : ℝ) ∈ Ico 0 b)]
    with a h1 h2
  linarith [bound a b h2.1 h2.2.le hb2.2.le]

/-- 補題（重）：F′ + (κ/s)F = k、κ ≥ 1/2、F ∈ L²、k は可積分なら ‖F(b)‖ ≤ ∫₀^b‖k‖ -/
theorem F_bound {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 / 2 ≤ κ) {F k : ℝ → ℂ} (hk : IntervalIntegrable k volume 0 δ)
    (hF2 : IntegrableOn (fun s => ‖F s‖ ^ 2) (Ioo 0 δ)) (h : IsAC δ F fun s => k s - ((κ / s : ℝ) : ℂ) * F s) {b : ℝ}
    (hb0 : 0 < b) (hb : b ≤ δ) : ‖F b‖ ≤ ∫ t in (0 : ℝ)..b, ‖k t‖ := by
  by_contra hn
  push_neg at hn
  have bk : 0 < b ^ κ := Real.rpow_pos_of_pos hb0 _
  obtain ⟨c, hc⟩ : ∃ c, c = b ^ κ * (‖F b‖ - ∫ t in (0 : ℝ)..b, ‖k t‖) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact mul_pos bk (sub_pos.mpr hn)
  have low : ∀ a, 0 < a → a ≤ b → c ≤ a ^ κ * ‖F a‖ := by
    intro a ha hab
    have w := weight_ac h ha hab hb
    have kab : IntervalIntegrable k volume a b := hk.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hδ.le]; exact ⟨ha.le, hab.trans hb⟩) (by rw [uIcc_of_le hδ.le]; exact ⟨hb0.le, hb⟩))
    have i : ‖∫ t in a..b, ((t ^ κ : ℝ) : ℂ) * k t‖ ≤ b ^ κ * ∫ t in a..b, ‖k t‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine (norm_integral_le_of_norm_le (g := fun t => b ^ κ * ‖k t‖) ?_ (kab.norm.const_mul _)).trans (le_of_eq (abs_of_nonneg
        (integral_nonneg hab fun t _ => mul_nonneg bk.le (norm_nonneg _))))
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hab] at ht
      have t0 : 0 < t := ha.trans ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg t0.le _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow t0.le ht.2 (by linarith)) (norm_nonneg _)
    have n : ∀ {x : ℝ}, 0 < x → ‖((x ^ κ : ℝ) : ℂ) * F x‖ = x ^ κ * ‖F x‖ := fun hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    have t : ‖((b ^ κ : ℝ) : ℂ) * F b‖ ≤ ‖((a ^ κ : ℝ) : ℂ) * F a‖ + ‖∫ t in a..b, ((t ^ κ : ℝ) : ℂ) * k t‖ := by
      rw [← w]
      exact norm_le_insert' _ _
    rw [n hb0, n ha] at t
    have m := mul_le_mul_of_nonneg_left (part_le hk ha.le hab hb) bk.le
    rw [hc, mul_sub]
    linarith
  -- 1/a が (0, m) で可積分になり矛盾
  obtain ⟨m, hm⟩ : ∃ m, m = min b 1 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min hb0 one_pos
  have mb : m ≤ b := by rw [hm]; exact min_le_left _ _
  have m1 : m ≤ 1 := by rw [hm]; exact min_le_right _ _
  have dom : IntegrableOn (fun a : ℝ => a⁻¹) (Ioo 0 m) := by
    refine Integrable.mono' (g := fun a => (c ^ 2)⁻¹ * ‖F a‖ ^ 2)
      ((hF2.mono_set (Ioo_subset_Ioo le_rfl (mb.trans hb))).const_mul _) measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun a ha => ?_)
    have a1 : a ≤ 1 := ha.2.le.trans m1
    have l := low a ha.1 (ha.2.le.trans mb)
    have ak : 0 < a ^ κ := Real.rpow_pos_of_pos ha.1 _
    have sqa : (a ^ κ) ^ 2 ≤ a := by
      have e : (a ^ κ) ^ 2 = a ^ (κ * 2) := by rw [Real.rpow_mul ha.1.le, Real.rpow_two]
      rw [e]
      have k := Real.rpow_le_rpow_of_exponent_ge ha.1 a1 (show (1 : ℝ) ≤ κ * 2 by linarith)
      rwa [Real.rpow_one] at k
    have s : c ^ 2 ≤ a * ‖F a‖ ^ 2 := by
      calc c ^ 2 ≤ (a ^ κ * ‖F a‖) ^ 2 := pow_le_pow_left c0.le l 2
        _ = (a ^ κ) ^ 2 * ‖F a‖ ^ 2 := by ring1
        _ ≤ a * ‖F a‖ ^ 2 := mul_le_mul_of_nonneg_right sqa (sq_nonneg _)
    beta_reduce
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha.1), inv_mul_eq_div, le_div_iff₀ (pow_pos c0 2), inv_mul_eq_div,
      div_le_iff₀ ha.1]
    linarith
  have ii : IntervalIntegrable (fun a : ℝ => a⁻¹) volume 0 m := (intervalIntegrable_iff_integrableOn_Ioo_of_le m0.le).mpr dom
  rcases intervalIntegrable_inv_iff.mp ii with h1 | h1
  · exact m0.ne h1
  · exact h1 left_mem_uIcc

/-! ### 3. 最大の定義域と境界形式 -/

/-- 有界な可測関数（定義） -/
def Bdd (δ : ℝ) (a : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable a (volume.restrict (Ioo 0 δ)) ∧ ∃ B, ∀ s ∈ Ioo 0 δ, ‖a s‖ ≤ B

/-- Dirac 作用素 H(F, G) = (−G′ + (κ/s + a)G + qF, F′ + (κ/s + a)F + pG) の最大の定義域：F, G と H(F, G) = (h₁, h₂) が
    L²(0, δ) に入り、F, G が局所絶対連続（定義） -/
structure MaxDom (δ κ : ℝ) (a p q F G h₁ h₂ : ℝ → ℂ) : Prop where
  F2 : Memℒp F 2 (volume.restrict (Ioo 0 δ))
  G2 : Memℒp G 2 (volume.restrict (Ioo 0 δ))
  h1 : Memℒp h₁ 2 (volume.restrict (Ioo 0 δ))
  h2 : Memℒp h₂ 2 (volume.restrict (Ioo 0 δ))
  acF : IsAC δ F fun s => h₂ s - (((κ / s : ℝ) : ℂ) + a s) * F s - p s * G s
  acG : IsAC δ G fun s => (((κ / s : ℝ) : ℂ) + a s) * G s + q s * F s - h₁ s

/-- 補題（軽）：L² なら L¹（長さが有限の区間） -/
theorem l2_l1 {δ : ℝ} {f : ℝ → ℂ} (h : Memℒp f 2 (volume.restrict (Ioo 0 δ))) : IntegrableOn f (Ioo 0 δ) :=
  memℒp_one_iff_integrable.mp (h.memℒp_of_exponent_le one_le_two)

/-- 補題（軽）：有界な関数 × L² は L¹ -/
theorem bdd_l1 {δ : ℝ} {a f : ℝ → ℂ} (ha : Bdd δ a) (h : Memℒp f 2 (volume.restrict (Ioo 0 δ))) :
    IntegrableOn (fun s => a s * f s) (Ioo 0 δ) := by
  obtain ⟨m, B, hB⟩ := ha
  exact Integrable.bdd_mul' (c := B) (l2_l1 h) m ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hB))

/-- 定理（重）：κ ≥ 1/2 なら、最大の定義域の元は端点で F → 0、G → 0。仮定：a, p, q は有界で可測 -/
theorem endpoint_zero {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 / 2 ≤ κ) {a p q F G h₁ h₂ : ℝ → ℂ} (ha : Bdd δ a) (hp : Bdd δ p)
    (hq : Bdd δ q) (h : MaxDom δ κ a p q F G h₁ h₂) : Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto G (𝓝[>] 0) (𝓝 0) := by
  have io : ∀ {f : ℝ → ℂ}, IntegrableOn f (Ioo 0 δ) → IntervalIntegrable f volume 0 δ := fun hf =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr hf
  constructor
  · have k : IntervalIntegrable (fun s => h₂ s - a s * F s - p s * G s) volume 0 δ :=
      ((io (l2_l1 h.h2)).sub (io (bdd_l1 ha h.F2))).sub (io (bdd_l1 hp h.G2))
    have e : (fun s => h₂ s - (((κ / s : ℝ) : ℂ) + a s) * F s - p s * G s)
        = fun s => (fun s => h₂ s - a s * F s - p s * G s) s - ((κ / s : ℝ) : ℂ) * F s := by
      funext s
      ring1
    have ac := h.acF
    rw [e] at ac
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ (tail_small hδ k)
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hδ⟩ : (0 : ℝ) ∈ Ico 0 δ)] with b hb
    exact F_bound hδ hκ k ((memℒp_two_iff_integrable_sq_norm h.F2.1).mp h.F2) ac hb.1 hb.2.le
  · have k : IntervalIntegrable (fun s => a s * G s + q s * F s - h₁ s) volume 0 δ :=
      ((io (bdd_l1 ha h.G2)).add (io (bdd_l1 hq h.F2))).sub (io (l2_l1 h.h1))
    have e : (fun s => (((κ / s : ℝ) : ℂ) + a s) * G s + q s * F s - h₁ s)
        = fun s => (fun s => a s * G s + q s * F s - h₁ s) s - ((-κ / s : ℝ) : ℂ) * G s := by
      funext s
      rw [neg_div, Complex.ofReal_neg]
      ring1
    have ac := h.acG
    rw [e] at ac
    exact G_small hδ (by linarith) k ac

/-- 端点 0 が limit point（定義）：最大の定義域のどの二つの元でも、境界形式 F₁G₂* − G₁F₂* が 0 に近づく -/
def LimitPointAt (δ κ : ℝ) (a p q : ℝ → ℂ) : Prop :=
  ∀ F₁ G₁ h₁ k₁ F₂ G₂ h₂ k₂ : ℝ → ℂ, MaxDom δ κ a p q F₁ G₁ h₁ k₁ → MaxDom δ κ a p q F₂ G₂ h₂ k₂ →
    Tendsto (fun s => F₁ s * (starRingEnd ℂ) (G₂ s) - G₁ s * (starRingEnd ℂ) (F₂ s)) (𝓝[>] 0) (𝓝 0)

/-- 定理（重）：κ ≥ 1/2 なら端点は limit point。仮定：a, p, q は有界で可測 -/
theorem limitPoint_of_half_le {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 / 2 ≤ κ) {a p q : ℝ → ℂ} (ha : Bdd δ a) (hp : Bdd δ p)
    (hq : Bdd δ q) : LimitPointAt δ κ a p q := by
  intro F₁ G₁ h₁ k₁ F₂ G₂ h₂ k₂ H₁ H₂
  obtain ⟨f1, g1⟩ := endpoint_zero hδ hκ ha hp hq H₁
  obtain ⟨f2, g2⟩ := endpoint_zero hδ hκ ha hp hq H₂
  have st : ∀ {f : ℝ → ℂ}, Tendsto f (𝓝[>] 0) (𝓝 0) → Tendsto (fun s => (starRingEnd ℂ) (f s)) (𝓝[>] 0) (𝓝 0) := fun {f} hf => by
    have k := (Complex.continuous_conj.tendsto 0).comp hf
    rwa [map_zero] at k
  have t := (f1.mul (st g2)).sub (g1.mul (st f2))
  rwa [mul_zero, sub_zero] at t

end CFT.LimitPoint
