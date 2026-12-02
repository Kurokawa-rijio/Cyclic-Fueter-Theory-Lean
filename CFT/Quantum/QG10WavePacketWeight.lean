/-
  QG10 つなぎ目の量子的な平滑化・第2段 (QG10-2) (2026-11-22 日中):
  重み w を波束から動的に決める

  命題帳 QG10: 滑らかな一つの形 — C¹ のつなぎ目を量子論で滑らかにする
  （条件5）。第1段 (QG10-1) では、古典のつなぎ目で ³R が帽子 6/ℓ² ↔
  首 2/ℓ² に跳ぶのに対し、二つの枝の重ね合わせの期待値
  ⟨³R⟩(w) = w·(6/ℓ²) + (1−w)·(2/ℓ²) = (2+4w)/ℓ² が w について連続で
  二つの古典値を真に単調に補間することを示した。残っていたのは重み w
  自体を波束から動的に決めること (QG10-2) で、この段はそれを形式化する。

  つなぎ目変数 y := ℓ²·³R をとる。古典値は y = 2 (首) と y = 6 (帽子)
  で、閾値はその中点 a = 4。波束は y の上のガウス波束で、密度は QG8 の
  |Ψ|² 密度と同じ形
    ρ(μ, σ, y) = (2πσ²)^(-1/2) · exp(−(y−μ)²/(2σ²))
  （μ は波束の中心＝平均の曲率値、σ > 0 は幅）。帽子の枝の重みは
    w(a, μ, σ) := ∫_{y > a} ρ(μ, σ, y) dy
  すなわち波束が閾値の帽子側にある Born 確率で、首の重みは補集合側の
  積分。示すこと:
  - 密度は正で可積分、全体の積分は 1（規格化）。
  - w は平行移動で中心の差だけに帰着する（shift）。
  - 0 < w < 1、w + w_neck = 1。
  - μ = a で w = 1/2、μ < a で w < 1/2、μ > a で w > 1/2。
  - w は μ について真に単調増加。
  - 組立て：⟨³R⟩(μ) = (2+4w)/ℓ² は μ について真に単調増加で、
    2/ℓ² < ⟨³R⟩ < 6/ℓ²、μ = 4 で ⟨³R⟩ = 4/ℓ²（中点）、
    μ < 4 で ⟨³R⟩ < 4/ℓ²、μ > 4 で ⟨³R⟩ > 4/ℓ²。
    すなわち波束の中心がつなぎ目を横切ると、期待値は首の古典値から
    帽子の古典値へ連続に移る。μ が η の関数なら（波束の運動）、
    μ(η) の単調性がそのまま ⟨³R⟩ の η についての単調性になる。

  sympy による照合: 規格化積分 1、w(μ=a) = 1/2、
  dw/dμ = (2πσ²)^(-1/2)·exp(−(a−μ)²/(2σ²)) > 0、
  数値例 (a=4, σ=1): μ=2 で w≈0.0228・⟨³R⟩≈2.091/ℓ²、
  μ=3 で w≈0.1587・⟨³R⟩≈2.635/ℓ²、μ=4 で w=0.5・⟨³R⟩=4/ℓ²、
  μ=5 で w≈0.8413・⟨³R⟩≈5.365/ℓ²、μ=6 で w≈0.9772・⟨³R⟩≈5.909/ℓ²。
  残り: μ(η) の動力学（つなぎ目変数の WDW 波束との接続）と
  振幅 e^{−ΔS} 自体の決定 (QG7c-3)。
  定理 27 件。
-/
import CFT.Quantum.QG10JunctionSmoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

open Real

namespace CFT.QG10

/-- つなぎ目変数 y = ℓ²·³R の上のガウス密度 (QG8 の |Ψ|² 密度と同じ形)。
    μ は波束の中心、σ > 0 は幅。 -/
noncomputable def qg10GaussDensity (μ σ : ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- 波束から決まる帽子の枝の重み: 密度が閾値 a より上にある確率。
    a = 4 は二つの古典値 2 (首) と 6 (帽子) の中点。 -/
noncomputable def qg10Weight (a μ σ : ℝ) : ℝ :=
  ∫ x in Set.Ioi a, qg10GaussDensity μ σ x

/-- 首の枝の重み (補集合側)。 -/
noncomputable def qg10WeightNeck (a μ σ : ℝ) : ℝ :=
  ∫ x in Set.Iic a, qg10GaussDensity μ σ x

/-- ガウス密度は非負 -/
theorem qg10_density_nonneg (μ σ : ℝ) (hσ : σ ≠ 0) (x : ℝ) :
    0 ≤ qg10GaussDensity μ σ x := by
  have hσ2 : (0:ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  unfold qg10GaussDensity
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hpos) _) (Real.exp_nonneg _)

/-- ガウス密度は真に正 -/
theorem qg10_density_pos (μ σ : ℝ) (hσ : σ ≠ 0) (x : ℝ) :
    0 < qg10GaussDensity μ σ x := by
  have hσ2 : (0:ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  unfold qg10GaussDensity
  exact mul_pos (Real.rpow_pos_of_pos hpos _) (Real.exp_pos _)

/-- ガウス密度の台は全体 -/
theorem qg10_density_support (μ σ : ℝ) (hσ : σ ≠ 0) :
    Function.support (qg10GaussDensity μ σ) = Set.univ := by
  ext x
  simp only [Function.mem_support, Set.mem_univ, iff_true]
  exact ne_of_gt (qg10_density_pos μ σ hσ x)

/-- ガウス密度は可積分（平行移動不変性による） -/
theorem qg10_density_integrable (μ σ : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (qg10GaussDensity μ σ) := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hexp : ∀ x : ℝ, -(x - μ) ^ 2 / (2 * σ ^ 2)
      = -(1 / (2 * σ ^ 2)) * (x - μ) ^ 2 := by
    intro x
    rw [div_eq_mul_inv, one_div]
    ring
  have hbase : MeasureTheory.Integrable
      (fun y : ℝ => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hshift : MeasureTheory.Integrable
      (fun x : ℝ => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * (x - μ) ^ 2)) := by
    have hcomp : (fun x : ℝ => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * (x - μ) ^ 2))
        = (fun y : ℝ => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) ∘ (fun x => x - μ) := by
      funext x
      rfl
    rw [hcomp]
    exact (MeasureTheory.measurePreserving_sub_right
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) μ).integrable_comp
      hbase.aestronglyMeasurable |>.mpr hbase
  have hfun : qg10GaussDensity μ σ
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * (x - μ) ^ 2) := by
    funext x
    unfold qg10GaussDensity
    rw [hexp x]
  rw [hfun]
  exact hshift

/-- ガウス密度の規格化: 全体の積分は 1 -/
theorem qg10_density_total (μ σ : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, qg10GaussDensity μ σ x = 1 := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hexp : ∀ x : ℝ, -(x - μ) ^ 2 / (2 * σ ^ 2)
      = -(1 / (2 * σ ^ 2)) * (x - μ) ^ 2 := by
    intro x
    rw [div_eq_mul_inv, one_div]
    ring
  have hfun : (fun x : ℝ => qg10GaussDensity μ σ x)
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * (x - μ) ^ 2) := by
    funext x
    unfold qg10GaussDensity
    rw [hexp x]
  rw [hfun]
  have hshift : (∫ x : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * (x - μ) ^ 2))
      = ∫ y : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) μ
  rw [hshift]
  have hsmul : (∫ y : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          ∫ y : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul
      ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
      (fun y : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))
  rw [hsmul, integral_gaussian (1 / (2 * σ ^ 2))]
  have hpb : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by
    field_simp
    ring
  rw [hpb, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]

/-- 密度の平行移動: 中心 μ の密度は中心 0 の密度の平行移動 -/
theorem qg10_density_shift (μ σ : ℝ) (x : ℝ) :
    qg10GaussDensity μ σ x = qg10GaussDensity 0 σ (x - μ) := by
  unfold qg10GaussDensity
  rw [sub_zero]

/-- 重みの平行移動: w(a, μ, σ) は中心 0 の密度の Ioi (a−μ) 上の積分。
    すなわち重みは閾値と波束の中心の差 a−μ だけで決まる。 -/
theorem qg10_weight_shift (a μ σ : ℝ) :
    qg10Weight a μ σ = ∫ x in Set.Ioi (a - μ), qg10GaussDensity 0 σ x := by
  unfold qg10Weight
  have hset : (∫ x in Set.Ioi a, qg10GaussDensity μ σ x)
      = ∫ x in Set.Ioi a, qg10GaussDensity 0 σ (x - μ) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    exact qg10_density_shift μ σ x
  rw [hset]
  have h1 : (∫ x in Set.Ioi a, qg10GaussDensity 0 σ (x - μ))
      = ∫ x, (Set.Ioi a).indicator (fun x => qg10GaussDensity 0 σ (x - μ)) x := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [h1]
  have h2 : (Set.Ioi a).indicator (fun x => qg10GaussDensity 0 σ (x - μ))
      = fun x => (Set.Ioi (a - μ)).indicator (qg10GaussDensity 0 σ) (x - μ) := by
    funext x
    by_cases hx : a < x
    · have hx' : a - μ < x - μ := sub_lt_sub_right hx μ
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hx')]
    · have hx' : ¬ (a - μ < x - μ) := fun hle => hx (by linarith)
      rw [Set.indicator_of_not_mem (Set.mem_Ioi.not.mpr hx),
        Set.indicator_of_not_mem (Set.mem_Ioi.not.mpr hx')]
  rw [h2]
  have h3 : (∫ x : ℝ, (Set.Ioi (a - μ)).indicator (qg10GaussDensity 0 σ) (x - μ))
      = ∫ x : ℝ, (Set.Ioi (a - μ)).indicator (qg10GaussDensity 0 σ) x :=
    MeasureTheory.integral_sub_right_eq_self _ μ
  rw [h3]
  rw [MeasureTheory.integral_indicator measurableSet_Ioi]

/-- 重みは非負 -/
theorem qg10_weight_nonneg (a μ σ : ℝ) (hσ : 0 < σ) :
    0 ≤ qg10Weight a μ σ := by
  unfold qg10Weight
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro x _
  exact qg10_density_nonneg μ σ (ne_of_gt hσ) x

/-- 重みは真に正 -/
theorem qg10_weight_pos (a μ σ : ℝ) (hσ : 0 < σ) :
    0 < qg10Weight a μ σ := by
  rw [qg10_weight_shift]
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => qg10_density_nonneg 0 σ (ne_of_gt hσ) x)
    ((qg10_density_integrable 0 σ hσ).integrableOn)]
  rw [qg10_density_support 0 σ (ne_of_gt hσ), Set.univ_inter, Real.volume_Ioi]
  exact lt_of_lt_of_le one_pos le_top

/-- 首の枝の重みも真に正 -/
theorem qg10_weight_neck_pos (a μ σ : ℝ) (hσ : 0 < σ) :
    0 < qg10WeightNeck a μ σ := by
  unfold qg10WeightNeck
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => qg10_density_nonneg μ σ (ne_of_gt hσ) x)
    ((qg10_density_integrable μ σ hσ).integrableOn)]
  rw [qg10_density_support μ σ (ne_of_gt hσ), Set.univ_inter, Real.volume_Iic]
  exact lt_of_lt_of_le one_pos le_top

/-- 二つの枝の重みの和は 1（Born 則の形） -/
theorem qg10_weight_add_neck (a μ σ : ℝ) (hσ : 0 < σ) :
    qg10Weight a μ σ + qg10WeightNeck a μ σ = 1 := by
  unfold qg10Weight qg10WeightNeck
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi a) measurableSet_Ioi
    (qg10_density_integrable μ σ hσ)
  rw [Set.compl_Ioi] at hsplit
  rw [hsplit, qg10_density_total μ σ hσ]

/-- 重みは 1 より真に小さい -/
theorem qg10_weight_lt_one (a μ σ : ℝ) (hσ : 0 < σ) :
    qg10Weight a μ σ < 1 := by
  have hsum := qg10_weight_add_neck a μ σ hσ
  have hpos := qg10_weight_neck_pos a μ σ hσ
  linarith

/-- Ioi 上の積分の分割：下限を下げると区間の分だけ増える -/
theorem qg10_density_Ioi_split (b₁ b₂ σ : ℝ) (hσ : 0 < σ) (h : b₁ ≤ b₂) :
    (∫ x in Set.Ioi b₁, qg10GaussDensity 0 σ x)
      = (∫ x in Set.Ioc b₁ b₂, qg10GaussDensity 0 σ x)
        + ∫ x in Set.Ioi b₂, qg10GaussDensity 0 σ x := by
  have hunion : Set.Ioc b₁ b₂ ∪ Set.Ioi b₂ = Set.Ioi b₁ :=
    Set.Ioc_union_Ioi_eq_Ioi h
  have hdisj : Disjoint (Set.Ioc b₁ b₂) (Set.Ioi b₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_Ioc] at hx1
    rw [Set.mem_Ioi] at hx2
    exact (not_lt_of_ge hx1.2) hx2
  rw [← hunion]
  exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    ((qg10_density_integrable 0 σ hσ).integrableOn)
    ((qg10_density_integrable 0 σ hσ).integrableOn)

/-- 区間上の密度の積分は真に正 -/
theorem qg10_density_Ioc_pos (b₁ b₂ σ : ℝ) (hσ : 0 < σ) (h : b₁ < b₂) :
    0 < ∫ x in Set.Ioc b₁ b₂, qg10GaussDensity 0 σ x := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => qg10_density_nonneg 0 σ (ne_of_gt hσ) x)
    ((qg10_density_integrable 0 σ hσ).integrableOn)]
  rw [qg10_density_support 0 σ (ne_of_gt hσ), Set.univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

/-- 波束の中心が閾値の上にあるとき重みはちょうど 1/2 -/
theorem qg10_weight_half_at_threshold (a σ : ℝ) (hσ : 0 < σ) :
    qg10Weight a a σ = 1 / 2 := by
  rw [qg10_weight_shift, sub_self]
  have hsym : (∫ x in Set.Ioi (0:ℝ), qg10GaussDensity 0 σ x)
      = ∫ x in Set.Iic (0:ℝ), qg10GaussDensity 0 σ x := by
    have h := integral_comp_neg_Ioi (0:ℝ) (qg10GaussDensity 0 σ)
    rw [neg_zero] at h
    have heven : (fun x : ℝ => qg10GaussDensity 0 σ (-x)) = qg10GaussDensity 0 σ := by
      funext x
      unfold qg10GaussDensity
      rw [sub_zero, sub_zero, neg_sq]
    rw [heven] at h
    exact h
  have hsum : (∫ x in Set.Ioi (0:ℝ), qg10GaussDensity 0 σ x)
      + (∫ x in Set.Iic (0:ℝ), qg10GaussDensity 0 σ x) = 1 := by
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0:ℝ)) measurableSet_Ioi
      (qg10_density_integrable 0 σ hσ)
    rw [Set.compl_Ioi] at hsplit
    rw [hsplit, qg10_density_total 0 σ hσ]
  linarith

/-- 波束の中心が閾値より下なら重みは 1/2 より小さい -/
theorem qg10_weight_lt_half (a μ σ : ℝ) (hσ : 0 < σ) (hμ : μ < a) :
    qg10Weight a μ σ < 1 / 2 := by
  rw [qg10_weight_shift]
  have hb : (0:ℝ) < a - μ := sub_pos.mpr hμ
  have hsplit := qg10_density_Ioi_split 0 (a - μ) σ hσ (le_of_lt hb)
  have hhalf : (∫ x in Set.Ioi (0:ℝ), qg10GaussDensity 0 σ x) = 1 / 2 := by
    have h0 := qg10_weight_half_at_threshold 0 σ hσ
    rw [qg10_weight_shift] at h0
    simpa using h0
  have hpos := qg10_density_Ioc_pos 0 (a - μ) σ hσ hb
  linarith

/-- 波束の中心が閾値より上なら重みは 1/2 より大きい -/
theorem qg10_weight_gt_half (a μ σ : ℝ) (hσ : 0 < σ) (hμ : a < μ) :
    1 / 2 < qg10Weight a μ σ := by
  rw [qg10_weight_shift]
  have hb : a - μ < (0:ℝ) := sub_neg.mpr hμ
  have hsplit := qg10_density_Ioi_split (a - μ) 0 σ hσ (le_of_lt hb)
  have hhalf : (∫ x in Set.Ioi (0:ℝ), qg10GaussDensity 0 σ x) = 1 / 2 := by
    have h0 := qg10_weight_half_at_threshold 0 σ hσ
    rw [qg10_weight_shift] at h0
    simpa using h0
  have hpos := qg10_density_Ioc_pos (a - μ) 0 σ hσ hb
  linarith

/-- 重みは波束の中心について真に単調増加 -/
theorem qg10_weight_strictMono (a σ : ℝ) (hσ : 0 < σ) :
    StrictMono fun μ => qg10Weight a μ σ := by
  intro μ₁ μ₂ hμ
  show qg10Weight a μ₁ σ < qg10Weight a μ₂ σ
  rw [qg10_weight_shift, qg10_weight_shift]
  have hb : a - μ₂ < a - μ₁ := by linarith
  have hsplit := qg10_density_Ioi_split (a - μ₂) (a - μ₁) σ hσ (le_of_lt hb)
  have hpos := qg10_density_Ioc_pos (a - μ₂) (a - μ₁) σ hσ hb
  linarith

/-- 期待値の閉形式（波束の重み版） -/
theorem qg10_exp_weight_eq (l μ σ : ℝ) :
    qg10R3Exp l (qg10Weight 4 μ σ) = (2 + 4 * qg10Weight 4 μ σ) / l ^ 2 :=
  qg10_exp_eq l _

/-- 期待値は波束の中心について真に単調増加 -/
theorem qg10_exp_weight_strictMono (l σ : ℝ) (hl : 0 < l) (hσ : 0 < σ) :
    StrictMono fun μ => qg10R3Exp l (qg10Weight 4 μ σ) :=
  (qg10_exp_strictMono l hl).comp (qg10_weight_strictMono 4 σ hσ)

/-- 期待値は二つの古典値の真の間にある -/
theorem qg10_exp_weight_between (l μ σ : ℝ) (hl : 0 < l) (hσ : 0 < σ) :
    2 / l ^ 2 < qg10R3Exp l (qg10Weight 4 μ σ) ∧
      qg10R3Exp l (qg10Weight 4 μ σ) < 6 / l ^ 2 :=
  qg10_exp_between l hl _ (qg10_weight_pos 4 μ σ hσ) (qg10_weight_lt_one 4 μ σ hσ)

/-- 波束の中心が閾値（中点）のとき期待値は中点 4/ℓ² -/
theorem qg10_exp_weight_at_threshold (l σ : ℝ) (hσ : 0 < σ) :
    qg10R3Exp l (qg10Weight 4 4 σ) = 4 / l ^ 2 := by
  rw [qg10_exp_eq, qg10_weight_half_at_threshold 4 σ hσ]
  norm_num

/-- 波束の中心が閾値より下なら期待値は中点より小さい -/
theorem qg10_exp_weight_lt_mid (l μ σ : ℝ) (hl : 0 < l) (hσ : 0 < σ) (hμ : μ < 4) :
    qg10R3Exp l (qg10Weight 4 μ σ) < 4 / l ^ 2 := by
  rw [qg10_exp_eq]
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hl2]
  have hlt := qg10_weight_lt_half 4 μ σ hσ hμ
  linarith

/-- 波束の中心が閾値より上なら期待値は中点より大きい -/
theorem qg10_exp_weight_gt_mid (l μ σ : ℝ) (hl : 0 < l) (hσ : 0 < σ) (hμ : 4 < μ) :
    4 / l ^ 2 < qg10R3Exp l (qg10Weight 4 μ σ) := by
  rw [qg10_exp_eq]
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hl2]
  have hgt := qg10_weight_gt_half 4 μ σ hσ hμ
  linarith

/-- Born 則の形：期待値は二つの枝の古典値の重みつき和 -/
theorem qg10_exp_weight_born (l μ σ : ℝ) (hσ : 0 < σ) :
    qg10WeightNeck 4 μ σ * (2 / l ^ 2) + qg10Weight 4 μ σ * (6 / l ^ 2)
      = qg10R3Exp l (qg10Weight 4 μ σ) := by
  have hsum := qg10_weight_add_neck 4 μ σ hσ
  rw [qg10_exp_eq]
  have hw : qg10WeightNeck 4 μ σ = 1 - qg10Weight 4 μ σ := by linarith
  rw [hw]
  ring

/-- QG10-2 のまとめ：重みは (0, 1) の中で波束の中心とともに動き、
    期待値は二つの古典値の間を真に単調に補間し、中心が中点のとき中点の値をとる -/
theorem qg10_weight_summary (l μ σ : ℝ) (hl : 0 < l) (hσ : 0 < σ) :
    0 < qg10Weight 4 μ σ ∧ qg10Weight 4 μ σ < 1 ∧
      2 / l ^ 2 < qg10R3Exp l (qg10Weight 4 μ σ) ∧
        qg10R3Exp l (qg10Weight 4 μ σ) < 6 / l ^ 2 ∧
          (μ = 4 → qg10R3Exp l (qg10Weight 4 μ σ) = 4 / l ^ 2) := by
  refine ⟨qg10_weight_pos 4 μ σ hσ, qg10_weight_lt_one 4 μ σ hσ, ?_, ?_, ?_⟩
  · exact (qg10_exp_weight_between l μ σ hl hσ).1
  · exact (qg10_exp_weight_between l μ σ hl hσ).2
  · intro hμ
    rw [hμ]
    exact qg10_exp_weight_at_threshold l σ hσ

/-- 動的な版：波束の中心 μ(η) が η について単調なら、期待値も η について単調 -/
theorem qg10_exp_weight_dyn_mono (l σ : ℝ) (hl : 0 < l) (hσ : 0 < σ)
    (μ : ℝ → ℝ) (hμ : StrictMono μ) :
    StrictMono fun η => qg10R3Exp l (qg10Weight 4 (μ η) σ) :=
  (qg10_exp_weight_strictMono l σ hl hσ).comp hμ

end CFT.QG10
