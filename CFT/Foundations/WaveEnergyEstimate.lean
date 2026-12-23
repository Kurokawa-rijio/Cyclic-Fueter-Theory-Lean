import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# 1 次元波動方程式のエネルギー評価

区間 `[a, b]` 上の 1 次元波動方程式

  `u_tt - u_xx + c(x,t) u = F(x,t)`

の古典解に対するエネルギー法の基礎を与える。エネルギーは

  `E(t) = ∫ x in a..b, ((u_t t x)^2 + (u_x t x)^2 + (u t x)^2) / 2`

である。内容は次の通り。

* 偏微分は座標直線に沿う `deriv` として定義し、混合偏微分の交換は
  仮定として明示する (`ClassicalSolution.mixed`)。
* エネルギーの微分公式: 境界項 `[u_t u_x]_a^b` と源の項
  `∫ u_t (F + (1 - c) u)` を明示する。積分下の微分は、エネルギー密度の
  時間微分の同時連続性と支配収束型の補題から証明する。
* 境界項が非正であるという仮定のもとでの Gronwall 型評価
  `E(t) ≤ exp((C+2) t) (E(0) + ∫ s in 0..t, (1/2) ∫ x in a..b, (F s x)^2)`。
  ここで `C` は係数 `c` の一様な bound である。
* 同じ初期データと同じ源を持つ 2 解の一意性。差も同じ型の方程式の
  古典解であること (`ClassicalSolution.sub`) を通じて示す。
* 初期データと源への連続依存性: 差のエネルギーが、初期時刻の差の
  エネルギーと源の差の寄与で抑えられる。

境界項の符号の仮定は、Dirichlet 条件 (`u_t = 0` が両端で成り立つ) や
Neumann 条件 (`u_x = 0` が両端で成り立つ) の場合に境界項が消えること
から供給される (`boundaryTerm_eq_zero_of_dirichlet`,
`boundaryTerm_eq_zero_of_neumann`)。
-/

open Set intervalIntegral MeasureTheory Filter
open scoped Topology

namespace CFT.WaveEnergyEstimate

/-! ## 偏微分とエネルギー -/

/-- 時間方向の偏微分: 直線 `s ↦ u s x` に沿う微分。 -/
noncomputable def partialT (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t

/-- 空間方向の偏微分: 直線 `y ↦ u t y` に沿う微分。 -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y => u t y) x

/-- 時間方向の 2 階偏微分 `u_tt`。 -/
noncomputable def partialTT (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => partialT u s x) t

/-- 空間方向の 2 階偏微分 `u_xx`。 -/
noncomputable def partialXX (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y => partialX u t y) x

/-- 混合偏微分 `u_xt`: まず `x` で微分し、次に `t` で微分する。 -/
noncomputable def partialTX (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => partialX u s x) t

/-- 混合偏微分 `u_tx`: まず `t` で微分し、次に `x` で微分する。 -/
noncomputable def partialXT (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y => partialT u t y) x

/-- エネルギー密度 `((u_t)^2 + (u_x)^2 + u^2) / 2`。 -/
noncomputable def energyDensity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ((partialT u t x) ^ 2 + (partialX u t x) ^ 2 + (u t x) ^ 2) / 2

/-- エネルギー密度の時間微分
    `u_t u_tt + u_x u_xt + u u_t`。 -/
noncomputable def densityDeriv (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  partialT u t x * partialTT u t x + partialX u t x * partialTX u t x
    + u t x * partialT u t x

/-- 区間 `[a, b]` 上のエネルギー `E(t)`。 -/
noncomputable def energy (u : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  ∫ x in a..b, energyDensity u t x

/-- エネルギーの微分公式に現れる境界項 `[u_t u_x]_a^b`。 -/
noncomputable def boundaryTerm (u : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  partialT u t b * partialX u t b - partialT u t a * partialX u t a

/-- 源の寄与 `(1/2) ∫ (F t x)^2 dx`。 -/
noncomputable def sourceEnergy (F : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  ∫ x in a..b, (F t x) ^ 2 / 2

/-- エネルギー密度は非負である。 -/
theorem energyDensity_nonneg (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    0 ≤ energyDensity u t x := by
  unfold energyDensity
  positivity

/-- `a ≤ b` のときエネルギーは非負である。 -/
theorem energy_nonneg {u : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ energy u a b t :=
  intervalIntegral.integral_nonneg hab
    (fun x _ => energyDensity_nonneg u t x)

/-- `a ≤ b` のとき源の寄与は非負である。 -/
theorem sourceEnergy_nonneg {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ sourceEnergy F a b t :=
  intervalIntegral.integral_nonneg hab (fun x _ => by positivity)

/-! ## 同時連続性に関する補助補題 -/

/-- 同時連続な 2 変数関数の、第一変数を固定した切り口は連続である。 -/
theorem continuous_slice_right {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous fun x => g t x :=
  hg.comp (continuous_const.prod_mk continuous_id)

/-- 同時連続な 2 変数関数の、第二変数を固定した切り口は連続である。 -/
theorem continuous_slice_left {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (x : ℝ) :
    Continuous fun t => g t x :=
  hg.comp (continuous_id.prod_mk continuous_const)

/-- 同時連続関数の和は同時連続である。 -/
theorem continuous_uncurry_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x => f t x + g t x) :=
  hf.add hg

/-- 同時連続関数の差は同時連続である。 -/
theorem continuous_uncurry_sub {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x => f t x - g t x) :=
  hf.sub hg

/-- 同時連続関数の積は同時連続である。 -/
theorem continuous_uncurry_mul {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x => f t x * g t x) :=
  hf.mul hg

/-- 同時連続関数の 2 乗は同時連続である。 -/
theorem continuous_uncurry_sq {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun t x => (f t x) ^ 2) :=
  hf.pow 2

/-- 定数関数は同時連続である。 -/
theorem continuous_uncurry_const (r : ℝ) :
    Continuous (Function.uncurry fun (_ _ : ℝ) => r) :=
  continuous_const

/-! ## 古典解 -/

/-- 波動方程式 `u_tt - u_xx + c u = F` の古典解。
    `u` および 1 階・2 階の偏微分 (混合偏微分を含む) の同時連続性、
    座標直線に沿う微分可能性、混合偏微分の交換、方程式そのもの、
    係数 `c` の一様な bound を明示する。 -/
structure ClassicalSolution (a b : ℝ) (c F u : ℝ → ℝ → ℝ) : Prop where
  /-- 区間の向き。 -/
  hab : a ≤ b
  /-- `u` の同時連続性。 -/
  cont_u : Continuous (Function.uncurry u)
  /-- `u_t` の同時連続性。 -/
  cont_t : Continuous (Function.uncurry (partialT u))
  /-- `u_x` の同時連続性。 -/
  cont_x : Continuous (Function.uncurry (partialX u))
  /-- `u_tt` の同時連続性。 -/
  cont_tt : Continuous (Function.uncurry (partialTT u))
  /-- `u_xx` の同時連続性。 -/
  cont_xx : Continuous (Function.uncurry (partialXX u))
  /-- `u_xt` の同時連続性。 -/
  cont_tx : Continuous (Function.uncurry (partialTX u))
  /-- `u_tx` の同時連続性。 -/
  cont_xt : Continuous (Function.uncurry (partialXT u))
  /-- 係数 `c` の同時連続性。 -/
  cont_c : Continuous (Function.uncurry c)
  /-- 源 `F` の同時連続性。 -/
  cont_F : Continuous (Function.uncurry F)
  /-- `u` の時間方向の微分可能性。 -/
  diff_t : ∀ t x, HasDerivAt (fun s => u s x) (partialT u t x) t
  /-- `u_t` の時間方向の微分可能性。 -/
  diff_t_t : ∀ t x, HasDerivAt (fun s => partialT u s x) (partialTT u t x) t
  /-- `u_x` の時間方向の微分可能性。 -/
  diff_t_x : ∀ t x, HasDerivAt (fun s => partialX u s x) (partialTX u t x) t
  /-- `u` の空間方向の微分可能性。 -/
  diff_x : ∀ t x, HasDerivAt (fun y => u t y) (partialX u t x) x
  /-- `u_x` の空間方向の微分可能性。 -/
  diff_x_x : ∀ t x, HasDerivAt (fun y => partialX u t y) (partialXX u t x) x
  /-- `u_t` の空間方向の微分可能性。 -/
  diff_x_t : ∀ t x, HasDerivAt (fun y => partialT u t y) (partialXT u t x) x
  /-- 混合偏微分の交換 `u_xt = u_tx`。 -/
  mixed : ∀ t x, partialTX u t x = partialXT u t x
  /-- 方程式 `u_tt - u_xx + c u = F`。 -/
  pde : ∀ t x, partialTT u t x - partialXX u t x + c t x * u t x = F t x
  /-- 係数 `c` は一様に有界である。 -/
  c_bound : ∃ C, 0 ≤ C ∧ ∀ t x, |c t x| ≤ C

namespace ClassicalSolution

variable {a b : ℝ} {c F u : ℝ → ℝ → ℝ} (hu : ClassicalSolution a b c F u)
include hu

/-- エネルギー密度の同時連続性。 -/
theorem continuous_energyDensity :
    Continuous (Function.uncurry (energyDensity u)) := by
  show Continuous (Function.uncurry fun t x =>
    ((partialT u t x) ^ 2 + (partialX u t x) ^ 2 + (u t x) ^ 2) / 2)
  exact ((continuous_uncurry_add
    (continuous_uncurry_add (continuous_uncurry_sq hu.cont_t)
      (continuous_uncurry_sq hu.cont_x))
    (continuous_uncurry_sq hu.cont_u))).div_const 2

/-- エネルギー密度の時間微分の同時連続性。 -/
theorem continuous_densityDeriv :
    Continuous (Function.uncurry (densityDeriv u)) := by
  show Continuous (Function.uncurry fun t x =>
    partialT u t x * partialTT u t x + partialX u t x * partialTX u t x
      + u t x * partialT u t x)
  exact continuous_uncurry_add
    (continuous_uncurry_add (continuous_uncurry_mul hu.cont_t hu.cont_tt)
      (continuous_uncurry_mul hu.cont_x hu.cont_tx))
    (continuous_uncurry_mul hu.cont_u hu.cont_t)

/-- 源の項の被積分関数 `u_t (F + (1 - c) u)` の同時連続性。 -/
theorem continuous_sourceIntegrand :
    Continuous (Function.uncurry fun t x =>
      partialT u t x * (F t x + (1 - c t x) * u t x)) :=
  continuous_uncurry_mul hu.cont_t
    (continuous_uncurry_add hu.cont_F
      (continuous_uncurry_mul
        (continuous_uncurry_sub (continuous_uncurry_const 1) hu.cont_c)
        hu.cont_u))

/-- 各点でのエネルギー密度の時間微分。 -/
theorem hasDerivAt_energyDensity (t x : ℝ) :
    HasDerivAt (fun s => energyDensity u s x) (densityDeriv u t x) t := by
  have h := ((((hu.diff_t_t t x).pow 2).add ((hu.diff_t_x t x).pow 2)).add
    ((hu.diff_t t x).pow 2)).div_const 2
  exact h.congr_deriv (by unfold densityDeriv; ring)

/-- 積分下の微分: エネルギーの微分は密度の時間微分の積分である。
    密度の時間微分が同時連続であることから、コンパクトな長方形上で
    一様な bound が取れ、支配収束型の補題が適用できる。 -/
theorem hasDerivAt_energy_integral (t : ℝ) :
    HasDerivAt (energy u a b) (∫ x in a..b, densityDeriv u t x) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc a b)
    hu.continuous_densityDeriv.continuousOn
  show HasDerivAt (fun s => ∫ x in a..b, energyDensity u s x)
    (∫ x in a..b, densityDeriv u t x) t
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (bound := fun _ => M) (ε := (1 : ℝ)) one_pos
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · -- 被積分関数の可測性
    exact Filter.Eventually.of_forall fun s =>
      (continuous_slice_right hu.continuous_energyDensity s).aestronglyMeasurable
  · -- `t` における可積分性
    exact (continuous_slice_right hu.continuous_energyDensity t).intervalIntegrable a b
  · -- 微分の可測性
    exact (continuous_slice_right hu.continuous_densityDeriv t).aestronglyMeasurable
  · -- 微分の一様な bound
    refine Filter.Eventually.of_forall fun x hx s hs => ?_
    rw [Set.uIoc_of_le hu.hab] at hx
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
    have hsIcc : s ∈ Set.Icc (t - 1) (t + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
      constructor <;> linarith [abs_lt.mp hs |>.1, abs_lt.mp hs |>.2]
    exact hM (s, x) ⟨hsIcc, hxIcc⟩
  · -- bound の可積分性
    exact intervalIntegrable_const
  · -- 各点での微分可能性
    exact Filter.Eventually.of_forall fun x _ s _ =>
      hu.hasDerivAt_energyDensity s x

/-- 部分積分による恒等式: 密度の時間微分の積分は、境界項と源の項の
    積分の和に等しい。方程式から `u_tt = u_xx + F - c u` と書き換え、
    `∫ u_x u_tx = [u_t u_x]_a^b - ∫ u_xx u_t` (混合偏微分の交換を用いる)
    と組み合わせる。 -/
theorem integral_densityDeriv_eq (t : ℝ) :
    (∫ x in a..b, densityDeriv u t x)
      = boundaryTerm u a b t
        + ∫ x in a..b, partialT u t x * (F t x + (1 - c t x) * u t x) := by
  -- 可積分性 (切り口の連続性から)
  have hint_density : IntervalIntegrable (fun x => densityDeriv u t x)
      MeasureTheory.volume a b :=
    (continuous_slice_right hu.continuous_densityDeriv t).intervalIntegrable a b
  have hint_source : IntervalIntegrable
      (fun x => partialT u t x * (F t x + (1 - c t x) * u t x))
      MeasureTheory.volume a b :=
    (continuous_slice_right hu.continuous_sourceIntegrand t).intervalIntegrable a b
  have hint_cross : IntervalIntegrable (fun x => partialX u t x * partialXT u t x)
      MeasureTheory.volume a b :=
    (continuous_slice_right (continuous_uncurry_mul hu.cont_x hu.cont_xt) t).intervalIntegrable a b
  have hint_xx_t : IntervalIntegrable (fun x => partialXX u t x * partialT u t x)
      MeasureTheory.volume a b :=
    (continuous_slice_right (continuous_uncurry_mul hu.cont_xx hu.cont_t) t).intervalIntegrable a b
  have hint_t_xx : IntervalIntegrable (fun x => partialT u t x * partialXX u t x)
      MeasureTheory.volume a b :=
    (continuous_slice_right (continuous_uncurry_mul hu.cont_t hu.cont_xx) t).intervalIntegrable a b
  -- 密度の時間微分の分解
  have hdecomp : (∫ x in a..b, densityDeriv u t x)
      = (∫ x in a..b, partialX u t x * partialXT u t x)
        + ((∫ x in a..b, partialT u t x * partialXX u t x)
          + ∫ x in a..b, partialT u t x * (F t x + (1 - c t x) * u t x)) := by
    rw [← intervalIntegral.integral_add hint_t_xx hint_source,
      ← intervalIntegral.integral_add hint_cross
        (hint_t_xx.add hint_source)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hutt : partialTT u t x
        = partialXX u t x + F t x - c t x * u t x := by
      linarith [hu.pde t x]
    unfold densityDeriv
    rw [hu.mixed t x, hutt]
    ring
  -- 部分積分
  have hibp : (∫ x in a..b, partialX u t x * partialXT u t x)
      = boundaryTerm u a b t
        - ∫ x in a..b, partialXX u t x * partialT u t x := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => partialX u t x) (v := fun x => partialT u t x)
      (u' := fun x => partialXX u t x) (v' := fun x => partialXT u t x)
      (fun x _ => hu.diff_x_x t x) (fun x _ => hu.diff_x_t t x)
      ((continuous_slice_right hu.cont_xx t).intervalIntegrable a b)
      ((continuous_slice_right hu.cont_xt t).intervalIntegrable a b)
    unfold boundaryTerm
    rw [mul_comm (partialT u t b) (partialX u t b),
      mul_comm (partialT u t a) (partialX u t a)]
    exact h
  -- `u_t u_xx` と `u_xx u_t` の積分は等しい
  have hcomm : (∫ x in a..b, partialT u t x * partialXX u t x)
      = ∫ x in a..b, partialXX u t x * partialT u t x :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  linarith [hdecomp, hibp, hcomm]

/-- エネルギーの微分公式。 -/
theorem energy_hasDerivAt (t : ℝ) :
    HasDerivAt (energy u a b)
      (boundaryTerm u a b t
        + ∫ x in a..b, partialT u t x * (F t x + (1 - c t x) * u t x)) t :=
  (hu.hasDerivAt_energy_integral t).congr_deriv (hu.integral_densityDeriv_eq t)

/-- 境界項は `t` の連続関数である。 -/
theorem continuous_boundaryTerm :
    Continuous fun t => boundaryTerm u a b t := by
  unfold boundaryTerm
  exact ((continuous_slice_left hu.cont_t b).mul
    (continuous_slice_left hu.cont_x b)).sub
    ((continuous_slice_left hu.cont_t a).mul
      (continuous_slice_left hu.cont_x a))

/-- 源の項の積分は `t` の連続関数である。 -/
theorem continuous_sourceIntegral :
    Continuous fun t =>
      ∫ x in a..b, partialT u t x * (F t x + (1 - c t x) * u t x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hu.continuous_sourceIntegrand a b

/-- 源の寄与は `t` の連続関数である。 -/
theorem continuous_sourceEnergy :
    Continuous fun t => sourceEnergy F a b t := by
  unfold sourceEnergy
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  exact (continuous_uncurry_sq hu.cont_F).div_const 2

end ClassicalSolution

/-! ## 境界項が消える場合 -/

/-- Dirichlet 条件 (`u_t` が両端で消える) のもとで境界項は消える。 -/
theorem boundaryTerm_eq_zero_of_dirichlet {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ha : partialT u t a = 0) (hb : partialT u t b = 0) :
    boundaryTerm u a b t = 0 := by
  unfold boundaryTerm
  rw [ha, hb]
  ring

/-- Neumann 条件 (`u_x` が両端で消える) のもとで境界項は消える。 -/
theorem boundaryTerm_eq_zero_of_neumann {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ha : partialX u t a = 0) (hb : partialX u t b = 0) :
    boundaryTerm u a b t = 0 := by
  unfold boundaryTerm
  rw [ha, hb]
  ring

/-! ## Gronwall 型の評価 -/

/-- 1 変数の Gronwall 型評価: 微分可能な `E` が
    `E' t ≤ K * E t + g t` (`K ≥ 0`, `g ≥ 0`, `g` 連続) をみたせば、
    `t ≥ 0` に対して `E t ≤ exp (K * t) * (E 0 + ∫ s in 0..t, g s)`。
    積分因子 `exp (-K t)` を掛けて基本定理を適用する。 -/
theorem gronwall_le_of_hasDerivAt_le {E E' g : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hderiv : ∀ t, HasDerivAt E (E' t) t)
    (hE'cont : Continuous E')
    (hgcont : Continuous g)
    (hg : ∀ t, 0 ≤ g t)
    (hbound : ∀ t, E' t ≤ K * E t + g t)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ Real.exp (K * t) * (E 0 + ∫ s in (0 : ℝ)..t, g s) := by
  have hEcont : Continuous E :=
    continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  -- 積分因子を掛けた関数の微分
  have hφderiv : ∀ s, HasDerivAt (fun s => Real.exp (-K * s) * E s)
      (Real.exp (-K * s) * (E' s - K * E s)) s := by
    intro s
    have hexp : HasDerivAt (fun s => Real.exp (-K * s))
        (Real.exp (-K * s) * (-K)) s := by
      have h := (Real.hasDerivAt_exp (-K * s)).comp s
        ((hasDerivAt_id s).const_mul (-K))
      exact h.congr_deriv (by ring)
    exact (hexp.mul (hderiv s)).congr_deriv (by ring)
  have hφ'cont : Continuous fun s => Real.exp (-K * s) * (E' s - K * E s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hE'cont.sub (continuous_const.mul hEcont))
  -- 基本定理
  have hFTC : (∫ s in (0 : ℝ)..t, Real.exp (-K * s) * (E' s - K * E s))
      = Real.exp (-K * t) * E t - Real.exp (-K * (0 : ℝ)) * E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hφderiv s) (hφ'cont.intervalIntegrable 0 t)
  -- 被積分関数の評価
  have hmono : (∫ s in (0 : ℝ)..t, Real.exp (-K * s) * (E' s - K * E s))
      ≤ ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_mono_on ht
      (hφ'cont.intervalIntegrable 0 t) (hgcont.intervalIntegrable 0 t)
      fun s hs => ?_
    have hexp_le : Real.exp (-K * s) ≤ 1 := by
      have h := Real.exp_le_exp.mpr
        (show -K * s ≤ 0 by nlinarith [mul_nonneg hK hs.1])
      simpa using h
    calc Real.exp (-K * s) * (E' s - K * E s)
        ≤ Real.exp (-K * s) * g s :=
          mul_le_mul_of_nonneg_left (by linarith [hbound s])
            (Real.exp_pos _).le
      _ ≤ 1 * g s := mul_le_mul_of_nonneg_right hexp_le (hg s)
      _ = g s := one_mul _
  have hmain : Real.exp (-K * t) * E t ≤ E 0 + ∫ s in (0 : ℝ)..t, g s := by
    have h0 : Real.exp (-K * (0 : ℝ)) * E 0 = E 0 := by simp
    linarith [hFTC, hmono, h0.le, h0.ge]
  have hprod : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add]
    have : K * t + -K * t = 0 := by ring
    rw [this, Real.exp_zero]
  calc E t = Real.exp (K * t) * (Real.exp (-K * t) * E t) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ Real.exp (K * t) * (E 0 + ∫ s in (0 : ℝ)..t, g s) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le

/-! ## エネルギー評価 -/

/-- エネルギー評価: 境界項が常に非正であれば、ある定数 `C ≥ 0`
    (係数 `c` の bound) に対して、すべての `t ≥ 0` で
    `E(t) ≤ exp ((C+2) t) (E(0) + ∫ s in 0..t, sourceEnergy F a b s)`。
    源の項は Young の不等式 `|pq| ≤ (p^2 + q^2)/2` で評価する。 -/
theorem energy_estimate {a b : ℝ} {c F u : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u)
    (hboundary : ∀ t, boundaryTerm u a b t ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      energy u a b t
        ≤ Real.exp ((C + 2) * t)
          * (energy u a b 0 + ∫ s in (0 : ℝ)..t, sourceEnergy F a b s) := by
  obtain ⟨C, hC, hcC⟩ := hu.c_bound
  refine ⟨C, hC, fun t ht => ?_⟩
  -- 微分不等式 `E' ≤ (C+2) E + sourceEnergy`
  have hdiff_ineq : ∀ s,
      boundaryTerm u a b s
          + (∫ x in a..b, partialT u s x * (F s x + (1 - c s x) * u s x))
        ≤ (C + 2) * energy u a b s + sourceEnergy F a b s := by
    intro s
    have hint_left : IntervalIntegrable
        (fun x => partialT u s x * (F s x + (1 - c s x) * u s x))
        MeasureTheory.volume a b :=
      (continuous_slice_right hu.continuous_sourceIntegrand s).intervalIntegrable a b
    have hint_right : IntervalIntegrable
        (fun x => (C + 2) * energyDensity u s x + (F s x) ^ 2 / 2)
        MeasureTheory.volume a b :=
      ((continuous_const.mul
        (continuous_slice_right hu.continuous_energyDensity s)).add
        ((continuous_slice_right hu.cont_F s).pow 2 |>.div_const 2)).intervalIntegrable a b
    have hpoint : ∀ x ∈ Set.Icc a b,
        partialT u s x * (F s x + (1 - c s x) * u s x)
          ≤ (C + 2) * energyDensity u s x + (F s x) ^ 2 / 2 := by
      intro x _
      have hcabs : |1 - c s x| ≤ 1 + C := by
        calc |1 - c s x| ≤ |(1 : ℝ)| + |c s x| := abs_sub _ _
          _ ≤ 1 + C := by
              have := hcC s x
              simp only [abs_one]
              linarith
      have hYoung1 : |partialT u s x| * |F s x|
          ≤ ((partialT u s x) ^ 2 + (F s x) ^ 2) / 2 := by
        have h := two_mul_le_add_sq |partialT u s x| |F s x|
        rw [sq_abs, sq_abs] at h
        linarith
      have hYoung2 : (1 + C) * (|partialT u s x| * |u s x|)
          ≤ (1 + C) * (((partialT u s x) ^ 2 + (u s x) ^ 2) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h := two_mul_le_add_sq |partialT u s x| |u s x|
        rw [sq_abs, sq_abs] at h
        linarith
      calc partialT u s x * (F s x + (1 - c s x) * u s x)
          ≤ |partialT u s x * (F s x + (1 - c s x) * u s x)| := le_abs_self _
        _ = |partialT u s x| * |F s x + (1 - c s x) * u s x| := abs_mul _ _
        _ ≤ |partialT u s x| * (|F s x| + (1 + C) * |u s x|) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |F s x + (1 - c s x) * u s x|
                ≤ |F s x| + |(1 - c s x) * u s x| := abs_add _ _
              _ = |F s x| + |1 - c s x| * |u s x| := by rw [abs_mul]
              _ ≤ |F s x| + (1 + C) * |u s x| :=
                  add_le_add_left
                    (mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)) _
        _ = |partialT u s x| * |F s x|
            + (1 + C) * (|partialT u s x| * |u s x|) := by ring
        _ ≤ ((partialT u s x) ^ 2 + (F s x) ^ 2) / 2
            + (1 + C) * (((partialT u s x) ^ 2 + (u s x) ^ 2) / 2) :=
            add_le_add hYoung1 hYoung2
        _ ≤ (C + 2) * energyDensity u s x + (F s x) ^ 2 / 2 := by
            unfold energyDensity
            nlinarith [sq_nonneg (u s x),
              mul_nonneg (show (0 : ℝ) ≤ C + 2 by linarith)
                (sq_nonneg (partialX u s x))]
    have hint_ineq : (∫ x in a..b,
          partialT u s x * (F s x + (1 - c s x) * u s x))
        ≤ ∫ x in a..b, (C + 2) * energyDensity u s x + (F s x) ^ 2 / 2 :=
      intervalIntegral.integral_mono_on hu.hab hint_left hint_right hpoint
    have hsplit : (∫ x in a..b, (C + 2) * energyDensity u s x + (F s x) ^ 2 / 2)
        = (C + 2) * energy u a b s + sourceEnergy F a b s := by
      unfold energy sourceEnergy
      rw [intervalIntegral.integral_add
        ((continuous_const.mul
          (continuous_slice_right hu.continuous_energyDensity s)).intervalIntegrable a b)
        (((continuous_slice_right hu.cont_F s).pow 2).div_const 2 |>.intervalIntegrable a b),
        intervalIntegral.integral_const_mul]
    linarith [hboundary s, hint_ineq, hsplit.le, hsplit.ge]
  exact gronwall_le_of_hasDerivAt_le (K := C + 2) (by linarith)
    (fun s => hu.energy_hasDerivAt s)
    (hu.continuous_boundaryTerm.add hu.continuous_sourceIntegral)
    hu.continuous_sourceEnergy
    (fun s => sourceEnergy_nonneg hu.hab s)
    hdiff_ineq ht

/-! ## 差の解 -/

section Difference

variable {a b : ℝ} {c F G u v : ℝ → ℝ → ℝ}
  (hu : ClassicalSolution a b c F u) (hv : ClassicalSolution a b c G v)
include hu hv

/-- 差の時間方向偏微分。 -/
theorem partialT_sub (t x : ℝ) :
    partialT (fun t x => u t x - v t x) t x
      = partialT u t x - partialT v t x := by
  show deriv (fun s => u s x - v s x) t
      = deriv (fun s => u s x) t - deriv (fun s => v s x) t
  exact deriv_sub (hu.diff_t t x).differentiableAt
    (hv.diff_t t x).differentiableAt

/-- 差の空間方向偏微分。 -/
theorem partialX_sub (t x : ℝ) :
    partialX (fun t x => u t x - v t x) t x
      = partialX u t x - partialX v t x := by
  show deriv (fun y => u t y - v t y) x
      = deriv (fun y => u t y) x - deriv (fun y => v t y) x
  exact deriv_sub (hu.diff_x t x).differentiableAt
    (hv.diff_x t x).differentiableAt

/-- 差の時間方向 2 階偏微分。 -/
theorem partialTT_sub (t x : ℝ) :
    partialTT (fun t x => u t x - v t x) t x
      = partialTT u t x - partialTT v t x := by
  show deriv (fun s => partialT (fun t x => u t x - v t x) s x) t
      = deriv (fun s => partialT u s x) t - deriv (fun s => partialT v s x) t
  have hfun : (fun s => partialT (fun t x => u t x - v t x) s x)
      = fun s => partialT u s x - partialT v s x :=
    funext fun s => partialT_sub hu hv s x
  rw [hfun]
  exact deriv_sub (hu.diff_t_t t x).differentiableAt
    (hv.diff_t_t t x).differentiableAt

/-- 差の空間方向 2 階偏微分。 -/
theorem partialXX_sub (t x : ℝ) :
    partialXX (fun t x => u t x - v t x) t x
      = partialXX u t x - partialXX v t x := by
  show deriv (fun y => partialX (fun t x => u t x - v t x) t y) x
      = deriv (fun y => partialX u t y) x - deriv (fun y => partialX v t y) x
  have hfun : (fun y => partialX (fun t x => u t x - v t x) t y)
      = fun y => partialX u t y - partialX v t y :=
    funext fun y => partialX_sub hu hv t y
  rw [hfun]
  exact deriv_sub (hu.diff_x_x t x).differentiableAt
    (hv.diff_x_x t x).differentiableAt

/-- 差の混合偏微分 `u_xt - v_xt`。 -/
theorem partialTX_sub (t x : ℝ) :
    partialTX (fun t x => u t x - v t x) t x
      = partialTX u t x - partialTX v t x := by
  show deriv (fun s => partialX (fun t x => u t x - v t x) s x) t
      = deriv (fun s => partialX u s x) t - deriv (fun s => partialX v s x) t
  have hfun : (fun s => partialX (fun t x => u t x - v t x) s x)
      = fun s => partialX u s x - partialX v s x :=
    funext fun s => partialX_sub hu hv s x
  rw [hfun]
  exact deriv_sub (hu.diff_t_x t x).differentiableAt
    (hv.diff_t_x t x).differentiableAt

/-- 差の混合偏微分 `u_tx - v_tx`。 -/
theorem partialXT_sub (t x : ℝ) :
    partialXT (fun t x => u t x - v t x) t x
      = partialXT u t x - partialXT v t x := by
  show deriv (fun y => partialT (fun t x => u t x - v t x) t y) x
      = deriv (fun y => partialT u t y) x - deriv (fun y => partialT v t y) x
  have hfun : (fun y => partialT (fun t x => u t x - v t x) t y)
      = fun y => partialT u t y - partialT v t y :=
    funext fun y => partialT_sub hu hv t y
  rw [hfun]
  exact deriv_sub (hu.diff_x_t t x).differentiableAt
    (hv.diff_x_t t x).differentiableAt

/-- 同じ係数 `c` を持つ 2 つの古典解の差は、源が差である方程式の
    古典解である。 -/
theorem ClassicalSolution.sub :
    ClassicalSolution a b c (fun t x => F t x - G t x)
      (fun t x => u t x - v t x) where
  hab := hu.hab
  cont_u := continuous_uncurry_sub hu.cont_u hv.cont_u
  cont_t := by
    have hfun : partialT (fun t x => u t x - v t x)
        = fun t x => partialT u t x - partialT v t x :=
      funext fun t => funext fun x => partialT_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_t hv.cont_t
  cont_x := by
    have hfun : partialX (fun t x => u t x - v t x)
        = fun t x => partialX u t x - partialX v t x :=
      funext fun t => funext fun x => partialX_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_x hv.cont_x
  cont_tt := by
    have hfun : partialTT (fun t x => u t x - v t x)
        = fun t x => partialTT u t x - partialTT v t x :=
      funext fun t => funext fun x => partialTT_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_tt hv.cont_tt
  cont_xx := by
    have hfun : partialXX (fun t x => u t x - v t x)
        = fun t x => partialXX u t x - partialXX v t x :=
      funext fun t => funext fun x => partialXX_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_xx hv.cont_xx
  cont_tx := by
    have hfun : partialTX (fun t x => u t x - v t x)
        = fun t x => partialTX u t x - partialTX v t x :=
      funext fun t => funext fun x => partialTX_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_tx hv.cont_tx
  cont_xt := by
    have hfun : partialXT (fun t x => u t x - v t x)
        = fun t x => partialXT u t x - partialXT v t x :=
      funext fun t => funext fun x => partialXT_sub hu hv t x
    rw [hfun]
    exact continuous_uncurry_sub hu.cont_xt hv.cont_xt
  cont_c := hu.cont_c
  cont_F := continuous_uncurry_sub hu.cont_F hv.cont_F
  diff_t := fun t x => by
    rw [partialT_sub hu hv t x]
    exact (hu.diff_t t x).sub (hv.diff_t t x)
  diff_t_t := fun t x => by
    rw [partialTT_sub hu hv t x]
    simp only [partialT_sub hu hv]
    exact (hu.diff_t_t t x).sub (hv.diff_t_t t x)
  diff_t_x := fun t x => by
    rw [partialTX_sub hu hv t x]
    simp only [partialX_sub hu hv]
    exact (hu.diff_t_x t x).sub (hv.diff_t_x t x)
  diff_x := fun t x => by
    rw [partialX_sub hu hv t x]
    exact (hu.diff_x t x).sub (hv.diff_x t x)
  diff_x_x := fun t x => by
    rw [partialXX_sub hu hv t x]
    simp only [partialX_sub hu hv]
    exact (hu.diff_x_x t x).sub (hv.diff_x_x t x)
  diff_x_t := fun t x => by
    rw [partialXT_sub hu hv t x]
    simp only [partialT_sub hu hv]
    exact (hu.diff_x_t t x).sub (hv.diff_x_t t x)
  mixed := fun t x => by
    rw [partialTX_sub hu hv t x, partialXT_sub hu hv t x,
      hu.mixed t x, hv.mixed t x]
  pde := fun t x => by
    rw [partialTT_sub hu hv t x, partialXX_sub hu hv t x]
    have hexp : c t x * (u t x - v t x) = c t x * u t x - c t x * v t x := by ring
    rw [hexp]
    linarith [hu.pde t x, hv.pde t x]
  c_bound := hu.c_bound

end Difference

/-! ## 連続依存性と一意性 -/

/-- 初期データと源への連続依存性 (差のエネルギー評価の形):
    同じ係数 `c` を持つ 2 解について、差の境界項が常に非正であれば、
    差のエネルギーは初期時刻の差のエネルギーと源の差の寄与で
    指数関数的に抑えられる。 -/
theorem continuous_dependence {a b : ℝ} {c F G u v : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u) (hv : ClassicalSolution a b c G v)
    (hboundary : ∀ t, boundaryTerm (fun t x => u t x - v t x) a b t ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      energy (fun t x => u t x - v t x) a b t
        ≤ Real.exp ((C + 2) * t)
          * (energy (fun t x => u t x - v t x) a b 0
            + ∫ s in (0 : ℝ)..t,
                sourceEnergy (fun t x => F t x - G t x) a b s) :=
  energy_estimate (hu.sub hv) hboundary

/-- 同じ源を持つ場合の連続依存性: 差のエネルギーは初期時刻の差の
    エネルギーの指数関数倍で抑えられる。 -/
theorem continuous_dependence_same_source {a b : ℝ} {c F u v : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u) (hv : ClassicalSolution a b c F v)
    (hboundary : ∀ t, boundaryTerm (fun t x => u t x - v t x) a b t ≤ 0) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      energy (fun t x => u t x - v t x) a b t
        ≤ Real.exp ((C + 2) * t)
          * energy (fun t x => u t x - v t x) a b 0 := by
  obtain ⟨C, hC, hest⟩ := continuous_dependence hu hv hboundary
  refine ⟨C, hC, fun t ht => ?_⟩
  have hsrc : (∫ s in (0 : ℝ)..t,
      sourceEnergy (fun t x => F t x - F t x) a b s) = 0 := by
    simp [sourceEnergy]
  have h := hest t ht
  rw [hsrc, add_zero] at h
  exact h

/-- エネルギーが消えれば解は区間上で消える (`a < b` の場合)。
    非負な連続関数の積分が 0 であることから、密度が区間上で
    恒等的に 0 であることが従う。 -/
theorem eq_zero_of_energy_eq_zero {a b : ℝ} {c F u : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u) (hab : a < b) {t : ℝ}
    (hE : energy u a b t = 0) :
    ∀ x ∈ Set.Icc a b, u t x = 0 := by
  have hae : (fun x => energyDensity u t x)
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] 0 := by
    have hiff := intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (μ := MeasureTheory.volume) hab.le
      (Filter.Eventually.of_forall fun x => energyDensity_nonneg u t x)
      ((continuous_slice_right hu.continuous_energyDensity t).intervalIntegrable a b)
    exact hiff.mp hE
  have haeIcc : (fun x => energyDensity u t x)
      =ᵐ[MeasureTheory.volume.restrict (Set.Icc a b)] 0 := by
    rwa [MeasureTheory.Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have heqOn : Set.EqOn (fun x => energyDensity u t x) 0 (Set.Icc a b) :=
    MeasureTheory.Measure.eqOn_of_ae_eq haeIcc
      (continuous_slice_right hu.continuous_energyDensity t).continuousOn
      continuousOn_const
      (by rw [closure_interior_Icc hab.ne])
  intro x hx
  have hdens : energyDensity u t x = 0 := heqOn hx
  unfold energyDensity at hdens
  have hsq : (u t x) ^ 2 = 0 := by
    nlinarith [sq_nonneg (partialT u t x), sq_nonneg (partialX u t x)]
  simpa using hsq

/-- 一意性: 同じ係数・同じ源を持ち、初期時刻に区間上で
    `u = v`, `u_t = v_t`, `u_x = v_x` をみたす 2 つの古典解は、
    差の境界項が常に非正であるという仮定のもとで、すべての
    `t ≥ 0` と区間上のすべての `x` で一致する。 -/
theorem uniqueness {a b : ℝ} {c F u v : ℝ → ℝ → ℝ}
    (hu : ClassicalSolution a b c F u) (hv : ClassicalSolution a b c F v)
    (hab : a < b)
    (hboundary : ∀ t, boundaryTerm (fun t x => u t x - v t x) a b t ≤ 0)
    (hinit_u : ∀ x ∈ Set.Icc a b, u 0 x = v 0 x)
    (hinit_t : ∀ x ∈ Set.Icc a b, partialT u 0 x = partialT v 0 x)
    (hinit_x : ∀ x ∈ Set.Icc a b, partialX u 0 x = partialX v 0 x) :
    ∀ t, 0 ≤ t → ∀ x ∈ Set.Icc a b, u t x = v t x := by
  intro t ht x hx
  -- 差の初期エネルギーは 0
  have hE0 : energy (fun t x => u t x - v t x) a b 0 = 0 := by
    have hcong : Set.EqOn
        (fun y => energyDensity (fun t x => u t x - v t x) 0 y)
        (fun _ => (0 : ℝ)) (Set.uIcc a b) := by
      intro y hy
      rw [Set.uIcc_of_le hab.le] at hy
      dsimp only
      unfold energyDensity
      rw [partialT_sub hu hv 0 y, partialX_sub hu hv 0 y]
      dsimp only
      rw [hinit_u y hy, hinit_t y hy, hinit_x y hy]
      ring
    unfold energy
    rw [intervalIntegral.integral_congr hcong]
    simp
  obtain ⟨C, _hC, hest⟩ := continuous_dependence_same_source hu hv hboundary
  have hle := hest t ht
  rw [hE0, mul_zero] at hle
  have hE : energy (fun t x => u t x - v t x) a b t = 0 :=
    le_antisymm hle (energy_nonneg hab.le t)
  have hw := eq_zero_of_energy_eq_zero (hu.sub hv) hab hE x hx
  change u t x - v t x = 0 at hw
  linarith [hw]

end CFT.WaveEnergyEstimate
