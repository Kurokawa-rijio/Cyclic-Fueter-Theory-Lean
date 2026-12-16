import CFT.Spherical.R2StationarySource

/-
  命題帳 R2（地平線の分類の対応仮説）最終プッシュ :
  R2-L18-leaf-A3 —— 蓄積ソース恒等式の鋭い形 (★★) の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、W の停留領域の不在の話。
  `R2StationarySource` の (★) は帽子（v = 0）から積分した形で、
  停留の矛盾は「積分全体の符号」から出た。(★★) はその鋭い形：
  区間の端点での vanishing 積分の扱い——任意の部分区間 [v1, v2] での
  二端点版 (★) を立て、両端点で Du W = 0 なら部分区間上の積分が
  消えること、そして被積分関数（ソース rhsW）が連続で非負なら
  積分の消滅から被積分関数の各点での消滅が出ることを示す。
  結論として、Du W が v1 < v2 の両端で消える垂直切片の上では
  W ∈ {0, 1}（W ≥ 0 のもと）——停留切片の上での W の値の制限が
  (★) の大域的な符号論法より強く、各点で出る。
  元の (★★) の文面は細分記録にあり、このモジュールは最終理論ツリーの A3 の一行
  「区間の端点での vanishing 積分の扱い」に沿って再構成した形である。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2StationarySharp

/-- 抽象補題：連続で非負の関数は、区間積分が 0 なら区間全体で 0。
    `intervalIntegral.integral_pos` の対偶。 -/
theorem eq_zero_of_intervalIntegral_eq_zero_of_nonneg {g : ℝ → ℝ} {v1 v2 : ℝ}
    (hv : v1 < v2) (hcont : ContinuousOn g (Icc v1 v2))
    (hnonneg : ∀ t ∈ Icc v1 v2, 0 ≤ g t)
    (hint : ∫ t in v1..v2, g t = 0) :
    ∀ t ∈ Icc v1 v2, g t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (hnonneg t ht) (Ne.symm hne)
  have hlt := intervalIntegral.integral_pos hv hcont
    (fun x hx => hnonneg x (Ioc_subset_Icc_self hx)) ⟨t, ht, hpos⟩
  linarith

/-- 二端点版の蓄積ソース恒等式 (★★) の核：
    Du F.W u v2 − Du F.W u v1 = ∫_{v1}^{v2} rhsW。
    (★) の証明と同じく C2Data の deriv_uv_v からの FTC で、
    積分区間を帽子 [0, v] から任意の [v1, v2] に替えたもの。 -/
theorem wu_sub_wu_eq_integral {F : WedgeFields} {a u v1 v2 : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (hu : u ∈ Icc (0 : ℝ) a) (hv1 : v1 ∈ Icc (0 : ℝ) a) (hv2 : v2 ∈ Icc (0 : ℝ) a)
    (h12 : v1 ≤ v2) :
    Du F.W u v2 - Du F.W u v1
      = ∫ t in v1..v2, rhsW (F.Om u t) (F.W u t) (F.r u t) := by
  have hderiv : ∀ t ∈ Set.uIcc v1 v2,
      HasDerivAt (fun s => Du F.W u s) (Duv F.W u t) t := by
    intro t ht
    rw [Set.uIcc_of_le h12] at ht
    exact hC.deriv_uv_v u hu t ⟨le_trans hv1.1 ht.1, ht.2.trans hv2.2⟩
  have hcont : ContinuousOn (fun t => Duv F.W u t) (Icc v1 v2) := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.W) ∘ fun t => (u, t))
        (Icc v1 v2) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨hu, ⟨le_trans hv1.1 ht.1, ht.2.trans hv2.2⟩⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Duv F.W u t) MeasureTheory.volume v1 v2 :=
    hcont.intervalIntegrable_of_Icc h12
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcong : (∫ t in v1..v2, Duv F.W u t)
      = ∫ t in v1..v2, rhsW (F.Om u t) (F.W u t) (F.r u t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h12] at ht
    exact (hEqs u hu t ⟨le_trans hv1.1 ht.1, ht.2.trans hv2.2⟩).2.2
  rw [hcong] at hFTC
  linarith [hFTC]

/-- 両端点で Du F.W = 0 なら、部分区間上のソース積分は消える。 -/
theorem integral_rhsW_eq_zero_of_du_eq_zero {F : WedgeFields} {a u v1 v2 : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (hu : u ∈ Icc (0 : ℝ) a) (hv1 : v1 ∈ Icc (0 : ℝ) a) (hv2 : v2 ∈ Icc (0 : ℝ) a)
    (h12 : v1 ≤ v2)
    (hDu1 : Du F.W u v1 = 0) (hDu2 : Du F.W u v2 = 0) :
    ∫ t in v1..v2, rhsW (F.Om u t) (F.W u t) (F.r u t) = 0 := by
  have h := wu_sub_wu_eq_integral hEqs hC hu hv1 hv2 h12
  rw [hDu1, hDu2] at h
  simpa using h.symm

/-- ソース rhsW の切片に沿った連続性：三つの場の C2On（連続性）と
    r ≠ 0 から出る。 -/
theorem rhsW_continuousOn_segment {F : WedgeFields} {a u v1 v2 : ℝ}
    (hCOm : CFT.WedgeUniq.C2On a a F.Om) (hCW : CFT.WedgeUniq.C2On a a F.W)
    (hCr : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0 : ℝ) a) (hv1 : v1 ∈ Icc (0 : ℝ) a) (hv2 : v2 ∈ Icc (0 : ℝ) a)
    (hr : ∀ t ∈ Icc v1 v2, F.r u t ≠ 0) :
    ContinuousOn (fun t => rhsW (F.Om u t) (F.W u t) (F.r u t)) (Icc v1 v2) := by
  have hsub : ∀ t ∈ Icc v1 v2, (u, t) ∈ Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) a :=
    fun t ht => ⟨hu, ⟨le_trans hv1.1 ht.1, ht.2.trans hv2.2⟩⟩
  have hOm : ContinuousOn (fun t => F.Om u t) (Icc v1 v2) := by
    have hcomp : ContinuousOn (Function.uncurry F.Om ∘ fun t => (u, t))
        (Icc v1 v2) :=
      hCOm.cont.comp (continuousOn_const.prod continuousOn_id) hsub
    exact hcomp
  have hW : ContinuousOn (fun t => F.W u t) (Icc v1 v2) := by
    have hcomp : ContinuousOn (Function.uncurry F.W ∘ fun t => (u, t))
        (Icc v1 v2) :=
      hCW.cont.comp (continuousOn_const.prod continuousOn_id) hsub
    exact hcomp
  have hrC : ContinuousOn (fun t => F.r u t) (Icc v1 v2) := by
    have hcomp : ContinuousOn (Function.uncurry F.r ∘ fun t => (u, t))
        (Icc v1 v2) :=
      hCr.cont.comp (continuousOn_const.prod continuousOn_id) hsub
    exact hcomp
  have hnum : ContinuousOn
      (fun t => (1 / 2) * F.Om u t * F.W u t * (1 - F.W u t ^ 2)) (Icc v1 v2) :=
    ((continuousOn_const.mul hOm).mul hW).mul
      (continuousOn_const.sub (hW.pow 2))
  have hden : ContinuousOn (fun t => F.r u t ^ 2) (Icc v1 v2) := hrC.pow 2
  have hdiv := hnum.div hden (fun t ht => pow_ne_zero 2 (hr t ht))
  exact hdiv

/-- (★★) の主結論：Du F.W が垂直切片の両端点 v1 < v2 で消え、
    切片上で W ∈ [0,1]、Ω > 0、r ≠ 0 なら、切片の各点で W ∈ {0, 1}。
    積分の消滅 → 被積分関数の各点での消滅 → W(1−W²) = 0、という
    端点での vanishing 積分の扱いが (★) に対する鋭さである。 -/
theorem W_eq_zero_or_one_of_du_eq_zero_at_endpoints {F : WedgeFields}
    {a u v1 v2 : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hCW : CFT.WedgeUniq.C2On a a F.W) (hCOm : CFT.WedgeUniq.C2On a a F.Om)
    (hCr : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0 : ℝ) a) (hv1 : v1 ∈ Icc (0 : ℝ) a) (hv2 : v2 ∈ Icc (0 : ℝ) a)
    (h12 : v1 < v2)
    (hW01 : ∀ t ∈ Icc v1 v2, 0 ≤ F.W u t ∧ F.W u t ≤ 1)
    (hOm : ∀ t ∈ Icc v1 v2, 0 < F.Om u t)
    (hr : ∀ t ∈ Icc v1 v2, F.r u t ≠ 0)
    (hDu1 : Du F.W u v1 = 0) (hDu2 : Du F.W u v2 = 0) :
    ∀ t ∈ Icc v1 v2, F.W u t = 0 ∨ F.W u t = 1 := by
  have hint0 := integral_rhsW_eq_zero_of_du_eq_zero hEqs hCW hu hv1 hv2 h12.le
    hDu1 hDu2
  have hcont := rhsW_continuousOn_segment hCOm hCW hCr hu hv1 hv2 hr
  have hnonneg : ∀ t ∈ Icc v1 v2, 0 ≤ rhsW (F.Om u t) (F.W u t) (F.r u t) :=
    fun t ht => CFT.R2StationarySource.rhsW_nonneg (hOm t ht) (hW01 t ht).1
      (hW01 t ht).2 (hr t ht)
  have hzero := eq_zero_of_intervalIntegral_eq_zero_of_nonneg h12 hcont hnonneg
    hint0
  intro t ht
  have hz := hzero t ht
  have hOmne : F.Om u t ≠ 0 := (hOm t ht).ne'
  have hrne : F.r u t ≠ 0 := hr t ht
  simp only [rhsW] at hz
  have hprod : F.W u t * (1 - F.W u t ^ 2) = 0 := by
    have hnum : (1 / 2) * F.Om u t * F.W u t * (1 - F.W u t ^ 2) = 0 := by
      rcases div_eq_zero_iff.mp hz with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 hrne)
    have h2 : (1 / 2) * F.Om u t ≠ 0 := mul_ne_zero (by norm_num) hOmne
    have heq : (1 / 2) * F.Om u t * F.W u t * (1 - F.W u t ^ 2)
        = ((1 / 2) * F.Om u t) * (F.W u t * (1 - F.W u t ^ 2)) := by ring
    rw [heq] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left h2
  rcases mul_eq_zero.mp hprod with hW0 | h1W
  · exact Or.inl hW0
  · right
    have hsq : F.W u t ^ 2 = 1 := by linarith
    have hWnn : 0 ≤ F.W u t := (hW01 t ht).1
    have hfac : (F.W u t - 1) * (F.W u t + 1) = 0 := by
      have h3 : (F.W u t - 1) * (F.W u t + 1) = F.W u t ^ 2 - 1 := by ring
      rw [h3, hsq]
      norm_num
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith [hWnn]

end CFT.R2StationarySharp
