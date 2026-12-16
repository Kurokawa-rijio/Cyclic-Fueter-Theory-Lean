/-
  R2-L19f の一段：帽子面（v = 0）での欠陥ソース項 S の値。

  首面（u = 0）では `WedgeHorizonDefectZeroPointData` で
  `S(0, v) = -neckOm v < 0` が任意の g, g' に対して示されている。
  ここでは帽子面の対応物を示す：発展方程式と特性データを満たす場では
  横断微分 `Dv F.r u 0` が光線 ODE の一意性で消え
  （`CFT.E2.e2_ray_rv_eq_zero`）、帽子データ
  `r = Ω = cos²(u/√2)`, `W = sin(u/√2)`（ゆえに `1 - W² = r`）を
  S の明示形（`defectSource_eq`）に代入すると g の項が相殺し、
  任意の g, g' に対して
    `S(u, 0) = -1 / r(u, 0) < 0`
  となる。したがって S ≡ 0 の偶然領域は帽子面には触れられない。
  さらに S が (u, 0) で連続なら、S ≠ 0 はその近傍全体に広がる
  （`defectSource_eventually_ne_zero_of_cap`）。
-/
import CFT.Spherical.WedgeHorizonDefectSource
import CFT.Junction.E2RayUniqueness

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeDefectTransport CFT.WedgeDefectSource

namespace CFT.WedgeDefectCapSlice

/-- 帽子データの恒等式：1 - W² = r（sin² + cos² = 1）。 -/
theorem one_sub_capW_sq (u : ℝ) :
    1 - (CFT.Wedge.capW u) ^ 2 = CFT.Wedge.capR u := by
  have h := Real.sin_sq_add_cos_sq (u / Real.sqrt 2)
  simp only [CFT.Wedge.capW, CFT.Wedge.capR]
  linarith

/-- 帽子面でのソース項の値：S(u, 0) = -1 / r(u, 0)（任意の g, g'）。 -/
theorem defectSource_cap_slice_eq {F : CFT.Wedge.WedgeFields} {g g' : ℝ → ℝ}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    defectSource F g g' u 0 = -1 / (F.r u 0) := by
  have hrv : CFT.Wedge.Dv F.r u 0 = 0 :=
    CFT.E2.e2_ray_rv_eq_zero hEv hData hRv u hu
  have hr0 : F.r u 0 = CFT.Wedge.capR u := (hData.1 u).1
  have hOm : F.Om u 0 = CFT.Wedge.capR u := (hData.1 u).2.1
  have hW : F.W u 0 = CFT.Wedge.capW u := (hData.1 u).2.2
  have hcapR : CFT.Wedge.capR u ≠ 0 := CFT.E2.e2_capR_ne_zero_of_mem_Ioo hu
  have hr : F.r u 0 ≠ 0 := hr0.symm ▸ hcapR
  rw [defectSource_eq hr, hr0, hOm, hW, hrv, one_sub_capW_sq]
  field_simp
  ring

/-- 帽子面ではソース項は負：S(u, 0) < 0。 -/
theorem defectSource_cap_slice_neg {F : CFT.Wedge.WedgeFields} {g g' : ℝ → ℝ}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    defectSource F g g' u 0 < 0 := by
  have hr0 : F.r u 0 = CFT.Wedge.capR u := (hData.1 u).1
  have hpos : 0 < CFT.Wedge.capR u := CFT.E2.e2_capR_pos_of_mem_Ioo hu
  rw [defectSource_cap_slice_eq hEv hData hRv hu, hr0]
  exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hpos

/-- 帽子面ではソース項は消えない。 -/
theorem defectSource_cap_slice_ne_zero {F : CFT.Wedge.WedgeFields} {g g' : ℝ → ℝ}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    defectSource F g g' u 0 ≠ 0 :=
  ne_of_lt (defectSource_cap_slice_neg hEv hData hRv hu)

/-- S が (u, 0) で連続なら、S ≠ 0 は (u, 0) の近傍全体に広がる：
    S ≡ 0 の開集合は帽子面の点を含み得ない。 -/
theorem defectSource_eventually_ne_zero_of_cap {F : CFT.Wedge.WedgeFields}
    {g g' : ℝ → ℝ}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2))
    (hcont : ContinuousAt (fun p : ℝ × ℝ => defectSource F g g' p.1 p.2) (u, 0)) :
    ∀ᶠ p in 𝓝 (u, 0), defectSource F g g' p.1 p.2 ≠ 0 := by
  apply hcont.eventually_ne
  show defectSource F g g' u 0 ≠ 0
  exact defectSource_cap_slice_ne_zero hEv hData hRv hu

end CFT.WedgeDefectCapSlice
