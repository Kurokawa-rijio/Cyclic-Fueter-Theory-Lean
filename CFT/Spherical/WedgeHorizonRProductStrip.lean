/-
  命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段：

  **m の定量的な評価の実際のくさび解への適用（第二段：データ面での定数の
  部分長方形への連続性による拡張）**。前段
  （`WedgeHorizonRProductDataBounds`）では、c'・M・ω を特性データから
  明示値で切り出したが、それは帽子面（v = 0）・首面（u = 0）の上での話
  だった。ここでは、コンパクト長方形上での一様連続性（Heine–Cantor）により、
  データ面での下界・上界が、面に接した薄い帯（strip）[0,a]×[0,δ]・
  [0,δ]×[0,b] の上でも（定数を半分にして）保たれることを示す。

  抽象部分は実解析の一般補題 — 連続関数が底辺 [0,a]×{0} 上で m 以上なら、
  帯 [0,a]×[0,δ] の上では m/2 以上（`exists_strip_ge_of_continuousOn`）、
  上界 M 以下なら帯の上では M + ε 以下（`exists_strip_le_of_continuousOn`）、
  首面版も同様 — で、鍵は `IsCompact.uniformContinuousOn_of_continuous`
  による一様連続性である。

  くさびへの適用：C² 級の場では (Du W)²・r·Ω・Ω は長方形上で連続なので、
  帽子帯では c' = cos²(a/√2)/4（帽子面の半分）、M = 3/2、ω = cos²(a/√2)/2、
  首帯では ω = sech²(b/√2)/2、M = 3/2 が取れる。まとめ
  `cap_strip_constants`・`neck_strip_constants` は、明示式
  `rProduct_ge_of_DW_sq_ge` に入れる形の定数を帯の上で与える。
  ただし c（(Dv W)² の正の下界）は首面では Dv W = 0 のためこの段でも
  出ない。c は内部での Dv W の成長から出す必要があり、次の段以降の課題である。

  残りは、c の内部成長の評価と、ρ そのものの構成である。
-/
import CFT.Spherical.WedgeHorizonRProductDataBounds
import CFT.Spherical.WedgeUniqueness

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeUniq CFT.WedgeCorner CFT.WedgeRProductDataBounds

namespace CFT.WedgeRProductStrip

/-- 連続関数は底辺の近くでは底辺での値に近い（帽子面版：帯 [0,a]×[0,δ]）。 -/
theorem exists_strip_near_of_continuousOn {f : ℝ × ℝ → ℝ} {a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      dist (f (u, v)) (f (u, 0)) < ε := by
  have hcomp : IsCompact (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hf
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min (δ₀ / 2) b, lt_min (by linarith) hb, min_le_right _ _, fun u hu v hv => ?_⟩
  have hmem1 : (u, v) ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b :=
    ⟨hu, hv.1, hv.2.trans (min_le_right _ _)⟩
  have hmem2 : (u, (0:ℝ)) ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b := ⟨hu, le_refl 0, hb.le⟩
  have hdist : dist (u, v) (u, (0:ℝ)) < δ₀ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hv.1,
      max_eq_right hv.1]
    exact lt_of_le_of_lt hv.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
  exact hδ (u, v) hmem1 (u, 0) hmem2 hdist

/-- 底辺で m 以上なら帯の上では m/2 以上（帽子面版）。 -/
theorem exists_strip_ge_of_continuousOn {f : ℝ × ℝ → ℝ} {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hm : 0 < m)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hface : ∀ u ∈ Icc (0:ℝ) a, m ≤ f (u, 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      m / 2 ≤ f (u, v) := by
  obtain ⟨δ, hδ, hδb, hnear⟩ :=
    exists_strip_near_of_continuousOn ha hb (half_pos hm) hf
  refine ⟨δ, hδ, hδb, fun u hu v hv => ?_⟩
  have h1 := hnear u hu v hv
  have h2 := hface u hu
  rw [Real.dist_eq] at h1
  have h3 := abs_lt.mp h1
  linarith

/-- 底辺で M 以下なら帯の上では M + ε 以下（帽子面版）。 -/
theorem exists_strip_le_of_continuousOn {f : ℝ × ℝ → ℝ} {a b M ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hface : ∀ u ∈ Icc (0:ℝ) a, f (u, 0) ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      f (u, v) ≤ M + ε := by
  obtain ⟨δ, hδ, hδb, hnear⟩ := exists_strip_near_of_continuousOn ha hb hε hf
  refine ⟨δ, hδ, hδb, fun u hu v hv => ?_⟩
  have h1 := hnear u hu v hv
  have h2 := hface u hu
  rw [Real.dist_eq] at h1
  have h3 := abs_lt.mp h1
  linarith

/-- 連続関数は首面の近くでは首面での値に近い（首面版：帯 [0,δ]×[0,b]）。 -/
theorem exists_strip_near_of_continuousOn_neck {f : ℝ × ℝ → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
      dist (f (u, v)) (f (0, v)) < ε := by
  have hswap : ContinuousOn (fun p : ℝ × ℝ => f (p.2, p.1))
      (Icc (0:ℝ) b ×ˢ Icc (0:ℝ) a) :=
    hf.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  obtain ⟨δ, hδ, hδa, hnear⟩ := exists_strip_near_of_continuousOn hb ha hε hswap
  refine ⟨δ, hδ, hδa, fun u hu v hv => ?_⟩
  exact hnear v hv u hu

/-- 首面で m 以上なら帯の上では m/2 以上（首面版）。 -/
theorem exists_strip_ge_of_continuousOn_neck {f : ℝ × ℝ → ℝ} {a b m : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hface : ∀ v ∈ Icc (0:ℝ) b, m ≤ f (0, v)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
      m / 2 ≤ f (u, v) := by
  obtain ⟨δ, hδ, hδa, hnear⟩ :=
    exists_strip_near_of_continuousOn_neck ha hb (half_pos hm) hf
  refine ⟨δ, hδ, hδa, fun u hu v hv => ?_⟩
  have h1 := hnear u hu v hv
  have h2 := hface v hv
  rw [Real.dist_eq] at h1
  have h3 := abs_lt.mp h1
  linarith

/-- 首面で M 以下なら帯の上では M + ε 以下（首面版）。 -/
theorem exists_strip_le_of_continuousOn_neck {f : ℝ × ℝ → ℝ} {a b M ε : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (hf : ContinuousOn f (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hface : ∀ v ∈ Icc (0:ℝ) b, f (0, v) ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
      f (u, v) ≤ M + ε := by
  obtain ⟨δ, hδ, hδa, hnear⟩ := exists_strip_near_of_continuousOn_neck ha hb hε hf
  refine ⟨δ, hδ, hδa, fun u hu v hv => ?_⟩
  have h1 := hnear u hu v hv
  have h2 := hface v hv
  rw [Real.dist_eq] at h1
  have h3 := abs_lt.mp h1
  linarith

/-- 帽子帯での (Du W)² の下界：c' = cos²(a/√2)/4（帽子面の半分）。 -/
theorem DuW_sq_cap_strip {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2W : C2On a b F.W)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a < Real.pi / Real.sqrt 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      (Real.cos (a / Real.sqrt 2)) ^ 2 / 4 ≤ (Du F.W u v) ^ 2 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : 0 < Real.cos (a / Real.sqrt 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hpos2 : (0:ℝ) < a / Real.sqrt 2 := div_pos ha hsqrt
      linarith [Real.pi_pos]
    · exact div_sqrt_two_lt_pi_div_two ha2
  have hpos : 0 < (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 := by positivity
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (Du F.W p.1 p.2) ^ 2)
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := hC2W.cont_u.pow 2
  have hface : ∀ u ∈ Icc (0:ℝ) a,
      (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 ≤ (fun p : ℝ × ℝ => (Du F.W p.1 p.2) ^ 2) (u, 0) :=
    fun u hu => DuW_sq_cap_ge hdata ha ha2 hu
  obtain ⟨δ, hδ, hδb, hge⟩ := exists_strip_ge_of_continuousOn ha.le hb hpos hcont hface
  refine ⟨δ, hδ, hδb, fun u hu v hv => ?_⟩
  have h := hge u hu v hv
  linarith

/-- 帽子帯での r·Ω の上界：M = 3/2。 -/
theorem rOm_cap_strip {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      F.r u v * F.Om u v ≤ 3 / 2 := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F.r p.1 p.2 * F.Om p.1 p.2)
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := hC2r.cont.mul hC2Om.cont
  have hface : ∀ u ∈ Icc (0:ℝ) a,
      (fun p : ℝ × ℝ => F.r p.1 p.2 * F.Om p.1 p.2) (u, 0) ≤ 1 :=
    fun u _ => rOm_cap_le_one hdata u
  obtain ⟨δ, hδ, hδb, hle⟩ :=
    exists_strip_le_of_continuousOn ha.le hb (show (0:ℝ) < 1 / 2 by norm_num) hcont hface
  refine ⟨δ, hδ, hδb, fun u hu v hv => ?_⟩
  have h := hle u hu v hv
  linarith

/-- 帽子帯での Ω の下界：ω = cos²(a/√2)/2（帽子面の半分）。 -/
theorem Om_cap_strip {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a < Real.pi / Real.sqrt 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
      (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 ≤ F.Om u v := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : 0 < Real.cos (a / Real.sqrt 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hpos2 : (0:ℝ) < a / Real.sqrt 2 := div_pos ha hsqrt
      linarith [Real.pi_pos]
    · exact div_sqrt_two_lt_pi_div_two ha2
  have hpos : 0 < (Real.cos (a / Real.sqrt 2)) ^ 2 := by positivity
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F.Om p.1 p.2)
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := hC2Om.cont
  have hface : ∀ u ∈ Icc (0:ℝ) a,
      (Real.cos (a / Real.sqrt 2)) ^ 2 ≤ (fun p : ℝ × ℝ => F.Om p.1 p.2) (u, 0) :=
    fun u hu => Om_cap_ge hdata ha ha2 hu
  obtain ⟨δ, hδ, hδb, hge⟩ := exists_strip_ge_of_continuousOn ha.le hb hpos hcont hface
  refine ⟨δ, hδ, hδb, fun u hu v hv => ?_⟩
  have h := hge u hu v hv
  linarith

/-- 首帯での Ω の下界：ω = sech²(b/√2)/2（首面の半分）。 -/
theorem Om_neck_strip {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
      ((Real.cosh (b / Real.sqrt 2)) ^ 2)⁻¹ / 2 ≤ F.Om u v := by
  have hpos : 0 < ((Real.cosh (b / Real.sqrt 2)) ^ 2)⁻¹ := by positivity
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F.Om p.1 p.2)
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := hC2Om.cont
  have hface : ∀ v ∈ Icc (0:ℝ) b,
      ((Real.cosh (b / Real.sqrt 2)) ^ 2)⁻¹ ≤ (fun p : ℝ × ℝ => F.Om p.1 p.2) (0, v) :=
    fun v hv => Om_neck_ge hdata hb.le hv
  obtain ⟨δ, hδ, hδa, hge⟩ := exists_strip_ge_of_continuousOn_neck ha hb.le hpos hcont hface
  refine ⟨δ, hδ, hδa, fun u hu v hv => ?_⟩
  have h := hge u hu v hv
  linarith

/-- 首帯での r·Ω の上界：M = 3/2。 -/
theorem rOm_neck_strip {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
      F.r u v * F.Om u v ≤ 3 / 2 := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F.r p.1 p.2 * F.Om p.1 p.2)
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := hC2r.cont.mul hC2Om.cont
  have hface : ∀ v ∈ Icc (0:ℝ) b,
      (fun p : ℝ × ℝ => F.r p.1 p.2 * F.Om p.1 p.2) (0, v) ≤ 1 :=
    fun v _ => rOm_neck_le_one hdata v
  obtain ⟨δ, hδ, hδa, hle⟩ :=
    exists_strip_le_of_continuousOn_neck ha hb.le (show (0:ℝ) < 1 / 2 by norm_num) hcont hface
  refine ⟨δ, hδ, hδa, fun u hu v hv => ?_⟩
  have h := hle u hu v hv
  linarith

/-- まとめ：帽子帯 [0,a]×[0,δ] 上での三つの定数 c'・M・ω の明示値。 -/
theorem cap_strip_constants {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (hC2W : C2On a b F.W)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a < Real.pi / Real.sqrt 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧
      (∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
        (Real.cos (a / Real.sqrt 2)) ^ 2 / 4 ≤ (Du F.W u v) ^ 2)
      ∧ (∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ, F.r u v * F.Om u v ≤ 3 / 2)
      ∧ (∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) δ,
        (Real.cos (a / Real.sqrt 2)) ^ 2 / 2 ≤ F.Om u v) := by
  obtain ⟨δ₁, hδ₁, hδ₁b, h₁⟩ := DuW_sq_cap_strip hdata hC2W ha hb ha2
  obtain ⟨δ₂, hδ₂, hδ₂b, h₂⟩ := rOm_cap_strip hdata hC2r hC2Om ha hb
  obtain ⟨δ₃, hδ₃, hδ₃b, h₃⟩ := Om_cap_strip hdata hC2Om ha hb ha2
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃,
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hδ₁b), ?_, ?_, ?_⟩
  · intro u hu v hv
    exact h₁ u hu v ⟨hv.1, hv.2.trans (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  · intro u hu v hv
    exact h₂ u hu v ⟨hv.1, hv.2.trans (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  · intro u hu v hv
    exact h₃ u hu v ⟨hv.1, hv.2.trans (min_le_right _ _)⟩

/-- まとめ：首帯 [0,δ]×[0,b] 上での二つの定数 M・ω の明示値。 -/
theorem neck_strip_constants {F : WedgeFields} {a b : ℝ}
    (hdata : HasWedgeData F) (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧
      (∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b,
        ((Real.cosh (b / Real.sqrt 2)) ^ 2)⁻¹ / 2 ≤ F.Om u v)
      ∧ (∀ u ∈ Icc (0:ℝ) δ, ∀ v ∈ Icc (0:ℝ) b, F.r u v * F.Om u v ≤ 3 / 2) := by
  obtain ⟨δ₁, hδ₁, hδ₁a, h₁⟩ := Om_neck_strip hdata hC2Om ha hb
  obtain ⟨δ₂, hδ₂, hδ₂a, h₂⟩ := rOm_neck_strip hdata hC2r hC2Om ha hb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, le_trans (min_le_left _ _) hδ₁a, ?_, ?_⟩
  · intro u hu v hv
    exact h₁ u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ v hv
  · intro u hu v hv
    exact h₂ u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩ v hv

end CFT.WedgeRProductStrip
