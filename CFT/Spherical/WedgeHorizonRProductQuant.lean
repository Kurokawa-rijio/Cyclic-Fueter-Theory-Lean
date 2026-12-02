/-
  命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段：

  **r_u·r_v の一様な正の下界 m の定量的な評価（第五段：W の微分の
  一様な下界からの明示式）**。前段（`WedgeHorizonRProductUniform`）では
  コンパクト性により一様な正の下界 m > 0 の存在を示したが、m の値は
  抽象的だった。ここでは商の微分の明示形
    Dv (Dv r/Ω) = −2(Dv W)²/(r·Ω)、Du (Du r/Ω) = −2(Du W)²/(r·Ω)
  を使い、W の微分の二乗の一様な下界と r·Ω の一様な上界を仮定した形で
  r_v・r_u の定量的な負値を導き、積 r_u·r_v の明示的な下界
    r_u·r_v ≥ (4·c·c'/M²)·(u₀·v₀)·ω²
  を得る。ここで c・c' は (Dv W)²・(Du W)² の下界、M は r·Ω の上界、
  ω は Ω の下界、[u₀,u₁]×[v₀,v₁] は角から離れた部分長方形である。
  すなわち、m は W の微分の下界の二乗に比例し、r·Ω の上界の二乗に
  反比例する明示形を持つ。

  残りは、m の定量的な評価の実際のくさび解への適用（W の微分の下界や
  r・Ω の一様な評価を実際の解から出すこと）と、ρ そのものの構成である。
-/
import CFT.Spherical.WedgeHorizonRProductSign

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeUniq CFT.WedgeRProductData CFT.CharUniqueness
open CFT.WedgeRProductSign

namespace CFT.WedgeRProductQuant

/-- 実解析の一般補題：微分が −δ 以下で、0 での値が 0 なら、t での値は −δ·t 以下
    （ラグランジュの平均値定理による）。 -/
theorem le_neg_mul_of_deriv_le_neg {f : ℝ → ℝ} {δ t : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hcont : ContinuousOn f (Icc (0 : ℝ) t))
    (hdiff : DifferentiableOn ℝ f (Ioo (0 : ℝ) t))
    (hder : ∀ x ∈ Ioo (0 : ℝ) t, deriv f x ≤ -δ)
    (hf0 : f 0 = 0) :
    f t ≤ -δ * t := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp [hf0]
  · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f htpos hcont hdiff
    have hdc : deriv f c ≤ -δ := hder c hc
    have h1 : deriv f c = (f t - f 0) / t := by
      rw [hceq, sub_zero]
    have hEq : f t - f 0 = deriv f c * t := by
      rw [h1, div_mul_cancel₀ _ (ne_of_gt htpos)]
    rw [hf0, sub_zero] at hEq
    calc f t = deriv f c * t := hEq
      _ ≤ (-δ) * t := mul_le_mul_of_nonneg_right hdc ht
      _ = -δ * t := by ring

/-- v ↦ Dv r/Ω の微分は −(2c/M) 以下（(Dv W)² ≥ c、r·Ω ≤ M のもと）。 -/
theorem Dv_r_div_Om_deriv_le_neg {F : WedgeFields} {a b u v : ℝ} {c M : ℝ}
    (hcon : WedgeConstraints F) (hC2Om : C2On a b F.Om)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hOm : 0 < F.Om u v) (hr : 0 < F.r u v)
    (hc : 0 ≤ c) (hM : 0 < M)
    (hW : c ≤ (Dv F.W u v) ^ 2)
    (hrom : F.r u v * F.Om u v ≤ M)
    (hrvv : HasDerivAt (fun v' => Dv F.r u v') (Dvv F.r u v) v) :
    deriv (fun v' => Dv F.r u v' / F.Om u v') v ≤ -(2 * c / M) := by
  rw [(Dv_r_div_Om_hasDerivAt hcon hC2Om hu hv hOm.ne' hr.ne' hrvv).deriv]
  have hrompos : 0 < F.r u v * F.Om u v := mul_pos hr hOm
  have h1 : 2 * c / M ≤ 2 * (Dv F.W u v) ^ 2 / (F.r u v * F.Om u v) := by
    rw [div_le_div_iff₀ hM hrompos]
    calc 2 * c * (F.r u v * F.Om u v)
        ≤ 2 * (Dv F.W u v) ^ 2 * (F.r u v * F.Om u v) :=
          mul_le_mul_of_nonneg_right (by linarith [hW]) hrompos.le
      _ ≤ 2 * (Dv F.W u v) ^ 2 * M :=
          mul_le_mul_of_nonneg_left hrom (by positivity)
  have h2 : -2 * (Dv F.W u v) ^ 2 / (F.r u v * F.Om u v)
      = -(2 * (Dv F.W u v) ^ 2 / (F.r u v * F.Om u v)) := by ring
  rw [h2]
  exact neg_le_neg h1

/-- r_v の定量的な負値：(Dv W)² ≥ c、r·Ω ≤ M なら Dv r ≤ −(2c/M)·v·Ω。 -/
theorem Dv_r_le_neg_of_DvW_sq_ge {F : WedgeFields} {a b u v : ℝ} {c M : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hcon : WedgeConstraints F)
    (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hc : 0 ≤ c) (hM : 0 < M)
    (hOm : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.Om u' v')
    (hr : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.r u' v')
    (hW : ∀ v' ∈ Icc (0 : ℝ) b, c ≤ (Dv F.W u v') ^ 2)
    (hrom : ∀ v' ∈ Icc (0 : ℝ) b, F.r u v' * F.Om u v' ≤ M)
    (hrvv : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun v'' => Dv F.r u' v'') (Dvv F.r u' v') v') :
    Dv F.r u v ≤ -(2 * c / M) * v * F.Om u v := by
  have hb0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hcont : ContinuousOn (fun v' => Dv F.r u v' / F.Om u v') (Icc (0 : ℝ) v) :=
    (Dv_r_div_Om_continuousOn hC2r hC2Om hu
      (fun v' hv' => (hOm u hu v' hv').ne')).mono (Icc_subset_Icc_right hv.2)
  have hdiff : DifferentiableOn ℝ (fun v' => Dv F.r u v' / F.Om u v')
      (Ioo (0 : ℝ) v) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) b := ⟨hx.1.le, hx.2.le.trans hv.2⟩
    have hd : DifferentiableAt ℝ (fun v' => Dv F.r u v' / F.Om u v') x :=
      (Dv_r_div_Om_hasDerivAt hcon hC2Om hu hxI
        (hOm u hu x hxI).ne' (hr u hu x hxI).ne' (hrvv u hu x hxI)).differentiableAt
    exact hd.differentiableWithinAt
  have hder : ∀ x ∈ Ioo (0 : ℝ) v,
      deriv (fun v' => Dv F.r u v' / F.Om u v') x ≤ -(2 * c / M) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) b := ⟨hx.1.le, hx.2.le.trans hv.2⟩
    exact Dv_r_div_Om_deriv_le_neg hcon hC2Om hu hxI
      (hOm u hu x hxI) (hr u hu x hxI) hc hM (hW x hxI) (hrom x hxI) (hrvv u hu x hxI)
  have hf0 : (fun v' => Dv F.r u v' / F.Om u v') 0 = 0 := by
    simp only [Dv_r_cap_eq_zero heq hdata hC2r ha ha2 hu hb0, zero_div]
  have hq := le_neg_mul_of_deriv_le_neg hv.1 (by positivity : (0:ℝ) ≤ 2 * c / M)
    hcont hdiff hder hf0
  have hOmv : 0 < F.Om u v := hOm u hu v hv
  have hmul : (Dv F.r u v / F.Om u v) * F.Om u v
      ≤ (-(2 * c / M) * v) * F.Om u v :=
    mul_le_mul_of_nonneg_right hq hOmv.le
  rw [div_mul_cancel₀ _ hOmv.ne'] at hmul
  have hEq : (-(2 * c / M) * v) * F.Om u v = -(2 * c / M) * v * F.Om u v := by ring
  rwa [hEq] at hmul

/-- u ↦ Du r/Ω の微分は −(2c'/M) 以下（(Du W)² ≥ c'、r·Ω ≤ M のもと）。 -/
theorem Du_r_div_Om_deriv_le_neg {F : WedgeFields} {a b u v : ℝ} {c' M : ℝ}
    (hcon : WedgeConstraints F) (hC2Om : C2On a b F.Om)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hOm : 0 < F.Om u v) (hr : 0 < F.r u v)
    (hc' : 0 ≤ c') (hM : 0 < M)
    (hW : c' ≤ (Du F.W u v) ^ 2)
    (hrom : F.r u v * F.Om u v ≤ M)
    (hruu : HasDerivAt (fun u' => Du F.r u' v) (Duu F.r u v) u) :
    deriv (fun u' => Du F.r u' v / F.Om u' v) u ≤ -(2 * c' / M) := by
  rw [(Du_r_div_Om_hasDerivAt hcon hC2Om hu hv hOm.ne' hr.ne' hruu).deriv]
  have hrompos : 0 < F.r u v * F.Om u v := mul_pos hr hOm
  have h1 : 2 * c' / M ≤ 2 * (Du F.W u v) ^ 2 / (F.r u v * F.Om u v) := by
    rw [div_le_div_iff₀ hM hrompos]
    calc 2 * c' * (F.r u v * F.Om u v)
        ≤ 2 * (Du F.W u v) ^ 2 * (F.r u v * F.Om u v) :=
          mul_le_mul_of_nonneg_right (by linarith [hW]) hrompos.le
      _ ≤ 2 * (Du F.W u v) ^ 2 * M :=
          mul_le_mul_of_nonneg_left hrom (by positivity)
  have h2 : -2 * (Du F.W u v) ^ 2 / (F.r u v * F.Om u v)
      = -(2 * (Du F.W u v) ^ 2 / (F.r u v * F.Om u v)) := by ring
  rw [h2]
  exact neg_le_neg h1

/-- r_u の定量的な負値：(Du W)² ≥ c'、r·Ω ≤ M なら Du r ≤ −(2c'/M)·u·Ω。 -/
theorem Du_r_le_neg_of_DuW_sq_ge {F : WedgeFields} {a b u v : ℝ} {c' M : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hcon : WedgeConstraints F)
    (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hc' : 0 ≤ c') (hM : 0 < M)
    (hOm : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.Om u' v')
    (hr : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.r u' v')
    (hW : ∀ u' ∈ Icc (0 : ℝ) a, c' ≤ (Du F.W u' v) ^ 2)
    (hrom : ∀ u' ∈ Icc (0 : ℝ) a, F.r u' v * F.Om u' v ≤ M)
    (hruu : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun u'' => Du F.r u'' v') (Duu F.r u' v') u') :
    Du F.r u v ≤ -(2 * c' / M) * u * F.Om u v := by
  have ha0 : (0 : ℝ) ∈ Icc (0 : ℝ) a := ⟨le_rfl, ha.le⟩
  have hcont : ContinuousOn (fun u' => Du F.r u' v / F.Om u' v) (Icc (0 : ℝ) u) :=
    (Du_r_div_Om_continuousOn hC2r hC2Om hv
      (fun u' hu' => (hOm u' hu' v hv).ne')).mono (Icc_subset_Icc_right hu.2)
  have hdiff : DifferentiableOn ℝ (fun u' => Du F.r u' v / F.Om u' v)
      (Ioo (0 : ℝ) u) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨hx.1.le, hx.2.le.trans hu.2⟩
    have hd : DifferentiableAt ℝ (fun u' => Du F.r u' v / F.Om u' v) x :=
      (Du_r_div_Om_hasDerivAt hcon hC2Om hxI hv
        (hOm x hxI v hv).ne' (hr x hxI v hv).ne' (hruu x hxI v hv)).differentiableAt
    exact hd.differentiableWithinAt
  have hder : ∀ x ∈ Ioo (0 : ℝ) u,
      deriv (fun u' => Du F.r u' v / F.Om u' v) x ≤ -(2 * c' / M) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a := ⟨hx.1.le, hx.2.le.trans hu.2⟩
    exact Du_r_div_Om_deriv_le_neg hcon hC2Om hxI hv
      (hOm x hxI v hv) (hr x hxI v hv) hc' hM (hW x hxI) (hrom x hxI) (hruu x hxI v hv)
  have hf0 : (fun u' => Du F.r u' v / F.Om u' v) 0 = 0 := by
    simp only [Du_r_neck_eq_zero heq hdata hC2r hb hv ha0, zero_div]
  have hq := le_neg_mul_of_deriv_le_neg hu.1 (by positivity : (0:ℝ) ≤ 2 * c' / M)
    hcont hdiff hder hf0
  have hOmu : 0 < F.Om u v := hOm u hu v hv
  have hmul : (Du F.r u v / F.Om u v) * F.Om u v
      ≤ (-(2 * c' / M) * u) * F.Om u v :=
    mul_le_mul_of_nonneg_right hq hOmu.le
  rw [div_mul_cancel₀ _ hOmu.ne'] at hmul
  have hEq : (-(2 * c' / M) * u) * F.Om u v = -(2 * c' / M) * u * F.Om u v := by ring
  rwa [hEq] at hmul

/-- まとめ：角から離れた部分長方形上での r_u·r_v の明示的な下界。 -/
theorem rProduct_ge_of_DW_sq_ge {F : WedgeFields} {a b u v u₀ v₀ : ℝ} {c c' M ω : ℝ}
    (heq : WedgeEvolutionEqs F) (hdata : HasWedgeData F)
    (hcon : WedgeConstraints F)
    (hC2r : C2On a b F.r) (hC2Om : C2On a b F.Om)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a < Real.pi / Real.sqrt 2)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (huu₀ : u₀ ≤ u) (hvv₀ : v₀ ≤ v)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hM : 0 < M) (hω : 0 < ω)
    (hOm : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.Om u' v')
    (hr : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b, 0 < F.r u' v')
    (hOmlb : ω ≤ F.Om u v)
    (hWv : ∀ v' ∈ Icc (0 : ℝ) b, c ≤ (Dv F.W u v') ^ 2)
    (hWu : ∀ u' ∈ Icc (0 : ℝ) a, c' ≤ (Du F.W u' v) ^ 2)
    (hromv : ∀ v' ∈ Icc (0 : ℝ) b, F.r u v' * F.Om u v' ≤ M)
    (hromu : ∀ u' ∈ Icc (0 : ℝ) a, F.r u' v * F.Om u' v ≤ M)
    (hrvv : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun v'' => Dv F.r u' v'') (Dvv F.r u' v') v')
    (hruu : ∀ u' ∈ Icc (0 : ℝ) a, ∀ v' ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun u'' => Du F.r u'' v') (Duu F.r u' v') u') :
    (4 * c * c' / M ^ 2) * (u₀ * v₀) * ω ^ 2 ≤ Du F.r u v * Dv F.r u v := by
  have hDv := Dv_r_le_neg_of_DvW_sq_ge heq hdata hcon hC2r hC2Om ha hb ha2
    hu hv hc hM hOm hr hWv hromv hrvv
  have hDu := Du_r_le_neg_of_DuW_sq_ge heq hdata hcon hC2r hC2Om ha hb
    hu hv hc' hM hOm hr hWu hromu hruu
  have hOmu : 0 < F.Om u v := hOm u hu v hv
  have hDv' : Dv F.r u v ≤ -(2 * c / M) * v₀ * ω := by
    have h1 : (2 * c / M) * v₀ * ω ≤ (2 * c / M) * v * F.Om u v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvv₀ (by positivity)) hOmlb
        hω.le (mul_nonneg (by positivity) hv.1)
    have h2 : -(2 * c / M) * v * F.Om u v ≤ -(2 * c / M) * v₀ * ω := by
      have h3 := neg_le_neg h1
      simpa only [neg_mul] using h3
    exact hDv.trans h2
  have hDu' : Du F.r u v ≤ -(2 * c' / M) * u₀ * ω := by
    have h1 : (2 * c' / M) * u₀ * ω ≤ (2 * c' / M) * u * F.Om u v :=
      mul_le_mul (mul_le_mul_of_nonneg_left huu₀ (by positivity)) hOmlb
        hω.le (mul_nonneg (by positivity) hu.1)
    have h2 : -(2 * c' / M) * u * F.Om u v ≤ -(2 * c' / M) * u₀ * ω := by
      have h3 := neg_le_neg h1
      simpa only [neg_mul] using h3
    exact hDu.trans h2
  have hDu0 : Du F.r u v ≤ 0 := by
    have hnn : (0:ℝ) ≤ (2 * c' / M) * u₀ * ω := by positivity
    exact hDu'.trans (by simpa only [neg_mul] using neg_nonpos.mpr hnn)
  have hprod : (-(2 * c' / M) * u₀ * ω) * (-(2 * c / M) * v₀ * ω)
      ≤ Du F.r u v * Dv F.r u v :=
    mul_le_mul_of_nonpos_of_nonpos hDu' hDv' hDu0 (by
      have hnn : (0:ℝ) ≤ (2 * c / M) * v₀ * ω := by positivity
      simpa only [neg_mul] using neg_nonpos.mpr hnn)
  have hMne : M ≠ 0 := ne_of_gt hM
  have hEq : (-(2 * c' / M) * u₀ * ω) * (-(2 * c / M) * v₀ * ω)
      = (4 * c * c' / M ^ 2) * (u₀ * v₀) * ω ^ 2 := by
    field_simp
    ring
  rwa [hEq] at hprod

end CFT.WedgeRProductQuant
