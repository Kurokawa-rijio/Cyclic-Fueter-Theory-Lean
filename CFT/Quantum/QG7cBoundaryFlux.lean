/-
  QG7c 二つの鞍点の間の橋・第2段 (c-1) (2026-11-22): 境界フラックスの評価

  命題帳 QG7c-2c: 境界項の評価 (GHY 項 + 源の寄与、対数発散と有限部分 (3/8)S₀ の確認)。
  この段では、その解析的な入力である U_T の境界フラックスと GHY 項を明示的に評価する。
  g = U²δ (U 調和) ではバルクの Einstein–Hilbert 密度は 0 (QG7c-1) で、作用は
  境界項のみに帰着する。動径の U_T = (ℓ/2)(1 + r⁻²) について:
  * 境界フラックスの密度 r³·U·U' = -(ℓ²/2)(1 + r⁻²)、球面 S_R 上のフラックスは
    2π² 倍で -π²ℓ²(1 + R⁻²)、R → ∞ で -π²ℓ² に収束する (有限)。
  * 差し引き済み GHY 項 (3π/4G)·U·R³·U' = -(3πℓ²/8G)(1 + R⁻²)、R → ∞ で
    -(3πℓ²/8G) に収束する (有限)。内側の境界 (喉、ε → 0⁺) では同じ量が
    +(3πℓ²/8G)(1 + ε⁻²) で 1/ε² の冪発散をする。
  * 環状領域 ε < r < R の境界フラックスは π²ℓ²(ε⁻² - R⁻²)、運動エネルギー密度
    |∇U|² = ℓ²r⁻⁶ の積分も同じ値 (発散定理の両辺)。
  すなわち r-球面の切断では喉の寄与は 1/ε² の冪発散で、記録にある対数発散
  (有限部分 (3/8)S₀) はこの正則化では再現されない。対数発散と (3/8)S₀ の
  導出 (どの切断・どの引き算か) は QG7c-2c の残りの核心で、この段では
  対数発散の型 ∫₁^Λ dρ/ρ = log Λ → ∞ だけを形式化して残す。
  sympy で照合済み: U' = -ℓr⁻³、フラックス・GHY・運動エネルギーの恒等式は
  すべて残差 0。
  定理 17 件。
-/
import CFT.Quantum.QG7bHarmonicProfiles
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

open Real Filter
open scoped Topology

namespace CFT.QG7c

/-- U_T の動径形 (QG7b-1 と同じ): U_T(r) = (ℓ/2)(1 + r⁻²)。 -/
noncomputable def qg7cUT (l r : ℝ) : ℝ := (l / 2) * (1 + r⁻¹ ^ 2)

/-- U_T の一階微分の値: U_T'(r) = -ℓ r⁻³。 -/
noncomputable def qg7cUTDeriv (l r : ℝ) : ℝ := (l / 2) * (-2 * r⁻¹ ^ 3)

/-- 境界フラックスの密度 r³·U·U'。 -/
noncomputable def qg7cFlux (l r : ℝ) : ℝ := r ^ 3 * qg7cUT l r * qg7cUTDeriv l r

/-- 球面 S_R 上の境界フラックス ∫_{S_R} U ∂_n U dS = 2π²·r³UU'
    (vol S³ = 2π²)。 -/
noncomputable def qg7cSphereFlux (l R : ℝ) : ℝ := 2 * Real.pi ^ 2 * qg7cFlux l R

/-- 差し引き済み GHY 項: (3π/4G)·U·R³·U'。
    K = 3(1+RU'/U)/(UR) から GHY = (3π/4G)U²R²(1+RU'/U)、
    平坦な背景 (3π/4G)U²R² を引くと (3π/4G)UR³U' になる。 -/
noncomputable def qg7cGHYSub (G l R : ℝ) : ℝ :=
  (3 * Real.pi / (4 * G)) * qg7cUT l R * R ^ 3 * qg7cUTDeriv l R

/-- U_T の一階微分 (QG7b-1 の qg7b_ut_deriv)。 -/
theorem qg7c_ut_hasDerivAt {l r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (l / 2) * (1 + x⁻¹ ^ 2)) (qg7cUTDeriv l r) r :=
  CFT.QG7b.qg7b_ut_deriv hr

/-- U_T' = -ℓ r⁻³。 -/
theorem qg7c_ut_deriv_val {l r : ℝ} :
    qg7cUTDeriv l r = -l * r⁻¹ ^ 3 := by
  simp only [qg7cUTDeriv]
  ring

/-- フラックスの密度: r³·U·U' = -(ℓ²/2)(1 + r⁻²)。 -/
theorem qg7c_flux_eq {l r : ℝ} (hr : r ≠ 0) :
    qg7cFlux l r = -(l ^ 2 / 2) * (1 + r⁻¹ ^ 2) := by
  simp only [qg7cFlux, qg7cUT, qg7cUTDeriv]
  field_simp
  ring

/-- 球面上のフラックス: 2π²·r³UU' = -π²ℓ²(1 + R⁻²)。 -/
theorem qg7c_sphere_flux_eq {l R : ℝ} (hR : R ≠ 0) :
    qg7cSphereFlux l R = -(Real.pi ^ 2 * l ^ 2) * (1 + R⁻¹ ^ 2) := by
  simp only [qg7cSphereFlux, qg7c_flux_eq hR]
  ring

/-- 球面上のフラックスは R → ∞ で -π²ℓ² に収束する (有限)。 -/
theorem qg7c_sphere_flux_tendsto {l : ℝ} :
    Tendsto (fun R : ℝ => qg7cSphereFlux l R) atTop (𝓝 (-(Real.pi ^ 2 * l ^ 2))) := by
  have h1 : Tendsto (fun R : ℝ => R⁻¹ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul tendsto_inv_atTop_zero
    simpa [pow_two] using h
  have h3 : Tendsto (fun R : ℝ => 1 + R⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using h1.const_add (1 : ℝ)
  have h4 : Tendsto (fun R : ℝ => -(Real.pi ^ 2 * l ^ 2) * (1 + R⁻¹ ^ 2))
      atTop (𝓝 (-(Real.pi ^ 2 * l ^ 2))) := by
    simpa using h3.const_mul (-(Real.pi ^ 2 * l ^ 2))
  have heq : (fun R : ℝ => qg7cSphereFlux l R) =ᶠ[atTop]
      (fun R : ℝ => -(Real.pi ^ 2 * l ^ 2) * (1 + R⁻¹ ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact qg7c_sphere_flux_eq (ne_of_gt hR)
  exact Tendsto.congr' heq.symm h4

/-- 環状領域の境界フラックス: 外側 − 内側 = π²ℓ²(ε⁻² − R⁻²)。 -/
theorem qg7c_flux_annulus {l ε R : ℝ} (hε : ε ≠ 0) (hR : R ≠ 0) :
    qg7cSphereFlux l R - qg7cSphereFlux l ε
      = (Real.pi ^ 2 * l ^ 2) * (ε⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  rw [qg7c_sphere_flux_eq hR, qg7c_sphere_flux_eq hε]
  ring

/-- 差し引き済み GHY 項: (3π/4G)·U·R³·U' = -(3πℓ²/8G)(1 + R⁻²)。 -/
theorem qg7c_ghy_sub_eq {G l R : ℝ} (hG : G ≠ 0) (hR : R ≠ 0) :
    qg7cGHYSub G l R = -(3 * Real.pi * l ^ 2 / (8 * G)) * (1 + R⁻¹ ^ 2) := by
  simp only [qg7cGHYSub, qg7cUT, qg7cUTDeriv]
  field_simp
  ring

/-- 差し引き済み GHY 項は R → ∞ で -(3πℓ²/8G) に収束する (有限)。 -/
theorem qg7c_ghy_sub_tendsto {G l : ℝ} (hG : G ≠ 0) :
    Tendsto (fun R : ℝ => qg7cGHYSub G l R) atTop
      (𝓝 (-(3 * Real.pi * l ^ 2 / (8 * G)))) := by
  have h1 : Tendsto (fun R : ℝ => R⁻¹ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul tendsto_inv_atTop_zero
    simpa [pow_two] using h
  have h3 : Tendsto (fun R : ℝ => 1 + R⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using h1.const_add (1 : ℝ)
  have h4 : Tendsto (fun R : ℝ => -(3 * Real.pi * l ^ 2 / (8 * G)) * (1 + R⁻¹ ^ 2))
      atTop (𝓝 (-(3 * Real.pi * l ^ 2 / (8 * G)))) := by
    simpa using h3.const_mul (-(3 * Real.pi * l ^ 2 / (8 * G)))
  have heq : (fun R : ℝ => qg7cGHYSub G l R) =ᶠ[atTop]
      (fun R : ℝ => -(3 * Real.pi * l ^ 2 / (8 * G)) * (1 + R⁻¹ ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact qg7c_ghy_sub_eq hG (ne_of_gt hR)
  exact Tendsto.congr' heq.symm h4

/-- 内側の境界 (喉) の差し引き済み GHY 項は +(3πℓ²/8G)(1 + ε⁻²)。
    外側の GHY 項の符号が反転することに注意 (外向き法線が -∂_r)。 -/
theorem qg7c_inner_ghy_sub_eq {G l ε : ℝ} (hG : G ≠ 0) (hε : ε ≠ 0) :
    -(qg7cGHYSub G l ε) = (3 * Real.pi * l ^ 2 / (8 * G)) * (1 + ε⁻¹ ^ 2) := by
  rw [qg7c_ghy_sub_eq hG hε]
  ring

/-- 内側の差し引き済み GHY 項は ε → 0⁺ で +∞ に発散する (1/ε² の冪発散)。 -/
theorem qg7c_inner_ghy_sub_tendsto_atTop {G l : ℝ} (hG : 0 < G) (hl : l ≠ 0) :
    Tendsto (fun ε : ℝ => (3 * Real.pi * l ^ 2 / (8 * G)) * (1 + ε⁻¹ ^ 2))
      (𝓝[>] 0) atTop := by
  have hpos : 0 < 3 * Real.pi * l ^ 2 / (8 * G) := by
    apply div_pos
    · exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hl)
    · exact mul_pos (by norm_num) hG
  have h1 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun ε : ℝ => (ε⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (n := 2) (show (2 : ℕ) ≠ 0 by norm_num)).comp h1
  have h3 : Tendsto (fun ε : ℝ => 1 + ε⁻¹ ^ 2) (𝓝[>] 0) atTop := by
    have h := tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (1 : ℝ) h2
    exact Tendsto.congr (fun ε => add_comm _ _) h
  exact h3.const_mul_atTop hpos

/-- 運動エネルギー密度 |∇U_T|² = ℓ²r⁻⁶ の原始関数: -(ℓ²/2)r⁻² の微分は ℓ²r⁻³。
    (動径の体積要素 2π²r³dr をかけると被積分関数は 2π²ℓ²r⁻³ になる。) -/
theorem qg7c_kinetic_antideriv {l r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => -(l ^ 2 / 2) * x⁻¹ ^ 2) (l ^ 2 * r⁻¹ ^ 3) r := by
  have h := (CFT.QG7b.qg7b_deriv_inv_sq hr).const_mul (-(l ^ 2 / 2))
  convert h using 1
  ring

/-- 運動エネルギー密度の積分: ∫_ε^R ℓ²r⁻³ dr = (ℓ²/2)(ε⁻² − R⁻²)。
    体積要素 2π²r³ をかけると π²ℓ²(ε⁻² − R⁻²) で、環状領域の境界フラックス
    (qg7c_flux_annulus) と一致する。 -/
theorem qg7c_kinetic_integral {l ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ r in ε..R, l ^ 2 * r⁻¹ ^ 3 = (l ^ 2 / 2) * (ε⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  have hr0 : ∀ r ∈ Set.uIcc ε R, r ≠ 0 := by
    intro r hr
    rcases Set.mem_uIcc.mp hr with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ne_of_gt (lt_of_lt_of_le hε h1)
    · exact ne_of_gt (lt_of_lt_of_le hε (le_trans hεR h1))
  have hdiff : ∀ r ∈ Set.uIcc ε R,
      DifferentiableAt ℝ (fun x : ℝ => -(l ^ 2 / 2) * x⁻¹ ^ 2) r :=
    fun r hr => (qg7c_kinetic_antideriv (hr0 r hr)).differentiableAt
  have hcont : ContinuousOn (fun r : ℝ => l ^ 2 * r⁻¹ ^ 3) (Set.uIcc ε R) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.pow
    exact continuousOn_id.inv₀ hr0
  have hcont_deriv :
      ContinuousOn (deriv (fun x : ℝ => -(l ^ 2 / 2) * x⁻¹ ^ 2)) (Set.uIcc ε R) :=
    hcont.congr (fun r hr => (qg7c_kinetic_antideriv (hr0 r hr)).deriv)
  have hint : IntervalIntegrable
      (deriv (fun x : ℝ => -(l ^ 2 / 2) * x⁻¹ ^ 2)) MeasureTheory.volume ε R :=
    hcont_deriv.intervalIntegrable
  have heq : Set.EqOn (deriv (fun x : ℝ => -(l ^ 2 / 2) * x⁻¹ ^ 2))
      (fun r : ℝ => l ^ 2 * r⁻¹ ^ 3) (Set.uIcc ε R) :=
    fun r hr => (qg7c_kinetic_antideriv (hr0 r hr)).deriv
  rw [← intervalIntegral.integral_congr heq,
    intervalIntegral.integral_deriv_eq_sub hdiff hint]
  ring

/-- 運動エネルギー項の係数: (1/16πG)·6π²ℓ²(ε⁻² − R⁻²) = (3πℓ²/8G)(ε⁻² − R⁻²)。 -/
theorem qg7c_kinetic_total {G l ε R : ℝ} (hG : G ≠ 0) :
    (1 / (16 * Real.pi * G)) * (6 * Real.pi ^ 2 * l ^ 2 * (ε⁻¹ ^ 2 - R⁻¹ ^ 2))
      = (3 * Real.pi * l ^ 2 / (8 * G)) * (ε⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- 差し引き済み GHY 項の両端の合計: 外側 − 内側 = (3πℓ²/8G)(ε⁻² − R⁻²)。 -/
theorem qg7c_ghy_sub_total {G l ε R : ℝ} (hG : G ≠ 0) (hε : ε ≠ 0) (hR : R ≠ 0) :
    qg7cGHYSub G l R - qg7cGHYSub G l ε
      = (3 * Real.pi * l ^ 2 / (8 * G)) * (ε⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  rw [qg7c_ghy_sub_eq hG hR, qg7c_ghy_sub_eq hG hε]
  ring

/-- 境界形の作用の合計 (運動エネルギー + 差し引き済み GHY、両端):
    (3πℓ²/4G)(ε⁻² − R⁻²)。喉 ε → 0⁺ では 1/ε² の冪発散で、対数発散ではない。 -/
theorem qg7c_total_boundary_ut {G l ε R : ℝ} (hG : G ≠ 0) (hε : ε ≠ 0) (hR : R ≠ 0) :
    (1 / (16 * Real.pi * G)) * (6 * Real.pi ^ 2 * l ^ 2 * (ε⁻¹ ^ 2 - R⁻¹ ^ 2))
      + (qg7cGHYSub G l R - qg7cGHYSub G l ε)
      = (3 * Real.pi * l ^ 2 / (4 * G)) * (ε⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  rw [qg7c_kinetic_total hG, qg7c_ghy_sub_total hG hε hR]
  ring

/-- 対数発散の型: ∫₁^Λ dρ/ρ = log Λ。 -/
theorem qg7c_log_integral {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∫ x in (1 : ℝ)..Λ, 1 / x = Real.log Λ := by
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 Λ := by
    intro h
    rcases Set.mem_uIcc.mp h with ⟨h1, -⟩ | ⟨h2, -⟩ <;> linarith
  rw [integral_one_div h0]
  simp

/-- log Λ は Λ → ∞ で +∞ に発散する。 -/
theorem qg7c_log_tendsto_atTop :
    Tendsto Real.log atTop atTop :=
  Real.tendsto_log_atTop

end CFT.QG7c
