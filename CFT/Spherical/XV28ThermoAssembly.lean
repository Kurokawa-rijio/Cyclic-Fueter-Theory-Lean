/-
  球対称な熱力学の組立て:地平線近くのユークリッド計量係数、
  滑らかさの条件からの周期と温度、第二法則の符号

  表面重力を κ = F′/2 とし、動径座標を r = r₊ + κρ²/2 と置く。
  地平線近くで F が線形近似 2κ(r − r₊) で与えられること、
  原点で滑らかであることの要請 κβ = 2π、見かけの地平線に沿った
  半径の変化率の式 (B/r_uv)r_u は入力として明示する。近似の導出
  (Taylor 展開)、ユークリッド化した計量との同定、滑らかさを
  要請すること自体、変化率の式の導出は主張の外に置く。

  ここで示すのは、座標変換の微分 dr/dρ = κρ を実際に微分として
  取り出し、τ 方向の係数が (κρ)²、動径方向の係数の比
  (dr/dρ)²/F が 1 になること、滑らかさの条件をみたす周期が
  β = 4π/F′ のただ一つで温度 1/β = F′/(4π) になること、
  周期と温度の正値性が F′ > 0 と同値であること、第二法則の
  面積の変化率が正になる条件と消える条件がそれぞれ B > 0、
  B = 0 と同値であること、そしてこれらの連言である。
-/
import CFT.Spherical.ClaimAssemblyXV19To28
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open Real

namespace CFT.XV28Assembly

/-- 種類：小命題（動径座標変換の微分）。
    強さ：座標の置き方 r = r₊ + κρ²/2 を関数として与えた上での
    微分の計算。この置き方が地平線近くの良い座標であることの
    幾何学的な根拠は含まない。
    仮定：なし。
    結論：r(ρ) = r₊ + κρ²/2 の ρ における微分は κρ である -/
theorem xv28_radial_coordinate_deriv (k rp ρ : ℝ) :
    HasDerivAt (fun x : ℝ => rp + k * x ^ 2 / 2) (k * ρ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have h2 := ((h1.const_mul k).div_const 2).const_add rp
  convert h2 using 1
  ring

/-- 種類：組立て定理（ユークリッド計量の係数）。
    強さ：表面重力 κ = F′/2 と、地平線近くで F が線形近似
    2κ(r − r₊) で与えられること、座標の置き方 r = r₊ + κρ²/2 が
    与えられた上での主張である。線形近似の導出と、係数を
    ユークリッド化した計量 F dτ² + dr²/F の係数と読む同定は
    含まない。
    仮定：F′ ≠ 0、ρ ≠ 0。
    結論：τ 方向の係数 2κ(r(ρ) − r₊) は (κρ)² に等しく、
    動径方向の係数の比 (dr/dρ)²/(2κ(r(ρ) − r₊)) は 1 であり、
    dr/dρ = κρ が微分として成り立つ。すなわち係数は
    ρ²(κ dτ)² + dρ² の形になる -/
theorem xv28_euclidean_coefficients (F' rp ρ : ℝ) (hF : F' ≠ 0) (hρ : ρ ≠ 0) :
    2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp) = ((F' / 2) * ρ) ^ 2
      ∧ (deriv (fun x : ℝ => rp + (F' / 2) * x ^ 2 / 2) ρ) ^ 2
          / (2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp)) = 1
      ∧ HasDerivAt (fun x : ℝ => rp + (F' / 2) * x ^ 2 / 2) ((F' / 2) * ρ) ρ := by
  have hk : F' / 2 ≠ 0 := div_ne_zero hF (by norm_num)
  have hcone := CFT.ClaimAssemblyXV19.xv28_cone_coefficients
    (2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp)) (F' / 2) ρ
    (rp + (F' / 2) * ρ ^ 2 / 2) rp hk hρ rfl (by ring)
  have hderiv := xv28_radial_coordinate_deriv (F' / 2) rp ρ
  refine ⟨hcone.1, ?_, hderiv⟩
  rw [hderiv.deriv]
  exact hcone.2

/-- 種類：組立て定理（滑らかさの条件をみたす周期の一意性と温度）。
    強さ：表面重力 κ = F′/2 と滑らかさの条件 κβ = 2π が与えられた
    上での主張である。滑らかさを要請すること自体は外部の原理で
    あり、ここでは条件の形だけを扱う。
    仮定：F′ ≠ 0。
    結論：滑らかさの条件をみたす周期 β はただ一つ存在し、それは
    β = 4π/F′ で、温度 1/β は F′/(4π) になる -/
theorem xv28_smooth_period_unique (F' : ℝ) (hF : F' ≠ 0) :
    ∃! β, (F' / 2) * β = 2 * π ∧ β = 4 * π / F' ∧ 1 / β = F' / (4 * π) := by
  refine ⟨4 * π / F', ⟨CFT.SC.sc_temperature F' hF, rfl, by rw [one_div, inv_div]⟩, ?_⟩
  intro β hβ
  exact hβ.2.1

/-- 種類：小命題（周期と温度の正値性）。
    強さ：周期が β = 4π/F′ と与えられた上での符号の判定。
    F′ > 0 が地平線の外側の条件であることの幾何学的な根拠は
    含まない。
    仮定：β = 4π/F′。
    結論：β > 0 と F′ > 0 は同値であり、温度 1/β > 0 と
    F′ > 0 も同値である -/
theorem xv28_period_temperature_pos_iff (F' β : ℝ) (hβ : β = 4 * π / F') :
    (0 < β ↔ 0 < F') ∧ (0 < 1 / β ↔ 0 < F') := by
  have h4 : (0 : ℝ) < 4 * π := mul_pos (by norm_num) Real.pi_pos
  have hfirst : 0 < β ↔ 0 < F' := by
    constructor
    · intro h
      rw [hβ] at h
      rcases lt_trichotomy F' 0 with hlt | heq | hgt
      · have hneg := div_neg_of_pos_of_neg h4 hlt
        linarith
      · rw [heq] at h
        simp at h
      · exact hgt
    · intro h
      rw [hβ]
      exact div_pos h4 h
  refine ⟨hfirst, ?_⟩
  rw [one_div, inv_pos]
  exact hfirst

/-- 種類：組立て定理（第二法則の等号条件と狭義の形）。
    強さ：見かけの地平線に沿った半径の変化率の式 (B/r_uv)r_u と
    面積 4πr² の変化率の式 8πr(B/r_uv)r_u が与えられた上での
    主張である。その式の導出は含まない。
    仮定：r_uv < 0、r_u < 0、r > 0。
    結論：面積の変化率は B > 0 のときに限り正であり、
    B = 0 のときに限り消える -/
theorem xv28_second_law_strict_iff (B ruv ru r : ℝ)
    (hruv : ruv < 0) (hru : ru < 0) (hr : 0 < r) :
    (0 < 8 * π * r * (B / ruv * ru) ↔ 0 < B)
      ∧ (8 * π * r * (B / ruv * ru) = 0 ↔ B = 0) := by
  have hruv0 : ruv ≠ 0 := ne_of_lt hruv
  have hC : 0 < 8 * π * r * (ru / ruv) :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hr)
      (div_pos_of_neg_of_neg hru hruv)
  have hfact : 8 * π * r * (B / ruv * ru) = (8 * π * r * (ru / ruv)) * B := by
    field_simp
    ring
  rw [hfact]
  constructor
  · constructor
    · intro h
      by_contra hB
      push_neg at hB
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hC.le hB
      linarith
    · intro h
      exact mul_pos hC h
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with hC0 | hB
      · linarith
      · exact hB
    · intro h
      rw [h, mul_zero]

/-- 種類：組立て定理（球対称な熱力学の連言）。
    強さ：表面重力 κ = F′/2、地平線近くで F が線形近似
    2κ(r − r₊) で与えられること、座標の置き方 r = r₊ + κρ²/2、
    滑らかさの条件 κβ = 2π、見かけの地平線に沿った半径の
    変化率の式 (B/r_uv)r_u が与えられた上での主張である。
    線形近似の導出、ユークリッド化した計量との同定、滑らかさを
    要請すること自体、変化率の式の導出、第一法則と第三法則は
    含まない。
    仮定：F′ ≠ 0、ρ ≠ 0、κβ = 2π、エネルギーの流入 B ≥ 0、
    r_uv < 0、r_u < 0、半径 r ≥ 0。
    結論：τ 方向の係数は (κρ)²、動径方向の係数の比は 1 であり、
    周期は β = 4π/F′、温度は 1/β = F′/(4π) であり、面積
    4πr² の変化率 8πr(B/r_uv)r_u は負にならない -/
theorem xv28_thermodynamics_assembly (F' β B ruv ru r rp ρ : ℝ)
    (hF : F' ≠ 0) (hρ : ρ ≠ 0)
    (hsmooth : (F' / 2) * β = 2 * π)
    (hB : 0 ≤ B) (hruv : ruv < 0) (hru : ru < 0) (hr : 0 ≤ r) :
    (2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp) = ((F' / 2) * ρ) ^ 2
      ∧ (deriv (fun x : ℝ => rp + (F' / 2) * x ^ 2 / 2) ρ) ^ 2
          / (2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp)) = 1)
    ∧ (β = 4 * π / F' ∧ 1 / β = F' / (4 * π))
    ∧ 0 ≤ 8 * π * r * (B / ruv * ru) := by
  have hcoef := xv28_euclidean_coefficients F' rp ρ hF hρ
  have htemp := CFT.ClaimAssemblyXV19.xv28_temperature_iff F' β hF
  have hβ : β = 4 * π / F' := htemp.1.mp hsmooth
  exact ⟨⟨hcoef.1, hcoef.2.1⟩, ⟨hβ, htemp.2 hβ⟩,
    CFT.ClaimAssemblyXV19.xv28_second_law_area B ruv ru r hB hruv hru hr⟩

end CFT.XV28Assembly
