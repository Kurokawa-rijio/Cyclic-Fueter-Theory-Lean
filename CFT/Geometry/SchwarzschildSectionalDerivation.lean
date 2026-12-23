/-
  静的球対称計量の断面曲率の公式の成分計算。

  空間計量を座標 (r, θ, ϕ)（添字 0, 1, 2）で
    h = f(r)⁻¹dr² + r²dθ² + r²sin²θdϕ²
  とする。一点での値を f、f′、f′′、r、s = sin θ、c = cos θ として与え、
  計量・逆計量・それらの微分を成分で定義し、Christoffel 記号と
  Riemann テンソルを一般の公式から組み立てると、断面曲率は
    K(動径, 角) = R^θ_{rθr}/h_rr = −f′/(2r)、
    K(角, 角) = R^ϕ_{θϕθ}/h_θθ = (1 − f)/r²
  になる。f′′ は途中で打ち消し合い、結果に現れない。
  Ricci テンソルの正規直交成分も
    R_r̂r̂ = −f′/r、
    R_θ̂θ̂ = R_ϕ̂ϕ̂ = (−rf′/2 − f + 1)/r²
  と計算できる。f(r) = 1 − 2M/r を代入すると断面曲率は
  (−μ, −μ, 2μ)、Ricci 固有値は (−2μ, μ, μ)（μ = M/r³）となり、
  条件 (I) は成り立たない
  （`CFT.SchwarzschildCurvature.schwarzschild_not_condition_I` への接続）。

  残る同定：f、f′、f′′ が実際の関数の値と微分の値であること。
  計量の成分の微分が商・積の微分に一致することは実関数の補題として示す。
-/
import CFT.Geometry.SchwarzschildSectionalCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.SchwarzschildSectionalDerivation

/-! ### 静的球対称の空間計量とその微分（成分） -/

/-- 空間計量 h = diag(f⁻¹, r², r²s²)（定義）。s = sin θ -/
noncomputable def g (f r s : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then ![1 / f, r ^ 2, r ^ 2 * s ^ 2] i else 0

/-- 逆計量 h^{ij} = diag(f, r⁻², r⁻²s⁻²)（定義） -/
noncomputable def gInv (f r s : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then ![f, 1 / r ^ 2, 1 / (r ^ 2 * s ^ 2)] i else 0

/-- 計量の微分 ∂_e h_ij（定義）：r 微分で ∂_r(f⁻¹) = −f′/f²、
    ∂_r(r²) = 2r、∂_r(r²s²) = 2rs²、θ 微分で ∂_θ(r²s²) = 2r²sc。
    fp は f′ の値、c = cos θ -/
noncomputable def dg (f fp r s c : ℝ) (e i j : Fin 3) : ℝ :=
  if i = j then
    (if e = 0 then ![-fp / f ^ 2, 2 * r, 2 * r * s ^ 2] i
     else if e = 1 then ![0, 0, 2 * r ^ 2 * s * c] i else 0)
  else 0

/-- 計量の 2 階微分 ∂_{e₂}∂_{e₁} h_ij（定義）：
    ∂_r²(f⁻¹) = −f′′/f² + 2f′²/f³、∂_r²(r²) = 2、∂_r²(r²s²) = 2s²、
    ∂_θ∂_r(r²s²) = 4rsc、∂_θ²(r²s²) = 2r²(c² − s²)。
    fpp は f′′ の値 -/
noncomputable def ddg (f fp fpp r s c : ℝ) (e2 e1 i j : Fin 3) : ℝ :=
  if i = j then
    (if e2 = 0 ∧ e1 = 0 then ![-fpp / f ^ 2 + 2 * fp ^ 2 / f ^ 3, 2, 2 * s ^ 2] i
     else if (e2 = 0 ∧ e1 = 1) ∨ (e2 = 1 ∧ e1 = 0) then ![0, 0, 4 * r * s * c] i
     else if e2 = 1 ∧ e1 = 1 then ![0, 0, 2 * r ^ 2 * (c ^ 2 - s ^ 2)] i else 0)
  else 0

/-- 逆計量の微分（定義）：対角計量では ∂_e h^{ii} = −(∂_e h_ii)/h_ii²、
    非対角成分は 0 -/
noncomputable def dgInv (f fp r s c : ℝ) (e i j : Fin 3) : ℝ :=
  if i = j then -(dg f fp r s c e i i) / (g f r s i i) ^ 2 else 0

/-! ### Christoffel 記号・Riemann テンソル・Ricci テンソル（一般の公式） -/

/-- 第 1 種の Christoffel 記号 Γ_abc = ½(∂_b h_ac + ∂_c h_ab − ∂_a h_bc)（定義） -/
noncomputable def chr1 (f fp r s c : ℝ) (a b cc : Fin 3) : ℝ :=
  (dg f fp r s c b a cc + dg f fp r s c cc a b - dg f fp r s c a b cc) / 2

/-- 第 2 種の Christoffel 記号 Γ^a_bc = Σ_d h^{ad}Γ_dbc（定義） -/
noncomputable def chr (f fp r s c : ℝ) (a b cc : Fin 3) : ℝ :=
  ∑ d, gInv f r s a d * chr1 f fp r s c d b cc

/-- Christoffel 記号の微分（定義）：
    ∂_eΓ^a_bc = Σ_d ((∂_e h^{ad})Γ_dbc + h^{ad}∂_eΓ_dbc)、
    ∂_eΓ_dbc = ½(∂_e∂_b h_dc + ∂_e∂_c h_db − ∂_e∂_d h_bc) -/
noncomputable def dchr (f fp fpp r s c : ℝ) (e a b cc : Fin 3) : ℝ :=
  ∑ d, (dgInv f fp r s c e a d * chr1 f fp r s c d b cc
    + gInv f r s a d * ((ddg f fp fpp r s c e b d cc
        + ddg f fp fpp r s c e cc d b - ddg f fp fpp r s c e d b cc) / 2))

/-- Riemann テンソル（定義）：
    R^a_bcd = ∂_cΓ^a_db − ∂_dΓ^a_cb
      + Σ_e (Γ^a_ceΓ^e_db − Γ^a_deΓ^e_cb) -/
noncomputable def riem (f fp fpp r s c : ℝ) (a b cc d : Fin 3) : ℝ :=
  dchr f fp fpp r s c cc a d b - dchr f fp fpp r s c d a cc b
    + ∑ e, (chr f fp r s c a cc e * chr f fp r s c e d b
        - chr f fp r s c a d e * chr f fp r s c e cc b)

/-- Ricci テンソル（定義）：
    R_bd = Σ_a ∂_aΓ^a_bd − Σ_a ∂_dΓ^a_ba
      + Σ_{a,e} Γ^a_aeΓ^e_bd − Σ_{a,e} Γ^a_deΓ^e_ba -/
noncomputable def ric (f fp fpp r s c : ℝ) (b d : Fin 3) : ℝ :=
  ∑ a, dchr f fp fpp r s c a a b d - ∑ a, dchr f fp fpp r s c d a b a
    + ∑ a, ∑ e, chr f fp r s c a a e * chr f fp r s c e b d
    - ∑ a, ∑ e, chr f fp r s c a d e * chr f fp r s c e b a

/-- 断面曲率 K(動径, 角)（定義）：R^θ_{rθr}/h_rr。
    正規直交枠では R_{θ̂r̂θ̂r̂} に等しい -/
noncomputable def kRad (f fp fpp r s c : ℝ) : ℝ :=
  riem f fp fpp r s c 1 0 1 0 / g f r s 0 0

/-- 断面曲率 K(角, 角)（定義）：R^ϕ_{θϕθ}/h_θθ。
    正規直交枠では R_{ϕ̂θ̂ϕ̂θ̂} に等しい -/
noncomputable def kAng (f fp fpp r s c : ℝ) : ℝ :=
  riem f fp fpp r s c 2 1 2 1 / g f r s 1 1

/-! ### 成分の微分の実関数への同定 -/

/-- 補題（計算・軽）：∂_r(f(r)⁻¹) = −f′/f(r)²。
    `dg` の (r, r, r) 成分の同定。
    仮定：f が r で微分可能で f(r) ≠ 0 -/
theorem dg_inv (f : ℝ → ℝ) (fp r : ℝ) (hf : HasDerivAt f fp r)
    (hf0 : f r ≠ 0) :
    HasDerivAt (fun r => (f r)⁻¹) (-fp / f r ^ 2) r :=
  (hf.inv hf0).congr_deriv (by ring)

/-- 補題（計算・軽）：∂_r(r²) = 2r（r² は r·r と書く）。
    `dg` の (r, θ, θ) 成分の同定。仮定なし -/
theorem dg_r_sq (r : ℝ) : HasDerivAt (fun r => r * r) (2 * r) r :=
  ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).congr_deriv (by ring)

/-- 補題（計算・軽）：r を固定して ∂_θ(r²sin²θ) = 2r²sinθcosθ。
    `dg` の (θ, ϕ, ϕ) 成分の同定。仮定なし -/
theorem dg_theta (r θ : ℝ) :
    HasDerivAt (fun θ => r ^ 2 * (Real.sin θ * Real.sin θ))
      (2 * r ^ 2 * Real.sin θ * Real.cos θ) θ :=
  (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul
    (r ^ 2)).congr_deriv (by ring)

/-- 補題（計算・中）：∂_r(−f′/f²) = −f′′/f² + 2f′²/f³。
    `ddg` の (r, r, r, r) 成分の同定。
    仮定：f、f′ の切り口が r で微分可能で f(r) ≠ 0 -/
theorem ddg_inv (f fp : ℝ → ℝ) (fpp r : ℝ)
    (hf : HasDerivAt f (fp r) r) (hfp : HasDerivAt fp fpp r)
    (hf0 : f r ≠ 0) :
    HasDerivAt (fun r => -fp r / f r ^ 2)
      (-fpp / f r ^ 2 + 2 * fp r ^ 2 / f r ^ 3) r := by
  have h := (hfp.neg.div (hf.pow 2) (pow_ne_zero 2 hf0))
  refine h.congr_deriv ?_
  field_simp
  ring

/-! ### 断面曲率と Ricci テンソルの公式 -/

set_option maxHeartbeats 1600000 in
/-- 定理（計算・中）：断面曲率 K(動径, 角) = −f′/(2r)。
    成分を一般の公式に代入して計算する。f′′ は現れない。
    種類：定理／強さ：計量の成分・微分・2 階微分からの直接計算／
    仮定：f ≠ 0、r ≠ 0、s ≠ 0 -/
theorem kRad_eq (f fp fpp r s c : ℝ) (hf : f ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) : kRad f fp fpp r s c = -fp / (2 * r) := by
  simp [kRad, riem, ric, chr, dchr, chr1, dgInv, g, gInv, dg, ddg,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    first | (field_simp; ring) | (field_simp; done) | ring

set_option maxHeartbeats 1600000 in
/-- 定理（計算・中）：断面曲率 K(角, 角) = (1 − f)/r²。
    成分を一般の公式に代入して計算する。f′′ は現れない。
    種類：定理／強さ：計量の成分・微分・2 階微分からの直接計算／
    仮定：f ≠ 0、r ≠ 0、s ≠ 0 -/
theorem kAng_eq (f fp fpp r s c : ℝ) (hf : f ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) : kAng f fp fpp r s c = (1 - f) / r ^ 2 := by
  simp [kAng, riem, ric, chr, dchr, chr1, dgInv, g, gInv, dg, ddg,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    first | (field_simp; ring) | (field_simp; done) | ring

set_option maxHeartbeats 1600000 in
/-- 定理（計算・中）：Ricci テンソルの正規直交成分は
    R_r̂r̂ = −f′/r、R_θ̂θ̂ = R_ϕ̂ϕ̂ = (−rf′/2 − f + 1)/r²。
    種類：定理／強さ：成分レベルの直接計算／
    仮定：f ≠ 0、r ≠ 0、s ≠ 0 -/
theorem ric_diag_eq (f fp fpp r s c : ℝ) (hf : f ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) :
    ric f fp fpp r s c 0 0 / g f r s 0 0 = -fp / r
      ∧ ric f fp fpp r s c 1 1 / g f r s 1 1
          = (-r * fp / 2 - f + 1) / r ^ 2
      ∧ ric f fp fpp r s c 2 2 / g f r s 2 2
          = (-r * fp / 2 - f + 1) / r ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ric, chr, dchr, chr1, dgInv, g, gInv, dg, ddg,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    first | (field_simp; ring) | (field_simp; done) | ring

/-! ### Schwarzschild への代入と条件 (I) の否定 -/

/-- 組立て定理（計算・中）：f(r) = 1 − 2M/r では、断面曲率は
    K(動径, 角) = −M/r³、K(角, 角) = 2M/r³、Ricci 固有値は
    (−2μ, μ, μ)（μ = M/r³）となり、条件 (I) は成り立たない。
    断面曲率の公式は `kRad_eq`、`kAng_eq` で成分から導出し、
    条件 (I) の否定は
    `CFT.SchwarzschildCurvature.schwarzschild_not_condition_I` による。
    f′′ の値は結果に現れないため任意の実数として置く。
    種類：組立て定理／強さ：断面曲率の公式の入力が解消され、
    残る仮定は f、f′ の同定のみ／
    仮定：M ≠ 0、r ≠ 0、ℓ ≠ 0、s ≠ 0、1 − 2M/r ≠ 0 -/
theorem schwarzschild_sectional_derived (M r l fpp s c : ℝ)
    (hM : M ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (hf : 1 - 2 * M / r ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 - 2 * M / y) (2 * M / r ^ 2) r
      ∧ kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c = -(M / r ^ 3)
      ∧ kAng (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c = 2 * (M / r ^ 3)
      ∧ kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
          + kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
          = -2 * (M / r ^ 3)
      ∧ kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
          + kAng (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
          = M / r ^ 3
      ∧ ¬ ((-2 * (M / r ^ 3)) + (M / r ^ 3) + (M / r ^ 3)
          = l ^ 2 / 2 * (4 * ((-(M / r ^ 3)) ^ 2 + (-(M / r ^ 3)) ^ 2
            + (2 * (M / r ^ 3)) ^ 2))) := by
  have hrad : kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
      = -((2 * M / r ^ 2) / (2 * r)) := by
    rw [kRad_eq _ _ _ _ _ _ hf hr hs]
    ring
  have hang : kAng (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c
      = (1 - (1 - 2 * M / r)) / r ^ 2 :=
    kAng_eq _ _ _ _ _ _ hf hr hs
  exact CFT.SchwarzschildCurvature.schwarzschild_not_condition_I M r l
    (kRad (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c)
    (kAng (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c)
    hM hr hl hrad hang

/-- 系（計算・中）：Schwarzschild では Ricci テンソルの正規直交成分は
    (−2μ, μ, μ)（μ = M/r³）である。
    種類：系／強さ：`ric_diag_eq` への f、f′ の代入／
    仮定：r ≠ 0、s ≠ 0、1 − 2M/r ≠ 0 -/
theorem schwarzschild_ricci_diag (M r fpp s c : ℝ) (hr : r ≠ 0)
    (hs : s ≠ 0) (hf : 1 - 2 * M / r ≠ 0) :
    ric (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c 0 0
        / g (1 - 2 * M / r) r s 0 0 = -2 * (M / r ^ 3)
      ∧ ric (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c 1 1
          / g (1 - 2 * M / r) r s 1 1 = M / r ^ 3
      ∧ ric (1 - 2 * M / r) (2 * M / r ^ 2) fpp r s c 2 2
          / g (1 - 2 * M / r) r s 2 2 = M / r ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := ric_diag_eq (1 - 2 * M / r) (2 * M / r ^ 2)
    fpp r s c hf hr hs
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; ring
  · rw [h1]; field_simp; ring
  · rw [h2]; field_simp; ring

end CFT.SchwarzschildSectionalDerivation
