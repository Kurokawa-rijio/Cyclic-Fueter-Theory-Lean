import CFT.Junction.E2DtildeDeriv
import CFT.Junction.E2RayNeck

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第18段 (E2-2c-18) (2026-11-24 日中): D̃ < 0 の符号論への一段の単調性の橋。

  命題帳 E2: c-17 で Du D̃ の明示式と光線上の消滅 (Du D̃ = 0 on v = 0、
  Dv D̃ = 0 on u = 0) が閉じ、残るは内部での D̃ < 0 の符号の解析的な証明。
  この段では、Du D̃ < 0 を仮定すれば D̃ < 0 が従うことを示す。
  首の光線 u = 0 の上で D̃ = 0 (e2_neck_dtilde_eq_zero) で、固定した v に対して
  u ↦ D̃(u, v) は Du D̃ < 0 により狭義単調減少なので、u > 0 では D̃(u, v) < 0
  (abstract lemma e2_neg_of_du_neg、strictAntiOn_of_deriv_neg による)。

  二重の道 (Duv D̃ < 0 からの二重単調性) は取らない: 数値では Duv D̃ は
  (u ≈ 0.98–1.0, v ≈ 0.0025–0.0125) の角の近くで正になる点があり
  (N = 400 で 14 点・最大 +0.021、N = 800 で 93 点・最大 +0.031、
  解像度を上げても消えず増える)、矩形全体での Duv D̃ < 0 は数値的に
  クリーンではない。Du D̃ < 0 の方は N = 800 でも最大 +0.0003
  (ノイズレベル) で、Dv D̃ < 0 は全点で成立する。

  残る解析の核心は仮定 hNeg: Du D̃ < 0 (c-17 の分子の符号の鋭い評価)。
  数値の項バランス (numerics/e2_first_deriv_signs.py、N = 400) では、
  Du D̃ の分子の最大の二項 −4(Du W)²r²s (平均 −1.22) と
  2√2·Du W·r³s² (平均 +0.90) がほぼ相殺し、符号補題だけでは符号は
  決まらない。鋭い評価が要る。
  第1微分の単調性の数値診断も同スクリプトで確認 (N = 400、内部 159201 点):
  Du r < 0、Du Ω < 0、Dv Ω < 0、Du W > 0、Dv W ≥ 0、Du r + Dv r < 0 は
  全点で成立。Dv r ≤ 0 は 6.3×10⁻⁸ のノイズレベル
  (5371 点で +6×10⁻⁸ 以下の正値、最大値は v ≈ 0 の層)。
  D̃ < 0 は全点で成立 (最大 −3×10⁻¹⁰、角で 0)。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open scoped Topology

namespace CFT.E2

/-- 抽象の一段の単調性の橋: u 方向の微分が開矩形で負で、u = 0 の光線上で
    0 なら、内部で負になる。 -/
theorem e2_neg_of_du_neg {G : ℝ → ℝ → ℝ} {U V : ℝ}
    (hU : 0 < U) (hV : 0 < V)
    (hDu : ∀ u v, HasDerivAt (fun u' => G u' v) (CFT.Wedge.Du G u v) u)
    (hG0 : ∀ v, G 0 v = 0)
    (hNeg : ∀ u v, 0 < u → u < U → 0 < v → v ≤ V → CFT.Wedge.Du G u v < 0)
    {u v : ℝ} (hu : 0 < u) (huU : u ≤ U) (hv : 0 < v) (hvV : v ≤ V) :
    G u v < 0 := by
  have hcont : ContinuousOn (fun u' => G u' v) (Set.Icc 0 u) := by
    intro s _
    exact (hDu s v).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ interior (Set.Icc (0 : ℝ) u),
      deriv (fun u' => G u' v) s < 0 := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hDu s v).deriv]
    exact hNeg s v hs.1 (lt_of_lt_of_le hs.2 huU) hv hvV
  have hanti : StrictAntiOn (fun u' => G u' v) (Set.Icc 0 u) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 u) hcont hderiv
  have hlt := hanti (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu
  have hlt2 : G u v < G 0 v := hlt
  rw [hG0 v] at hlt2
  exact hlt2

/-- E2 への適用: Du D̃ < 0 (開矩形、v ≤ V まで) なら、矩形の内部で D̃ < 0。
    残る解析の核心は仮定 hNeg (Du D̃ の分子の符号の鋭い評価) のみで、
    混合偏微分 Duv D̃ は要らない。 -/
theorem e2_dtilde_neg_of_du_neg {F : CFT.Wedge.WedgeFields} {U V : ℝ}
    (hU : 0 < U) (hV : 0 < V)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hOm : ∀ u v, HasDerivAt (fun u' => F.Om u' v) (CFT.Wedge.Du F.Om u v) u)
    (hW : ∀ u v, HasDerivAt (fun u' => F.W u' v) (CFT.Wedge.Du F.W u v) u)
    (hDv : ∀ u v, HasDerivAt (fun u' => CFT.Wedge.Dv F.r u' v)
      (CFT.Wedge.Duv F.r u v) u)
    (hDu : ∀ u v, HasDerivAt (fun u' => CFT.Wedge.Du F.r u' v)
      (CFT.Wedge.Duu F.r u v) u)
    (hOmpos : ∀ u v, 0 < F.Om u v)
    (hNeg : ∀ u v, 0 < u → u < U → 0 < v → v ≤ V →
      CFT.Wedge.Du (fun u' v' => e2Dtilde F.Om F.W F.r u' v') u v < 0)
    {u v : ℝ} (hu : 0 < u) (huU : u ≤ U) (hv : 0 < v) (hvV : v ≤ V) :
    e2Dtilde F.Om F.W F.r u v < 0 := by
  apply e2_neg_of_du_neg (G := fun u' v' => e2Dtilde F.Om F.W F.r u' v')
    hU hV _ _ hNeg hu huU hv hvV
  · intro u' v'
    have hder := e2_dtilde_Du F.Om F.W F.r u' v' (hOm u' v') (hW u' v')
      (hDv u' v') (hDu u' v') (hOmpos u' v')
    exact (e2_dtilde_hasDerivAt_u F.Om F.W F.r u' v' (hOm u' v') (hW u' v')
      (hDv u' v') (hDu u' v') (hOmpos u' v')).congr_deriv hder.symm
  · intro v'
    exact e2_neck_dtilde_eq_zero hEv hData hRu hComm v'

end CFT.E2
