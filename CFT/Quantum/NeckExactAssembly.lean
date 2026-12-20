/-
  首 Φ = ℓ² の厳密解と 4 次元の Einstein 方程式の組立て

  定数 Φ の縮約した方程式 U(Φ) = 0、R₂ + U′(Φ) = 0
  （U(Φ) = 2 − 2ℓ²/Φ）の解は Φ = ℓ²、R₂ = −2/ℓ² だけであり、
  計量 −dt² + cos²(t/ℓ)dz² の 2 次元部分は ä/a = −1/ℓ²、
  すなわち半径 ℓ の AdS₂ である。首 AdS₂ × S² の混合 Ricci の
  固有値は (−1, −1, 1, 1)/ℓ² でスカラー曲率は 0、磁荷 1、W = 0 の
  Yang–Mills の応力は ρ = 1/(2g²ℓ⁴)、p_r = −ρ、p_T = ρ であり、
  Einstein 方程式 G^μ_ν = 8πG T^μ_ν の対角 4 成分がすべて
  成り立つことと ℓ² = 4πG/g² は同値である。同期座標
  −dt² + cos²(t/ℓ)dz² + ℓ²dΩ²、W = 0 では Einstein テンソルと
  Yang–Mills の応力の (0,0)、(1,1)、(2,2)、(0,1) 成分が
  Ein = 2ℓ²Tym の形で一致する。
-/
import CFT.Quantum.ReducedNeckAssembly
import CFT.Quantum.NeckQuantumStress
import CFT.Spherical.GoursatEvolutionConstraints

open Real CFT.S4

namespace CFT.NeckExactAssembly

/-- 種類：組立て定理（首の厳密解、AdS₂ の曲率、4 次元の
    Einstein 方程式の対角 4 成分の同値）。
    強さ：縮約した方程式の解の存在と一意性、a = cos(t/ℓ) の
    微分と 2ä/a の値、応力の値、および混合 Ricci の固有値
    (−1, −1, 1, 1)/ℓ² から書いた Einstein 方程式の対角 4 成分
    （φφ 成分は θθ 成分と同じ横圧 p_T で明示する）が
    ℓ² = 4πG/g² と同値であることを合わせたものである。
    固有値そのものの計量からの導出は
    `neck_ricci_eigenvalues` が静的な座標で与える。縮約した
    方程式の形、Φ = R² の同定、R₂ = 2ä/a の公式は入力である。
    仮定：G、g、ℓ、Φ が 0 でなく、cos(t/ℓ) が 0 でない。
    結論：U(Φ) = 0 かつ R₂ + U′(Φ) = 0 であることと
    Φ = ℓ²、R₂ = −2/ℓ² は同値で、Φ = ℓ²、R₂ = −2/ℓ² は
    実際に方程式をみたし、2ä/a = −2/ℓ²、応力は
    ρ = 1/(2g²ℓ⁴)、p_r = −ρ、p_T = ρ、スカラー曲率は 0、
    Einstein 方程式の対角 4 成分 ⇔ ℓ² = 4πG/g² である。 -/
theorem neck_exact_solution (G g l t Φ R2 : ℝ) (hg : g ≠ 0) (hl : l ≠ 0)
    (hG : G ≠ 0) (hΦ : Φ ≠ 0) (hc : cos (t / l) ≠ 0) :
    ((CFT.JT.U l Φ = 0 ∧ R2 + 2 * l ^ 2 / Φ ^ 2 = 0) ↔
        (Φ = l ^ 2 ∧ R2 = -2 / l ^ 2)) ∧
      (CFT.JT.U l (l ^ 2) = 0 ∧ (-2 / l ^ 2) + 2 * l ^ 2 / (l ^ 2) ^ 2 = 0) ∧
      (HasDerivAt (fun τ => cos (τ / l)) (-(sin (t / l)) * (1 / l)) t ∧
        HasDerivAt (fun τ => -(sin (τ / l)) * (1 / l))
          (-(cos (t / l)) * (1 / l) * (1 / l)) t ∧
        2 * (-(cos (t / l)) * (1 / l) * (1 / l)) / cos (t / l)
          = -2 / l ^ 2) ∧
      (CFT.EYM.rho g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4) ∧
        CFT.EYM.pr g 0 0 l = -(1 / (2 * g ^ 2 * l ^ 4)) ∧
        CFT.EYM.pT g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4)) ∧
      (let R := -1 / l ^ 2 + -1 / l ^ 2 + 1 / l ^ 2 + 1 / l ^ 2
       R = 0 ∧
        ((-1 / l ^ 2 - R / 2 = 8 * π * G * (-CFT.EYM.rho g 0 0 l) ∧
          -1 / l ^ 2 - R / 2 = 8 * π * G * CFT.EYM.pr g 0 0 l ∧
          1 / l ^ 2 - R / 2 = 8 * π * G * CFT.EYM.pT g 0 0 l ∧
          1 / l ^ 2 - R / 2 = 8 * π * G * CFT.EYM.pT g 0 0 l) ↔
          l ^ 2 = 4 * π * G / g ^ 2)) := by
  have hsol := (CFT.ReducedNeckAssembly.neck_exact_iff l (l ^ 2) (-2 / l ^ 2) hl
    (pow_ne_zero 2 hl)).2 ⟨rfl, rfl⟩
  have hein := CFT.FixGeo.neck_einstein G g l hg hl hG
  refine ⟨CFT.ReducedNeckAssembly.neck_exact_iff l Φ R2 hl hΦ, hsol,
    CFT.JT.neck_metric_curvature l t hl hc,
    CFT.EYM.neck_stress g l hg hl, ?_⟩
  intro R
  refine ⟨hein.1, ?_⟩
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact hein.2.1 ⟨h1, h2, h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := hein.2.2 h
    exact ⟨h1, h2, h3, h3⟩

/-- 種類：組立て定理（静的な座標での首の混合 Ricci の固有値）。
    強さ：抽象的な微分体の上、計量 −N²dt² + dx² + ℓ²dΩ² の
    Levi-Civita 接続から計算した Ricci テンソルの混合成分が
    (−1, −1, 1, 1)/ℓ² で、その和（スカラー曲率）が 0 であること。
    同期座標 −dt² + cos²(t/ℓ)dz² + ℓ²dΩ² との座標の対応は
    主張しない。
    仮定：球対称な座標の仮定（A = 1、R = ℓ）、∂_t N = 0、
    ∂_x²N = N/ℓ²、ℓ が定数。
    結論：混合 Ricci の 4 成分は (−ℓ⁻², −ℓ⁻², ℓ⁻², ℓ⁻²) で
    和は 0 である。 -/
theorem neck_ricci_eigenvalues {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N l s c : S) (H : SphD d N 1 l s c)
    (hN0 : d 0 N = 0) (hNxx : d 1 (d 1 N) = N * l⁻¹ ^ 2)
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0) :
    -(N⁻¹ ^ 2) * Ric d (GD d N 1 l s c) 0 0 = -(l⁻¹ ^ 2) ∧
      (1 : S)⁻¹ ^ 2 * Ric d (GD d N 1 l s c) 1 1 = -(l⁻¹ ^ 2) ∧
      l⁻¹ ^ 2 * Ric d (GD d N 1 l s c) 2 2 = l⁻¹ ^ 2 ∧
      l⁻¹ ^ 2 * s⁻¹ ^ 2 * Ric d (GD d N 1 l s c) 3 3 = l⁻¹ ^ 2 ∧
      -(l⁻¹ ^ 2) + -(l⁻¹ ^ 2) + l⁻¹ ^ 2 + l⁻¹ ^ 2 = 0 := by
  have h := CFT.NeckQuantum.neck_ricci d N l s c H hN0 hNxx hl0 hl1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by ring⟩

/-- 種類：組立て定理（同期座標での首の Einstein 方程式の成分）。
    強さ：抽象的な微分体の上、計量 −dt² + C²dz² + ℓ²dΩ²
    （C = cos(t/ℓ) の微分の関係を仮定に置く）、W = 0 で、
    Einstein テンソルと Yang–Mills の応力の (0,0)、(1,1)、
    (2,2)、(0,1) 成分が Ein = 2ℓ²Tym の形で一致すること。
    2ℓ² は 8πG T = 2ℓ²T̂（T = T̂/g²、ℓ² = 4πG/g²）の
    規格化であり、その同定は入力である。(3,3) 成分、その他の
    非対角成分、Yang–Mills 方程式は主張しない。
    仮定：首の座標の仮定（C、Sn、ℓ、s、c の微分の関係）。
    結論：(0,0)、(1,1)、(2,2)、(0,1) 成分で Ein = 2ℓ²Tym
    が成り立つ。 -/
theorem neck_eym_components {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (C Sn l s c : S)
    (H : CFT.S5.NeckData d C Sn l s c) :
    Ein d (gD 1 C l s) (giD 1 C l s) (GD d 1 C l s c) 0 0
        = 2 * l ^ 2 * Tym (gD 1 C l s) (giD 1 C l s) (FT d 0 s) 0 0 ∧
      Ein d (gD 1 C l s) (giD 1 C l s) (GD d 1 C l s c) 1 1
        = 2 * l ^ 2 * Tym (gD 1 C l s) (giD 1 C l s) (FT d 0 s) 1 1 ∧
      Ein d (gD 1 C l s) (giD 1 C l s) (GD d 1 C l s c) 2 2
        = 2 * l ^ 2 * Tym (gD 1 C l s) (giD 1 C l s) (FT d 0 s) 2 2 ∧
      Ein d (gD 1 C l s) (giD 1 C l s) (GD d 1 C l s c) 0 1
        = 2 * l ^ 2 * Tym (gD 1 C l s) (giD 1 C l s) (FT d 0 s) 0 1 :=
  ⟨CFT.S5.neck_00 d C Sn l s c H, CFT.S5.neck_11 d C Sn l s c H,
    CFT.S5.neck_22 d C Sn l s c H, CFT.S5.neck_01 d C Sn l s c H⟩

end CFT.NeckExactAssembly
