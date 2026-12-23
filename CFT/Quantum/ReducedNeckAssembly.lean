/-
  球対称縮約の組立て：第一変分と α の方程式、縮約作用の密度、
  首の厳密解、Schwarzian 熱力学の規格化

  * 縮約した作用の Euler–Lagrange 係数がすべて消えることと
    α の五つの方程式が同値であること、および α の方程式のもとで
    第一変分が境界項だけになることと 4 次元の EYM 方程式の全成分。
  * 4 次元の Einstein–Hilbert 密度の角度積分と磁気的な
    Yang–Mills 密度を合わせると、Φ = R² の 2 次元ディラトン重力の
    密度 ΦR₂ + (∇Φ)²/(2Φ) の形とポテンシャル U = 2 − 2ℓ²/Φ が
    全微分の項を除いて現れること。
  * 定数 Φ の方程式 U(Φ) = 0、R₂ + U′(Φ) = 0 の解が
    Φ = ℓ²、R₂ = −2/ℓ² だけであることの逆向き、および
    ℓ² = 4πG/g² のもとでの首の 4 次元 Einstein 方程式の成分。
  * JT の規格化 G₂ = G/(4π) で S₀ = πℓ²/G、C = φ_r/(2G) となり、
    log Z の形からエネルギー、エントロピー、比熱の符号が出ること。
-/
import CFT.Spherical.FourDimensionalMatch
import CFT.Quantum.JTFromReduction
import CFT.Spherical.NeckDilatonEquation
import CFT.Spherical.SliceGlobalPhases

open CFT.S4 CFT.S5 CFT.S2 Real

namespace CFT.ReducedNeckAssembly

/-! ### 縮約した作用の第一変分と α の五つの方程式 -/

/-- 種類：組立て定理（Euler–Lagrange 係数の消滅と α の方程式の同値）。
    強さ：抽象的な微分体の上、同期ゲージ N = 1、β = 0 で評価した
    五つの Euler–Lagrange 係数についての同値である。係数に任意の
    重みを掛けた和が消える形で述べる。実際の変分 δ による
    δL の表示は第一変分の恒等式が与えるもので、ゲージを固定した
    点での δ は N と β の係数を見ないため、変分はゲージ固定の前に
    取る読み方である。実関数の偏微分への読み替えは主張しない。
    仮定：A、R、ℓ が 0 でなく、∂_t と ∂_x が可換で ℓ が定数。
    結論：α の五つの方程式がすべて成り立つことと、五つの
    Euler–Lagrange 係数の任意の一次結合が消えることは同値である。 -/
theorem alpha_iff_el_coefficients_vanish {S : Type*} [Field S] [CharZero S]
    (dt dx : Derivation ℤ S S) (A R W l : S) (hA : A ≠ 0) (hR : R ≠ 0)
    (hl : l ≠ 0) (hc : ∀ f, dt (dx f) = dx (dt f)) (hlt : dt l = 0)
    (hlx : dx l = 0) :
    (Hα dt dx A R W l = 0 ∧ Mα dt dx A R W l = 0 ∧ ePα dt dx A R W l = 0 ∧
      eKxα dt dx A R W l = 0 ∧ eKTα dt dx A R W l = 0) ↔
    ∀ uN ub uW uA uR : S,
      uN * EN dt dx 1 A R 0 W l + ub * Eb dt dx 1 A R 0 W l +
        uW * EW dt dx 1 A R 0 W l + uA * EA dt dx 1 A R 0 W l +
        uR * ER dt dx 1 A R 0 W l = 0 := by
  rw [← CFT.S2.el_iff_alpha dt dx A R W l hA hR hl hc hlt hlx]
  constructor
  · rintro ⟨hN, hb, hW, hA', hR'⟩ uN ub uW uA uR
    rw [hN, hb, hW, hA', hR']
    ring
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 := h 1 0 0 0 0
      simpa using h1
    · have h1 := h 0 1 0 0 0
      simpa using h1
    · have h1 := h 0 0 1 0 0
      simpa using h1
    · have h1 := h 0 0 0 1 0
      simpa using h1
    · have h1 := h 0 0 0 0 1
      simpa using h1

/-- 種類：組立て定理（α の方程式から第一変分の境界項形と
    4 次元の全成分へ）。
    強さ：抽象的な微分体の上、同期ゲージ N = 1、β = 0。
    第一変分の恒等式の係数が α の方程式と同値に消えることを使う。
    境界項が実際に消える境界条件は主張しない。
    仮定：球対称な座標の仮定、W が角度方向に定数、ℓ が定数で
    0 でなく、α の五つの方程式、変分 δ が ∂_t、∂_x と可換で
    ℓ を変えないこと。
    結論：縮約したラグランジアンの変分は境界項だけになり、
    4 次元の Einstein 方程式と Yang–Mills 方程式の全成分が成り立つ。 -/
theorem alpha_first_variation_boundary {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (W A R s c l : S)
    (H : SphD d 1 A R s c) (W2 : d 2 W = 0) (W3 : d 3 W = 0)
    (hl0 : d 0 l = 0) (hl1 : d 1 l = 0) (hl : l ≠ 0)
    (hα : Hα (d 0) (d 1) A R W l = 0 ∧ Mα (d 0) (d 1) A R W l = 0 ∧
      ePα (d 0) (d 1) A R W l = 0 ∧ eKxα (d 0) (d 1) A R W l = 0 ∧
      eKTα (d 0) (d 1) A R W l = 0)
    (δ : Derivation ℤ S S) (hδt : ∀ f, δ (d 0 f) = d 0 (δ f))
    (hδx : ∀ f, δ (d 1 f) = d 1 (δ f)) (hδl : δ l = 0) :
    δ (Lag (d 0) (d 1) 1 A R 0 W l) =
        d 0 (Tht (d 0) (d 1) δ 1 A R 0 W l) +
          d 1 (Thx (d 0) (d 1) δ 1 A R 0 W l) ∧
      (∀ μ ν, Ein d (gD 1 A R s) (giD 1 A R s) (GD d 1 A R s c) μ ν
          = 2 * l ^ 2 * Tym (gD 1 A R s) (giD 1 A R s)
              (Fym d (Aym W s c)) μ ν) ∧
      (∀ a n, YMeq d (giD 1 A R s) (1 * A * R ^ 2 * s) (Aym W s c)
          (Fym d (Aym W s c)) a n = 0) := by
  have hEL := (CFT.S2.el_iff_alpha (d 0) (d 1) A R W l H.hA H.hR hl
    (fun f => H.comm 0 1 f) hl0 hl1).2 hα
  obtain ⟨hEN, hEb, hEW, hEA, hER⟩ := hEL
  have hvar := CFT.S2.first_variation (d 0) (d 1) δ 1 A R 0 W l
    one_ne_zero H.hA H.hR (fun f => H.comm 0 1 f) hδt hδx hl0 hl1 hδl
  rw [hEN, hEb, hEW, hEA, hER] at hvar
  refine ⟨?_, (CFT.S2M.full_4d_iff_alpha d W A R s c l H W2 W3 hl0 hl1).2 hα⟩
  rw [hvar]
  ring

/-! ### 球対称の縮約 S₂ の密度 -/

/-- 種類：組立て定理（4 次元の密度から 2 次元のディラトン重力の密度へ）。
    強さ：抽象的な微分体の上の密度の恒等式である。p は π の代わりに
    置いた 0 でない元で、角度積分 4π は 4p として現れ、
    ℓ² = 4pG/g² を仮定する。
    Yang–Mills の項は磁荷 1、W = 0 の密度
    −(2pNA)/(g²R²) として入れる。積分した作用そのものや
    境界項の落とし方は主張しない。
    仮定：球対称な座標の仮定、p、G、g が 0 でなく ℓ² = 4pG/g²。
    結論：角度積分した Einstein–Hilbert 密度と Yang–Mills 密度の和は、
    (NA/(4G))(R²R₂ + 運動項 + 2 − 2ℓ²/R²) から全微分の項を引いた
    ものに等しく、その全微分は ∂_t と ∂_x の形に書ける。
    ここで運動項は (∇Φ)²/(2Φ)（Φ = R²）の展開した形である。 -/
theorem spherical_reduction_density {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S) (N A R s c p G g l : S)
    (H : SphD d N A R s c) (hp : p ≠ 0) (hG : G ≠ 0) (hg : g ≠ 0)
    (hl : l ^ 2 = 4 * p * G / g ^ 2) :
    (4 * p / (16 * p * G)) *
          (N * A * R ^ 2 * Rsc d (giD N A R s) (GD d N A R s c)) -
        2 * p * N * A / (g ^ 2 * R ^ 2) =
      N * A / (4 * G) *
          (R ^ 2 * CFT.JT.R2D d N A +
            2 * (-(N⁻¹ ^ 2 * (d 0 R) ^ 2) + A⁻¹ ^ 2 * (d 1 R) ^ 2) +
            (2 - 2 * l ^ 2 / R ^ 2)) -
        CFT.JT.DivD d N A R / (2 * G) ∧
    CFT.JT.DivD d N A R =
      d 0 (-(A * N⁻¹ * (2 * R * d 0 R))) +
        d 1 (N * A⁻¹ * (2 * R * d 1 R)) := by
  refine ⟨?_, CFT.JT.div_total d N A R H.hN H.hA⟩
  have hN := H.hN
  have hA := H.hA
  have hR := H.hR
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  rw [CFT.JT.reduction_identity d N A R s c H, hl]
  have e1 : 4 * p / (16 * p * G) = 1 / (4 * G) := by
    field_simp
    ring
  have e2 : N * A / (4 * G) * (-(2 * (4 * p * G / g ^ 2) / R ^ 2))
      = -(2 * p * N * A / (g ^ 2 * R ^ 2)) := by
    field_simp
    ring
  rw [e1]
  linear_combination -e2

/-! ### 首 Φ = ℓ² の厳密解 -/

/-- 種類：組立て定理（定数 Φ の方程式の解の同値）。
    強さ：縮約した方程式 U(Φ) = 0 と R₂ + U′(Φ) = 0 の解の
    存在と一意性を合わせた同値である。U′(Φ) は 2ℓ²/Φ² の形で書く。
    仮定：ℓ と Φ が 0 でない。
    結論：二つの方程式が成り立つことと Φ = ℓ²、R₂ = −2/ℓ² は同値である。 -/
theorem neck_exact_iff (l Φ R2 : ℝ) (hl : l ≠ 0) (hΦ : Φ ≠ 0) :
    (CFT.JT.U l Φ = 0 ∧ R2 + 2 * l ^ 2 / Φ ^ 2 = 0) ↔
      (Φ = l ^ 2 ∧ R2 = -2 / l ^ 2) := by
  constructor
  · rintro ⟨hU, hE⟩
    exact CFT.JT.neck_exact l Φ R2 hl hΦ hU hE
  · rintro ⟨rfl, rfl⟩
    have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
    constructor
    · simp only [CFT.JT.U]
      field_simp <;> ring
    · field_simp <;> ring

/-- 種類：組立て定理（首の厳密解と 4 次元の Einstein 方程式の成分）。
    強さ：縮約した方程式では Φ = ℓ²、R₂ = −2/ℓ² が解であること、
    計量 −dt² + cos²(t/ℓ)dz² の曲率の値 2ä/a = −2/ℓ²、
    および混合 Ricci の固有値 (−1, −1, 1, 1)/ℓ² と YM の応力から
    書いた Einstein 方程式の三成分（φφ 成分は θθ 成分と同型のため
    別には書かない）を合わせたものである。Ricci の固有値そのものの
    計量からの導出はここでは主張しない。
    仮定：G、g、ℓ が 0 でなく ℓ² = 4πG/g²、cos(t/ℓ) が 0 でない。
    結論：U(ℓ²) = 0、Φ の方程式が R₂ = −2/ℓ² で成り立ち、
    2ä/a = −2/ℓ² で、スカラー曲率は 0、Einstein 方程式の三成分が成り立つ。 -/
theorem neck_solution_einstein (G g l t : ℝ) (hg : g ≠ 0) (hl : l ≠ 0)
    (hG : G ≠ 0) (hℓ : l ^ 2 = 4 * π * G / g ^ 2)
    (hc : cos (t / l) ≠ 0) :
    CFT.JT.U l (l ^ 2) = 0 ∧
      (-2 / l ^ 2) + 2 * l ^ 2 / (l ^ 2) ^ 2 = 0 ∧
      2 * (-(cos (t / l)) * (1 / l) * (1 / l)) / cos (t / l) = -2 / l ^ 2 ∧
      (let R := -1 / l ^ 2 + -1 / l ^ 2 + 1 / l ^ 2 + 1 / l ^ 2
       R = 0 ∧
        (-1 / l ^ 2 - R / 2 = 8 * π * G * (-CFT.EYM.rho g 0 0 l) ∧
          -1 / l ^ 2 - R / 2 = 8 * π * G * CFT.EYM.pr g 0 0 l ∧
          1 / l ^ 2 - R / 2 = 8 * π * G * CFT.EYM.pT g 0 0 l)) := by
  have hsol := (neck_exact_iff l (l ^ 2) (-2 / l ^ 2) hl
    (pow_ne_zero 2 hl)).2 ⟨rfl, rfl⟩
  have hcurv := (CFT.JT.neck_metric_curvature l t hl hc).2.2
  have hein := CFT.FixGeo.neck_einstein G g l hg hl hG
  exact ⟨hsol.1, hsol.2, hcurv, hein.1, hein.2.2 hℓ⟩

/-! ### Schwarzian の熱力学と規格化 -/

/-- 種類：組立て定理（JT の規格化を入れた Schwarzian の熱力学）。
    強さ：log Z(β) = S₀ + (3/2)log C − (3/2)log β + 2π²C/β の形を
    入力として置いた上での微分と代数である。この形が厳密であることや、
    長い首で Schwarzian の前提が成り立つことは主張しない。
    仮定：G、φ_r、β が正。
    結論：G₂ = G/(4π) の規格化で S₀ = ℓ²/(4G₂)、C = φ_r/(8πG₂) と
    置いた log Z について、E = −∂_β log Z の値、
    S = log Z + βE の値、および T = 1/β での比熱の正値性が出る。 -/
theorem schwarzian_thermodynamics_normalized (G l φr β : ℝ)
    (hG : 0 < G) (hφr : 0 < φr) (hβ : 0 < β) :
    HasDerivAt (CFT.JT.logZ (l ^ 2 / (4 * (G / (4 * π))))
        (φr / (8 * π * (G / (4 * π)))))
        (-(3 / (2 * β) + 2 * π ^ 2 * (φr / (2 * G)) / β ^ 2)) β ∧
      CFT.JT.logZ (l ^ 2 / (4 * (G / (4 * π))))
          (φr / (8 * π * (G / (4 * π)))) β +
          β * (3 / (2 * β) + 2 * π ^ 2 * (φr / (2 * G)) / β ^ 2) =
        π * l ^ 2 / G + 4 * π ^ 2 * (φr / (2 * G)) * (1 / β) +
          3 / 2 * Real.log (1 / β) +
          3 / 2 * (1 + Real.log (φr / (2 * G))) ∧
      0 < 3 / 2 + 4 * π ^ 2 * (φr / (2 * G)) * (1 / β) := by
  have hnorm := CFT.FixNeck.jt_normalization G l φr hG.ne'
  rw [hnorm.2.1, hnorm.2.2]
  have hC : 0 < φr / (2 * G) := div_pos hφr (mul_pos two_pos hG)
  refine ⟨CFT.JT.schwarzian_energy _ _ β hβ,
    CFT.JT.schwarzian_entropy _ _ β hβ, ?_⟩
  exact (CFT.JT.schwarzian_heat_capacity (φr / (2 * G)) (1 / β) hC
    (one_div_pos.mpr hβ)).2

end CFT.ReducedNeckAssembly
