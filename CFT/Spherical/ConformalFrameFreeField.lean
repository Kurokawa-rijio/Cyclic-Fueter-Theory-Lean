/-
  共形の枠での重力と Yang–Mills 場の分離

  計量を g = Ω²ĝ（ĝ は静的宇宙 ℝ × S³ の計量）と書く。重力の側では
  Einstein–Hilbert の密度 √(−det g) R が Ω の 2 次式
  6Ω² − 6Ω□̂Ω になる（`CFT.ConformalEHDensity`）。Yang–Mills の側では
  密度 √(−det g) g^{ac}g^{bd}F_{ab}F_{cd} について、体積要素の
  Ω⁴ と逆計量 2 個の Ω⁻² ずつがちょうど打ち消し合い、密度は
  ĝ の上の密度に等しく Ω を含まない。したがって任意の定数係数で
  足し合わせた全密度にも Ω と場の強さの交差項は現れない。両者が
  結合するのは拘束（全体の応力が 0）の側だけであり、帽子では
  Ω の負のエネルギーと Yang–Mills のエネルギーの和が 0 であること
  と ℓ² = 4πG/g² が同値である。

  ここではスカラー曲率の共形変換公式、Yang–Mills 密度の同定、
  一様モードのエネルギーの同定は仮定として明示する。それら自体の
  導出（計量からの曲率の計算、S³ 上の積分）は扱わない。
-/
import CFT.Spherical.ConformalFrameEHDensity
import CFT.Spherical.ConformalFrameOmega
import Mathlib.Tactic

open Real

namespace CFT.ConformalFreeField

/-- 定理（計算・軽）：4 次元の Yang–Mills 密度は共形不変である。
    体積要素 √(−det g) = Ω⁴ と、逆計量 2 個が与える因子
    (Ω²)⁻¹(Ω²)⁻¹ = Ω⁻⁴ が打ち消し合い、密度は ĝ の上の密度
    `FsqHat`（ĝ で縮約した場の強さの 2 乗）に等しく、Ω を含まない。
    種類：定理／強さ：`CFT.ConformalEHDensity.sqrt_neg_det_conformal`
    と冪の計算／仮定：Ω > 0、det g = −Ω⁸、密度の同定
    `ymDensity = √(−det g) · (Ω²)⁻¹ · (Ω²)⁻¹ · FsqHat`
    （逆計量が g^{ab} = Ω⁻²ĝ^{ab} であることの帰結として置く） -/
theorem ym_density_conformal_invariant (Ω detg ymDensity FsqHat : ℝ)
    (hΩ : 0 < Ω) (hdet : detg = -Ω ^ 8)
    (hym : ymDensity
      = Real.sqrt (-detg) * (Ω ^ 2)⁻¹ * (Ω ^ 2)⁻¹ * FsqHat) :
    ymDensity = FsqHat := by
  rw [hym, CFT.ConformalEHDensity.sqrt_neg_det_conformal Ω detg hΩ.le hdet]
  have hΩ' : Ω ≠ 0 := hΩ.ne'
  field_simp
  ring

/-- 系（計算・軽）：Yang–Mills 密度は Ω の値によらない。異なる
    共形因子 Ω₁、Ω₂ に対しても、ĝ の上の密度が同じなら物理の密度は
    等しい。これが「Ω と直接は結合しない」の密度レベルの内容である。
    種類：系／強さ：`ym_density_conformal_invariant` の二つの場合の
    合成／仮定：両側で同定理と同じ仮定 -/
theorem ym_density_independent_of_omega
    (Ω₁ Ω₂ detg₁ detg₂ ym₁ ym₂ FsqHat : ℝ)
    (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    (hdet₁ : detg₁ = -Ω₁ ^ 8) (hdet₂ : detg₂ = -Ω₂ ^ 8)
    (hym₁ : ym₁ = Real.sqrt (-detg₁) * (Ω₁ ^ 2)⁻¹ * (Ω₁ ^ 2)⁻¹ * FsqHat)
    (hym₂ : ym₂ = Real.sqrt (-detg₂) * (Ω₂ ^ 2)⁻¹ * (Ω₂ ^ 2)⁻¹ * FsqHat) :
    ym₁ = ym₂ := by
  rw [ym_density_conformal_invariant Ω₁ detg₁ ym₁ FsqHat hΩ₁ hdet₁ hym₁,
    ym_density_conformal_invariant Ω₂ detg₂ ym₂ FsqHat hΩ₂ hdet₂ hym₂]

/-- 定理（計算・軽）：一様モードの Ω のエネルギー
    H_Ω = −(3π/4G)(Ω̇² + Ω²) は G > 0 で非正であり、0 になるのは
    Ω = Ω̇ = 0 のときに限る。運動項の符号が負であることの内容である。
    種類：定理／強さ：平方の非負性と係数の符号／仮定：G > 0。
    H_Ω のこの形自体（Einstein–Hilbert 作用を共形変換して S³ で
    積分した結果）は同定として置き、ここでは符号だけを示す -/
theorem omega_energy_nonpos (G Ω Ωd : ℝ) (hG : 0 < G) :
    -(3 * π / (4 * G)) * (Ωd ^ 2 + Ω ^ 2) ≤ 0
      ∧ (-(3 * π / (4 * G)) * (Ωd ^ 2 + Ω ^ 2) = 0 ↔ Ω = 0 ∧ Ωd = 0) := by
  have hc : 0 < 3 * π / (4 * G) :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (by norm_num) hG)
  constructor
  · have h : 0 ≤ Ωd ^ 2 + Ω ^ 2 := add_nonneg (sq_nonneg Ωd) (sq_nonneg Ω)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) h
  · constructor
    · intro h
      have hsum : Ωd ^ 2 + Ω ^ 2 = 0 := by
        have := mul_eq_zero.mp h
        rcases this with h1 | h1
        · linarith [hc.ne']
        · exact h1
      have hΩ : Ω ^ 2 = 0 := by
        have h1 : 0 ≤ Ωd ^ 2 := sq_nonneg Ωd
        have h2 : 0 ≤ Ω ^ 2 := sq_nonneg Ω
        linarith
      have hΩd : Ωd ^ 2 = 0 := by
        have h2 : 0 ≤ Ω ^ 2 := sq_nonneg Ω
        linarith [sq_nonneg Ωd]
      exact ⟨pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hΩ,
        pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hΩd⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

/-- 組立て定理（計算・軽）：共形の枠では、重力は静的宇宙の上の
    自由場 Ω（密度は 2 次式 6Ω² − 6Ω□̂Ω、トレースの方程式
    □̂Ω = Ω のもとで密度は 0）であり、Yang–Mills 密度は Ω を
    含まず、任意の定数係数 a、b で足した全密度
    a·√(−det g)R + b·(Yang–Mills 密度) にも Ω と場の強さの
    交差項は現れない。
    種類：組立て定理／強さ：`CFT.ConformalEHDensity` の密度の式と
    `ym_density_conformal_invariant` の合成／仮定：Ω > 0、
    det g = −Ω⁸、スカラー曲率の共形変換公式
    R = (6 − 6□̂Ω/Ω)/Ω²（R̂ = 6 を含む）、Yang–Mills 密度の同定。
    公式と同定自体は仮定として置く -/
theorem conformal_frame_separation (Ω detg R boxΩ ymDensity FsqHat : ℝ)
    (hΩ : 0 < Ω) (hdet : detg = -Ω ^ 8)
    (hR : R = (6 - 6 * boxΩ / Ω) / Ω ^ 2)
    (hym : ymDensity
      = Real.sqrt (-detg) * (Ω ^ 2)⁻¹ * (Ω ^ 2)⁻¹ * FsqHat) :
    Real.sqrt (-detg) * R = 6 * Ω ^ 2 - 6 * Ω * boxΩ
      ∧ Real.sqrt (-detg) * R = -6 * Ω * (boxΩ - Ω)
      ∧ (boxΩ = Ω → Real.sqrt (-detg) * R = 0)
      ∧ ymDensity = FsqHat
      ∧ ∀ a b : ℝ, a * (Real.sqrt (-detg) * R) + b * ymDensity
          = a * (6 * Ω ^ 2 - 6 * Ω * boxΩ) + b * FsqHat := by
  have heh := CFT.ConformalEHDensity.eh_density_conformal_frame
    Ω detg R boxΩ hΩ hdet hR
  have hfact := CFT.ConformalEHDensity.eh_density_eq_neg_six_omega_box_sub
    Ω detg R boxΩ hΩ hdet hR
  have hym' := ym_density_conformal_invariant Ω detg ymDensity FsqHat
    hΩ hdet hym
  refine ⟨heh, hfact.1, hfact.2, hym', fun a b => ?_⟩
  rw [heh, hym']

/-- 組立て定理（計算・軽）：帽子では、重力と Yang–Mills をつなぐのは
    拘束だけである。Ω のエネルギー H_Ω（帽子 Ω = ℓcos η では
    −(3π/4G)ℓ² で一定）と Yang–Mills のエネルギー 3π²/g² の和が
    0 であること（ハミルトン拘束、全体の応力が 0）は
    ℓ² = 4πG/g² と同値である。
    種類：組立て定理／強さ：`CFT.Conformal.cap_energy` と
    `CFT.Conformal.energy_balance` の合成／仮定：G ≠ 0、g ≠ 0。
    エネルギーの同定（S³ 上の積分の結果）は仮定として置く -/
theorem cap_constraint_coupling (G g l η : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) :
    -(3 * π / (4 * G)) * ((-(l * sin η)) ^ 2 + (l * cos η) ^ 2)
        = -(3 * π / (4 * G)) * l ^ 2
      ∧ (-(3 * π / (4 * G)) * l ^ 2 + 3 * π ^ 2 / g ^ 2 = 0
          ↔ l ^ 2 = 4 * π * G / g ^ 2) :=
  ⟨CFT.Conformal.cap_energy G l η, CFT.Conformal.energy_balance G g l hG hg⟩

end CFT.ConformalFreeField
