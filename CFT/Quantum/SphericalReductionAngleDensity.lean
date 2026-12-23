/-
  球対称の縮約：角度積分と Φ = R² の形の密度の同定

  球対称な密度は角度によらない量に `sin θ` を掛けた形になるので、
  角度積分は `4π` 倍を与える。これを Einstein–Hilbert 項と
  磁気的な Yang–Mills 項に当てはめると、4 次元の密度の角度積分は
  `Φ = R²` の 2 次元ディラトン重力の密度
  `(NA/(4G))(ΦR₂ + (∇Φ)²/(2Φ) + U(Φ))`（`U(Φ) = 2 − 2ℓ²/Φ`）
  から全微分の項を引いたものに等しい。運動項
  `(∇Φ)²/(2Φ)` は `∂Φ = 2R∂R` を入れた形で書く。

  ここでは、密度が角度によらない量と `sin θ` の積であること
  自体（計量の行列式とスカラー曲率の角度依存性）、磁気的な
  Yang–Mills 密度の値 `2/R⁴`、全微分の項を境界項として落とす
  境界条件は扱わない。それらは入力として残る。
-/
import CFT.Quantum.ReducedNeckAssembly
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

open CFT.S4 CFT.S5 CFT.S2 Real intervalIntegral

namespace CFT.IX10Reduction

/-- 種類：補題（角度積分）。
    強さ：角度によらない量 `c` に `sin θ` を掛けた密度の
    球面全体の積分は `4πc` である。密度がこの形であることは
    入力であり、ここで示すのは積分の値である。
    仮定：なし。
    結論：`∫₀^{2π}∫₀^π c sin θ dθ dφ = 4πc` -/
theorem angle_integral_const_density (c : ℝ) :
    ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, c * sin θ
      = 4 * π * c := by
  have hinner : ∀ _φ : ℝ, ∫ θ in (0 : ℝ)..π, c * sin θ = 2 * c := by
    intro _φ
    rw [intervalIntegral.integral_const_mul, integral_sin]
    simp only [cos_zero, cos_pi]
    ring
  rw [intervalIntegral.integral_congr (fun φ _ => hinner φ)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- 種類：補題（運動項の Φ の形）。
    強さ：点ごとの代数的な恒等式。`Φ = R²`、`∂Φ = 2R∂R` のとき
    `(∇Φ)²/(2Φ)` の展開した形 `2(−Ṙ²/N² + R′²/A²)` は
    `Φ` の微分で書いた形に等しい。
    仮定：`R ≠ 0`。
    結論：二つの表示は等しい -/
theorem kinetic_term_phi_form {S : Type*} [Field S] [CharZero S]
    (N A R dR0 dR1 : S) (hR : R ≠ 0) :
    2 * (-(N⁻¹ ^ 2 * dR0 ^ 2) + A⁻¹ ^ 2 * dR1 ^ 2)
      = (-(N⁻¹ * (2 * R * dR0)) ^ 2 + (A⁻¹ * (2 * R * dR1)) ^ 2)
        / (2 * R ^ 2) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR))]
  ring

/-- 種類：組立て定理（ポテンシャルの由来）。
    強さ：角度積分した Einstein–Hilbert 項の定数部分と
    磁気的な Yang–Mills 項の和が、ポテンシャル
    `U(R²) = 2 − 2ℓ²/R²` の密度に等しいこと。磁気的な密度の値
    `2/R⁴` 自体は入力である。
    仮定：`G`、`g`、`R` が 0 でなく `ℓ² = 4πG/g²`。
    結論：`(NA/(4G))U(R²)` は角度積分した二つの項の和に等しい -/
theorem ym_potential_density (N A R G g l : ℝ)
    (hG : G ≠ 0) (hg : g ≠ 0) (hR : R ≠ 0)
    (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    N * A / (4 * G) * CFT.JT.U l (R ^ 2)
      = N * A * (1 / (16 * π * G) * (4 * π) * 2
          - 1 / (4 * g ^ 2) * (4 * π) * (R ^ 2) * (2 / (R ^ 2) ^ 2)) := by
  have hpot := CFT.JT.potential_from_YM G g l (R ^ 2) hG hg
    (pow_ne_zero 2 hR) hl
  have hU : CFT.JT.U l (R ^ 2) = 2 - 2 * l ^ 2 / R ^ 2 := rfl
  rw [hU]
  linear_combination -(N * A) * hpot

/-- 種類：組立て定理（角度積分した密度は Φ の形のディラトン重力）。
    強さ：実数の上の密度の恒等式。角度積分の `4π` を入れた
    Einstein–Hilbert 密度と磁気的な Yang–Mills 密度の和は、
    `Φ = R²` の密度 `(NA/(4G))(ΦR₂ + (∇Φ)²/(2Φ) + U(Φ))` から
    全微分の項を引いたものに等しく、その全微分は `∂_t` と
    `∂_x` の形に書ける。密度が角度によらない量と `sin θ` の積で
    あること、磁気的な密度の値、全微分を落とす境界条件、
    積分した作用そのものは入力として残る。
    仮定：球対称な座標の仮定、`G`、`g` が 0 でなく
    `ℓ² = 4πG/g²`。
    結論：角度積分した密度の恒等式と全微分の表示 -/
theorem spherical_reduction_density_phi {d : Fin 4 → Derivation ℤ ℝ ℝ}
    (N A R s c G g l : ℝ) (H : SphD d N A R s c)
    (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    1 / (16 * π * G) * (4 * π)
          * (N * A * R ^ 2 * Rsc d (giD N A R s) (GD d N A R s c))
        - N * A * (1 / (4 * g ^ 2) * (4 * π) * (R ^ 2)
            * (2 / (R ^ 2) ^ 2))
      = N * A / (4 * G)
          * (R ^ 2 * CFT.JT.R2D d N A
            + (-(N⁻¹ * (2 * R * d 0 R)) ^ 2
                + (A⁻¹ * (2 * R * d 1 R)) ^ 2) / (2 * R ^ 2)
            + CFT.JT.U l (R ^ 2))
        - CFT.JT.DivD d N A R / (2 * G)
      ∧ CFT.JT.DivD d N A R
          = d 0 (-(A * N⁻¹ * (2 * R * d 0 R)))
            + d 1 (N * A⁻¹ * (2 * R * d 1 R)) := by
  have hR : R ≠ 0 := H.hR
  have h := CFT.ReducedNeckAssembly.spherical_reduction_density
    d N A R s c π G g l H Real.pi_ne_zero hG hg hl
  have hkin := kinetic_term_phi_form N A R (d 0 R) (d 1 R) hR
  have hU : CFT.JT.U l (R ^ 2) = 2 - 2 * l ^ 2 / R ^ 2 := rfl
  have hcoeff : 1 / (16 * π * G) * (4 * π) = 4 * π / (16 * π * G) := by
    ring
  have hym : N * A * (1 / (4 * g ^ 2) * (4 * π) * (R ^ 2)
        * (2 / (R ^ 2) ^ 2))
      = 2 * π * N * A / (g ^ 2 * R ^ 2) := by
    field_simp
    ring
  refine ⟨?_, h.2⟩
  rw [hcoeff, hym, hU, ← hkin]
  exact h.1

end CFT.IX10Reduction
