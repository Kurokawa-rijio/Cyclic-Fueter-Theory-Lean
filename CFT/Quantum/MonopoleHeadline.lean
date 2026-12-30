/-
  XI.7-B の見出し:Higgs が一様でない帽子 = 単極子の芯

  `xi7b_headline` は次をまとめて述べる。
    平坦な極限(Prasad–Sommerfield)
    (1) W = r/sinh r、h = coth r − 1/r(r ≠ 0)
    (2) Bogomolny の方程式 W' = −Wh、h' = (1 − W²)/r²(r ≠ 0)
    (3) 中心で W = 1、h = 0。遠方で W → 0、h → 1
    (4) ℝ³ の場 A_i^a = ε_aij x_j (1 − W)/r²、φ^a = h x_a/r は、原点も含めて C^∞
        (W、h との関係は proP_eq、psW_proP、proQ_eq)
    (5) B = −Dφ、2 階の方程式 D_iD_iφ = 0、D_jF_ij = [D_iφ, φ] が ℝ³ のすべての点で成り立つ
    (6) エネルギー ∫ (1/4)F² + (1/2)|Dφ|² = 4π
    重力を入れた解
    (7) ε₀ > 0 と K があって、結合 α² = 4πG = ε²(0 < ε < ε₀)で、次をみたす W、h、m、σ がある
        * 計量 −Nσ²dt² + dr²/N + r²dΩ²、N = 1 − 2m/r の Einstein–Yang–Mills–Higgs の方程式の全成分(r > 0、sin θ ≠ 0)
        * N ≥ 1/2(地平線がない)。遠方で W → 0、h → 1、σ → 1
        * |W − W₀|、|h − h₀|、|m| は K ε² × 重み 以下(ε → 0 で平坦な解にもどる)
        * 中心で滑らか:W = 1 − r²U(r²)、h = rH(r²)、m = r³M(r²)、σ = S(r²)。直交座標の場と計量の成分は ℝ³ 全体で C^∞

  断り:
    * ゲージ結合 1、Higgs の遠方の値 1、Higgs のポテンシャル 0(BPS の極限)
    * ε₀ は「ある正の数」で、とても小さい。どの結合まで解があるか、臨界の結合で何が起きるかは述べていない
    * 解の一意性、ε についての連続性、W'、h'、σ の平坦な解への近さは述べていない
    * 4 次元の方程式は A³ = cos θ dφ のゲージで述べた。直交座標の形との間の変換は Lean では示していない。
      直交座標の形の重力入りの場が、中心も含むすべての点で方程式をみたすことは、CartesianSolution の exists_cartesian
    * 「帽子の極」「首の値」は W と h の値の呼び名
-/
import CFT.Quantum.MonopoleSmooth
import CFT.Quantum.MonopoleEnergy

namespace CFT.MonopoleCentre

open Real Set Filter Topology MeasureTheory
open CFT.PsMonopole (RadialEYMH Near psW psh eps3 gauA higgs magB covD fieldF eDen)
open CFT.MonopoleFourDim (nn EYMH4 lap rad)

/-- **XI.7-B の見出し** -/
theorem xi7b_headline :
    (∀ r : ℝ, r ≠ 0 → psW r = r / sinh r ∧ psh r = cosh r / sinh r - 1 / r
        ∧ HasDerivAt psW (-(psW r * psh r)) r ∧ HasDerivAt psh ((1 - psW r ^ 2) / r ^ 2) r)
      ∧ (psW 0 = 1 ∧ psh 0 = 0 ∧ Tendsto psW atTop (𝓝 0) ∧ Tendsto psh atTop (𝓝 1))
      ∧ ((∀ i a, ContDiff ℝ (⊤ : ℕ∞) (gauA i a)) ∧ ∀ a, ContDiff ℝ (⊤ : ℕ∞) (higgs a))
      ∧ (∀ i a x, magB gauA i a x = -covD gauA higgs i a x)
      ∧ (∀ a x, ∑ i, covD gauA (fun b => covD gauA higgs i b) i a x = 0)
      ∧ (∀ i a x, ∑ j, covD gauA (fun b => fieldF gauA i j b) j a x
          = ∑ b, ∑ c, eps3 a b c * covD gauA higgs i b x * higgs c x)
      ∧ ∫ x, eDen x = 4 * π
      ∧ ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ K ∧ ∀ ε, 0 < ε → ε < ε₀ →
          ∃ W W1 h h1 m σ U H M S : ℝ → ℝ,
            RadialEYMH (ε ^ 2) W W1 h h1 m σ
              ∧ (∀ r, 0 < r → EYMH4 (ε ^ 2) (lap m σ) (rad m) W h r)
              ∧ (∀ r, 0 < r → 1 / 2 ≤ nn m r)
              ∧ (Tendsto W atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 1) ∧ Tendsto σ atTop (𝓝 1))
              ∧ Near (K * ε ^ 2) W h m
              ∧ SmoothCentre W h m σ U H M S
              ∧ ((∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hgA U i a)) ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hgPhi H a))
                ∧ (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (hgG M i j)) ∧ ContDiff ℝ (⊤ : ℕ∞) (hgT M S)
                ∧ ∀ x, 0 < hgT M S x) := by
  refine ⟨fun r hr => ⟨PsMonopole.psW_eq hr, PsMonopole.psh_eq hr, PsMonopole.psW_deriv r,
      PsMonopole.psh_hasDerivAt hr⟩,
    ⟨PsMonopole.ps_centre.1, PsMonopole.ps_centre.2, PsMonopole.psW_tendsto, PsMonopole.psh_tendsto⟩,
    ⟨PsMonopole.gauA_contDiff, PsMonopole.higgs_contDiff⟩, PsMonopole.bogomolny, PsMonopole.higgs_equation,
    PsMonopole.yang_mills, PsMonopole.energy_eq, ?_⟩
  obtain ⟨ε₀, K, h0, hK, X⟩ := exists_smooth_gravitating
  refine ⟨ε₀, K, h0, hK, fun ε he he1 => ?_⟩
  obtain ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, a2, a3, a4, a5, a6⟩ := X ε he he1
  have l := a3.limits (by positivity)
  exact ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, a2, a4, ⟨l.2.1, l.2.2, a5⟩, a3, a6, hedgehog_smooth a6⟩

end CFT.MonopoleCentre -- XI.7-B
