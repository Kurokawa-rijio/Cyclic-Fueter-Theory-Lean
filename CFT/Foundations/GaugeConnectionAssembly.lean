/-
  ゲージ場は接続、力は曲率：組立て。

  接続 A = (A₁, A₂) の曲率を F = d₁A₂ − d₂A₁ + [A₁, A₂] と定義する。
  ゲージ変換 A′ᵢ = gAᵢg⁻¹ + g dᵢ(g⁻¹) のもとで接続は非斉次に変わるが
  曲率は共役に変わり F′ = gFg⁻¹、純ゲージ接続は曲率 0 をもつ。
  これは一般の非可換環、2×2 複素行列の環（SU(2) のゲージ変換は
  e = g⁻¹ としたこの形）、行列値の滑らかな関数の環で成り立つ。
  可換な U(1) の場合、曲率 F_μν = ∂_μA_ν − ∂_νA_μ は
  A ↦ A + dλ で不変である。重力では接続行列 (A_c)^a_b = Γ^a_cb の
  曲率の成分が Riemann テンソル R^a_bcd であり、枠の変換
  A′ = g⁻¹Ag + g⁻¹∂g のもとで曲率は共役に変わる。
-/
import CFT.Foundations.GaugeConnectionCurvature
import CFT.Foundations.CartanTorsionLorentz

namespace CFT.GaugeConnectionAssembly

/-- 組立て定理：接続の曲率はゲージ変換で共役に変わり、純ゲージは
    曲率 0、U(1) では曲率はゲージ不変、滑らかな行列値接続でも同じ式が
    成り立ち、重力では接続行列の曲率の成分が Riemann テンソルであり
    枠の変換で曲率は共役に変わる。
    種類：組立て定理／強さ：`CFT.GaugeConnection.curvature_gaugeTransform`・
    `CFT.GaugeConnection.curvature_pureGauge`・
    `CFT.GaugeConnection.abelian_curvature_gaugeInvariant_smooth`・
    `CFT.GaugeConnection.curvature_gaugeTransform_smooth`・
    `CFT.Classical.curv_apply`・`CFT.Classical.curv_gauge_covariant` の合成／
    仮定：接続と曲率の同定は定義として置く。各部門の仮定は
    （非可換環）d₁, d₂ の Leibniz 則と可換性、g e = e g = 1；
    （滑らかな行列値）g e = e g = 1；
    （重力・枠の変換）g g⁻¹ = 1 の形の可逆性と 2 階微分の対称性 -/
theorem gauge_field_is_connection_force_is_curvature :
    (∀ (R : Type*) [Ring R] (d₁ d₂ : R →+ R),
      (∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
        → (∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
        → (∀ a, d₁ (d₂ a) = d₂ (d₁ a))
        → ∀ g e A₁ A₂ : R, g * e = 1 → e * g = 1
        → CFT.GaugeConnection.curvature d₁ d₂
              (CFT.GaugeConnection.gaugePotential d₁ g e A₁)
              (CFT.GaugeConnection.gaugePotential d₂ g e A₂)
            = g * CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂ * e
          ∧ CFT.GaugeConnection.curvature d₁ d₂
              (CFT.GaugeConnection.gaugePotential d₁ g e 0)
              (CFT.GaugeConnection.gaugePotential d₂ g e 0) = 0)
    ∧ (∀ (d₁ d₂ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
          → (∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
          → (∀ a, d₁ (d₂ a) = d₂ (d₁ a))
          → ∀ g e A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, g * e = 1 → e * g = 1
          → CFT.GaugeConnection.curvature d₁ d₂
                (CFT.GaugeConnection.gaugePotential d₁ g e A₁)
                (CFT.GaugeConnection.gaugePotential d₂ g e A₂)
              = g * CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂ * e)
    ∧ (∀ (A : Fin 4 → CFT.SmoothBridge.Sm 4) (lam : CFT.SmoothBridge.Sm 4)
          (μ ν : Fin 4),
        CFT.SmoothBridge.pd 4 μ (A ν + CFT.SmoothBridge.pd 4 ν lam)
            - CFT.SmoothBridge.pd 4 ν (A μ + CFT.SmoothBridge.pd 4 μ lam)
          = CFT.SmoothBridge.pd 4 μ (A ν) - CFT.SmoothBridge.pd 4 ν (A μ))
    ∧ (∀ (n m : ℕ) (i j : Fin n)
          (g e A₁ A₂ : Matrix (Fin m) (Fin m) (CFT.SmoothBridge.Sm n)),
        g * e = 1 → e * g = 1
        → CFT.GaugeConnection.curvature (CFT.GaugeCovSmooth.dMat n m i)
              (CFT.GaugeCovSmooth.dMat n m j)
              (CFT.GaugeConnection.gaugePotential (CFT.GaugeCovSmooth.dMat n m i)
                g e A₁)
              (CFT.GaugeConnection.gaugePotential (CFT.GaugeCovSmooth.dMat n m j)
                g e A₂)
            = g * CFT.GaugeConnection.curvature (CFT.GaugeCovSmooth.dMat n m i)
                (CFT.GaugeCovSmooth.dMat n m j) A₁ A₂ * e)
    ∧ (∀ (n : ℕ) (Γ : Fin n → Fin n → Fin n → ℝ)
          (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (c d a b : Fin n),
        CFT.Classical.curv (CFT.Classical.Amat Γ) (CFT.Classical.dAmat dΓ) c d a b
          = CFT.Classical.riemann Γ dΓ a b c d)
    ∧ (∀ (ι R : Type*) [Ring R] (A : ι → R) (dA : ι → ι → R) (g gi : R)
          (dg : ι → R) (ddg : ι → ι → R),
        g * gi = 1 → (∀ c d, ddg c d = ddg d c) → ∀ c d,
        CFT.Classical.curv (CFT.Classical.Aprime A g gi dg)
            (CFT.Classical.dAprime A dA g gi dg ddg) c d
          = gi * CFT.Classical.curv A dA c d * g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d₁ d₂ L₁ L₂ hc g e A₁ A₂ hge heg
    exact ⟨CFT.GaugeConnection.curvature_gaugeTransform d₁ d₂ L₁ L₂ hc g e A₁ A₂
        hge heg,
      CFT.GaugeConnection.curvature_pureGauge d₁ d₂ L₁ L₂ hc g e hge heg⟩
  · intro d₁ d₂ L₁ L₂ hc g e A₁ A₂ hge heg
    exact CFT.GaugeConnection.curvature_gaugeTransform d₁ d₂ L₁ L₂ hc g e A₁ A₂
      hge heg
  · intro A lam μ ν
    exact CFT.GaugeConnection.abelian_curvature_gaugeInvariant_smooth A lam μ ν
  · intro n m i j g e A₁ A₂ hge heg
    exact CFT.GaugeConnection.curvature_gaugeTransform_smooth n m i j g e A₁ A₂
      hge heg
  · intro n Γ dΓ c d a b
    exact CFT.Classical.curv_apply Γ dΓ c d a b
  · intro ι R _ A dA g gi dg ddg hg hsym c d
    exact CFT.Classical.curv_gauge_covariant A dA g gi dg ddg hg hsym c d

end CFT.GaugeConnectionAssembly
