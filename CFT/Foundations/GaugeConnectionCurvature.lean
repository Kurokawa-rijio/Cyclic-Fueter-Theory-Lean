/-
  ゲージ場は接続、力は曲率。

  非可換な環 R（行列値の関数の環など）と Leibniz 則を満たす加法的な
  写像 d₁, d₂（偏微分）について、接続（ゲージ場）A = (A₁, A₂) の
  曲率を F = d₁A₂ − d₂A₁ + [A₁, A₂] と定義する。ゲージ変換
  A′ᵢ = gAᵢg⁻¹ + g dᵢ(g⁻¹) のもとで接続は非斉次に変わるが、
  曲率は共役に変わる：F′ = gFg⁻¹。とくに純ゲージ（A = 0 の変換）は
  曲率 0 をもち、可換な場合には曲率はゲージ不変である。
  行列値の滑らかな関数と成分ごとの偏微分でも同じ式が成り立つ。
-/
import CFT.Foundations.GaugeCovarianceSmooth

namespace CFT.GaugeConnection

variable {R : Type*} [Ring R]

/-- ゲージ変換された接続の成分 A′ = gAg⁻¹ + g d(g⁻¹)（e = g⁻¹、定義） -/
def gaugePotential (d : R →+ R) (g e A : R) : R := g * A * e + g * d e

/-- 接続 A = (A₁, A₂) の曲率 F = d₁A₂ − d₂A₁ + [A₁, A₂]（定義） -/
def curvature (d₁ d₂ : R →+ R) (A₁ A₂ : R) : R :=
  d₁ A₂ - d₂ A₁ + (A₁ * A₂ - A₂ * A₁)

/-- 組立て定理（計算・中）：ゲージ変換のもとで曲率は共役に変わる、
    F′ = gFg⁻¹。接続そのものは非斉次項 g d(g⁻¹) をもつ。
    種類：組立て定理／強さ：一般の非可換環での恒等式
    （`CFT.GaugeCov.curvature_gauge_covariant`）／
    仮定：d₁, d₂ は加法的で Leibniz 則を満たし、d₁d₂ = d₂d₁、g e = e g = 1 -/
theorem curvature_gaugeTransform (d₁ d₂ : R →+ R)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a)) (g e A₁ A₂ : R)
    (hge : g * e = 1) (heg : e * g = 1) :
    curvature d₁ d₂ (gaugePotential d₁ g e A₁) (gaugePotential d₂ g e A₂)
      = g * curvature d₁ d₂ A₁ A₂ * e :=
  CFT.GaugeCov.curvature_gauge_covariant d₁ d₂ L₁ L₂ hc g e A₁ A₂ hge heg

/-- 系（計算・軽）：純ゲージ接続 A′ᵢ = g dᵢ(g⁻¹)（A = 0 のゲージ変換）は
    曲率 0 をもつ。接続が 0 でなくても力（曲率）は生じない。
    種類：系／強さ：`curvature_gaugeTransform` の A₁ = A₂ = 0 の場合／
    仮定：`curvature_gaugeTransform` と同じ -/
theorem curvature_pureGauge (d₁ d₂ : R →+ R)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a)) (g e : R)
    (hge : g * e = 1) (heg : e * g = 1) :
    curvature d₁ d₂ (gaugePotential d₁ g e 0) (gaugePotential d₂ g e 0) = 0 := by
  rw [curvature_gaugeTransform d₁ d₂ L₁ L₂ hc g e 0 0 hge heg]
  simp [curvature]

/-- 系（計算・軽）：可換な環では曲率はゲージ不変である、F′ = F。
    種類：系／強さ：`curvature_gaugeTransform` と可換性から／
    仮定：R は可換環、その他は `curvature_gaugeTransform` と同じ -/
theorem curvature_gaugeInvariant_of_comm {S : Type*} [CommRing S]
    (d₁ d₂ : S →+ S)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a)) (g e A₁ A₂ : S)
    (hge : g * e = 1) (heg : e * g = 1) :
    curvature d₁ d₂ (gaugePotential d₁ g e A₁) (gaugePotential d₂ g e A₂)
      = curvature d₁ d₂ A₁ A₂ := by
  rw [curvature_gaugeTransform d₁ d₂ L₁ L₂ hc g e A₁ A₂ hge heg]
  have h : g * curvature d₁ d₂ A₁ A₂ * e
      = curvature d₁ d₂ A₁ A₂ * (g * e) := by ring
  rw [h, hge, mul_one]

/-- 組立て定理（計算・中）：行列値の滑らかな関数の接続についても、
    ゲージ変換で曲率は F′ = gFg⁻¹ と変わる。
    種類：組立て定理／強さ：任意の次元 n、任意の行列の大きさ m、
    任意の二方向 i, j（`CFT.GaugeCovSmooth.curvature_gauge_covariant_smooth`）／
    仮定：g e = e g = 1 -/
theorem curvature_gaugeTransform_smooth (n m : ℕ) (i j : Fin n)
    (g e A₁ A₂ : Matrix (Fin m) (Fin m) (CFT.SmoothBridge.Sm n))
    (hge : g * e = 1) (heg : e * g = 1) :
    curvature (CFT.GaugeCovSmooth.dMat n m i) (CFT.GaugeCovSmooth.dMat n m j)
        (gaugePotential (CFT.GaugeCovSmooth.dMat n m i) g e A₁)
        (gaugePotential (CFT.GaugeCovSmooth.dMat n m j) g e A₂)
      = g * curvature (CFT.GaugeCovSmooth.dMat n m i)
          (CFT.GaugeCovSmooth.dMat n m j) A₁ A₂ * e :=
  CFT.GaugeCovSmooth.curvature_gauge_covariant_smooth n m i j g e A₁ A₂ hge heg

/-- 定理（計算・軽）：U(1) のゲージ変換 A ↦ A + dλ で曲率
    F_μν = ∂_μA_ν − ∂_νA_μ は不変である（ℝ⁴ 上の滑らかな関数）。
    種類：定理／強さ：実の滑らかな関数での恒等式／仮定：なし -/
theorem abelian_curvature_gaugeInvariant_smooth
    (A : Fin 4 → CFT.SmoothBridge.Sm 4) (lam : CFT.SmoothBridge.Sm 4)
    (μ ν : Fin 4) :
    CFT.SmoothBridge.pd 4 μ (A ν + CFT.SmoothBridge.pd 4 ν lam)
        - CFT.SmoothBridge.pd 4 ν (A μ + CFT.SmoothBridge.pd 4 μ lam)
      = CFT.SmoothBridge.pd 4 μ (A ν) - CFT.SmoothBridge.pd 4 ν (A μ) :=
  CFT.SmoothBridge.abelian_gauge_invariance_smooth A lam μ ν

end CFT.GaugeConnection
