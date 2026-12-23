/-
  ゲージ場は接続、力は曲率：SU(2) の同定の全射性と組立て。

  SU(2) の条件（両側のユニタリ性と行列式 1）を満たす 2×2 複素行列は
  すべて単位四元数の Euclid 実形 ρ の像である。実際、g の成分を
  a = g₀₀、b = g₀₁、c = g₁₀、d = g₁₁ とすると、ユニタリ性の (0,0)・
  (1,0) 成分と行列式 1 から d = ā、c = −b̄ が従い、g は
  [[a, b], [−b̄, ā]] の形になる。これは四元数
  ⟨Re a, Im a, Re b, Im b⟩ の ρ 像であり、そのノルムは
  det ρ(q) = det g = 1 から 1 である。

  したがって任意の SU(2) ゲージ変換は単位四元数で与えられ、
  曲率の共役性・純ゲージの曲率 0・su(2) 値性と、重力側の
  Levi-Civita 接続の一意性・接続行列の曲率と Riemann テンソルの
  同定・枠の変換での曲率の共役性が一つの組立て定理にまとまる。
  計量との同定は反対称性・捩れなしの仮定として型に明示される。
-/
import CFT.Foundations.GaugeConnectionSU2LeviCivita

open Quaternion

namespace CFT.GaugeConnectionFull

/-- ρ の全射性: SU(2) の条件を満たす任意の 2×2 複素行列は、
ノルム 1 の四元数の Euclid 実形 ρ の像である。 -/
theorem rho_surjective_isSU2 (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : CFT.GaugeConnectionSU2LC.IsSU2 g) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ CFT.AlphaI.rho q = g := by
  have h00 : g 0 0 * star (g 0 0) + g 0 1 * star (g 0 1) = 1 := by
    have h := congrFun (congrFun hg.1 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      using h
  have h10 : g 1 0 * star (g 0 0) + g 1 1 * star (g 0 1) = 0 := by
    have h := congrFun (congrFun hg.1 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      using h
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := hg.2.2
    rwa [Matrix.det_fin_two] at h
  have hd : g 1 1 = star (g 0 0) := by
    linear_combination -(g 1 1) * h00 + (g 0 1) * h10 + star (g 0 0) * hdet
  have hc : g 1 0 = -star (g 0 1) := by
    linear_combination -(g 1 0) * h00 + (g 0 0) * h10 - star (g 0 1) * hdet
  have hd' : g 1 1 = ((g 0 0).re : ℂ) - (g 0 0).im * Complex.I := by
    rw [hd, Complex.star_def]
    apply Complex.ext <;> simp
  have hc' : g 1 0 = -((g 0 1).re : ℂ) + (g 0 1).im * Complex.I := by
    rw [hc, Complex.star_def]
    apply Complex.ext <;> simp
  set q : ℍ[ℝ] := ⟨(g 0 0).re, (g 0 0).im, (g 0 1).re, (g 0 1).im⟩ with hq
  have hrho : CFT.AlphaI.rho q = g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CFT.AlphaI.rho, hq, hd', hc', Complex.re_add_im]
  have hnorm : Quaternion.normSq q = 1 := by
    have h : (CFT.AlphaI.rho q).det
        = ((Quaternion.normSq q : ℝ) : ℂ) := CFT.AlphaI.det_rho q
    rw [hrho, hg.2.2] at h
    have h' : ((Quaternion.normSq q : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using h.symm
    exact_mod_cast h'
  exact Exists.intro q (And.intro hnorm hrho)

/-- 組立て定理: 任意の SU(2) 行列は単位四元数の ρ 像であり、
接続の曲率はゲージ変換で共役に変わり純ゲージは曲率 0、
U(1) では曲率はゲージ不変、滑らかな行列値接続でも同じ式が成り立ち、
SU(2) 値の接続の曲率は su(2) 値である。重力では Levi-Civita 接続が
Koszul の式で一意に決まり、接続行列の曲率の成分は Riemann テンソルで、
枠の変換で曲率は共役に変わる。 -/
theorem gauge_field_connection_force_curvature_full {ι : Type*} (n : ℕ)
    (d₁ d₂ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a))
    (g₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hg₀ : CFT.GaugeConnectionSU2LC.IsSU2 g₀)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (hA₁ : A₁.conjTranspose = -A₁) (hA₂ : A₂.conjTranspose = -A₂)
    (hd₁ : (d₁ A₂).conjTranspose = -(d₁ A₂))
    (hd₂ : (d₂ A₁).conjTranspose = -(d₂ A₁))
    (ht₁ : Matrix.trace (d₁ A₂) = 0) (ht₂ : Matrix.trace (d₂ A₁) = 0)
    (w C : ι → ι → ι → ℝ)
    (hanti : ∀ a b c, w a b c = -w b a c)
    (htf : ∀ a b c, w a b c - w a c b = C a b c)
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (A : ι → Matrix (Fin n) (Fin n) ℝ)
    (dA : ι → ι → Matrix (Fin n) (Fin n) ℝ)
    (g gi : Matrix (Fin n) (Fin n) ℝ) (dg : ι → Matrix (Fin n) (Fin n) ℝ)
    (ddg : ι → ι → Matrix (Fin n) (Fin n) ℝ)
    (hg : g * gi = 1) (hsym : ∀ c d, ddg c d = ddg d c) :
    (∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ CFT.AlphaI.rho q = g₀)
      ∧ ((∀ (R : Type*) [Ring R] (d₁ d₂ : R →+ R),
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
                    (CFT.GaugeConnection.gaugePotential
                      (CFT.GaugeCovSmooth.dMat n m i) g e A₁)
                    (CFT.GaugeConnection.gaugePotential
                      (CFT.GaugeCovSmooth.dMat n m j) g e A₂)
                  = g * CFT.GaugeConnection.curvature
                      (CFT.GaugeCovSmooth.dMat n m i)
                      (CFT.GaugeCovSmooth.dMat n m j) A₁ A₂ * e)
          ∧ (∀ (n : ℕ) (Γ : Fin n → Fin n → Fin n → ℝ)
                (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (c d a b : Fin n),
              CFT.Classical.curv (CFT.Classical.Amat Γ)
                  (CFT.Classical.dAmat dΓ) c d a b
                = CFT.Classical.riemann Γ dΓ a b c d)
          ∧ (∀ (ι R : Type*) [Ring R] (A : ι → R) (dA : ι → ι → R) (g gi : R)
                (dg : ι → R) (ddg : ι → ι → R),
              g * gi = 1 → (∀ c d, ddg c d = ddg d c) → ∀ c d,
              CFT.Classical.curv (CFT.Classical.Aprime A g gi dg)
                  (CFT.Classical.dAprime A dA g gi dg ddg) c d
                = gi * CFT.Classical.curv A dA c d * g))
      ∧ (CFT.GaugeConnectionSU2LC.IsSU2 g₀
          ∧ CFT.GaugeConnection.curvature d₁ d₂
                (CFT.GaugeConnection.gaugePotential d₁ g₀
                  g₀.conjTranspose A₁)
                (CFT.GaugeConnection.gaugePotential d₂ g₀
                  g₀.conjTranspose A₂)
              = g₀ * CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂
                * g₀.conjTranspose
          ∧ (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂).conjTranspose
              = -(CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂)
          ∧ Matrix.trace (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂) = 0
          ∧ (∀ a b c, w a b c = (1 / 2 : ℝ) * (C b c a - C c a b + C a b c))
          ∧ (∀ c d a b, CFT.Classical.curv (CFT.Classical.Amat Γ)
                (CFT.Classical.dAmat dΓ) c d a b
              = CFT.Classical.riemann Γ dΓ a b c d)
          ∧ ∀ c d, CFT.Classical.curv (CFT.Classical.Aprime A g gi dg)
                (CFT.Classical.dAprime A dA g gi dg ddg) c d
              = gi * CFT.Classical.curv A dA c d * g) := by
  obtain ⟨q, hq, hrho⟩ := rho_surjective_isSU2 g₀ hg₀
  have h2 := @CFT.GaugeConnectionSU2LC.gauge_field_connection_su2_levi_civita
    ι n d₁ d₂ L₁ L₂ hc q hq A₁ A₂ hA₁ hA₂ hd₁ hd₂ ht₁ ht₂
    w C hanti htf Γ dΓ A dA g gi dg ddg hg hsym
  rw [hrho] at h2
  exact And.intro (Exists.intro q (And.intro hq hrho))
    (And.intro
      CFT.GaugeConnectionAssembly.gauge_field_is_connection_force_is_curvature
      h2)

end CFT.GaugeConnectionFull
