/-
  ゲージ場は接続、力は曲率：SU(2) の同定と Levi-Civita 接続の一意性。

  SU(2) は単位四元数の Euclid 実形 ρ の像として同定する:
  normSq q = 1 なら ρ(q) はユニタリで det ρ(q) = 1 であり、
  この条件（両側のユニタリ性と行列式 1）は積と共役転置で閉じる。
  したがって g = ρ(q)、e = ρ(q)† としたゲージ変換
  A′ᵢ = gAᵢe + g dᵢe のもとで、曲率 F = d₁A₂ − d₂A₁ + [A₁, A₂] は
  共役に変わり F′ = gFe、純ゲージ接続は曲率 0 をもつ。
  接続の成分とその微分が反エルミートでトレース 0（su(2) 値）なら、
  曲率も反エルミートでトレース 0 である。

  重力では、計量と両立する（接続係数が反対称な）捩れのない接続は
  Koszul の式で一意に決まる（Levi-Civita 接続の一意性）。
  接続行列 (A_c)^a_b = Γ^a_cb の曲率の成分は Riemann テンソル
  R^a_bcd であり、枠の変換 A′ = g⁻¹Ag + g⁻¹∂g のもとで曲率は
  共役に変わる。枠の非可換性 C と計量の同定、すなわち反対称性と
  捩れなしの条件が与えられた計量から来ることは、仮定として
  型に明示し、ここでは証明しない。
-/
import CFT.Foundations.GaugeConnectionAssembly
import CFT.Foundations.RealFormsQuantumMetric
import CFT.Foundations.Q6AngularMomentumSU2

open Quaternion

namespace CFT.GaugeConnectionSU2LC

/-- SU(2) の行列としての条件（定義）: 両側のユニタリ性と行列式 1。 -/
def IsSU2 (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  g * g.conjTranspose = 1 ∧ g.conjTranspose * g = 1 ∧ g.det = 1

/-- 単位行列は SU(2) の条件を満たす。 -/
theorem isSU2_one : IsSU2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- 単位四元数の Euclid 実形 ρ(q) は SU(2) の条件を満たす。
SU(2) の群としての同定はこの形で与える。 -/
theorem rho_unit_isSU2 (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1) :
    IsSU2 (CFT.AlphaI.rho q) := by
  have h := CFT.AlphaCompleteB.rho_SU2 q hq
  refine ⟨h.1, ?_, h.2⟩
  rw [← CFT.AlphaCompleteB.rho_star, ← CFT.AlphaI.rho_mul,
    Quaternion.star_mul_self, hq]
  simpa using CFT.AlphaCompleteB.rho_one

/-- SU(2) の条件は積で閉じる。 -/
theorem isSU2_mul {g h : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) (hh : IsSU2 h) : IsSU2 (g * h) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (g * h) * (g * h).conjTranspose
        = g * (h * h.conjTranspose) * g.conjTranspose := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [e, hh.1, mul_one, hg.1]
  · have e : (g * h).conjTranspose * (g * h)
        = h.conjTranspose * (g.conjTranspose * g) * h := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [e, hg.2.1, mul_one, hh.2.1]
  · rw [Matrix.det_mul, hg.2.2, hh.2.2, mul_one]

/-- SU(2) の条件は共役転置（逆元）で閉じる。 -/
theorem isSU2_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) : IsSU2 g.conjTranspose := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hg.2.1
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hg.1
  · rw [Matrix.det_conjTranspose, hg.2.2]
    simp

/-- 単位四元数で与えられる SU(2) ゲージ変換のもとで、曲率は共役に
変わり、純ゲージ接続は曲率 0 をもつ。g = ρ(q)、e = ρ(q)† であり、
g e = e g = 1 は SU(2) の条件から従う。 -/
theorem curvature_gaugeTransform_su2
    (d₁ d₂ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a))
    (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSU2 (CFT.AlphaI.rho q)
      ∧ CFT.GaugeConnection.curvature d₁ d₂
            (CFT.GaugeConnection.gaugePotential d₁ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose A₁)
            (CFT.GaugeConnection.gaugePotential d₂ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose A₂)
          = CFT.AlphaI.rho q
            * CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂
            * (CFT.AlphaI.rho q).conjTranspose
      ∧ CFT.GaugeConnection.curvature d₁ d₂
            (CFT.GaugeConnection.gaugePotential d₁ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose 0)
            (CFT.GaugeConnection.gaugePotential d₂ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose 0) = 0 := by
  have hg := rho_unit_isSU2 q hq
  exact ⟨hg,
    CFT.GaugeConnection.curvature_gaugeTransform d₁ d₂ L₁ L₂ hc
      (CFT.AlphaI.rho q) (CFT.AlphaI.rho q).conjTranspose A₁ A₂ hg.1 hg.2.1,
    CFT.GaugeConnection.curvature_pureGauge d₁ d₂ L₁ L₂ hc
      (CFT.AlphaI.rho q) (CFT.AlphaI.rho q).conjTranspose hg.1 hg.2.1⟩

/-- su(2) 値の接続の曲率は su(2) 値である: 接続の成分とその微分が
反エルミートでトレース 0 なら、曲率も反エルミートでトレース 0。
微分が反エルミート性とトレース 0 を保つことは仮定として明示する。 -/
theorem curvature_su2_valued
    (d₁ d₂ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (hA₁ : A₁.conjTranspose = -A₁) (hA₂ : A₂.conjTranspose = -A₂)
    (hd₁ : (d₁ A₂).conjTranspose = -(d₁ A₂))
    (hd₂ : (d₂ A₁).conjTranspose = -(d₂ A₁))
    (ht₁ : Matrix.trace (d₁ A₂) = 0) (ht₂ : Matrix.trace (d₂ A₁) = 0) :
    (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂).conjTranspose
        = -(CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂)
      ∧ Matrix.trace (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂) = 0 := by
  constructor
  · unfold CFT.GaugeConnection.curvature
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hd₁, hd₂, hA₁, hA₂, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    abel
  · unfold CFT.GaugeConnection.curvature
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht₁, ht₂,
      Matrix.trace_mul_comm A₁ A₂]
    simp

/-- Levi-Civita 接続の一意性: 計量と両立する（反対称な）捩れのない
接続係数 w は Koszul の式で与えられ、同じ条件を満たす接続は
ただ一つである。枠の非可換性 C が計量から来ることは仮定の側に
残る（反対称性と捩れなしの条件として型に明示する）。 -/
theorem levi_civita_unique_assembly {ι : Type*}
    (w C : ι → ι → ι → ℝ)
    (hanti : ∀ a b c, w a b c = -w b a c)
    (htf : ∀ a b c, w a b c - w a c b = C a b c) :
    (∀ a b c, w a b c = (1 / 2 : ℝ) * (C b c a - C c a b + C a b c))
      ∧ ∀ w' : ι → ι → ι → ℝ,
          (∀ a b c, w' a b c = -w' b a c)
            → (∀ a b c, w' a b c - w' a c b = C a b c)
            → ∀ a b c, w' a b c = w a b c := by
  refine ⟨fun a b c =>
    CFT.CartanEinstein.levi_civita_unique w C hanti htf a b c, ?_⟩
  intro w' hanti' htf' a b c
  rw [CFT.CartanEinstein.levi_civita_unique w' C hanti' htf' a b c,
    CFT.CartanEinstein.levi_civita_unique w C hanti htf a b c]

/-- 重力側の組立て: Levi-Civita 接続は Koszul の式で一意に決まり、
接続行列 (A_c)^a_b = Γ^a_cb の曲率の成分は Riemann テンソルであり、
枠の変換のもとで曲率は共役に変わる。 -/
theorem gravity_connection_assembly {ι : Type*} (n : ℕ)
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
    (∀ a b c, w a b c = (1 / 2 : ℝ) * (C b c a - C c a b + C a b c))
      ∧ (∀ c d a b, CFT.Classical.curv (CFT.Classical.Amat Γ)
            (CFT.Classical.dAmat dΓ) c d a b
          = CFT.Classical.riemann Γ dΓ a b c d)
      ∧ ∀ c d, CFT.Classical.curv (CFT.Classical.Aprime A g gi dg)
            (CFT.Classical.dAprime A dA g gi dg ddg) c d
          = gi * CFT.Classical.curv A dA c d * g :=
  ⟨(levi_civita_unique_assembly w C hanti htf).1,
    fun c d a b => CFT.Classical.curv_apply Γ dΓ c d a b,
    fun c d => CFT.Classical.curv_gauge_covariant A dA g gi dg ddg hg hsym c d⟩

/-- 見出しの組立て: SU(2) ゲージ場は接続でありその力は曲率である
（単位四元数による SU(2) の同定、曲率の共役性、純ゲージの曲率 0、
su(2) 値性）。重力では Levi-Civita 接続が Koszul の式で一意に
決まり、接続行列の曲率の成分は Riemann テンソルで、枠の変換で
曲率は共役に変わる。計量との同定は反対称性・捩れなしの仮定として
型に明示される。 -/
theorem gauge_field_connection_su2_levi_civita {ι : Type*} (n : ℕ)
    (d₁ d₂ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a))
    (q : ℍ[ℝ]) (hq : Quaternion.normSq q = 1)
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
    IsSU2 (CFT.AlphaI.rho q)
      ∧ CFT.GaugeConnection.curvature d₁ d₂
            (CFT.GaugeConnection.gaugePotential d₁ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose A₁)
            (CFT.GaugeConnection.gaugePotential d₂ (CFT.AlphaI.rho q)
              (CFT.AlphaI.rho q).conjTranspose A₂)
          = CFT.AlphaI.rho q
            * CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂
            * (CFT.AlphaI.rho q).conjTranspose
      ∧ (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂).conjTranspose
          = -(CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂)
      ∧ Matrix.trace (CFT.GaugeConnection.curvature d₁ d₂ A₁ A₂) = 0
      ∧ (∀ a b c, w a b c = (1 / 2 : ℝ) * (C b c a - C c a b + C a b c))
      ∧ (∀ c d a b, CFT.Classical.curv (CFT.Classical.Amat Γ)
            (CFT.Classical.dAmat dΓ) c d a b
          = CFT.Classical.riemann Γ dΓ a b c d)
      ∧ ∀ c d, CFT.Classical.curv (CFT.Classical.Aprime A g gi dg)
            (CFT.Classical.dAprime A dA g gi dg ddg) c d
          = gi * CFT.Classical.curv A dA c d * g :=
  ⟨(curvature_gaugeTransform_su2 d₁ d₂ L₁ L₂ hc q hq A₁ A₂).1,
    (curvature_gaugeTransform_su2 d₁ d₂ L₁ L₂ hc q hq A₁ A₂).2.1,
    (curvature_su2_valued d₁ d₂ A₁ A₂ hA₁ hA₂ hd₁ hd₂ ht₁ ht₂).1,
    (curvature_su2_valued d₁ d₂ A₁ A₂ hA₁ hA₂ hd₁ hd₂ ht₁ ht₂).2,
    (gravity_connection_assembly n w C hanti htf Γ dΓ A dA g gi dg ddg
      hg hsym).1,
    (gravity_connection_assembly n w C hanti htf Γ dΓ A dA g gi dg ddg
      hg hsym).2.1,
    (gravity_connection_assembly n w C hanti htf Γ dΓ A dA g gi dg ddg
      hg hsym).2.2⟩

end CFT.GaugeConnectionSU2LC
