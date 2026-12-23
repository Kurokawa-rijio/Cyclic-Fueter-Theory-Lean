/-
  帽子の輻射宇宙と、帽子・首の共通の時計。

  帽子 a = ℓ cos η は輻射の応力 p_r = p_T = ρ/3 を持ち、最大半径は
  首の半径 ℓ で、Friedmann 式 a′² + a² = (8πG/3)ρa⁴ = ℓ² をみたす。
  共通のガウス正規時間では帽子の崩壊は ℓ、首の焦点は πℓ/2 で別の
  出来事であり、共通の共形時間 η では首の焦点と帽子の崩壊は
  ともに η = π/2 にある。自己双対接続の位相 e^{−iη} は η = 0 で 1、
  η = π/2 で −i である。
-/
import CFT.Foundations.ClaimAssembly
import CFT.Spherical.OmegaCloseItems
import CFT.Unification.BridgeCommonClock
import CFT.Unification.SelfDualConnection

open Real

namespace CFT.Assembly

/-- IX.17: 帽子は輻射の宇宙（p_r = p_T = ρ/3、跡ゼロ）で、半径
    a = ℓ cos η の最大値は首の半径 ℓ（η = 0 で達成）であり、
    Friedmann 式 a′² + a² = (8πG/3)ρa⁴ = ℓ² が成り立つ。
    ここで ρ, p_r, p_T は a を尺度とする帽子の値
    ρ(g; 0, −1/a, a) の形で書く。 -/
theorem ix17_cap_radiation_max_radius_friedmann (G g l η : ℝ) (hg : g ≠ 0)
    (hl : 0 < l) (hc : cos η ≠ 0) (hℓ : l ^ 2 = 4 * π * G / g ^ 2) :
    (∀ x : ℝ, sin x ≠ 0 →
      CFT.EYM.pr g (cos x) (-(sin x) / l) (l * sin x)
          = CFT.EYM.rho g (cos x) (-(sin x) / l) (l * sin x) / 3
        ∧ CFT.EYM.pT g (cos x) (-(sin x) / l) (l * sin x)
          = CFT.EYM.rho g (cos x) (-(sin x) / l) (l * sin x) / 3
        ∧ -CFT.EYM.rho g (cos x) (-(sin x) / l) (l * sin x)
          + CFT.EYM.pr g (cos x) (-(sin x) / l) (l * sin x)
          + 2 * CFT.EYM.pT g (cos x) (-(sin x) / l) (l * sin x) = 0)
      ∧ HasDerivAt (fun e => l * cos e) (l * -sin η) η
      ∧ CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
          = 3 / (2 * g ^ 2 * (l * cos η) ^ 4)
      ∧ CFT.EYM.pr g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
          = CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η) / 3
      ∧ CFT.EYM.pT g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
          = CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η) / 3
      ∧ (l * -sin η) ^ 2 + (l * cos η) ^ 2
          = 8 * π * G / 3
            * CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
            * (l * cos η) ^ 4
      ∧ (l * -sin η) ^ 2 + (l * cos η) ^ 2 = l ^ 2
      ∧ 8 * π * G / 3
            * CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
            * (l * cos η) ^ 4 = l ^ 2
      ∧ (l * cos η) ^ 2 ≤ l ^ 2
      ∧ l * cos 0 = l
      ∧ ∀ e : ℝ, (l * cos e) ^ 2 ≤ l ^ 2 := by
  have hl' : l ≠ 0 := hl.ne'
  have ha : l * cos η ≠ 0 := mul_ne_zero hl' hc
  obtain ⟨hpr, hfried, hle⟩ :=
    cap_radiation_friedmann G g l η hg hl' hc hℓ
  have hstress := CFT.EYM.cap_stress g (l * cos η) (π / 2) hg ha (by simp)
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two] at hstress
  obtain ⟨hrho, -, hpTval⟩ := hstress
  have hrho' : CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
      = 3 / (2 * g ^ 2 * (l * cos η) ^ 4) := by
    simpa using hrho
  have hpT : CFT.EYM.pT g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
      = CFT.EYM.rho g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η) / 3 := by
    have hpT' : CFT.EYM.pT g 0 (-(1 : ℝ) / (l * cos η)) (l * cos η)
        = 1 / (2 * g ^ 2 * (l * cos η) ^ 4) := by
      simpa using hpTval
    rw [hpT', hrho']
    field_simp
  have hsum : (l * -sin η) ^ 2 + (l * cos η) ^ 2 = l ^ 2 := by
    linear_combination l ^ 2 * sin_sq_add_cos_sq η
  refine ⟨?_, (hasDerivAt_cos η).const_mul l, hrho', hpr, hpT, hfried,
    hsum, hfried.symm.trans hsum, hle, by simp, ?_⟩
  · intro x hx
    obtain ⟨c1, c2, c3⟩ := CFT.EYM.cap_stress g l x hg hl' hx
    refine ⟨?_, ?_,
      (CFT.EYM.ym_stress g _ _ _ hg (mul_ne_zero hl' hx)).2.2.2⟩
    · rw [c1, c2]; field_simp <;> ring
    · rw [c1, c3]; field_simp <;> ring
  · intro e
    have h := Real.cos_sq_le_one e
    nlinarith [sq_nonneg l, h]

/-- X.9: 共通の時計は初期の断面からのガウス正規時間である。首の同期
    座標は双曲面の上にあり g_tt = −1、g_tz = 0、g_zz = cos²(t/ℓ) で、
    帽子の共動時間 τ_c = ℓ sin η は dτ_c/dη = ℓ cos η をみたす。
    この時計で帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事であり、
    同じ点の同期座標と静的座標は sin τ cosh(x/ℓ) = sin(t/ℓ) などで
    結ばれ、静的な位置 u では sin τ = sin(t/ℓ) sin u、首の中心では
    静的な時計がガウス時間そのものになる。座標の同定は仮定として
    型に明示する。 -/
theorem x9_common_gaussian_clock (l t z τ x u η τc xc : ℝ) (hl : 0 < l)
    (h1 : l * sin (t / l) = l * cosh (x / l) * sin τ)
    (h2 : l * cos (t / l) * sinh (z / l) = l * sinh (x / l))
    (hu : cosh (x / l) * sin u = 1)
    (hc0 : l * cos (t / l) * cosh (0 / l) = l * cosh (xc / l) * cos τc)
    (hc1 : l * sin (t / l) = l * cosh (xc / l) * sin τc)
    (hc2 : l * cos (t / l) * sinh (0 / l) = l * sinh (xc / l)) :
    -(l * cos (t / l) * cosh (z / l)) ^ 2 - (l * sin (t / l)) ^ 2
        + (l * cos (t / l) * sinh (z / l)) ^ 2 = -l ^ 2
      ∧ (-(-sin (t / l) * cosh (z / l)) ^ 2 - cos (t / l) ^ 2
          + (-sin (t / l) * sinh (z / l)) ^ 2 = -1
        ∧ -((-sin (t / l) * cosh (z / l)) * (cos (t / l) * sinh (z / l)))
          - cos (t / l) * 0
          + (-sin (t / l) * sinh (z / l)) * (cos (t / l) * cosh (z / l)) = 0
        ∧ -(cos (t / l) * sinh (z / l)) ^ 2 - 0 ^ 2
          + (cos (t / l) * cosh (z / l)) ^ 2 = cos (t / l) ^ 2)
      ∧ (HasDerivAt (fun e => l * sin e) (l * cos η) η ∧ l * sin (π / 2) = l)
      ∧ l < π * l / 2
      ∧ cos (π * l / 2 / l) = 0
      ∧ l ≠ π * l / 2
      ∧ (sin τ * cosh (x / l) = sin (t / l)
        ∧ sinh (x / l) = cos (t / l) * sinh (z / l))
      ∧ sin τ = sin (t / l) * sin u
      ∧ (xc = 0 ∧ sin τc = sin (t / l) ∧ cos τc = cos (t / l)) := by
  have hl' : l ≠ 0 := hl.ne'
  have hsame := CFT.BridgeClock.same_point l t z τ x hl' h1 h2
  have htwo := CFT.BridgeClock.two_events l hl
  exact ⟨CFT.BridgeClock.on_hyperboloid l t z,
    CFT.BridgeClock.neck_gaussian t z l,
    CFT.BridgeClock.cap_gaussian l η,
    htwo.1, htwo.2, ne_of_lt htwo.1, hsame,
    CFT.BridgeClock.static_clock t l τ x u hsame.1 hu,
    CFT.BridgeClock.neck_centre_clock l t τc xc hl' hc0 hc1 hc2⟩

/-- XII.5: 共通の時計は共形時間 η である。首 AdS₂ の大域座標と同期
    座標はともに双曲面の埋め込みであり、同期座標の焦点 t = πℓ/2 は
    大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 ℓ cos η = 0 と
    同じ共形時間にある。固有時間では帽子 ℓ、首 πℓ/2 で異なる。
    位相の読みは η そのもので、(1 − i tan θ)cos θ = e^{−iθ} であり、
    θ = 0 で 1、θ = π/2 で −i である。座標の同定と η, χ の範囲は
    仮定として型に明示する。 -/
theorem xii5_common_conformal_clock (l t z η χ : ℝ) (hl : 0 < l)
    (ht : t = π * l / 2)
    (h0 : cos (t / l) * cosh (z / l) * sin χ = cos η)
    (h2 : cos (t / l) * sinh (z / l) * sin χ = cos χ)
    (hη0 : 0 ≤ η) (hηπ : η ≤ π) (hχ0 : 0 ≤ χ) (hχπ : χ ≤ π) :
    -(cos η) ^ 2 - (sin η) ^ 2 + (cos χ) ^ 2 = -(sin χ) ^ 2
      ∧ -(cos (t / l) * cosh (z / l)) ^ 2 - (sin (t / l)) ^ 2
          + (cos (t / l) * sinh (z / l)) ^ 2 = -1
      ∧ cos (t / l) = 0
      ∧ cos η = 0 ∧ cos χ = 0 ∧ l * cos η = 0
      ∧ η = π / 2 ∧ χ = π / 2
      ∧ l * cos (π / 2) = 0
      ∧ l < π * l / 2
      ∧ (∀ θ : ℝ, cos θ ≠ 0 →
          (1 + Complex.I * ((-(sin θ / cos θ) : ℝ) : ℂ)) * (cos θ : ℂ)
            = Complex.exp (-(θ : ℂ) * Complex.I))
      ∧ Complex.exp (-(0 : ℂ) * Complex.I) = 1
      ∧ Complex.exp (-((π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have htwo := CFT.BridgeClock.two_events l hl
  have hfocus : cos (t / l) = 0 := by
    rw [ht]
    exact htwo.2
  have hcos := CFT.OC.oc_focus l (t / l) (z / l) η χ hfocus h0 h2
  have hη : η = π / 2 :=
    Real.injOn_cos ⟨hη0, hηπ⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [hcos.1, cos_pi_div_two])
  have hχ : χ = π / 2 :=
    Real.injOn_cos ⟨hχ0, hχπ⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by rw [hcos.2.1, cos_pi_div_two])
  exact ⟨CFT.OC.oc_ads_global η χ, CFT.OC.oc_ads_sync (t / l) (z / l),
    hfocus, hcos.1, hcos.2.1, hcos.2.2, hη, hχ,
    by rw [cos_pi_div_two, mul_zero], htwo.1,
    fun θ hθ => CFT.SelfDual.phase_lemma θ hθ,
    CFT.SelfDual.end_phase.1, CFT.SelfDual.end_phase.2⟩

end CFT.Assembly
