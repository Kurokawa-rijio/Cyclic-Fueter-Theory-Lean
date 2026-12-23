/-
  鍵 K1（XV.1・XV.2）：トレースの方程式を実際の関数 Ω(η, χ) につなぐ。

  帯 0 < χ < π の上の C² 級関数 Ω(η, χ) と、物理の計量 g = Ω²ĝ（ĝ は静的宇宙 ℝ × S³）について、
  スカラー曲率 R（`CFT.ConformalScalarCurvature.scalConf` に Ω の実際の偏微分を入れたもの）と
  面積半径 r = Ω sin χ の間に
    R = 6(Ω − □̂Ω)/Ω³、  r_ηη − r_χχ = −sin χ (□̂Ω − Ω)
  が成り立つ。したがって R = 0 ⇔ □̂Ω = Ω ⇔ r_ηη = r_χχ。
  応力 T_ij = A_ij − ¼ g_ij g^{kl}A_kl（4 次元の Yang–Mills の応力の形）はトレースが 0 なので、
  Einstein 方程式から R = 0 が出る。

  XV.2 の組立て `xv2_area_radius_headline`：この Einstein 方程式をみたす Ω について、
  r は平らな波動方程式の解で r = F(η + χ) + G(η − χ)。極で r → 0 のときに限り r = F(η + χ) − F(η − χ)。
  帽子は F = (ℓ/2) sin、首 r = ℓ ≠ 0 は F = G = ℓ/2 で、差の形には書けない。

  入力（仮定）として型に明示するもの：Ω が η, χ だけの C² 級関数で零点をもたないこと、
  Einstein 方程式の成分、応力が A − ¼ g tr A の形であること。
  Yang–Mills の応力が A − ¼ g tr A の形であること自体（A_ij = Σ_a g^{kl}F^a_ik F^a_jl）は同定で、ここでは導かない。
-/
import CFT.Quantum.AreaRadiusDAlembert
import CFT.Spherical.ConformalScalarCurvatureDerivation

namespace CFT.TraceKey

open Real Set Filter Topology CFT.DAlembert CFT.ConformalScalarCurvature

/-! ### 4 × 4 の成分の代数 -/

/-- 補題（軽）：g^{ij}g_ij = 4（g = Ω²ĝ）。仮定：Ω, s, u ≠ 0 -/
theorem gInv_contract_g (Om s u : ℝ) (hOm : Om ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    ∑ i, ∑ j, gInv Om s u i j * g Om s u i j = 4 := by
  simp [Fin.sum_univ_four, gInv, g, ghat, ghatDiag, hOm, hs, hu] <;>
    first | (field_simp; ring1) | (field_simp; norm_num) | (field_simp; done) | norm_num

/-- 補題（軽）：A − ¼ g tr A のトレースは 0（4 次元の Yang–Mills の応力の形）。
    仮定：g^{ij}g_ij = 4 -/
theorem trace_removed (gi gm A : Fin 4 → Fin 4 → ℝ) (h4 : ∑ i, ∑ j, gi i j * gm i j = 4) :
    ∑ i, ∑ j, gi i j * (A i j - 1 / 4 * gm i j * ∑ k, ∑ l, gi k l * A k l) = 0 := by
  have key : ∀ S : ℝ, ∑ i, ∑ j, gi i j * (A i j - 1 / 4 * gm i j * S)
      = (∑ i, ∑ j, gi i j * A i j) - 1 / 4 * S * ∑ i, ∑ j, gi i j * gm i j := by
    intro S
    simp only [Fin.sum_univ_four]
    ring1
  rw [key, h4]
  ring1

/-- 補題（中）：Einstein 方程式 R_ij − ½R g_ij = κT_ij で T のトレースが 0 なら R = 0。
    仮定：g^{ij}g_ij = 4、g^{ij}T_ij = 0 -/
theorem scalar_zero_of_traceless (gi gm ric T : Fin 4 → Fin 4 → ℝ) (κ : ℝ)
    (h4 : ∑ i, ∑ j, gi i j * gm i j = 4) (hT : ∑ i, ∑ j, gi i j * T i j = 0)
    (hE : ∀ i j, ric i j - 1 / 2 * scalOf gi ric * gm i j = κ * T i j) : scalOf gi ric = 0 := by
  have key : ∀ S : ℝ, ∑ i, ∑ j, gi i j * (ric i j - 1 / 2 * S * gm i j)
      = (∑ i, ∑ j, gi i j * ric i j) - 1 / 2 * S * ∑ i, ∑ j, gi i j * gm i j := by
    intro S
    simp only [Fin.sum_univ_four]
    ring1
  have hR : ∑ i, ∑ j, gi i j * (κ * T i j) = κ * ∑ i, ∑ j, gi i j * T i j := by
    simp only [Fin.sum_univ_four]
    ring1
  have hsum : ∑ i, ∑ j, gi i j * (ric i j - 1 / 2 * scalOf gi ric * gm i j)
      = ∑ i, ∑ j, gi i j * (κ * T i j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hE i j]
  have hdef : ∑ i, ∑ j, gi i j * ric i j = scalOf gi ric := rfl
  rw [key, hR, h4, hT, hdef] at hsum
  linarith

/-! ### 実際の関数 Ω(η, χ) の偏微分 -/

/-- Ω の 1 階偏微分の組 (∂_η, ∂_χ, ∂_θ, ∂_φ)（定義）。Ω は η, χ だけの関数 -/
noncomputable def jetO (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ := ![pE Ω p, pC Ω p, 0, 0]

/-- Ω の 2 階偏微分の表 Q e₂ e₁ = ∂_{e₂}∂_{e₁}Ω（定義） -/
noncomputable def jetQ (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![pEE Ω p, pEC Ω p, 0, 0], ![pCE Ω p, pCC Ω p, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- 静的宇宙の波動作用素 □̂Ω の値（定義）。Ω の実際の偏微分を入れたもの -/
noncomputable def boxOmega (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  boxHat (jetO Ω p) (jetQ Ω p) (sin p.2) (cos p.2) (sin θ) (cos θ)

/-- g = Ω²ĝ の Ricci テンソル（定義）。Ω の実際の偏微分を入れたもの -/
noncomputable def ricOmega (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ricOf (chrConf (Ω p) (jetO Ω p) (sin p.2) (cos p.2) (sin θ) (cos θ))
    (dchrConf (Ω p) (jetO Ω p) (jetQ Ω p) (sin p.2) (cos p.2) (sin θ) (cos θ))

/-- g = Ω²ĝ のスカラー曲率（定義） -/
noncomputable def scalOmega (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  scalOf (gInv (Ω p) (sin p.2) (sin θ)) (ricOmega Ω p θ)

/-- 面積半径 r = Ω sin χ（定義） -/
noncomputable def areaR (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Ω p * sin p.2

/-- 補題（計算・中）：□̂Ω = −Ω_ηη + Ω_χχ + 2 cot χ Ω_χ の成分計算。仮定：s, u ≠ 0 -/
theorem boxHat_explicit (a b ee ec ce cc s c u v : ℝ) (hs : s ≠ 0) (hu : u ≠ 0) :
    boxHat ![a, b, 0, 0] ![![ee, ec, 0, 0], ![ce, cc, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] s c u v
      = -ee + cc + 2 * c / s * b := by
  have h : ∀ z : ℝ, -ee + cc + 2 * c / s * b = z →
      boxHat ![a, b, 0, 0] ![![ee, ec, 0, 0], ![ce, cc, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] s c u v = z := by
    intro z hz
    simp [boxHat, chrHat, chrOf, chr1Of, ghatInv, dghat, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons]
    rw [← hz]
    first | (field_simp; ring1) | (field_simp; done) | ring1
  exact h _ rfl

/-- 補題（中）：r = Ω sin χ の 2 階偏微分。r_ηη = Ω_ηη sin χ、
    r_χχ = Ω_χχ sin χ + 2Ω_χ cos χ − Ω sin χ。仮定：Ω は帯で C² 級 -/
theorem areaR_second (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    ContDiffOn ℝ 2 (areaR Ω) strip ∧
    pEE (areaR Ω) (η, χ) = pEE Ω (η, χ) * sin χ ∧
    pCC (areaR Ω) (η, χ) = pCC Ω (η, χ) * sin χ + 2 * pC Ω (η, χ) * cos χ - Ω (η, χ) * sin χ := by
  have hsin : ContDiff ℝ 2 (fun p : ℝ × ℝ => sin p.2) := Real.contDiff_sin.comp contDiff_snd
  have hr : ContDiffOn ℝ 2 (areaR Ω) strip := hΩ.mul hsin.contDiffOn
  have hlE : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t := fun t =>
    (hasDerivAt_id' t).prod (hasDerivAt_const t χ)
  have hlC : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) t := fun t =>
    (hasDerivAt_const t η).prod (hasDerivAt_id' t)
  have hm : ∀ t : ℝ, ((t, χ) : ℝ × ℝ) ∈ strip := fun t => mem_strip h0 h1
  refine ⟨hr, ?_, ?_⟩
  · have hfirst : ∀ t : ℝ, fderiv ℝ (areaR Ω) (t, χ) (1, 0) = fderiv ℝ Ω (t, χ) (1, 0) * sin χ := by
      intro t
      have a1 := curve_deriv hr (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (hlE t) (hm t)
      have a2 := (curve_deriv hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) t (hlE t) (hm t)).mul_const (sin χ)
      exact a1.unique a2
    have b1 := curve_deriv2 hr (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (hlE η) (hm η)
    have b2 := (curve_deriv2 hΩ (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) (1, 0) η (hlE η) (hm η)).mul_const (sin χ)
    have hfun : (fun s : ℝ => fderiv ℝ (areaR Ω) (s, χ) (1, 0))
        = fun s : ℝ => fderiv ℝ Ω (s, χ) (1, 0) * sin χ := funext hfirst
    have b1' : HasDerivAt (fun s : ℝ => fderiv ℝ (areaR Ω) (s, χ) (1, 0))
        (fderiv ℝ (fderiv ℝ (areaR Ω)) (η, χ) (1, 0) (1, 0)) η := b1
    rw [hfun] at b1'
    exact b1'.unique b2
  · have hfirst : ∀ t : ℝ, 0 < t → t < π → fderiv ℝ (areaR Ω) (η, t) (0, 1)
        = fderiv ℝ Ω (η, t) (0, 1) * sin t + Ω (η, t) * cos t := by
      intro t ht0 ht1
      have a1 := curve_deriv hr (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) t (hlC t) (mem_strip ht0 ht1)
      have a2 := (curve_deriv hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) t (hlC t)
        (mem_strip ht0 ht1)).mul (Real.hasDerivAt_sin t)
      exact a1.unique a2
    have b1 : HasDerivAt (fun s : ℝ => fderiv ℝ (areaR Ω) (η, s) (0, 1))
        (fderiv ℝ (fderiv ℝ (areaR Ω)) (η, χ) (0, 1) (0, 1)) χ :=
      curve_deriv2 hr (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ (hlC χ) (mem_strip h0 h1)
    have b2 : HasDerivAt (fun s : ℝ => fderiv ℝ Ω (η, s) (0, 1) * sin s + Ω (η, s) * cos s)
        (fderiv ℝ (fderiv ℝ Ω) (η, χ) (0, 1) (0, 1) * sin χ + fderiv ℝ Ω (η, χ) (0, 1) * cos χ
          + (fderiv ℝ Ω (η, χ) (0, 1) * cos χ + Ω (η, χ) * -sin χ)) χ :=
      ((curve_deriv2 hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) (0, 1) χ (hlC χ)
        (mem_strip h0 h1)).mul (Real.hasDerivAt_sin χ)).add
        ((curve_deriv hΩ (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (hlC χ)
        (mem_strip h0 h1)).mul (Real.hasDerivAt_cos χ))
    have hev : (fun s : ℝ => fderiv ℝ (areaR Ω) (η, s) (0, 1))
        =ᶠ[𝓝 χ] fun s : ℝ => fderiv ℝ Ω (η, s) (0, 1) * sin s + Ω (η, s) * cos s := by
      filter_upwards [Ioo_mem_nhds h0 h1] with t ht
      exact hfirst t ht.1 ht.2
    have b3 := b1.unique (b2.congr_of_eventuallyEq hev)
    unfold pCC pC
    rw [b3]
    ring1

/-- XV.2 (d)（定理・中）：r_ηη − r_χχ = −sin χ (□̂Ω − Ω)。
    仮定：Ω は帯で C² 級、sin θ ≠ 0 -/
theorem wave_eq_neg_sin_box (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) :
    pEE (areaR Ω) (η, χ) - pCC (areaR Ω) (η, χ) = -sin χ * (boxOmega Ω (η, χ) θ - Ω (η, χ)) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  obtain ⟨-, hE, hC⟩ := areaR_second Ω hΩ η χ h0 h1
  have hb : boxOmega Ω (η, χ) θ = -pEE Ω (η, χ) + pCC Ω (η, χ) + 2 * cos χ / sin χ * pC Ω (η, χ) :=
    boxHat_explicit _ _ _ _ _ _ _ _ _ _ hs hθ
  have hcs : sin χ * (2 * cos χ / sin χ * pC Ω (η, χ)) = 2 * pC Ω (η, χ) * cos χ := by
    first | (field_simp; ring1) | (field_simp; done)
  rw [hE, hC, hb]
  linear_combination hcs

/-- XV.1・XV.2 (e)（定理・中）：R = 0 ⇔ □̂Ω = Ω（各点）。仮定：Ω ≠ 0、sin θ ≠ 0 -/
theorem scalar_zero_iff_box (Ω : ℝ × ℝ → ℝ) (η χ θ : ℝ) (h0 : 0 < χ) (h1 : χ < π)
    (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    scalOmega Ω (η, χ) θ = 0 ↔ boxOmega Ω (η, χ) θ = Ω (η, χ) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hR : scalOmega Ω (η, χ) θ = (6 - 6 * boxOmega Ω (η, χ) θ / Ω (η, χ)) / Ω (η, χ) ^ 2 :=
    scalConf_eq (Ω (η, χ)) (jetO Ω (η, χ)) (jetQ Ω (η, χ)) (sin χ) (cos χ) (sin θ) (cos θ) hne
      (sin_sq_add_cos_sq χ) hs hθ
  rw [hR]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h2 | h2
    · have h3 : 6 * boxOmega Ω (η, χ) θ / Ω (η, χ) = 6 := by linarith
      rw [div_eq_iff hne] at h3
      linarith
    · exact absurd h2 (pow_ne_zero 2 hne)
  · intro h
    rw [h, mul_div_assoc, div_self hne]
    norm_num

/-- XV.2 (f)（定理・中）：トレースの方程式 R = 0 と面積半径の波動方程式 r_ηη = r_χχ は各点で同値。
    仮定：Ω は帯で C² 級、Ω ≠ 0、sin θ ≠ 0 -/
theorem scalar_zero_iff_wave (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0) :
    scalOmega Ω (η, χ) θ = 0 ↔ pEE (areaR Ω) (η, χ) = pCC (areaR Ω) (η, χ) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hw := wave_eq_neg_sin_box Ω hΩ η χ θ h0 h1 hθ
  rw [scalar_zero_iff_box Ω η χ θ h0 h1 hθ hne]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hw
    linarith
  · intro h
    rw [h, sub_self] at hw
    rcases mul_eq_zero.mp hw.symm with h2 | h2
    · exact absurd (neg_eq_zero.mp h2) hs
    · linarith

/-- トレース 0 の応力をもつ Einstein 方程式（定義）：帯の各点と sin θ ≠ 0 で、ある対称とは限らない
    成分 A があって R_ij − ½R g_ij = κ(A_ij − ¼ g_ij g^{kl}A_kl)。
    Yang–Mills では A_ij = Σ_a g^{kl}F^a_ik F^a_jl -/
def EinsteinTraceless (κ : ℝ) (Ω : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → ∀ i j,
    ricOmega Ω p θ i j - 1 / 2 * scalOmega Ω p θ * g (Ω p) (sin p.2) (sin θ) i j
      = κ * (A p θ i j - 1 / 4 * g (Ω p) (sin p.2) (sin θ) i j
          * ∑ k, ∑ l, gInv (Ω p) (sin p.2) (sin θ) k l * A p θ k l)

/-- XV.1 (g)（定理・中、各点の形）：考えている点だけで Ω ≠ 0 を仮定する。帽子 Ω = ℓ cos η にも |η| < π/2 で使える -/
theorem trace_equation_at (κ : ℝ) (Ω : ℝ × ℝ → ℝ) (A : Fin 4 → Fin 4 → ℝ) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) (hne : Ω (η, χ) ≠ 0)
    (hE : ∀ i j, ricOmega Ω (η, χ) θ i j - 1 / 2 * scalOmega Ω (η, χ) θ * g (Ω (η, χ)) (sin χ) (sin θ) i j
      = κ * (A i j - 1 / 4 * g (Ω (η, χ)) (sin χ) (sin θ) i j
          * ∑ k, ∑ l, gInv (Ω (η, χ)) (sin χ) (sin θ) k l * A k l)) :
    scalOmega Ω (η, χ) θ = 0 ∧ boxOmega Ω (η, χ) θ = Ω (η, χ) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have h4 := gInv_contract_g (Ω (η, χ)) (sin χ) (sin θ) hne hs hθ
  have hR : scalOmega Ω (η, χ) θ = 0 :=
    scalar_zero_of_traceless _ (g (Ω (η, χ)) (sin χ) (sin θ)) _ _ κ h4
      (trace_removed _ (g (Ω (η, χ)) (sin χ) (sin θ)) A h4) hE
  exact ⟨hR, (scalar_zero_iff_box Ω η χ θ h0 h1 hθ hne).mp hR⟩

/-- XV.1 (g)（定理・中）：トレース 0 の応力の Einstein 方程式から R = 0 と □̂Ω = Ω（一般の Ω(η, χ)）。
    仮定：Ω は帯で零点をもたない、Einstein 方程式 -/
theorem trace_equation (κ : ℝ) (Ω : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
    (hne : ∀ p ∈ strip, Ω p ≠ 0) (hE : EinsteinTraceless κ Ω A) (η χ θ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) (hθ : sin θ ≠ 0) :
    scalOmega Ω (η, χ) θ = 0 ∧ boxOmega Ω (η, χ) θ = Ω (η, χ) := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hm : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have h4 := gInv_contract_g (Ω (η, χ)) (sin χ) (sin θ) (hne _ hm) hs hθ
  have hR : scalOmega Ω (η, χ) θ = 0 :=
    scalar_zero_of_traceless _ (g (Ω (η, χ)) (sin χ) (sin θ)) _ _ κ h4
      (trace_removed _ (g (Ω (η, χ)) (sin χ) (sin θ)) (A (η, χ) θ) h4) (hE _ hm θ hθ)
  exact ⟨hR, (scalar_zero_iff_box Ω η χ θ h0 h1 hθ (hne _ hm)).mp hR⟩

/-- XV.2 の組立て（定理・重、各点の形）。Ω ≠ 0 はトレースの方程式と比べる点だけで仮定するので、
    帽子 Ω = ℓ cos η（η = ±π/2 で 0）にも使える。面積半径 r = Ω sin χ は平らな 2 次元の波動方程式の解で、
    トレースの方程式と同値。一般解は r = F(η + χ) + G(η − χ)、極で r → 0 のときに限り
    r = F(η + χ) − F(η − χ)。帽子は F = (ℓ/2) sin、首 r = ℓ ≠ 0 は F = G = ℓ/2 で、差の形には書けない。
    仮定：Ω は帯で C² 級。トレースの方程式 R = 0（Einstein 方程式からは `trace_equation`） -/
theorem xv2_area_radius_at (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip) :
    (∀ η χ θ : ℝ, 0 < χ → χ < π → sin θ ≠ 0 → Ω (η, χ) ≠ 0 →
        (scalOmega Ω (η, χ) θ = 0 ↔ pEE (areaR Ω) (η, χ) = pCC (areaR Ω) (η, χ))) ∧
    ((∀ p ∈ strip, pEE (areaR Ω) p = pCC (areaR Ω) p) →
      (∃ F G : ℝ → ℝ, Continuous F ∧ Continuous G ∧
        ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) * sin χ = F (η + χ) + G (η - χ)) ∧
      ((∀ η : ℝ, Tendsto (fun χ : ℝ => Ω (η, χ) * sin χ) (𝓝[>] 0) (𝓝 0)) ↔
        ∃ F : ℝ → ℝ, Continuous F ∧
          ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) * sin χ = F (η + χ) - F (η - χ))) ∧
    (∀ l η χ : ℝ, l * cos η * sin χ = l / 2 * sin (η + χ) - l / 2 * sin (η - χ)) ∧
    (∀ l χ : ℝ, 0 < χ → χ < π → l / sin χ * sin χ = l / 2 + l / 2) ∧
    (∀ l : ℝ, l ≠ 0 → ¬ ∃ F : ℝ → ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      l / sin χ * sin χ = F (η + χ) - F (η - χ)) := by
  refine ⟨fun η χ θ h0 h1 hθ hne => scalar_zero_iff_wave Ω hΩ η χ θ h0 h1 hθ hne, ?_, ?_, ?_, ?_⟩
  · intro hw
    have hr : ContDiffOn ℝ 2 (areaR Ω) strip :=
      (areaR_second Ω hΩ 0 (π / 2) (by have := pi_pos; linarith) (by have := pi_pos; linarith)).1
    exact ⟨dalembert_general hr hw, dalembert_pole_iff hr hw⟩
  · intro l η χ
    rw [sin_add, sin_sub]
    ring1
  · intro l χ h0 h1
    rw [div_mul_cancel₀ l (sin_pos_of_pos_of_lt_pi h0 h1).ne']
    ring1
  · rintro l hl ⟨F, hF⟩
    refine hl (const_eq_diff_imp_zero l F ?_)
    intro η χ h0 h1
    rw [← hF η χ h0 h1, div_mul_cancel₀ l (sin_pos_of_pos_of_lt_pi h0 h1).ne']

/-- XV.2 の組立て（定理・重）：面積半径 r = Ω sin χ は平らな 2 次元の波動方程式の解で、
    トレースの方程式と同値。一般解は r = F(η + χ) + G(η − χ)、極で r → 0 のときに限り
    r = F(η + χ) − F(η − χ)。帽子は F = (ℓ/2) sin、首 r = ℓ ≠ 0 は F = G = ℓ/2 で、差の形には書けない。
    仮定：Ω は帯で C² 級で零点をもたない。トレースの方程式 R = 0（Einstein 方程式からは `trace_equation`） -/
theorem xv2_area_radius_headline (Ω : ℝ × ℝ → ℝ) (hΩ : ContDiffOn ℝ 2 Ω strip)
    (hne : ∀ p ∈ strip, Ω p ≠ 0) :
    ((∀ η χ θ : ℝ, 0 < χ → χ < π → sin θ ≠ 0 → scalOmega Ω (η, χ) θ = 0) ↔
        ∀ p ∈ strip, pEE (areaR Ω) p = pCC (areaR Ω) p) ∧
    ((∀ p ∈ strip, pEE (areaR Ω) p = pCC (areaR Ω) p) →
      (∃ F G : ℝ → ℝ, Continuous F ∧ Continuous G ∧
        ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) * sin χ = F (η + χ) + G (η - χ)) ∧
      ((∀ η : ℝ, Tendsto (fun χ : ℝ => Ω (η, χ) * sin χ) (𝓝[>] 0) (𝓝 0)) ↔
        ∃ F : ℝ → ℝ, Continuous F ∧
          ∀ η χ : ℝ, 0 < χ → χ < π → Ω (η, χ) * sin χ = F (η + χ) - F (η - χ))) ∧
    (∀ l η χ : ℝ, l * cos η * sin χ = l / 2 * sin (η + χ) - l / 2 * sin (η - χ)) ∧
    (∀ l χ : ℝ, 0 < χ → χ < π → l / sin χ * sin χ = l / 2 + l / 2) ∧
    (∀ l : ℝ, l ≠ 0 → ¬ ∃ F : ℝ → ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
      l / sin χ * sin χ = F (η + χ) - F (η - χ)) := by
  have hhalf : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro h ⟨η, χ⟩ hp
    exact (scalar_zero_iff_wave Ω hΩ η χ (π / 2) hp.1 hp.2 hhalf (hne _ hp)).mp
      (h η χ (π / 2) hp.1 hp.2 hhalf)
  · intro h η χ θ h0 h1 hθ
    exact (scalar_zero_iff_wave Ω hΩ η χ θ h0 h1 hθ (hne _ (mem_strip h0 h1))).mpr
      (h _ (mem_strip h0 h1))
  · intro hw
    have hr : ContDiffOn ℝ 2 (areaR Ω) strip :=
      (areaR_second Ω hΩ 0 (π / 2) (by have := pi_pos; linarith) (by have := pi_pos; linarith)).1
    exact ⟨dalembert_general hr hw, dalembert_pole_iff hr hw⟩
  · intro l η χ
    rw [sin_add, sin_sub]
    ring1
  · intro l χ h0 h1
    rw [div_mul_cancel₀ l (sin_pos_of_pos_of_lt_pi h0 h1).ne']
    ring1
  · rintro l hl ⟨F, hF⟩
    refine hl (const_eq_diff_imp_zero l F ?_)
    intro η χ h0 h1
    rw [← hF η χ h0 h1, div_mul_cancel₀ l (sin_pos_of_pos_of_lt_pi h0 h1).ne']

end CFT.TraceKey
