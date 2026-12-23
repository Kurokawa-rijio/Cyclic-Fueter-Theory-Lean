/-
  主張の成り立つ範囲の確定と組立て。

  (1) Codazzi 方程式の一般解は、Ricci 固有値が相異なり σ₁・σ₂ が一定である
      クラスにおいて、固有値の微分と接続係数が (λ, α, β, γ, η) で決まる
      という決定性の形で成り立つ。構造式から曲率が λ で決まり、第一段階の
      両立条件は Bochner 恒等式である。固有値が一致する場合は決定性の式は
      成り立たない（反例）。
  (2) 電荷は源の積分で決まり任意の実数値を取りうる力学的な量であるのに対し、
      磁荷は遷移関数の一価性のもとで整数に量子化される位相的な量である。
      一価性を外せば磁束の式だけでは量子化は従わない（反例）。
  (3) 帽子と首の接合では形は C¹ でつながるが曲率・密度・圧力は跳び、
      ハミルトン拘束をみたす r″ は二つの値だけであるため、厳密解どうしの
      貼り合わせは C² にならない。W = r′ を外せば中間の r″ が実現でき、
      二値性はその仮定に固有である（反例）。
-/
import CFT.Cartan.C2FirstStage
import CFT.Unification.MaxwellFromAction
import CFT.Unification.MonopoleBundleChern
import CFT.Junction.RootJunctionJump
import CFT.Junction.RealFunctionClosings

namespace CFT.StrongClaimRange

open Real

/-! ### Codazzi 一般解・構造式・第一段階の両立条件 -/

section Codazzi

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {F₁ F₂ : CFT.Cartan.Frame R} {lam : Fin 3 → R}

/-- 決定性：固有値が相異なるクラスでは、(λ, α, β, γ, η) が一致すれば
固有値の全ての微分と独立な接続係数が一致する。 -/
theorem codazzi_determination (H₁ : CFT.Cartan.C2 F₁ lam) (H₂ : CFT.Cartan.C2 F₂ lam)
    (hα : CFT.Cartan.alpha F₁ lam = CFT.Cartan.alpha F₂ lam)
    (hβ : CFT.Cartan.beta F₁ lam = CFT.Cartan.beta F₂ lam)
    (hγ : CFT.Cartan.gamma F₁ lam = CFT.Cartan.gamma F₂ lam)
    (hη : CFT.Cartan.eta F₁ lam = CFT.Cartan.eta F₂ lam) :
    (F₁.e 0 (lam 0) = F₂.e 0 (lam 0)) ∧ (F₁.e 0 (lam 1) = F₂.e 0 (lam 1))
      ∧ (F₁.e 0 (lam 2) = F₂.e 0 (lam 2)) ∧ (F₁.e 1 (lam 0) = F₂.e 1 (lam 0))
      ∧ (F₁.e 1 (lam 1) = F₂.e 1 (lam 1)) ∧ (F₁.e 1 (lam 2) = F₂.e 1 (lam 2))
      ∧ (F₁.e 2 (lam 0) = F₂.e 2 (lam 0)) ∧ (F₁.e 2 (lam 1) = F₂.e 2 (lam 1))
      ∧ (F₁.e 2 (lam 2) = F₂.e 2 (lam 2))
      ∧ (F₁.Γ 0 1 0 = F₂.Γ 0 1 0) ∧ (F₁.Γ 0 1 1 = F₂.Γ 0 1 1)
      ∧ (F₁.Γ 0 1 2 = F₂.Γ 0 1 2) ∧ (F₁.Γ 0 2 0 = F₂.Γ 0 2 0)
      ∧ (F₁.Γ 0 2 1 = F₂.Γ 0 2 1) ∧ (F₁.Γ 0 2 2 = F₂.Γ 0 2 2)
      ∧ (F₁.Γ 1 2 0 = F₂.Γ 1 2 0) ∧ (F₁.Γ 1 2 1 = F₂.Γ 1 2 1)
      ∧ (F₁.Γ 1 2 2 = F₂.Γ 1 2 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | rw [H₁.pD00, H₂.pD00, hα]
      | rw [H₁.pD01, H₂.pD01, hα]
      | rw [H₁.pD02, H₂.pD02, hα]
      | rw [H₁.pD10, H₂.pD10, hβ]
      | rw [H₁.pD11, H₂.pD11, hβ]
      | rw [H₁.pD12, H₂.pD12, hβ]
      | rw [H₁.pD20, H₂.pD20, hγ]
      | rw [H₁.pD21, H₂.pD21, hγ]
      | rw [H₁.pD22, H₂.pD22, hγ]
      | rw [H₁.pG010, H₂.pG010, hβ]
      | rw [H₁.pG011, H₂.pG011, hα]
      | rw [H₁.pG012, H₂.pG012, hη]
      | rw [H₁.pG020, H₂.pG020, hγ]
      | rw [H₁.pG021, H₂.pG021, hη]
      | rw [H₁.pG022, H₂.pG022, hα]
      | rw [H₁.pG120, H₂.pG120, hη]
      | rw [H₁.pG121, H₂.pG121, hγ]
      | rw [H₁.pG122, H₂.pG122, hβ]

/-- 構造式と第一段階の両立条件：曲率は固有値で決まり、
|∇Ric|² + Σ_{i<j} K_ij (λ_i − λ_j)² = 0 が成り立つ。 -/
theorem codazzi_structure_compatibility {F : CFT.Cartan.Frame R}
    (H : CFT.Cartan.C2 F lam) :
    (∀ n j k m, F.Riem n j k m = CFT.Cartan.Kriem lam n j k m)
      ∧ F.gradRic2 lam + CFT.Cartan.kappaSum lam = 0 :=
  ⟨fun n j k m => H.riem n j k m, H.bochner⟩

/-- 固有値が一致する場合の枠：微分は零、接続係数は Γ 0 2 2 = 1 のみ非零。 -/
noncomputable def degenerateFrame : CFT.Cartan.Frame ℝ where
  e := fun _ => 0
  Γ := fun i j k =>
    if i = 0 ∧ j = 2 ∧ k = 2 then 1 else if i = 2 ∧ j = 0 ∧ k = 2 then -1 else 0
  metric := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  torsion := by
    intro k m f
    simp

/-- 反例：固有値がすべて一致すれば、Codazzi 条件と σ₁・σ₂ の一定性が
成り立っても、決定性の式 Γ 0 2 2 = α(λ₀² + λ₁² − 2λ₀λ₁) は成り立たない。
相異なる固有値という仮定は外せない。 -/
theorem codazzi_distinctness_essential :
    (∀ k i j, degenerateFrame.nablaRic (fun _ => 0) k i j
        = degenerateFrame.nablaRic (fun _ => 0) i k j)
      ∧ (∀ k, degenerateFrame.e k ((0 : ℝ) + 0 + 0) = 0)
      ∧ (∀ k, degenerateFrame.e k ((0 : ℝ) * 0 + 0 * 0 + 0 * 0) = 0)
      ∧ degenerateFrame.Γ 0 2 2 = 1
      ∧ ¬ (degenerateFrame.Γ 0 2 2
          = CFT.Cartan.alpha degenerateFrame (fun _ => 0)
            * ((0 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 * 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    have hric : ∀ a b : Fin 3, CFT.Cartan.ricD (fun _ => (0 : ℝ)) a b = 0 := by
      intro a b
      by_cases hab : a = b <;> simp [CFT.Cartan.ricD, hab]
    simp [degenerateFrame, CFT.Cartan.Frame.nablaRic, hric]
  · intro k; simp [degenerateFrame]
  · intro k; simp [degenerateFrame]
  · simp [degenerateFrame]
  · simp [degenerateFrame]

/-- 組立て：相異なる固有値のクラスでの決定性・構造式・両立条件と、
固有値の一致する場合の反例による限界。 -/
theorem ii4_headline_assembly :
    (∀ (R : Type*) [CommRing R] [Algebra ℚ R] (F : CFT.Cartan.Frame R)
        (lam : Fin 3 → R), CFT.Cartan.C2 F lam →
        (∀ n j k m, F.Riem n j k m = CFT.Cartan.Kriem lam n j k m)
          ∧ F.gradRic2 lam + CFT.Cartan.kappaSum lam = 0
          ∧ ∀ F₂ : CFT.Cartan.Frame R, CFT.Cartan.C2 F₂ lam →
            CFT.Cartan.alpha F lam = CFT.Cartan.alpha F₂ lam →
            CFT.Cartan.beta F lam = CFT.Cartan.beta F₂ lam →
            CFT.Cartan.gamma F lam = CFT.Cartan.gamma F₂ lam →
            CFT.Cartan.eta F lam = CFT.Cartan.eta F₂ lam →
            (F.e 0 (lam 0) = F₂.e 0 (lam 0)) ∧ (F.e 1 (lam 1) = F₂.e 1 (lam 1))
              ∧ (F.e 2 (lam 2) = F₂.e 2 (lam 2))
              ∧ (F.Γ 0 2 2 = F₂.Γ 0 2 2) ∧ (F.Γ 1 2 2 = F₂.Γ 1 2 2)
              ∧ (F.Γ 1 2 1 = F₂.Γ 1 2 1) ∧ (F.Γ 0 1 2 = F₂.Γ 0 1 2))
      ∧ (∀ k i j, degenerateFrame.nablaRic (fun _ => 0) k i j
            = degenerateFrame.nablaRic (fun _ => 0) i k j)
      ∧ ¬ (degenerateFrame.Γ 0 2 2
          = CFT.Cartan.alpha degenerateFrame (fun _ => 0)
            * ((0 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 * 0)) := by
  refine ⟨?_, codazzi_distinctness_essential.1,
    codazzi_distinctness_essential.2.2.2.2⟩
  intro R _ _ F lam H
  obtain ⟨hriem, hboch⟩ := codazzi_structure_compatibility H
  refine ⟨hriem, hboch, fun F₂ H₂ hα hβ hγ hη => ?_⟩
  obtain ⟨d00, -, -, -, d11, -, -, -, d22, -, -, g012, -, -, g022, -, g121, -⟩ :=
    codazzi_determination H H₂ hα hβ hγ hη
  exact ⟨d00, d11, d22, g022, by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g122⟩ :=
      codazzi_determination H H₂ hα hβ hγ hη
    exact g122, g121, g012⟩

end Codazzi

/-! ### 電荷と磁荷の区別 -/

/-- 球対称な電荷 Q(r) = 4πr²E_r。 -/
noncomputable def electricCharge (E : ℝ → ℝ) (r : ℝ) : ℝ := 4 * π * (r ^ 2 * E r)

/-- 電荷の増分は源の積分で決まる（Gauss の法則の積分形）。 -/
theorem electric_charge_gauss (E ρ : ℝ → ℝ) (a b : ℝ)
    (hE : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun r => r ^ 2 * E r) (r ^ 2 * ρ r) r)
    (hρ : IntervalIntegrable (fun r => r ^ 2 * ρ r) MeasureTheory.volume a b) :
    electricCharge E b - electricCharge E a
      = 4 * π * ∫ r in a..b, r ^ 2 * ρ r :=
  CFT.Classical.gauss_integral E ρ a b hE hρ

/-- 電荷は量子化されない：任意の実数の増分が、定数密度の源で実現できる。 -/
theorem electric_charge_arbitrary (Q₀ : ℝ) :
    ∃ E ρ : ℝ → ℝ,
      (∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun r => r ^ 2 * E r) (r ^ 2 * ρ r) r)
        ∧ IntervalIntegrable (fun r => r ^ 2 * ρ r) MeasureTheory.volume 1 2
        ∧ electricCharge E 2 - electricCharge E 1 = Q₀ := by
  set c : ℝ := 3 * Q₀ / (28 * π) with hc
  refine ⟨fun r => c * r / 3, fun _ => c, ?_, ?_, ?_⟩
  · intro r _
    have h : HasDerivAt (fun r : ℝ => (c / 3) * r ^ 3) (c * r ^ 2) r := by
      have h3 := (hasDerivAt_pow 3 r).const_mul (c / 3)
      convert h3 using 1 <;> ring
    have heq : (fun r : ℝ => r ^ 2 * (c * r / 3)) = (fun r : ℝ => (c / 3) * r ^ 3) := by
      funext s; ring
    rw [heq]
    convert h using 1; ring
  · exact ((continuous_pow 2).mul continuous_const).intervalIntegrable 1 2
  · have hπ : π ≠ 0 := Real.pi_ne_zero
    simp only [electricCharge]
    rw [hc]
    field_simp <;> ring

/-- 磁場はポテンシャルから作られる限り、方程式によらず ∇·B = 0 をみたす。 -/
theorem magnetic_div_zero {S : Type*} [Field S] [CharZero S]
    (D : Fin 4 → Derivation ℤ S S) (A : Fin 4 → S)
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) :
    D 1 (CFT.Classical.B1 D A) + D 2 (CFT.Classical.B2 D A)
      + D 3 (CFT.Classical.B3 D A) = 0 :=
  CFT.Classical.bianchi_div D A hc

/-- 磁荷の量子化：遷移関数の一価性と整数性は同値であり、磁束はその整数に等しい。 -/
theorem magnetic_charge_quantized (N : ℝ) :
    (Complex.exp (Complex.I * N * (2 * π)) = 1 ↔ ∃ n : ℤ, N = n)
      ∧ (1 / (2 * π)) * ((2 * π) * ∫ θ in (0 : ℝ)..π, N / 2 * sin θ) = N :=
  ⟨CFT.Bundle.dirac_quantization N, CFT.Bundle.chern_number N⟩

/-- 反例：一価性を外せば磁束の式だけでは量子化は従わない。
N = 1/2 では磁束は 1/2 だが遷移関数は一価でない。 -/
theorem magnetic_flux_not_quantized_without_single_valued :
    (1 / (2 * π)) * ((2 * π) * ∫ θ in (0 : ℝ)..π, (1 / 2 : ℝ) / 2 * sin θ) = 1 / 2
      ∧ (¬ ∃ n : ℤ, (1 / 2 : ℝ) = n)
      ∧ Complex.exp (Complex.I * (1 / 2 : ℝ) * (2 * π)) ≠ 1 := by
  refine ⟨CFT.Bundle.chern_number (1 / 2), ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have h : 2 * n = 1 := by
      have h2 : (2 : ℝ) * n = 1 := by rw [← hn]; norm_num
      exact_mod_cast h2
    omega
  · intro hexp
    obtain ⟨n, hn⟩ := (CFT.Bundle.dirac_quantization (1 / 2)).mp hexp
    have h : 2 * n = 1 := by
      have h2 : (2 : ℝ) * n = 1 := by rw [← hn]; norm_num
      exact_mod_cast h2
    omega

/-- 組立て：電荷は源で決まる任意の実数、磁荷は一価性のもとで整数に量子化され、
一価性を外した磁束は量子化されない。 -/
theorem ix5_headline_assembly :
    (∀ Q₀ : ℝ, ∃ E ρ : ℝ → ℝ,
        (∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun r => r ^ 2 * E r) (r ^ 2 * ρ r) r)
          ∧ electricCharge E 2 - electricCharge E 1 = Q₀)
      ∧ (∀ N : ℝ, Complex.exp (Complex.I * N * (2 * π)) = 1 → ∃ n : ℤ, N = n)
      ∧ (1 / (2 * π)) * ((2 * π) * ∫ θ in (0 : ℝ)..π, (1 / 2 : ℝ) / 2 * sin θ) = 1 / 2
      ∧ ¬ ∃ n : ℤ, (1 / 2 : ℝ) = n := by
  refine ⟨fun Q₀ => ?_, fun N hN => (magnetic_charge_quantized N).1.mp hN,
    magnetic_flux_not_quantized_without_single_valued.1,
    magnetic_flux_not_quantized_without_single_valued.2.1⟩
  obtain ⟨E, ρ, hE, -, hQ⟩ := electric_charge_arbitrary Q₀
  exact ⟨E, ρ, hE, hQ⟩

/-! ### 接合での跳びの診断 -/

/-- 帽子の半径の形 r(s) = ℓ sin(s/ℓ) は接合で r = ℓ、r′ = 0 となり、
首の定数形と C¹ でつながる。 -/
theorem cap_neck_c1_match (l : ℝ) (hl : l ≠ 0) :
    l * sin (π * l / 2 / l) = l
      ∧ HasDerivAt (fun s => l * sin (s / l)) 0 (π * l / 2)
      ∧ HasDerivAt (fun _ : ℝ => l) 0 (π * l / 2) := by
  have harg : π * l / 2 / l = π / 2 := by field_simp <;> ring
  refine ⟨by rw [harg, sin_pi_div_two, mul_one], ?_, hasDerivAt_const _ _⟩
  have h : HasDerivAt (fun s : ℝ => l * sin (s / l)) (cos (π * l / 2 / l)) (π * l / 2) := by
    have h1 := ((hasDerivAt_id (π * l / 2)).div_const l).sin.const_mul l
    convert h1 using 1 <;> field_simp <;> ring
  rw [harg, cos_pi_div_two] at h
  exact h

/-- 反例：W = r′ を外せば、接合の点で中間の r″ = −1/(2ℓ) が拘束の式から
実現でき、滑らかな半径の形も存在する。二値性は W = r′ に固有である。 -/
theorem junction_intermediate_rpp_of_general_W (l : ℝ) (hl : 0 < l) :
    ∃ y Wp : ℝ, y = -1 / (2 * l) ∧ -1 / l < y ∧ y < 0
      ∧ (0 ^ 2 - 0 ^ 4 / 2 - l ^ 2 * Wp ^ 2) / l = y
      ∧ (∀ s : ℝ, HasDerivAt (fun s => l - s ^ 2 / (4 * l)) (-s / (2 * l)) s)
      ∧ HasDerivAt (fun s : ℝ => -s / (2 * l)) y 0 := by
  have hl0 : l ≠ 0 := hl.ne'
  have hy : -1 / (2 * l) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  obtain ⟨Wp, hWp⟩ := CFT.RR.rr_general_W_any l (-1 / (2 * l)) hl hy
  have hlt : (1 : ℝ) / (2 * l) < 1 / l :=
    one_div_lt_one_div_of_lt hl (by linarith)
  refine ⟨-1 / (2 * l), Wp, rfl, by
    have e1 : (-1 : ℝ) / l = -(1 / l) := by ring
    have e2 : (-1 : ℝ) / (2 * l) = -(1 / (2 * l)) := by ring
    rw [e1, e2]; linarith, lt_of_le_of_ne hy
    (div_ne_zero (by norm_num) (by positivity)), hWp, ?_, ?_⟩
  · intro s
    have h := ((hasDerivAt_pow 2 s).div_const (4 * l)).const_sub l
    convert h using 1 <;> field_simp <;> ring
  · exact (hasDerivAt_id (0 : ℝ)).neg.div_const (2 * l)

/-- 組立て：形は C¹ でつながるが曲率・密度・圧力は跳び、拘束は r″ の
二次式で接合では二つの値だけを許すため厳密解どうしは C² にならず、
W = r′ を外せば中間の r″ が実現できる。 -/
theorem x14_headline_assembly (l g : ℝ) (hl : 0 < l) (hg : g ≠ 0) :
    (l * sin (π * l / 2 / l) = l
        ∧ HasDerivAt (fun s => l * sin (s / l)) 0 (π * l / 2))
      ∧ CFT.RootJunction.R3 l 0 (-1 / l) = 6 / l ^ 2
      ∧ CFT.RootJunction.R3 l 0 0 = 2 / l ^ 2
      ∧ CFT.RootJunction.R3 l 0 (-1 / l) - CFT.RootJunction.R3 l 0 0 = 4 / l ^ 2
      ∧ CFT.EYM.rho g (cos (π / 2)) (-(sin (π / 2)) / l) (l * sin (π / 2))
          = 3 * CFT.EYM.rho g 0 0 l
      ∧ CFT.EYM.pr g (cos (π / 2)) (-(sin (π / 2)) / l) (l * sin (π / 2))
          = - CFT.EYM.pr g 0 0 l
      ∧ (∀ K r0 r1 r2 : ℝ, r0 ≠ 0 → (CFT.EYM.hamC K r0 r1 r2 ↔
          K * r2 ^ 2 + 2 * r0 * r2
            + (K * (1 - r1 ^ 2) ^ 2 / (2 * r0 ^ 2) - (1 - r1 ^ 2)) = 0))
      ∧ (∀ r2 : ℝ, CFT.EYM.hamC (2 * l ^ 2) l 0 r2 ↔ r2 = 0 ∨ r2 = -1 / l)
      ∧ (0 : ℝ) ≠ -1 / l
      ∧ (∀ s0 : ℝ, ∀ r r2 : ℝ → ℝ, ContinuousAt r s0 → r s0 = l →
          ContinuousAt r2 s0 → (∀ s < s0, r2 s = -(r s / l ^ 2)) →
          (∀ s > s0, r2 s = 0) → False)
      ∧ ∃ y Wp : ℝ, y = -1 / (2 * l) ∧ -1 / l < y ∧ y < 0
          ∧ (0 ^ 2 - 0 ^ 4 / 2 - l ^ 2 * Wp ^ 2) / l = y := by
  have hl0 : l ≠ 0 := hl.ne'
  obtain ⟨hcap, hcap', -⟩ := cap_neck_c1_match l hl0
  obtain ⟨hc1, hc2⟩ := CFT.RootJunction.curvature_jump l hl0
  obtain ⟨hs1, hs2, hs3, hs4⟩ := CFT.RootJunction.stress_jump g l hg hl0
  obtain ⟨y, Wp, hy, hy1, hy2, hWp, -, -⟩ := junction_intermediate_rpp_of_general_W l hl
  refine ⟨⟨hcap, hcap'⟩, hc1, hc2, by rw [hc1, hc2]; field_simp <;> ring, ?_, ?_,
    fun K r0 r1 r2 hr => CFT.RootJunction.hamC_quadratic K r0 r1 r2 hr,
    fun r2 => CFT.RootJunction.junction_two_values l r2 hl0,
    by
      have h1 : (1 : ℝ) / l ≠ 0 := div_ne_zero one_ne_zero hl0
      intro hcon
      apply h1
      linarith, fun s0 r r2 hr h0 hc hleft hright =>
      CFT.RootJunction.no_C2_junction l s0 hl0 r r2 hr h0 hc hleft hright,
    y, Wp, hy, hy1, hy2, hWp⟩
  · rw [hs1, hs3]; field_simp <;> ring
  · rw [hs2, hs4]; ring

end CFT.StrongClaimRange
