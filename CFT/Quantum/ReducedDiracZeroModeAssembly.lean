/-
  球対称な Dirac 場の 2 次元への縮約の形と、単極子の還元された
  一階方程式のゼロモード分類。

  縮約の形は定義として置く。球対称な部分の量 `W` と半径 `r` に
  対し、2 次元 Dirac 場の質量を `m = W / r` とし、次数付き
  Dirac 作用素を `[[0, -∂ + m], [∂ + m, 0]]` とする。帽子では
  `W = cos χ`、`r = sin χ` と置くことで `m = cot χ` になり、
  相方 `(-∂ + m)` の二乗の側のポテンシャル `m² + m'` は `-1`
  になる。すなわち相方は自由な作用素 `-∂² - 1` であり、
  `ψ = sin χ` は `(-∂ + cot χ)ψ = 0` を満たし、区間 `(0, π)`
  上の解はその定数倍に限る。波数 `k` のモード `sin (kχ)` は
  相方の固有値 `k² - 1` をもち、両端での Dirichlet 条件は
  `k` が整数であることを強制する。首では `W = 0` と置くことで
  質量が消え、ゼロモードは定数に限る。

  単極子については、還元された一階方程式の係数
  `V = (m + q cos θ) / sin θ` に対し、二つの分岐は
  `(-∂ + V)u = 0` と `(∂ + V)v = 0` である。各分岐の解は
  区間 `(0, π)` 上で厳密解 `tan (θ/2)^m sin θ^q`（他方の分岐
  では指数の符号を変えたもの）の定数倍に限る。両端で `L²` に
  なる条件は `|m| < q + 1/2` であり、整数・半整数の電荷では
  許されるラベルが `2|q|` 個ある。電荷の符号により、`L²` な
  分岐は一方だけに限る。

  ここでは、球対称な 4 次元 Dirac 場からこの 2 次元の形への
  縮約の導出と規格化、赤道と接合の球面の同定、球面上の Dirac
  作用素の二乗と還元された二階作用素の同定、磁気量子数の
  量子化、分岐とカイラリティの同定は扱わない。これらは
  `W`、`r` の形やラベルの列挙として型に明示する。
-/
import CFT.Foundations.DiracOperatorOneDim
import CFT.Quantum.CapDiracPartnerAssembly
import CFT.Quantum.QuantumStressJTZeroModeClassification
import Mathlib.Tactic

open Real Set MeasureTheory

namespace CFT.ReducedDiracZeroMode

/-! ### 縮約の形の定義 -/

/-- 球対称な部分の量 `W` と半径 `r` に対する 2 次元 Dirac 場の
    質量 `m = W / r`。 -/
noncomputable def sphericalMass (W r : ℝ → ℝ) : ℝ → ℝ :=
  fun χ => W χ / r χ

/-- 質量 `m = W / r` をもつ 2 次元 Dirac 場の次数付き作用素
    `[[0, -∂ + m], [∂ + m, 0]]`。 -/
noncomputable def reducedDirac (W r : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ) :=
  CFT.DiracOneDim.gradedDirac (sphericalMass W r)

/-- 帽子の質量。`W = cos χ`、`r = sin χ` と置いた
    `m = cos χ / sin χ = cot χ` である。 -/
noncomputable def capMass : ℝ → ℝ :=
  sphericalMass cos sin

theorem sphericalMass_apply (W r : ℝ → ℝ) (χ : ℝ) :
    sphericalMass W r χ = W χ / r χ :=
  rfl

theorem capMass_apply (χ : ℝ) :
    capMass χ = cos χ / sin χ :=
  rfl

/-- 種類：組立て定理（縮約した作用素の二乗の因数分解）。
    強さ：質量 `m = W / r` と置いた上での関数としての恒等式。
    縮約の導出と規格化の同定は型に含めない。
    仮定：成分 `u`、`v` の微分が `u₁`、`v₁`、その微分が
    `u₂`、`v₂`、質量の微分が `m₁` であること。
    結論：二乗は対角形で、偶成分は `-u₂ + (m² - m₁)u`、
    奇成分は `-v₂ + (m² + m₁)v` である。 -/
theorem reducedDirac_sq {W r u v u₁ v₁ u₂ v₂ m₁ : ℝ → ℝ}
    (hu : ∀ χ, HasDerivAt u (u₁ χ) χ)
    (hu₁ : ∀ χ, HasDerivAt u₁ (u₂ χ) χ)
    (hv : ∀ χ, HasDerivAt v (v₁ χ) χ)
    (hv₁ : ∀ χ, HasDerivAt v₁ (v₂ χ) χ)
    (hm : ∀ χ, HasDerivAt (sphericalMass W r) (m₁ χ) χ) :
    reducedDirac W r (reducedDirac W r (u, v))
      = (fun χ => -u₂ χ + (sphericalMass W r χ ^ 2 - m₁ χ) * u χ,
         fun χ => -v₂ χ + (sphericalMass W r χ ^ 2 + m₁ χ) * v χ) := by
  show CFT.DiracOneDim.gradedDirac (sphericalMass W r)
        (CFT.DiracOneDim.gradedDirac (sphericalMass W r) (u, v)) = _
  rw [CFT.DiracOneDim.gradedDirac_sq]
  show (CFT.DiracOneDim.diracMinus (sphericalMass W r)
          (CFT.DiracOneDim.diracPlus (sphericalMass W r) u),
        CFT.DiracOneDim.diracPlus (sphericalMass W r)
          (CFT.DiracOneDim.diracMinus (sphericalMass W r) v)) = _
  rw [CFT.DiracOneDim.diracMinus_diracPlus hu hu₁ hm,
    CFT.DiracOneDim.diracPlus_diracMinus hv hv₁ hm]

/-- 種類：組立て定理（グレーディングとの反交換とゼロモードの
    成分への分解）。
    強さ：質量 `m = W / r` と置いた上での主張。
    仮定：なし。
    結論：グレーディング `Γ` は縮約した作用素と反交換し、
    ゼロモードであることは偶成分が `∂ + m` の核に、奇成分が
    `-∂ + m` の核に属することと同値である。 -/
theorem reducedDirac_grading (W r : ℝ → ℝ)
    (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    CFT.DiracOneDim.grading (reducedDirac W r p)
        = (fun χ => -(reducedDirac W r
              (CFT.DiracOneDim.grading p)).1 χ,
           fun χ => -(reducedDirac W r
              (CFT.DiracOneDim.grading p)).2 χ)
      ∧ (reducedDirac W r p = 0
          ↔ CFT.DiracOneDim.diracPlus (sphericalMass W r) p.1 = 0
            ∧ CFT.DiracOneDim.diracMinus (sphericalMass W r) p.2 = 0) :=
  ⟨CFT.DiracOneDim.grading_anticommutes_gradedDirac _ p,
   CFT.DiracOneDim.gradedDirac_eq_zero_iff _ p⟩

/-- 種類：組立て定理（連続な質量でのゼロモードの分類）。
    強さ：質量が連続である範囲での分類。帽子の `cot χ` のよう
    に端点で発散する質量には、区間上の分類を別に用いる。
    仮定：質量 `m = W / r` が連続で、成分の微分が与えられる
    こと。
    結論：`∂ + m` の核と `-∂ + m` の核はそれぞれ定数 `c` で
    一意にパラメータ付けされる。 -/
theorem reduced_ker_classification_of_continuous {W r u v u₁ v₁ : ℝ → ℝ}
    (hm : Continuous (sphericalMass W r))
    (hu : ∀ χ, HasDerivAt u (u₁ χ) χ)
    (hv : ∀ χ, HasDerivAt v (v₁ χ) χ)
    (hu0 : CFT.DiracOneDim.diracPlus (sphericalMass W r) u = 0)
    (hv0 : CFT.DiracOneDim.diracMinus (sphericalMass W r) v = 0)
    (a : ℝ) :
    (∃! c : ℝ, u = CFT.DiracOneDim.zeroModePlus (sphericalMass W r) a c)
      ∧ ∃! c : ℝ, v = CFT.DiracOneDim.zeroModeMinus (sphericalMass W r) a c :=
  ⟨CFT.DiracOneDim.existsUnique_eq_zeroModePlus hm hu hu0 a,
   CFT.DiracOneDim.existsUnique_eq_zeroModeMinus hm hv hv0 a⟩

/-! ### 区間上の一階方程式の解の分類 -/

/-- 種類：補題（区間上の一階方程式の解は厳密解の定数倍）。
    強さ：開区間 `(a, b)` 上の微分方程式としての分類。
    仮定：`a < b`、`u₀` が区間上で消えず、`u` と `u₀` が
    ともに `u' = V u` を満たすこと。
    結論：`u = c u₀` となる定数 `c` が区間上でただ一つ存在
    する。積分因子による一意性の区間上の形である。 -/
theorem existsUnique_eq_const_mul_of_hasDerivAt_eq_mul
    {u u₀ V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu₀ne : ∀ θ ∈ Ioo a b, u₀ θ ≠ 0)
    (hu : ∀ θ ∈ Ioo a b, HasDerivAt u (V θ * u θ) θ)
    (hu₀ : ∀ θ ∈ Ioo a b, HasDerivAt u₀ (V θ * u₀ θ) θ) :
    ∃! c : ℝ, ∀ θ ∈ Ioo a b, u θ = c * u₀ θ := by
  have hg : ∀ θ ∈ Ioo a b, HasDerivAt (fun t => u t / u₀ t) 0 θ := by
    intro θ hθ
    have h := (hu θ hθ).div (hu₀ θ hθ) (hu₀ne θ hθ)
    refine h.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ, θ ∈ Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
  refine ⟨u θ₀ / u₀ θ₀, fun θ hθ => ?_, fun c hc => ?_⟩
  · have hconst := (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (f := fun t => u t / u₀ t)
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have h := (hg x hx).hasFDerivAt.hasFDerivWithinAt (s := Set.Ioo a b)
        rw [h.fderivWithin (uniqueDiffOn_Ioo a b x hx)]
        ext y
        simp)
      hθ hθ₀
    have hne := hu₀ne θ hθ
    simp only [] at hconst
    rw [← hconst]
    field_simp
  · have h := hc θ₀ hθ₀
    have hne := hu₀ne θ₀ hθ₀
    field_simp
    linarith [h]

/-! ### 帽子：相方の自由性、ゼロモード、塔、境界量子化 -/

/-- 種類：組立て定理（帽子の相方のポテンシャル）。
    強さ：`W = cos χ`、`r = sin χ` と置いた上での点ごとの
    主張。縮約と規格化の同定は型に含めない。
    仮定：`sin χ ≠ 0`。
    結論：`m² + m' = -1` であり、`m² - m' = 2 cot²χ + 1`
    である。 -/
theorem cap_partner_potentials {χ : ℝ} (hs : sin χ ≠ 0) :
    CFT.DiracOneDim.partnerPotentialMinus capMass χ = -1
      ∧ CFT.DiracOneDim.partnerPotentialPlus capMass χ
        = 2 * (cos χ / sin χ) ^ 2 + 1 := by
  have hderiv : deriv capMass χ = -(1 / sin χ ^ 2) :=
    (CFT.CapDiracPartner.cot_deriv hs).deriv
  have hsc := sin_sq_add_cos_sq χ
  have h1 : (cos χ / sin χ) ^ 2 + 1 = 1 / sin χ ^ 2 := by
    field_simp
  constructor
  · simp only [CFT.DiracOneDim.partnerPotentialMinus, capMass_apply, hderiv]
    linarith [h1]
  · simp only [CFT.DiracOneDim.partnerPotentialPlus, capMass_apply, hderiv]
    linarith [h1]

/-- 種類：組立て定理（帽子の相方は自由な作用素である）。
    強さ：`m = cot χ` と置いた上での点ごとの主張。
    仮定：`sin χ ≠ 0`、`ψ` の微分が `ψ₁`、`ψ₁` の微分が
    点 `χ` で `ψ₂` であること。
    結論：`(∂ + m)(-∂ + m)ψ` の点 `χ` での値は
    `-ψ₂ - ψ χ`、すなわち自由な作用素 `-∂² - 1` の値である。 -/
theorem cap_diracPlus_diracMinus_free {ψ ψ₁ : ℝ → ℝ} {ψ₂ χ : ℝ}
    (hs : sin χ ≠ 0)
    (hψ : ∀ t, HasDerivAt ψ (ψ₁ t) t)
    (hψ₁ : HasDerivAt ψ₁ ψ₂ χ) :
    CFT.DiracOneDim.diracPlus capMass
        (CFT.DiracOneDim.diracMinus capMass ψ) χ
      = -ψ₂ - ψ χ := by
  have h := CFT.DiracOneDim.diracPlus_diracMinus_apply hψ hψ₁
    (CFT.CapDiracPartner.cot_deriv hs)
  show CFT.DiracOneDim.diracPlus (fun t => cos t / sin t)
        (CFT.DiracOneDim.diracMinus (fun t => cos t / sin t) ψ) χ
      = -ψ₂ - ψ χ
  rw [h]
  have hpot : (cos χ / sin χ) ^ 2 + (-(1 / sin χ ^ 2)) = -1 := by
    have hsc := sin_sq_add_cos_sq χ
    have h1 : (cos χ / sin χ) ^ 2 + 1 = 1 / sin χ ^ 2 := by
      field_simp
    linarith [h1]
  rw [hpot]
  ring

/-- 種類：組立て定理（帽子のゼロモードとその一意性、質量の
    符号変化と山）。
    強さ：`m = cot χ` と置いた上での主張。赤道が接合の球面で
    あることの同定は型に含めない。
    仮定：なし（区間 `(0, π)` 上で述べる）。
    結論：`ψ = sin χ` は `(-∂ + cot χ)ψ = 0` を満たし、
    区間上の解はその定数倍に限る。質量は赤道 `χ = π/2` の
    両側で符号を変え、ゼロモードは赤道で最大値 `1` を取る。 -/
theorem cap_zero_mode_classification :
    (∀ χ : ℝ, 0 < χ → χ < π →
        CFT.DiracOneDim.diracMinus capMass sin χ = 0)
      ∧ (∀ u : ℝ → ℝ,
          (∀ χ ∈ Ioo 0 π, HasDerivAt u (capMass χ * u χ) χ) →
          ∃! c : ℝ, ∀ χ ∈ Ioo 0 π, u χ = c * sin χ)
      ∧ (∀ χ : ℝ, 0 < χ → χ < π / 2 → 0 < capMass χ)
      ∧ (∀ χ : ℝ, π / 2 < χ → χ < π → capMass χ < 0)
      ∧ capMass (π / 2) = 0
      ∧ (∀ χ : ℝ, 0 < χ → χ < π → 0 < sin χ ∧ sin χ ≤ 1)
      ∧ sin (π / 2) = 1 := by
  obtain ⟨hpos, hneg, hzero, hpeak, hmax⟩ :=
    CFT.CapDiracPartner.mass_sign_change_and_peak
  refine ⟨fun χ h0 hπ => ?_, fun u hu => ?_,
    fun χ h0 hπ => hpos χ h0 hπ, fun χ h0 hπ => hneg χ h0 hπ,
    hzero, hpeak, hmax⟩
  · have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    simp only [CFT.DiracOneDim.diracMinus, capMass_apply,
      (Real.hasDerivAt_sin χ).deriv]
    rw [div_mul_cancel₀ _ hs]
    ring
  · refine existsUnique_eq_const_mul_of_hasDerivAt_eq_mul
      Real.pi_pos (fun θ hθ => (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
      hu (fun θ hθ => ?_)
    have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    refine (Real.hasDerivAt_sin θ).congr_deriv ?_
    rw [capMass_apply, div_mul_cancel₀ _ hs]

theorem hasDerivAt_sin_mul (k χ : ℝ) :
    HasDerivAt (fun t => sin (k * t)) (k * cos (k * χ)) χ := by
  have h := (Real.hasDerivAt_sin (k * χ)).comp χ
    ((hasDerivAt_id χ).const_mul k)
  refine h.congr_deriv ?_
  simp only [mul_one]
  ring

theorem hasDerivAt_mul_cos_mul (k χ : ℝ) :
    HasDerivAt (fun t => k * cos (k * t)) (-(k ^ 2) * sin (k * χ)) χ := by
  have h := ((Real.hasDerivAt_cos (k * χ)).comp χ
    ((hasDerivAt_id χ).const_mul k)).const_mul k
  refine h.congr_deriv ?_
  simp only [mul_one]
  ring

/-- 種類：組立て定理（帽子の塔のモード）。
    強さ：`m = cot χ` と置いた上での点ごとの主張。境界条件
    による量子化は次の定理で述べる。
    仮定：`sin χ ≠ 0`。
    結論：モード `sin (kχ)` は相方の固有値 `k² - 1` をもつ。
    `k = 1` では固有値 `0` でゼロモード `sin χ`、`k = 2` では
    固有値 `3` であり、`E² = 3` なら `E = √3` または
    `E = -√3` である。 -/
theorem cap_tower_mode (k χ : ℝ) (hs : sin χ ≠ 0) :
    CFT.DiracOneDim.diracPlus capMass
        (CFT.DiracOneDim.diracMinus capMass (fun t => sin (k * t))) χ
      = (k ^ 2 - 1) * sin (k * χ) := by
  rw [cap_diracPlus_diracMinus_free hs
    (fun t => hasDerivAt_sin_mul k t) (hasDerivAt_mul_cos_mul k χ)]
  ring

/-- 種類：組立て定理（境界条件による波数の量子化）。
    強さ：自由な相方のモードの形 `A sin (kχ) + B cos (kχ)` を
    置いた上での主張。この形が一般解であることの分類と
    スペクトルの完全性は型に含めない。
    仮定：両端 `χ = 0`、`χ = π` で消え、`A ≠ 0` であること。
    結論：`B = 0` であり、波数 `k` は整数である。逆に整数
    `n` のモード `sin (nχ)` は両端で消え、相方の固有値は
    `n² - 1` である。 -/
theorem cap_boundary_quantization :
    (∀ k A B : ℝ,
        A * sin (k * 0) + B * cos (k * 0) = 0 →
        A * sin (k * π) + B * cos (k * π) = 0 →
        A ≠ 0 →
        B = 0 ∧ ∃ n : ℤ, k = n)
      ∧ ∀ n : ℕ, sin ((n : ℝ) * 0) = 0 ∧ sin ((n : ℝ) * π) = 0
          ∧ ∀ χ : ℝ, sin χ ≠ 0 →
              CFT.DiracOneDim.diracPlus capMass
                  (CFT.DiracOneDim.diracMinus capMass
                    (fun t => sin ((n : ℝ) * t))) χ
                = ((n : ℝ) ^ 2 - 1) * sin ((n : ℝ) * χ) := by
  refine ⟨fun k A B h0 hπ hA => ?_, fun n => ?_⟩
  · simp at h0
    refine ⟨h0, ?_⟩
    rw [h0] at hπ
    simp only [zero_mul, add_zero] at hπ
    have hsin : sin (k * π) = 0 := by
      rcases mul_eq_zero.mp hπ with h | h
      · exact absurd h hA
      · exact h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨n, ?_⟩
    have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
    have : k * π = (n : ℝ) * π := by rw [← hn]
    exact mul_right_cancel₀ hpi this
  · refine ⟨by simp, ?_, fun χ hs => cap_tower_mode (n : ℝ) χ hs⟩
    have h := Real.sin_nat_mul_pi n
    simpa using h

/-! ### 首：質量ゼロと定数ゼロモード -/

/-- 種類：組立て定理（首の質量とゼロモードの分類）。
    強さ：`W = 0` と置いた上での主張。首で `W = 0` である
    ことの同定は型に含めない。
    仮定：成分の微分が与えられること。
    結論：質量は恒等的に `0` であり、`-∂` の核と `∂` の核は
    ともに定数関数に限る。 -/
theorem neck_mass_zero_and_classification {r u v u₁ v₁ : ℝ → ℝ}
    (hu : ∀ χ, HasDerivAt u (u₁ χ) χ)
    (hv : ∀ χ, HasDerivAt v (v₁ χ) χ)
    (hu0 : CFT.DiracOneDim.diracMinus (sphericalMass 0 r) u = 0)
    (hv0 : CFT.DiracOneDim.diracPlus (sphericalMass 0 r) v = 0) :
    sphericalMass 0 r = 0
      ∧ (∃! c : ℝ, u = fun _ => c)
      ∧ ∃! c : ℝ, v = fun _ => c := by
  have hmass : sphericalMass (0 : ℝ → ℝ) r = 0 := by
    funext χ
    simp [sphericalMass]
  have hcont : Continuous (sphericalMass (0 : ℝ → ℝ) r) := by
    rw [hmass]
    exact continuous_const
  obtain ⟨hplus, hminus⟩ := reduced_ker_classification_of_continuous
    hcont hv hu hv0 hu0 0
  refine ⟨hmass, ?_, ?_⟩
  · obtain ⟨c, hc, huniq⟩ := hminus
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · rw [hc]
      funext χ
      simp [CFT.DiracOneDim.zeroModeMinus,
        CFT.DiracOneDim.superpotentialPrimitive, hmass]
    · rw [hc']
      funext χ
      simp [CFT.DiracOneDim.zeroModeMinus,
        CFT.DiracOneDim.superpotentialPrimitive, hmass]
  · obtain ⟨c, hc, huniq⟩ := hplus
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · rw [hc]
      funext χ
      simp [CFT.DiracOneDim.zeroModePlus,
        CFT.DiracOneDim.superpotentialPrimitive, hmass]
    · rw [hc']
      funext χ
      simp [CFT.DiracOneDim.zeroModePlus,
        CFT.DiracOneDim.superpotentialPrimitive, hmass]

/-! ### 単極子：分岐の分類、数え上げ、カイラリティ -/

/-- 単極子の厳密解の両端での `L²` 条件。 -/
def monopoleL2 (m q : ℝ) : Prop :=
  IntegrableOn (fun θ => (CFT.DiracEigenId.monopoleU m q θ) ^ 2)
      (Ioo 0 (π / 2))
    ∧ IntegrableOn (fun φ => (CFT.DiracEigenId.monopoleU m q (π - φ)) ^ 2)
      (Ioo 0 (π / 2))

theorem monopoleL2_iff (m q : ℝ) :
    monopoleL2 m q ↔ |m| < q + 1 / 2 :=
  CFT.ZeroModeL2.zero_mode_L2 m q

theorem monopoleU_pos {m q θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    0 < CFT.DiracEigenId.monopoleU m q θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have ht : 0 < tan (θ / 2) := by
    rw [tan_eq_sin_div_cos]
    exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  unfold CFT.DiracEigenId.monopoleU
  exact mul_pos (Real.rpow_pos_of_pos ht m) (Real.rpow_pos_of_pos hs q)

/-- 種類：組立て定理（還元された一階方程式のゼロモード分類）。
    強さ：区間 `(0, π)` 上の微分方程式としての分類。球面上の
    Dirac 作用素との同定、磁気量子数の量子化は型に含めない。
    仮定：なし（解の形を結論に含める）。
    結論：`u' = V u` の解は厳密解 `tan (θ/2)^m sin θ^q` の
    定数倍に限り、`v' = -V v` の解は指数の符号を変えた厳密解
    の定数倍に限る。微分が関数で与えられれば、これは
    `(-∂ + V)u = 0`、` (∂ + V)v = 0` の形でも同じである。 -/
theorem monopole_branch_classification (m q : ℝ) :
    (∀ u : ℝ → ℝ,
        (∀ θ ∈ Ioo 0 π,
          HasDerivAt u (CFT.DiracEigenId.monopoleV m q θ * u θ) θ) →
        ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
          u θ = c * CFT.DiracEigenId.monopoleU m q θ)
      ∧ (∀ v : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt v (-(CFT.DiracEigenId.monopoleV m q θ) * v θ) θ) →
          ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
            v θ = c * CFT.DiracEigenId.monopoleU (-m) (-q) θ)
      ∧ (∀ u u₁ : ℝ → ℝ,
          (∀ θ, HasDerivAt u (u₁ θ) θ) →
          ((∀ θ ∈ Ioo 0 π,
              CFT.DiracOneDim.diracMinus
                (CFT.DiracEigenId.monopoleV m q) u θ = 0)
            ↔ ∀ θ ∈ Ioo 0 π,
              HasDerivAt u (CFT.DiracEigenId.monopoleV m q θ * u θ) θ))
      ∧ ∀ v v₁ : ℝ → ℝ,
          (∀ θ, HasDerivAt v (v₁ θ) θ) →
          ((∀ θ ∈ Ioo 0 π,
              CFT.DiracOneDim.diracPlus
                (CFT.DiracEigenId.monopoleV m q) v θ = 0)
            ↔ ∀ θ ∈ Ioo 0 π,
              HasDerivAt v (-(CFT.DiracEigenId.monopoleV m q θ) * v θ) θ) := by
  have hclass : ∀ m' q' : ℝ, ∀ u : ℝ → ℝ,
      (∀ θ ∈ Ioo 0 π,
        HasDerivAt u (CFT.DiracEigenId.monopoleV m' q' θ * u θ) θ) →
      ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
        u θ = c * CFT.DiracEigenId.monopoleU m' q' θ := by
    intro m' q' u hu
    refine existsUnique_eq_const_mul_of_hasDerivAt_eq_mul Real.pi_pos
      (fun θ hθ => (monopoleU_pos hθ.1 hθ.2).ne') hu (fun θ hθ => ?_)
    have h := CFT.AlphaCompleteD.zero_mode m' q' θ hθ.1 hθ.2
    refine h.congr_deriv ?_
    rfl
  refine ⟨hclass m q, fun v hv => ?_, fun u u₁ hu => ?_,
    fun v v₁ hv => ?_⟩
  · refine hclass (-m) (-q) v (fun θ hθ => ?_)
    refine (hv θ hθ).congr_deriv ?_
    unfold CFT.DiracEigenId.monopoleV
    ring
  · constructor
    · intro h θ hθ
      have hθ' := h θ hθ
      simp only [CFT.DiracOneDim.diracMinus, (hu θ).deriv] at hθ'
      refine (hu θ).congr_deriv ?_
      linarith [hθ']
    · intro h θ hθ
      have hderiv := (h θ hθ).deriv
      rw [(hu θ).deriv] at hderiv
      simp only [CFT.DiracOneDim.diracMinus, (hu θ).deriv]
      linarith [hderiv]
  · constructor
    · intro h θ hθ
      have hθ' := h θ hθ
      simp only [CFT.DiracOneDim.diracPlus, (hv θ).deriv] at hθ'
      refine (hv θ).congr_deriv ?_
      linarith [hθ']
    · intro h θ hθ
      have hderiv := (h θ hθ).deriv
      rw [(hv θ).deriv] at hderiv
      simp only [CFT.DiracOneDim.diracPlus, (hv θ).deriv]
      linarith [hderiv]

/-- 種類：組立て定理（カイラリティの符号と `L²` な分岐）。
    強さ：還元された一階方程式の二つの分岐の両端での `L²`
    条件に対する主張。分岐とカイラリティの同定は型に含めない。
    仮定：なし（電荷の符号の場合分けを結論に含める）。
    結論：`1/2 ≤ q` では `(-∂ + V)` の分岐だけが両端で `L²`
    になり得て、その条件は `|m| < q + 1/2` である。
    `q ≤ -1/2` では符号が入れ替わり、`(∂ + V)` の分岐だけが
    両端で `L²` になり得て、その条件は `|m| < -q + 1/2` で
    ある。 -/
theorem monopole_chirality_sign (q : ℝ) :
    (1 / 2 ≤ q →
      (∀ m : ℝ, monopoleL2 m q ↔ |m| < q + 1 / 2)
        ∧ ∀ m : ℝ, ¬ monopoleL2 (-m) (-q))
      ∧ (q ≤ -1 / 2 →
        (∀ m : ℝ, monopoleL2 (-m) (-q) ↔ |m| < -q + 1 / 2)
          ∧ ∀ m : ℝ, ¬ monopoleL2 m q) := by
  constructor
  · intro hq
    refine ⟨fun m => monopoleL2_iff m q, fun m h => ?_⟩
    have hcond := (monopoleL2_iff (-m) (-q)).mp h
    rw [abs_neg] at hcond
    have := abs_nonneg m
    linarith
  · intro hq
    refine ⟨fun m => ?_, fun m h => ?_⟩
    · rw [monopoleL2_iff, abs_neg]
    · have hcond := (monopoleL2_iff m q).mp h
      have := abs_nonneg m
      linarith

/-- 種類：組立て定理（ゼロモードの数え上げ `2|q|`、両符号・
    整数と半整数）。
    強さ：許されるラベルの列挙（整数電荷では半整数、半整数
    電荷では整数）を型の側に置く範囲での主張。磁気量子数の
    量子化、完全性、カイラリティの同定は型に含めない。
    仮定：`n : ℕ`。
    結論：`q = n` では半整数ラベルが `2n = 2|q|` 個、
    `q = -n` では他方の分岐で同じ個数、`q = n + 1/2` では
    整数ラベルが `2n + 1 = 2|q|` 個、`q = -(n + 1/2)` では
    他方の分岐で同じ個数だけ両端で `L²` になる。 -/
theorem monopole_zero_mode_count (n : ℕ) :
    ({k : ℤ | monopoleL2 ((k : ℝ) + 1 / 2) (n : ℝ)}
        = ↑(Finset.Ico (-(n : ℤ)) n)
      ∧ (Finset.Ico (-(n : ℤ)) n).card = 2 * n
      ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ)|)
      ∧ ({k : ℤ | monopoleL2 (-((k : ℝ) + 1 / 2)) (n : ℝ)}
          = ↑(Finset.Ico (-(n : ℤ)) n)
        ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |-(n : ℝ)|)
      ∧ ({k : ℤ | monopoleL2 (k : ℝ) ((n : ℝ) + 1 / 2)}
          = ↑(Finset.Icc (-(n : ℤ)) n)
        ∧ (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1
        ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ)
          = 2 * |(n : ℝ) + 1 / 2|)
      ∧ ({k : ℤ | monopoleL2 (-(k : ℝ)) ((n : ℝ) + 1 / 2)}
          = ↑(Finset.Icc (-(n : ℤ)) n)
        ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ)
          = 2 * |-((n : ℝ) + 1 / 2)|) := by
  have hhalf : ∀ k : ℤ, |(k : ℝ)| < (n : ℝ) + 1
      ↔ -(n : ℤ) ≤ k ∧ k ≤ n := by
    intro k
    rw [abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have h : (-(n : ℝ)) - 1 < k := by linarith
        have h' : (-(n : ℤ)) - 1 < k := by exact_mod_cast h
        omega
      · have h : (k : ℝ) < n + 1 := by linarith
        have h' : k < (n : ℤ) + 1 := by exact_mod_cast h
        omega
    · rintro ⟨h1, h2⟩
      have h1' : (-(n : ℝ)) ≤ k := by exact_mod_cast h1
      have h2' : (k : ℝ) ≤ n := by exact_mod_cast h2
      constructor <;> linarith
  refine ⟨⟨?_, CFT.AlphaCompleteD.count_integer_charge n, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, CFT.AlphaCompleteD.count_half_charge n, ?_⟩,
    ⟨?_, ?_⟩⟩
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    rw [monopoleL2_iff]
    exact CFT.AlphaCompleteD.admissible_half n k
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    rw [monopoleL2_iff, abs_neg]
    exact CFT.AlphaCompleteD.admissible_half n k
  · rw [CFT.AlphaCompleteD.count_integer_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Icc]
    rw [monopoleL2_iff]
    have h : (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 := by ring
    rw [h]
    exact hhalf k
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring
  · ext k
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Icc]
    rw [monopoleL2_iff, abs_neg]
    have h : (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 := by ring
    rw [h]
    exact hhalf k
  · rw [CFT.AlphaCompleteD.count_half_charge n]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)]
    ring

/-! ### 見出しの組立て -/

/-- 種類：組立て定理（帽子と首の縮約した Dirac 場）。
    強さ：帽子で `W = cos χ`、`r = sin χ`、首で `W = 0` と
    置く同定を仮定として型に明示する範囲での主張。球対称な
    4 次元 Dirac 場からの縮約の導出、規格化、赤道と接合の
    球面の同定、スペクトルの完全性は型に含めない。
    仮定：上記の同定。
    結論：帽子の質量は `cot χ` で相方は自由な作用素
    `-∂² - 1` になり、ゼロモードは `sin χ` の定数倍に限り、
    質量は赤道の両側で符号を変えてゼロモードは赤道で山を
    もつ。塔のモード `sin (kχ)` の固有値は `k² - 1` で、
    両端の Dirichlet 条件は波数の整数への量子化を強制する。
    首の質量は `0` でゼロモードは定数に限る。 -/
theorem xv21_reduced_dirac_headline (W r W' r' : ℝ → ℝ)
    (hW : W = cos) (hr : r = sin) (hW' : W' = 0) :
    sphericalMass W r = capMass
      ∧ (∀ χ : ℝ, sin χ ≠ 0 →
          CFT.DiracOneDim.partnerPotentialMinus (sphericalMass W r) χ
            = -1)
      ∧ (∀ χ : ℝ, 0 < χ → χ < π →
          CFT.DiracOneDim.diracMinus (sphericalMass W r) sin χ = 0)
      ∧ (∀ u : ℝ → ℝ,
          (∀ χ ∈ Ioo 0 π,
            HasDerivAt u (sphericalMass W r χ * u χ) χ) →
          ∃! c : ℝ, ∀ χ ∈ Ioo 0 π, u χ = c * sin χ)
      ∧ (∀ χ : ℝ, 0 < χ → χ < π / 2 → 0 < sphericalMass W r χ)
      ∧ (∀ χ : ℝ, π / 2 < χ → χ < π → sphericalMass W r χ < 0)
      ∧ sin (π / 2) = 1
      ∧ (∀ k χ : ℝ, sin χ ≠ 0 →
          CFT.DiracOneDim.diracPlus (sphericalMass W r)
              (CFT.DiracOneDim.diracMinus (sphericalMass W r)
                (fun t => sin (k * t))) χ
            = (k ^ 2 - 1) * sin (k * χ))
      ∧ (∀ k A B : ℝ,
          A * sin (k * 0) + B * cos (k * 0) = 0 →
          A * sin (k * π) + B * cos (k * π) = 0 →
          A ≠ 0 → B = 0 ∧ ∃ n : ℤ, k = n)
      ∧ sphericalMass W' r' = 0 := by
  subst hW
  subst hr
  subst hW'
  obtain ⟨hzero, hclass, hpos, hneg, -, -, hmax⟩ :=
    cap_zero_mode_classification
  refine ⟨rfl, fun χ hs => (cap_partner_potentials hs).1, hzero,
    hclass, hpos, hneg, hmax, fun k χ hs => cap_tower_mode k χ hs,
    cap_boundary_quantization.1, ?_⟩
  funext χ
  simp [sphericalMass]

/-- 種類：組立て定理（単極子のゼロモード、個数、カイラリティ）。
    強さ：還元された一階方程式と、許されるラベルの列挙を型の
    側に置く範囲での主張。球面上の Dirac 作用素の二乗との
    同定、磁気量子数の量子化、完全性、分岐とカイラリティの
    同定は型に含めない。
    仮定：`n : ℕ`、電荷 `q`。
    結論：各分岐の解は厳密解の定数倍に限り、整数・半整数の
    電荷の両符号で許されるラベルは `2|q|` 個あり、`L²` な
    分岐は電荷の符号で決まる一方だけである。 -/
theorem vii7_zero_modes_headline (n : ℕ) (q : ℝ) :
    (∀ m : ℝ, ∀ u : ℝ → ℝ,
        (∀ θ ∈ Ioo 0 π,
          HasDerivAt u (CFT.DiracEigenId.monopoleV m q θ * u θ) θ) →
        ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
          u θ = c * CFT.DiracEigenId.monopoleU m q θ)
      ∧ (∀ m : ℝ, ∀ v : ℝ → ℝ,
          (∀ θ ∈ Ioo 0 π,
            HasDerivAt v (-(CFT.DiracEigenId.monopoleV m q θ) * v θ) θ) →
          ∃! c : ℝ, ∀ θ ∈ Ioo 0 π,
            v θ = c * CFT.DiracEigenId.monopoleU (-m) (-q) θ)
      ∧ ({k : ℤ | monopoleL2 ((k : ℝ) + 1 / 2) (n : ℝ)}
            = ↑(Finset.Ico (-(n : ℤ)) n)
          ∧ ((Finset.Ico (-(n : ℤ)) n).card : ℝ) = 2 * |(n : ℝ)|)
      ∧ ({k : ℤ | monopoleL2 (k : ℝ) ((n : ℝ) + 1 / 2)}
            = ↑(Finset.Icc (-(n : ℤ)) n)
          ∧ ((Finset.Icc (-(n : ℤ)) n).card : ℝ)
            = 2 * |(n : ℝ) + 1 / 2|)
      ∧ (1 / 2 ≤ q → ∀ m : ℝ, ¬ monopoleL2 (-m) (-q))
      ∧ (q ≤ -1 / 2 → ∀ m : ℝ, ¬ monopoleL2 m q) := by
  obtain ⟨h1, h2, h3, h4⟩ := monopole_zero_mode_count n
  exact ⟨fun m => (monopole_branch_classification m q).1,
    fun m => (monopole_branch_classification m q).2.1,
    ⟨h1.1, h1.2.2⟩, ⟨h3.1, h3.2.2⟩,
    fun hq => ((monopole_chirality_sign q).1 hq).2,
    fun hq => ((monopole_chirality_sign q).2 hq).2⟩

end CFT.ReducedDiracZeroMode
