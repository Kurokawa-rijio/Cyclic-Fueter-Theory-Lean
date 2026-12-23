/-
  球対称な EYM の正準形式・量子の拘束・既知の解との照合について、
  点ごとのジェットの組立てを関数レベルの主張へつなぐ（G = 1）。

  * XV.12：質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) を関数として置き、
    その実際の微分がジェットの式に等しいことを微分可能性から導く。
    拘束 H = 0、H_x = 0 のもとでは M′ は物質の項に等しく、積分すれば
    質量の差が物質の項の積分になる。また質量の形の式から拘束を回復する
    際に係数 r′ ≠ 0、P_Λ ≠ 0 が必要なことは、係数が消える場合の
    反例で示す。正準形式の導出と拘束の代数が閉じることは主張の外。
  * XV.13：帽子の振動子 Ω_η² + Ω² − ℓ² = 0 の一般解
    Ω(η) = A cos η + B sin η について、拘束の組と A² + B² = ℓ² の
    同値を述べる。首の側では cos と sin の重ね合わせも
    ∂_σ∂_θΨ = −4c²Ψ（kκ = 4c²）をみたす。質量の変数での式は
    質量の形の式と同値であり、したがって逆向きの回復も成り立つ。
    演算子の順序、正則化、不確定性関係そのものは主張の外。
  * XV.15：W = 0 の場合の F = 1 − 2M/r + ℓ²/r² について、正の
    地平線が存在するのは 0 < M かつ ℓ² ≤ M² のときに限ることと、
    判別式が非負のときの因数分解と根の列挙を述べる。F を計量の
    関数と読む同定は主張の外。
-/
import CFT.Unification.XV12CanonicalMassAssembly
import CFT.Unification.XV15BirkhoffRNAssembly
import Mathlib.MeasureTheory.Integral.FundThmCalculus

open Real CFT.XV12CanonicalMass

namespace CFT.XV12XV13XV15Bridges

/-! ### XV.12 質量の関数の微分と係数の鋭さ -/

/-- 質量の関数 M(x) = P_Λ(x)²/(2r(x)) + (r(x)/2)(1 − r₁(x)²/Λ(x)²) の略記。
    r₁ は r′ の候補として置く関数であり、r₁ = r′ であることは
    微分の仮定として別に与える -/
noncomputable def massFunction (r r1 L PL : ℝ → ℝ) : ℝ → ℝ :=
  fun x => PL x ^ 2 / (2 * r x) + r x / 2 * (1 - r1 x ^ 2 / L x ^ 2)

/-- 種類：組立て定理（XV.12、質量の関数の実際の微分）。
    強さ：点ごとのジェットの式を、関数の微分の値として導く。
    r₁ が r の微分であること、r₂ が r₁ の微分であることなどは
    HasDerivAt の仮定として明示する。正準形式の導出は主張の外。
    仮定：r ≠ 0、Λ ≠ 0、r・r₁・Λ・P_Λ の HasDerivAt。
    結論：M は x で微分可能で、その微分の値は質量の微分の
    ジェットに等しい -/
theorem xv12_hasDerivAt_massFunction
    (r r1 r2 L L1 PL PL1 : ℝ → ℝ) (x : ℝ)
    (hr0 : r x ≠ 0) (hL0 : L x ≠ 0)
    (hr : HasDerivAt r (r1 x) x) (hr1 : HasDerivAt r1 (r2 x) x)
    (hL : HasDerivAt L (L1 x) x) (hPL : HasDerivAt PL (PL1 x) x) :
    HasDerivAt (massFunction r r1 L PL)
      (massDerivJet (r x) (r1 x) (r2 x) (L x) (L1 x) (PL x) (PL1 x)) x := by
  have hA : HasDerivAt (fun y => PL y ^ 2 / (2 * r y))
      ((2 * PL x * PL1 x * (2 * r x) - PL x ^ 2 * (2 * r1 x))
        / (2 * r x) ^ 2) x := by
    have h := (hPL.pow 2).div (hr.const_mul 2)
      (mul_ne_zero (by norm_num) hr0)
    convert h using 1
    ring
  have hB : HasDerivAt (fun y => r y / 2 * (1 - r1 y ^ 2 / L y ^ 2))
      (r1 x / 2 * (1 - r1 x ^ 2 / L x ^ 2)
        + r x / 2 * (-(2 * r1 x * r2 x * L x ^ 2
            - r1 x ^ 2 * (2 * L x * L1 x)) / (L x ^ 2) ^ 2)) x := by
    have h := (hr.div_const 2).mul
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((hr1.pow 2).div (hL.pow 2) (pow_ne_zero 2 hL0)))
    convert h using 1
    ring
  have h := hA.add hB
  convert h using 1
  unfold massDerivJet
  field_simp
  ring

/-- 種類：組立て定理（XV.12、拘束のもとでの質量の関数の微分）。
    強さ：全点で拘束 H = 0、H_x = 0 が成り立つとき、質量の関数の
    微分は全点で物質の項 (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ に等しい。
    物質の密度は明示した H_m であり、正準形式の導出は主張の外。
    仮定：全点で r ≠ 0、Λ ≠ 0、HasDerivAt の組、H = 0、H_x = 0。
    結論：全点で M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ -/
theorem xv12_deriv_massFunction_eq_of_constraints
    (r r1 r2 L L1 PL PL1 Pr PW W W1 : ℝ → ℝ) (l : ℝ)
    (hr0 : ∀ x, r x ≠ 0) (hL0 : ∀ x, L x ≠ 0)
    (hr : ∀ x, HasDerivAt r (r1 x) x)
    (hr1 : ∀ x, HasDerivAt r1 (r2 x) x)
    (hL : ∀ x, HasDerivAt L (L1 x) x)
    (hPL : ∀ x, HasDerivAt PL (PL1 x) x)
    (hH : ∀ x, gravHamiltonianJet (r x) (r1 x) (r2 x) (L x) (L1 x)
          (PL x) (Pr x)
        + matterHamiltonianJet (r x) (L x) (PW x) (W x) (W1 x) l = 0)
    (hHx : ∀ x, momentumConstraintJet (r1 x) (L x) (PL1 x) (Pr x)
        (PW x) (W1 x) = 0) :
    ∀ x, deriv (massFunction r r1 L PL) x
      = (r1 x / L x) * matterHamiltonianJet (r x) (L x) (PW x) (W x)
          (W1 x) l
        + (PL x / (r x * L x)) * (PW x * W1 x) := by
  intro x
  have hderiv := (xv12_hasDerivAt_massFunction r r1 r2 L L1 PL PL1 x
    (hr0 x) (hL0 x) (hr x) (hr1 x) (hL x) (hPL x)).deriv
  rw [hderiv]
  exact (xv12_explicit_matter_mass_eq_iff_combination
    (r x) (r1 x) (r2 x) (L x) (L1 x) (PL x) (PL1 x) (Pr x) (PW x) (W x)
    (W1 x) l (hr0 x) (hL0 x)).mpr (by rw [hH x, hHx x]; simp)

/-- 種類：組立て定理（XV.12、質量の差は物質の項の積分）。
    強さ：微分の式が全点で成り立ち、右辺が区間可積分であるときの
    基本定理の形。右辺の可積分性は仮定として明示する。
    仮定：M は微分可能、M′ は物質の項に等しい、物質の項は
    区間可積分。
    結論：∫ₐᵇ [(r′/Λ)H_m + (P_Λ/(rΛ))P_W W′] dx = M(b) − M(a) -/
theorem xv12_massFunction_integral_eq_sub
    (r r1 L PL Pr PW W W1 : ℝ → ℝ) (l a b : ℝ)
    (hMdiff : Differentiable ℝ (massFunction r r1 L PL))
    (hderiv : ∀ x, deriv (massFunction r r1 L PL) x
      = (r1 x / L x) * matterHamiltonianJet (r x) (L x) (PW x) (W x)
          (W1 x) l
        + (PL x / (r x * L x)) * (PW x * W1 x))
    (hint : IntervalIntegrable
      (fun x => (r1 x / L x) * matterHamiltonianJet (r x) (L x) (PW x)
          (W x) (W1 x) l
        + (PL x / (r x * L x)) * (PW x * W1 x))
      MeasureTheory.volume a b) :
    (∫ x in a..b, (r1 x / L x)
        * matterHamiltonianJet (r x) (L x) (PW x) (W x) (W1 x) l
      + (PL x / (r x * L x)) * (PW x * W1 x))
      = massFunction r r1 L PL b - massFunction r r1 L PL a := by
  have hint' : IntervalIntegrable (deriv (massFunction r r1 L PL))
      MeasureTheory.volume a b := by
    have hfun : deriv (massFunction r r1 L PL)
        = fun x => (r1 x / L x)
            * matterHamiltonianJet (r x) (L x) (PW x) (W x) (W1 x) l
          + (PL x / (r x * L x)) * (PW x * W1 x) := funext hderiv
    rw [hfun]
    exact hint
  rw [← intervalIntegral.integral_congr
      (fun x _ => hderiv x),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hMdiff x) hint']

/-- 種類：必要性の定理（XV.12、係数が消える場合の反例）。
    強さ：点ごとのジェットに対する反例の存在。質量の形の式から
    拘束を回復する際に係数が消えないことが必要であることを示す。
    仮定：なし。
    結論：(i) r′ = 0、P_Λ ≠ 0 で質量の形の式と H_x = 0 が
    成り立っても H ≠ 0 となるジェットがある。
    (ii) P_Λ = 0、r′ ≠ 0 で質量の形の式と H = 0 が成り立っても
    H_x ≠ 0 となるジェットがある。
    (iii) r′ = P_Λ = 0 で質量の形の式が成り立っても
    H ≠ 0 かつ H_x ≠ 0 となるジェットがある -/
theorem xv12_mass_eq_coefficient_sharp :
    (∃ r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ,
        r1 = 0 ∧ PL ≠ 0
        ∧ massDerivJet r r1 r2 L L1 PL PL1
          = (r1 / L) * matterHamiltonianJet r L PW W W1 l
            + (PL / (r * L)) * (PW * W1)
        ∧ momentumConstraintJet r1 L PL1 Pr PW W1 = 0
        ∧ gravHamiltonianJet r r1 r2 L L1 PL Pr
            + matterHamiltonianJet r L PW W W1 l ≠ 0)
    ∧ (∃ r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ,
        PL = 0 ∧ r1 ≠ 0
        ∧ massDerivJet r r1 r2 L L1 PL PL1
          = (r1 / L) * matterHamiltonianJet r L PW W W1 l
            + (PL / (r * L)) * (PW * W1)
        ∧ gravHamiltonianJet r r1 r2 L L1 PL Pr
            + matterHamiltonianJet r L PW W W1 l = 0
        ∧ momentumConstraintJet r1 L PL1 Pr PW W1 ≠ 0)
    ∧ ∃ r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ,
        r1 = 0 ∧ PL = 0
        ∧ massDerivJet r r1 r2 L L1 PL PL1
          = (r1 / L) * matterHamiltonianJet r L PW W W1 l
            + (PL / (r * L)) * (PW * W1)
        ∧ gravHamiltonianJet r r1 r2 L L1 PL Pr
            + matterHamiltonianJet r L PW W W1 l ≠ 0
        ∧ momentumConstraintJet r1 L PL1 Pr PW W1 ≠ 0 := by
  refine ⟨⟨1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, by
      norm_num [massDerivJet, gravHamiltonianJet, matterHamiltonianJet,
        momentumConstraintJet]⟩,
    ⟨1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, by
      norm_num [massDerivJet, gravHamiltonianJet, matterHamiltonianJet,
        momentumConstraintJet]⟩,
    ⟨1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, by
      norm_num [massDerivJet, gravHamiltonianJet, matterHamiltonianJet,
        momentumConstraintJet]⟩⟩

/-! ### XV.13 帽子の振動子の一般解、首の重ね合わせ、質量の変数の逆向き -/

/-- 種類：組立て定理（XV.13、帽子の振動子の一般解と拘束の組）。
    強さ：明示した関数 Ω(η) = A cos η + B sin η についての主張。
    帽子の形の拘束の組が Ω の振動子の式と同値であることは部品の
    側にあり、ここでは一般解を入れて A² + B² = ℓ² との同値まで
    述べる。量子化と演算子の順序は主張の外。
    仮定：sin χ ≠ 0、ℓ ≠ 0、Ω(η) ≠ 0。
    結論：Ω の微分は −A sin η + B cos η、微分の二乗と Ω の二乗の
    和は A² + B²、帽子の形での H = 0 かつ H_x = 0 であることと
    A² + B² = ℓ² であることは同値 -/
theorem xv13_cap_oscillator_general_solution
    (A B l s c η : ℝ) (hs : s ≠ 0) (hl : l ≠ 0)
    (hOm : A * cos η + B * sin η ≠ 0) :
    HasDerivAt (fun η' => A * cos η' + B * sin η')
        (-A * sin η + B * cos η) η
    ∧ (-A * sin η + B * cos η) ^ 2 + (A * cos η + B * sin η) ^ 2
        = A ^ 2 + B ^ 2
    ∧ ((-(-2 * (-A * sin η + B * cos η) * s)
            * (-(-A * sin η + B * cos η) * s ^ 2)
            / ((A * cos η + B * sin η) * s)
          + (A * cos η + B * sin η)
            * (-(-A * sin η + B * cos η) * s ^ 2) ^ 2
            / (2 * ((A * cos η + B * sin η) * s) ^ 2)
          + ((A * cos η + B * sin η) * s)
            * (-((A * cos η + B * sin η) * s))
            / (A * cos η + B * sin η)
          + (A * cos η + B * sin η) ^ 2 * (1 - s ^ 2)
            / (2 * (A * cos η + B * sin η))
          - (A * cos η + B * sin η) / 2
          + l ^ 2 * s ^ 2 / (A * cos η + B * sin η)
          + l ^ 2 * (A * cos η + B * sin η) * (s ^ 2) ^ 2
            / (2 * ((A * cos η + B * sin η) * s) ^ 2) = 0
        ∧ (-2 * (-A * sin η + B * cos η) * s)
            * ((A * cos η + B * sin η) * c)
          - (A * cos η + B * sin η)
            * (-2 * (-A * sin η + B * cos η) * s * c) = 0)
      ↔ A ^ 2 + B ^ 2 = l ^ 2) := by
  have hderiv : HasDerivAt (fun η' => A * cos η' + B * sin η')
      (-A * sin η + B * cos η) η := by
    have h := ((Real.hasDerivAt_cos η).const_mul A).add
      ((Real.hasDerivAt_sin η).const_mul B)
    convert h using 1
    ring
  have hid : (-A * sin η + B * cos η) ^ 2
        + (A * cos η + B * sin η) ^ 2 = A ^ 2 + B ^ 2 := by
    linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq η
  refine ⟨hderiv, hid, ?_⟩
  have hiff := CFT.CanonicalQuantumFamous.xv13_cap_constraints_iff
    (A * cos η + B * sin η) (-A * sin η + B * cos η) s c l hOm hs hl
  refine hiff.trans ?_
  constructor <;> intro h <;> linarith [hid, h]

/-- 種類：組立て定理（XV.13、首の側の重ね合わせ）。
    強さ：明示した関数 Ψ(σ, θ) = a cos(kσ + κθ) + b sin(kσ + κθ)
    についての混合微分の式。首の側の拘束がこの方程式になること、
    演算子の順序の選択は主張の外に置き、kκ = 4c² を仮定として
    与える。
    仮定：kκ = 4c²。
    結論：∂_σ(∂_θΨ) = −4c²Ψ（点ごと、微分は通常の導関数） -/
theorem xv13_neck_superposition_mixed_deriv
    (a b k κ c σ θ : ℝ) (hk : k * κ = 4 * c ^ 2) :
    HasDerivAt
      (fun σ' => deriv
        (fun θ' => a * cos (k * σ' + κ * θ')
          + b * sin (k * σ' + κ * θ')) θ)
      (-4 * c ^ 2 * (a * cos (k * σ + κ * θ)
        + b * sin (k * σ + κ * θ))) σ := by
  have hfun : (fun σ' => deriv
        (fun θ' => a * cos (k * σ' + κ * θ')
          + b * sin (k * σ' + κ * θ')) θ)
      = fun σ' => -a * κ * sin (k * σ' + κ * θ)
          + b * κ * cos (k * σ' + κ * θ) := by
    funext σ'
    have hsin : HasDerivAt (fun θ' => sin (k * σ' + κ * θ'))
        (κ * cos (k * σ' + κ * θ)) θ := by
      have h := (((hasDerivAt_id' θ).const_mul κ).const_add
        (k * σ')).sin
      convert h using 1
      ring
    have h := ((CFT.QS.qs_dtheta k κ σ' θ).const_mul a).add
      (hsin.const_mul b)
    rw [h.deriv]
    ring
  rw [hfun]
  have hsin : HasDerivAt (fun σ' => sin (k * σ' + κ * θ))
      (k * cos (k * σ + κ * θ)) σ := by
    have h := (((hasDerivAt_id' σ).const_mul k).add_const (κ * θ)).sin
    convert h using 1
    ring
  have hcos : HasDerivAt (fun σ' => cos (k * σ' + κ * θ))
      (-k * sin (k * σ + κ * θ)) σ := by
    have h := (((hasDerivAt_id' σ).const_mul k).add_const (κ * θ)).cos
    convert h using 1
    ring
  have h := (hsin.const_mul (-a * κ)).add (hcos.const_mul (b * κ))
  convert h using 1
  linear_combination
    (a * cos (k * σ + κ * θ) + b * sin (k * σ + κ * θ)) * hk

/-- 種類：組立て定理（XV.13、質量の変数での式と質量の形の式の同値、
    逆向きの回復）。
    強さ：古典の拘束に対する点ごとのジェットの同値。質量の変数
    での式は質量の形の式そのものと同値であり、したがって
    H_x = 0 と r′ ≠ 0 を合わせれば H = 0 が回復する。量子化、
    演算子の順序、正則化は主張に含めず、F ≠ 0 を仮定として残す。
    仮定：r ≠ 0、Λ ≠ 0、ℓ ≠ 0、F ≠ 0、F = r′²/Λ² − P_Λ²/r²、
    P_M = ΛP_Λ/(rF)。
    結論：質量の変数での式と質量の形の式は同値であり、質量の
    変数での式と H_x = 0、r′ ≠ 0 から H = 0 が従う -/
theorem xv13_mass_variable_iff_and_recovery
    (r r1 r2 L L1 PL PL1 Pr PW W W1 l F PM : ℝ)
    (hr : r ≠ 0) (hL : L ≠ 0) (hl : l ≠ 0) (hF0 : F ≠ 0)
    (hF : F = r1 ^ 2 / L ^ 2 - PL ^ 2 / r ^ 2)
    (hPM : PM = L * PL / (r * F)) :
    (massDerivJet r r1 r2 L L1 PL PL1
        = (r1 * (PW ^ 2 / (4 * l ^ 2) + l ^ 2 * W1 ^ 2)
            + F * PM * PW * W1) / (r1 ^ 2 / F - F * PM ^ 2)
          + r1 * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
      ↔ massDerivJet r r1 r2 L L1 PL PL1
        = (r1 / L) * matterHamiltonianJet r L PW W W1 l
          + (PL / (r * L)) * (PW * W1))
    ∧ (massDerivJet r r1 r2 L L1 PL PL1
          = (r1 * (PW ^ 2 / (4 * l ^ 2) + l ^ 2 * W1 ^ 2)
              + F * PM * PW * W1) / (r1 ^ 2 / F - F * PM ^ 2)
            + r1 * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
        → momentumConstraintJet r1 L PL1 Pr PW W1 = 0
        → r1 ≠ 0
        → gravHamiltonianJet r r1 r2 L L1 PL Pr
            + matterHamiltonianJet r L PW W W1 l = 0) := by
  have hden : r1 ^ 2 / F - F * PM ^ 2 = L ^ 2 :=
    CFT.QS.qs_kuchar_Lambda r r1 L PL F PM hr hL hF0 hF hPM
  have hcross : PL / (r * L) = F * PM / L ^ 2 :=
    CFT.QS.qs_kuchar_cross r L PL F PM hr hL hF0 hPM
  have hRHS : (r1 * (PW ^ 2 / (4 * l ^ 2) + l ^ 2 * W1 ^ 2)
        + F * PM * PW * W1) / (r1 ^ 2 / F - F * PM ^ 2)
        + r1 * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)
      = (r1 / L) * matterHamiltonianJet r L PW W W1 l
        + (PL / (r * L)) * (PW * W1) := by
    rw [hden, hcross]
    unfold matterHamiltonianJet
    field_simp
    ring
  constructor
  · rw [hRHS]
  · intro hvar hHx hr1
    have hmass : massDerivJet r r1 r2 L L1 PL PL1
        = (r1 / L) * matterHamiltonianJet r L PW W W1 l
          + (PL / (r * L)) * (PW * W1) := by
      rw [← hRHS]
      exact hvar
    exact ((xv12_constraints_iff_mass_eq_and_momentum
      r r1 r2 L L1 PL PL1 Pr PW W W1 l hr hL hr1).mpr
      ⟨hmass, hHx⟩).1

/-! ### XV.15 Reissner–Nordström の地平線の分類 -/

/-- 種類：分類定理（XV.15、W = 0 での正の地平線の存在条件）。
    強さ：関数 F(r) = 1 − 2M/r + ℓ²/r² に対する代数的な主張。
    F を計量の関数と読む同定、M が定数であることは主張の外に
    置く。ℓ = 0 の Schwarzschild の場合も含む。
    仮定：なし（M、ℓ は任意の実数）。
    結論：r > 0 で F(r) = 0 となる r が存在するのは、0 < M かつ
    ℓ² ≤ M² のときに限る -/
theorem xv15_rn_positive_horizon_iff (M l : ℝ) :
    (∃ r : ℝ, 0 < r ∧ 1 - 2 * M / r + l ^ 2 / r ^ 2 = 0)
      ↔ 0 < M ∧ l ^ 2 ≤ M ^ 2 := by
  constructor
  · rintro ⟨r, hrpos, hF⟩
    have hr : r ≠ 0 := ne_of_gt hrpos
    have hquad : r ^ 2 - 2 * M * r + l ^ 2 = 0 := by
      have h := congrArg (fun y => y * r ^ 2) hF
      simp only [zero_mul] at h
      have h' : (1 - 2 * M / r + l ^ 2 / r ^ 2) * r ^ 2
          = r ^ 2 - 2 * M * r + l ^ 2 := by
        field_simp
        ring
      rw [h'] at h
      exact h
    have hM : 2 * M = r + l ^ 2 / r := by
      field_simp
      linarith [hquad]
    have hpos : 0 < r + l ^ 2 / r := by
      apply add_pos_of_pos_of_nonneg hrpos
      exact div_nonneg (sq_nonneg l) (le_of_lt hrpos)
    have hdisc : l ^ 2 ≤ M ^ 2 := by
      have hsq : 0 ≤ (r - l ^ 2 / r) ^ 2 := sq_nonneg _
      have hM2 : (2 * M) ^ 2 = (r + l ^ 2 / r) ^ 2 := by rw [hM]
      have hprod : (r + l ^ 2 / r) ^ 2 - (r - l ^ 2 / r) ^ 2
          = 4 * l ^ 2 := by
        field_simp
        ring
      nlinarith [hsq, hM2, hprod]
    exact ⟨by linarith [hM, hpos], hdisc⟩
  · rintro ⟨hM, hdisc⟩
    refine ⟨M + Real.sqrt (M ^ 2 - l ^ 2), by
      have hnn : 0 ≤ Real.sqrt (M ^ 2 - l ^ 2) := Real.sqrt_nonneg _
      linarith, ?_⟩
    have hsq : (Real.sqrt (M ^ 2 - l ^ 2)) ^ 2 = M ^ 2 - l ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hrpos : 0 < M + Real.sqrt (M ^ 2 - l ^ 2) := by
      have hnn : 0 ≤ Real.sqrt (M ^ 2 - l ^ 2) := Real.sqrt_nonneg _
      linarith
    have hr : M + Real.sqrt (M ^ 2 - l ^ 2) ≠ 0 := ne_of_gt hrpos
    field_simp
    nlinarith [hsq]

/-- 種類：分類定理（XV.15、W = 0 での F の因数分解と根の列挙）。
    強さ：判別式 M² − ℓ² が非負のときの代数的な主張。F を計量の
    関数と読む同定は主張の外に置く。
    仮定：r ≠ 0、ℓ² ≤ M²。
    結論：F(r) = (r − r₊)(r − r₋)/r²、ただし
    r± = M ± √(M² − ℓ²)。したがって F(r) = 0 であるのは
    r = r₊ または r = r₋ のときに限る -/
theorem xv15_rn_factorization_and_roots (M l r : ℝ)
    (hr : r ≠ 0) (hdisc : l ^ 2 ≤ M ^ 2) :
    1 - 2 * M / r + l ^ 2 / r ^ 2
        = (r - (M + Real.sqrt (M ^ 2 - l ^ 2)))
          * (r - (M - Real.sqrt (M ^ 2 - l ^ 2))) / r ^ 2
    ∧ (1 - 2 * M / r + l ^ 2 / r ^ 2 = 0
        ↔ r = M + Real.sqrt (M ^ 2 - l ^ 2)
          ∨ r = M - Real.sqrt (M ^ 2 - l ^ 2)) := by
  have hsq : (Real.sqrt (M ^ 2 - l ^ 2)) ^ 2 = M ^ 2 - l ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hnum : (r - (M + Real.sqrt (M ^ 2 - l ^ 2)))
        * (r - (M - Real.sqrt (M ^ 2 - l ^ 2)))
      = r ^ 2 - 2 * M * r + l ^ 2 := by
    linear_combination -hsq
  have hfac : 1 - 2 * M / r + l ^ 2 / r ^ 2
      = (r - (M + Real.sqrt (M ^ 2 - l ^ 2)))
        * (r - (M - Real.sqrt (M ^ 2 - l ^ 2))) / r ^ 2 := by
    rw [hnum]
    field_simp
    ring
  refine ⟨hfac, ?_⟩
  rw [hfac, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · left; linarith [sub_eq_zero.mp h1]
      · right; linarith [sub_eq_zero.mp h1]
    · exact absurd h (pow_ne_zero 2 hr)
  · rintro (h | h)
    · left
      rw [h]
      simp
    · left
      rw [h]
      simp

end CFT.XV12XV13XV15Bridges
