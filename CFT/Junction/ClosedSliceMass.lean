/-
  閉じた切り口の Misner–Sharp 質量と全エネルギー

  時間対称な球対称切り口 ds² + R(x)² dΩ²（R は面積半径、R1 = R′、
  R2 = R″）では、Misner–Sharp 質量 m = R(1 − R′²)/(2G) の微分は
  ハミルトン拘束 ³R = 16πGρ（³R = 2(1 − R′² − 2RR″)/R²）のもとで
  m′ = 4πR²ρR′ と書ける。ここではこの微分の形を実際に微分可能な
  関数の主張として示し、任意の区間での密度の積分が質量の差に等しい
  こと、両端が極（R = 0）の閉じた切り口では全積分が 0 になること、
  密度と R′ が非負の区間では質量が単調であることを示す。帽子の
  質量が赤道で首の質量 ℓ/(2G) に一致することも併せて述べる。

  ³R の表示（Gauss の式）と拘束 ³R = 16πGρ そのもの、Misner–Sharp
  質量の定義は入力であり、計量や場の方程式からの構成は含めない。
-/
import CFT.Unification.ClaimAssemblyX
import CFT.Junction.SphericalJunction

open Real intervalIntegral

namespace CFT.ClosedSliceMass

/-- 種類：組立て定理（質量の微分の形とハミルトン拘束の同値）。
    強さ：点ごとの代数的な主張。R ≠ 0、R1 ≠ 0、G ≠ 0 のもとでは、
    質量の微分の表示がエネルギー密度の形 4πR²ρR1 に等しいことと
    ハミルトン拘束 ³R = 16πGρ が同値であり、拘束はこの形に必要
    十分である。
    仮定：G ≠ 0、R ≠ 0、R1 ≠ 0。
    結論：微分の表示 = 4πR²ρR1 ⇔ ³R = 16πGρ。 -/
theorem ms_deriv_eq_density_iff_constraint (G R R1 R2 ρ : ℝ)
    (hG : G ≠ 0) (hR : R ≠ 0) (hR1 : R1 ≠ 0) :
    (R1 * (1 - R1 * R1) - 2 * R * R1 * R2) / (2 * G) = 4 * π * R ^ 2 * ρ * R1
    ↔ CFT.Junction.scalR R R1 R2 = 16 * π * G * ρ := by
  constructor
  · intro h
    rw [div_eq_iff (mul_ne_zero two_ne_zero hG)] at h
    have key : 1 - R1 ^ 2 - 2 * R * R2 = 8 * π * G * ρ * R ^ 2 := by
      apply mul_left_cancel₀ hR1
      linear_combination h
    show 2 * (1 - R1 ^ 2 - 2 * R * R2) / R ^ 2 = 16 * π * G * ρ
    rw [div_eq_iff (pow_ne_zero 2 hR)]
    linear_combination 2 * key
  · intro ham
    exact CFT.RR.rr_ms_constraint G R R1 R2 ρ hG hR ham

/-- 種類：組立て定理（拘束のもとでの質量の微分）。
    強さ：面積半径 R とその微分 R1、R2、エネルギー密度 ρ を実関数と
    する主張。計量や場の方程式からこれらの関数を構成することは
    含めない。
    仮定：R、R1 の微分可能性、G ≠ 0、R x ≠ 0、点 x でのハミルトン
    拘束 ³R = 16πGρ。
    結論：質量 m(y) = R(y)(1 − R1(y)²)/(2G) は x で微分可能で、
    微分は 4πR(x)²ρ(x)R1(x) である。 -/
theorem ms_mass_hasDerivAt_of_constraint {R R1 R2 ρ : ℝ → ℝ} {G x : ℝ}
    (hR : HasDerivAt R (R1 x) x) (hR1 : HasDerivAt R1 (R2 x) x)
    (hG : G ≠ 0) (hx : R x ≠ 0)
    (ham : CFT.Junction.scalR (R x) (R1 x) (R2 x) = 16 * π * G * ρ x) :
    HasDerivAt (fun y => CFT.RR.msMass G (R y) (R1 y))
      (4 * π * R x ^ 2 * ρ x * R1 x) x := by
  have h := CFT.RR.rr_ms_deriv (G := G) x hR hR1
  rw [CFT.RR.rr_ms_constraint G (R x) (R1 x) (R2 x) (ρ x) hG hx ham] at h
  exact h

/-- 種類：組立て定理（区間での密度の積分と質量の差）。
    強さ：面積半径 R とその微分 R1、R2、エネルギー密度 ρ を実関数と
    する主張。極（R = 0）では拘束の代わりに正則性
    R1(1 − R1²) = 0 を仮定する。
    仮定：R、R1 の微分可能性、密度の形の連続性、G ≠ 0、R ≠ 0 の点
    でのハミルトン拘束、極での正則性。
    結論：∫ₐᵇ 4πR²ρR1 = m(b) − m(a)。 -/
theorem density_integral_eq_mass_sub {R R1 R2 ρ : ℝ → ℝ} {G a b : ℝ}
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hc : Continuous fun x => 4 * π * R x ^ 2 * ρ x * R1 x)
    (hG : G ≠ 0)
    (ham : ∀ x, R x ≠ 0 →
      CFT.Junction.scalR (R x) (R1 x) (R2 x) = 16 * π * G * ρ x)
    (hpole : ∀ x, R x = 0 → R1 x * (1 - R1 x * R1 x) = 0) :
    ∫ x in a..b, 4 * π * R x ^ 2 * ρ x * R1 x
      = CFT.RR.msMass G (R b) (R1 b) - CFT.RR.msMass G (R a) (R1 a) := by
  apply integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable a b)
  intro x _
  have h := CFT.RR.rr_ms_deriv (G := G) x (hR x) (hR1 x)
  convert h using 1
  by_cases hx : R x = 0
  · simp [hx, hpole x hx]
  · exact (CFT.RR.rr_ms_constraint G (R x) (R1 x) (R2 x) (ρ x) hG hx (ham x hx)).symm

/-- 種類：組立て定理（密度と R′ が非負の区間での質量の単調性）。
    強さ：区間積分と質量の差の等式の符号の帰結。密度の非負性その
    もの（エネルギー条件）は仮定として与える。
    仮定：a ≤ b、区間積分の等式の仮定一式、すべての点で 0 ≤ ρ と
    0 ≤ R1。
    結論：m(a) ≤ m(b)。 -/
theorem mass_monotone_of_nonneg_density {R R1 R2 ρ : ℝ → ℝ} {G a b : ℝ}
    (hab : a ≤ b)
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hc : Continuous fun x => 4 * π * R x ^ 2 * ρ x * R1 x)
    (hG : G ≠ 0)
    (ham : ∀ x, R x ≠ 0 →
      CFT.Junction.scalR (R x) (R1 x) (R2 x) = 16 * π * G * ρ x)
    (hpole : ∀ x, R x = 0 → R1 x * (1 - R1 x * R1 x) = 0)
    (hρ : ∀ x, 0 ≤ ρ x) (hR1nn : ∀ x, 0 ≤ R1 x) :
    CFT.RR.msMass G (R a) (R1 a) ≤ CFT.RR.msMass G (R b) (R1 b) := by
  have heq := density_integral_eq_mass_sub hR hR1 hc hG ham hpole (a := a) (b := b)
  have hnn : 0 ≤ ∫ x in a..b, 4 * π * R x ^ 2 * ρ x * R1 x := by
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro x
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (sq_nonneg (R x))) (hρ x)) (hR1nn x)
  linarith

/-- 種類：組立て定理（閉じた切り口の全エネルギーは 0）。
    強さ：両端が極である閉じた切り口に対する主張の連言。拘束と
    質量の定義は入力であり、計量や場の方程式からの構成は含めない。
    仮定：R、R1 の微分可能性、密度の形の連続性、両端が極であること
    R 0 = R L = 0、G ≠ 0、R ≠ 0 の点でのハミルトン拘束、極での
    正則性。
    結論：密度の形の全積分は 0、両端の極で質量は 0、R ≠ 0 の点では
    質量の微分は密度の形に等しく、帽子の質量は赤道で首の質量
    ℓ/(2G) に一致する。 -/
theorem closed_dumbbell_total_energy_zero {R R1 R2 ρ : ℝ → ℝ} {G L l : ℝ}
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hc : Continuous fun x => 4 * π * R x ^ 2 * ρ x * R1 x)
    (h0 : R 0 = 0) (hL : R L = 0) (hG : G ≠ 0)
    (ham : ∀ x, R x ≠ 0 →
      CFT.Junction.scalR (R x) (R1 x) (R2 x) = 16 * π * G * ρ x)
    (hpole : ∀ x, R x = 0 → R1 x * (1 - R1 x * R1 x) = 0) :
    (∫ x in (0 : ℝ)..L, 4 * π * R x ^ 2 * ρ x * R1 x = 0)
      ∧ CFT.RR.msMass G (R 0) (R1 0) = 0
      ∧ CFT.RR.msMass G (R L) (R1 L) = 0
      ∧ (∀ x, R x ≠ 0 →
          HasDerivAt (fun y => CFT.RR.msMass G (R y) (R1 y))
            (4 * π * R x ^ 2 * ρ x * R1 x) x)
      ∧ CFT.RR.msMass G (l * sin (π / 2)) (cos (π / 2)) = CFT.RR.msMass G l 0 := by
  have hm0 : CFT.RR.msMass G (R 0) (R1 0) = 0 := by simp [CFT.RR.msMass, h0]
  have hmL : CFT.RR.msMass G (R L) (R1 L) = 0 := by simp [CFT.RR.msMass, hL]
  refine ⟨?_, hm0, hmL, ?_, CFT.ClaimAssemblyX.cap_equator_eq_neck_mass G l⟩
  · have heq := density_integral_eq_mass_sub hR hR1 hc hG ham hpole (a := 0) (b := L)
    rw [hm0, hmL, sub_zero] at heq
    exact heq
  · intro x hx
    exact ms_mass_hasDerivAt_of_constraint (hR x) (hR1 x) hG hx (ham x hx)

end CFT.ClosedSliceMass
