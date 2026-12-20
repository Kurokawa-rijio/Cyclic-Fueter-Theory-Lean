/-
  Gauss 写像の角と質量：sin²χ = 2Gm/r。

  時間対称で球対称な切り口を回転面として埋め込み、弧長 s について
  r′² + z′² = 1 とする。Gauss 写像（単位法線）の z 軸からの角 χ は
  cos χ = r′ をみたす。Misner–Sharp 質量を m = r(1 − r′²)/(2G) とおくと
  sin²χ = 1 − r′² = 2Gm/r である。χ = π/2（赤道）は r′ = 0、
  すなわち 2Gm = r（周縁的捕捉面）と同値である。
-/
import CFT.Geometry.GaussMapMassAngle
import CFT.Junction.RealFunctionClosings

open Real

namespace CFT.GaussMass

/-- 組立て定理（計算・軽）：Gauss 写像の角について sin²χ = 2Gm/r。
    種類：組立て定理／強さ：`CFT.Gauss.gauss_angle`（sin²χ = 1 − r′²）と
    Misner–Sharp 質量の定義 `CFT.RR.msMass` の合成／
    仮定：r ≠ 0、G ≠ 0、r′² + z′² = 1（弧長パラメータ）、cos χ = r′
    （Gauss 写像の z 成分）、m = msMass G r r′（質量の定義） -/
theorem sin_sq_chi_eq_two_Gm_div_r (G m r r1 z1 χ : ℝ) (hr : r ≠ 0) (hG : G ≠ 0)
    (harc : r1 ^ 2 + z1 ^ 2 = 1) (hcos : cos χ = r1)
    (hm : m = CFT.RR.msMass G r r1) :
    sin χ ^ 2 = 2 * G * m / r := by
  have hsin : sin χ ^ 2 = 1 - r1 ^ 2 := by
    have h := sin_sq_add_cos_sq χ
    rw [hcos] at h
    have hgauss := CFT.Gauss.gauss_angle r1 z1 harc
    linarith
  have hmass : 2 * G * m = r * (1 - r1 ^ 2) := by
    rw [hm]
    unfold CFT.RR.msMass
    have h2G : (2:ℝ) * G ≠ 0 := mul_ne_zero two_ne_zero hG
    field_simp
  rw [hsin, eq_div_iff hr]
  linear_combination -hmass

/-- 系（計算・軽）：Schwarzschild の切り口 cos χ = √(1 − 2Gm/r) では
    sin²χ = 2Gm/r。
    種類：系／強さ：`CFT.Gauss.gauss_schwarzschild` の言い換え／
    仮定：2Gm/r ≤ 1、cos χ = √(1 − 2Gm/r) -/
theorem sin_sq_chi_schwarzschild (G m r χ : ℝ) (h : 2 * G * m / r ≤ 1)
    (hcos : cos χ = √(1 - 2 * G * m / r)) :
    sin χ ^ 2 = 2 * G * m / r := by
  have hsin : sin χ ^ 2 = 1 - (√(1 - 2 * G * m / r)) ^ 2 := by
    have h1 := sin_sq_add_cos_sq χ
    rw [hcos] at h1
    linarith
  rw [hsin, Real.sq_sqrt (by linarith)]
  ring

/-- 系（計算・軽）：sin²χ = 1（χ は赤道）⇔ r′ = 0 ⇔ 2Gm = r。
    種類：系／強さ：`CFT.Gauss.gauss_marginal` と質量の定義の合成／
    仮定：r ≠ 0、G ≠ 0、cos χ = r′、m = msMass G r r′ -/
theorem sin_sq_chi_eq_one_iff (G m r r1 χ : ℝ) (hr : r ≠ 0) (hG : G ≠ 0)
    (hcos : cos χ = r1) (hm : m = CFT.RR.msMass G r r1) :
    (sin χ ^ 2 = 1 ↔ r1 = 0) ∧ (2 * G * m = r ↔ r1 = 0) := by
  have hsin : sin χ ^ 2 = 1 - r1 ^ 2 := by
    have h := sin_sq_add_cos_sq χ
    rw [hcos] at h
    linarith
  have hmass : 2 * G * m = r * (1 - r1 ^ 2) := by
    rw [hm]
    unfold CFT.RR.msMass
    have h2G : (2:ℝ) * G ≠ 0 := mul_ne_zero two_ne_zero hG
    field_simp
  obtain ⟨h1, h2⟩ := CFT.Gauss.gauss_marginal r r1 hr
  refine ⟨?_, ?_⟩
  · rw [hsin]; exact h1
  · rw [hmass]; exact h2

end CFT.GaussMass
