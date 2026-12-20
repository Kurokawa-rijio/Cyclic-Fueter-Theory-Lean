/-
  Hawking–Page 型の比較と実効的な負の宇宙定数の同定

  自由エネルギーの差 F = (r/4G)(1 − r²/L²) と温度
  T(r) = (1 + 3r²/L²)/(4πr) は、実効的な宇宙定数を
  Λ = −3/L² と置くと F = (r/4G)(1 + Λr²/3)、
  T(r) = (1 − Λr²)/(4πr) と書け、転移の温度 1/(πL) は
  √(−Λ/3)/π に等しい。温度は r = L/√3 で最小値
  √3/(2πL) を取り、大半径の枝では狭義単調に増える。
  したがって大半径の枝では、相の入れ替わりは温度の言葉でも
  述べられる:r > L なら F < 0 かつ T(r) > 1/(πL)、
  L/√3 < r < L なら F > 0 かつ √3/(2πL) < T(r) < 1/(πL)。
-/
import CFT.Quantum.XINeckWGCAssembly

namespace CFT.XI6Lambda

open Real

/-- 種類:同定の代数(実効的な宇宙定数 Λ = −3/L² のもとで、
    自由エネルギーと温度の式が Λ の式に書き換わり、転移の
    温度が √(−Λ/3)/π になること)。
    強さ:Λ = −3/L² を仮定すれば、Λ < 0、
    F = (r/4G)(1 + Λr²/3)、T(r) = (1 − Λr²)/(4πr)、
    1/(πL) = √(−Λ/3)/π が従うことまで示す。
    実効的な宇宙定数が実際に −3/L² であることの出どころ
    (量子応力を含む有効作用からの導出)と、F と T の式
    そのものの導出は型には入っていない。
    仮定:r > 0、L > 0、G > 0、Λ = −3/L²。 -/
theorem xi6_lambda_form (r L G Λ : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G)
    (hΛ : Λ = -3 / L ^ 2) :
    Λ < 0 ∧
    r / (4 * G) * (1 - r ^ 2 / L ^ 2)
      = r / (4 * G) * (1 + Λ * r ^ 2 / 3) ∧
    (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)
      = (1 - Λ * r ^ 2) / (4 * π * r) ∧
    1 / (π * L) = Real.sqrt (-Λ / 3) / π := by
  have hL2 : (0:ℝ) < L ^ 2 := by positivity
  have hπ : π ≠ 0 := pi_ne_zero
  have hL' : L ≠ 0 := hL.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hG' : G ≠ 0 := hG.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΛ]
    have hpos : (0:ℝ) < 3 / L ^ 2 := by positivity
    have heq : -3 / L ^ 2 = -(3 / L ^ 2) := by ring
    rw [heq]
    linarith
  · rw [hΛ]
    field_simp
    ring
  · rw [hΛ]
    field_simp
  · have h1 : -Λ / 3 = (1 / L) ^ 2 := by
      rw [hΛ]
      field_simp
      ring
    rw [h1, Real.sqrt_sq (by positivity : (0:ℝ) ≤ 1 / L), div_div,
      mul_comm L π]

/-- 種類:推論段(温度の最小値)。
    強さ:T(r) − √3/(2πL) = (L − √3r)²/(4πrL²) という
    平方完成の恒等式から、すべての r > 0 で
    T(r) ≥ √3/(2πL) であり、等号は r = L/√3 のときに
    限ることまで示す。転移の温度 1/(πL) はこの最小値より
    大きいので、転移点は大半径の枝の上にある。
    仮定:r > 0、L > 0(温度の式は入力)。 -/
theorem xi6_temperature_min (r L : ℝ) (hr : 0 < r) (hL : 0 < L) :
    (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)
        - Real.sqrt 3 / (2 * π * L)
      = (L - Real.sqrt 3 * r) ^ 2 / (4 * π * r * L ^ 2) ∧
    Real.sqrt 3 / (2 * π * L)
        ≤ (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) ∧
    ((1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)
        = Real.sqrt 3 / (2 * π * L) ↔ r = L / Real.sqrt 3) := by
  have hπ : 0 < π := pi_pos
  have hs : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL' : L ≠ 0 := hL.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hπ' : π ≠ 0 := pi_ne_zero
  have hsq : (L - Real.sqrt 3 * r) ^ 2
      = L ^ 2 - 2 * Real.sqrt 3 * L * r + 3 * r ^ 2 := by
    linear_combination r ^ 2 * hs2
  have hid : (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)
        - Real.sqrt 3 / (2 * π * L)
      = (L - Real.sqrt 3 * r) ^ 2 / (4 * π * r * L ^ 2) := by
    rw [hsq]
    field_simp
    ring
  refine ⟨hid, ?_, ?_⟩
  · have hnn : 0 ≤ (L - Real.sqrt 3 * r) ^ 2 / (4 * π * r * L ^ 2) := by
      positivity
    linarith [hid ▸ hnn]
  · constructor
    · intro h
      have h0 : (L - Real.sqrt 3 * r) ^ 2 / (4 * π * r * L ^ 2) = 0 := by
        rw [← hid, h, sub_self]
      have h1 : (L - Real.sqrt 3 * r) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right
          (ne_of_gt (by positivity : (0:ℝ) < 4 * π * r * L ^ 2))
      have h2 : L - Real.sqrt 3 * r = 0 :=
        (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp h1
      rw [eq_div_iff hs.ne']
      linear_combination -h2
    · intro h
      have hs' : Real.sqrt 3 ≠ 0 := hs.ne'
      have h2 : L - Real.sqrt 3 * r = 0 := by
        rw [h]
        field_simp
      have h0 : (L - Real.sqrt 3 * r) ^ 2 / (4 * π * r * L ^ 2) = 0 := by
        rw [h2]
        simp
      linarith [hid ▸ h0]

/-- 種類:推論段(大半径の枝での温度の狭義単調性)。
    強さ:T(r₂) − T(r₁) = (r₂ − r₁)(3/L² − 1/(r₁r₂))/(4π)
    という差の因数分解から、L² < 3r₁r₂ かつ r₁ < r₂ なら
    T(r₁) < T(r₂) であることまで示す。とくに最小点
    r = L/√3 より大きい半径の範囲では温度は狭義単調である。
    仮定:r₁ > 0、r₂ > 0、L > 0、r₁ < r₂、L² < 3r₁r₂
    (温度の式は入力)。 -/
theorem xi6_temperature_monotone_large (r₁ r₂ L : ℝ)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hL : 0 < L)
    (hlt : r₁ < r₂) (hlarge : L ^ 2 < 3 * r₁ * r₂) :
    (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
      < (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂) := by
  have hπ : 0 < π := pi_pos
  have hL2 : (0:ℝ) < L ^ 2 := by positivity
  have h₁' : r₁ ≠ 0 := h₁.ne'
  have h₂' : r₂ ≠ 0 := h₂.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hπ' : π ≠ 0 := pi_ne_zero
  have hdiff : (1 + 3 * r₂ ^ 2 / L ^ 2) / (4 * π * r₂)
        - (1 + 3 * r₁ ^ 2 / L ^ 2) / (4 * π * r₁)
      = (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
          / (4 * π * r₁ * r₂ * L ^ 2) := by
    field_simp
    ring
  have hpos : 0 < (r₂ - r₁) * (3 * r₁ * r₂ - L ^ 2)
      / (4 * π * r₁ * r₂ * L ^ 2) := by
    apply div_pos _ (by positivity)
    exact mul_pos (by linarith) (by linarith)
  linarith [hdiff ▸ hpos]

/-- 種類:組立て(相の入れ替わりを温度の言葉で述べる)。
    強さ:自由エネルギーの符号の三分割と転移点の温度、
    温度の最小値、大半径の枝での単調性を接続し、
    r > L なら F < 0 かつ T(r) > 1/(πL)、
    r = L なら F = 0 かつ T(r) = 1/(πL)、
    L/√3 < r < L なら F > 0 かつ
    √3/(2πL) < T(r) < 1/(πL) であることまで示す。
    小半径の枝(r < L/√3)では温度が再び大きくなるため、
    温度だけでは相は決まらない。その枝の扱いと、
    F と温度の式そのものの導出、実効的な負の宇宙定数の
    出どころは型には入っていない。
    仮定:r > 0、L > 0、G > 0(F と温度の式は入力)。 -/
theorem xi6_phase_in_temperature (r L G : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hG : 0 < G) :
    (L < r → r / (4 * G) * (1 - r ^ 2 / L ^ 2) < 0 ∧
      1 / (π * L) < (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r)) ∧
    (r = L → r / (4 * G) * (1 - r ^ 2 / L ^ 2) = 0 ∧
      (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) = 1 / (π * L)) ∧
    (L / Real.sqrt 3 < r → r < L →
      0 < r / (4 * G) * (1 - r ^ 2 / L ^ 2) ∧
      Real.sqrt 3 / (2 * π * L)
        < (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) ∧
      (1 + 3 * r ^ 2 / L ^ 2) / (4 * π * r) < 1 / (π * L)) := by
  have hdiagram := CFT.XIAssembly.xi6_hawking_page_phase_diagram r L G hr hL hG
  have hmin := xi6_temperature_min r L hr hL
  have hTL : (1 + 3 * L ^ 2 / L ^ 2) / (4 * π * L) = 1 / (π * L) :=
    hdiagram.2.2.2
  have hs : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun hLr => ⟨hdiagram.1.mpr hLr, ?_⟩,
    fun hrL => ⟨hdiagram.2.1.mpr hrL, by rw [hrL]; exact hTL⟩,
    fun hlow hrL => ⟨hdiagram.2.2.1.mpr hrL, ?_, ?_⟩⟩
  · rw [← hTL]
    exact xi6_temperature_monotone_large L r L hL hr hL hLr
      (by nlinarith [mul_lt_mul_of_pos_left hLr hL])
  · have hne : r ≠ L / Real.sqrt 3 := ne_of_gt hlow
    rcases hmin.2.1.lt_or_eq with h | h
    · exact h
    · exact absurd (hmin.2.2.mp h.symm) hne
  · rw [← hTL]
    apply xi6_temperature_monotone_large r L L hr hL hL hrL
    have h1 : L < Real.sqrt 3 * r := by
      rw [div_lt_iff₀ hs] at hlow
      linarith
    have hs3 : Real.sqrt 3 < 3 := by nlinarith [hs2, hs]
    have h3r : L < 3 * r :=
      lt_trans h1 (mul_lt_mul_of_pos_right hs3 hr)
    nlinarith [mul_lt_mul_of_pos_left h3r hL]

end CFT.XI6Lambda
