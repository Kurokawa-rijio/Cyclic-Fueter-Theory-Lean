/-
  帽子と首の 2 次元 Dirac 場の相方作用素の組立て。

  質量 m をもつ 2 次元 Dirac 場では、二つの一階作用素の合成が
  二階作用素になる。(−∂ + m) の相方 (∂ + m) との合成は
  −∂² + m² + m′ であり、逆の順序の合成は −∂² + m² − m′ である。
  共形の枠で帽子の質量が m = cot χ のとき m′ = −1/sin²χ であり、
  前者のポテンシャル m² + m′ は −1 になる。ψ = sin χ は
  (−∂ + m)ψ = 0 をみたし、赤道 χ = π/2 で最大になる。質量の
  符号は赤道の両側で入れ替わる。首では質量が消え、定数が
  ゼロモードになる。

  球対称な 4 次元 Dirac 場から質量 m = W/r をもつ 2 次元 Dirac 場
  への縮約とその規格化、境界条件による波数の量子化、スペクトルの
  完全性はここでは扱わない。質量の形は仮定として明示する。
-/
import CFT.Quantum.FermionDiracSpectrum
import Mathlib.Tactic

open Real

namespace CFT.CapDiracPartner

/-- 種類：組立て定理（帽子の質量 cot χ の微分）。
    強さ：実関数 cos χ/sin χ についての主張。この関数が Dirac 場
    の質量であることの同定は型に含めない。
    仮定：sin χ ≠ 0。
    結論：微分は −1/sin²χ である。 -/
theorem cot_deriv {χ : ℝ} (hs : sin χ ≠ 0) :
    HasDerivAt (fun t => cos t / sin t) (-(1 / sin χ ^ 2)) χ := by
  have h := (Real.hasDerivAt_cos χ).div (Real.hasDerivAt_sin χ) hs
  convert h using 1
  field_simp
  ring_nf
  linarith [sin_sq_add_cos_sq χ]

/-- 種類：組立て定理（二つの相方作用素の因数分解）。
    強さ：点 χ における微分の値の主張。ψ が Dirac 場の成分で
    あること、m が質量であることの同定は型に含めない。
    仮定：ψ の微分が ψ1、ψ1 の微分が ψ2、m の微分が m1 である
    こと（いずれも点 χ での値）。
    結論：(−∂ + m)ψ の微分に m·(−∂ + m)ψ を加えたものは
    −ψ2 + (m² + m1)ψ であり、−(∂ + m)ψ の微分に m·(∂ + m)ψ を
    加えたものは −ψ2 + (m² − m1)ψ である。 -/
theorem partner_factorizations
    {ψ ψ1 m : ℝ → ℝ} {ψ2 m1 χ : ℝ}
    (hψ : HasDerivAt ψ (ψ1 χ) χ)
    (hψ1 : HasDerivAt ψ1 ψ2 χ)
    (hm : HasDerivAt m m1 χ) :
    HasDerivAt (fun t => -ψ1 t + m t * ψ t)
        (-ψ2 + (m1 * ψ χ + m χ * ψ1 χ)) χ
      ∧ (-ψ2 + (m1 * ψ χ + m χ * ψ1 χ))
          + m χ * (-ψ1 χ + m χ * ψ χ)
        = -ψ2 + (m χ ^ 2 + m1) * ψ χ
      ∧ HasDerivAt (fun t => ψ1 t + m t * ψ t)
          (ψ2 + (m1 * ψ χ + m χ * ψ1 χ)) χ
      ∧ -(ψ2 + (m1 * ψ χ + m χ * ψ1 χ))
          + m χ * (ψ1 χ + m χ * ψ χ)
        = -ψ2 + (m χ ^ 2 - m1) * ψ χ := by
  have hA : HasDerivAt (fun t => -ψ1 t + m t * ψ t)
      (-ψ2 + (m1 * ψ χ + m χ * ψ1 χ)) χ := by
    have h := hψ1.neg.add (hm.mul hψ)
    convert h using 1
  have hB : HasDerivAt (fun t => ψ1 t + m t * ψ t)
      (ψ2 + (m1 * ψ χ + m χ * ψ1 χ)) χ := by
    have h := hψ1.add (hm.mul hψ)
    convert h using 1
  exact ⟨hA, by ring, hB, by ring⟩

/-- 種類：組立て定理（帽子の相方は自由な作用素である）。
    強さ：質量を m = cot χ と置いた上での点ごとの主張。縮約と
    規格化の同定は型に含めない。
    仮定：sin χ ≠ 0、ψ の微分が ψ1、ψ1 の微分が ψ2 であること。
    結論：(−∂ + m)ψ の微分に m·(−∂ + m)ψ を加えたものは
    −ψ2 − ψ である。 -/
theorem cap_partner_free
    {ψ ψ1 : ℝ → ℝ} {ψ2 χ : ℝ} (hs : sin χ ≠ 0)
    (hψ : HasDerivAt ψ (ψ1 χ) χ)
    (hψ1 : HasDerivAt ψ1 ψ2 χ) :
    (-ψ2 + ((-(1 / sin χ ^ 2)) * ψ χ + (cos χ / sin χ) * ψ1 χ))
        + (cos χ / sin χ) * (-ψ1 χ + (cos χ / sin χ) * ψ χ)
      = -ψ2 - ψ χ := by
  obtain ⟨-, hfact, -, -⟩ := partner_factorizations hψ hψ1 (cot_deriv hs)
  have hpot : (cos χ / sin χ) ^ 2 + (-(1 / sin χ ^ 2)) = -1 := by
    have h := CFT.FER.fer_cap_partner (sin χ) (cos χ) hs
      (sin_sq_add_cos_sq χ)
    rw [div_pow]
    linarith [h]
  rw [hfact, hpot]
  ring

/-- 種類：組立て定理（帽子のゼロモードと塔の最初の準位）。
    強さ：実関数 sin についての主張。sin χ が Dirac 場の
    ゼロモードであることの同定は、質量 m = cot χ と置く形で
    明示する。境界条件による量子化は型に含めない。
    仮定：sin χ ≠ 0。
    結論：(−∂ + cot χ)sin χ = 0 であり、相方作用素を sin に
    作用させた値は 0 であり、波数 k = 1 の塔の固有値は 0、
    k = 2 では 3 である。 -/
theorem cap_zero_mode_and_tower {χ : ℝ} (hs : sin χ ≠ 0) :
    -cos χ + (cos χ / sin χ) * sin χ = 0
      ∧ (-(-sin χ) + ((-(1 / sin χ ^ 2)) * sin χ
            + (cos χ / sin χ) * cos χ))
          + (cos χ / sin χ) * (-cos χ + (cos χ / sin χ) * sin χ) = 0
      ∧ (1 : ℝ) ^ 2 - 1 = 0
      ∧ (2 : ℝ) ^ 2 - 1 = 3 := by
  have hzero : -cos χ + (cos χ / sin χ) * sin χ = 0 := by
    field_simp
  have hpartner := cap_partner_free (ψ := sin) (ψ1 := cos)
    (ψ2 := -sin χ) hs (Real.hasDerivAt_sin χ) (Real.hasDerivAt_cos χ)
  refine ⟨hzero, ?_, by norm_num, by norm_num⟩
  linarith [hpartner]

/-- 種類：組立て定理（質量の符号の入れ替わりとゼロモードの山）。
    強さ：実関数 cos χ/sin χ と sin χ についての主張。赤道が
    接合の球面であることの同定は型に含めない。
    仮定：なし。
    結論：0 < χ < π/2 では cos χ/sin χ は正、π/2 < χ < π では
    負、χ = π/2 では 0 である。0 < χ < π では sin χ は正で
    1 以下であり、sin(π/2) = 1 である。 -/
theorem mass_sign_change_and_peak :
    (∀ χ : ℝ, 0 < χ → χ < π / 2 → 0 < cos χ / sin χ)
      ∧ (∀ χ : ℝ, π / 2 < χ → χ < π → cos χ / sin χ < 0)
      ∧ cos (π / 2) / sin (π / 2) = 0
      ∧ (∀ χ : ℝ, 0 < χ → χ < π → 0 < sin χ ∧ sin χ ≤ 1)
      ∧ sin (π / 2) = 1 := by
  have hpi : 0 < π := Real.pi_pos
  refine ⟨fun χ h0 h1 => ?_, fun χ h1 h2 => ?_, ?_,
    fun χ h0 h1 => ⟨Real.sin_pos_of_pos_of_lt_pi h0 h1,
      le_trans (le_abs_self _) (Real.abs_sin_le_one χ)⟩,
    Real.sin_pi_div_two⟩
  · exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
      (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
  · have hcos : cos χ < 0 := by
      have h : 0 < cos (π - χ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.cos_pi_sub] at h
      linarith
    exact div_neg_of_neg_of_pos hcos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2)
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- 種類：組立て定理（質量 W/r の帽子と首での値と符号）。
    強さ：実数 W、r についての主張。W と r が幾何の量である
    こと、縮約の規格化は型に含めない。
    仮定：各結論の前に置く。
    結論：W = 0、r ≠ 0 なら W/r = 0 であり、r > 0 なら W/r の
    符号は W の符号と一致する。帽子で W = cos χ、r = sin χ と
    置けば質量は cot χ、首で W = 0 と置けば質量は 0 になる。 -/
theorem mass_W_over_r_sign :
    (∀ r : ℝ, r ≠ 0 → (0 : ℝ) / r = 0)
      ∧ (∀ W r : ℝ, 0 < r → (0 < W / r ↔ 0 < W)
          ∧ (W / r < 0 ↔ W < 0) ∧ (W / r = 0 ↔ W = 0)) := by
  refine ⟨fun r _ => zero_div r, fun W r hr => ?_⟩
  exact ⟨div_pos_iff_of_pos_right hr, by
    constructor
    · intro h
      by_contra hW
      push_neg at hW
      exact absurd (div_nonneg hW hr.le) (not_le_of_gt h)
    · intro h
      exact div_neg_of_neg_of_pos h hr, by
    constructor
    · intro h
      rcases div_eq_zero_iff.mp h with h1 | h1
      · exact h1
      · exact absurd h1 (ne_of_gt hr)
    · intro h
      rw [h, zero_div]⟩

/-- 種類：組立て定理（首のゼロモードと塔のエネルギー）。
    強さ：質量が 0 であることを置いた上での実関数の主張。
    首で W = 0 であることの同定は型に含めない。
    仮定：なし。c、x、k、E は実数である。
    結論：定数 c は (−∂ + 0)c = 0 をみたし、相方の固有値の式は
    k² であり、E² = k² − 1 かつ k = 2 なら E = √3 または
    E = −√3 である。 -/
theorem neck_zero_mode_and_energy (c x k E : ℝ) :
    HasDerivAt (fun _ : ℝ => c) (0 * c) x
      ∧ -(-(k ^ 2) * c) + (0 : ℝ) * c = k ^ 2 * c
      ∧ (E ^ 2 = k ^ 2 - 1 → k = 2 → E = Real.sqrt 3 ∨ E = -Real.sqrt 3) := by
  refine ⟨CFT.FER.fer_zero_mode_neck c x, by ring, fun hE hk => ?_⟩
  rw [hk] at hE
  have hsq : E ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith [hE]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end CFT.CapDiracPartner
