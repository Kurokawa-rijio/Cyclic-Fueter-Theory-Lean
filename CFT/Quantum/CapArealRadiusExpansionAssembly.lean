/-
  帽子の面積半径と膨張、波面の上の周辺的な捕捉の組立て。

  スケール因子 a = ℓ cos η の帽子で面積半径は
  R(η, χ) = ℓ cos η sin χ である。ヌル方向 ∂η ± ∂χ に沿った
  対数微分 (∂ηR ± ∂χR)/R は cot χ − tan η と
  −cot χ − tan η になる。0 < η < π/2 の各時刻で、波面
  χ + η = π/2 の内側では外向きの量は正で内向きの量は負であり、
  波面の上でのみ外向きの量が消えて周辺的に捕捉され、それは
  崩壊 η = π/2 の前にある。外向きの量の符号は χ + η と π/2 の
  大小で完全に決まる。
-/
import CFT.Quantum.XISignEqualityClassification

open Real

namespace CFT.CapExpansion

/-- 種類：組立て定理（面積半径の偏微分と、ヌル方向の対数微分が
    膨張の式に一致することの合成）。
    強さ：R(η, χ) = ℓ cos η sin χ についての実関数の主張。
    θ± は (∂ηR ± ∂χR)/R の形で与える。計量のヌル膨張との
    比例係数、首の球での θ± = 0 の同定、厳密に捕捉された球の
    存在は型に含めない。
    仮定：ℓ ≠ 0、cos η ≠ 0、sin χ ≠ 0。
    結論：∂ηR = −ℓ sin η sin χ、∂χR = ℓ cos η cos χ であり、
    (∂χR + ∂ηR)/R = cot χ − tan η、
    (−∂χR + ∂ηR)/R = −cot χ − tan η である。 -/
theorem cap_areal_radius_expansion_ratios (l η χ : ℝ)
    (hl : l ≠ 0) (hη : cos η ≠ 0) (hχ : sin χ ≠ 0) :
    HasDerivAt (fun s => l * cos s * sin χ) (l * (-sin η) * sin χ) η ∧
    HasDerivAt (fun s => l * cos η * sin s) ((l * cos η) * cos χ) χ ∧
    ((l * cos η) * cos χ + l * (-sin η) * sin χ) / (l * cos η * sin χ)
      = cos χ / sin χ - sin η / cos η ∧
    (-((l * cos η) * cos χ) + l * (-sin η) * sin χ) / (l * cos η * sin χ)
      = -(cos χ / sin χ) - sin η / cos η := by
  refine ⟨((Real.hasDerivAt_cos η).const_mul l).mul_const (sin χ),
    (Real.hasDerivAt_sin χ).const_mul (l * cos η), ?_, ?_⟩ <;>
    field_simp [hl, hη, hχ] <;> ring

/-- 種類：組立て定理（面積半径からの膨張の式、膨張の符号の
    三分類、波面の内側で捕捉がないこと、波面での周辺的な捕捉と
    その一意性の合成）。
    強さ：0 < η < π/2 の各時刻についての主張。θ± は面積半径の
    ヌル方向の対数微分 (∂ηR ± ∂χR)/R として与える。計量の
    ヌル膨張との比例係数、首の球での θ± = 0 の同定、厳密に
    捕捉された球（θ₊ < 0）の存在は型に含めない。
    仮定：0 < η < π/2、ℓ ≠ 0。
    結論：0 < χ < π/2 では膨張の式と符号の三分類が成り立ち
    内向きの量は常に負であり、波面の内側では捕捉がなく、波面
    χ = π/2 − η の上では周辺的に捕捉され、θ₊ = 0 になるのは
    波面の上だけであり、波面は崩壊 η = π/2 の前にある。 -/
theorem xi3_marginally_trapped_front_before_collapse (η l : ℝ)
    (hη : 0 < η) (hη2 : η < π / 2) (hl : l ≠ 0) :
    (∀ χ : ℝ, 0 < χ → χ < π / 2 →
      HasDerivAt (fun s => l * cos s * sin χ) (l * (-sin η) * sin χ) η ∧
      HasDerivAt (fun s => l * cos η * sin s) ((l * cos η) * cos χ) χ ∧
      ((l * cos η) * cos χ + l * (-sin η) * sin χ) / (l * cos η * sin χ)
        = cos χ / sin χ - sin η / cos η ∧
      (-((l * cos η) * cos χ) + l * (-sin η) * sin χ)
          / (l * cos η * sin χ)
        = -(cos χ / sin χ) - sin η / cos η ∧
      (0 < cos χ / sin χ - sin η / cos η ↔ χ + η < π / 2) ∧
      (cos χ / sin χ - sin η / cos η = 0 ↔ χ + η = π / 2) ∧
      (cos χ / sin χ - sin η / cos η < 0 ↔ π / 2 < χ + η) ∧
      -(cos χ / sin χ) - sin η / cos η < 0) ∧
    (∀ χ : ℝ, 0 < χ → χ + η < π / 2 →
      0 < cos χ / sin χ - sin η / cos η ∧
      -(cos χ / sin χ) - sin η / cos η < 0) ∧
    (cos (π / 2 - η) / sin (π / 2 - η) - sin η / cos η = 0 ∧
      -(cos (π / 2 - η) / sin (π / 2 - η)) - sin η / cos η < 0) ∧
    (∀ χ : ℝ, 0 < χ → χ < π / 2 →
      cos χ / sin χ - sin η / cos η = 0 → χ + η = π / 2) ∧
    π / 2 - η + η = π / 2 ∧ η < π / 2 := by
  obtain ⟨-, hcap, hfront, huniq, -⟩ :=
    CFT.XI3Assembly.xi3_marginal_at_front_and_neck η l 0 hη hη2 hl
  have hcos : cos η ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη2⟩).ne'
  refine ⟨fun χ hχ hχ2 => ?_, hcap, hfront, huniq, by ring, hη2⟩
  have hsin : sin χ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hχ (by linarith [Real.pi_pos])).ne'
  obtain ⟨h1, h2, h3, h4⟩ :=
    cap_areal_radius_expansion_ratios l η χ hl hcos hsin
  obtain ⟨h5, h6, h7, h8⟩ :=
    CFT.XISignEquality.xi3_expansion_sign_trichotomy χ η hχ hχ2 hη hη2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end CFT.CapExpansion
