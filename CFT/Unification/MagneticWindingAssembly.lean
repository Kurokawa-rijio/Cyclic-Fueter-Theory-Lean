/-
  遷移関数の巻き数と磁荷の量子化の組立て

  赤道での遷移関数 `e^{iNφ}` がすべての `φ` で周期 `2π` を
  もつことと、巻き数 `N` が整数であることの同値を示す。
  巻き数と磁荷の同定 `N = 2q` は入力として明示し、そのもとで
  一価性、磁荷の半整数性、Chern 数、北・南の接続の差、曲率
  の形を一つの同値にまとめる。束の大域的な構成と、磁荷が
  物理的な電荷であることの同定は含めない。
-/
import CFT.Unification.MagneticChargeQuantizationAssembly

open Real

namespace CFT.MagneticWinding

/-- 種類：組立て定理（遷移関数の一価性と巻き数の整数性）。
    強さ：赤道の角度 `φ` についての周期性まで。束の遷移関数
    であることの同定は含めない。
    仮定：なし（`N` は任意の実数）。
    結論：すべての `φ` で `e^{iN(φ + 2π)} = e^{iNφ}` である
    ことと、ある整数 `n` について `N = n` であることは同値。 -/
theorem transition_periodic_iff (N : ℝ) :
    (∀ φ : ℝ, Complex.exp (Complex.I * N * (φ + 2 * π))
        = Complex.exp (Complex.I * N * φ))
      ↔ ∃ n : ℤ, N = n := by
  constructor
  · intro h
    apply (CFT.Bundle.dirac_quantization N).mp
    have h0 := h 0
    simpa using h0
  · rintro ⟨n, rfl⟩ φ
    have hone : Complex.exp (Complex.I * (n : ℂ) * (2 * π)) = 1 := by
      have h := (CFT.Bundle.dirac_quantization (n : ℝ)).mpr ⟨n, rfl⟩
      push_cast at h ⊢
      exact h
    have harg : Complex.I * (n : ℂ) * ((φ : ℂ) + 2 * π)
        = Complex.I * (n : ℂ) * (φ : ℂ)
          + Complex.I * (n : ℂ) * (2 * π) := by
      push_cast
      ring
    push_cast
    rw [harg, Complex.exp_add, hone, mul_one]

/-- 種類：組立て定理（接続の差の赤道での積分）。
    強さ：北・南の座標表示の接続の差を赤道で積分する段まで。
    積分が遷移関数の巻き数であることの同定は含めない。
    仮定：なし。
    結論：`(1 / (2π)) ∫₀^{2π} (a_N - a_S) dφ = N`。 -/
theorem connection_difference_integral (N θ : ℝ) :
    (1 / (2 * π))
        * ∫ _φ in (0 : ℝ)..(2 * π),
            (CFT.Bundle.aN N θ - CFT.Bundle.aS N θ)
      = N := by
  rw [CFT.Bundle.dirac_difference, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- 種類：組立て定理（巻き数と磁荷の同定のもとでの量子化）。
    強さ：座標表示の接続と曲率、Chern 数の座標積分まで。
    束の大域的な構成、Yang–Mills 場の分解は含めない。
    仮定：巻き数と磁荷の同定 `N = 2 * q`（入力）。
    結論：遷移関数の一価性は、ある整数 `n` について磁荷が
    `q = n / 2`、巻き数が `N = n`、Chern 数が `n`、北・南の
    接続の差が各点で `n`、曲率が両座標で `(n / 2) sin θ`
    であることと同値。 -/
theorem magnetic_charge_from_winding (q N : ℝ) (hident : N = 2 * q) :
    (∀ φ : ℝ, Complex.exp (Complex.I * N * (φ + 2 * π))
        = Complex.exp (Complex.I * N * φ))
      ↔ ∃ n : ℤ, q = n / 2 ∧ N = n
          ∧ (1 / (2 * π))
              * ((2 * π) * ∫ θ in (0 : ℝ)..π, (2 * q) / 2 * sin θ) = n
          ∧ (∀ θ : ℝ, CFT.Bundle.aN N θ - CFT.Bundle.aS N θ = n)
          ∧ (∀ θ : ℝ, HasDerivAt (CFT.Bundle.aN N)
              ((n : ℝ) / 2 * sin θ) θ)
          ∧ (∀ θ : ℝ, HasDerivAt (CFT.Bundle.aS N)
              ((n : ℝ) / 2 * sin θ) θ) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (transition_periodic_iff N).mp h
    refine ⟨n, by linarith, hn, ?_, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
    · rw [CFT.Bundle.chern_eq_two_q]
      linarith
    · rw [CFT.Bundle.dirac_difference, hn]
    · have hcoeff : (n : ℝ) / 2 * sin θ = N / 2 * sin θ := by rw [hn]
      rw [hcoeff]
      exact CFT.Bundle.curvature_N N θ
    · have hcoeff : (n : ℝ) / 2 * sin θ = N / 2 * sin θ := by rw [hn]
      rw [hcoeff]
      exact CFT.Bundle.curvature_S N θ
  · rintro ⟨n, -, hn, -, -, -, -⟩
    exact (transition_periodic_iff N).mpr ⟨n, hn⟩

/-- 種類：組立て定理（量子化された磁荷の間隔）。
    強さ：半整数であることから従う離散性まで。
    仮定：`q₁`、`q₂` はともに半整数で、互いに異なる。
    結論：`|q₁ - q₂| ≥ 1 / 2`。 -/
theorem magnetic_charge_gap (q₁ q₂ : ℝ)
    (h₁ : ∃ n : ℤ, q₁ = n / 2) (h₂ : ∃ n : ℤ, q₂ = n / 2)
    (hne : q₁ ≠ q₂) :
    1 / 2 ≤ |q₁ - q₂| := by
  obtain ⟨n₁, rfl⟩ := h₁
  obtain ⟨n₂, rfl⟩ := h₂
  have hne' : n₁ ≠ n₂ := by
    intro h
    apply hne
    rw [h]
  have hdiff : (n₁ : ℝ) / 2 - (n₂ : ℝ) / 2 = ((n₁ - n₂ : ℤ) : ℝ) / 2 := by
    push_cast
    ring
  rw [hdiff, abs_div]
  have habs : (1 : ℝ) ≤ |((n₁ - n₂ : ℤ) : ℝ)| := by
    rcases lt_trichotomy (n₁ - n₂) 0 with h | h | h
    · have hle : n₁ - n₂ ≤ -1 := by omega
      rw [abs_of_nonpos (show ((n₁ - n₂ : ℤ) : ℝ) ≤ 0 by exact_mod_cast h.le)]
      have : ((n₁ - n₂ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
      linarith
    · exact absurd (sub_eq_zero.mp h) hne'
    · have hle : 1 ≤ n₁ - n₂ := by omega
      rw [abs_of_nonneg (show (0 : ℝ) ≤ ((n₁ - n₂ : ℤ) : ℝ) by exact_mod_cast h.le)]
      exact_mod_cast hle
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  rw [htwo]
  linarith

end CFT.MagneticWinding
