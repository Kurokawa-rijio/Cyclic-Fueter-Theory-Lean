/-
  帽子の自己双対接続の係数 c = 1 + iȧ の曲率の係数、Friedmann の式、
  位相と大きさの組立て

  一般の膨張率 ȧ に対して曲率の係数 c² − 2c は −|c|² に等しく実数で
  あり、Friedmann の式 ȧ² + 1 = (8πG/3)ρa² のもとで |c|² はその
  右辺に等しい。帽子 a = ℓ cos η、ȧ = −tan η では c cos η = e^{−iη}
  であり、η ∈ (−π/2, π/2) では arg c = −η、|c| = ℓ/a である。
  ρ = 3/(2g²a⁴) と ℓ² = 4πG/g² のもとで Friedmann の式の右辺は
  ℓ²/a² に一致する。
-/
import CFT.Quantum.QG8ClassicalLimit
import CFT.Unification.ClaimAssemblyXIXII

namespace CFT.SelfDualCapAssembly

/-- 種類：組立て定理（曲率の係数と大きさの二乗の一致）。
    強さ：複素数の等式。接続が A = cσ の形であることと、曲率が
    c² − 2c を係数にもつことの導出は型に含めない。
    仮定：なし。ȧ は実数。
    結論：c = 1 + iȧ に対して c² − 2c = −|c|² であり、とくに
    曲率の係数は実数である。 -/
theorem xii3_curvature_eq_neg_normSq (ad : ℝ) :
    (1 + Complex.I * (ad : ℂ)) ^ 2 - 2 * (1 + Complex.I * (ad : ℂ))
      = -((Complex.normSq (1 + Complex.I * (ad : ℂ)) : ℝ) : ℂ) := by
  rw [CFT.SelfDual.curvature_real, CFT.SelfDual.norm_c]

/-- 種類：組立て定理（帽子の自己双対接続の見出しの連言）。
    強さ：複素数と実数の等式の連言。自己双対接続 A = Γ + iK への
    同定、Γ が回転、K がブーストであることの同定、曲率が
    c² − 2c を係数にもつことの導出、自己双対の変数での拘束が
    通常の拘束と同値であることは型に含めない。帽子の密度
    ρ = 3/(2g²a⁴) と ℓ² = 4πG/g² は入力とする。
    仮定：g ≠ 0、ℓ ≠ 0、η ∈ (−π/2, π/2)、ℓ² = 4πG/g²。
    結論：一般の ȧ で c² − 2c = −|c|² であり、Friedmann の式
    ȧ² + 1 = (8πG/3)ρa² から |c|² と −(c² − 2c) がその右辺に
    等しいことが従う。帽子では c = 1 − i tan η が
    c cos η = e^{−iη}、arg c = −η、|c|² = ℓ²/a²、|c| = ℓ/a を
    みたし、Friedmann の式の右辺は ℓ²/a² に等しく、ȧ² + 1 が
    その右辺に等しい。 -/
theorem xii3_cap_selfdual_headline (G g l η ρ a ad : ℝ)
    (hg : g ≠ 0) (hl : l ≠ 0)
    (hη : η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hl2 : l ^ 2 = 4 * Real.pi * G / g ^ 2) :
    (1 + Complex.I * (ad : ℂ)) ^ 2 - 2 * (1 + Complex.I * (ad : ℂ))
        = -((Complex.normSq (1 + Complex.I * (ad : ℂ)) : ℝ) : ℂ)
      ∧ (ad ^ 2 + 1 = 8 * Real.pi * G / 3 * ρ * a ^ 2 →
          Complex.normSq (1 + Complex.I * (ad : ℂ))
            = 8 * Real.pi * G / 3 * ρ * a ^ 2
          ∧ -((1 + Complex.I * (ad : ℂ)) ^ 2
              - 2 * (1 + Complex.I * (ad : ℂ)))
            = ((8 * Real.pi * G / 3 * ρ * a ^ 2 : ℝ) : ℂ))
      ∧ (1 + Complex.I * ((-(Real.sin η / Real.cos η) : ℝ) : ℂ))
            * (Real.cos η : ℂ)
          = Complex.exp (-(η : ℂ) * Complex.I)
      ∧ Complex.arg
            (1 + Complex.I * ((-(Real.sin η / Real.cos η) : ℝ) : ℂ))
          = -η
      ∧ Complex.normSq
            (1 + Complex.I * (-(Real.sin η / Real.cos η) : ℝ))
          = l ^ 2 / (l * Real.cos η) ^ 2
      ∧ Complex.abs
            (1 + Complex.I * ((-(Real.sin η / Real.cos η) : ℝ) : ℂ))
          = l / (l * Real.cos η)
      ∧ 8 * Real.pi * G / 3 * (3 / (2 * g ^ 2 * (l * Real.cos η) ^ 4))
            * (l * Real.cos η) ^ 2
          = l ^ 2 / (l * Real.cos η) ^ 2
      ∧ (-(Real.sin η / Real.cos η)) ^ 2 + 1
          = 8 * Real.pi * G / 3 * (3 / (2 * g ^ 2 * (l * Real.cos η) ^ 4))
            * (l * Real.cos η) ^ 2 := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  have hcap := CFT.ClaimAssemblyXIXII.xii3_cap_selfdual_phase_modulus
    G g l η hg hl hcos.ne' hl2
  have hc_eq : (1 + Complex.I * ((-(Real.sin η / Real.cos η) : ℝ) : ℂ))
      = CFT.QG8.qg8c η := by
    unfold CFT.QG8.qg8c
    rw [Real.tan_eq_sin_div_cos]
    push_cast
    ring
  refine ⟨xii3_curvature_eq_neg_normSq ad, ?_, hcap.2.2.1, ?_,
    hcap.2.2.2.1, ?_, hcap.2.2.2.2.2.1, hcap.2.2.2.2.2.2⟩
  · intro hfr
    have h := CFT.SelfDual.friedmann_selfdual G ρ a ad hfr
    exact ⟨h.2, h.1⟩
  · rw [hc_eq]
    exact CFT.QG8.qg8c_arg η hη
  · rw [hc_eq, CFT.QG8.qg8c_abs η hcos]
    exact (div_eq_div_iff hcos.ne' (mul_ne_zero hl hcos.ne')).mpr (by ring)

end CFT.SelfDualCapAssembly
