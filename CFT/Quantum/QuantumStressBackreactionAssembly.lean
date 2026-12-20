/-
  共形場の量子応力と半古典的な反作用の組立て

  トレースアノマリーの跡の等式から β が決まり、エネルギー密度の
  X² 係数 κ₂ = 3a_E/(8π²) が正になる。Friedmann 方程式
  X = L/a⁴ + γX²（γ = (8πG/3)ħκ₂）を x = a²X で書くと
  γx² − a²x + L = 0 となり、γ > 0 のもとで実数解の存在は
  4γL ≤ a⁴ と同値で、小さい γ の枝は明示式で与えられる。
-/
import CFT.Quantum.TraceAnomalyFRWDensity

open Real

namespace CFT.QuantumStressAssembly

/-- 種類：組立て定理（アノマリー係数から反作用の枝まで）。
    強さ：跡の等式 β·12uX = −(ħa_E/16π²)·2·12uX は仮定として置く。
    これはトレースアノマリーと ⁽³⁾H の跡 12uX、Euler 密度 24uX を
    合わせた形であり、アノマリーそのものの導出は含まない。
    仮定：ħ > 0、a_E > 0、G > 0、L > 0、a ≠ 0、uX ≠ 0、
    γ = (8πG/3)·ħ·(3a_E/8π²)、4γL ≤ (a²)²。
    結論：β = −ħa_E/(8π²)、κ₂ = 3a_E/(8π²) > 0、γ > 0、
    γx² − a²x + L = 0 の実数解が存在し、小さい枝は
    x = 2L/(a² + √(a⁴ − 4γL)) の形に書ける。 -/
theorem quantum_stress_backreaction (hb aE β u X G L a γ : ℝ)
    (hhb : 0 < hb) (haE : 0 < aE) (hG : 0 < G) (hL : 0 < L) (ha : a ≠ 0)
    (huX : u * X ≠ 0)
    (htrace : β * (12 * u * X) = -(hb * aE / (16 * π ^ 2)) * (2 * (12 * u * X)))
    (hγdef : γ = (8 * π * G / 3) * (hb * (3 * aE / (8 * π ^ 2))))
    (hbound : 4 * γ * L ≤ (a ^ 2) ^ 2) :
    β = -(hb * aE / (8 * π ^ 2)) ∧ 0 < 3 * aE / (8 * π ^ 2) ∧ 0 < γ ∧
      (∃ x : ℝ, γ * x ^ 2 - a ^ 2 * x + L = 0) ∧
      (a ^ 2 - Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) / (2 * γ)
        = 2 * L / (a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 4 * γ * L)) := by
  have hβ := CFT.Anomaly.beta_from_anomaly hb aE β u X huX htrace
  have hκ2 : 0 < 3 * aE / (8 * π ^ 2) :=
    (CFT.Anomaly.kappa2_pos hb aE X hhb haE).2
  have hγ : 0 < γ := by
    rw [hγdef]
    positivity
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hex : ∃ x : ℝ, γ * x ^ 2 - a ^ 2 * x + L = 0 :=
    (CFT.Backreaction.quad_solvable γ (a ^ 2) L hγ0).2 hbound
  have hbranch := CFT.Backreaction.small_branch γ (a ^ 2) L hγ0 hbound
    (sq_pos_of_ne_zero ha)
  exact ⟨hβ, hκ2, hγ, hex, hbranch⟩

end CFT.QuantumStressAssembly
