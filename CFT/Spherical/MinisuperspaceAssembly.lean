/-
  ミニ超空間：一様な `Ω` の作用、運動方程式、周期、エネルギー、
  Yang–Mills のエネルギーとの釣り合いを一つの定理にまとめる。

  作用は `S = (3π/4G)∫(Ω² − Ω̇²)dη` の形に置く。帽子
  `Ω = ℓcos η` は運動方程式 `Ω̈ = −Ω` をみたし、エネルギーは
  負の定数 `−(3π/4G)ℓ²` で、Yang–Mills のエネルギー `3π²/g²` との
  釣り合いは `ℓ² = 4πG/g²` と同値である。運動方程式の解はすべて
  `Ω(0)cos η + Ω̇(0)sin η` の形で周期 `2π` をもつ。
-/
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.CapNeckConformalAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral

open Real intervalIntegral

namespace CFT.CapNeckAssembly

/-- ミニ超空間のラグランジアン `(3π/4G)(Ω² − Ω̇²)`。 -/
noncomputable def minisuperspaceLagrangian (G Ω Ωdot : ℝ) : ℝ :=
  (3 * π / (4 * G)) * (Ω ^ 2 - Ωdot ^ 2)

/-- ミニ超空間の作用 `∫(3π/4G)(Ω² − Ω̇²)dη`。 -/
noncomputable def minisuperspaceAction (G : ℝ) (Ω Ωdot : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ η in a..b, minisuperspaceLagrangian G (Ω η) (Ωdot η)

/-- ミニ超空間のエネルギー `Ω̇·∂L/∂Ω̇ − L`、
    `∂L/∂Ω̇ = −(3π/2G)Ω̇`。 -/
noncomputable def minisuperspaceEnergy (G Ω Ωdot : ℝ) : ℝ :=
  Ωdot * (-(3 * π / (2 * G)) * Ωdot) - minisuperspaceLagrangian G Ω Ωdot

/-- エネルギーの表示：`Ω̇·∂L/∂Ω̇ − L = −(3π/4G)(Ω² + Ω̇²)`。
    種類: 定理（計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem minisuperspaceEnergy_eq (G Ω Ωdot : ℝ) :
    minisuperspaceEnergy G Ω Ωdot
      = -(3 * π / (4 * G)) * (Ω ^ 2 + Ωdot ^ 2) := by
  unfold minisuperspaceEnergy minisuperspaceLagrangian
  ring

/-- 種類: 組立て定理（ミニ超空間）。
    強さ: 作用の形 `(3π/4G)∫(Ω² − Ω̇²)dη` は定義として置き
    （共形変換と `S³` 上の積分による導出は含まない）、そこから
    帽子 `Ω = ℓcos η` の運動方程式 `Ω̈ = −Ω`（Euler–Lagrange 方程式の
    成分形を含む）、運動方程式のすべての解の表示と周期 `2π`、
    エネルギーが負の定数 `−(3π/4G)ℓ²` であること、Yang–Mills の
    エネルギー `3π²/g²` との釣り合いが `ℓ² = 4πG/g²` と同値である
    ことを一つの連言として述べる。Yang–Mills のエネルギーの値は
    釣り合いの式の形として現れる入力である。
    仮定: `G > 0`、`g ≠ 0`、`ℓ ≠ 0` -/
theorem xiii6_minisuperspace_assembly (G g l : ℝ) (hG : 0 < G)
    (hg : g ≠ 0) (hl : l ≠ 0) :
    (∀ a b, minisuperspaceAction G (fun η => l * cos η)
        (fun η => -(l * sin η)) a b
      = ∫ η in a..b, (3 * π / (4 * G))
          * ((l * cos η) ^ 2 - (-(l * sin η)) ^ 2))
      ∧ (∀ η, HasDerivAt (fun e => l * cos e) (-(l * sin η)) η
          ∧ HasDerivAt (fun e => -(l * sin e)) (-(l * cos η)) η
          ∧ HasDerivAt (fun e => -(3 * π / (2 * G)) * (-(l * sin e)))
              (-(3 * π / (2 * G)) * (-(l * cos η))) η
          ∧ (3 * π / (2 * G)) * (l * cos η)
              - (-(3 * π / (2 * G)) * (-(l * cos η))) = 0)
      ∧ (∀ (Ω Ωdot : ℝ → ℝ),
          (∀ η, HasDerivAt Ω (Ωdot η) η)
          → (∀ η, HasDerivAt Ωdot (-(Ω η)) η)
          → ∀ η, Ω (η + 2 * π) = Ω η
              ∧ Ω η = Ω 0 * cos η + Ωdot 0 * sin η)
      ∧ (∀ η, minisuperspaceEnergy G (l * cos η) (-(l * sin η))
            = -(3 * π / (4 * G)) * l ^ 2
          ∧ minisuperspaceEnergy G (l * cos η) (-(l * sin η)) < 0)
      ∧ (-(3 * π / (4 * G)) * l ^ 2 + 3 * π ^ 2 / g ^ 2 = 0
          ↔ l ^ 2 = 4 * π * G / g ^ 2) := by
  have hgen : ∀ η, HasDerivAt (fun e => l * cos e) (-(l * sin η)) η
      ∧ HasDerivAt (fun e => -(l * sin e)) (-(l * cos η)) η := by
    intro η
    have h := xiii6_minisuperspace_general G g l 0 η hG.ne' hg
    constructor
    · simpa using h.1
    · simpa using h.2.1
  refine ⟨fun a b => by
      simp [minisuperspaceAction, minisuperspaceLagrangian],
    fun η => ⟨(hgen η).1, (hgen η).2,
      ((hgen η).2).const_mul (-(3 * π / (2 * G))), by ring⟩,
    ?_, ?_, CFT.Conformal.energy_balance G g l hG.ne' hg⟩
  · intro Ω Ωdot hΩ hΩdot η
    have hsol := CFT.OQ.oq_osc_solution hΩ hΩdot
    refine ⟨?_, hsol η⟩
    rw [hsol (η + 2 * π), hsol η]
    exact CFT.Conformal.periodic (Ω 0) (Ωdot 0) η
  · intro η
    have hcap := CFT.Conformal.cap_energy G l η
    have heq : minisuperspaceEnergy G (l * cos η) (-(l * sin η))
        = -(3 * π / (4 * G)) * l ^ 2 := by
      rw [minisuperspaceEnergy_eq]
      linear_combination hcap
    refine ⟨heq, ?_⟩
    rw [heq]
    have hc : 0 < 3 * π / (4 * G) :=
      div_pos (mul_pos (by norm_num) pi_pos) (mul_pos (by norm_num) hG)
    have e : -(3 * π / (4 * G)) * l ^ 2
        = -((3 * π / (4 * G)) * l ^ 2) := by ring
    rw [e]
    exact neg_lt_zero.mpr (mul_pos hc (sq_pos_of_ne_zero hl))

end CFT.CapNeckAssembly
