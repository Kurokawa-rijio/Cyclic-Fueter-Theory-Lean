/-
  II.1 の小命題 (a2)：`CFT.Action.de`（枠の外微分のジェットの値）が実際の微分であること。

  枠 e^s = ds、e^θ = r(s) dθ、e^φ = r(s) sinθ dφ。(de^a)_{ij} = ∂_i e^a_j − ∂_j e^a_i の非零成分は
    (de^θ)_{sθ} = ∂_s r = r′、(de^φ)_{sφ} = ∂_s(r sinθ) = r′ sinθ、(de^φ)_{θφ} = ∂_θ(r sinθ) = r cosθ
  （e^θ_s = e^φ_s = e^φ_θ = 0 は定数なのでその微分は 0）。これを実関数の微分で確かめる。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.SpinFrameDeriv

/-- II.1 (a2)（計算・軽）：枠の成分の偏微分。
    ∂_s(r(s)) = r′、∂_s(r(s) sinθ) = r′ sinθ、∂_θ(r sinθ) = r cosθ。仮定：r は s で微分可能（微分 r′） -/
theorem frame_derivatives (r : ℝ → ℝ) (rp s θ : ℝ) (h : HasDerivAt r rp s) :
    HasDerivAt (fun s => r s) rp s
      ∧ HasDerivAt (fun s => r s * Real.sin θ) (rp * Real.sin θ) s
      ∧ HasDerivAt (fun θ => r s * Real.sin θ) (r s * Real.cos θ) θ :=
  ⟨h, h.mul_const _, (Real.hasDerivAt_sin θ).const_mul _⟩

end CFT.SpinFrameDeriv
