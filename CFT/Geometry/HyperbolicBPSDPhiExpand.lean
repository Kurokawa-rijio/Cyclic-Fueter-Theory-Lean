/-
  I.7 の小命題 (b3)：BPS 方程式で使う dΦ（`CFT.AlphaCompleteC.dPhi`）を Pauli 行列の成分に展開する。
    dΦ_k = Σ_j (−i/2)(δ_jk iE − p_j p_k iE³) σ_j
  実の p、iE = 1/E のとき、σ_j の係数 (−i/2)(δ_jk/E − p_j p_k/E³) は、Φ の係数 (−i/2) p_j/E の
  p_k 方向の偏微分に等しい（`CFT.BPSDeriv.p_over_E_deriv`（j = k）、`pj_over_E_deriv`（j ≠ k））。
-/
import CFT.Geometry.HyperbolicBPSMonopole
import Mathlib.Tactic.Module

open Matrix CFT.AlphaI_AW CFT.AlphaCompleteC

namespace CFT.BPSDPhi

/-- I.7 (b3)（計算・中）：dΦ_k = Σ_j (−i/2)(δ_jk iE − p_j p_k iE³) σ_j。仮定なし -/
theorem dPhi_expand (iE : ℂ) (p : Fin 3 → ℂ) (k : Fin 3) :
    dPhi iE p k = ∑ j, ((-Complex.I / 2) * ((if j = k then iE else 0) - p j * p k * iE ^ 3)) • σ j := by
  fin_cases k <;> simp only [dPhi, sd, Fin.sum_univ_three] <;>
    first
      | module
      | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false,
          reduceIte, Fin.reduceEq]; module)
      | (simp; module)
      | (norm_num; module)

end CFT.BPSDPhi
