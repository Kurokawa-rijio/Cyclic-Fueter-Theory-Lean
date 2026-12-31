/-
  土台①の 5 段目の適用：台帳の Einstein の 16 成分を、q ∈ S³ の接続から作った四元数の式に書きかえる。

    * `eymFull_quaternion`（XV.1）：`ConformalEinstein.EymFull` ⇔ `QSphere.QEin`
    * `einSync_quaternion`（IX.0）：`ReducedAction.FourDimEYM` の Einstein の 16 成分 ⇔ `QSphere.QEin`
  `QEin` は ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†（d = 0,…,3）で、F と 𝔉 は `SphericalConnection` の接続の曲率。

  断り：この二つは値だけの同値で、C² 級は仮定しない。Yang–Mills の 12 成分は含まない。
  C² 級の関数で、F と 𝔉 を本当の曲率とした形は `SphericalFieldEquations.lean`（`einQ_iff`・`fourDimEYM_quaternion`）。
-/
import CFT.Foundations.SphericalConnection
import CFT.Quantum.ConformalFrameTheorem
import CFT.Quantum.ReducedActionFourDim

namespace CFT.QSphere

open Real CFT.QEinstein CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-! ### 台帳の式への適用 -/

open CFT.ConformalEinstein CFT.TraceKey CFT.DAlembert in
/-- XV.1：帯の上の Einstein–Yang–Mills の 16 成分 `EymFull` ⇔ 四元数の式（N = A = Ω、R = Ω sin χ、κ = 2ℓ²） -/
theorem eymFull_quaternion (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (O0 : Ω p ≠ 0) (r0 : areaR Ω p ≠ 0) (hθ : sin θ ≠ 0) :
    EymFull l Ω W p θ ↔ QEin (2 * l ^ 2) (Ω p) (Ω p) (areaR Ω p) (sin θ) (pE Ω p) (pC Ω p) (pE Ω p) (pC Ω p) (pE (areaR Ω) p) (pC (areaR Ω) p)
      (pCC Ω p) (pEE Ω p) (pEE (areaR Ω) p) (pEC (areaR Ω) p) (pCC (areaR Ω) p) (W p) (pE W p) (pC W p) := by
  rw [← einstein_master O0 O0 r0 hθ (2 * l ^ 2) (cos θ) _ _ _ _ _ _ (pEE Ω p) (pEC Ω p) _ _ (pEC Ω p) (pCC Ω p)]
  unfold EymFull einStrip
  rw [einsteinOf_sphJet (hN := O0) (hA := O0) (hR := r0) (hs := hθ)]

open CFT.DAlembert CFT.ReducedAction in
/-- IX.0：同期座標（N = 1）の Einstein–Yang–Mills の 16 成分 ⇔ 四元数の式（κ = 2ℓ²） -/
theorem einSync_quaternion (l : ℝ) (A R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) (A0 : A p ≠ 0) (R0 : R p ≠ 0) (hθ : sin θ ≠ 0) :
    (∀ i j, einSync A R p θ i j = 2 * l ^ 2 * tymSync A R W p θ i j) ↔
      QEin (2 * l ^ 2) 1 (A p) (R p) (sin θ) 0 0 (pE A p) (pC A p) (pE R p) (pC R p) 0 (pE (pE A) p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p)
        (W p) (pE W p) (pC W p) := by
  rw [← einstein_master one_ne_zero A0 R0 hθ (2 * l ^ 2) (cos θ) _ _ _ _ _ _ 0 0 _ _ (pE (pC A) p) (pC (pC A) p)]
  unfold einSync tymSync
  rw [einsteinOf_sphJet (hN := one_ne_zero) (hA := A0) (hR := R0) (hs := hθ)]

end CFT.QSphere
