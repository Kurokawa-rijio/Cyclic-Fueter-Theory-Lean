/-
  命題帳 R2-L19（S ≡ 0 の偶然の排除）への一段：

  **ソース項 S の質量・電荷分解（RN 版）**。`defectSource_rn_eq`
  （`WedgeHorizonDefectSource`）の明示形に、ミスナー–シャープ質量
    m = (r/2)(1 + 2 r_u r_v/Ω)（ゆえに r_u r_v = Ω(m/r − 1/2)）
  を代入すると、S は質量偏差と電荷偏差の線形結合にちょうど分解する：
    S = Ω · [ (K/r)·(m − m₀(r)) + c₁·((1−W²)² − r₊r₋) ],
    K  = 1/(r−r₊)² + 1/(r−r₋)² + g(r)/r,
    c₁ = −2/r⁴ − g(r)/(2r³),
    m₀(r) = (r₊+r₋)/2 − r₊r₋/(2r)  （参照 RN の質量プロファイル）。
  すなわち S = 0 は、ユーザーの恒等式
    (M − M₀)·A = (Q² − Q₀²)·B
  （M = m、M₀ = m₀(r)、Q² = (1−W²)²、Q₀² = r₊r₋、
   A = Ω·K/r、B = −Ω·c₁ = Ω(2/r⁴ + g/(2r³))）そのものである。
  残余項は恒等的に 0（sympy で照合済み：検証スクリプト）。
-/
import CFT.Spherical.WedgeHorizonDefectSource

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeDefectTransport CFT.WedgeDefectSource CFT.RNLogDeriv

namespace CFT.WedgeDefectMassCharge

/-- S の質量・電荷分解（RN 版）：S は質量偏差 m − m₀(r) と
    電荷偏差 (1−W²)² − r₊r₋ の線形結合に分解する。 -/
theorem defectSource_rn_mass_charge {F : WedgeFields} {rp rm u v : ℝ}
    (hOm : F.Om u v ≠ 0) (hr : F.r u v ≠ 0) (hrp : F.r u v ≠ rp) (hrm : F.r u v ≠ rm) :
    defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) u v =
      F.Om u v * (
        ((1 / (F.r u v - rp) ^ 2 + 1 / (F.r u v - rm) ^ 2
            + rnLogDeriv rp rm (F.r u v) / F.r u v) / F.r u v)
          * ((F.r u v / 2 * (1 + 2 * Du F.r u v * Dv F.r u v / F.Om u v))
              - ((rp + rm) / 2 - rp * rm / (2 * F.r u v)))
        + (-2 / (F.r u v) ^ 4 - rnLogDeriv rp rm (F.r u v) / (2 * (F.r u v) ^ 3))
          * ((1 - (F.W u v) ^ 2) ^ 2 - rp * rm)) := by
  have hrp' : F.r u v - rp ≠ 0 := sub_ne_zero.mpr hrp
  have hrm' : F.r u v - rm ≠ 0 := sub_ne_zero.mpr hrm
  rw [defectSource_rn_eq hr hrp hrm]
  simp only [rnLogDeriv]
  field_simp
  ring

end CFT.WedgeDefectMassCharge
