import CFT.Junction.E2DiffSystemEffContA

/-
  E2-2c-12 (b-asm): 実効係数行列 A' の連続性の組立て（分離版）。
  2026-11-23 日中：`E2DiffSystemEffContA` の単体ビルドが OOM (exit 137)
  したため、行の等式（因子＋5 件、プローブで elaboration 成功を確認）と
  連続性の組立てを分離した。組立ての `<;>` + `first | ...` の組み合わせが
  OOM の容疑者の筆頭。通らなければ 9 個の (i, j) の場合を個別の補題に
  分けること。
-/

open Real Set

namespace CFT.E2

/-- 実効係数行列 A' の各成分の連続性。行 0・1 は元の行列と同じで、
    行 2 は (行 2) + (−2·Om/r)·(行 0)。 -/
theorem e2_diff_effA_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    ∀ i j, Continuous (Function.uncurry (e2DiffEffA F i j)) := by
  have hfac := e2_diff_factor_cont hreg
  apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
    first
      | (rw [e2DiffEffA_row0]
         exact e2_diff_coeffA_cont hreg 0 _)
      | (rw [e2DiffEffA_row1]
         exact e2_diff_coeffA_cont hreg 1 _)
      | (rw [e2DiffEffA_row2_col0]
         exact (e2_diff_coeffA_cont hreg 2 0).add
           (hfac.mul (e2_diff_coeffA_cont hreg 0 0)))
      | (rw [e2DiffEffA_row2_col1]
         exact (e2_diff_coeffA_cont hreg 2 1).add
           (hfac.mul (e2_diff_coeffA_cont hreg 0 1)))
      | (rw [e2DiffEffA_row2_col2]
         exact (e2_diff_coeffA_cont hreg 2 2).add
           (hfac.mul (e2_diff_coeffA_cont hreg 0 2)))

end CFT.E2
