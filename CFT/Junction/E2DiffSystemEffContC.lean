import CFT.Junction.E2DiffSystemEffContA

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第12段 (E2-2c-12) の前半の続き (2026-11-23 日中): 実効係数行列の連続性。

  係数行列 A・B・C の連続性 (`CFT.Junction.E2DiffSystemCoeffCont`) のもとで、
  実効係数行列 A'・B'・C' の各成分は (u, v) について連続。
  1 ファイルの elaboration のメモリを抑えるため、係数側とは別モジュールに
  分ける (2c-9 の分割と同じ流儀)。

  証明の方針 (2026-11-23 日中、項モードへの書き直し): 行の等式は
  `Matrix.cons_val_zero/one/two`・`Matrix.head_cons`・`Matrix.tail_cons`
  の項モードの合成で示す。simp 式の版は 1 本あたり user CPU 約 2 分 19 秒
  かかり、5 本重なると OOM (exit 137) した。項モードの証明項は小さく、
  A' 側は 6 定理で user CPU 約 6 秒・実時間約 1 分 18 秒でビルドが通る
  (切り分け用プローブで確認)。連続性の組立ては係数の連続性からの
  合成 (`Continuous.add`・`Continuous.mul`) で、行の等式による書き換え
  (`rw`) で組み立てる。因子の連続性は A 側の `e2_diff_factor_cont` を使う。
-/

/- 分割の記録 (2026-11-23 日中): 1 ファイル版 `CFT.Junction.E2DiffSystemEffCont`
  (定理 19 件) は `lake build` で OOM (exit 137、8分32秒) したため、
  A'/B'/C' を別モジュールに分けた。項モードへの書き直し (2026-11-23 日中)
  で OOM の主因は行の等式の simp による展開と判明し、行の等式をすべて
  項モードに書き直した。C' の組立てはこのファイルに残す。
-/

open Real Set

namespace CFT.E2

/-- 実効行列 C' の行 0 は係数行列 C の行 0 そのもの。 -/
theorem e2DiffEffC_row0 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 0 = e2DiffCoeffC F 0 :=
  Matrix.cons_val_zero _ _

/-- 実効行列 C' の行 1 は係数行列 C の行 1 そのもの。 -/
theorem e2DiffEffC_row1 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 1 = e2DiffCoeffC F 1 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 実効行列 C' の行 2 (3 成分の行)。 -/
theorem e2DiffEffC_row2 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 2 = ![fun u v => (-2 * F.Om u v / F.r u v) * e2DiffCoeffC F 0 0 u v,
      fun _ _ => 0,
      fun u v => e2DiffCoeffC F 2 2 u v] :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 実効行列 C' の行 2・列 0: (−2·Om/r)·C 0 0。 -/
theorem e2DiffEffC_row2_col0 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 2 0 = fun u v => (-2 * F.Om u v / F.r u v)
      * e2DiffCoeffC F 0 0 u v :=
  (congrFun (e2DiffEffC_row2 F) 0).trans (Matrix.cons_val_zero _ _)

/-- 実効行列 C' の行 2・列 1 は 0。 -/
theorem e2DiffEffC_row2_col1 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 2 1 = fun _ _ => (0 : ℝ) :=
  (congrFun (e2DiffEffC_row2 F) 1).trans
    ((Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _))

/-- 実効行列 C' の行 2・列 2 は C 2 2 そのもの。 -/
theorem e2DiffEffC_row2_col2 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffC F 2 2 = e2DiffCoeffC F 2 2 :=
  (congrFun (e2DiffEffC_row2 F) 2).trans
    ((Matrix.cons_val_two _ _).trans
      ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _)))

/-- 実効係数行列 C' の各成分の連続性。行 0・1 は元の行列と同じで、
    行 2 は j = 0 で (−2·Om/r)·C 0 0、j = 2 で C 2 2、その他は 0。
    (注意: 2c-8 の C 2 0 = −2·Om/r は duv 0 の係数であって
    dv 0 の係数ではないので、実効行列では置き換わる。) -/
theorem e2_diff_effC_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    ∀ i j, Continuous (Function.uncurry (e2DiffEffC F i j)) := by
  have hfac := e2_diff_factor_cont hreg
  apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
    first
      | (rw [e2DiffEffC_row0]
         exact e2_diff_coeffC_cont hreg 0 _)
      | (rw [e2DiffEffC_row1]
         exact e2_diff_coeffC_cont hreg 1 _)
      | (rw [e2DiffEffC_row2_col0]
         exact hfac.mul (e2_diff_coeffC_cont hreg 0 0))
      | (rw [e2DiffEffC_row2_col1]
         exact continuous_const)
      | (rw [e2DiffEffC_row2_col2]
         exact e2_diff_coeffC_cont hreg 2 2)

end CFT.E2
