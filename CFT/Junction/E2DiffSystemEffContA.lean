import CFT.Junction.E2DiffSystemCoeffCont

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第12段 (E2-2c-12) の前半の続き (2026-11-23 日中): 実効係数行列の連続性。

  係数行列 A・B・C の連続性 (`CFT.Junction.E2DiffSystemCoeffCont`) のもとで、
  実効係数行列 A'・B'・C' の各成分は (u, v) について連続。
  1 ファイルの elaboration のメモリを抑えるため、係数側とは別モジュールに
  分ける (2c-9 の分割と同じ流儀)。

  証明の方針 (2026-11-23 日中、項モードへの書き直し): 行の等式は
  `Matrix.cons_val_zero/one/two`・`Matrix.head_cons`・`Matrix.tail_cons`
  の項モードの合成で示す (`simp only [e2DiffEffA, ...]` は使わない)。
  simp 版は 1 本あたり user CPU 約 2 分 19 秒かかり、5 本重なると
  OOM (exit 137) した。項モードの証明項は小さく、6 定理 (因子 + 行の
  等式 5 件) で user CPU 約 6 秒・実時間約 1 分 32 秒でビルドが通る
  (切り分け用プローブ `CFT.Junction.E2EffContProbe` で確認)。
  `cons_val_*` は `rfl` で証明されており、等式の両辺が `vecCons ... 2`
  の形で一致するため、カーネルでの `![...] 2` の簡約も迂回する。
  連続性の組立ては別モジュール `CFT.Junction.E2DiffSystemEffContAAsm`。
  因子の連続性は `Continuous.div` による。
-/

/- 分割の記録 (2026-11-23 日中): 1 ファイル版 `CFT.Junction.E2DiffSystemEffCont`
  (定理 19 件) は `lake build` で OOM (exit 137、8分32秒) したため、
  A'/B'/C' を別モジュールに分けた。切り分けの結果、A' 部分だけの
  切り出し (因子 + 行の等式 5 件 + 連続性の組立て) も `lake env lean`
  で 300 秒の制限内に終わらず (oleans の読み込みだけで約 2 分かかる
  ため切り分けは未確定)、行の等式そのものか組立てのどちらが重いかは
  未確定。次回は A' から単独でビルドし、通らなければ行の等式と
  連続性の組立てをさらに分離すること。
-/

/- 項モードへの書き直しの記録 (2026-11-23 日中): 上記の切り分けで、
  simp 式の行の等式 1 本が user CPU 約 2 分 19 秒かかることが判明し、
  OOM の主因は行の等式の `simp only [e2DiffEffA, ...]` の展開と
  判明した (組立てではない)。そこで行の等式をすべて項モードに書き直し、
  連続性の組立ては `E2DiffSystemEffContAAsm` に分離したままにした。
  分割時に混入した実在のバグ 2 件も修正済み (頭注の開始子欠落、
  `Continuous.const_mul` は存在せず `continuous_const.mul hOm` に
  書き直し)。
-/

open Real Set

namespace CFT.E2

/-- 因子 −2·Om/r の連続性 (背景場の正則性から)。 -/
theorem e2_diff_factor_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    Continuous (fun p : ℝ × ℝ => -2 * F.Om p.1 p.2 / F.r p.1 p.2) := by
  obtain ⟨hr, hW, hOm, hDu_r, hDv_r, hDu_Om, hDv_Om, hDuv_r, hr0, hOm0⟩ := hreg
  have h2 : Continuous (fun p : ℝ × ℝ => (-2 : ℝ) * F.Om p.1 p.2) :=
    continuous_const.mul hOm
  exact h2.div hr (fun p => hr0 p.1 p.2)

/-- 実効行列 A' の行 0 は係数行列 A の行 0 そのもの。 -/
theorem e2DiffEffA_row0 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 0 = e2DiffCoeffA F 0 :=
  Matrix.cons_val_zero _ _

/-- 実効行列 A' の行 1 は係数行列 A の行 1 そのもの。 -/
theorem e2DiffEffA_row1 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 1 = e2DiffCoeffA F 1 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 実効行列 A' の行 2 (3 成分のラムダの行)。 -/
theorem e2DiffEffA_row2 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 2 = ![fun u v => e2DiffCoeffA F 2 0 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 0 u v,
      fun u v => e2DiffCoeffA F 2 1 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 1 u v,
      fun u v => e2DiffCoeffA F 2 2 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 2 u v] :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 実効行列 A' の行 2・列 0: (行 2) + (−2·Om/r)·(行 0)。 -/
theorem e2DiffEffA_row2_col0 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 2 0 = fun u v => e2DiffCoeffA F 2 0 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 0 u v :=
  (congrFun (e2DiffEffA_row2 F) 0).trans (Matrix.cons_val_zero _ _)

/-- 実効行列 A' の行 2・列 1: (行 2) + (−2·Om/r)·(行 0)。 -/
theorem e2DiffEffA_row2_col1 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 2 1 = fun u v => e2DiffCoeffA F 2 1 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 1 u v :=
  (congrFun (e2DiffEffA_row2 F) 1).trans
    ((Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _))

/-- 実効行列 A' の行 2・列 2: (行 2) + (−2·Om/r)·(行 0)。 -/
theorem e2DiffEffA_row2_col2 (F : CFT.Wedge.WedgeFields) :
    e2DiffEffA F 2 2 = fun u v => e2DiffCoeffA F 2 2 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 2 u v :=
  (congrFun (e2DiffEffA_row2 F) 2).trans
    ((Matrix.cons_val_two _ _).trans
      ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _)))

end CFT.E2
