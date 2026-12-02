import CFT.Junction.E2DiffSystemLipschitz

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第12段 (E2-2c-12) の前半 (2026-11-23 日中): 係数の連続性。

  背景場の正則性 `E2BackgroundReg` (値と 1 階・混合微分が連続し、
  r, Om が消えないこと) のもとで、係数行列 A・B・C の各成分は
  (u, v) について連続。実効係数行列 A'・B'・C' の連続性は別モジュール
  (`CFT.Junction.E2DiffSystemEffCont`) に分ける (1 ファイルの
  elaboration のメモリを抑えるため。2c-9 の分割と同じ流儀)。
  適用パートは `CFT.Junction.E2DiffSystemApply`。
-/

open Real Set

namespace CFT.E2

/-- 背景場の正則性: 値と 1 階・混合微分が (u, v) について連続で、
    r, Om がどこでも消えないこと。係数の連続性の橋の仮定。
    (係数に現れるのは r, W, Om の値と Du/Dv r, Du/Dv Om, Duv r のみで、
    W の微分は現れない。) -/
def E2BackgroundReg (F : CFT.Wedge.WedgeFields) : Prop :=
  Continuous (Function.uncurry F.r)
    ∧ Continuous (Function.uncurry F.W)
    ∧ Continuous (Function.uncurry F.Om)
    ∧ Continuous (Function.uncurry (CFT.Wedge.Du F.r))
    ∧ Continuous (Function.uncurry (CFT.Wedge.Dv F.r))
    ∧ Continuous (Function.uncurry (CFT.Wedge.Du F.Om))
    ∧ Continuous (Function.uncurry (CFT.Wedge.Dv F.Om))
    ∧ Continuous (Function.uncurry (CFT.Wedge.Duv F.r))
    ∧ (∀ u v, F.r u v ≠ 0)
    ∧ (∀ u v, F.Om u v ≠ 0)

/-- 係数行列 A の各成分の連続性 (背景場の正則性から)。 -/
theorem e2_diff_coeffA_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    ∀ i j, Continuous (Function.uncurry (e2DiffCoeffA F i j)) := by
  obtain ⟨hr, hW, hOm, hDu_r, hDv_r, hDu_Om, hDv_Om, hDuv_r, hr0, hOm0⟩ := hreg
  apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
    simp only [e2DiffCoeffA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    fun_prop (disch := (first
      | exact fun p => pow_ne_zero _ (hr0 p.1 p.2)
      | exact fun p => pow_ne_zero _ (hOm0 p.1 p.2)
      | exact fun p => hr0 p.1 p.2
      | exact fun p => hOm0 p.1 p.2
      | exact fun _ => two_ne_zero
      | norm_num
      | assumption))

/-- 係数行列 B の各成分の連続性 (背景場の正則性から)。 -/
theorem e2_diff_coeffB_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    ∀ i j, Continuous (Function.uncurry (e2DiffCoeffB F i j)) := by
  obtain ⟨hr, hW, hOm, hDu_r, hDv_r, hDu_Om, hDv_Om, hDuv_r, hr0, hOm0⟩ := hreg
  apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
    simp only [e2DiffCoeffB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    fun_prop (disch := (first
      | exact fun p => pow_ne_zero _ (hr0 p.1 p.2)
      | exact fun p => pow_ne_zero _ (hOm0 p.1 p.2)
      | exact fun p => hr0 p.1 p.2
      | exact fun p => hOm0 p.1 p.2
      | exact fun _ => two_ne_zero
      | norm_num
      | assumption))

/-- 係数行列 C の各成分の連続性 (背景場の正則性から)。 -/
theorem e2_diff_coeffC_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) :
    ∀ i j, Continuous (Function.uncurry (e2DiffCoeffC F i j)) := by
  obtain ⟨hr, hW, hOm, hDu_r, hDv_r, hDu_Om, hDv_Om, hDuv_r, hr0, hOm0⟩ := hreg
  apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
    simp only [e2DiffCoeffC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    fun_prop (disch := (first
      | exact fun p => pow_ne_zero _ (hr0 p.1 p.2)
      | exact fun p => pow_ne_zero _ (hOm0 p.1 p.2)
      | exact fun p => hr0 p.1 p.2
      | exact fun p => hOm0 p.1 p.2
      | exact fun _ => two_ne_zero
      | norm_num
      | assumption))

end CFT.E2
