/-
  計量の場から作る jet：座標の関数としての計量 g(y)、逆行列の場 gi(y) から、偏微分を実際の微分
  （ほかの座標を止めた 1 変数の `deriv`）で取り、`CFT.Classical.MetricJet` を作る。
  Ricci テンソル・Einstein テンソルは `ricciOf`・`einsteinOf` による。
-/
import CFT.Geometry.DiagonalMetricCurvature

namespace CFT.NullSplit

open CFT.DiagonalMetricCurvature

/-- 偏微分 ∂_e F（定義）：e 番目以外の座標を止めた 1 変数関数の微分 -/
noncomputable def pd (e : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun τ => F (Function.update x e τ)) (x e)

/-- 補題（軽）：定数の偏微分は 0 -/
theorem pd_const (e : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : pd e (fun _ => c) x = 0 :=
  deriv_const _ _

/-- 補題（軽）：線の上での偏微分は、線に制限した関数の微分 -/
theorem pd_line (e : Fin 4) (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (τ : ℝ) :
    pd e F (Function.update x e τ) = deriv (fun σ => F (Function.update x e σ)) τ := by
  simp only [pd, Function.update_idem, Function.update_self]

/-- 補題（軽）：x を通る線は、x e の値で x に戻る -/
theorem line_self (e : Fin 4) (x : Fin 4 → ℝ) : Function.update x e (x e) = x :=
  Function.update_eq_self e x

/-- 計量の場の jet（定義）：点 x での g^{-1} の値と、g、g^{-1} の実際の偏微分 -/
noncomputable def fieldJet (g gi : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ y a b, g y a b = g y b a) (x : Fin 4 → ℝ) : CFT.Classical.MetricJet 4 where
  ginv := gi x
  dginv := fun c a b => pd c (fun y => gi y a b) x
  dg := fun c a b => pd c (fun y => g y a b) x
  ddg := fun e c a b => pd e (pd c (fun y => g y a b)) x
  dg_symm := fun c a b => congrArg (fun F => pd c F x) (funext fun y => hs y a b)
  ddg_symm := fun e c a b => congrArg (fun F => pd e (pd c F) x) (funext fun y => hs y a b)

/-- 計量の場の Ricci テンソル（定義） -/
noncomputable def ricF (g gi : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ y a b, g y a b = g y b a) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ricciOf (fieldJet g gi hs x).chr2 (fieldJet g gi hs x).dchr2

/-- 計量の場の Einstein テンソル G_ij = R_ij − ½ g_ij R（定義） -/
noncomputable def einF (g gi : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ y a b, g y a b = g y b a) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (g x) (gi x) (fieldJet g gi hs x).chr2 (fieldJet g gi hs x).dchr2

/-- 補題（軽）：G_ij = R_ij − ½ g_ij R を `ricF` で書いた形 -/
theorem einF_eq (g gi : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ y a b, g y a b = g y b a) (x : Fin 4 → ℝ) (i j : Fin 4) :
    einF g gi hs x i j
      = ricF g gi hs x i j - 1 / 2 * g x i j * scalarOf (gi x) (ricF g gi hs x) := rfl

end CFT.NullSplit
