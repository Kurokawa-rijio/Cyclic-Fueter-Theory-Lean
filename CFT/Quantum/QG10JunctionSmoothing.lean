/-
  QG10 つなぎ目の量子的な平滑化・第1段 (QG10-1) :
  期待値のレベルでの平滑化

  命題帳 QG10: 滑らかな一つの形 — C¹ のつなぎ目を量子論で滑らかにする
  （条件5）。足場は RootJunctionJump と QG7c。

  古典のつなぎ目 (RootJunctionJump): 帽子と首は接合で r と r′ は連続
  (C¹) だが r″ は跳ぶ。接合の点 (r, r′) = (ℓ, 0) では拘束をみたす r″ は
  ちょうど二つ、r″ = 0 (首) と r″ = −1/ℓ (帽子) だけ
  (`junction_two_values`) で、帽子と首の厳密解を
  一点で貼る限り C² の接合はない (`no_C2_junction`)。W ≠ r′ を許せば、古典の
  初期データのままでも滑らかにできる (SmoothDumbbell の exists_smooth_dumbbell)
  ので、量子の平滑化は滑らかさのために必須ではない。
  空間のスカラー曲率 ³R は帽子で 6/ℓ²、首で 2/ℓ² へ跳び
  (`curvature_jump`)、エネルギー密度も 3/(2g²ℓ⁴) から 1/(2g²ℓ⁴) へ
  跳ぶ (`stress_jump`)。跳びの大きさは曲率で 4/ℓ²。

  量子的な平滑化 (この段): 二つの枝の重ね合わせの状態では、観測量の
  期待値は Born 確率 w (帽子の枝の重み) の連続関数になる。
  ⟨³R⟩(w) = w·(6/ℓ²) + (1−w)·(2/ℓ²) = (2+4w)/ℓ² は w = 0 で首の値
  2/ℓ²、w = 1 で帽子の値 6/ℓ² をとり、その間を真に単調に連続に補間する
  (Lipschitz 定数は 4/ℓ²)。すなわち古典の跳びは、期待値のレベルでは
  跳びではなく連続な橋になる。エネルギー密度についても同じ補間が成り
  立つ。w 自体を波束から動的に決めること (QG10-2) と、振幅 e^{−ΔS}
  自体の決定 (QG7c-3) は残る。
  定理 17 件。
-/
import CFT.Junction.RootJunctionJump
import Mathlib.Tactic

namespace CFT.QG10

/-- 二つの枝の重ね合わせにおける空間スカラー曲率 ³R の期待値。
    w は帽子の枝の Born 確率 (w = |a_cap|²)、1 - w は首の枝の確率。 -/
noncomputable def qg10R3Exp (l w : ℝ) : ℝ := w * (6 / l ^ 2) + (1 - w) * (2 / l ^ 2)

/-- 古典の跳びの大きさ: 帽子 6/ℓ² から首 2/ℓ² への跳びは 4/ℓ² -/
theorem qg10_jump_size (l : ℝ) : 6 / l ^ 2 - 2 / l ^ 2 = 4 / l ^ 2 := by
  rw [← sub_div]; norm_num

/-- 期待値の閉形式: ⟨³R⟩(w) = (2 + 4w)/ℓ² -/
theorem qg10_exp_eq (l w : ℝ) : qg10R3Exp l w = (2 + 4 * w) / l ^ 2 := by
  unfold qg10R3Exp
  ring

/-- w = 0 (首だけ) では期待値は首の古典値 2/ℓ² -/
theorem qg10_exp_neck (l : ℝ) : qg10R3Exp l 0 = 2 / l ^ 2 := by
  rw [qg10_exp_eq]; norm_num

/-- w = 1 (帽子だけ) では期待値は帽子の古典値 6/ℓ² -/
theorem qg10_exp_cap (l : ℝ) : qg10R3Exp l 1 = 6 / l ^ 2 := by
  rw [qg10_exp_eq]; norm_num

/-- 期待値は二つの枝の古典値の重みつき和そのもの
    (`curvature_jump` の値を使う) -/
theorem qg10_exp_of_branches (l : ℝ) (hl : l ≠ 0) (w : ℝ) :
    w * CFT.RootJunction.R3 l 0 (-1 / l) + (1 - w) * CFT.RootJunction.R3 l 0 0
      = qg10R3Exp l w := by
  obtain ⟨hcap, hneck⟩ := CFT.RootJunction.curvature_jump l hl
  rw [hcap, hneck]
  rfl

/-- 平滑化の核心: 期待値は重み w について連続 — 古典の跳びは連続な橋になる -/
theorem qg10_exp_continuous (l : ℝ) : Continuous fun w => qg10R3Exp l w := by
  simp only [qg10_exp_eq]
  fun_prop

/-- 期待値の Lipschitz 評価: 跳び 4/ℓ² が重みの区間全体に広がる -/
theorem qg10_exp_lipschitz (l : ℝ) (hl : l ≠ 0) (w₁ w₂ : ℝ) :
    |qg10R3Exp l w₁ - qg10R3Exp l w₂| = (4 / l ^ 2) * |w₁ - w₂| := by
  have hl2 : (0:ℝ) < l ^ 2 := sq_pos_of_ne_zero hl
  rw [qg10_exp_eq, qg10_exp_eq]
  rw [show (2 + 4 * w₁) / l ^ 2 - (2 + 4 * w₂) / l ^ 2 = (4 * (w₁ - w₂)) / l ^ 2 by
    rw [← sub_div]; congr 1; ring]
  rw [abs_div, abs_of_pos hl2, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  ring

/-- 重ね合わせ (0 < w < 1) では期待値は二つの古典値の真の間にある -/
theorem qg10_exp_between (l : ℝ) (hl : 0 < l) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) :
    2 / l ^ 2 < qg10R3Exp l w ∧ qg10R3Exp l w < 6 / l ^ 2 := by
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  rw [qg10_exp_eq]
  constructor
  · rw [div_lt_div_iff_of_pos_right hl2]; linarith
  · rw [div_lt_div_iff_of_pos_right hl2]; linarith

/-- 期待値は重みについて真に単調: 帽子の重みが増えれば ⟨³R⟩ は増える -/
theorem qg10_exp_strictMono (l : ℝ) (hl : 0 < l) : StrictMono fun w => qg10R3Exp l w := by
  intro a b hab
  show qg10R3Exp l a < qg10R3Exp l b
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  rw [qg10_exp_eq, qg10_exp_eq, div_lt_div_iff_of_pos_right hl2]
  linarith

/-- Born 則の形: 二つの枝の確率 w₀ + w₁ = 1 のとき、期待値は w₁ での補間 -/
theorem qg10_exp_born_weights (l : ℝ) (w₀ w₁ : ℝ) (hsum : w₀ + w₁ = 1) :
    w₁ * (6 / l ^ 2) + w₀ * (2 / l ^ 2) = qg10R3Exp l w₁ := by
  have hw₀ : w₀ = 1 - w₁ := by linarith
  rw [hw₀]
  unfold qg10R3Exp
  ring

/-- 平滑化のまとめ: 連続で、両端は二つの古典値 -/
theorem qg10_smoothing_summary (l : ℝ) :
    Continuous (fun w => qg10R3Exp l w) ∧ qg10R3Exp l 0 = 2 / l ^ 2 ∧
      qg10R3Exp l 1 = 6 / l ^ 2 :=
  ⟨qg10_exp_continuous l, qg10_exp_neck l, qg10_exp_cap l⟩

/-- 二つの枝の重ね合わせにおけるエネルギー密度 ρ の期待値。
    帽子の枝の古典値は 3/(2g²ℓ⁴)、首の枝は 1/(2g²ℓ⁴)。 -/
noncomputable def qg10RhoExp (g l w : ℝ) : ℝ :=
  w * (3 / (2 * g ^ 2 * l ^ 4)) + (1 - w) * (1 / (2 * g ^ 2 * l ^ 4))

/-- エネルギー密度の期待値の閉形式: ⟨ρ⟩(w) = (1 + 2w)/(2g²ℓ⁴) -/
theorem qg10_rho_exp_eq (g l w : ℝ) :
    qg10RhoExp g l w = (1 + 2 * w) / (2 * g ^ 2 * l ^ 4) := by
  unfold qg10RhoExp
  ring

/-- w = 0 (首だけ) では期待値は首の古典値 1/(2g²ℓ⁴) -/
theorem qg10_rho_exp_neck (g l : ℝ) : qg10RhoExp g l 0 = 1 / (2 * g ^ 2 * l ^ 4) := by
  rw [qg10_rho_exp_eq]; norm_num

/-- w = 1 (帽子だけ) では期待値は帽子の古典値 3/(2g²ℓ⁴) -/
theorem qg10_rho_exp_cap (g l : ℝ) : qg10RhoExp g l 1 = 3 / (2 * g ^ 2 * l ^ 4) := by
  rw [qg10_rho_exp_eq]; norm_num

/-- エネルギー密度の期待値は `stress_jump` の二つの古典値の重みつき和 -/
theorem qg10_rho_exp_of_stress (g l : ℝ) (hg : g ≠ 0) (hl : l ≠ 0) (w : ℝ) :
    w * CFT.EYM.rho g (Real.cos (Real.pi / 2)) (-(Real.sin (Real.pi / 2)) / l)
        (l * Real.sin (Real.pi / 2))
      + (1 - w) * CFT.EYM.rho g 0 0 l = qg10RhoExp g l w := by
  obtain ⟨s1, -, s3, -⟩ := CFT.RootJunction.stress_jump g l hg hl
  rw [s1, s3]
  rfl

/-- エネルギー密度の期待値も重みについて連続 -/
theorem qg10_rho_exp_continuous (g l : ℝ) : Continuous fun w => qg10RhoExp g l w := by
  simp only [qg10_rho_exp_eq]
  fun_prop

/-- 重ね合わせではエネルギー密度の期待値は二つの古典値の真の間にある -/
theorem qg10_rho_exp_between (g l : ℝ) (hg : g ≠ 0) (hl : 0 < l) (w : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1) :
    1 / (2 * g ^ 2 * l ^ 4) < qg10RhoExp g l w ∧
      qg10RhoExp g l w < 3 / (2 * g ^ 2 * l ^ 4) := by
  have hg2 : (0:ℝ) < g ^ 2 := sq_pos_of_ne_zero hg
  have hD : (0:ℝ) < 2 * g ^ 2 * l ^ 4 := by positivity
  rw [qg10_rho_exp_eq]
  constructor
  · rw [div_lt_div_iff_of_pos_right hD]; linarith
  · rw [div_lt_div_iff_of_pos_right hD]; linarith

end CFT.QG10
