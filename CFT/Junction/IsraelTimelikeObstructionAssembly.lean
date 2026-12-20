/-
  Israel 接合の組立て：Gauss の式による殻なし条件の帰結と、
  時間的な管に対する三つの障害の合成

  殻なし接合では管の内部の量と外曲率の比が両側で一致する。
  Gauss の式 `gauss_tube` は法線成分 `G_nn` がちょうどその
  データだけで書けることを述べるので、両側の `G_nn` は等しい。
  一方、帽子と首の具体的な値では、瞬間での法線応力の跳び、
  時間的な管の面積半径、表面の色の流れがそれぞれ 0 にならない。
  したがって三つの殻なし条件は同時には満たせない。

  ここで示さない段：微分体の上の `G_nn` の等式を、実関数の
  弱い形の方程式と Einstein 方程式で法線応力の跳びの値に
  結ぶ同定。その同定なしに、抽象的な等式と具体的な跳びの
  値を一つの等式にはしない。
-/
import CFT.Junction.RealFunctionJunction

open Real Set intervalIntegral

namespace CFT.IsraelAssembly

/-- 種類：組立て定理（Gauss の式から殻なし条件の帰結へ）。
    強さ：微分体の上の球対称な計量の両側について、内部の量
    `N, R, N_t, R_t, R_tt` と外曲率の比 `N_x/A, R_x/A` が
    一致すれば法線成分 `G_nn` が一致することまで。Einstein
    方程式による応力との同定は含まない。
    仮定：両側が球対称な座標の仮定 `SphD` を満たし、上記の
    七つの量が両側で等しい。
    結論：両側の `Ein … 1 1 * A⁻¹ ^ 2` が等しい。 -/
theorem gauss_shellfree_gnn_eq {S : Type*} [Field S] [CharZero S]
    (d : Fin 4 → Derivation ℤ S S)
    (N A R s c N' A' R' s' c' : S)
    (H : CFT.S4.SphD d N A R s c) (H' : CFT.S4.SphD d N' A' R' s' c')
    (hN : N' = N) (hR : R' = R)
    (hNt : d 0 N' = d 0 N) (hRt : d 0 R' = d 0 R)
    (hRtt : d 0 (d 0 R') = d 0 (d 0 R))
    (hk1 : d 1 N' * A'⁻¹ = d 1 N * A⁻¹)
    (hk2 : d 1 R' * A'⁻¹ = d 1 R * A⁻¹) :
    CFT.S4.Ein d (CFT.S4.gD N A R s) (CFT.S4.giD N A R s)
        (CFT.S4.GD d N A R s c) 1 1 * A⁻¹ ^ 2
      = CFT.S4.Ein d (CFT.S4.gD N' A' R' s') (CFT.S4.giD N' A' R' s')
          (CFT.S4.GD d N' A' R' s' c') 1 1 * A'⁻¹ ^ 2 := by
  rw [CFT.S4J.gauss_tube d N A R s c H, CFT.S4J.gauss_tube d N' A' R' s' c' H',
    hk1, hk2, hRtt, hNt, hRt, hN, hR]

/-- 種類：組立て定理（三つの障害から時間的な殻なし接合の不可能性へ）。
    強さ：帽子と首の具体的な値に対する否定まで。法線応力の
    跳びの値は `israel_jump`、面積半径の不一致は
    `rj_tube_mismatch`、色の流れは弱い形の YM 方程式から
    `rj_color_dumbbell` で得る。ヌルの波面への移行そのものは
    含まない。
    仮定：`G > 0`、`l > 0`、`s ≠ 0`、`τ ≠ 0`、`τ ^ 2 ≤ l ^ 2`、
    `a < l * π / 2 < b`、および表面の色の流れ `j` を係数とする
    弱い形の YM 方程式。
    結論：跳びは `-1 / (4 * π * G * l ^ 2)`、面積半径は一致せず、
    色の流れは `s / l` であり、跳びが 0、面積半径が一致、
    色の流れが 0、という三つの殻なし条件は同時には成り立たない。 -/
theorem timelike_shellfree_impossible {G l s τ a b j : ℝ}
    (hG : 0 < G) (hl : 0 < l) (hs : s ≠ 0)
    (hτ : τ ≠ 0) (hτl : τ ^ 2 ≤ l ^ 2)
    (ha : a < l * π / 2) (hb : l * π / 2 < b)
    (weak : ∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
      φ a = 0 → φ b = 0 →
      -((∫ x in a..l * π / 2, CFT.RJ.capFlux l s x * φ' x)
          + ∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ' x)
        = (∫ x in a..l * π / 2, CFT.RJ.capFluxD l s x * φ x)
          + (∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ x)
          + j * φ (l * π / 2)) :
    (-(2 / (16 * π * G * l ^ 2)) - (3 / (8 * π * G * l ^ 2)) / 3
        = -(1 / (4 * π * G * l ^ 2)))
      ∧ Real.sqrt (l ^ 2 - τ ^ 2) ≠ l ∧ j = s / l
      ∧ ¬ ((-(2 / (16 * π * G * l ^ 2)) - (3 / (8 * π * G * l ^ 2)) / 3 = 0)
        ∧ Real.sqrt (l ^ 2 - τ ^ 2) = l ∧ j = 0) := by
  have hjump := CFT.AlphaIII.israel_jump G l hG.ne' hl.ne'
  have htube := CFT.RJ.rj_tube_mismatch l τ hτ hτl
  have hcolor := (CFT.RJ.rj_color_dumbbell hl hs ha hb weak).1
  refine ⟨hjump, htube, hcolor, ?_⟩
  intro h
  rw [h.1] at hjump
  have hpos : 0 < 1 / (4 * π * G * l ^ 2) := by positivity
  linarith

end CFT.IsraelAssembly
