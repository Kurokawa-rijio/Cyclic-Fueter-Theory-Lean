/-
  Israel 接合の法線応力の跳びの値への同定と、空間的な切り口の
  弱い形への同定

  時間対称な瞬間、接合球の半径は `l`、帽子側では `W = 0`、
  `w = W_x / A = -1 / l`、首側では `W = 0`、`w = 0` である。
  正規直交成分 `Tnn` の定義から両側の値を計算すると
  帽子側が `1 / (2 l ^ 4)`、首側が `-1 / (2 l ^ 4)` になる。
  物理的な法線応力が変換因子 `l ^ 2 / (4 * π * G)` を介して
  この `Tnn` の値に等しいという同定を仮定として明示すれば、
  跳びは `-1 / (4 * π * G * l ^ 2)` であり、面積半径の不一致と
  表面の色の流れと合わせて、三つの殻なし条件は同時には
  成り立たない。色の流れの弱い形の方程式は部分積分で実際に
  成り立つので、その仮定は消去できる。

  空間的な切り口については、実関数の弱い形の方程式から
  δ の係数が `R'` の跳びに等しいことを取り出し、ハミルトン
  拘束の δ の係数との同定のもとで面密度が
  `-[R'] / (4 * π * G * r₀)` であること、殻なしと `[R'] = 0`
  が同値であることを示す。帽子と首の具体的な切り口では
  弱い形の方程式自体が部分積分で成り立つので、δ の係数と
  面密度がともに 0 であることと、断面のスカラー曲率が
  `6 / l ^ 2` から `2 / l ^ 2` へ跳ぶことが、弱い形の方程式を
  仮定せずに得られる。

  ここで示さない段：物理的な法線応力が上記の変換因子を介して
  `Tnn` の値に等しいことの導出（Einstein 方程式の規格化と
  接合球での場の値の同定）、殻なし接合が法線応力の跳び
  0 を要すること自体、およびハミルトン拘束の δ の係数が
  `8 * π * G * σ = -(2 / r₀) * m` と書けることの導出。
  これらは定理の型に仮定として明示する。ヌルな面と時間的な
  面と空間的な面を一つの分類の連言にまとめる組立ても含まない。
-/
import CFT.Junction.IsraelTimelikeObstructionAssembly
import CFT.Junction.SphericalJunction

open Real Set intervalIntegral

namespace CFT.IsraelWeakAssembly

/-! ### 法線応力の両側の値と跳び -/

/-- 種類：部品の値の計算（`Tnn` の定義から）。
    強さ：接合球の半径 `l`、両側で `W = 0`、`W_t = 0`、帽子側
    `w = -1 / l`、首側 `w = 0` のときの正規直交成分の値まで。
    物理的な応力との同定は含まない。
    仮定：`l ≠ 0`。
    結論：帽子側は `1 / (2 * l ^ 4)`、首側は `-1 / (2 * l ^ 4)`。 -/
theorem cap_neck_Tnn_values {l : ℝ} (hl : l ≠ 0) :
    CFT.S4J.Tnn l 0 0 (-1 / l) = 1 / (2 * l ^ 4)
      ∧ CFT.S4J.Tnn l 0 0 0 = -1 / (2 * l ^ 4) := by
  constructor <;> simp only [CFT.S4J.Tnn] <;> field_simp <;> ring

/-- 種類：組立て定理（`Tnn` の値から法線応力の跳びの値へ）。
    強さ：同定の仮定のもとで、両側の法線応力の値と跳びの値
    `-1 / (4 * π * G * l ^ 2)`、および跳びが 0 でないことまで。
    同定そのものの導出は含まない。
    仮定：`G ≠ 0`、`l ≠ 0`、および物理的な法線応力 `Tcap`、
    `Tneck` が変換因子 `l ^ 2 / (4 * π * G)` を介して両側の
    `Tnn` の値に等しいこと。
    結論：`Tcap = (3 / (8 * π * G * l ^ 2)) / 3`、
    `Tneck = -(2 / (16 * π * G * l ^ 2))`、跳びは
    `-1 / (4 * π * G * l ^ 2)` で 0 ではない。 -/
theorem normal_stress_jump_identified {G l Tcap Tneck : ℝ}
    (hG : G ≠ 0) (hl : l ≠ 0)
    (hcap : Tcap = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 (-1 / l))
    (hneck : Tneck = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 0) :
    Tcap = (3 / (8 * π * G * l ^ 2)) / 3
      ∧ Tneck = -(2 / (16 * π * G * l ^ 2))
      ∧ Tneck - Tcap = -(1 / (4 * π * G * l ^ 2))
      ∧ Tneck - Tcap ≠ 0 := by
  have hπ : π ≠ 0 := pi_ne_zero
  obtain ⟨hcapT, hneckT⟩ := cap_neck_Tnn_values hl
  have h1 : Tcap = (3 / (8 * π * G * l ^ 2)) / 3 := by
    rw [hcap, hcapT]; field_simp; ring
  have h2 : Tneck = -(2 / (16 * π * G * l ^ 2)) := by
    rw [hneck, hneckT]; field_simp; ring
  have h3 : Tneck - Tcap = -(1 / (4 * π * G * l ^ 2)) := by
    rw [h1, h2]
    exact CFT.AlphaIII.israel_jump G l hG hl
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3]
  exact neg_ne_zero.mpr (one_div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hG) (pow_ne_zero 2 hl)))

/-- 種類：組立て定理（時間的な殻なし接合の三つの障害）。
    強さ：法線応力の跳びの値、面積半径の不一致、表面の色の
    流れを一つの連言にまとめることまで。色の流れの弱い形の
    方程式は部分積分で実際に成り立つものを使う。法線応力の
    同定と、殻なしが跳び 0 を要すること自体は含まない。
    仮定：`G > 0`、`l > 0`、`s ≠ 0`、`τ ≠ 0`、`τ ^ 2 ≤ l ^ 2`、
    `a < l * π / 2 < b`、および法線応力の同定の仮定。
    結論：跳びは `-1 / (4 * π * G * l ^ 2)` で 0 ではなく、
    面積半径は一致せず、弱い形の方程式をみたす色の流れ `j`
    が存在して `j = s / l ≠ 0` であり、跳びが 0、面積半径が
    一致、色の流れが 0、という三つの殻なし条件は同時には
    成り立たない。 -/
theorem timelike_obstructions_identified {G l s τ a b Tcap Tneck : ℝ}
    (hG : 0 < G) (hl : 0 < l) (hs : s ≠ 0)
    (hτ : τ ≠ 0) (hτl : τ ^ 2 ≤ l ^ 2)
    (ha : a < l * π / 2) (hb : l * π / 2 < b)
    (hcap : Tcap = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 (-1 / l))
    (hneck : Tneck = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 0) :
    Tneck - Tcap = -(1 / (4 * π * G * l ^ 2)) ∧ Tneck - Tcap ≠ 0
      ∧ Real.sqrt (l ^ 2 - τ ^ 2) ≠ l
      ∧ ∃ j : ℝ,
        (∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
          φ a = 0 → φ b = 0 →
          -((∫ x in a..l * π / 2, CFT.RJ.capFlux l s x * φ' x)
              + ∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ' x)
            = (∫ x in a..l * π / 2, CFT.RJ.capFluxD l s x * φ x)
              + (∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ x)
              + j * φ (l * π / 2))
        ∧ j = s / l ∧ j ≠ 0
        ∧ ¬ (Tneck - Tcap = 0 ∧ Real.sqrt (l ^ 2 - τ ^ 2) = l ∧ j = 0) := by
  obtain ⟨-, -, hjump, hjump0⟩ :=
    normal_stress_jump_identified hG.ne' hl.ne' hcap hneck
  have htube := CFT.RJ.rj_tube_mismatch l τ hτ hτl
  obtain ⟨j, weak⟩ := CFT.RJ.rj_color_nonempty l s a b
  obtain ⟨hj, hj0⟩ := CFT.RJ.rj_color_dumbbell hl hs ha hb weak
  exact ⟨hjump, hjump0, htube, j, weak, hj, hj0,
    fun h => hjump0 h.1⟩

/-! ### 空間的な切り口の弱い形と面密度 -/

/-- 種類：組立て定理（実関数の弱い形から面密度へ）。
    強さ：弱い形の方程式の δ の係数が `R'` の跳びに等しい
    ことと、拘束の δ の係数の同定のもとでの面密度の公式、
    殻なしと跳び 0 の同値まで。同定そのものの導出は含まない。
    仮定：両側で流束が `C¹`、源がその導関数に等しく、弱い形の
    方程式が δ の係数 `m` で成り立ち、拘束の δ の係数が
    `8 * π * G * σ = -(2 / r₀) * m` と同定されること。
    結論：`m = [R']`、面密度は `-[R'] / (4 * π * G * r₀)`、
    殻なし `σ = 0` と `[R'] = 0` は同値。 -/
theorem slice_weak_shell_density {a x0 b G r0 m σ : ℝ}
    (hax : a < x0) (hxb : x0 < b) (hG : G ≠ 0) (hr0 : r0 ≠ 0)
    {pm pp qm qp Sm Sp : ℝ → ℝ}
    (hpm : ∀ x ∈ Icc a x0, HasDerivWithinAt pm (qm x) (Icc a x0) x)
    (hpp : ∀ x ∈ Icc x0 b, HasDerivWithinAt pp (qp x) (Icc x0 b) x)
    (cqm : ContinuousOn qm (Icc a x0)) (cqp : ContinuousOn qp (Icc x0 b))
    (sideM : ∀ x ∈ Icc a x0, qm x = Sm x) (sideP : ∀ x ∈ Icc x0 b, qp x = Sp x)
    (weak : ∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
      φ a = 0 → φ b = 0 →
      -((∫ x in a..x0, pm x * φ' x) + ∫ x in x0..b, pp x * φ' x)
        = (∫ x in a..x0, Sm x * φ x) + (∫ x in x0..b, Sp x * φ x) + m * φ x0)
    (hδ : 8 * π * G * σ = -2 / r0 * m) :
    m = pp x0 - pm x0
      ∧ σ = -(pp x0 - pm x0) / (4 * π * G * r0)
      ∧ (σ = 0 ↔ pp x0 - pm x0 = 0) := by
  have hm : m = pp x0 - pm x0 :=
    CFT.RJ.rj_delta_coeff_one hax hxb hpm hpp cqm cqp sideM sideP weak
  have hσ : σ = -(pp x0 - pm x0) / (4 * π * G * r0) := by
    rw [← hm]
    exact CFT.S4D.slice_shell hG hr0 hδ
  refine ⟨hm, hσ, ?_⟩
  rw [hσ]
  exact CFT.Junction.no_shell_iff G r0 (pp x0 - pm x0) hG hr0

/-- 種類：同定の確認（断面のスカラー曲率の二つの書き方）。
    強さ：実関数の切り口で使う `scal3` が Gauss の式の
    `scalR` と同じ量であり、その半分がハミルトン拘束の
    幾何の側 `(1 - R' ^ 2 - 2 * R * R'') / R ^ 2` であることまで。
    仮定：半分の等式には `R ≠ 0`。
    結論：`scal3 R R1 R2 = scalR R R1 R2` かつ
    `scal3 R R1 R2 / 2 = (1 - R1 ^ 2 - 2 * R * R2) / R ^ 2`。 -/
theorem scal3_eq_scalR (R R1 R2 : ℝ) (hR : R ≠ 0) :
    CFT.RJ.scal3 R R1 R2 = CFT.Junction.scalR R R1 R2
      ∧ CFT.RJ.scal3 R R1 R2 / 2 = (1 - R1 ^ 2 - 2 * R * R2) / R ^ 2 := by
  have h : CFT.RJ.scal3 R R1 R2 = CFT.Junction.scalR R R1 R2 := rfl
  exact ⟨h, by rw [h]; exact CFT.Junction.constraint_form R R1 R2 hR⟩

/-- 種類：組立て定理（帽子と首の切り口、弱い形を消去した形）。
    強さ：弱い形の方程式が部分積分で実際に成り立つ δ の係数
    `m` と、拘束の δ の係数の同定で決まる面密度 `σ` について、
    殻なしとスカラー曲率の跳びまで。同定の関係式自体は結論に
    明示し、その導出は含まない。
    仮定：`l > 0`、`G ≠ 0`、`a < l * π / 2 < b`。
    結論：弱い形の方程式をみたす `m` と
    `8 * π * G * σ = -(2 / l) * m` をみたす `σ` が存在して
    `m = 0`、`σ = 0`、帽子側の `³R` は `6 / l ^ 2`、首側は
    `2 / l ^ 2`、その差は `-4 / l ^ 2` で 0 ではない。 -/
theorem slice_dumbbell_weak_shellfree {G l a b : ℝ}
    (hl : 0 < l) (hG : G ≠ 0)
    (ha : a < l * π / 2) (hb : l * π / 2 < b) :
    ∃ m σ : ℝ,
      (∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
        φ a = 0 → φ b = 0 →
        -((∫ x in a..l * π / 2, CFT.RJ.capR1 l x * φ' x)
            + ∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ' x)
          = (∫ x in a..l * π / 2, CFT.RJ.capR2 l x * φ x)
            + (∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ x)
            + m * φ (l * π / 2))
      ∧ 8 * π * G * σ = -2 / l * m ∧ m = 0 ∧ σ = 0
      ∧ CFT.RJ.scal3 (CFT.RJ.capR l (l * π / 2)) (CFT.RJ.capR1 l (l * π / 2))
          (CFT.RJ.capR2 l (l * π / 2)) = 6 / l ^ 2
      ∧ CFT.RJ.scal3 l 0 0 = 2 / l ^ 2
      ∧ CFT.RJ.scal3 l 0 0
          - CFT.RJ.scal3 (CFT.RJ.capR l (l * π / 2)) (CFT.RJ.capR1 l (l * π / 2))
              (CFT.RJ.capR2 l (l * π / 2)) = -4 / l ^ 2
      ∧ CFT.RJ.scal3 l 0 0
          - CFT.RJ.scal3 (CFT.RJ.capR l (l * π / 2)) (CFT.RJ.capR1 l (l * π / 2))
              (CFT.RJ.capR2 l (l * π / 2)) ≠ 0 := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hl0 : l ≠ 0 := hl.ne'
  obtain ⟨m, weak⟩ := CFT.RJ.rj_slice_nonempty l a b
  refine ⟨m, -m / (4 * π * G * l), weak, ?_, ?_⟩
  · field_simp
    ring
  · obtain ⟨hm, hσ, hcap, hneck⟩ :=
      CFT.RJ.rj_slice_dumbbell hl hG ha hb weak (σ := -m / (4 * π * G * l)) (by
        field_simp
        ring)
    have hdiff : CFT.RJ.scal3 l 0 0
        - CFT.RJ.scal3 (CFT.RJ.capR l (l * π / 2)) (CFT.RJ.capR1 l (l * π / 2))
            (CFT.RJ.capR2 l (l * π / 2)) = -4 / l ^ 2 := by
      rw [hcap, hneck]; field_simp; ring
    exact ⟨hm, hσ, hcap, hneck, hdiff, by
      rw [hdiff]
      exact div_ne_zero (by norm_num) (pow_ne_zero 2 hl.ne')⟩

end CFT.IsraelWeakAssembly
