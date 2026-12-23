/-
  接合面の三分類の組立て

  帽子と首の接合について、空間的な切り口、時間的な管、
  ヌルな波面の三つの場合を一つの連言にまとめる。

  * 空間的：時間対称な切り口では弱い形の方程式の `δ` の係数
    `m` と面密度 `σ` がともに `0` で殻がなく、断面の
    スカラー曲率は帽子側の `6/ℓ²` から首側の `2/ℓ²` へ跳ぶ。
  * 時間的：法線応力の跳びは `-1/(4πGℓ²)` で `0` ではなく、
    面積半径は一致せず、表面の色の流れ `j = s/ℓ ≠ 0` が
    存在するので、三つの殻なし条件は同時には成り立たない。
  * ヌル：波面全体で面密度 `μ = 0` で殻がなく、波面に沿う
    接線成分の跳び `[W_v²]` と YM の表面流 `[-sW_v]` は
    どちらも `0` である。

  法線応力の同定、ハミルトン拘束の `δ` の係数の同定、
  ヌルな波面の両側の方程式と混合成分の式は、仮定として
  型に明示したまま引き継ぎ、ここでは証明しない。
-/
import CFT.Junction.IsraelNormalStressWeakFormAssembly
import CFT.Junction.RealFunctionJunction

open Real Set intervalIntegral

namespace CFT.JunctionClassificationAssembly

/-- 種類：組立て定理（接合面の三分類）。
    強さ：空間的な切り口の殻なしとスカラー曲率の跳び、
    時間的な管の三つの障害、ヌルな波面の殻なしと接線成分の
    跳びの消失を一つの連言にまとめることまで。同定と
    両側の方程式の導出は含まない。
    仮定：空間的と時間的の部品の仮定（`G > 0`、`G ≠ 0`、
    `ℓ > 0`、`a < ℓπ/2 < b`、`s ≠ 0`、`τ ≠ 0`、`τ² ≤ ℓ²`、
    法線応力の同定）と、ヌルの部品の仮定（横断方向の弱い形の
    方程式、波面に沿う混合成分の式、角での一致、面密度の
    同定、波面に沿う `W` の連続と両側の微分）。
    結論：空間的には `m = 0`、`σ = 0` で `³R` が `6/ℓ²` から
    `2/ℓ²` へ跳び、時間的には跳び・面積半径・色の流れの
    三つの殻なし条件が同時には成り立たず、ヌルでは波面全体で
    `μ = 0` かつ接線成分の跳びが消える -/
theorem junction_classification_assembly
    {G l a b s τ Tcap Tneck v0 v1 aN u0 bN : ℝ}
    {Rum Rup Ruum Ruup Sm Sp : ℝ → ℝ → ℝ}
    {m r rv ruvp ruvm F μ : ℝ → ℝ}
    {Wp Wm Wvp Wvm : ℝ → ℝ}
    (hGpos : 0 < G) (hG : G ≠ 0) (hl : 0 < l)
    (ha : a < l * π / 2) (hb : l * π / 2 < b)
    (hs : s ≠ 0) (hτ : τ ≠ 0) (hτl : τ ^ 2 ≤ l ^ 2)
    (hcap : Tcap = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 (-1 / l))
    (hneck : Tneck = l ^ 2 / (4 * π * G) * CFT.S4J.Tnn l 0 0 0)
    (hau : aN < u0) (hub : u0 < bN)
    (hRum : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc aN u0,
      HasDerivWithinAt (Rum v) (Ruum v u) (Icc aN u0) u)
    (hRup : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc u0 bN,
      HasDerivWithinAt (Rup v) (Ruup v u) (Icc u0 bN) u)
    (cRum : ∀ v ∈ Icc v0 v1, ContinuousOn (Ruum v) (Icc aN u0))
    (cRup : ∀ v ∈ Icc v0 v1, ContinuousOn (Ruup v) (Icc u0 bN))
    (sM : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc aN u0, Ruum v u = Sm v u)
    (sP : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc u0 bN, Ruup v u = Sp v u)
    (weakN : ∀ v ∈ Icc v0 v1, ∀ φ φ' : ℝ → ℝ,
      (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
      φ aN = 0 → φ bN = 0 →
      -((∫ x in aN..u0, Rum v x * φ' x) + ∫ x in u0..bN, Rup v x * φ' x)
        = (∫ x in aN..u0, Sm v x * φ x) + (∫ x in u0..bN, Sp v x * φ x)
          + m v * φ u0)
    (hr : ∀ v ∈ Icc v0 v1, HasDerivWithinAt r (rv v) (Icc v0 v1) v)
    (hup : ∀ v ∈ Icc v0 v1,
      HasDerivWithinAt (fun v => Rup v u0) (ruvp v) (Icc v0 v1) v)
    (hum : ∀ v ∈ Icc v0 v1,
      HasDerivWithinAt (fun v => Rum v u0) (ruvm v) (Icc v0 v1) v)
    (sideP : ∀ v ∈ Icc v0 v1, r v * ruvp v + Rup v u0 * rv v = F v)
    (sideM : ∀ v ∈ Icc v0 v1, r v * ruvm v + Rum v u0 * rv v = F v)
    (h0 : Rup v0 u0 = Rum v0 u0) (hpos : ∀ v ∈ Icc v0 v1, r v ≠ 0)
    (hμ : ∀ v ∈ Icc v0 v1, 8 * π * G * μ v = -2 / r v * m v)
    (hv : v0 < v1)
    (heqW : ∀ v ∈ Icc v0 v1, Wp v = Wm v)
    (hWp : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wp (Wvp v) (Icc v0 v1) v)
    (hWm : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wm (Wvm v) (Icc v0 v1) v) :
    (∃ m σ : ℝ,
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
              (CFT.RJ.capR2 l (l * π / 2)) ≠ 0)
    ∧ (Tneck - Tcap = -(1 / (4 * π * G * l ^ 2)) ∧ Tneck - Tcap ≠ 0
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
        ∧ ¬ (Tneck - Tcap = 0 ∧ Real.sqrt (l ^ 2 - τ ^ 2) = l ∧ j = 0))
    ∧ (∀ v ∈ Icc v0 v1, μ v = 0)
    ∧ (∀ v ∈ Icc v0 v1,
        Wvp v ^ 2 - Wvm v ^ 2 = 0 ∧ -(s * Wvp v) - -(s * Wvm v) = 0) :=
  ⟨CFT.IsraelWeakAssembly.slice_dumbbell_weak_shellfree hl hG ha hb,
    CFT.IsraelWeakAssembly.timelike_obstructions_identified
      hGpos hl hs hτ hτl ha hb hcap hneck,
    CFT.RJ.rj_null_real hau hub hG hRum hRup cRum cRup sM sP weakN
      hr hup hum sideP sideM h0 hpos hμ,
    CFT.RJ.rj_front_tangential hv heqW hWp hWm s⟩

end CFT.JunctionClassificationAssembly
