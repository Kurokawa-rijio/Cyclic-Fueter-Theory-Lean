/-
  Einstein の `ηη` 成分の一致（帽子と首）

  帽子 `Ω = ℓ cos η` では幾何の側の量 `3(Ω² + Ω̇²)` が `3ℓ²` に等しく、
  首 `Ω = ℓ/sin u` では `Ω² + Ω′²` が `ℓ²/sin⁴u` に等しい。Yang–Mills の
  密度の値を入れた右辺との一致は、帽子（すべての `η`）でも首
  （`sin u ≠ 0` のすべての `u`）でも、どちらも `ℓ² = 4πG/g²` と同値である。

  ここでは、幾何の側の量が Einstein テンソルの `ηη` 成分であることと、
  物質の側の量が `8πG` 倍した Yang–Mills の `ηη` 成分であることを、
  仮定として型に明示する。共形変換の公式からこれらの表示を導くことは
  含まない。
-/
import CFT.Spherical.CapNeckConformalBridge

open Real

namespace CFT.XIII3EtaAssembly

/-- 種類：組立て定理（`ηη` 成分の一致は帽子と首で同値）。
    強さ：`Gcap`、`Gneck` が Einstein テンソルの `ηη` 成分であり、
    `8πG · Tcap`、`8πG · Tneck` が物質の側の値であることは、
    表示の等式として仮定に明示する。その表示の導出は含まない。
    仮定：`g ≠ 0`、帽子と首それぞれの幾何の側・物質の側の表示。
    結論：幾何の側の量は帽子で `3ℓ²`、首で `ℓ²/sin⁴u` に等しく、
    Einstein 方程式の `ηη` 成分がすべての点で成り立つことは
    帽子と首で同値であり、どちらも `ℓ² = 4πG/g²` と同値である -/
theorem xiii3_eta_component_full (G g l : ℝ) (hg : g ≠ 0)
    {Gcap Tcap Gneck Tneck : ℝ → ℝ}
    (hGcap : ∀ η : ℝ, Gcap η
      = 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2))
    (hTcap : ∀ η : ℝ, 8 * π * G * Tcap η
      = 8 * π * G * (3 / (2 * g ^ 2)))
    (hGneck : ∀ u : ℝ, sin u ≠ 0 → Gneck u
      = (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2)
    (hTneck : ∀ u : ℝ, sin u ≠ 0 → 8 * π * G * Tneck u
      = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4))) :
    (∀ η : ℝ, 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2) = 3 * l ^ 2)
      ∧ (∀ u : ℝ, sin u ≠ 0 →
          (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2
            = l ^ 2 / sin u ^ 4)
      ∧ ((∀ η : ℝ, Gcap η = 8 * π * G * Tcap η)
          ↔ (∀ u : ℝ, sin u ≠ 0 → Gneck u = 8 * π * G * Tneck u))
      ∧ ((∀ η : ℝ, Gcap η = 8 * π * G * Tcap η)
          ↔ l ^ 2 = 4 * π * G / g ^ 2) := by
  have hall := CFT.CapNeckBridge.xiii3_eta_all_points_iff G g l hg
  have hcapEq : (∀ η : ℝ, Gcap η = 8 * π * G * Tcap η)
      ↔ (∀ η : ℝ, 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2)
          = 8 * π * G * (3 / (2 * g ^ 2))) := by
    constructor
    · intro h η
      rw [← hGcap η, ← hTcap η]
      exact h η
    · intro h η
      rw [hGcap η, hTcap η]
      exact h η
  have hneckEq : (∀ u : ℝ, sin u ≠ 0 → Gneck u = 8 * π * G * Tneck u)
      ↔ (∀ u : ℝ, sin u ≠ 0 →
          (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2
            = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4))) := by
    constructor
    · intro h u hs
      rw [← hGneck u hs, ← hTneck u hs]
      exact h u hs
    · intro h u hs
      rw [hGneck u hs, hTneck u hs]
      exact h u hs
  refine ⟨fun η => (CFT.Conformal.eta_cap G g l η hg).1,
    fun u hs => (CFT.Conformal.eta_neck G g l u hg hs).1, ?_, ?_⟩
  · exact hcapEq.trans (hall.1.trans hneckEq.symm)
  · exact hcapEq.trans (hall.1.trans hall.2)

end CFT.XIII3EtaAssembly
