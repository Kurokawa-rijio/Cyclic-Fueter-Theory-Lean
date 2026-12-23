/-
  弱重力の条件、首の安定との窓、宇宙定数の上限、
  Festina Lente の下限の組立て

  ℓ² = 4πG/g² のもとで、W ボソンの量 (gv)²ℓ² と BPS 単極子の
  質量と極限の質量の比の二乗はともに 4πGv² に等しく、電気的な
  弱重力の条件と磁気的な条件は同じ条件 4πGv² ≤ 1 になる。
  首の安定の条件 (gv)²ℓ² ≥ 3/4 と合わせた v² の窓は
  3/(16πG) ≤ v² ≤ 1/(4πG) で、空でない。首の存在を与える量
  Λ = 1/R² − ℓ²/R⁴ は 1/(4ℓ²) = g²/(16πG) 以下で、等号は
  R² = 2ℓ² のときに限る。首が存在して安定なら Festina Lente の
  下限 √(Λℓ²) ≤ (gv)²ℓ² が自動的に成り立つ。
-/
import CFT.Unification.WgcCasimirDiracBridges

open Real

namespace CFT.XI8WgcHeadline

/-- 種類：組立て定理（電気的な弱重力の条件と磁気的な条件の一致、
    首の安定との窓、宇宙定数の上限と等号条件、Festina Lente の
    下限）。
    強さ：ℓ² = 4πG/g² と Λ = 1/R² − ℓ²/R⁴ を入力とする代数的な
    主張。弱重力の予想と Festina Lente の予想そのもの、首の安定の
    条件 (gv)²ℓ² ≥ 3/4 の導出、W ボソンと BPS 単極子の質量と
    電荷の式の導出、Λ の形の同定は型に含めない。
    仮定：g ≠ 0、G > 0、ℓ ≠ 0、ℓ² = 4πG/g²、R ≠ 0、
    Λ = 1/R² − ℓ²/R⁴。
    結論：(gv)²ℓ² = 4πGv² であり、BPS 単極子の質量と極限の
    質量の比の二乗も同じ値である。電気的な条件 (gv)²ℓ² ≤ 1、
    磁気的な条件、4πGv² ≤ 1 は互いに同値である。v² の窓
    3/(16πG) ≤ v² ≤ 1/(4πG) は安定の条件と弱重力の条件の
    連言と同値で、空でない。Λ ≤ 1/(4ℓ²) = g²/(16πG) で、
    等号は R² = 2ℓ² のときに限る。安定の条件のもとで
    √(Λℓ²) ≤ (gv)²ℓ² である。 -/
theorem xi8_wgc_headline_assembly (G g v l R Λ : ℝ)
    (hg : g ≠ 0) (hG : 0 < G) (hl : l ≠ 0)
    (hl2 : l ^ 2 = 4 * π * G / g ^ 2) (hR : R ≠ 0)
    (hΛ : Λ = 1 / R ^ 2 - l ^ 2 / R ^ 4) :
    (g * v) ^ 2 * l ^ 2 = 4 * π * G * v ^ 2
      ∧ (4 * π * v / g) ^ 2 / ((4 * π / g) ^ 2 / (4 * π * G))
          = 4 * π * G * v ^ 2
      ∧ ((g * v) ^ 2 * l ^ 2 ≤ 1
          ↔ (4 * π * v / g) ^ 2 / ((4 * π / g) ^ 2 / (4 * π * G)) ≤ 1)
      ∧ ((g * v) ^ 2 * l ^ 2 ≤ 1 ↔ 4 * π * G * v ^ 2 ≤ 1)
      ∧ ((3 / (16 * π * G) ≤ v ^ 2 ∧ v ^ 2 ≤ 1 / (4 * π * G))
          ↔ (3 / 4 ≤ (g * v) ^ 2 * l ^ 2 ∧ (g * v) ^ 2 * l ^ 2 ≤ 1))
      ∧ (∃ w : ℝ, 3 / (16 * π * G) ≤ w ^ 2 ∧ w ^ 2 ≤ 1 / (4 * π * G))
      ∧ Λ ≤ 1 / (4 * l ^ 2)
      ∧ 1 / (4 * l ^ 2) = g ^ 2 / (16 * π * G)
      ∧ (Λ = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2)
      ∧ (3 / 4 ≤ (g * v) ^ 2 * l ^ 2
          → Real.sqrt (Λ * l ^ 2) ≤ (g * v) ^ 2 * l ^ 2) := by
  have hW := CFT.WGC.wgc_W G g v l hg hl2
  have hmono := CFT.WGC.wgc_monopole G g v hg hG.ne'
  have hiff := CFT.WgcCasimirDirac.xi8_electric_magnetic_wgc_iff
    G g v l hg hG.ne' hl2
  have hk : 0 < 4 * π * G := by positivity
  have hwin := CFT.WGC.wgc_window (4 * π * G) v hk
  have e1 : 3 / (4 * (4 * π * G)) = 3 / (16 * π * G) := by
    rw [show 4 * (4 * π * G) = 16 * π * G by ring]
  rw [e1, ← hW] at hwin
  have hΛle : Λ ≤ 1 / (4 * l ^ 2) := by
    rw [hΛ]
    exact CFT.WGC.wgc_lambda R l hR hl
  have hΛl : Λ * l ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hΛle (sq_pos_of_ne_zero hl).le
    have e : 1 / (4 * l ^ 2) * l ^ 2 = 1 / 4 := by field_simp <;> ring
    rwa [e] at h
  refine ⟨hW, hmono, hiff.1, hiff.2, hwin,
    CFT.WgcCasimirDirac.xi8_window_realised G hG, hΛle,
    CFT.WGC.wgc_lambda_g G g l hg hG.ne' hl2, ?_, fun hstab =>
      CFT.WGC.wgc_fl ((g * v) ^ 2 * l ^ 2) (Λ * l ^ 2) hΛl hstab⟩
  rw [hΛ]
  exact CFT.WgcCasimirDirac.xi8_lambda_bound_equality_iff R l hR hl

end CFT.XI8WgcHeadline
