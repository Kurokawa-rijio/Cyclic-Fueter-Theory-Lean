/-
  帽子と首の共形の枠における推論の橋

  静的宇宙 `ℝ × S³`（スカラー曲率 `6`）の共形倍 `Ω²ĝ` について、共形変換の
  公式は `Ω³R[Ω²ĝ] = 6Ω − 6□̂Ω` の形で入力として受ける。ここで
  `□̂Ω = −Ω_ηη + Ω_uu + 2 cot u Ω_u` である。この入力のもとでは、
  物理のスカラー曲率が消えることと `□̂Ω = Ω` は同値であり、跡ゼロの
  物質に対する Einstein 方程式の跡 `−R = κ·tr T`、`tr T = 0` から
  `□̂Ω = Ω` が従う。帽子 `Ω = ℓ cos η` と首 `Ω = ℓ/sin u` では
  `□̂Ω = Ω` が成り立つので、同じ公式の入力から両者とも `R = 0` になる。

  静的な倍率 `Ω = f(u)/sin u` については、微分の値で書いた作用素の値が
  `f/sin u + f″/sin u` に等しい。したがって静的な方程式 `□̂Ω = Ω` は
  `f″ = 0` と同値である（`f` が1次式であることへの積分は含まない）。

  Einstein の `ηη` 成分については、帽子の一致がすべての `η` で成り立つこと、
  首の一致が `sin u ≠ 0` のすべての `u` で成り立つこと、`ℓ² = 4πG/g²` が
  互いに同値である。またこの関係からは `ℓ ≠ 0` のとき `G > 0` が従い、
  帽子の一致は正の `ℓ` と `G` をそれぞれ一意に決める。

  共形変換の公式そのもの、Yang–Mills の応力が跡ゼロであることの同定、
  `ηη` 成分の式と Yang–Mills の密度の値の導出は、仮定として型に明示し、
  ここでは証明しない。
-/
import CFT.Spherical.CapNeckConformalAssembly

open Real

namespace CFT.CapNeckBridge

/-- 種類：推論（共形変換の公式のもとでの同値）。
    強さ：公式 `Ω³R = 6Ω − 6□̂Ω`（静的宇宙のスカラー曲率 `6` を含む）を
    仮定として受ける。公式そのものの導出は含まない。
    仮定：`Ω ≠ 0` と公式。
    結論：`R = 0` と `□̂Ω = Ω` は同値 -/
theorem xiii1_box_iff_scalar_flat (Ω box R : ℝ) (hΩ : Ω ≠ 0)
    (hformula : Ω ^ 3 * R = Ω * 6 - 6 * box) :
    R = 0 ↔ box = Ω := by
  constructor
  · intro hR
    rw [hR, mul_zero] at hformula
    linarith
  · intro hbox
    rw [hbox] at hformula
    have h0 : Ω ^ 3 * R = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd ((pow_eq_zero_iff three_ne_zero).mp h) hΩ
    · exact h

/-- 種類：推論（跡ゼロの物質から `□̂Ω = Ω`）。
    強さ：Einstein 方程式の跡 `−R = κ·tr T` と、物質の跡が消えること
    `tr T = 0`（Yang–Mills の共形不変性による同定）を仮定として受ける。
    仮定：`Ω ≠ 0`、共形変換の公式、跡の式、`T = 0`。
    結論：`□̂Ω = Ω` かつ `R = 0` -/
theorem xiii1_box_of_traceless (Ω box R κ T : ℝ) (hΩ : Ω ≠ 0)
    (hformula : Ω ^ 3 * R = Ω * 6 - 6 * box)
    (htrace : -R = κ * T) (hT : T = 0) :
    box = Ω ∧ R = 0 := by
  have hR : R = 0 := by
    rw [hT, mul_zero] at htrace
    linarith
  exact ⟨(xiii1_box_iff_scalar_flat Ω box R hΩ hformula).mp hR, hR⟩

/-- 種類：組立て定理（帽子と首はどちらもスカラー平坦）。
    強さ：帽子と首で `□̂Ω = Ω` が成り立つことは既存の部品から得て、
    共形変換の公式を両者に適用して `R = 0` を導く。公式そのものと
    計量が `Ω²` 倍であることの同定は仮定として受ける。
    仮定：`ℓ ≠ 0`、`cos η ≠ 0`、`sin u ≠ 0`、帽子と首それぞれの公式。
    結論：帽子と首のスカラー曲率はどちらも `0` で、
    どちらも `□̂Ω = Ω` をみたす -/
theorem xiii1_cap_neck_scalar_flat (l η u Rcap Rneck : ℝ)
    (hl : l ≠ 0) (hcos : cos η ≠ 0) (hs : sin u ≠ 0)
    (hformulaCap : (l * cos η) ^ 3 * Rcap
      = (l * cos η) * 6
        - 6 * CFT.CapNeckAssembly.boxValue (-(l * cos η)) 0 0 (cos u / sin u))
    (hformulaNeck : (l / sin u) ^ 3 * Rneck
      = (l / sin u) * 6
        - 6 * CFT.CapNeckAssembly.boxValue 0 (l * (1 + cos u ^ 2) / sin u ^ 3)
            (-(l * cos u) / sin u ^ 2) (cos u / sin u)) :
    Rcap = 0 ∧ Rneck = 0
      ∧ CFT.CapNeckAssembly.boxValue (-(l * cos η)) 0 0 (cos u / sin u)
          = l * cos η
      ∧ CFT.CapNeckAssembly.boxValue 0 (l * (1 + cos u ^ 2) / sin u ^ 3)
            (-(l * cos u) / sin u ^ 2) (cos u / sin u)
          = l / sin u := by
  have h := CFT.CapNeckAssembly.xiii1_cap_neck_same_box l η u u hs
  have hcapBox := h.2.2.2.2.1
  have hneckBox := h.2.2.2.2.2
  have hcapΩ : l * cos η ≠ 0 := mul_ne_zero hl hcos
  have hneckΩ : l / sin u ≠ 0 := div_ne_zero hl hs
  exact ⟨(xiii1_box_iff_scalar_flat _ _ _ hcapΩ hformulaCap).mpr hcapBox,
    (xiii1_box_iff_scalar_flat _ _ _ hneckΩ hformulaNeck).mpr hneckBox,
    hcapBox, hneckBox⟩

/-- 種類：推論（静的な倍率の方程式は `f″ = 0` と同値）。
    強さ：`Ω = f/sin u` の1階・2階の微分の値を `f`、`f′`、`f″` で書いた
    式を入力とし、作用素の値の計算と同値まで。`f″ = 0` から `f` が
    1次式であることへの積分は含まない。
    仮定：`sin u ≠ 0`。
    結論：作用素の値は `f/sin u + f″/sin u` で、`Ω` 自身に等しいことは
    `f″ = 0` と同値 -/
theorem xiii1_static_box_iff (f df ddf u : ℝ) (hs : sin u ≠ 0) :
    CFT.CapNeckAssembly.boxValue 0
        (((ddf + f) * sin u ^ 2 - 2 * cos u * (df * sin u - f * cos u))
          / sin u ^ 3)
        ((df * sin u - f * cos u) / sin u ^ 2) (cos u / sin u)
      = f / sin u + ddf / sin u
      ∧ (CFT.CapNeckAssembly.boxValue 0
            (((ddf + f) * sin u ^ 2 - 2 * cos u * (df * sin u - f * cos u))
              / sin u ^ 3)
            ((df * sin u - f * cos u) / sin u ^ 2) (cos u / sin u)
          = f / sin u
        ↔ ddf = 0) := by
  have hid : CFT.CapNeckAssembly.boxValue 0
        (((ddf + f) * sin u ^ 2 - 2 * cos u * (df * sin u - f * cos u))
          / sin u ^ 3)
        ((df * sin u - f * cos u) / sin u ^ 2) (cos u / sin u)
      = f / sin u + ddf / sin u := by
    simp only [CFT.CapNeckAssembly.boxValue]
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  constructor
  · intro h
    have h0 : ddf / sin u = 0 := by linarith
    rcases (div_eq_zero_iff).mp h0 with h1 | h1
    · exact h1
    · exact absurd h1 hs
  · intro h
    rw [h]
    simp

/-- 種類：組立て定理（`ηη` 成分の一致は全点で同値）。
    強さ：`ηη` 成分の式の形と Yang–Mills の密度の値は入力として受け、
    帽子の一致（すべての `η`）、首の一致（`sin u ≠ 0` のすべての `u`）、
    `ℓ² = 4πG/g²` の互いの同値まで。
    仮定：`g ≠ 0`。
    結論：三つの条件は互いに同値 -/
theorem xiii3_eta_all_points_iff (G g l : ℝ) (hg : g ≠ 0) :
    ((∀ η : ℝ, 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2)
        = 8 * π * G * (3 / (2 * g ^ 2)))
      ↔ (∀ u : ℝ, sin u ≠ 0 →
        (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2
          = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4))))
      ∧ ((∀ u : ℝ, sin u ≠ 0 →
          (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2
            = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4)))
        ↔ l ^ 2 = 4 * π * G / g ^ 2) := by
  have hcap : (∀ η : ℝ, 3 * ((l * cos η) ^ 2 + (-(l * sin η)) ^ 2)
        = 8 * π * G * (3 / (2 * g ^ 2)))
      ↔ l ^ 2 = 4 * π * G / g ^ 2 := by
    constructor
    · intro h
      have h0 := h 0
      rw [(CFT.Conformal.eta_cap G g l 0 hg).1] at h0
      exact (CFT.Conformal.eta_cap G g l 0 hg).2.mp h0
    · intro h η
      rw [(CFT.Conformal.eta_cap G g l η hg).1]
      exact (CFT.Conformal.eta_cap G g l η hg).2.mpr h
  have hneck : (∀ u : ℝ, sin u ≠ 0 →
        (l / sin u) ^ 2 + (-(l * cos u) / sin u ^ 2) ^ 2
          = 8 * π * G * (1 / (2 * g ^ 2 * sin u ^ 4)))
      ↔ l ^ 2 = 4 * π * G / g ^ 2 := by
    constructor
    · intro h
      have hs : sin (π / 2) ≠ 0 := by simp [sin_pi_div_two]
      have h0 := h (π / 2) hs
      rw [(CFT.Conformal.eta_neck G g l (π / 2) hg hs).1] at h0
      exact (CFT.Conformal.eta_neck G g l (π / 2) hg hs).2.mp h0
    · intro h u hs
      rw [(CFT.Conformal.eta_neck G g l u hg hs).1]
      exact (CFT.Conformal.eta_neck G g l u hg hs).2.mpr h
  exact ⟨hcap.trans hneck.symm, hneck⟩

/-- 種類：推論（`ηη` の一致が決める符号と尺度）。
    強さ：関係 `ℓ² = 4πG/g²` からの帰結であり、`ηη` 成分の式そのものの
    導出は含まない。
    仮定：`g ≠ 0`、`ℓ ≠ 0`、`ℓ² = 4πG/g²`。
    結論：`G > 0` で、`G = ℓ²g²/(4π)`、`g² = 4πG/ℓ²` -/
theorem xiii3_scale_sign (G g l : ℝ) (hg : g ≠ 0) (hl : l ≠ 0)
    (h : l ^ 2 = 4 * π * G / g ^ 2) :
    0 < G ∧ G = l ^ 2 * g ^ 2 / (4 * π) ∧ g ^ 2 = 4 * π * G / l ^ 2 := by
  have h2 : l ^ 2 * g ^ 2 = 4 * π * G :=
    (eq_div_iff (pow_ne_zero 2 hg)).mp h
  have hpos : 0 < l ^ 2 * g ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hl) (sq_pos_of_ne_zero hg)
  rw [h2] at hpos
  have hπ4 : (0 : ℝ) < 4 * π := mul_pos (by norm_num) pi_pos
  refine ⟨(mul_pos_iff_of_pos_left hπ4).mp hpos, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero four_ne_zero pi_pos.ne')]
    linear_combination -h2
  · rw [eq_div_iff (pow_ne_zero 2 hl)]
    linear_combination h2

/-- 種類：推論（帽子の `ηη` の一致は `ℓ` と `G` を一意に決める）。
    強さ：一致の式 `3ℓ² = 8πG·3/(2g²)` を入力として受け、その解の
    一意性まで。式そのものの導出は含まない。
    仮定：`g ≠ 0`、`ℓ₁ > 0`、`ℓ₂ > 0`、両者の一致の式。
    結論：同じ `G` に対して正の `ℓ` は一意で、同じ `ℓ ≠ 0` に対して
    `G` は一意 -/
theorem xiii3_cap_determines_scale_and_G (g l₁ l₂ G G₁ G₂ : ℝ)
    (hg : g ≠ 0) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h₁ : 3 * l₁ ^ 2 = 8 * π * G * (3 / (2 * g ^ 2)))
    (h₂ : 3 * l₂ ^ 2 = 8 * π * G * (3 / (2 * g ^ 2)))
    (hG₁ : 3 * l₁ ^ 2 = 8 * π * G₁ * (3 / (2 * g ^ 2)))
    (hG₂ : 3 * l₁ ^ 2 = 8 * π * G₂ * (3 / (2 * g ^ 2))) :
    l₁ = l₂ ∧ G₁ = G₂ := by
  have hsq : l₁ ^ 2 = l₂ ^ 2 := by linarith
  have hscale : l₁ = l₂ :=
    (sq_eq_sq hl₁.le hl₂.le).mp hsq
  have e₁ : l₁ ^ 2 = 4 * π * G₁ / g ^ 2 :=
    (CFT.Conformal.eta_cap G₁ g l₁ 0 hg).2.mp hG₁
  have e₂ : l₁ ^ 2 = 4 * π * G₂ / g ^ 2 :=
    (CFT.Conformal.eta_cap G₂ g l₁ 0 hg).2.mp hG₂
  have hdiv : 4 * π * G₁ / g ^ 2 = 4 * π * G₂ / g ^ 2 := by
    rw [← e₁, e₂]
  have hnum : 4 * π * G₁ = 4 * π * G₂ := by
    have h := (div_eq_div_iff (pow_ne_zero 2 hg) (pow_ne_zero 2 hg)).mp hdiv
    exact mul_right_cancel₀ (pow_ne_zero 2 hg) h
  exact ⟨hscale,
    mul_left_cancel₀ (mul_ne_zero four_ne_zero pi_pos.ne') hnum⟩

end CFT.CapNeckBridge
