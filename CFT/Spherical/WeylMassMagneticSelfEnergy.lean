/-
  Weyl 曲率 = 質量 − 磁気の自己エネルギー。

  球対称な Einstein–Yang–Mills 系で、Misner–Sharp 質量 m は
  2m/r = 1 + 2r_u r_v/Ω と書ける。Weyl の不変量は
  3(2m/r − ℓ²(1 − W²)²/r²) = 3N/r²（N = 2mr − ℓ²(1 − W²)²）であり、
  共形平坦（Weyl の不変量が 0）は 2mr = ℓ²(1 − W²)²、
  すなわち質量がすべて磁気の自己エネルギーであることと同値である。
  N は輸送の式 N_u − (r_u/r)N = Σ_u に従う。
-/
import CFT.Spherical.DumbbellShapeCircle

namespace CFT.WeylMass

/-- Weyl の不変量の表示式（定義）：
    r²/Ω · (6r_u r_v/r² − 3Ωℓ²(1 − W²)²/r⁴ + 2Ω/r²) + 1 -/
noncomputable def weylInvariant (r ru rv Om W l : ℝ) : ℝ :=
  r ^ 2 / Om * (6 * ru * rv / r ^ 2 - 3 * Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4
    + 2 * Om / r ^ 2) + 1

/-- 組立て定理（計算・軽）：Weyl の不変量は 3N/r²
    （N = 2mr − ℓ²(1 − W²)²、質量の項から磁気の自己エネルギーを引いたもの）
    であり、共形平坦（不変量が 0）は 2mr = ℓ²(1 − W²)² と同値である。
    種類：組立て定理／強さ：`CFT.DS.ds_weyl_mass`（Weyl の式）からの代数／
    仮定：r ≠ 0、Ω ≠ 0、2m/r = 1 + 2r_u r_v/Ω（Misner–Sharp 質量の定義） -/
theorem weyl_eq_three_N_div_r_sq_and_flat_iff (r ru rv Om W l m : ℝ)
    (hr : r ≠ 0) (hO : Om ≠ 0) (hm : 2 * m / r = 1 + 2 * ru * rv / Om) :
    weylInvariant r ru rv Om W l
        = 3 * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2) / r ^ 2
      ∧ (weylInvariant r ru rv Om W l = 0
        ↔ 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2) := by
  have hweyl : weylInvariant r ru rv Om W l
      = 3 * ((1 + 2 * ru * rv / Om) - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) :=
    CFT.DS.ds_weyl_mass r ru rv Om W l hr hO
  have hform : weylInvariant r ru rv Om W l
      = 3 * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2) / r ^ 2 := by
    rw [hweyl, ← hm]
    field_simp
    ring
  refine ⟨hform, ?_⟩
  rw [hform]
  constructor
  · intro h
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have h1 : 3 * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hr2
    have h2 : 2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2 = 0 := by
      have := mul_eq_zero.mp h1
      rcases this with h3 | h3
      · norm_num at h3
      · exact h3
    linarith
  · intro h
    have h1 : 2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2 = 0 := by linarith
    rw [h1]
    simp

/-- 組立て定理（計算・軽）：N = 2mr − ℓ²(1 − W²)² の輸送の式
    N_u − (r_u/r)N = Σ_u。ここで
    N_u = 2m_u r + 2mr_u + 4ℓ²WW_u(1 − W²)、
    Σ_u = 2r_uℓ²(1 − W²)²/r + 4ℓ²WW_u(1 − W²) − 4ℓ²r r_v W_u²/Ω。
    種類：組立て定理／強さ：`CFT.DS.ds_N_u` の言い換え／
    仮定：r ≠ 0、Ω ≠ 0、m_u の式（拘束と r_uv の式から得られる
    `CFT.DS.ds_mass_u` の結論）、N の定義 -/
theorem N_transport (r ru rv Om W Wu l m mu : ℝ) (hr : r ≠ 0) (hO : Om ≠ 0)
    (hmu : mu = -2 * l ^ 2 * Wu ^ 2 * rv / Om
      + ru * l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) :
    (2 * mu * r + 2 * m * ru + 4 * l ^ 2 * W * Wu * (1 - W ^ 2))
        - ru / r * (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2)
      = 2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2)
        - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om :=
  CFT.DS.ds_N_u r ru rv Om W Wu l m mu (2 * m * r - l ^ 2 * (1 - W ^ 2) ^ 2)
    hr hO hmu rfl

end CFT.WeylMass
