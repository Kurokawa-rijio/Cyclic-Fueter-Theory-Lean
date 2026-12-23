/-
  鍵 K1（XV.1・XIV.8 の共通部分、段 a）：共形の枠の Einstein テンソルと拘束 N±、M。

  計量 g = Ω²(−dη² + dχ² + sin²χ dΩ₂²)、すなわち球対称計量で N = A = Ω、R = Ω sin χ の場合に、
  Einstein テンソルの成分（`CFT.DiagonalMetricCurvature.einSph`、成分公式は `einsteinOf_sphJet` で導出済み）を
  Ω の偏微分で書く。磁気の Yang–Mills の ansatz W(η, χ) の応力（κ = 8πG、ℓ² = 4πG/g²）
    κT_ηη = 2ℓ²((W_η² + W_χ²)/r² + Ω²(1 − W²)²/(2r⁴))、κT_χχ = 2ℓ²((W_η² + W_χ²)/r² − Ω²(1 − W²)²/(2r⁴))、
    κT_ηχ = 4ℓ² W_η W_χ/r²、κT_θθ = ℓ²(1 − W²)²/r²（r = Ω sin χ）
  を入れると、Einstein 方程式の四つの成分は次の四つと同値になる。
    トレース：Ω_ηη − Ω_χχ − 2cot χ Ω_χ + Ω = 0、
    M：2Ω(Ω_ηη − Ω_χχ) + 4Ω² − 8cot χ ΩΩ_χ + 2(Ω_η² − Ω_χ²) = 2ℓ²(1 − W²)²/sin⁴χ、
    N±：2Ω² − 2Ω(Ω_ηη + Ω_χχ ± 2Ω_ηχ) + 4(Ω_η ± Ω_χ)² = 4ℓ²(W_η ± W_χ)²/sin²χ。

  変数は一点での値（s = sin χ、c = cos χ、su = sin θ、cu = cos θ）。
  残る同定：偏微分の値が実際の関数のものであること（次の段）、応力の成分の形が Yang–Mills の作用から出ること。
-/
import CFT.Geometry.DiagonalMetricCurvature

namespace CFT.ConformalEinstein

open CFT.DiagonalMetricCurvature

/-- 共形の枠の Einstein テンソルの表（定義）：`einSph` に N = A = Ω、R = Ωs と、その偏微分
    R_η = Ω_η s、R_χ = Ω_χ s + Ωc、R_ηη = Ω_ηη s、R_ηχ = Ω_ηχ s + Ω_η c、R_χχ = Ω_χχ s + 2Ω_χ c − Ωs を入れる -/
noncomputable def einConf (O s c su cu Oe Oc Oee Oec Occ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  einSph O O (O * s) su cu Oe Oc Oe Oc (Oe * s) (Oc * s + O * c)
    Oee Oec Occ Oee Oec Occ (Oee * s) (Oec * s + Oe * c) (Occ * s + 2 * Oc * c - O * s)

variable (O s c su cu Oe Oc Oee Oec Occ : ℝ)

/-- 補題（軽）：`einConf` は計量の jet から組み立てた Einstein テンソルに等しい（成分公式の代入）。
    仮定：Ω, s, su ≠ 0 -/
theorem einConf_eq_einsteinOf (hO : O ≠ 0) (hs : s ≠ 0) (hsu : su ≠ 0) :
    einsteinOf (diagMetric (sphH O O (O * s) su)) (diagInv (sphH O O (O * s) su))
        (sphJet O O (O * s) su cu Oe Oc Oe Oc (Oe * s) (Oc * s + O * c)
          Oee Oec Occ Oee Oec Occ (Oee * s) (Oec * s + Oe * c) (Occ * s + 2 * Oc * c - O * s)).chr2
        (sphJet O O (O * s) su cu Oe Oc Oe Oc (Oe * s) (Oc * s + O * c)
          Oee Oec Occ Oee Oec Occ (Oee * s) (Oec * s + Oe * c) (Occ * s + 2 * Oc * c - O * s)).dchr2
      = einConf O s c su cu Oe Oc Oee Oec Occ :=
  einsteinOf_sphJet O O (O * s) su cu Oe Oc Oe Oc (Oe * s) (Oc * s + O * c)
    Oee Oec Occ Oee Oec Occ (Oee * s) (Oec * s + Oe * c) (Occ * s + 2 * Oc * c - O * s)
    hO hO (mul_ne_zero hO hs) hsu

/-- 計算（中）：G_ηη = (3Ω² − 4cot χ ΩΩ_χ − 2ΩΩ_χχ + Ω_χ² + 3Ω_η²)/Ω²。仮定：Ω, s ≠ 0、s² + c² = 1 -/
theorem einConf_tt (hO : O ≠ 0) (hs : s ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    einConf O s c su cu Oe Oc Oee Oec Occ 0 0
      = (3 * O ^ 2 - 4 * (c / s) * O * Oc - 2 * O * Occ + Oc ^ 2 + 3 * Oe ^ 2) / O ^ 2 := by
  have e : einConf O s c su cu Oe Oc Oee Oec Occ 0 0
      = (O ^ 3 * O ^ 2 + O ^ 3 * (Oe * s) ^ 2 + 2 * O ^ 2 * Oe * (O * s) * (Oe * s)
          - 2 * O * O ^ 2 * (O * s) * (Occ * s + 2 * Oc * c - O * s) - O * O ^ 2 * (Oc * s + O * c) ^ 2
          + 2 * Oc * O ^ 2 * (O * s) * (Oc * s + O * c)) / (O ^ 3 * (O * s) ^ 2) := rfl
  have h : einConf O s c su cu Oe Oc Oee Oec Occ 0 0
      - (3 * O ^ 2 - 4 * (c / s) * O * Oc - 2 * O * Occ + Oc ^ 2 + 3 * Oe ^ 2) / O ^ 2
      = -(s ^ 2 + c ^ 2 - 1) / s ^ 2 := by
    rw [e]
    field_simp
    ring1
  rw [h1, sub_self, neg_zero, zero_div] at h
  linarith

/-- 計算（中）：G_ηχ = (−2ΩΩ_ηχ + 4Ω_ηΩ_χ)/Ω²。仮定：Ω, s ≠ 0 -/
theorem einConf_tx (hO : O ≠ 0) (hs : s ≠ 0) :
    einConf O s c su cu Oe Oc Oee Oec Occ 0 1 = (-2 * O * Oec + 4 * Oe * Oc) / O ^ 2 := by
  have e : einConf O s c su cu Oe Oc Oee Oec Occ 0 1
      = -2 * (O * O * (Oec * s + Oe * c) - O * Oc * (Oe * s) - Oe * O * (Oc * s + O * c))
          / (O * O * (O * s)) := rfl
  rw [e]
  field_simp
  ring1

/-- 計算（中）：G_χχ = (−Ω² + 4cot χ ΩΩ_χ − 2ΩΩ_ηη + 3Ω_χ² + Ω_η²)/Ω²。仮定：Ω, s ≠ 0、s² + c² = 1 -/
theorem einConf_xx (hO : O ≠ 0) (hs : s ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    einConf O s c su cu Oe Oc Oee Oec Occ 1 1
      = (-O ^ 2 + 4 * (c / s) * O * Oc - 2 * O * Oee + 3 * Oc ^ 2 + Oe ^ 2) / O ^ 2 := by
  have e : einConf O s c su cu Oe Oc Oee Oec Occ 1 1
      = -(O ^ 2 * O ^ 3 + 2 * O ^ 2 * O * (O * s) * (Oee * s) + O ^ 2 * O * (Oe * s) ^ 2
          - 2 * O ^ 2 * Oe * (O * s) * (Oe * s) - O ^ 3 * (Oc * s + O * c) ^ 2
          - 2 * O ^ 2 * Oc * (O * s) * (Oc * s + O * c)) / (O ^ 3 * (O * s) ^ 2) := rfl
  have h : einConf O s c su cu Oe Oc Oee Oec Occ 1 1
      - (-O ^ 2 + 4 * (c / s) * O * Oc - 2 * O * Oee + 3 * Oc ^ 2 + Oe ^ 2) / O ^ 2
      = (s ^ 2 + c ^ 2 - 1) / s ^ 2 := by
    rw [e]
    field_simp
    ring1
  rw [h1, sub_self, zero_div] at h
  linarith

/-- 計算（中）：G_θθ = s²(−Ω² + 2ΩΩ_χχ − 2ΩΩ_ηη + 2cot χ ΩΩ_χ − Ω_χ² + Ω_η²)/Ω²。仮定：Ω, s ≠ 0 -/
theorem einConf_thth (hO : O ≠ 0) (hs : s ≠ 0) :
    einConf O s c su cu Oe Oc Oee Oec Occ 2 2
      = s ^ 2 * (-O ^ 2 + 2 * O * Occ - 2 * O * Oee + 2 * (c / s) * O * Oc - Oc ^ 2 + Oe ^ 2) / O ^ 2 := by
  have e : einConf O s c su cu Oe Oc Oee Oec Occ 2 2
      = -(O * s) * (O ^ 3 * O * (Oee * s) - O ^ 3 * Oe * (Oe * s) + O ^ 2 * Oe * O * (Oe * s)
          - O ^ 2 * Oe * Oe * (O * s) + O ^ 2 * Oee * O * (O * s) - O * O ^ 3 * (Occ * s + 2 * Oc * c - O * s)
          - O * O ^ 2 * Oc * (Oc * s + O * c) - O * O ^ 2 * Occ * (O * s) + Oc * O ^ 3 * (Oc * s + O * c)
          + Oc * O ^ 2 * Oc * (O * s)) / (O ^ 3 * O ^ 3) := rfl
  rw [e]
  field_simp
  ring1

/-- 磁気の ansatz の Einstein 方程式の四つの成分（定義）。l は ℓ（ℓ² = 4πG/g²）、We, Wc は W_η, W_χ -/
def EymComponents (l O s c su cu Oe Oc Oee Oec Occ W We Wc : ℝ) : Prop :=
  einConf O s c su cu Oe Oc Oee Oec Occ 0 0
      = 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * s) ^ 2 + O ^ 2 * (1 - W ^ 2) ^ 2 / (2 * (O * s) ^ 4)) ∧
  einConf O s c su cu Oe Oc Oee Oec Occ 0 1 = 4 * l ^ 2 * (We * Wc) / (O * s) ^ 2 ∧
  einConf O s c su cu Oe Oc Oee Oec Occ 1 1
      = 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * s) ^ 2 - O ^ 2 * (1 - W ^ 2) ^ 2 / (2 * (O * s) ^ 4)) ∧
  einConf O s c su cu Oe Oc Oee Oec Occ 2 2 = l ^ 2 * (1 - W ^ 2) ^ 2 / (O * s) ^ 2

/-- XV.1 の拘束（定理・重）：Einstein 方程式の四つの成分 ⇔ トレースの方程式（Ω の線形の式）と、
    Ω と W をつなぐ三つの拘束 M、N₊、N₋。仮定：Ω, s ≠ 0、s² + c² = 1 -/
theorem eym_iff_trace_and_constraints (l W We Wc : ℝ) (hO : O ≠ 0) (hs : s ≠ 0) (h1 : s ^ 2 + c ^ 2 = 1) :
    EymComponents l O s c su cu Oe Oc Oee Oec Occ W We Wc ↔
      (Oee - Occ - 2 * (c / s) * Oc + O = 0 ∧
       2 * O * (Oee - Occ) + 4 * O ^ 2 - 8 * (c / s) * O * Oc + 2 * (Oe ^ 2 - Oc ^ 2)
          = 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / s ^ 4 ∧
       2 * O ^ 2 - 2 * O * (Oee + Occ + 2 * Oec) + 4 * (Oe + Oc) ^ 2 = 4 * l ^ 2 * (We + Wc) ^ 2 / s ^ 2 ∧
       2 * O ^ 2 - 2 * O * (Oee + Occ - 2 * Oec) + 4 * (Oe - Oc) ^ 2 = 4 * l ^ 2 * (We - Wc) ^ 2 / s ^ 2) := by
  have hO2 : O ^ 2 ≠ 0 := pow_ne_zero 2 hO
  -- 右辺を 1/Ω² でくくる
  have r00 : 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * s) ^ 2 + O ^ 2 * (1 - W ^ 2) ^ 2 / (2 * (O * s) ^ 4))
      = (2 * l ^ 2 * (We ^ 2 + Wc ^ 2) / s ^ 2 + l ^ 2 * (1 - W ^ 2) ^ 2 / s ^ 4) / O ^ 2 := by
    first | ring1 | (field_simp; ring1) | (field_simp; left; ring1) | (field_simp; done)
  have r01 : 4 * l ^ 2 * (We * Wc) / (O * s) ^ 2 = (4 * l ^ 2 * (We * Wc) / s ^ 2) / O ^ 2 := by
    first | ring1 | (field_simp; ring1) | (field_simp; left; ring1) | (field_simp; done)
  have r11 : 2 * l ^ 2 * ((We ^ 2 + Wc ^ 2) / (O * s) ^ 2 - O ^ 2 * (1 - W ^ 2) ^ 2 / (2 * (O * s) ^ 4))
      = (2 * l ^ 2 * (We ^ 2 + Wc ^ 2) / s ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2 / s ^ 4) / O ^ 2 := by
    first | ring1 | (field_simp; ring1) | (field_simp; left; ring1) | (field_simp; done)
  have hs4 : ∀ z : ℝ, s ^ 2 * (z / s ^ 4) = z / s ^ 2 := by
    intro z
    first | (rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring1, ← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 hs)]) | (field_simp; ring1) | (field_simp; left; ring1)
  have r22 : l ^ 2 * (1 - W ^ 2) ^ 2 / (O * s) ^ 2 = s ^ 2 * (l ^ 2 * (1 - W ^ 2) ^ 2 / s ^ 4) / O ^ 2 := by
    first | (rw [hs4]; ring1) | (field_simp; ring1) | (field_simp; left; ring1) | (field_simp; done)
  unfold EymComponents
  rw [einConf_tt O s c su cu Oe Oc Oee Oec Occ hO hs h1, einConf_tx O s c su cu Oe Oc Oee Oec Occ hO hs,
    einConf_xx O s c su cu Oe Oc Oee Oec Occ hO hs h1, einConf_thth O s c su cu Oe Oc Oee Oec Occ hO hs,
    r00, r01, r11, r22, div_left_inj' hO2, div_left_inj' hO2, div_left_inj' hO2, div_left_inj' hO2,
    mul_right_inj' (pow_ne_zero 2 hs)]
  constructor
  · rintro ⟨h00, h01, h11, h22⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h6 : 6 * O * (Oee - Occ - 2 * (c / s) * Oc + O) = 0 := by
        linear_combination h00 - h11 - 2 * h22
      exact (mul_eq_zero.mp h6).resolve_left (mul_ne_zero (by norm_num) hO)
    · linear_combination h00 - h11
    · linear_combination h00 + h11 + 2 * h01
    · linear_combination h00 + h11 - 2 * h01
  · rintro ⟨hT, hM, hP, hN⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℝ) * hM + (1 / 4 : ℝ) * hP + (1 / 4 : ℝ) * hN
    · linear_combination (1 / 4 : ℝ) * hP - (1 / 4 : ℝ) * hN
    · linear_combination (1 / 4 : ℝ) * hP + (1 / 4 : ℝ) * hN - (1 / 2 : ℝ) * hM
    · linear_combination (1 / 2 : ℝ) * hM - 3 * O * hT

end CFT.ConformalEinstein
