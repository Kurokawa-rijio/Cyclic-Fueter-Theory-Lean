/-
  弱重力の条件の電気的な形と磁気的な形の同値、宇宙定数の上限の
  等号条件、安定と弱重力の窓の実現、二つの n の Casimir の値の
  範囲の分離と喉のモードの節の集合、球対称な Dirac 場の双線形と
  τ の微分および τ の係数の一意性

  * ℓ² = 4πG/g² のもとで、W ボソンの条件 (gv)²ℓ² ≤ 1、BPS 単極子の
    質量と極限の質量の比の二乗が 1 以下であること、4πGv² ≤ 1 は
    互いに同値である。首の存在を与える量 1/R² − ℓ²/R⁴ が上限
    1/(4ℓ²) に等しいのは R² = 2ℓ² のときに限る。首の安定の条件
    (m_Wℓ)² ≥ 3/4 と弱重力の条件を合わせた v² の窓
    3/(16πG) ≤ v² ≤ 1/(4πG) は空でない。
  * 主系列のウェイト Δ = ½ + iν の Casimir は −1/4 − ν² であり、
    実のウェイト h の Casimir h(h − 1) ≥ −1/4 と一致するのは
    ν = 0 かつ h = ½ の境界の場合に限る。ν = √3/2 では −1 になる。
    喉のモード e^{−s/2}cos(√3s/2) の零点はちょうど
    s = π/√3 + 2kπ/√3（k は整数）であり、間隔は 2π/√3 である。
  * 球対称な EYM–Dirac 系の成分の運動方程式のもとで、双線形
    B = 2(a₁b₁ + a₂b₂) の u 微分と τ = ½(a₂a₁_u − a₁a₂_u) の
    v 微分は、源の保存則に必要な形になる。拘束に入る項の係数を
    c(a₂a₁_u − a₁a₂_u) と置いたとき、その v 微分がすべての成分の
    データに対して保存則の要求する値に一致するなら c = ½ である。
-/
import CFT.Unification.ClaimAssemblyXIXII
import CFT.Spherical.SemiclassicalThroatAssembly
import CFT.Spherical.ClaimAssemblyXV19To28

open Real

namespace CFT.WgcCasimirDirac

/-! ### 弱重力の条件の同値、等号条件、窓の実現 -/

/-- 種類：組立て定理（電気的な弱重力の条件と磁気的な条件の同値）。
    強さ：ℓ² = 4πG/g² のもとでの代数的な主張。弱重力の予想そのもの、
    W ボソンと BPS 単極子の質量と電荷の式の導出は入力とする。
    仮定：g ≠ 0、G ≠ 0、ℓ² = 4πG/g²。
    結論：(gv)²ℓ² ≤ 1、BPS 単極子の質量と極限の質量の比の二乗が
    1 以下であること、4πGv² ≤ 1 は互いに同値である。 -/
theorem xi8_electric_magnetic_wgc_iff (G g v l : ℝ)
    (hg : g ≠ 0) (hG : G ≠ 0) (hl2 : l ^ 2 = 4 * π * G / g ^ 2) :
    ((g * v) ^ 2 * l ^ 2 ≤ 1
      ↔ (4 * π * v / g) ^ 2 / ((4 * π / g) ^ 2 / (4 * π * G)) ≤ 1)
    ∧ ((g * v) ^ 2 * l ^ 2 ≤ 1 ↔ 4 * π * G * v ^ 2 ≤ 1) := by
  have hW := CFT.WGC.wgc_W G g v l hg hl2
  have hmono := CFT.WGC.wgc_monopole G g v hg hG
  constructor
  · rw [hW, hmono]
  · rw [hW]

/-- 種類：組立て定理（宇宙定数の上限の等号条件）。
    強さ：量 1/R² − ℓ²/R⁴ に対する代数的な主張。この量が宇宙定数
    であることの同定、首の存在の条件そのものの導出は入力とする。
    仮定：R ≠ 0、ℓ ≠ 0。
    結論：1/R² − ℓ²/R⁴ = 1/(4ℓ²) であるのは R² = 2ℓ² のときに
    限る。 -/
theorem xi8_lambda_bound_equality_iff (R l : ℝ) (hR : R ≠ 0) (hl : l ≠ 0) :
    1 / R ^ 2 - l ^ 2 / R ^ 4 = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2 := by
  constructor
  · intro h
    have e := CFT.WGC.wgc_lambda_id R l hR hl
    have hsq : (l / R ^ 2 - 1 / (2 * l)) ^ 2 = 0 := by
      rw [← e, h]
      ring
    have hzero : l / R ^ 2 - 1 / (2 * l) = 0 :=
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
    have heq : l / R ^ 2 = 1 / (2 * l) := by linarith
    have hcross := (div_eq_div_iff (pow_ne_zero 2 hR)
      (mul_ne_zero (by norm_num) hl)).mp heq
    have hll : l * (2 * l) = 2 * l ^ 2 := by ring
    linarith
  · intro h
    exact CFT.WGC.wgc_lambda_eq l hl R h

/-- 種類：組立て定理（安定と弱重力の窓の実現）。
    強さ：v² の区間に対する主張。首の安定の条件 (m_Wℓ)² ≥ 3/4 の
    導出と弱重力の予想そのものは入力とする。
    仮定：G > 0。
    結論：3/(16πG) ≤ v² ≤ 1/(4πG) をみたす v が存在する。 -/
theorem xi8_window_realised (G : ℝ) (hG : 0 < G) :
    ∃ v : ℝ, 3 / (16 * π * G) ≤ v ^ 2 ∧ v ^ 2 ≤ 1 / (4 * π * G) := by
  refine ⟨Real.sqrt (7 / (32 * π * G)), ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    have e1 : 3 / (16 * π * G) = 6 / (32 * π * G) := by
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hG.ne')
        (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hG.ne')]
      ring
    rw [e1]
    exact (div_le_div_right (by positivity : (0 : ℝ) < 32 * π * G)).mpr
      (by norm_num)
  · rw [Real.sq_sqrt (by positivity)]
    have e2 : (1 : ℝ) / (4 * π * G) = 8 / (32 * π * G) := by
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hG.ne')
        (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) hG.ne')]
      ring
    rw [e2]
    exact (div_le_div_right (by positivity : (0 : ℝ) < 32 * π * G)).mpr
      (by norm_num)

/-! ### 二つの n の Casimir の分離と節の集合 -/

/-- 種類：組立て定理（主系列のウェイトの Casimir）。
    強さ：複素数のウェイト Δ = ½ + iν に対する代数的な主張。量子の
    n が離散系列の準位であること、古典の n が主系列に属することと
    いう表現の同定は主張に含めない。
    仮定：ν は実数。
    結論：Δ(Δ − 1) = −1/4 − ν² であり、これは −1/4 以下で、
    −1 に等しいのは ν² = 3/4 のときに限る。 -/
theorem xiv7_principal_weight_casimir (ν : ℝ) :
    ((1 / 2 : ℂ) + (ν : ℂ) * Complex.I)
        * (((1 / 2 : ℂ) + (ν : ℂ) * Complex.I) - 1)
      = ((-1 / 4 - ν ^ 2 : ℝ) : ℂ)
    ∧ -1 / 4 - ν ^ 2 ≤ -1 / 4
    ∧ (-1 / 4 - ν ^ 2 = -1 ↔ ν ^ 2 = 3 / 4) := by
  refine ⟨?_, by nlinarith [sq_nonneg ν], ⟨fun h => by linarith,
    fun h => by linarith⟩⟩
  have hI : ((1 / 2 : ℂ) + (ν : ℂ) * Complex.I)
        * (((1 / 2 : ℂ) + (ν : ℂ) * Complex.I) - 1)
      = -1 / 4 - (ν : ℂ) ^ 2 := by
    linear_combination (ν : ℂ) ^ 2 * Complex.I_sq
  rw [hI]
  push_cast
  ring

/-- 種類：組立て定理（実のウェイトと主系列の Casimir の範囲の分離）。
    強さ：Casimir の値の範囲だけを述べる。表現の同定は主張に含めない。
    仮定：h と ν は実数、h(h − 1) = −1/4 − ν²。
    結論：ν = 0 かつ h = ½ である。とくに ν = √3/2 の値 −1 は
    実のウェイトの Casimir にはならない。 -/
theorem xiv7_casimir_ranges_meet_only_at_boundary (h ν : ℝ)
    (hEq : h * (h - 1) = -1 / 4 - ν ^ 2) :
    ν = 0 ∧ h = 1 / 2 := by
  have key : (h - 1 / 2) ^ 2 + ν ^ 2 = 0 := by
    linear_combination hEq
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (sq_nonneg ν)).mp key
  have hν : ν = 0 :=
    pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
  have hh : h - 1 / 2 = 0 :=
    pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h1
  exact ⟨hν, by linarith⟩

/-- 種類：組立て定理（喉のモードの節の集合と間隔）。
    強さ：明示した関数の零点の完全な特徴付け。場の方程式からこの
    モードが出ること、節の数が古典の n であることの同定は主張に
    含めない。
    仮定：なし。
    結論：e^{−s/2}cos(√3s/2) = 0 であるのは、整数 k に対して
    s = π/√3 + 2kπ/√3 のときに限る。連続する節の間隔は 2π/√3
    である。 -/
theorem xiv7_throat_mode_zero_iff (s : ℝ) :
    (exp (-(s / 2)) * cos (√3 / 2 * s) = 0
      ↔ ∃ k : ℤ, s = π / √3 + (k : ℝ) * (2 * π / √3))
    ∧ ∀ k : ℤ, (π / √3 + ((k + 1 : ℤ) : ℝ) * (2 * π / √3))
        - (π / √3 + (k : ℝ) * (2 * π / √3)) = 2 * π / √3 := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  constructor
  · constructor
    · intro h
      have hcos : cos (√3 / 2 * s) = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' (exp_ne_zero _)
        · exact h'
      rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      push_cast at hk
      refine ⟨k, ?_⟩
      have hk2 : √3 * s = (2 * (k : ℝ) + 1) * π := by
        linear_combination 2 * hk
      field_simp
      linear_combination hk2
    · rintro ⟨k, rfl⟩
      have harg : √3 / 2 * (π / √3 + (k : ℝ) * (2 * π / √3))
          = (2 * (k : ℝ) + 1) * π / 2 := by
        field_simp
        ring
      have hcos : cos (√3 / 2 * (π / √3 + (k : ℝ) * (2 * π / √3))) = 0 := by
        rw [harg, Real.cos_eq_zero_iff]
        exact ⟨k, by push_cast; ring⟩
      rw [hcos, mul_zero]
  · intro k
    push_cast
    ring

/-! ### Dirac 場の双線形と τ の微分、係数の一意性 -/

/-- 種類：組立て定理（双線形 B と τ の微分）。
    強さ：成分の運動方程式が点ごとの微分の値として与えられた上での
    主張である。4 次元から 2 次元の作用への縮約、場の方程式そのもの
    の導出は含まない。
    仮定：μ = Wν、成分の運動方程式 a₁_v = μb₂、a₂_v = −μb₁、
    b₁_u = μa₂、b₂_u = −μa₁ とその u 微分。
    結論：B = 2(a₁b₁ + a₂b₂) の u 微分の式は
    2(a₁_u b₁ + a₂_u b₂) に等しく、τ = ½(a₂a₁_u − a₁a₂_u) の
    v 微分の式は (μ_u B − Wν B_u)/4 に等しい。 -/
theorem xv27_B_tau_derivatives
    (a1 a2 b1 b2 a1u a2u b1u b2u a1v a2v a1uv a2uv mu muu W nu : ℝ)
    (hmu : mu = W * nu)
    (ha1v : a1v = mu * b2) (ha2v : a2v = -(mu * b1))
    (hb1u : b1u = mu * a2) (hb2u : b2u = -(mu * a1))
    (ha1uv : a1uv = muu * b2 - mu ^ 2 * a1)
    (ha2uv : a2uv = -(muu * b1) - mu ^ 2 * a2) :
    2 * (a1u * b1 + a1 * b1u + a2u * b2 + a2 * b2u)
        = 2 * (a1u * b1 + a2u * b2)
      ∧ (a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv) / 2
        = (muu * (2 * (a1 * b1 + a2 * b2))
            - W * nu * (2 * (a1u * b1 + a2u * b2))) / 4 := by
  refine ⟨CFT.SC.sc_B_u a1 a2 b1 b2 a1u a2u b1u b2u mu hb1u hb2u, ?_⟩
  have htv := CFT.SC.sc_tau_v a1 a2 b1 b2 a1u a2u a1v a2v a1uv a2uv
    mu muu ha1v ha2v ha1uv ha2uv
  rw [htv, ← hmu]

/-- 種類：組立て定理（τ の係数の一意性）。
    強さ：成分の運動方程式が点ごとの微分の値として与えられた上での
    主張である。4 次元から 2 次元の作用への縮約は含まない。
    仮定：係数 c に対して、すべての成分のデータと運動方程式のもとで
    c(a₂a₁_u − a₁a₂_u) の v 微分の式が、源の保存則の要求する値
    (μ_u B − μB_u)/4（ただし B = 2(a₁b₁ + a₂b₂)、
    B_u = 2(a₁_u b₁ + a₂_u b₂)）に一致すること。
    結論：c = ½ である。 -/
theorem xv27_tau_coefficient_unique (c : ℝ)
    (hc : ∀ a1 a2 b1 b2 a1u a2u a1v a2v a1uv a2uv mu muu : ℝ,
      a1v = mu * b2 → a2v = -(mu * b1) →
      a1uv = muu * b2 - mu ^ 2 * a1 →
      a2uv = -(muu * b1) - mu ^ 2 * a2 →
      c * (a2v * a1u + a2 * a1uv - a1v * a2u - a1 * a2uv)
        = (muu * (2 * (a1 * b1 + a2 * b2))
            - mu * (2 * (a1u * b1 + a2u * b2))) / 4) :
    c = 1 / 2 := by
  have h := hc 0 0 0 1 0 1 1 0 1 0 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith

end CFT.WgcCasimirDirac
