/-
  接合の縫い目、首（円柱）の族、一様なモードの量子化。

  物理の計量は g = Ω²ĝ（ĝ は静的宇宙 ℝ × S³、座標 (η, u)、面積半径
  r = Ω sin u、固有距離 dρ = Ω du）とする。このとき W = r′（′ は ρ 微分）は
  一般に W = cos u + (Ω′/Ω) sin u であり、接合 u = π/2 では帽子と首で
  Ω と Ω′ が一致し、Ω″ だけが 0 と ℓ に分かれる。

  首の円柱（W = 0、半径 R、ν′ = k 定数）は、磁荷の尺度 ℓ を一般に保つと
  Λ = 1/R² − ℓ²/R⁴、k² = (2ℓ² − R²)/R⁴ をみたす。Λ ≤ 1/(4ℓ²) で等号は
  R = √2ℓ、Λ = 0 では R = ℓ。k² の符号が時間の向きの曲がりを決め、
  k² < 0 の場合は実数の k では表せない。

  一様なモード Ω(η) は質量 M = 3π/(2G)、振動数 1 の振動子で、エネルギー
  の符号は負である。準位 (M/2)ℓ² = n + ½ を課すと ℓ² = (2n + 1)/M、
  ℓ²/G = 4(n + ½)/(3π) となり、古典の拘束は ℓ² = 4πG/g²、YM 側を障壁の
  頂上の値 K とおけば g²/(4π) = 3π/(4n + 2) である。
-/
import CFT.Spherical.ConformalFrameOmega
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.OmegaCloseItems
import CFT.Quantum.OmegaQuantumGeometry

open Real

namespace CFT.Assembly

/-- 物理の W = r′ の一般形:r = Ω sin u、dρ = Ω du のもとで
    r′ = (Ω′ sin u + Ω cos u)/Ω = cos u + (Ω′/Ω) sin u。
    Ω と Ω′ は任意の値でよい（Ω ≠ 0 のみ）。 -/
theorem w_prime_general (Ω Ω' u : ℝ) (hΩ : Ω ≠ 0) :
    (Ω' * sin u + Ω * cos u) / Ω = cos u + (Ω' / Ω) * sin u := by
  field_simp
  ring

/-- 接合の跳びは倍率の 2 階微分の縫い目である:u = π/2 で首 Ω = ℓ/sin u と
    帽子（時間対称、u 方向には定数 Ω = ℓ）は Ω = ℓ、Ω′ = 0 で一致し、
    Ω″ は首で ℓ、帽子で 0 に分かれる（ℓ ≠ 0 なら実際に異なる）。
    物理の W = r′ は一般に cos u + (Ω′/Ω) sin u で、首では 0、
    帽子では cos u になる。 -/
theorem headline_seam (l u : ℝ) (hl : l ≠ 0) (hs : sin u ≠ 0) :
    (l / sin (π / 2) = l ∧ -(l * cos (π / 2)) / sin (π / 2) ^ 2 = 0
      ∧ l * (1 + cos (π / 2) ^ 2) / sin (π / 2) ^ 3 = l)
    ∧ (HasDerivAt (fun _ : ℝ => l) 0 (π / 2)
      ∧ HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (π / 2))
    ∧ l / sin (π / 2) = l ∧ -(l * cos (π / 2)) / sin (π / 2) ^ 2 = 0
    ∧ l * (1 + cos (π / 2) ^ 2) / sin (π / 2) ^ 3 ≠ 0
    ∧ (∀ Ω Ω' v : ℝ, Ω ≠ 0 →
        (Ω' * sin v + Ω * cos v) / Ω = cos v + (Ω' / Ω) * sin v)
    ∧ ((-(l * cos u) / sin u ^ 2) * sin u + l / sin u * cos u) / (l / sin u) = 0
    ∧ (0 * sin u + l * cos u) / l = cos u := by
  obtain ⟨h1, h2, h3⟩ := CFT.Conformal.junction_seam l
  obtain ⟨h4, h5⟩ := CFT.Conformal.r_prime_conformal l u hl hs
  refine ⟨⟨h1, h2, h3⟩, ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩, h1, h2, ?_,
    fun Ω Ω' v hΩ => w_prime_general Ω Ω' v hΩ, h4, h5⟩
  rw [h3]
  exact hl

/-- 首（円柱）の族、一般の ℓ:W = 0、半径 R、ν′ = k（定数）の円柱の方程式
    0 = 1 − R²(ℓ²/R⁴ + Λ)、k² = ℓ²/R⁴ − Λ は
    Λ = 1/R² − ℓ²/R⁴、k² = (2ℓ² − R²)/R⁴ と同値である。
    Λ ≤ 1/(4ℓ²) で、等号は R² = 2ℓ²（R, ℓ > 0 なら R = √2ℓ）のとき
    ちょうどそのときに限る。Λ = 0 なら R² = ℓ²（R, ℓ > 0 なら R = ℓ）。
    k² の符号は R² と 2ℓ² の大小で決まり（k² > 0:AdS₂ × S²、
    k² = 0:平坦 × S²）、R² > 2ℓ² の場合（dS₂ × S²）は実数の k では
    表せない。ℓ = 1 の規格化では従来の形 Λ = 1/R² − 1/R⁴ ≤ 1/4 に戻る。 -/
theorem headline_cylinder_family (R L k l : ℝ) (hR : R ≠ 0) (hl : l ≠ 0)
    (hfam : 0 = 1 - R ^ 2 * (l ^ 2 / R ^ 4 + L) ∧ k ^ 2 = l ^ 2 / R ^ 4 - L) :
    L = 1 / R ^ 2 - l ^ 2 / R ^ 4
    ∧ k ^ 2 = (2 * l ^ 2 - R ^ 2) / R ^ 4
    ∧ L ≤ 1 / (4 * l ^ 2)
    ∧ (L = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2)
    ∧ (0 < R → 0 < l → L = 1 / (4 * l ^ 2) → R = √2 * l)
    ∧ (L = 0 → R ^ 2 = l ^ 2)
    ∧ (0 < R → 0 < l → L = 0 → R = l)
    ∧ (0 < k ^ 2 ↔ R ^ 2 < 2 * l ^ 2)
    ∧ (k ^ 2 = 0 ↔ R ^ 2 = 2 * l ^ 2)
    ∧ (2 * l ^ 2 < R ^ 2 → ∀ k' : ℝ, k' ^ 2 ≠ (2 * l ^ 2 - R ^ 2) / R ^ 4)
    ∧ (l = 1 → L = 1 / R ^ 2 - 1 / R ^ 4 ∧ L ≤ 1 / 4 ∧ k ^ 2 = (2 - R ^ 2) / R ^ 4) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hR4 : (0 : ℝ) < R ^ 4 := by positivity
  -- 円柱の方程式から Λ と k² の形を解く
  have hL : L = 1 / R ^ 2 - l ^ 2 / R ^ 4 := by
    have h1 : R ^ 2 * (l ^ 2 / R ^ 4 + L) = 1 := by linarith [hfam.1]
    have e : L = (R ^ 2 * (l ^ 2 / R ^ 4 + L)) / R ^ 2 - l ^ 2 / R ^ 4 := by
      field_simp
      ring
    rw [h1] at e
    rw [e]
  have hk : k ^ 2 = (2 * l ^ 2 - R ^ 2) / R ^ 4 := by
    rw [hfam.2, hL]
    field_simp
    ring
  -- 上限:1/(4ℓ²) − Λ = ℓ²(1/R² − 1/(2ℓ²))²
  have hdiff : 1 / (4 * l ^ 2) - L = l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 := by
    rw [hL]
    field_simp
    ring
  have hmax : L ≤ 1 / (4 * l ^ 2) := by
    have hsq : (0 : ℝ) ≤ l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 := by positivity
    linarith
  have heq : L = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2 := by
    constructor
    · intro h
      have h0 : l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 = 0 := by linarith
      have h1 : (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left hl2
      have h2 : 1 / R ^ 2 = 1 / (2 * l ^ 2) := by
        have := (pow_eq_zero_iff two_ne_zero).mp h1
        linarith
      rw [div_eq_div_iff hR2 (mul_ne_zero (by norm_num) hl2)] at h2
      linarith
    · intro h
      have h2 : (1 : ℝ) / R ^ 2 = 1 / (2 * l ^ 2) := by
        rw [h]
      have h3 : l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 = 0 := by
        rw [h2]; simp
      linarith
  refine ⟨hL, hk, hmax, heq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 等号の場合 R = √2ℓ
    intro hRp hlp h
    have hsq2 : R ^ 2 = 2 * l ^ 2 := heq.mp h
    have hsqrt : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfact : (R - √2 * l) * (R + √2 * l) = 0 := by
      linear_combination hsq2 - l ^ 2 * hsqrt
    have hpos : (0 : ℝ) < R + √2 * l := by
      have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    rcases mul_eq_zero.mp hfact with h' | h'
    · linarith
    · linarith
  · -- Λ = 0 なら R² = ℓ²
    intro h0
    rw [h0] at hL
    have e : (R ^ 2 - l ^ 2) / R ^ 4 = 0 := by
      rw [show (R ^ 2 - l ^ 2) / R ^ 4 = 1 / R ^ 2 - l ^ 2 / R ^ 4 by
        field_simp; ring]
      exact hL.symm
    have h' : R ^ 2 - l ^ 2 = 0 :=
      ((div_eq_zero_iff).mp e).resolve_right (pow_ne_zero 4 hR)
    linarith
  · -- Λ = 0、R, ℓ > 0 なら R = ℓ
    intro hRp hlp h0
    have hsq2 : R ^ 2 = l ^ 2 := by
      rw [h0] at hL
      have e : (R ^ 2 - l ^ 2) / R ^ 4 = 0 := by
        rw [show (R ^ 2 - l ^ 2) / R ^ 4 = 1 / R ^ 2 - l ^ 2 / R ^ 4 by
          field_simp; ring]
        exact hL.symm
      have h' : R ^ 2 - l ^ 2 = 0 :=
        ((div_eq_zero_iff).mp e).resolve_right (pow_ne_zero 4 hR)
      linarith
    have hfact : (R - l) * (R + l) = 0 := by linear_combination hsq2
    rcases mul_eq_zero.mp hfact with h' | h'
    · linarith
    · linarith
  · -- k² > 0 ⇔ R² < 2ℓ²
    rw [hk]
    constructor
    · intro h
      have := (div_pos_iff).mp h
      rcases this with ⟨h1, -⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    · intro h
      exact div_pos (by linarith) hR4
  · -- k² = 0 ⇔ R² = 2ℓ²
    rw [hk]
    constructor
    · intro h
      have h' : 2 * l ^ 2 - R ^ 2 = 0 :=
        ((div_eq_zero_iff).mp h).resolve_right (pow_ne_zero 4 hR)
      linarith
    · intro h
      rw [show 2 * l ^ 2 - R ^ 2 = 0 by linarith]
      simp
  · -- R² > 2ℓ² では実数の k で表せない
    intro h k' hk'
    have hneg : (2 * l ^ 2 - R ^ 2) / R ^ 4 < 0 :=
      div_neg_of_neg_of_pos (by linarith) hR4
    rw [← hk'] at hneg
    exact not_lt_of_ge (sq_nonneg k') hneg
  · -- ℓ = 1 の規格化
    intro hl1
    subst hl1
    refine ⟨by simpa using hL, by simpa using hmax, by simpa using hk⟩

/-- 一様なモードの量子化（仮定を明示した形）:Ω は質量 M = 3π/(2G)、
    振動数 1 の振動子である。作用の係数 (1/(16πG))·6·2π² は M/2 に等しく、
    エネルギー H_Ω = −(M/2)(Ω̇² + Ω²) の符号は負である（G > 0）。
    準位 (M/2)ℓ² = n + ½ を課すことと ℓ² = (2n + 1)/M は同値で、
    そのとき ℓ²/G = 4(n + ½)/(3π)。古典の拘束（全エネルギー 0）は
    (M/2)ℓ² = 3π²/g² ⇔ ℓ² = 4πG/g²。YM 側を障壁の頂上の値
    K = 3π²/g²（ポテンシャル K(1 − f²)² の f = 0 での値）とおき
    K = n + ½ を課せば g²/(4π) = 3π/(4n + 2)（半古典）。 -/
theorem headline_uniform_mode_quantization (G g l K : ℝ) (n : ℕ)
    (hG : G ≠ 0) (hg : g ≠ 0)
    (hΩ : (3 * π / (2 * G)) / 2 * l ^ 2 = n + 1 / 2)
    (hKdef : K = 3 * π ^ 2 / g ^ 2) (hK : K = n + 1 / 2) :
    (3 * π / (2 * G)) / 2 = 3 * π / (4 * G)
    ∧ 1 / (16 * π * G) * 6 * (2 * π ^ 2) = (3 * π / (2 * G)) / 2
    ∧ (∀ η : ℝ, HasDerivAt (fun e => cos e) (-sin η) η
        ∧ HasDerivAt (fun e => -sin e) (-cos η) η)
    ∧ (0 < G → ∀ v x : ℝ, -((3 * π / (2 * G)) / 2) * (v ^ 2 + x ^ 2) ≤ 0)
    ∧ ((3 * π / (2 * G)) / 2 * l ^ 2 = n + 1 / 2
        ↔ l ^ 2 = (2 * n + 1) / (3 * π / (2 * G)))
    ∧ l ^ 2 = (2 * n + 1) / (3 * π / (2 * G))
    ∧ l ^ 2 / G = 4 * (n + 1 / 2) / (3 * π)
    ∧ ((3 * π / (2 * G)) / 2 * l ^ 2 = 3 * π ^ 2 / g ^ 2
        ↔ l ^ 2 = 4 * π * G / g ^ 2)
    ∧ K * (1 - 0 ^ 2) ^ 2 = K
    ∧ g ^ 2 / (4 * π) = 3 * π / (4 * n + 2) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hM : (3 * π / (2 * G)) ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero (by norm_num) hG)
    exact mul_ne_zero (by norm_num) hπ
  have hhalf : (3 * π / (2 * G)) / 2 = 3 * π / (4 * G) := by
    field_simp
    ring
  have hcoeff : 1 / (16 * π * G) * 6 * (2 * π ^ 2) = (3 * π / (2 * G)) / 2 := by
    rw [CFT.OQ.oq_energy_coeff G hG, hhalf]
  have hfreq : ∀ η : ℝ, HasDerivAt (fun e => cos e) (-sin η) η
      ∧ HasDerivAt (fun e => -sin e) (-cos η) η := by
    intro η
    refine ⟨hasDerivAt_cos η, ?_⟩
    simpa using (hasDerivAt_sin η).neg
  have hsign : 0 < G → ∀ v x : ℝ,
      -((3 * π / (2 * G)) / 2) * (v ^ 2 + x ^ 2) ≤ 0 := by
    intro hGpos v x
    have hMpos : (0 : ℝ) < (3 * π / (2 * G)) / 2 := by
      apply div_pos _ (by norm_num)
      exact div_pos (mul_pos (by norm_num) pi_pos) (mul_pos (by norm_num) hGpos)
    have hsq : (0 : ℝ) ≤ v ^ 2 + x ^ 2 := by positivity
    nlinarith [mul_nonneg hMpos.le hsq]
  have hlevel : (3 * π / (2 * G)) / 2 * l ^ 2 = n + 1 / 2
      ↔ l ^ 2 = (2 * n + 1) / (3 * π / (2 * G)) :=
    CFT.OC.oc_omega_level (3 * π / (2 * G)) l n hM
  have hYM : 3 * π ^ 2 / g ^ 2 = n + 1 / 2 := by rw [← hKdef]; exact hK
  have hΩ' : 3 * π / (4 * G) * l ^ 2 = n + 1 / 2 := by
    rw [← hhalf]; exact hΩ
  obtain ⟨hlG, hgq⟩ := CFT.OQ.oq_quantized_scale G g l n hG hg hΩ' hYM
  have hclassical : (3 * π / (2 * G)) / 2 * l ^ 2 = 3 * π ^ 2 / g ^ 2
      ↔ l ^ 2 = 4 * π * G / g ^ 2 := by
    rw [hhalf]
    exact CFT.OQ.oq_classical_scale G g l hG hg
  exact ⟨hhalf, hcoeff, hfreq, hsign, hlevel, hlevel.mp hΩ, hlG,
    hclassical, (CFT.OC.oc_well K (by
      rw [hKdef]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))
        (pow_ne_zero 2 hg))).1, hgq⟩

end CFT.Assembly
