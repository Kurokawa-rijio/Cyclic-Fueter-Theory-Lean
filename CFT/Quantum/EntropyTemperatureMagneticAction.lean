/-
  エントロピー・温度・磁荷の Euclid 作用の組立て。

  * 基底のエントロピー：半径 ℓ の球面を地平線とする Schwarzschild 鞍点では、
    鞍点のエントロピー S = β∂_βI − I が面積則 S = A/4G（A = 4πℓ²）をみたす。
    これは入力として置くのではなく、境界の項と円錐条件から導かれた
    `CFT.GHY.schwarzschild_entropy_area` から供給される。ℓ² = 4πG/g² のもとで
    S₀ = πℓ²/G = 4π²/g²（ディラトンのない EYM での値）。
    鞍点近似 Z ≈ e^{−I} 自体は定義（入力）であり、ここでは証明しない。
  * Hawking 温度：地平線での傾き f₁ > 0 に対して、Euclid 時間の円錐の特異点が
    ない周期は β = 4π/f₁ で、温度 T = f₁/(4π) = κ/(2π)（κ = f₁/2）はその逆数。
    RN では f = (r − r₊)(r − r₋)/r² の傾き f′(r₊) = (r₊ − r₋)/r₊² を入れて
    T = (r₊ − r₋)/(4πr₊²)。極限 r₋ = r₊ では傾きも温度も 0。
  * 磁荷の Euclid 作用（G = 1）：境界の項は電荷の場合と同じく βM/2 に近づくが、
    Maxwell の体積の項は F² = 2Q²/r⁴ の符号のため +βΦQ/2（Φ = Q/r₊）となり、
    合わせて I = (β/2)(M + ΦQ) = β(M − TS)（磁荷を固定した正準集団）、
    S = βM − I = πr₊² = A/4。電荷の場合は Maxwell の項の符号が逆で
    I = (β/2)(M − ΦQ) であることと対比する。
-/
import CFT.Quantum.EntropyAreaAssembly
import CFT.Quantum.JTFromReduction
import CFT.Quantum.MagneticChargeThermo

namespace CFT.ThermoAssembly

open Filter Topology Real MeasureTheory

/-! ### 基底のエントロピー -/

/-- 種類: 組立て（面積則の定理の代入と算術）／
    強さ: S = A/4G は仮定ではなく `CFT.GHY.schwarzschild_entropy_area` の結論から
    供給される。ただし鞍点近似 Z ≈ e^{−I} は定義（入力）であり、半径 ℓ の球面の
    エントロピーを基底のエントロピー S₀ と読む同定は、仮定 2GM = ℓ として型に
    明示する。ディラトンのない EYM での値であることもこの同定の範囲内／
    仮定: G > 0、M > 0、g ≠ 0、ℓ² = 4πG/g²、地平線の半径 2GM = ℓ、
    円錐の特異点がない条件 (1/(2GM))/2 · β = 2π -/
theorem ground_entropy_from_area_law (G g l M β : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) (hradius : 2 * G * M = l)
    (hcone : (1 / (2 * G * M)) / 2 * β = 2 * π) :
    GHY.entropyFromAction (GHY.schwarzschildSaddleAction G) β (β / (8 * π * G))
        = (4 * π * l ^ 2) / (4 * G)
      ∧ GHY.entropyFromAction (GHY.schwarzschildSaddleAction G) β (β / (8 * π * G))
        = π * l ^ 2 / G
      ∧ π * l ^ 2 / G = 4 * π ^ 2 / g ^ 2
      ∧ β = 8 * π * G * M
      ∧ GHY.schwarzschildSaddleAction G β = β * M / 2
      ∧ HasDerivAt (GHY.schwarzschildSaddleAction G) (β / (8 * π * G)) β := by
  obtain ⟨hent, hact, hβ⟩ := GHY.schwarzschild_entropy_area G M β hG hM hcone
  obtain ⟨hg1, hg2, -⟩ := JT.ground_entropy G g l hG.ne' hg hl
  rw [hradius] at hent
  exact ⟨hent, hent.trans hg1, hg2, hβ, hact,
    GHY.schwarzschildSaddleAction_hasDerivAt G β hG.ne'⟩

/-- 種類: 非空性（仮定をみたす例）／強さ: 例の提示のみ／仮定: なし -/
theorem ground_entropy_nonempty :
    ∃ G g l M β : ℝ, 0 < G ∧ 0 < M ∧ g ≠ 0 ∧ l ^ 2 = 4 * π * G / g ^ 2
      ∧ 2 * G * M = l ∧ (1 / (2 * G * M)) / 2 * β = 2 * π := by
  refine ⟨1, Real.sqrt π, 2, 1, 8 * π, by norm_num, by norm_num,
    (Real.sqrt_pos.2 Real.pi_pos).ne', ?_, by norm_num, by ring⟩
  rw [Real.sq_sqrt Real.pi_pos.le]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

/-! ### Hawking 温度 -/

/-- 種類: 組立て（円錐条件と逆数の算術）／
    強さ: 温度 T = f₁/(4π) は、円錐の特異点を消す周期 β = 4π/f₁ の逆数であり、
    κ = f₁/2 として T = κ/(2π) とも一致する。Euclid 計量が地平線の近くで
    極座標の形になること自体はここでは扱わない／
    仮定: 地平線での傾き f₁ > 0 -/
theorem hawking_temperature_conical (f1 β : ℝ) (hf : 0 < f1) :
    (f1 / 2 * β = 2 * π ↔ β = 4 * π / f1)
      ∧ f1 / (4 * π) = (4 * π / f1)⁻¹
      ∧ (4 * π / f1) * (f1 / (4 * π)) = 1
      ∧ (f1 / 2) / (2 * π) = f1 / (4 * π)
      ∧ 0 < f1 / (4 * π) := by
  have hf0 : f1 ≠ 0 := hf.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  refine ⟨Thermo.conical_period f1 β hf, by rw [inv_div], ?_, ?_, by positivity⟩
  · field_simp <;> ring
  · ring

/-- 種類: 組立て（RN の傾きの微分と円錐条件を一つの定理に）／
    強さ: f = (r − r₊)(r − r₋)/r² の地平線での傾きを実際に微分して得た値に
    円錐条件を当てはめ、周期 β = 4πr₊²/(r₊ − r₋) と温度
    T = (r₊ − r₋)/(4πr₊²) が互いに逆数であること、T = κ/(2π)
    （κ は傾きの半分）であることを述べる／
    仮定: r₊ > 0、r₋ < r₊（非極限） -/
theorem rn_hawking_temperature (rp rm β : ℝ) (hp : 0 < rp) (hm : rm < rp) :
    HasDerivAt (fun r => (r - rp) * (r - rm) / r ^ 2) ((rp - rm) / rp ^ 2) rp
      ∧ (((rp - rm) / rp ^ 2) / 2 * β = 2 * π ↔ β = 4 * π * rp ^ 2 / (rp - rm))
      ∧ ((rp - rm) / rp ^ 2) / (4 * π) = (rp - rm) / (4 * π * rp ^ 2)
      ∧ (4 * π * rp ^ 2 / (rp - rm)) * ((rp - rm) / (4 * π * rp ^ 2)) = 1
      ∧ ((rp - rm) / rp ^ 2) / (4 * π) = (((rp - rm) / rp ^ 2) / 2) / (2 * π)
      ∧ 0 < (rp - rm) / (4 * π * rp ^ 2) := by
  have hrp : rp ≠ 0 := hp.ne'
  have hsub : rp - rm ≠ 0 := (sub_pos.2 hm).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hf1 : 0 < (rp - rm) / rp ^ 2 := div_pos (sub_pos.2 hm) (pow_pos hp 2)
  have hcone := Thermo.conical_period ((rp - rm) / rp ^ 2) β hf1
  rw [show 4 * π / ((rp - rm) / rp ^ 2) = 4 * π * rp ^ 2 / (rp - rm) by
    field_simp] at hcone
  refine ⟨Thermo.rn_slope rp rm hrp, hcone, ?_, ?_, ?_, ?_⟩
  · rw [div_div, mul_comm (rp ^ 2) (4 * π)]
  · field_simp <;> ring
  · ring
  · have hsub' : 0 < rp - rm := sub_pos.2 hm
    positivity

/-- 種類: 組立て（極限の場合）／
    強さ: r₋ = r₊ では傾きも温度も 0 で、円錐条件をみたす有限の周期はない
    （周期の同値自体は非極限の定理の範囲）／
    仮定: r₊ ≠ 0 -/
theorem rn_extremal_temperature_zero (rp : ℝ) (hp : rp ≠ 0) :
    HasDerivAt (fun r => (r - rp) * (r - rp) / r ^ 2) 0 rp
      ∧ (rp - rp) / (4 * π * rp ^ 2) = 0 := by
  refine ⟨?_, Thermo.extremal_cold rp⟩
  simpa using Thermo.rn_slope rp rp hp

/-- 種類: 非空性（仮定をみたす例）／強さ: 例の提示のみ／仮定: なし -/
theorem rn_hawking_nonempty :
    ∃ rp rm β : ℝ, 0 < rp ∧ rm < rp ∧ ((rp - rm) / rp ^ 2) / 2 * β = 2 * π :=
  ⟨2, 1, 16 * π, by norm_num, by norm_num, by ring⟩

/-! ### 磁荷の Euclid 作用 -/

/-- 種類: 組立て（境界の項の極限、磁荷の Maxwell の項、Smarr 関係の合成）／
    強さ: G = 1。境界の項は電荷の場合と同じ被積分関数の極限 βM/2 で、
    Maxwell の項は磁荷の F² = 2Q²/r⁴ の積分として +βΦQ/2（Φ = Q/r₊）であり、
    合わせて I = (β/2)(M + ΦQ) = β(M − TS)、S = βM − I = πr₊² = A/4。
    最後の連言は電荷の場合の極限 I = (β/2)(M − ΦQ) との対比で、符号の違いは
    Maxwell の項だけから来る。F² の同定と、τ と角度の積分が β·4π であることは
    積分の被積分関数と係数の形として型に現れる入力であり、4 次元計量からの
    導出はここでは行わない／
    仮定: r₊ > 0、βT = 1（T = (r₊ − Q²/r₊)/(4πr₊²)、M = (r₊² + Q²)/(2r₊)） -/
theorem magnetic_euclidean_action (β rp Q : ℝ) (hp : 0 < rp)
    (hβ : β * ((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2)) = 1) :
    Tendsto (fun R => -(1 / (8 * π)) * (β * (4 * π))
        * (2 * R * (1 - 2 * Thermo.Mrn rp Q / R + Q ^ 2 / R ^ 2)
          + R ^ 2 * (2 * Thermo.Mrn rp Q / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
          - 2 * R * Real.sqrt (1 - 2 * Thermo.Mrn rp Q / R + Q ^ 2 / R ^ 2))
      + 1 / (16 * π) * (β * (4 * π)) * (∫ r in Set.Ioi rp, 2 * Q ^ 2 / r ^ 4 * r ^ 2))
      atTop (𝓝 (β * (Thermo.Mrn rp Q
        - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2))))
      ∧ β * (Thermo.Mrn rp Q - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2))
        = β / 2 * (Thermo.Mrn rp Q + (Q / rp) * Q)
      ∧ FixThermo.Imag β rp Q
        = β * (Thermo.Mrn rp Q - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2))
      ∧ β * Thermo.Mrn rp Q - FixThermo.Imag β rp Q = π * rp ^ 2
      ∧ π * rp ^ 2 = (4 * π * rp ^ 2) / 4
      ∧ Tendsto (fun R => -(1 / (8 * π)) * (β * (4 * π))
          * (2 * R * (1 - 2 * Thermo.Mrn rp Q / R + Q ^ 2 / R ^ 2)
            + R ^ 2 * (2 * Thermo.Mrn rp Q / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
            - 2 * R * Real.sqrt (1 - 2 * Thermo.Mrn rp Q / R + Q ^ 2 / R ^ 2))
        + 1 / (16 * π) * (β * (4 * π))
          * (∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2))
        atTop (𝓝 (β / 2 * (Thermo.Mrn rp Q - (Q / rp) * Q))) := by
  have hMpos : 0 < Thermo.Mrn rp Q := by
    simp only [Thermo.Mrn]
    apply div_pos _ (by linarith)
    nlinarith [pow_pos hp 2, sq_nonneg Q]
  obtain ⟨hImag, hS⟩ := FixThermo.magnetic_action β rp Q hp hβ
  have hmax := FixThermo.maxwell_magnetic β rp Q hp
  have hlim := (GHY.rn_boundary_action (Thermo.Mrn rp Q) Q β hMpos).add
    (tendsto_const_nhds (x := 1 / (16 * π) * (β * (4 * π))
      * (∫ r in Set.Ioi rp, 2 * Q ^ 2 / r ^ 4 * r ^ 2)))
  have hval : β * Thermo.Mrn rp Q / 2
        + 1 / (16 * π) * (β * (4 * π))
          * (∫ r in Set.Ioi rp, 2 * Q ^ 2 / r ^ 4 * r ^ 2)
      = β * (Thermo.Mrn rp Q - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2)) :=
    hImag
  rw [hval] at hlim
  have hhalf : β * (Thermo.Mrn rp Q
        - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2))
      = β / 2 * (Thermo.Mrn rp Q + (Q / rp) * Q) := by
    have h : β * (Thermo.Mrn rp Q
          - (rp - Q ^ 2 / rp) / (4 * π * rp ^ 2) * (π * rp ^ 2))
        = β * Thermo.Mrn rp Q / 2 + β * (Q / rp) * Q / 2 := by
      rw [← hImag]
      unfold FixThermo.Imag
      rw [hmax]
    rw [h]
    ring
  exact ⟨hlim, hhalf, hImag, hS, by ring,
    GHY.rn_euclidean_action (Thermo.Mrn rp Q) Q rp β hMpos hp⟩

end CFT.ThermoAssembly
