/-
  完成の第 1 段（完全対称）：条件 1（場の量子化）の残りと、背景の安定性 A2 第2段・A1-10 を閉じる

  ■ F2（ディラック場）。右からの掛け算が生む左不変な枠 X_a と左からの掛け算が生む Y_a は可換（ℍ の結合法則）。
    q, qi, qj, qk と q, iq, jq, kq がどちらも長さ |q| の直交する組であることからラグランジュの恒等式
    |x|²|∇f|² = (x·∇f)² + Σ(X_a f)² が出て、ΣX_a² = ΣY_a² = r²Δ − E(E + 2)（E はオイラー作用素）。次数 k の調和多項式の
    上で −k(k + 2) なので j_L = j_R = k/2。D = −(2σ·L + 3/2) の固有値は ∓(n + 3/2)、表現は (n/2, (n+1)/2) と
    ((n+1)/2, n/2)、重複度はどちらも (n + 1)(n + 2)（`dirac_degeneracy`）。場は
        ψ = Σ_n Σ_μ [b e^{−iω_nη}u + d† e^{iω_nη}v]，ω_n = n + 3/2
    で、有限切断の CAR は既存の F2JordanWignerGeneral。無限モードの極限は Lean の外。
  ■ F3（マクスウェル・線形 YM）。PG = 2G、DG = C から (P − 2)(P² − 2P + c) = 0、c = −k(k + 2) で
    (P − 2)(P − (k + 2))(P + k) = 0（`curl_factor`）。tr P = 0、tr P² = −2c·d、次元 3d（d = (k + 1)²）から重複度は
    P = −k（curl = −(k + 2)）で (k + 1)(k + 3)、P = 2（curl = 0）で (k + 1)²、P = k + 2（curl = k）で (k + 1)(k − 1)
    （`curl_multiplicities`）。メロンは二つの真空（κ = 0 と κ = 1）の中点なので
    平行四辺形の恒等式 −4(L₁ + 2) = Σ(2X + K)² + ΣK² = 2ΣX² + 2Σ(X + K)² から λ = 2l(l + 1) + 2J(J + 1) − 2
    （`parallelogram`。符号 Ric + 2ad F の向きは既存の F7 の数値に合わせた）。
  ■ A2 第2段（偶の部分と重力の結合）。ゲージ不変な量 u と δμ（ワイル曲率に比例）で閉じ、H₂ = −∂_χ² + 6/sin²χ の
    モード h = (m + 3)² ごとに一本の式 Ũ″ + ω_eff²Ũ = 0、x = cos²η、a = h − 4 として
        ω_eff² = h − 3 + (144 − 36x + 42ax − 24ax²)/(x(6 + ax)²) > h − 3      （`omega_eff_bound`）
    η = 0 では h − 3 + 18/(h + 2)（`omega_eff_center`）。偶の部分と重力を合わせても指数的に成長するモードはない。
    前因子 √Δ/cos η だけがビッグバン・ビッグクランチで (π/2 − |η|)^{−1/2} のように増える。X = 0 で第1段
    ω² = (n + 2)² − 3 に戻る。指数的な不安定は奇の一様モード（√2）だけ。
  ■ A1-10。非線形の伝播の証明書 P = c(x)(ΩΩ⁻¹ − 1) を ε で微分すると線形版 ∂_vδC_u = τ_uδC_u − δτ_u C_u⁽⁰⁾ になり、
    背景で C_u⁽⁰⁾ = 0 なので第 2 項は消える（`linearized_propagation`）。
-/
import Mathlib

namespace CFT.Stage1Fields

/-- F2：(2j_L + 1)(2j_R + 1)、(j_L, j_R) = (n/2, (n+1)/2) で (n + 1)(n + 2) -/
theorem dirac_degeneracy (n : ℝ) : (2 * (n / 2) + 1) * (2 * ((n + 1) / 2) + 1) = (n + 1) * (n + 2) := by
  ring

/-- F3：P² − 2P − k(k + 2) = (P − (k + 2))(P + k) -/
theorem curl_factor (P k : ℝ) : P ^ 2 - 2 * P + (-(k * (k + 2))) = (P - (k + 2)) * (P + k) := by
  ring

/-- F3：固有値 P = k + 2, 2, −k の重複度 (k+1)(k−1)、(k+1)²、(k+1)(k+3) は
次元 3d、tr P = 0、tr P² = 2k(k+2)d をみたす（d = (k+1)²） -/
theorem curl_multiplicities (k : ℝ) :
    (k + 1) * (k - 1) + (k + 1) ^ 2 + (k + 1) * (k + 3) = 3 * (k + 1) ^ 2 ∧
      (k + 2) * ((k + 1) * (k - 1)) + 2 * (k + 1) ^ 2 + (-k) * ((k + 1) * (k + 3)) = 0 ∧
      (k + 2) ^ 2 * ((k + 1) * (k - 1)) + 4 * (k + 1) ^ 2 + k ^ 2 * ((k + 1) * (k + 3))
        = 2 * (k * (k + 2)) * (k + 1) ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- F3：平行四辺形の恒等式（可換な記号で）：(2X + K)² + K² = 2X² + 2(X + K)² -/
theorem parallelogram (X K : ℝ) : (2 * X + K) ^ 2 + K ^ 2 = 2 * X ^ 2 + 2 * (X + K) ^ 2 := by
  ring

/-- A2：x ∈ (0, 1]、a ≥ 5 で 有効振動数の補正の分子 144 − 36x + 42ax − 24ax² は正 -/
theorem omega_eff_numerator_pos (x a : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (ha : 5 ≤ a) :
    0 < 144 - 36 * x + 42 * a * x - 24 * a * x ^ 2 := by
  have h1 : 0 < a * x := mul_pos (by linarith) hx0
  have h2 : 0 ≤ a * x * (1 - x) := by
    apply mul_nonneg h1.le; linarith
  nlinarith

/-- A2：したがって ω_eff² > h − 3（x ∈ (0, 1]、a = h − 4 ≥ 5） -/
theorem omega_eff_bound (x a h : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (ha : 5 ≤ a) :
    h - 3 < h - 3 + (144 - 36 * x + 42 * a * x - 24 * a * x ^ 2) / (x * (6 + a * x) ^ 2) := by
  have hn := omega_eff_numerator_pos x a hx0 hx1 ha
  have h6 : 0 < 6 + a * x := by nlinarith
  have hd : 0 < x * (6 + a * x) ^ 2 := mul_pos hx0 (pow_pos h6 2)
  have := div_pos hn hd
  linarith

/-- A2：η = 0（x = 1）では h − 3 + 18/(h + 2)（a = h − 4） -/
theorem omega_eff_center (h : ℝ) (hh : h + 2 ≠ 0) :
    h - 3 + (144 - 36 * 1 + 42 * (h - 4) * 1 - 24 * (h - 4) * 1 ^ 2) / (1 * (6 + (h - 4) * 1) ^ 2)
      = h - 3 + 18 / (h + 2) := by
  have e : (6 + (h - 4) * 1) = h + 2 := by ring
  rw [e]
  field_simp <;> ring

/-- A1-10：P = c·(ΩΩ⁻¹ − 1) の ε 微分。背景が拘束をみたす（C₀ = 0）なら線形の伝播は δC について閉じる -/
theorem linearized_propagation (τ δτ δC C₀ : ℝ) (hC₀ : C₀ = 0) :
    τ * δC - δτ * C₀ = τ * δC := by
  rw [hC₀]; ring

end CFT.Stage1Fields
