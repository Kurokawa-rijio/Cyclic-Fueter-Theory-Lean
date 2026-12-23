/-
  帽子の上の重力波のモード：方程式の同値、一般解、三つの系列の比較

  帽子の幾何 `a″ = −a` の上で、テンソルの摂動の方程式
  `h″ + 2(a′/a)h′ + (n² − 1)h = 0` と `μ = a h` の方程式
  `μ″ = −n²μ` が（`a ≠ 0` の点で）同値であること、
  `μ″ = −n²μ` の解が初期値で決まる一般解
  `μ(η) = μ(0)cos(nη) + (μ′(0)/n)sin(nη)` の形に限ること、
  したがって重力波のモードは整数の振動数 `n ≥ 3` の調和振動子として
  完全に書き下せることを示す。あわせて縮退度 `2(n² − 4)` の
  増え方と、Ω の系列（振動数 1）、重力波の系列（振動数 `n`）、
  Yang–Mills の系列（振動数 `√((n+2)² − 3)` が `n+1` と `n+2` の
  間にあること）の比較を述べる。

  ここでは、テンソル調和関数の固有値 `n² − 1` と縮退度
  `2(n² − 4)` そのものの導出、非等方な応力の摂動がないこと、
  Fock 空間による量子化は扱わない。固有値と縮退度は入力であり、
  ここで示すのはモード方程式を受けた後の時間発展の決定である。
-/
import CFT.Quantum.ClaimAssemblyXV5To9
import CFT.Quantum.ModeTimeEvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open Real

namespace CFT.XV9Graviton

/-- 種類：組立て定理（テンソル摂動の方程式と `μ = a h` の方程式の同値）。
    強さ：点ごとの代数的な同値。`a″ = −a` と `a ≠ 0` のもとでは、
    摩擦項のある方程式 `h″ + 2(a′/a)h′ + (n² − 1)h = 0` と
    `μ″ = −n²μ`（`μ″` は `a″h + 2a′h′ + a h″` の形）は
    どちら向きにも移れる。固有値 `n² − 1` 自体は入力である。
    仮定：`a ≠ 0`、`a″ = −a`。
    結論：二つの方程式は同値である -/
theorem mode_equation_iff (a a1 a2 h h1 h2 n : ℝ)
    (ha : a ≠ 0) (hcap : a2 = -a) :
    (h2 + 2 * (a1 / a) * h1 + (n ^ 2 - 1) * h = 0)
      ↔ (a2 * h + 2 * a1 * h1 + a * h2 = -n ^ 2 * (a * h)) := by
  have key : a * (h2 + 2 * (a1 / a) * h1 + (n ^ 2 - 1) * h)
      = (a2 * h + 2 * a1 * h1 + a * h2) + n ^ 2 * (a * h) := by
    rw [hcap]
    field_simp
    ring
  constructor
  · intro hh
    have h0 : (a2 * h + 2 * a1 * h1 + a * h2) + n ^ 2 * (a * h) = 0 := by
      rw [← key, hh, mul_zero]
    linarith
  · intro hh
    have h0 : a * (h2 + 2 * (a1 / a) * h1 + (n ^ 2 - 1) * h) = 0 := by
      rw [key, hh]
      ring
    exact (mul_eq_zero.mp h0).resolve_left ha

/-- 種類：補題（振動子の解の一意性）。
    強さ：エネルギー `μ′² + n²μ²` が定数であることによる一意性。
    `n ≠ 0` のもとで、初期値がともに `0` の解は恒等的に `0` である。
    仮定：`n ≠ 0`、`μ` と `μ′` の微分可能性、`μ″ = −n²μ`、
    `μ(0) = 0`、`μ′(0) = 0`。
    結論：すべての `η` で `μ η = 0` かつ `μ′ η = 0` -/
theorem oscillator_unique {μ μ1 : ℝ → ℝ} {n : ℝ} (hn : n ≠ 0)
    (hμ : ∀ η, HasDerivAt μ (μ1 η) η)
    (hμ1 : ∀ η, HasDerivAt μ1 (-n ^ 2 * μ η) η)
    (hμ0 : μ 0 = 0) (hμ10 : μ1 0 = 0) :
    ∀ η, μ η = 0 ∧ μ1 η = 0 := by
  have hE : ∀ η, HasDerivAt
      (fun e => μ1 e * μ1 e + n ^ 2 * (μ e * μ e)) 0 η := by
    intro η
    have h := ((hμ1 η).mul (hμ1 η)).add
      (((hμ η).mul (hμ η)).const_mul (n ^ 2))
    convert h using 1
    ring
  intro η
  have hconst := is_const_of_deriv_eq_zero
    (fun e => (hE e).differentiableAt) (fun e => (hE e).deriv) η 0
  have hE0 : μ1 0 * μ1 0 + n ^ 2 * (μ 0 * μ 0) = 0 := by
    rw [hμ0, hμ10]
    ring
  have hsum : μ1 η * μ1 η + n ^ 2 * (μ η * μ η) = 0 := by
    rw [← hE0]
    exact hconst
  have hnn : (0 : ℝ) ≤ n ^ 2 * (μ η * μ η) := by
    have heq : n ^ 2 * (μ η * μ η) = (n * μ η) * (n * μ η) := by ring
    rw [heq]
    exact mul_self_nonneg _
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg
    (mul_self_nonneg (μ1 η)) hnn).mp hsum
  have hμ1η : μ1 η = 0 := mul_self_eq_zero.mp h1
  have hμμ : μ η * μ η = 0 :=
    (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hn)
  exact ⟨mul_self_eq_zero.mp hμμ, hμ1η⟩

/-- 種類：組立て定理（`μ″ = −n²μ` の一般解）。
    強さ：解の全体の決定。`n ≥ 3` の振動子の解は初期値
    `μ(0)`、`μ′(0)` で決まる余弦と正弦の結合に限られ、
    振動数はちょうど整数 `n` である。モードの空間が
    初期値の二つの実数で尽きることまで含む。
    仮定：`n ≥ 3`、`μ` と `μ′` の微分可能性、`μ″ = −n²μ`。
    結論：すべての `η` で
    `μ η = μ(0)cos(nη) + (μ′(0)/n)sin(nη)` かつ
    `μ′ η = −nμ(0)sin(nη) + μ′(0)cos(nη)` -/
theorem oscillator_general_solution {μ μ1 : ℝ → ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hμ : ∀ η, HasDerivAt μ (μ1 η) η)
    (hμ1 : ∀ η, HasDerivAt μ1 (-(n : ℝ) ^ 2 * μ η) η) :
    ∀ η, μ η = μ 0 * cos ((n : ℝ) * η)
          + (μ1 0 / (n : ℝ)) * sin ((n : ℝ) * η)
        ∧ μ1 η = -(n : ℝ) * μ 0 * sin ((n : ℝ) * η)
          + μ1 0 * cos ((n : ℝ) * η) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ne_of_gt (by linarith)
  have hw : ∀ η, HasDerivAt
      (fun e => μ e - (μ 0 * cos ((n : ℝ) * e)
        + (μ1 0 / (n : ℝ)) * sin ((n : ℝ) * e)))
      (μ1 η - (n : ℝ) * (-(μ 0) * sin ((n : ℝ) * η)
        + (μ1 0 / (n : ℝ)) * cos ((n : ℝ) * η))) η :=
    fun η => (hμ η).sub
      (CFT.ModeEvolution.stableMode_hasDerivAt (n : ℝ) (μ 0)
        (μ1 0 / (n : ℝ)) η)
  have hw1 : ∀ η, HasDerivAt
      (fun e => μ1 e - (n : ℝ) * (-(μ 0) * sin ((n : ℝ) * e)
        + (μ1 0 / (n : ℝ)) * cos ((n : ℝ) * e)))
      (-(n : ℝ) ^ 2 * (μ η - (μ 0 * cos ((n : ℝ) * η)
        + (μ1 0 / (n : ℝ)) * sin ((n : ℝ) * η)))) η := by
    intro η
    have h := (hμ1 η).sub
      (CFT.ModeEvolution.stableMode_deriv_hasDerivAt (n : ℝ) (μ 0)
        (μ1 0 / (n : ℝ)) η)
    convert h using 1
    ring
  have hw0 : μ 0 - (μ 0 * cos ((n : ℝ) * 0)
      + (μ1 0 / (n : ℝ)) * sin ((n : ℝ) * 0)) = 0 := by
    simp
  have hw10 : μ1 0 - (n : ℝ) * (-(μ 0) * sin ((n : ℝ) * 0)
      + (μ1 0 / (n : ℝ)) * cos ((n : ℝ) * 0)) = 0 := by
    simp only [mul_zero, sin_zero, cos_zero, mul_one, neg_zero, zero_add]
    rw [mul_div_cancel₀ _ hn0, sub_self]
  intro η
  obtain ⟨h1, h2⟩ := oscillator_unique hn0 hw hw1 hw0 hw10 η
  constructor
  · exact eq_of_sub_eq_zero h1
  · have h2' : μ1 η = (n : ℝ) * (-(μ 0) * sin ((n : ℝ) * η)
        + (μ1 0 / (n : ℝ)) * cos ((n : ℝ) * η)) := eq_of_sub_eq_zero h2
    rw [h2', mul_add]
    congr 1
    · ring
    · rw [← mul_assoc, mul_div_cancel₀ _ hn0]

/-- 種類：組立て定理（重力波のモードの一般解と三つの系列）。
    強さ：テンソル摂動の方程式を受けた後の時間発展の決定と、
    縮退度・振動数の系列の比較。固有値 `n² − 1`、縮退度
    `2(n² − 4)` の値そのもの、非等方な応力の摂動がないこと、
    Fock 空間による量子化は入力として残る。
    仮定：`n ≥ 3`、`a` と `h` の一階・二階の微分可能性、
    `a″ = −a`、各点で `a ≠ 0` とテンソル摂動の方程式。
    結論：`μ = a h` は初期値で決まる整数振動数 `n` の振動子で、
    `h` はそれを `a` で割った形に書き下せる。縮退度は
    `n = 3` で `10`、`n` を 1 増やすごとに `4n + 2` 増える。
    振動数は Ω の系列の `1` より大きく、Yang–Mills の系列の
    `√((n+2)² − 3)` は `n+1` と `n+2` の間にある -/
theorem xv9_graviton_general_solution {a a1 a2 h h1 h2 : ℝ → ℝ} {n : ℕ}
    (hn : 3 ≤ n)
    (ha : ∀ η, HasDerivAt a (a1 η) η)
    (ha1 : ∀ η, HasDerivAt a1 (a2 η) η)
    (hh : ∀ η, HasDerivAt h (h1 η) η)
    (hh1 : ∀ η, HasDerivAt h1 (h2 η) η)
    (hcap : ∀ η, a2 η = -a η)
    (hmode : ∀ η, a η ≠ 0
      ∧ h2 η = -(2 * (a1 η / a η) * h1 η) - ((n : ℝ) ^ 2 - 1) * h η) :
    (∀ η, a η * h η = (a 0 * h 0) * cos ((n : ℝ) * η)
          + ((a1 0 * h 0 + a 0 * h1 0) / (n : ℝ)) * sin ((n : ℝ) * η)
        ∧ h η = ((a 0 * h 0) * cos ((n : ℝ) * η)
          + ((a1 0 * h 0 + a 0 * h1 0) / (n : ℝ))
            * sin ((n : ℝ) * η)) / a η)
      ∧ 10 ≤ 2 * (n ^ 2 - 4)
      ∧ 2 * ((n + 1) ^ 2 - 4) = 2 * (n ^ 2 - 4) + (4 * n + 2)
      ∧ (1 : ℝ) < (n : ℝ)
      ∧ (n : ℝ) + 1 < Real.sqrt (((n : ℝ) + 2) ^ 2 - 3)
      ∧ Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) < (n : ℝ) + 2 := by
  have hmode' := CFT.ClaimAssemblyXV.xv9_graviton_mode hn ha ha1 hh hh1
    hcap hmode
  have hsol := oscillator_general_solution hn
    (μ := fun η => a η * h η) (μ1 := fun η => a1 η * h η + a η * h1 η)
    (fun η => (ha η).mul (hh η)) hmode'.1
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun η => ⟨(hsol η).1, ?_⟩, hmode'.2, ?_,
    by linarith, ?_, ?_⟩
  · rw [eq_div_iff (hmode η).1]
    linear_combination (hsol η).1
  · have h9 : 9 ≤ n ^ 2 := by
      have := Nat.pow_le_pow_left hn 2
      omega
    have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  · have hlt : ((n : ℝ) + 1) ^ 2 < ((n : ℝ) + 2) ^ 2 - 3 := by nlinarith
    have hsqrt : Real.sqrt (((n : ℝ) + 1) ^ 2)
        < Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) :=
      Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq (by linarith)] at hsqrt
  · have hlt : ((n : ℝ) + 2) ^ 2 - 3 < ((n : ℝ) + 2) ^ 2 := by linarith
    have hnn : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 - 3 := by nlinarith
    have hsqrt : Real.sqrt (((n : ℝ) + 2) ^ 2 - 3)
        < Real.sqrt (((n : ℝ) + 2) ^ 2) :=
      Real.sqrt_lt_sqrt hnn hlt
    rwa [Real.sqrt_sq (by linarith)] at hsqrt

end CFT.XV9Graviton
