/-
  鍵 K1（X.11-B）：一様等方な Einstein–Yang–Mills の方程式を、4 次元の全成分から導く。

  計量 g = Ω(η)²(−dη² + dΩ₃²)、ゲージ場 A^a = (1 + f(η)) e^a（e^a は S³ の左不変な枠、`LeftInvariantFrame`）。
  f = ±1 は真空（純ゲージ）、f = 0 が帽子（障壁の頂上、スファレロンの場）。
  * 場の強さ（実際の微分から）：F_ηi = f′ e_i、F_ij = (f² − 1) e_i × e_j
  * Yang–Mills の 12 成分 ∂_μ(√g F^aμν) + ε A F：ν = η は 0、ν = i は (−f″ + 2f(1 − f²)) √h h^ii e_i^a。Ω は現れない
  * 応力：T_ηη = (3/2)P/Ω²、T_ij = (1/2)h_ij P/Ω²、P = f′² + (1 − f²)²（g² 倍）。跡は 0
  * Einstein：G_ηη = 3(Ω′² + Ω²)/Ω²、G_ij = h_ij(−2ΩΩ″ + Ω′² − Ω²)/Ω²
  したがって、16 + 12 成分の全体 ⇔ f″ = 2f(1 − f²)、Ω″ = −Ω、Ω′² + Ω² = ℓ²P（`uniform_eym_iff`）。
-/
import CFT.Quantum.LeftInvariantFrame
import CFT.Quantum.CapOrbitSolutions

namespace CFT.UniformEYM

open Real Set Filter Topology CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.DAlembert CFT.ConformalEinstein

/-! ### 場の強さ -/

/-- ゲージ場 A^a_μ = (1 + f(η)) e^a_μ（定義）。座標は (η, χ, θ, φ)、A_η = 0 -/
noncomputable def uA (f : ℝ → ℝ) (a : Fin 3) (μ : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  (![0, (1 + f η) * frame 0 a χ θ φ, (1 + f η) * frame 1 a χ θ φ, (1 + f η) * frame 2 a χ θ φ] : Fin 4 → ℝ) μ

/-- 4 変数の関数の実際の偏微分 ∂_μ（定義） -/
noncomputable def dd (g : ℝ → ℝ → ℝ → ℝ → ℝ) (η χ θ φ : ℝ) (μ : Fin 4) : ℝ :=
  (![deriv (fun t => g t χ θ φ) η, deriv (fun t => g η t θ φ) χ, deriv (fun t => g η χ t φ) θ,
    deriv (fun t => g η χ θ t) φ] : Fin 4 → ℝ) μ

/-- 場の強さ F^a_μν = ∂_μA^a_ν − ∂_νA^a_μ + ε_abc A^b_μ A^c_ν（定義、実際の微分） -/
noncomputable def uF (f : ℝ → ℝ) (a : Fin 3) (μ ν : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  dd (uA f a ν) η χ θ φ μ - dd (uA f a μ) η χ θ φ ν
    + ∑ b, ∑ d, eps a b d * uA f b μ η χ θ φ * uA f d ν η χ θ φ

/-- 場の強さの表（定義）。e は枠の値、K = f² − 1、F1 = f′ -/
def uFt (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : Fin 4 → Fin 4 → ℝ :=
  ![![0, F1 * e 0 a, F1 * e 1 a, F1 * e 2 a],
    ![-F1 * e 0 a, 0, K * cr (e 0) (e 1) a, K * cr (e 0) (e 2) a],
    ![-F1 * e 1 a, K * cr (e 1) (e 0) a, 0, K * cr (e 1) (e 2) a],
    ![-F1 * e 2 a, K * cr (e 2) (e 0) a, K * cr (e 2) (e 1) a, 0]]

/-- 補題（中）：ゲージ場の偏微分の表 -/
theorem dd_uA {f : ℝ → ℝ} {f1 η : ℝ} (hf : HasDerivAt f f1 η) (χ θ φ : ℝ) (a : Fin 3) (μ ν : Fin 4) :
    dd (uA f a ν) η χ θ φ μ = (![![0, f1 * frame 0 a χ θ φ, f1 * frame 1 a χ θ φ, f1 * frame 2 a χ θ φ],
    ![0, (1 + f η) * dframe 0 0 a χ θ φ, (1 + f η) * dframe 0 1 a χ θ φ, (1 + f η) * dframe 0 2 a χ θ φ],
    ![0, (1 + f η) * dframe 1 0 a χ θ φ, (1 + f η) * dframe 1 1 a χ θ φ, (1 + f η) * dframe 1 2 a χ θ φ],
    ![0, (1 + f η) * dframe 2 0 a χ θ φ, (1 + f η) * dframe 2 1 a χ θ φ, (1 + f η) * dframe 2 2 a χ θ φ]] : Fin 4 → Fin 4 → ℝ) μ ν := by
  fin_cases μ <;> fin_cases ν
  · show deriv (fun t : ℝ => (0 : ℝ)) η = 0
    exact (hasDerivAt_const η (0 : ℝ)).deriv
  · show deriv (fun t : ℝ => (1 + f t) * frame 0 a χ θ φ) η = f1 * frame 0 a χ θ φ
    exact ((hf.const_add 1).mul_const (frame 0 a χ θ φ)).deriv
  · show deriv (fun t : ℝ => (1 + f t) * frame 1 a χ θ φ) η = f1 * frame 1 a χ θ φ
    exact ((hf.const_add 1).mul_const (frame 1 a χ θ φ)).deriv
  · show deriv (fun t : ℝ => (1 + f t) * frame 2 a χ θ φ) η = f1 * frame 2 a χ θ φ
    exact ((hf.const_add 1).mul_const (frame 2 a χ θ φ)).deriv
  · show deriv (fun t : ℝ => (0 : ℝ)) χ = 0
    exact (hasDerivAt_const χ (0 : ℝ)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 0 a t θ φ) χ = (1 + f η) * dframe 0 0 a χ θ φ
    exact ((frame_chi 0 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 1 a t θ φ) χ = (1 + f η) * dframe 0 1 a χ θ φ
    exact ((frame_chi 1 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 2 a t θ φ) χ = (1 + f η) * dframe 0 2 a χ θ φ
    exact ((frame_chi 2 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (0 : ℝ)) θ = 0
    exact (hasDerivAt_const θ (0 : ℝ)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 0 a χ t φ) θ = (1 + f η) * dframe 1 0 a χ θ φ
    exact ((frame_theta 0 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 1 a χ t φ) θ = (1 + f η) * dframe 1 1 a χ θ φ
    exact ((frame_theta 1 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 2 a χ t φ) θ = (1 + f η) * dframe 1 2 a χ θ φ
    exact ((frame_theta 2 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (0 : ℝ)) φ = 0
    exact (hasDerivAt_const φ (0 : ℝ)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 0 a χ θ t) φ = (1 + f η) * dframe 2 0 a χ θ φ
    exact ((frame_phi 0 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 1 a χ θ t) φ = (1 + f η) * dframe 2 1 a χ θ φ
    exact ((frame_phi 1 a χ θ φ).const_mul (1 + f η)).deriv
  · show deriv (fun t : ℝ => (1 + f η) * frame 2 a χ θ t) φ = (1 + f η) * dframe 2 2 a χ θ φ
    exact ((frame_phi 2 a χ θ φ).const_mul (1 + f η)).deriv

/-- 定理（重）：F_ηi = f′e_i、F_ij = (f² − 1) e_i × e_j。仮定：f は η で微分可能 -/
theorem uF_eq {f : ℝ → ℝ} {f1 η : ℝ} (hf : HasDerivAt f f1 η) (χ θ φ : ℝ) (a : Fin 3) (μ ν : Fin 4) :
    uF f a μ ν η χ θ φ = uFt (f η ^ 2 - 1) f1 (fun i b => frame i b χ θ φ) a μ ν := by
  unfold uF
  rw [eps_sum (fun b => uA f b μ η χ θ φ) (fun d => uA f d ν η χ θ φ) a, dd_uA hf, dd_uA hf]
  fin_cases μ <;> fin_cases ν
  · show 0 - 0 + cr (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => (0 : ℝ)) a
      = 0
    rw [cr_zero_left]
    ring1
  · show f1 * frame 0 a χ θ φ - 0 + cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => (1 + f η) * frame 0 b χ θ φ) a
      = f1 * frame 0 a χ θ φ
    rw [cr_zero_left]
    ring1
  · show f1 * frame 1 a χ θ φ - 0 + cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => (1 + f η) * frame 1 b χ θ φ) a
      = f1 * frame 1 a χ θ φ
    rw [cr_zero_left]
    ring1
  · show f1 * frame 2 a χ θ φ - 0 + cr (fun _ : Fin 3 => (0 : ℝ)) (fun b => (1 + f η) * frame 2 b χ θ φ) a
      = f1 * frame 2 a χ θ φ
    rw [cr_zero_left]
    ring1
  · show 0 - f1 * frame 0 a χ θ φ + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
      = -f1 * frame 0 a χ θ φ
    rw [cr_zero_right]
    ring1
  · show (1 + f η) * dframe 0 0 a χ θ φ - (1 + f η) * dframe 0 0 a χ θ φ + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun b => (1 + f η) * frame 0 b χ θ φ) a
      = 0
    rw [cr_self]
    ring1
  · show (1 + f η) * dframe 0 1 a χ θ φ - (1 + f η) * dframe 1 0 a χ θ φ + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun b => (1 + f η) * frame 1 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 0 b χ θ φ) (fun b => frame 1 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 0 1 a
  · show (1 + f η) * dframe 0 2 a χ θ φ - (1 + f η) * dframe 2 0 a χ θ φ + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun b => (1 + f η) * frame 2 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 0 b χ θ φ) (fun b => frame 2 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 0 2 a
  · show 0 - f1 * frame 1 a χ θ φ + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
      = -f1 * frame 1 a χ θ φ
    rw [cr_zero_right]
    ring1
  · show (1 + f η) * dframe 1 0 a χ θ φ - (1 + f η) * dframe 0 1 a χ θ φ + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun b => (1 + f η) * frame 0 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 1 b χ θ φ) (fun b => frame 0 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 1 0 a
  · show (1 + f η) * dframe 1 1 a χ θ φ - (1 + f η) * dframe 1 1 a χ θ φ + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun b => (1 + f η) * frame 1 b χ θ φ) a
      = 0
    rw [cr_self]
    ring1
  · show (1 + f η) * dframe 1 2 a χ θ φ - (1 + f η) * dframe 2 1 a χ θ φ + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun b => (1 + f η) * frame 2 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 1 b χ θ φ) (fun b => frame 2 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 1 2 a
  · show 0 - f1 * frame 2 a χ θ φ + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a
      = -f1 * frame 2 a χ θ φ
    rw [cr_zero_right]
    ring1
  · show (1 + f η) * dframe 2 0 a χ θ φ - (1 + f η) * dframe 0 2 a χ θ φ + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun b => (1 + f η) * frame 0 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 2 b χ θ φ) (fun b => frame 0 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 2 0 a
  · show (1 + f η) * dframe 2 1 a χ θ φ - (1 + f η) * dframe 1 2 a χ θ φ + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun b => (1 + f η) * frame 1 b χ θ φ) a
      = (f η ^ 2 - 1) * cr (fun b => frame 2 b χ θ φ) (fun b => frame 1 b χ θ φ) a
    rw [cr_smul]
    linear_combination (1 + f η) * frame_curl χ θ φ 2 1 a
  · show (1 + f η) * dframe 2 2 a χ θ φ - (1 + f η) * dframe 2 2 a χ θ φ + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun b => (1 + f η) * frame 2 b χ θ φ) a
      = 0
    rw [cr_self]
    ring1

/-! ### Yang–Mills の 12 成分 -/

/-- √g F^aμν（定義、√g = Ω⁴ sin²χ sin θ、添字は逆計量で上げる） -/
noncomputable def uY (Om f : ℝ → ℝ) (a : Fin 3) (μ ν : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  Om η ^ 4 * sin χ ^ 2 * sin θ * ((sphH (Om η) (Om η) (Om η * sin χ) (sin θ) μ)⁻¹
    * (sphH (Om η) (Om η) (Om η * sin χ) (sin θ) ν)⁻¹ * uF f a μ ν η χ θ φ)

/-- √g F^aμν の表（定義）。Ω は消える（共形不変） -/
noncomputable def uYt (K F1 S s : ℝ) (e : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -F1 * (S * S * s) * e 0 a, -F1 * (s) * e 1 a, -F1 * (s⁻¹) * e 2 a],
    ![F1 * (S * S * s) * e 0 a, 0, K * e 2 a, -K * e 1 a],
    ![F1 * (s) * e 1 a, -K * e 2 a, 0, K * e 0 a],
    ![F1 * (s⁻¹) * e 2 a, K * e 1 a, -K * e 0 a, 0]]

/-- 計算（重）：√g F^aμν の 16 成分（枠の外積の関係を使う）。仮定：Ω, sin χ, sin θ ≠ 0 -/
theorem raise_eq (O S s K F1 : ℝ) (hO : O ≠ 0) (hS : S ≠ 0) (hs : s ≠ 0) (e : Fin 3 → Fin 3 → ℝ)
    (c01 : ∀ a, s * cr (e 0) (e 1) a = 1 * e 2 a) (c12 : ∀ a, 1 * cr (e 1) (e 2) a = S * S * s * e 0 a)
    (c20 : ∀ a, 1 * cr (e 2) (e 0) a = s * e 1 a) (a : Fin 3) (μ ν : Fin 4) :
    O ^ 4 * S ^ 2 * s * ((sphH O O (O * S) s μ)⁻¹ * (sphH O O (O * S) s ν)⁻¹ * uFt K F1 e a μ ν)
      = uYt K F1 S s e a μ ν := by
  have hOi : O * O⁻¹ = 1 := mul_inv_cancel₀ hO
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have hsS : s⁻¹ * S⁻¹ ^ 2 * (S * S * s) = 1 := by
    linear_combination (s * s⁻¹ * (S * S⁻¹ + 1)) * hSi + hsi
  fin_cases μ <;> fin_cases ν
  · show O ^ 4 * S ^ 2 * s * ((-O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (0))
      = 0
    ring1
  · show O ^ 4 * S ^ 2 * s * ((-O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (F1 * e 0 a))
      = -F1 * (S * S * s) * e 0 a
    linear_combination (-S ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (F1 * e 0 a) * hOi
  · show O ^ 4 * S ^ 2 * s * ((-O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (F1 * e 1 a))
      = -F1 * (s) * e 1 a
    linear_combination (-S ^ 2*S⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (F1 * e 1 a) * hOi + (-s*(S*S⁻¹ + 1)) * (F1 * e 1 a) * hSi
  · show O ^ 4 * S ^ 2 * s * ((-O ^ 2)⁻¹ * ((O * S) ^ 2 * s ^ 2)⁻¹ * (F1 * e 2 a))
      = -F1 * (s⁻¹) * e 2 a
    linear_combination (-S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (F1 * e 2 a) * hOi + (-s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * (F1 * e 2 a) * hSi + (-s⁻¹) * (F1 * e 2 a) * hsi
  · show O ^ 4 * S ^ 2 * s * ((O ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (-F1 * e 0 a))
      = F1 * (S * S * s) * e 0 a
    linear_combination (-S ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * ((-F1) * e 0 a) * hOi
  · show O ^ 4 * S ^ 2 * s * ((O ^ 2)⁻¹ * (O ^ 2)⁻¹ * (0))
      = 0
    ring1
  · show O ^ 4 * S ^ 2 * s * ((O ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (K * cr (e 0) (e 1) a))
      = K * e 2 a
    linear_combination (S ^ 2*S⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * cr (e 0) (e 1) a) * hOi + (s*(S*S⁻¹ + 1)) * (K * cr (e 0) (e 1) a) * hSi + (K * c01 a)
  · show O ^ 4 * S ^ 2 * s * ((O ^ 2)⁻¹ * ((O * S) ^ 2 * s ^ 2)⁻¹ * (K * cr (e 0) (e 2) a))
      = -K * e 1 a
    rw [cr_anti (e 2) (e 0)]
    linear_combination (S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * (-cr (e 2) (e 0) a)) * hOi + (s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * (K * (-cr (e 2) (e 0) a)) * hSi + (s⁻¹) * (K * (-cr (e 2) (e 0) a)) * hsi - ((s⁻¹ * K) * c20 a + (K * e 1 a) * hsi)
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (-F1 * e 1 a))
      = F1 * (s) * e 1 a
    linear_combination (-S ^ 2*S⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * ((-F1) * e 1 a) * hOi + (-s*(S*S⁻¹ + 1)) * ((-F1) * e 1 a) * hSi
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2)⁻¹ * (O ^ 2)⁻¹ * (K * cr (e 1) (e 0) a))
      = -K * e 2 a
    rw [cr_anti (e 0) (e 1)]
    linear_combination (S ^ 2*S⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * (-cr (e 0) (e 1) a)) * hOi + (s*(S*S⁻¹ + 1)) * (K * (-cr (e 0) (e 1) a)) * hSi - (K * c01 a)
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (0))
      = 0
    ring1
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2)⁻¹ * ((O * S) ^ 2 * s ^ 2)⁻¹ * (K * cr (e 1) (e 2) a))
      = K * e 0 a
    linear_combination (S ^ 2*S⁻¹ ^ 4*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * cr (e 1) (e 2) a) * hOi + (S⁻¹ ^ 2*s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * (K * cr (e 1) (e 2) a) * hSi + (S⁻¹ ^ 2*s⁻¹) * (K * cr (e 1) (e 2) a) * hsi + ((s⁻¹ * S⁻¹ ^ 2 * K) * c12 a + (K * e 0 a) * hsS)
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2 * s ^ 2)⁻¹ * (-O ^ 2)⁻¹ * (-F1 * e 2 a))
      = F1 * (s⁻¹) * e 2 a
    linear_combination (-S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * ((-F1) * e 2 a) * hOi + (-s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * ((-F1) * e 2 a) * hSi + (-s⁻¹) * ((-F1) * e 2 a) * hsi
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2 * s ^ 2)⁻¹ * (O ^ 2)⁻¹ * (K * cr (e 2) (e 0) a))
      = K * e 1 a
    linear_combination (S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * cr (e 2) (e 0) a) * hOi + (s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * (K * cr (e 2) (e 0) a) * hSi + (s⁻¹) * (K * cr (e 2) (e 0) a) * hsi + ((s⁻¹ * K) * c20 a + (K * e 1 a) * hsi)
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2 * s ^ 2)⁻¹ * ((O * S) ^ 2)⁻¹ * (K * cr (e 2) (e 1) a))
      = -K * e 0 a
    rw [cr_anti (e 1) (e 2)]
    linear_combination (S ^ 2*S⁻¹ ^ 4*s⁻¹ ^ 2*s*(O*O⁻¹ + 1)*(O ^ 2*O⁻¹ ^ 2 + 1)) * (K * (-cr (e 1) (e 2) a)) * hOi + (S⁻¹ ^ 2*s⁻¹ ^ 2*s*(S*S⁻¹ + 1)) * (K * (-cr (e 1) (e 2) a)) * hSi + (S⁻¹ ^ 2*s⁻¹) * (K * (-cr (e 1) (e 2) a)) * hsi - ((s⁻¹ * S⁻¹ ^ 2 * K) * c12 a + (K * e 0 a) * hsS)
  · show O ^ 4 * S ^ 2 * s * (((O * S) ^ 2 * s ^ 2)⁻¹ * ((O * S) ^ 2 * s ^ 2)⁻¹ * (0))
      = 0
    ring1

/-- 定理（中）：√g F^aμν の表。仮定：Ω(η), sin χ, sin θ ≠ 0 -/
theorem uY_eq {Om f : ℝ → ℝ} {f1 η : ℝ} (hf : HasDerivAt f f1 η) (hO : Om η ≠ 0) {χ θ : ℝ} (hS : sin χ ≠ 0)
    (hs : sin θ ≠ 0) (φ : ℝ) (a : Fin 3) (μ ν : Fin 4) :
    uY Om f a μ ν η χ θ φ = uYt (f η ^ 2 - 1) f1 (sin χ) (sin θ) (fun i b => frame i b χ θ φ) a μ ν := by
  unfold uY
  rw [uF_eq hf]
  exact raise_eq (Om η) (sin χ) (sin θ) (f η ^ 2 - 1) f1 hO hS hs (fun i b => frame i b χ θ φ)
    (frame_cof01 χ θ φ) (frame_cof12 χ θ φ) (frame_cof20 χ θ φ) a μ ν

/-- 共変微分した Yang–Mills の方程式の左辺 ∂_μ(√g F^aμν) + ε_abc A^b_μ √g F^cμν（定義、実際の微分） -/
noncomputable def uR (Om f : ℝ → ℝ) (a : Fin 3) (ν : Fin 4) (η χ θ φ : ℝ) : ℝ :=
  (dd (uY Om f a 0 ν) η χ θ φ 0 + dd (uY Om f a 1 ν) η χ θ φ 1 + dd (uY Om f a 2 ν) η χ θ φ 2
    + dd (uY Om f a 3 ν) η χ θ φ 3)
  + ∑ μ, ∑ b, ∑ d, eps a b d * uA f b μ η χ θ φ * uY Om f d μ ν η χ θ φ

/-- 定理（重）：Yang–Mills の 12 成分。ν = η では 0、ν = i では (−f″ + 2f(1 − f²)) √h h^ii e_i^a。Ω は現れない。
    仮定：f は 2 回微分可能（f1 = f′、f2 = f″(η)）、Ω は η で連続で 0 でない、sin χ, sin θ ≠ 0 -/
theorem uR_eq {Om f f1 : ℝ → ℝ} {f2 η : ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : HasDerivAt f1 f2 η)
    (hOc : ContinuousAt Om η) (hO : Om η ≠ 0) {χ θ : ℝ} (hS : sin χ ≠ 0) (hs : sin θ ≠ 0) (φ : ℝ)
    (a : Fin 3) (ν : Fin 4) :
    uR Om f a ν η χ θ φ = (![0, (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin χ * sin χ * sin θ) * frame 0 a χ θ φ),
      (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin θ) * frame 1 a χ θ φ),
      (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin θ)⁻¹ * frame 2 a χ θ φ)] : Fin 4 → ℝ) ν := by
  have hsi : sin θ * (sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have D0 : dd (uY Om f a 0 ν) η χ θ φ 0 = (![0, -f2 * (sin χ * sin χ * sin θ) * frame 0 a χ θ φ, -f2 * (sin θ) * frame 1 a χ θ φ,
      -f2 * (sin θ)⁻¹ * frame 2 a χ θ φ] : Fin 4 → ℝ) ν := by
    show deriv (fun t => uY Om f a 0 ν t χ θ φ) η = _
    have e : (fun t => uY Om f a 0 ν t χ θ φ) =ᶠ[𝓝 η] fun t => uYt (f t ^ 2 - 1) (f1 t) (sin χ) (sin θ)
        (fun i b => frame i b χ θ φ) a 0 ν := by
      filter_upwards [hOc.eventually_ne hO] with t ht
      exact uY_eq (hf t) ht hS hs φ a 0 ν
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    fin_cases ν
    · exact hasDerivAt_const η (0 : ℝ)
    · exact (hf1.neg.mul_const (sin χ * sin χ * sin θ)).mul_const (frame 0 a χ θ φ)
    · exact (hf1.neg.mul_const (sin θ)).mul_const (frame 1 a χ θ φ)
    · exact (hf1.neg.mul_const (sin θ)⁻¹).mul_const (frame 2 a χ θ φ)
  have D1 : dd (uY Om f a 1 ν) η χ θ φ 1
      = (![f1 η * ((cos χ * sin χ + sin χ * cos χ) * sin θ) * frame 0 a χ θ φ
          + f1 η * (sin χ * sin χ * sin θ) * dframe 0 0 a χ θ φ, 0, (f η ^ 2 - 1) * dframe 0 2 a χ θ φ,
        -(f η ^ 2 - 1) * dframe 0 1 a χ θ φ] : Fin 4 → ℝ) ν := by
    show deriv (fun t => uY Om f a 1 ν η t θ φ) χ = _
    have e : (fun t => uY Om f a 1 ν η t θ φ) =ᶠ[𝓝 χ] fun t => uYt (f η ^ 2 - 1) (f1 η) (sin t) (sin θ)
        (fun i b => frame i b t θ φ) a 1 ν := by
      filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hS] with t ht
      exact uY_eq (hf η) hO ht hs φ a 1 ν
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    have hsn := Real.hasDerivAt_sin χ
    fin_cases ν
    · exact (((hsn.mul hsn).mul_const (sin θ)).const_mul (f1 η)).mul (frame_chi 0 a χ θ φ)
    · exact hasDerivAt_const χ (0 : ℝ)
    · exact (frame_chi 2 a χ θ φ).const_mul (f η ^ 2 - 1)
    · exact (frame_chi 1 a χ θ φ).const_mul (-(f η ^ 2 - 1))
  have D2 : dd (uY Om f a 2 ν) η χ θ φ 2
      = (![f1 η * cos θ * frame 1 a χ θ φ + f1 η * (sin θ) * dframe 1 1 a χ θ φ,
        -(f η ^ 2 - 1) * dframe 1 2 a χ θ φ, 0, (f η ^ 2 - 1) * dframe 1 0 a χ θ φ] : Fin 4 → ℝ) ν := by
    show deriv (fun t => uY Om f a 2 ν η χ t φ) θ = _
    have e : (fun t => uY Om f a 2 ν η χ t φ) =ᶠ[𝓝 θ] fun t => uYt (f η ^ 2 - 1) (f1 η) (sin χ) (sin t)
        (fun i b => frame i b χ t φ) a 2 ν := by
      filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with t ht
      exact uY_eq (hf η) hO hS ht φ a 2 ν
    rw [e.deriv_eq]
    refine HasDerivAt.deriv ?_
    fin_cases ν
    · exact ((Real.hasDerivAt_sin θ).const_mul (f1 η)).mul (frame_theta 1 a χ θ φ)
    · exact (frame_theta 2 a χ θ φ).const_mul (-(f η ^ 2 - 1))
    · exact hasDerivAt_const θ (0 : ℝ)
    · exact (frame_theta 0 a χ θ φ).const_mul (f η ^ 2 - 1)
  have D3 : dd (uY Om f a 3 ν) η χ θ φ 3
      = (![f1 η * (sin θ)⁻¹ * dframe 2 2 a χ θ φ, (f η ^ 2 - 1) * dframe 2 1 a χ θ φ,
        -(f η ^ 2 - 1) * dframe 2 0 a χ θ φ, 0] : Fin 4 → ℝ) ν := by
    show deriv (fun t => uY Om f a 3 ν η χ θ t) φ = _
    have e : (fun t => uY Om f a 3 ν η χ θ t) = fun t => uYt (f η ^ 2 - 1) (f1 η) (sin χ) (sin θ)
        (fun i b => frame i b χ θ t) a 3 ν := funext fun t => uY_eq (hf η) hO hS hs t a 3 ν
    rw [e]
    refine HasDerivAt.deriv ?_
    fin_cases ν
    · exact (frame_phi 2 a χ θ φ).const_mul (f1 η * (sin θ)⁻¹)
    · exact (frame_phi 1 a χ θ φ).const_mul (f η ^ 2 - 1)
    · exact (frame_phi 0 a χ θ φ).const_mul (-(f η ^ 2 - 1))
    · exact hasDerivAt_const φ (0 : ℝ)
  have tY : ∀ (d : Fin 3) (μ : Fin 4), uY Om f d μ ν η χ θ φ = uYt (f η ^ 2 - 1) (f1 η) (sin χ) (sin θ)
      (fun i b => frame i b χ θ φ) d μ ν := fun d μ => uY_eq (hf η) hO hS hs φ d μ ν
  unfold uR
  rw [D0, D1, D2, D3, Fin.sum_univ_four]
  simp only [tY, eps_sum]
  have z1 : ∀ v : Fin 3 → ℝ, cr (fun _ => 0) v a = 0 := fun v => cr_zero_left v a
  have z2 : ∀ u : Fin 3 → ℝ, cr u (fun _ => 0) a = 0 := fun u => cr_zero_right u a
  have sm := fun (k m : ℝ) (i j : Fin 3) => cr_smul k m (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a
  have an := fun i j : Fin 3 => cr_anti (fun b => frame i b χ θ φ) (fun b => frame j b χ θ φ) a
  have se := fun i : Fin 3 => cr_self (fun b => frame i b χ θ φ) a
  have cu := fun i j : Fin 3 => frame_curl χ θ φ i j a
  clear D0 D1 D2 D3 tY
  fin_cases ν
  · show 0 + (f1 η * ((cos χ * sin χ + sin χ * cos χ) * sin θ) * frame 0 a χ θ φ + f1 η * (sin χ * sin χ * sin θ) * dframe 0 0 a χ θ φ) + (f1 η * cos θ * frame 1 a χ θ φ + f1 η * (sin θ) * dframe 1 1 a χ θ φ) + f1 η * (sin θ)⁻¹ * dframe 2 2 a χ θ φ
      + (cr (fun _ : Fin 3 => (0 : ℝ)) (fun _ : Fin 3 => (0 : ℝ)) a + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun d : Fin 3 => f1 η * (sin χ * sin χ * sin θ) * frame 0 d χ θ φ) a + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun d : Fin 3 => f1 η * (sin θ) * frame 1 d χ θ φ) a + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun d : Fin 3 => f1 η * ((sin θ)⁻¹) * frame 2 d χ θ φ) a)
      = 0
    linear_combination z1 (fun _ : Fin 3 => (0 : ℝ))
      + sm (1 + f η) (f1 η * (sin χ * sin χ * sin θ)) 0 0
      + (1 + f η) * (f1 η * (sin χ * sin χ * sin θ)) * se 0
      + sm (1 + f η) (f1 η * (sin θ)) 1 1
      + (1 + f η) * (f1 η * (sin θ)) * se 1
      + sm (1 + f η) (f1 η * ((sin θ)⁻¹)) 2 2
      + (1 + f η) * (f1 η * ((sin θ)⁻¹)) * se 2
      + (f1 η * (sin θ)⁻¹) * frame_div χ θ φ a
      + (-(f1 η) * ((2 * sin χ * cos χ * frame 0 a χ θ φ + sin χ * sin χ * dframe 0 0 a χ θ φ + dframe 1 1 a χ θ φ) * sin θ + cos θ * frame 1 a χ θ φ)) * hsi
  · show -f2 * (sin χ * sin χ * sin θ) * frame 0 a χ θ φ + 0 + -(f η ^ 2 - 1) * dframe 1 2 a χ θ φ + (f η ^ 2 - 1) * dframe 2 1 a χ θ φ
      + (cr (fun _ : Fin 3 => (0 : ℝ)) (fun d : Fin 3 => -f1 η * (sin χ * sin χ * sin θ) * frame 0 d χ θ φ) a + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun d : Fin 3 => -(f η ^ 2 - 1) * frame 2 d χ θ φ) a + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun d : Fin 3 => (f η ^ 2 - 1) * frame 1 d χ θ φ) a)
      = (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin χ * sin χ * sin θ) * frame 0 a χ θ φ)
    linear_combination z1 (fun d : Fin 3 => -f1 η * (sin χ * sin χ * sin θ) * frame 0 d χ θ φ)
      + z2 (fun b => (1 + f η) * frame 0 b χ θ φ)
      + sm (1 + f η) (-(f η ^ 2 - 1)) 1 2
      + sm (1 + f η) ((f η ^ 2 - 1)) 2 1
      + (f η ^ 2 - 1) * cu 2 1
      + (-2 * (f η ^ 2 - 1) + (1 + f η) * (f η ^ 2 - 1)) * an 1 2
      + (-2 * f η * (f η ^ 2 - 1)) * frame_cof12 χ θ φ a
  · show -f2 * (sin θ) * frame 1 a χ θ φ + (f η ^ 2 - 1) * dframe 0 2 a χ θ φ + 0 + -(f η ^ 2 - 1) * dframe 2 0 a χ θ φ
      + (cr (fun _ : Fin 3 => (0 : ℝ)) (fun d : Fin 3 => -f1 η * (sin θ) * frame 1 d χ θ φ) a + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun d : Fin 3 => (f η ^ 2 - 1) * frame 2 d χ θ φ) a + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun d : Fin 3 => -(f η ^ 2 - 1) * frame 0 d χ θ φ) a)
      = (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin θ) * frame 1 a χ θ φ)
    linear_combination z1 (fun d : Fin 3 => -f1 η * (sin θ) * frame 1 d χ θ φ)
      + sm (1 + f η) ((f η ^ 2 - 1)) 0 2
      + z2 (fun b => (1 + f η) * frame 1 b χ θ φ)
      + sm (1 + f η) (-(f η ^ 2 - 1)) 2 0
      + (f η ^ 2 - 1) * cu 0 2
      + (-2 * (f η ^ 2 - 1) + (1 + f η) * (f η ^ 2 - 1)) * an 2 0
      + (-2 * f η * (f η ^ 2 - 1)) * frame_cof20 χ θ φ a
  · show -f2 * (sin θ)⁻¹ * frame 2 a χ θ φ + -(f η ^ 2 - 1) * dframe 0 1 a χ θ φ + (f η ^ 2 - 1) * dframe 1 0 a χ θ φ + 0
      + (cr (fun _ : Fin 3 => (0 : ℝ)) (fun d : Fin 3 => -f1 η * ((sin θ)⁻¹) * frame 2 d χ θ φ) a + cr (fun b => (1 + f η) * frame 0 b χ θ φ) (fun d : Fin 3 => -(f η ^ 2 - 1) * frame 1 d χ θ φ) a + cr (fun b => (1 + f η) * frame 1 b χ θ φ) (fun d : Fin 3 => (f η ^ 2 - 1) * frame 0 d χ θ φ) a + cr (fun b => (1 + f η) * frame 2 b χ θ φ) (fun _ : Fin 3 => (0 : ℝ)) a)
      = (-f2 + 2 * f η * (1 - f η ^ 2)) * ((sin θ)⁻¹ * frame 2 a χ θ φ)
    linear_combination z1 (fun d : Fin 3 => -f1 η * ((sin θ)⁻¹) * frame 2 d χ θ φ)
      + sm (1 + f η) (-(f η ^ 2 - 1)) 0 1
      + sm (1 + f η) ((f η ^ 2 - 1)) 1 0
      + z2 (fun b => (1 + f η) * frame 2 b χ θ φ)
      + (f η ^ 2 - 1) * cu 1 0
      + (-2 * (f η ^ 2 - 1) + (1 + f η) * (f η ^ 2 - 1)) * an 0 1
      + (-2 * f η * (f η ^ 2 - 1) * (sin θ)⁻¹) * frame_cof01 χ θ φ a
      + (2 * f η * (f η ^ 2 - 1) * cr (fun b => frame 0 b χ θ φ) (fun b => frame 1 b χ θ φ) a) * hsi

/-! ### 応力 -/

/-- Σ_a F^a_ik F^a_ik の表（定義）。H は S³ の計量の対角成分、K = f² − 1、F1 = f′ -/
def qT (K F1 : ℝ) (H : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, F1 ^ 2 * H 0, F1 ^ 2 * H 1, F1 ^ 2 * H 2],
    ![F1 ^ 2 * H 0, 0, K ^ 2 * (H 0 * H 1), K ^ 2 * (H 0 * H 2)],
    ![F1 ^ 2 * H 1, K ^ 2 * (H 1 * H 0), 0, K ^ 2 * (H 1 * H 2)],
    ![F1 ^ 2 * H 2, K ^ 2 * (H 2 * H 0), K ^ 2 * (H 2 * H 1), 0]]

/-- 補題（軽）：直交性の 6 個の式 -/
theorem orth_split (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) :
    e 0 0 * e 0 0 + e 0 1 * e 0 1 + e 0 2 * e 0 2 = H 0 ∧ e 0 0 * e 1 0 + e 0 1 * e 1 1 + e 0 2 * e 1 2 = 0 ∧
    e 0 0 * e 2 0 + e 0 1 * e 2 1 + e 0 2 * e 2 2 = 0 ∧ e 1 0 * e 1 0 + e 1 1 * e 1 1 + e 1 2 * e 1 2 = H 1 ∧
    e 1 0 * e 2 0 + e 1 1 * e 2 1 + e 1 2 * e 2 2 = 0 ∧ e 2 0 * e 2 0 + e 2 1 * e 2 1 + e 2 2 * e 2 2 = H 2 := by
  have h : ∀ i j, e i 0 * e j 0 + e i 1 * e j 1 + e i 2 * e j 2 = if i = j then H i else 0 := by
    intro i j
    have k := o i j
    rwa [Fin.sum_univ_three] at k
  exact ⟨(h 0 0).trans (if_pos rfl), (h 0 1).trans (if_neg (by decide)), (h 0 2).trans (if_neg (by decide)),
    (h 1 1).trans (if_pos rfl), (h 1 2).trans (if_neg (by decide)), (h 2 2).trans (if_pos rfl)⟩

/-- 計算（重）：Σ_a F^a_ik F^a_jk の表（i = 0 の行）。Lagrange の恒等式と枠の直交性による -/
theorem dotF0 (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) (j k : Fin 4) :
    ∑ a, uFt K F1 e a 0 k * uFt K F1 e a j k = if (0 : Fin 4) = j then qT K F1 H 0 k else 0 := by
  obtain ⟨o00, o01, o02, o11, o12, o22⟩ := orth_split e H o
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases k
  · show (0) * (0) + (0) * (0) + (0) * (0) = 0
    ring1
  · show (F1 * e 0 0) * (F1 * e 0 0) + (F1 * e 0 1) * (F1 * e 0 1) + (F1 * e 0 2) * (F1 * e 0 2) = F1 ^ 2 * H 0
    linear_combination F1 ^ 2 * o00
  · show (F1 * e 1 0) * (F1 * e 1 0) + (F1 * e 1 1) * (F1 * e 1 1) + (F1 * e 1 2) * (F1 * e 1 2) = F1 ^ 2 * H 1
    linear_combination F1 ^ 2 * o11
  · show (F1 * e 2 0) * (F1 * e 2 0) + (F1 * e 2 1) * (F1 * e 2 1) + (F1 * e 2 2) * (F1 * e 2 2) = F1 ^ 2 * H 2
    linear_combination F1 ^ 2 * o22
  · show (0) * (-F1 * e 0 0) + (0) * (-F1 * e 0 1) + (0) * (-F1 * e 0 2) = 0
    ring1
  · show (F1 * e 0 0) * (0) + (F1 * e 0 1) * (0) + (F1 * e 0 2) * (0) = 0
    ring1
  · show (F1 * e 1 0) * (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) + (F1 * e 1 1) * (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) + (F1 * e 1 2) * (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) = 0
    ring1
  · show (F1 * e 2 0) * (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) + (F1 * e 2 1) * (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) + (F1 * e 2 2) * (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) = 0
    ring1
  · show (0) * (-F1 * e 1 0) + (0) * (-F1 * e 1 1) + (0) * (-F1 * e 1 2) = 0
    ring1
  · show (F1 * e 0 0) * (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) + (F1 * e 0 1) * (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) + (F1 * e 0 2) * (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) = 0
    ring1
  · show (F1 * e 1 0) * (0) + (F1 * e 1 1) * (0) + (F1 * e 1 2) * (0) = 0
    ring1
  · show (F1 * e 2 0) * (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) + (F1 * e 2 1) * (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) + (F1 * e 2 2) * (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) = 0
    ring1
  · show (0) * (-F1 * e 2 0) + (0) * (-F1 * e 2 1) + (0) * (-F1 * e 2 2) = 0
    ring1
  · show (F1 * e 0 0) * (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) + (F1 * e 0 1) * (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) + (F1 * e 0 2) * (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) = 0
    ring1
  · show (F1 * e 1 0) * (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) + (F1 * e 1 1) * (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) + (F1 * e 1 2) * (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) = 0
    ring1
  · show (F1 * e 2 0) * (0) + (F1 * e 2 1) * (0) + (F1 * e 2 2) * (0) = 0
    ring1

/-- 計算（重）：Σ_a F^a_ik F^a_jk の表（i = 1 の行）。Lagrange の恒等式と枠の直交性による -/
theorem dotF1 (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) (j k : Fin 4) :
    ∑ a, uFt K F1 e a 1 k * uFt K F1 e a j k = if (1 : Fin 4) = j then qT K F1 H 1 k else 0 := by
  obtain ⟨o00, o01, o02, o11, o12, o22⟩ := orth_split e H o
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases k
  · show (-F1 * e 0 0) * (0) + (-F1 * e 0 1) * (0) + (-F1 * e 0 2) * (0) = 0
    ring1
  · show (0) * (F1 * e 0 0) + (0) * (F1 * e 0 1) + (0) * (F1 * e 0 2) = 0
    ring1
  · show (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) * (F1 * e 1 0) + (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) * (F1 * e 1 1) + (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) * (F1 * e 1 2) = 0
    ring1
  · show (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) * (F1 * e 2 0) + (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) * (F1 * e 2 1) + (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) * (F1 * e 2 2) = 0
    ring1
  · show (-F1 * e 0 0) * (-F1 * e 0 0) + (-F1 * e 0 1) * (-F1 * e 0 1) + (-F1 * e 0 2) * (-F1 * e 0 2) = F1 ^ 2 * H 0
    linear_combination F1 ^ 2 * o00
  · show (0) * (0) + (0) * (0) + (0) * (0) = 0
    ring1
  · show (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) * (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) + (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) * (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) + (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) * (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) = K ^ 2 * (H 0 * H 1)
    linear_combination K ^ 2 * (e 1 0 * e 1 0 + e 1 1 * e 1 1 + e 1 2 * e 1 2) * o00 + K ^ 2 * (H 0) * o11 - K ^ 2 * (e 0 0 * e 1 0 + e 0 1 * e 1 1 + e 0 2 * e 1 2) * o01 - K ^ 2 * (0) * o01
  · show (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) * (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) + (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) * (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) + (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) * (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) = K ^ 2 * (H 0 * H 2)
    linear_combination K ^ 2 * (e 2 0 * e 2 0 + e 2 1 * e 2 1 + e 2 2 * e 2 2) * o00 + K ^ 2 * (H 0) * o22 - K ^ 2 * (e 0 0 * e 2 0 + e 0 1 * e 2 1 + e 0 2 * e 2 2) * o02 - K ^ 2 * (0) * o02
  · show (-F1 * e 0 0) * (-F1 * e 1 0) + (-F1 * e 0 1) * (-F1 * e 1 1) + (-F1 * e 0 2) * (-F1 * e 1 2) = 0
    linear_combination F1 ^ 2 * o01
  · show (0) * (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) + (0) * (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) + (0) * (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) = 0
    ring1
  · show (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) * (0) + (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) * (0) + (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) * (0) = 0
    ring1
  · show (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) * (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) + (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) * (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) + (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) * (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) = 0
    linear_combination K ^ 2 * (e 2 0 * e 2 0 + e 2 1 * e 2 1 + e 2 2 * e 2 2) * o01 + K ^ 2 * (0) * o22 - K ^ 2 * (e 0 0 * e 2 0 + e 0 1 * e 2 1 + e 0 2 * e 2 2) * o12 - K ^ 2 * (0) * o02
  · show (-F1 * e 0 0) * (-F1 * e 2 0) + (-F1 * e 0 1) * (-F1 * e 2 1) + (-F1 * e 0 2) * (-F1 * e 2 2) = 0
    linear_combination F1 ^ 2 * o02
  · show (0) * (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) + (0) * (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) + (0) * (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) = 0
    ring1
  · show (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) * (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) + (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) * (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) + (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) * (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) = 0
    linear_combination K ^ 2 * (e 1 0 * e 1 0 + e 1 1 * e 1 1 + e 1 2 * e 1 2) * o02 + K ^ 2 * (0) * o11 - K ^ 2 * (e 0 0 * e 1 0 + e 0 1 * e 1 1 + e 0 2 * e 1 2) * o12 - K ^ 2 * (0) * o01
  · show (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) * (0) + (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) * (0) + (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) * (0) = 0
    ring1

/-- 計算（重）：Σ_a F^a_ik F^a_jk の表（i = 2 の行）。Lagrange の恒等式と枠の直交性による -/
theorem dotF2 (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) (j k : Fin 4) :
    ∑ a, uFt K F1 e a 2 k * uFt K F1 e a j k = if (2 : Fin 4) = j then qT K F1 H 2 k else 0 := by
  obtain ⟨o00, o01, o02, o11, o12, o22⟩ := orth_split e H o
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases k
  · show (-F1 * e 1 0) * (0) + (-F1 * e 1 1) * (0) + (-F1 * e 1 2) * (0) = 0
    ring1
  · show (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) * (F1 * e 0 0) + (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) * (F1 * e 0 1) + (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) * (F1 * e 0 2) = 0
    ring1
  · show (0) * (F1 * e 1 0) + (0) * (F1 * e 1 1) + (0) * (F1 * e 1 2) = 0
    ring1
  · show (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) * (F1 * e 2 0) + (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) * (F1 * e 2 1) + (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) * (F1 * e 2 2) = 0
    ring1
  · show (-F1 * e 1 0) * (-F1 * e 0 0) + (-F1 * e 1 1) * (-F1 * e 0 1) + (-F1 * e 1 2) * (-F1 * e 0 2) = 0
    linear_combination F1 ^ 2 * o01
  · show (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) * (0) + (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) * (0) + (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) * (0) = 0
    ring1
  · show (0) * (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) + (0) * (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) + (0) * (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) = 0
    ring1
  · show (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) * (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) + (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) * (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) + (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) * (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) = 0
    linear_combination K ^ 2 * (e 2 0 * e 2 0 + e 2 1 * e 2 1 + e 2 2 * e 2 2) * o01 + K ^ 2 * (0) * o22 - K ^ 2 * (e 1 0 * e 2 0 + e 1 1 * e 2 1 + e 1 2 * e 2 2) * o02 - K ^ 2 * (0) * o12
  · show (-F1 * e 1 0) * (-F1 * e 1 0) + (-F1 * e 1 1) * (-F1 * e 1 1) + (-F1 * e 1 2) * (-F1 * e 1 2) = F1 ^ 2 * H 1
    linear_combination F1 ^ 2 * o11
  · show (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) * (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) + (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) * (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) + (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) * (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) = K ^ 2 * (H 1 * H 0)
    linear_combination K ^ 2 * (e 0 0 * e 0 0 + e 0 1 * e 0 1 + e 0 2 * e 0 2) * o11 + K ^ 2 * (H 1) * o00 - K ^ 2 * (e 0 0 * e 1 0 + e 0 1 * e 1 1 + e 0 2 * e 1 2) * o01 - K ^ 2 * (0) * o01
  · show (0) * (0) + (0) * (0) + (0) * (0) = 0
    ring1
  · show (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) * (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) + (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) * (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) + (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) * (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) = K ^ 2 * (H 1 * H 2)
    linear_combination K ^ 2 * (e 2 0 * e 2 0 + e 2 1 * e 2 1 + e 2 2 * e 2 2) * o11 + K ^ 2 * (H 1) * o22 - K ^ 2 * (e 1 0 * e 2 0 + e 1 1 * e 2 1 + e 1 2 * e 2 2) * o12 - K ^ 2 * (0) * o12
  · show (-F1 * e 1 0) * (-F1 * e 2 0) + (-F1 * e 1 1) * (-F1 * e 2 1) + (-F1 * e 1 2) * (-F1 * e 2 2) = 0
    linear_combination F1 ^ 2 * o12
  · show (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) * (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) + (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) * (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) + (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) * (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) = 0
    linear_combination K ^ 2 * (e 0 0 * e 0 0 + e 0 1 * e 0 1 + e 0 2 * e 0 2) * o12 + K ^ 2 * (0) * o00 - K ^ 2 * (e 0 0 * e 1 0 + e 0 1 * e 1 1 + e 0 2 * e 1 2) * o02 - K ^ 2 * (0) * o01
  · show (0) * (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) + (0) * (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) + (0) * (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) = 0
    ring1
  · show (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) * (0) + (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) * (0) + (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) * (0) = 0
    ring1

/-- 計算（重）：Σ_a F^a_ik F^a_jk の表（i = 3 の行）。Lagrange の恒等式と枠の直交性による -/
theorem dotF3 (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) (j k : Fin 4) :
    ∑ a, uFt K F1 e a 3 k * uFt K F1 e a j k = if (3 : Fin 4) = j then qT K F1 H 3 k else 0 := by
  obtain ⟨o00, o01, o02, o11, o12, o22⟩ := orth_split e H o
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases k
  · show (-F1 * e 2 0) * (0) + (-F1 * e 2 1) * (0) + (-F1 * e 2 2) * (0) = 0
    ring1
  · show (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) * (F1 * e 0 0) + (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) * (F1 * e 0 1) + (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) * (F1 * e 0 2) = 0
    ring1
  · show (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) * (F1 * e 1 0) + (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) * (F1 * e 1 1) + (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) * (F1 * e 1 2) = 0
    ring1
  · show (0) * (F1 * e 2 0) + (0) * (F1 * e 2 1) + (0) * (F1 * e 2 2) = 0
    ring1
  · show (-F1 * e 2 0) * (-F1 * e 0 0) + (-F1 * e 2 1) * (-F1 * e 0 1) + (-F1 * e 2 2) * (-F1 * e 0 2) = 0
    linear_combination F1 ^ 2 * o02
  · show (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) * (0) + (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) * (0) + (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) * (0) = 0
    ring1
  · show (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) * (K * (e 0 1 * e 1 2 - e 0 2 * e 1 1)) + (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) * (K * (e 0 2 * e 1 0 - e 0 0 * e 1 2)) + (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) * (K * (e 0 0 * e 1 1 - e 0 1 * e 1 0)) = 0
    linear_combination K ^ 2 * (e 1 0 * e 1 0 + e 1 1 * e 1 1 + e 1 2 * e 1 2) * o02 + K ^ 2 * (0) * o11 - K ^ 2 * (e 1 0 * e 2 0 + e 1 1 * e 2 1 + e 1 2 * e 2 2) * o01 - K ^ 2 * (0) * o12
  · show (0) * (K * (e 0 1 * e 2 2 - e 0 2 * e 2 1)) + (0) * (K * (e 0 2 * e 2 0 - e 0 0 * e 2 2)) + (0) * (K * (e 0 0 * e 2 1 - e 0 1 * e 2 0)) = 0
    ring1
  · show (-F1 * e 2 0) * (-F1 * e 1 0) + (-F1 * e 2 1) * (-F1 * e 1 1) + (-F1 * e 2 2) * (-F1 * e 1 2) = 0
    linear_combination F1 ^ 2 * o12
  · show (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) * (K * (e 1 1 * e 0 2 - e 1 2 * e 0 1)) + (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) * (K * (e 1 2 * e 0 0 - e 1 0 * e 0 2)) + (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) * (K * (e 1 0 * e 0 1 - e 1 1 * e 0 0)) = 0
    linear_combination K ^ 2 * (e 0 0 * e 0 0 + e 0 1 * e 0 1 + e 0 2 * e 0 2) * o12 + K ^ 2 * (0) * o00 - K ^ 2 * (e 0 0 * e 2 0 + e 0 1 * e 2 1 + e 0 2 * e 2 2) * o01 - K ^ 2 * (0) * o02
  · show (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) * (0) + (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) * (0) + (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) * (0) = 0
    ring1
  · show (0) * (K * (e 1 1 * e 2 2 - e 1 2 * e 2 1)) + (0) * (K * (e 1 2 * e 2 0 - e 1 0 * e 2 2)) + (0) * (K * (e 1 0 * e 2 1 - e 1 1 * e 2 0)) = 0
    ring1
  · show (-F1 * e 2 0) * (-F1 * e 2 0) + (-F1 * e 2 1) * (-F1 * e 2 1) + (-F1 * e 2 2) * (-F1 * e 2 2) = F1 ^ 2 * H 2
    linear_combination F1 ^ 2 * o22
  · show (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) * (K * (e 2 1 * e 0 2 - e 2 2 * e 0 1)) + (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) * (K * (e 2 2 * e 0 0 - e 2 0 * e 0 2)) + (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) * (K * (e 2 0 * e 0 1 - e 2 1 * e 0 0)) = K ^ 2 * (H 2 * H 0)
    linear_combination K ^ 2 * (e 0 0 * e 0 0 + e 0 1 * e 0 1 + e 0 2 * e 0 2) * o22 + K ^ 2 * (H 2) * o00 - K ^ 2 * (e 0 0 * e 2 0 + e 0 1 * e 2 1 + e 0 2 * e 2 2) * o02 - K ^ 2 * (0) * o02
  · show (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) * (K * (e 2 1 * e 1 2 - e 2 2 * e 1 1)) + (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) * (K * (e 2 2 * e 1 0 - e 2 0 * e 1 2)) + (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) * (K * (e 2 0 * e 1 1 - e 2 1 * e 1 0)) = K ^ 2 * (H 2 * H 1)
    linear_combination K ^ 2 * (e 1 0 * e 1 0 + e 1 1 * e 1 1 + e 1 2 * e 1 2) * o22 + K ^ 2 * (H 2) * o11 - K ^ 2 * (e 1 0 * e 2 0 + e 1 1 * e 2 1 + e 1 2 * e 2 2) * o12 - K ^ 2 * (0) * o12
  · show (0) * (0) + (0) * (0) + (0) * (0) = 0
    ring1

/-- 定理（中）：F^a_ik F^a_j^k は対角。仮定：枠の直交性 -/
theorem ymK_uniform (h : Fin 4 → ℝ) (K F1 : ℝ) (e : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then H i else 0) (i j : Fin 4) :
    ymK (diagInv h) (fun a i j => uFt K F1 e a i j) i j = if i = j then ∑ k, (h k)⁻¹ * qT K F1 H i k else 0 := by
  have hd : ∀ k, ∑ a, uFt K F1 e a i k * uFt K F1 e a j k = if i = j then qT K F1 H i k else 0 := by
    intro k
    fin_cases i
    · exact dotF0 K F1 e H o j k
    · exact dotF1 K F1 e H o j k
    · exact dotF2 K F1 e H o j k
    · exact dotF3 K F1 e H o j k
  have hk : ∀ k, ∑ a, (h k)⁻¹ * uFt K F1 e a i k * uFt K F1 e a j k
      = (h k)⁻¹ * if i = j then qT K F1 H i k else 0 := by
    intro k
    rw [← hd k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  rw [ymK_diag, Finset.sum_comm, Finset.sum_congr rfl fun k _ => hk k]
  by_cases hij : i = j
  · rw [if_pos hij]
    exact Finset.sum_congr rfl fun k _ => by rw [if_pos hij]
  · rw [if_neg hij]
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg hij, mul_zero]

/-- 応力の対角成分（定義）：T_ηη = (3/2)P/Ω²、T_χχ = P/(2Ω²)、T_θθ = S²T_χχ、T_φφ = S²s²T_χχ、P = f′² + K² -/
noncomputable def uT (O S s K F1 : ℝ) : Fin 4 → ℝ :=
  ![3 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2, 1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2, S ^ 2 * (1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2), S ^ 2 * s ^ 2 * (1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2)]

/-- 定理（重）：応力の 16 成分。仮定：Ω, sin χ, sin θ ≠ 0、枠の直交性 -/
theorem ymT_uniform (O S s K F1 : ℝ) (hO : O ≠ 0) (hS : S ≠ 0) (hs : s ≠ 0) (e : Fin 3 → Fin 3 → ℝ)
    (o : ∀ i j, ∑ a, e i a * e j a = if i = j then (![1, S * S, S * S * s * s] : Fin 3 → ℝ) i else 0)
    (i j : Fin 4) :
    ymT (diagMetric (sphH O O (O * S) s)) (diagInv (sphH O O (O * S) s)) (fun a i j => uFt K F1 e a i j) i j
      = if i = j then uT O S s K F1 i else 0 := by
  have hOi : O * O⁻¹ = 1 := mul_inv_cancel₀ hO
  have hSi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have hq : ymFsq (diagInv (sphH O O (O * S) s)) (fun a i j => uFt K F1 e a i j)
      = (6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4 := by
    unfold ymFsq
    have h1 : ∀ i, ∑ j, diagInv (sphH O O (O * S) s) i j
          * ymK (diagInv (sphH O O (O * S) s)) (fun a i j => uFt K F1 e a i j) i j
        = (sphH O O (O * S) s i)⁻¹ * ∑ k, (sphH O O (O * S) s k)⁻¹ * qT K F1 ![1, S * S, S * S * s * s] i k := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [ymK_uniform _ K F1 e _ o i i, diagInv_diag, if_pos rfl]
      · intro j _ hj
        rw [diagInv_offdiag _ (Ne.symm hj), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    show (-O ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (0) + (O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + ((O * S) ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s))) + (O ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + (O ^ 2)⁻¹ * (0) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S * s * s)))) + ((O * S) ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (1))) + ((O * S) ^ 2)⁻¹ * (0) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (S * S * s * s)))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * ((-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (1))) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (0))
      = (6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4
    linear_combination (-2*O⁻¹ ^ 4*(S*S⁻¹ + 1)*(F1 ^ 2*s⁻¹ ^ 2*s ^ 2 + F1 ^ 2 - K ^ 2*S ^ 2*S⁻¹ ^ 2*s⁻¹ ^ 2*s ^ 2 - 2*K ^ 2*s⁻¹ ^ 2*s ^ 2 - K ^ 2)) * hSi + (-2*O⁻¹ ^ 4*(F1 ^ 2 - 2*K ^ 2)*(s⁻¹*s + 1)) * hsi
  unfold ymT
  rw [ymK_uniform _ K F1 e _ o i j, hq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, Fin.sum_univ_four]
    have hg : diagMetric (sphH O O (O * S) s) i i = sphH O O (O * S) s i := if_pos rfl
    rw [hg]
    fin_cases i
    · show (-O ^ 2)⁻¹ * (0) + (O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + ((O * S) ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s)) - 1 / 4 * (-O ^ 2) * ((6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4) = 3 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2
      linear_combination (-3*O⁻¹ ^ 2*(F1 - K)*(F1 + K)*(O*O⁻¹ + 1)/2) * hOi + (F1 ^ 2*O⁻¹ ^ 2*(S*S⁻¹ + 1)*(s⁻¹ ^ 2*s ^ 2 + 1)) * hSi + (F1 ^ 2*O⁻¹ ^ 2*(s⁻¹*s + 1)) * hsi
    · show (-O ^ 2)⁻¹ * (F1 ^ 2 * (1)) + (O ^ 2)⁻¹ * (0) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((1) * (S * S * s * s))) - 1 / 4 * (O ^ 2) * ((6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4) = 1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2
      linear_combination (3*O⁻¹ ^ 2*(F1 - K)*(F1 + K)*(O*O⁻¹ + 1)/2) * hOi + (K ^ 2*O⁻¹ ^ 2*(S*S⁻¹ + 1)*(s⁻¹ ^ 2*s ^ 2 + 1)) * hSi + (K ^ 2*O⁻¹ ^ 2*(s⁻¹*s + 1)) * hsi
    · show (-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (1))) + ((O * S) ^ 2)⁻¹ * (0) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (K ^ 2 * ((S * S) * (S * S * s * s))) - 1 / 4 * ((O * S) ^ 2) * ((6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4) = S ^ 2 * (1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2)
      linear_combination (3*S ^ 2*O⁻¹ ^ 2*(F1 - K)*(F1 + K)*(O*O⁻¹ + 1)/2) * hOi + (K ^ 2*S ^ 2*O⁻¹ ^ 2*s⁻¹ ^ 2*s ^ 2*(S*S⁻¹ + 1)) * hSi + (K ^ 2*S ^ 2*O⁻¹ ^ 2*(s⁻¹*s + 1)) * hsi
    · show (-O ^ 2)⁻¹ * (F1 ^ 2 * (S * S * s * s)) + (O ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (1))) + ((O * S) ^ 2)⁻¹ * (K ^ 2 * ((S * S * s * s) * (S * S))) + ((O * S) ^ 2 * s ^ 2)⁻¹ * (0) - 1 / 4 * ((O * S) ^ 2 * s ^ 2) * ((6 * K ^ 2 - 6 * F1 ^ 2) * O⁻¹ ^ 4) = S ^ 2 * s ^ 2 * (1 / 2 * (F1 ^ 2 + K ^ 2) * O⁻¹ ^ 2)
      linear_combination (3*S ^ 2*O⁻¹ ^ 2*s ^ 2*(F1 - K)*(F1 + K)*(O*O⁻¹ + 1)/2) * hOi + (K ^ 2*S ^ 2*O⁻¹ ^ 2*s ^ 2*(S*S⁻¹ + 1)) * hSi
  · have hg : diagMetric (sphH O O (O * S) s) i j = 0 := if_neg hij
    rw [if_neg hij, if_neg hij, hg]
    ring1

/-! ### Einstein の 16 成分 -/

/-- Ω = Ω(η) だけの共形因子の、帯の上の関数としての形（定義） -/
def liftO (Om : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Om p.1

/-- 補題（中）：Ω(η) の帯の上の偏微分 -/
theorem liftO_partials {Om : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    ContDiffOn ℝ 2 (liftO Om) strip ∧ pE (liftO Om) (η, χ) = deriv Om η ∧ pC (liftO Om) (η, χ) = 0 ∧
    pEE (liftO Om) (η, χ) = deriv (deriv Om) η ∧ pEC (liftO Om) (η, χ) = 0 ∧ pCC (liftO Om) (η, χ) = 0 := by
  have hc : ContDiffOn ℝ 2 (liftO Om) strip := (hOm.comp contDiff_fst).contDiffOn
  have d1 : ∀ t, HasDerivAt Om (deriv Om t) t := fun t => (hOm.differentiable (by norm_num) t).hasDerivAt
  have hD : ContDiff ℝ 1 (deriv Om) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Om by rw [one_add_one_eq_two]; exact hOm)).2.2
  have d2 : ∀ t, HasDerivAt (deriv Om) (deriv (deriv Om) t) t := fun t =>
    (hD.differentiable le_rfl t).hasDerivAt
  have h := CFT.NeckIsometry.partials_of_lines hc (fE := fun η _ => deriv Om η) (fC := fun _ _ => 0)
    (fEE := fun η _ => deriv (deriv Om) η) (fEC := fun _ _ => 0) (fCC := fun _ _ => 0)
    (fun η χ _ _ => d1 η) (fun η χ _ _ => hasDerivAt_const χ (Om η)) (fun η χ _ _ => d2 η)
    (fun η χ _ _ => hasDerivAt_const η (0 : ℝ)) (fun η χ _ _ => hasDerivAt_const χ (0 : ℝ)) η χ h0 h1
  exact ⟨hc, h⟩

/-- Einstein テンソルの対角成分（定義）：G_ηη = 3(Ω² + Ω′²)/Ω²、G_ij = h_ij(−2ΩΩ″ + Ω′² − Ω²)/Ω² -/
noncomputable def gT (O O1 O2 S s : ℝ) : Fin 4 → ℝ :=
  ![3 * (O ^ 2 + O1 ^ 2) * O⁻¹ ^ 2, (-2 * O * O2 + O1 ^ 2 - O ^ 2) * O⁻¹ ^ 2,
    S ^ 2 * ((-2 * O * O2 + O1 ^ 2 - O ^ 2) * O⁻¹ ^ 2), s ^ 2 * (S ^ 2 * ((-2 * O * O2 + O1 ^ 2 - O ^ 2) * O⁻¹ ^ 2))]

/-- 定理（重）：計量 Ω(η)²(−dη² + dΩ₃²) の Einstein テンソルの 16 成分（実際の微分から）。
    仮定：Ω は C² 級、Ω(η) ≠ 0、0 < χ < π、sin θ ≠ 0 -/
theorem einstein_uniform {Om : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) {η χ θ : ℝ} (hO : Om η ≠ 0) (h0 : 0 < χ) (h1 : χ < π)
    (hs : sin θ ≠ 0) (i j : Fin 4) : einStrip (liftO Om) (η, χ) θ i j
      = if i = j then gT (Om η) (deriv Om η) (deriv (deriv Om) η) (sin χ) (sin θ) i else 0 := by
  obtain ⟨hc, dE, dC, dEE, dEC, dCC⟩ := liftO_partials hOm η χ h0 h1
  have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hv : liftO Om (η, χ) = Om η := rfl
  rw [einStrip_eq_einConf (liftO Om) hc η χ θ h0 h1 hs (by rw [hv]; exact hO), dE, dC, dEE, dEC, dCC, hv]
  have t00 := einConf_tt (Om η) (sin χ) (cos χ) (sin θ) (cos θ) (deriv Om η) 0 (deriv (deriv Om) η) 0 0 hO hS
    (sin_sq_add_cos_sq χ)
  have t01 := einConf_tx (Om η) (sin χ) (cos χ) (sin θ) (cos θ) (deriv Om η) 0 (deriv (deriv Om) η) 0 0 hO hS
  have t11 := einConf_xx (Om η) (sin χ) (cos χ) (sin θ) (cos θ) (deriv Om η) 0 (deriv (deriv Om) η) 0 0 hO hS
    (sin_sq_add_cos_sq χ)
  have t22 := einConf_thth (Om η) (sin χ) (cos χ) (sin θ) (cos θ) (deriv Om η) 0 (deriv (deriv Om) η) 0 0 hO hS
  obtain ⟨a02, a03, a12, a13, a20, a21, a23, a30, a31, a32, a10, a33⟩ :=
    einConf_offdiag (Om η) (sin χ) (cos χ) (sin θ) (cos θ) (deriv Om η) 0 (deriv (deriv Om) η) 0 0
  have z01 := t01.trans (show (-2 * Om η * 0 + 4 * deriv Om η * 0) / Om η ^ 2 = 0 by ring1)
  have z22 := t22.trans (show sin χ ^ 2 * (-Om η ^ 2 + 2 * Om η * 0 - 2 * Om η * deriv (deriv Om) η
      + 2 * (cos χ / sin χ) * Om η * 0 - 0 ^ 2 + deriv Om η ^ 2) / Om η ^ 2
    = sin χ ^ 2 * ((-2 * Om η * deriv (deriv Om) η + deriv Om η ^ 2 - Om η ^ 2) * (Om η)⁻¹ ^ 2) by ring1)
  fin_cases i <;> fin_cases j
  · exact t00.trans (show (3 * Om η ^ 2 - 4 * (cos χ / sin χ) * Om η * 0 - 2 * Om η * 0 + 0 ^ 2 + 3 * deriv Om η ^ 2)
      / Om η ^ 2 = 3 * (Om η ^ 2 + deriv Om η ^ 2) * (Om η)⁻¹ ^ 2 by ring1)
  · exact z01
  · exact a02
  · exact a03
  · exact a10.trans z01
  · exact t11.trans (show (-Om η ^ 2 + 4 * (cos χ / sin χ) * Om η * 0 - 2 * Om η * deriv (deriv Om) η + 3 * 0 ^ 2
      + deriv Om η ^ 2) / Om η ^ 2
      = (-2 * Om η * deriv (deriv Om) η + deriv Om η ^ 2 - Om η ^ 2) * (Om η)⁻¹ ^ 2 by ring1)
  · exact a12
  · exact a13
  · exact a20
  · exact a21
  · exact z22
  · exact a23
  · exact a30
  · exact a31
  · exact a32
  · exact a33.trans (by rw [z22]; rfl)

/-! ### 4 次元の全成分 ⇔ 三つの式 -/

/-- 一様な配位の Einstein–Yang–Mills の方程式の全成分（定義）：S³ のすべての点（極を除く）で、
    G_ij = 2ℓ²T_ij（16 成分）と ∂_μ(√g F^aμν) + ε A F = 0（12 成分）。2ℓ² = 8πG/g² -/
def UniformEYM (l : ℝ) (Om f : ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ χ θ φ : ℝ, 0 < χ → χ < π → sin θ ≠ 0 →
    (∀ i j, einStrip (liftO Om) (η, χ) θ i j
      = 2 * l ^ 2 * ymT (diagMetric (sphH (Om η) (Om η) (Om η * sin χ) (sin θ)))
          (diagInv (sphH (Om η) (Om η) (Om η * sin χ) (sin θ))) (fun a i j => uF f a i j η χ θ φ) i j) ∧
    ∀ a ν, uR Om f a ν η χ θ φ = 0

/-- 補題（中）：対角成分の方程式 ⇔ 拘束と Ω″ = −Ω。仮定：Ω ≠ 0 -/
theorem alg_uniform (l O O1 O2 P : ℝ) (hO : O ≠ 0) :
    (3 * (O ^ 2 + O1 ^ 2) * O⁻¹ ^ 2 = 2 * l ^ 2 * (3 / 2 * P * O⁻¹ ^ 2) ∧
      (-2 * O * O2 + O1 ^ 2 - O ^ 2) * O⁻¹ ^ 2 = 2 * l ^ 2 * (1 / 2 * P * O⁻¹ ^ 2)) ↔
    (O2 = -O ∧ O1 ^ 2 + O ^ 2 = l ^ 2 * P) := by
  have hi : O⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hO)
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : O1 ^ 2 + O ^ 2 = l ^ 2 * P := by
      have e : (3 * (O1 ^ 2 + O ^ 2 - l ^ 2 * P)) * O⁻¹ ^ 2 = 0 := by linear_combination h1
      have := (mul_eq_zero.mp e).resolve_right hi
      linarith
    have k2 : -2 * O * O2 + O1 ^ 2 - O ^ 2 = l ^ 2 * P := by
      have e : (-2 * O * O2 + O1 ^ 2 - O ^ 2 - l ^ 2 * P) * O⁻¹ ^ 2 = 0 := by linear_combination h2
      have := (mul_eq_zero.mp e).resolve_right hi
      linarith
    have k3 : O * (O2 + O) = 0 := by linear_combination (1 / 2 : ℝ) * k1 - (1 / 2 : ℝ) * k2
    exact ⟨by have := (mul_eq_zero.mp k3).resolve_left hO; linarith, k1⟩
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (3 * O⁻¹ ^ 2) * h2
    · linear_combination (O⁻¹ ^ 2) * h2 - (2 * O * O⁻¹ ^ 2) * h1

/-- X.11-B の導出（定理・重）：4 次元の全成分 ⇔ f″ = 2f(1 − f²)、Ω″ = −Ω、Ω′² + Ω² = ℓ²(f′² + (1 − f²)²)。
    f は Ω の 2 階の方程式に現れず、Ω は f の方程式に現れない。つなぐのは拘束の一つだけ。
    仮定：Ω, f は C² 級、Ω(η) ≠ 0 -/
theorem uniform_eym_iff (l : ℝ) {Om f : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) (hf : ContDiff ℝ 2 f) {η : ℝ} (hO : Om η ≠ 0) :
    UniformEYM l Om f η ↔
      (deriv (deriv f) η = 2 * f η * (1 - f η ^ 2) ∧ deriv (deriv Om) η = -Om η ∧
        deriv Om η ^ 2 + Om η ^ 2 = l ^ 2 * (deriv f η ^ 2 + (1 - f η ^ 2) ^ 2)) := by
  have d1 : ∀ t, HasDerivAt f (deriv f t) t := fun t => (hf.differentiable (by norm_num) t).hasDerivAt
  have hD : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f by rw [one_add_one_eq_two]; exact hf)).2.2
  have d2 : HasDerivAt (deriv f) (deriv (deriv f) η) η := (hD.differentiable le_rfl η).hasDerivAt
  have hP : deriv f η ^ 2 + (f η ^ 2 - 1) ^ 2 = deriv f η ^ 2 + (1 - f η ^ 2) ^ 2 := by ring1
  have T : ∀ χ θ φ : ℝ, sin χ ≠ 0 → sin θ ≠ 0 → ∀ i j,
      ymT (diagMetric (sphH (Om η) (Om η) (Om η * sin χ) (sin θ)))
          (diagInv (sphH (Om η) (Om η) (Om η * sin χ) (sin θ))) (fun a i j => uF f a i j η χ θ φ) i j
        = if i = j then uT (Om η) (sin χ) (sin θ) (f η ^ 2 - 1) (deriv f η) i else 0 := by
    intro χ θ φ hS hs i j
    have hF : (fun (a : Fin 3) (i j : Fin 4) => uF f a i j η χ θ φ)
        = fun a i j => uFt (f η ^ 2 - 1) (deriv f η) (fun i b => frame i b χ θ φ) a i j := by
      funext a i j
      exact uF_eq (d1 η) χ θ φ a i j
    rw [hF]
    exact ymT_uniform (Om η) (sin χ) (sin θ) (f η ^ 2 - 1) (deriv f η) hO hS hs _ (frame_orth χ θ φ) i j
  constructor
  · intro h
    have hp := pi_pos
    have m0 : (0 : ℝ) < π / 2 := by linarith
    have m1 : π / 2 < π := by linarith
    have hS : sin (π / 2) ≠ 0 := by
      rw [sin_pi_div_two]
      exact one_ne_zero
    obtain ⟨hE, hY⟩ := h (π / 2) (π / 2) 0 m0 m1 hS
    have e00 := hE 0 0
    have e11 := hE 1 1
    rw [einstein_uniform hOm hO m0 m1 hS, T _ _ _ hS hS, if_pos rfl, if_pos rfl] at e00 e11
    have k := (alg_uniform l (Om η) (deriv Om η) (deriv (deriv Om) η)
      (deriv f η ^ 2 + (f η ^ 2 - 1) ^ 2) hO).mp ⟨e00, e11⟩
    rw [hP] at k
    refine ⟨?_, k.1, k.2⟩
    -- Yang–Mills：e_χ は単位ベクトル
    have hg : ∀ a, (-deriv (deriv f) η + 2 * f η * (1 - f η ^ 2))
        * (sin (π / 2) * sin (π / 2) * sin (π / 2) * frame 0 a (π / 2) (π / 2) 0) = 0 := fun a =>
      (uR_eq d1 d2 hOm.continuous.continuousAt hO hS hS 0 a 1).symm.trans (hY a 1)
    have ho : ∑ a, frame 0 a (π / 2) (π / 2) 0 * frame 0 a (π / 2) (π / 2) 0 = 1 :=
      (frame_orth (π / 2) (π / 2) 0 0 0).trans (if_pos rfl)
    rw [Fin.sum_univ_three] at ho
    have g0 := hg 0
    have g1 := hg 1
    have g2 := hg 2
    rw [sin_pi_div_two] at g0 g1 g2
    have e : -deriv (deriv f) η + 2 * f η * (1 - f η ^ 2) = 0 := by
      linear_combination (frame 0 0 (π / 2) (π / 2) 0) * g0 + (frame 0 1 (π / 2) (π / 2) 0) * g1
        + (frame 0 2 (π / 2) (π / 2) 0) * g2 - (-deriv (deriv f) η + 2 * f η * (1 - f η ^ 2)) * ho
    linarith
  · rintro ⟨h1, h2, h3⟩ χ θ φ h0 h1' hs
    have hS : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1').ne'
    rw [← hP] at h3
    obtain ⟨k0, k1⟩ := (alg_uniform l (Om η) (deriv Om η) (deriv (deriv Om) η)
      (deriv f η ^ 2 + (f η ^ 2 - 1) ^ 2) hO).mpr ⟨h2, h3⟩
    constructor
    · intro i j
      rw [einstein_uniform hOm hO h0 h1' hs, T _ _ _ hS hs]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        fin_cases i
        · exact k0
        · exact k1
        · show sin χ ^ 2 * ((-2 * Om η * deriv (deriv Om) η + deriv Om η ^ 2 - Om η ^ 2) * (Om η)⁻¹ ^ 2)
            = 2 * l ^ 2 * (sin χ ^ 2 * (1 / 2 * (deriv f η ^ 2 + (f η ^ 2 - 1) ^ 2) * (Om η)⁻¹ ^ 2))
          linear_combination (sin χ ^ 2) * k1
        · show sin θ ^ 2 * (sin χ ^ 2 * ((-2 * Om η * deriv (deriv Om) η + deriv Om η ^ 2 - Om η ^ 2) * (Om η)⁻¹ ^ 2))
            = 2 * l ^ 2 * (sin χ ^ 2 * sin θ ^ 2 * (1 / 2 * (deriv f η ^ 2 + (f η ^ 2 - 1) ^ 2) * (Om η)⁻¹ ^ 2))
          linear_combination (sin θ ^ 2 * sin χ ^ 2) * k1
      · rw [if_neg hij, if_neg hij, mul_zero]
    · intro a ν
      rw [uR_eq d1 d2 hOm.continuous.continuousAt hO hS hs φ a ν]
      have g : -deriv (deriv f) η + 2 * f η * (1 - f η ^ 2) = 0 := by linarith
      rw [g]
      fin_cases ν
      · rfl
      · exact zero_mul _
      · exact zero_mul _
      · exact zero_mul _

end CFT.UniformEYM
