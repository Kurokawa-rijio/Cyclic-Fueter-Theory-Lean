/-
  Euler・Pontryagin 係数に対する実条件・部門交換対称性・
  アノマリー型の走りの判定核。

  部門係数を u = α_E + Θ_grav（自己双対部門）、
  v = α_E − Θ_grav（反自己双対部門）と置く。ここで判定するのは、
  どの対称性・条件がどの係数を固定し、どれを固定しないかである。

  * 部門係数が (k, 0) の形（自己双対部門のみ）なら
    α_E = Θ_grav = k/2 であり、(0, k) の形（反自己双対部門のみ）
    なら α_E = −Θ_grav = k/2 である。すなわち単一部門の作用は
    二係数の間に等式を課すが、k 自体の値は決めない。
  * 実条件を「複素化した部門係数の組 (u, v) に対して
    v = ū」とモデル化する（複素共役が自己双対部門と
    反自己双対部門を交換するという入力のもと）。このとき
    α_E = (u + v)/2 は実数 Re u に等しく、
    Θ_grav = (u − v)/2 は純虚数 i·Im u に等しい。したがって
    実条件だけでは Θ_grav は消えず、α_E、Θ_grav の両方に
    実数性を課して初めて Θ_grav = 0 が従う。実条件と
    「係数は実数」という仮定は別の入力である。
  * 実条件のもとで自己双対部門のみ（v = 0）なら u = 0 となり、
    位相密度は消える。非自明な位相項は共役な対として
    両部門に現れなければならない。パリティ不変性のもとでも
    自己双対部門のみの非自明な項は残らない。
  * 部門交換 (u, v) ↦ (v, u) の不変性は Θ_grav = 0 と同値であり、
    符号付き部門交換 (u, v) ↦ (−v, −u) の不変性は α_E = 0 と
    同値である。τ 構造がどちらの交換を実装するかは入力であり、
    ここでは同定しない。どちらの交換も、もう一方の係数の値は
    決めない。
  * α_E が対数スケール s について α_E(s) = α₀ + c·s と走る場合
    （c はアノマリー係数に比例する量という入力のもと）、
    差 α_E(s + t) − α_E(s) = c·t は有限部分 α₀ に依らず、
    処方の変更 α₀ ↦ α₀ + d は差を変えない。走りの係数 c は
    差から決まるが、有限部分 α₀ は c からは決まらない。
    アノマリーが決めるのは走りであって有限部分ではない。
  * 上の対称性はいずれも α_E の値を固定しない
    （Θ_grav = 0 で α_E が任意の族がパリティ不変性をみたす）。
    重みのレベルでは α_E は 2π 周期でしか意味をもたない。

  留保：実条件の部門交換としてのモデル化、自己双対作用の
  部門係数の読み取り（規格化と境界項を含む）、τ 構造が実装する
  交換の同定、アノマリー係数 c の値そのものは入力であり、
  ここでは導出しない。係数の値は固定しない。
-/
import CFT.Quantum.EulerPontryaginCoefficients

namespace CFT.QG23Reality

open CFT.QG23EulerPontryagin

/-! ## 単一部門の作用が課す等式 -/

/-- 自己双対部門のみ（部門係数 (k, 0)）なら α_E = Θ_grav = k/2。 -/
theorem sd_only_coeffs {α Θ k : ℝ}
    (hu : α + Θ = k) (hv : α - Θ = 0) :
    α = k / 2 ∧ Θ = k / 2 := by
  constructor <;> linarith

/-- 反自己双対部門のみ（部門係数 (0, k)）なら α_E = −Θ_grav = k/2。 -/
theorem asd_only_coeffs {α Θ k : ℝ}
    (hu : α + Θ = 0) (hv : α - Θ = k) :
    α = k / 2 ∧ Θ = -k / 2 := by
  constructor <;> linarith

/-- 密度が恒等的に k·a（自己双対部門のみ）なら α_E = Θ_grav。 -/
theorem sd_density_eq {α Θ k : ℝ}
    (h : ∀ a b : ℝ, topoDensity α Θ a b = k * a) :
    α = Θ ∧ α + Θ = k := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  rw [topoDensity_sector] at h₁ h₂
  constructor <;> linarith

/-- 密度が恒等的に k·b（反自己双対部門のみ）なら α_E = −Θ_grav。 -/
theorem asd_density_eq {α Θ k : ℝ}
    (h : ∀ a b : ℝ, topoDensity α Θ a b = k * b) :
    α = -Θ ∧ α - Θ = k := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  rw [topoDensity_sector] at h₁ h₂
  constructor <;> linarith

/-- 単一部門の等式は k の値を決めない：任意の k が実現できる。 -/
theorem sd_only_any_k (k : ℝ) :
    ∃ α Θ : ℝ, α + Θ = k ∧ α - Θ = 0 :=
  ⟨k / 2, k / 2, by ring, by ring⟩

/-! ## 実条件：部門係数の共役対 -/

/-- 実条件 v = ū のもとで α_E = (u + v)/2 は実数 Re u に等しい。 -/
theorem reality_alpha_real (u : ℂ) :
    (u + starRingEnd ℂ u) / 2 = (u.re : ℂ) := by
  apply Complex.ext <;> simp

/-- 実条件 v = ū のもとで Θ_grav = (u − v)/2 は純虚数 i·Im u。 -/
theorem reality_theta_imag (u : ℂ) :
    (u - starRingEnd ℂ u) / 2 = (u.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- 実条件だけでは Θ_grav は消えない（u = i の反例）。 -/
theorem reality_not_force_theta_zero :
    ∃ u : ℂ, (u - starRingEnd ℂ u) / 2 ≠ 0 :=
  ⟨Complex.I, by
    rw [reality_theta_imag]
    simp⟩

/-- 実条件に加えて Θ_grav の実数性を課せば Θ_grav = 0。
    実条件と係数の実数性は別の入力である。 -/
theorem reality_and_theta_real {u : ℂ} {Θ : ℝ}
    (hΘ : (u - starRingEnd ℂ u) / 2 = (Θ : ℂ)) : Θ = 0 := by
  rw [reality_theta_imag] at hΘ
  have h2 := congrArg Complex.re hΘ
  simp at h2
  exact h2.symm

/-- 実条件のもとで自己双対部門のみ（v = 0）なら位相項は消える。 -/
theorem reality_sd_only_trivial {u : ℂ}
    (hv : starRingEnd ℂ u = 0) : u = 0 := by
  have h := congrArg (starRingEnd ℂ) hv
  simpa using h

/-- パリティ不変性のもとで自己双対部門のみなら位相項は消える。 -/
theorem parity_sd_only_trivial {α Θ k : ℝ}
    (hpar : ∀ a b : ℝ, topoDensity α Θ b a = topoDensity α Θ a b)
    (hsd : ∀ a b : ℝ, topoDensity α Θ a b = k * a) : k = 0 := by
  have hΘ : Θ = 0 := (parity_invariant_iff α Θ).mp hpar
  have hα := (sd_density_eq hsd).1
  have hk := (sd_density_eq hsd).2
  linarith

/-! ## 部門交換対称性 -/

/-- 部門交換 (u, v) ↦ (v, u) の不変性は Θ_grav = 0 と同値。 -/
theorem swap_invariant_iff {α Θ : ℝ} :
    (α + Θ = α - Θ) ↔ Θ = 0 := by
  constructor <;> intro h <;> linarith

/-- 符号付き部門交換 (u, v) ↦ (−v, −u) の不変性は α_E = 0 と同値。 -/
theorem signed_swap_invariant_iff {α Θ : ℝ} :
    (α + Θ = -(α - Θ)) ↔ α = 0 := by
  constructor <;> intro h <;> linarith

/-- 部門交換の不変性は α_E の値を決めない。 -/
theorem swap_not_determine_alpha :
    ∃ α α' : ℝ, α ≠ α' ∧
      (α + 0 = α - 0) ∧ (α' + 0 = α' - 0) :=
  ⟨0, 1, by norm_num, by ring, by ring⟩

/-- 符号付き部門交換の不変性は Θ_grav の値を決めない。 -/
theorem signed_swap_not_determine_theta :
    ∃ Θ Θ' : ℝ, Θ ≠ Θ' ∧
      (0 + Θ = -(0 - Θ)) ∧ (0 + Θ' = -(0 - Θ')) :=
  ⟨0, 1, by norm_num, by ring, by ring⟩

/-- パリティ不変性は α_E の値を決めない：
    Θ_grav = 0 で α_E が任意の族がパリティ不変性をみたす。 -/
theorem parity_not_determine_alpha (α : ℝ) :
    ∀ a b : ℝ, topoDensity α 0 b a = topoDensity α 0 a b :=
  (parity_invariant_iff α 0).mpr rfl

/-! ## アノマリー型の走りと有限部分 -/

/-- 対数スケール s についての走り α_E(s) = α₀ + c·s。
    c はアノマリー係数に比例する量、α₀ は有限部分。 -/
def runningAlpha (α₀ c s : ℝ) : ℝ := α₀ + c * s

/-- 差は有限部分 α₀ に依らない。 -/
theorem running_diff (α₀ c s t : ℝ) :
    runningAlpha α₀ c (s + t) - runningAlpha α₀ c s = c * t := by
  simp [runningAlpha]; ring

/-- 処方の変更（有限部分のずれ）は差を変えない。 -/
theorem prescription_shift_diff (α₀ c d s t : ℝ) :
    runningAlpha (α₀ + d) c (s + t) - runningAlpha (α₀ + d) c s
      = runningAlpha α₀ c (s + t) - runningAlpha α₀ c s := by
  rw [running_diff, running_diff]

/-- 処方の変更は値そのものをちょうど d だけずらす。 -/
theorem prescription_shift_value (α₀ c d s : ℝ) :
    runningAlpha (α₀ + d) c s = runningAlpha α₀ c s + d := by
  simp [runningAlpha]; ring

/-- 走りの係数 c は差から決まる（t ≠ 0）。 -/
theorem running_coeff_determined {α₀ c c' s t : ℝ} (ht : t ≠ 0)
    (h : runningAlpha α₀ c (s + t) - runningAlpha α₀ c s
       = runningAlpha α₀ c' (s + t) - runningAlpha α₀ c' s) :
    c = c' := by
  rw [running_diff, running_diff] at h
  exact mul_right_cancel₀ ht h

/-- 有限部分 α₀ は走りの係数 c からは決まらない。 -/
theorem finite_part_not_determined (c : ℝ) :
    ∃ α₀ α₀' : ℝ, α₀ ≠ α₀' ∧
      ∀ s t : ℝ,
        runningAlpha α₀ c (s + t) - runningAlpha α₀ c s
          = runningAlpha α₀' c (s + t) - runningAlpha α₀' c s :=
  ⟨0, 1, by norm_num, fun s t => by rw [running_diff, running_diff]⟩

/-- 走りがなければ（c = 0）α_E はスケールに依らないが、
    その値は依然として自由である。 -/
theorem no_running_value_free (α₀ s : ℝ) :
    runningAlpha α₀ 0 s = α₀ := by
  simp [runningAlpha]

/-! ## 組立て -/

/-- 判定の組立て：単一部門は等式を課し、実条件は共役対を課し、
    部門交換は Θ_grav = 0 を、符号付き交換は α_E = 0 を課すが、
    いずれも残りの係数の値は決めない。走りは差を決めるが
    有限部分を決めない。 -/
theorem reality_assembly (α Θ k : ℝ) :
    ((α + Θ = k ∧ α - Θ = 0) → α = Θ) ∧
    ((α + Θ = α - Θ) ↔ Θ = 0) ∧
    ((α + Θ = -(α - Θ)) ↔ α = 0) ∧
    (∀ a b : ℝ, topoDensity α 0 b a = topoDensity α 0 a b) := by
  refine ⟨fun h => ?_, swap_invariant_iff, signed_swap_invariant_iff,
    parity_not_determine_alpha α⟩
  have := (sd_only_coeffs h.1 h.2)
  rw [this.1, this.2]

end CFT.QG23Reality
