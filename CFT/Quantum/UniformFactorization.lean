/-
  一様等方な EYM の因数分解。

  二つの一次の因子 U(x) = x、V(f) = 1 − f² を使うと、
  * 拘束 x′² + x² = f′² + V² は、z = x′ + iU、ζ = f′ + iV の長さの一致 |z|² = |ζ|²。
    運動方程式は「長さを変えない回転」z′ = iU′z、ζ′ = iV′ζ と同値（`rot_iff`）。
    比べた位相は w = z·conj ζ が w′ = i(U′ − V′)w をみたすことで表せ、ここでは U′ − V′ = 1 + 2f
  * U² − V² = (U + V)(U − V)。一次の組 ε(∂_x + ∂_f)Ψ = (U + V)Φ、ε(∂_x − ∂_f)Φ = (U − V)Ψ から
    ε²(∂_x² − ∂_f²)Ψ = (U² − V²)Ψ + ε(U′ − V′)Φ。余りの係数も同じ U′ − V′。
    ただし余りは一次の組の選び方に依る（V → −V なら U′ + V′）。二つはどちらも S の二階微分 S_xx − S_ff
  * S = σ₁A + σ₂B（A′ = U、B′ = V）は S_x² − S_f² = U² − V² の厳密解
  * B = f − f³/3 の f = −1 と 1 の差 4/3 を ε = ħg²/(6π²) で割ると 8π²/(ħg²)
-/
import CFT.Quantum.UniformEinsteinYangMills
import CFT.Quantum.SechFourthIntegral

namespace CFT.UniformFactor -- 一様な EYM

open Real Filter Topology

/-! ### 1. 拘束と運動方程式：長さを保つ回転 -/

/-- 複素数の組 v + iu（定義） -/
noncomputable def cz (u v : ℝ) : ℂ := (v : ℂ) + (u : ℂ) * Complex.I

/-- 計算（軽）：|v + iu|² = v² + u² -/
theorem cz_normSq (u v : ℝ) : Complex.normSq (cz u v) = v ^ 2 + u ^ 2 := Complex.normSq_add_mul_I v u

/-- 定理（中）：x′ = v のとき、v′ = −U(x)U′(x) ⇔ z = v + iU(x) が z′ = iU′(x)z をみたす。
    仮定：U は点 x(t) で微分係数 u1 をもつ -/
theorem rot_iff {U x v : ℝ → ℝ} {u1 t : ℝ} (hU : HasDerivAt U u1 (x t)) (hx : HasDerivAt x (v t) t) :
    HasDerivAt v (-(U (x t) * u1)) t ↔
      HasDerivAt (fun s => cz (U (x s)) (v s)) (Complex.I * u1 * cz (U (x t)) (v t)) t := by
  have hu : HasDerivAt (fun s => U (x s)) (u1 * v t) t := hU.comp t hx
  constructor
  · intro hv
    refine (hv.ofReal_comp.add (hu.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    unfold cz
    push_cast
    linear_combination (-((U (x t) : ℂ) * u1)) * Complex.I_sq
  · intro h
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have e : v = ⇑Complex.reCLM ∘ fun s => cz (U (x s)) (v s) := by
      funext s
      simp [cz]
    rw [e]
    refine h2.congr_deriv ?_
    simp [cz]
    ring

/-- 定理（中）：回転なら長さは一定。v′ = −U U′、x′ = v がすべての時刻で成り立つとき、v² + U(x)² は定数 -/
theorem rot_const {U U1 x v : ℝ → ℝ} (hU : ∀ y, HasDerivAt U (U1 y) y) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(U (x t) * U1 (x t))) t) (s t : ℝ) :
    Complex.normSq (cz (U (x s)) (v s)) = Complex.normSq (cz (U (x t)) (v t)) := by
  have h : ∀ r, HasDerivAt (fun r => v r ^ 2 + U (x r) ^ 2) 0 r := by
    intro r
    have hu : HasDerivAt (fun r => U (x r)) (U1 (x r) * v r) r := (hU (x r)).comp r (hx r)
    refine (((hv r).pow 2).add (hu.pow 2)).congr_deriv ?_
    push_cast
    ring
  rw [cz_normSq, cz_normSq]
  exact is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) s t

/-- 定理（中）：二つの回転 z′ = iaz、ζ′ = ibζ の位相の差。w = z·conj ζ は w′ = i(a − b)w -/
theorem phase_diff {z ζ : ℝ → ℂ} {a b t : ℝ} (hz : HasDerivAt z (Complex.I * a * z t) t)
    (hζ : HasDerivAt ζ (Complex.I * b * ζ t) t) :
    HasDerivAt (fun s => z s * (starRingEnd ℂ) (ζ s))
      (Complex.I * ((a - b : ℝ) : ℂ) * (z t * (starRingEnd ℂ) (ζ t))) t := by
  have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hζ
  have h3 : HasDerivAt (fun s => (starRingEnd ℂ) (ζ s)) ((starRingEnd ℂ) (Complex.I * b * ζ t)) t := h2
  refine (hz.mul h3).congr_deriv ?_
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-! ### 2. 量子の方程式：一次の組と順序の余り -/

/-- 定理（中）：ε(∂_x + ∂_f)Ψ = (U + V)Φ が至る所で成り立てば、
    ε²(Ψ_xx − Ψ_ff) = ε(U′ − V′)Φ + (U + V)·ε(Φ_x − Φ_f)。
    仮定：Ψ の一階の偏微分 Ψ_x, Ψ_f が点 (x, f) で偏微分でき、混合の二階微分が等しい（m） -/
theorem factor_step (ε : ℝ) {U V : ℝ → ℝ} {Ψx Ψf Φ : ℝ → ℝ → ℂ} {x f u1 v1 : ℝ} {Pxx Pff m Φx Φf : ℂ}
    (hU : HasDerivAt U u1 x) (hV : HasDerivAt V v1 f)
    (h1 : ∀ x f, (ε : ℂ) * (Ψx x f + Ψf x f) = ((U x + V f : ℝ) : ℂ) * Φ x f)
    (hxx : HasDerivAt (fun y => Ψx y f) Pxx x) (hfx : HasDerivAt (fun y => Ψf y f) m x)
    (hxf : HasDerivAt (fun y => Ψx x y) m f) (hff : HasDerivAt (fun y => Ψf x y) Pff f)
    (hΦx : HasDerivAt (fun y => Φ y f) Φx x) (hΦf : HasDerivAt (fun y => Φ x y) Φf f) :
    (ε : ℂ) ^ 2 * (Pxx - Pff)
      = ε * ((u1 - v1 : ℝ) : ℂ) * Φ x f + ((U x + V f : ℝ) : ℂ) * (ε * (Φx - Φf)) := by
  have a1 := (hxx.add hfx).const_mul (ε : ℂ)
  have a2 := (hxf.add hff).const_mul (ε : ℂ)
  have b1 := ((hU.add_const (V f)).ofReal_comp).mul hΦx
  have b2 := ((hV.const_add (U x)).ofReal_comp).mul hΦf
  have e1 : (ε : ℂ) * (Pxx + m) = (u1 : ℂ) * Φ x f + ((U x + V f : ℝ) : ℂ) * Φx := by
    refine a1.unique (b1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact h1 y f
  have e2 : (ε : ℂ) * (m + Pff) = (v1 : ℂ) * Φ x f + ((U x + V f : ℝ) : ℂ) * Φf := by
    refine a2.unique (b2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact h1 x y
  push_cast at e1 e2 ⊢
  linear_combination (ε : ℂ) * e1 - (ε : ℂ) * e2

/-- 定理（中）：一次の組の解がみたす二階の方程式。
    ε²(Ψ_xx − Ψ_ff) = (U² − V²)Ψ + ε(U′ − V′)Φ。Ψx, Ψf が Ψ の偏微分であることは使わない。混合微分が等しいこと（m）は仮定 -/
theorem factor_pair (ε : ℝ) {U V : ℝ → ℝ} {Ψ Ψx Ψf Φ : ℝ → ℝ → ℂ} {x f u1 v1 : ℝ} {Pxx Pff m Φx Φf : ℂ}
    (hU : HasDerivAt U u1 x) (hV : HasDerivAt V v1 f)
    (h1 : ∀ x f, (ε : ℂ) * (Ψx x f + Ψf x f) = ((U x + V f : ℝ) : ℂ) * Φ x f)
    (h2 : (ε : ℂ) * (Φx - Φf) = ((U x - V f : ℝ) : ℂ) * Ψ x f)
    (hxx : HasDerivAt (fun y => Ψx y f) Pxx x) (hfx : HasDerivAt (fun y => Ψf y f) m x)
    (hxf : HasDerivAt (fun y => Ψx x y) m f) (hff : HasDerivAt (fun y => Ψf x y) Pff f)
    (hΦx : HasDerivAt (fun y => Φ y f) Φx x) (hΦf : HasDerivAt (fun y => Φ x y) Φf f) :
    (ε : ℂ) ^ 2 * (Pxx - Pff)
      = ((U x ^ 2 - V f ^ 2 : ℝ) : ℂ) * Ψ x f + ε * ((u1 - v1 : ℝ) : ℂ) * Φ x f := by
  rw [factor_step ε hU hV h1 hxx hfx hxf hff hΦx hΦf, h2]
  push_cast
  ring

/-! ### 3. Hamilton–Jacobi の厳密解と指数関数 -/

/-- 補題（中）：E = exp((σA + c)/ε)、A′ = U のとき、E の 2 階までの微分 -/
theorem exp_jet {ε σ c : ℝ} {A U : ℝ → ℝ} {u1 y : ℝ} (hA : ∀ y, HasDerivAt A (U y) y)
    (hU : HasDerivAt U u1 y) :
    (∀ y, HasDerivAt (fun y => exp ((σ * A y + c) / ε)) (exp ((σ * A y + c) / ε) * (σ * U y / ε)) y) ∧
    HasDerivAt (fun y => exp ((σ * A y + c) / ε) * (σ * U y / ε))
      (exp ((σ * A y + c) / ε) * ((σ * U y / ε) ^ 2 + σ * u1 / ε)) y := by
  have h1 : ∀ y, HasDerivAt (fun y => exp ((σ * A y + c) / ε)) (exp ((σ * A y + c) / ε) * (σ * U y / ε)) y :=
    fun y => ((((hA y).const_mul σ).add_const c).div_const ε).exp
  refine ⟨h1, ((h1 y).mul ((hU.const_mul σ).div_const ε)).congr_deriv ?_⟩
  ring

/-- 定理（中）：S = σ₁A(x) + σ₂B(f)（σ₁² = σ₂² = 1、A′ = U、B′ = V）について
    (1) S_x² − S_f² = U² − V²。(2) Ψ = e^{S/ε} は ε²(Ψ_xx − Ψ_ff) = (U² − V² + ε(σ₁U′ − σ₂V′))Ψ をみたす -/
theorem hj_exact {ε σ₁ σ₂ : ℝ} (hε : ε ≠ 0) (h1 : σ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 = 1) {A B U V : ℝ → ℝ}
    {x f u1 v1 : ℝ} (hA : ∀ y, HasDerivAt A (U y) y) (hB : ∀ y, HasDerivAt B (V y) y)
    (hU : HasDerivAt U u1 x) (hV : HasDerivAt V v1 f) :
    deriv (fun y => σ₁ * A y + σ₂ * B f) x ^ 2 - deriv (fun y => σ₁ * A x + σ₂ * B y) f ^ 2
      = U x ^ 2 - V f ^ 2 ∧
    ε ^ 2 * (deriv (deriv fun y => exp ((σ₁ * A y + σ₂ * B f) / ε)) x
        - deriv (deriv fun y => exp ((σ₁ * A x + σ₂ * B y) / ε)) f)
      = (U x ^ 2 - V f ^ 2 + ε * (σ₁ * u1 - σ₂ * v1)) * exp ((σ₁ * A x + σ₂ * B f) / ε) := by
  constructor
  · rw [(((hA x).const_mul σ₁).add_const (σ₂ * B f)).deriv, (((hB f).const_mul σ₂).const_add (σ₁ * A x)).deriv]
    linear_combination U x ^ 2 * h1 - V f ^ 2 * h2
  · obtain ⟨a1, a2⟩ := exp_jet (ε := ε) (σ := σ₁) (c := σ₂ * B f) hA hU
    obtain ⟨b1, b2⟩ := exp_jet (ε := ε) (σ := σ₂) (c := σ₁ * A x) hB hV
    have e : (fun y => exp ((σ₁ * A x + σ₂ * B y) / ε)) = fun y => exp ((σ₂ * B y + σ₁ * A x) / ε) := by
      funext y
      rw [add_comm]
    have f1 : (deriv fun y => exp ((σ₁ * A y + σ₂ * B f) / ε))
        = fun y => exp ((σ₁ * A y + σ₂ * B f) / ε) * (σ₁ * U y / ε) := funext fun y => (a1 y).deriv
    have f2 : (deriv fun y => exp ((σ₂ * B y + σ₁ * A x) / ε))
        = fun y => exp ((σ₂ * B y + σ₁ * A x) / ε) * (σ₂ * V y / ε) := funext fun y => (b1 y).deriv
    rw [e, f1, f2, a2.deriv, b2.deriv, add_comm (σ₂ * B f)]
    generalize exp ((σ₁ * A x + σ₂ * B f) / ε) = E
    have hi : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε
    simp only [div_eq_mul_inv]
    generalize ε⁻¹ = i at hi
    linear_combination (E * (ε * i + 1) * ((σ₁ * U x) ^ 2 - (σ₂ * V f) ^ 2)
      + E * ε * (σ₁ * u1 - σ₂ * v1)) * hi + E * U x ^ 2 * h1 - E * V f ^ 2 * h2

/-! ### 4. この理論の場合：U = x、V = 1 − f² -/

/-- V(f) = 1 − f²（定義） -/
def Vm (f : ℝ) : ℝ := 1 - f ^ 2

/-- 計算（軽）：V′ = −2f -/
theorem Vm_deriv (f : ℝ) : HasDerivAt Vm (-(2 * f)) f := by
  refine (((hasDerivAt_id' f).pow 2).const_sub 1).congr_deriv ?_
  push_cast
  ring

/-- B(f) = f − f³/3（定義） -/
noncomputable def Bm (f : ℝ) : ℝ := f - f ^ 3 / 3

/-- 計算（軽）：B′ = 1 − f² -/
theorem Bm_deriv (f : ℝ) : HasDerivAt Bm (Vm f) f := by
  refine ((hasDerivAt_id' f).sub (((hasDerivAt_id' f).pow 3).div_const 3)).congr_deriv ?_
  unfold Vm
  push_cast
  ring

/-- 計算（軽）：(x²/2)′ = x -/
theorem half_sq_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  refine (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv ?_
  push_cast
  ring

/-- 定理（重）：時刻 η の 1 点で、一様等方な EYM（4 次元の全成分、`UniformEYM`）⇔ 二つの複素数の回転と長さの一致。
    z = Ω′ + iΩ、ζ = f′ + i(1 − f²) として z′ = iz、ζ′ = −2ifζ、|z|² = ℓ²|ζ|²。
    仮定：Ω, f は C² 級、Ω(η) ≠ 0 -/
theorem uniform_iff_rotation (l : ℝ) {Om f : ℝ → ℝ} (hOm : ContDiff ℝ 2 Om) (hf : ContDiff ℝ 2 f) {η : ℝ}
    (hO : Om η ≠ 0) :
    CFT.UniformEYM.UniformEYM l Om f η ↔
      HasDerivAt (fun s => cz (Om s) (deriv Om s)) (Complex.I * cz (Om η) (deriv Om η)) η ∧
      HasDerivAt (fun s => cz (Vm (f s)) (deriv f s))
        (Complex.I * ((-(2 * f η) : ℝ) : ℂ) * cz (Vm (f η)) (deriv f η)) η ∧
      Complex.normSq (cz (Om η) (deriv Om η)) = l ^ 2 * Complex.normSq (cz (Vm (f η)) (deriv f η)) := by
  have d1 : ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g → HasDerivAt g (deriv g η) η ∧
      HasDerivAt (deriv g) (deriv (deriv g) η) η := by
    intro g hg
    have h1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ (1 + 1) g by rw [one_add_one_eq_two]; exact hg)).2.2
    exact ⟨(hg.differentiable (by norm_num) η).hasDerivAt, (h1.differentiable le_rfl η).hasDerivAt⟩
  obtain ⟨a1, a2⟩ := d1 hOm
  obtain ⟨b1, b2⟩ := d1 hf
  have r1 := rot_iff (U := fun y => y) (x := Om) (v := deriv Om) (hasDerivAt_id' (Om η)) a1
  have r2 := rot_iff (U := Vm) (x := f) (v := deriv f) (Vm_deriv (f η)) b1
  have s1 : HasDerivAt (deriv Om) (-(Om η * 1)) η ↔ deriv (deriv Om) η = -Om η :=
    ⟨fun h => by rw [h.deriv, mul_one], fun h => a2.congr_deriv (by rw [h, mul_one])⟩
  have s2 : HasDerivAt (deriv f) (-(Vm (f η) * -(2 * f η))) η ↔
      deriv (deriv f) η = 2 * f η * (1 - f η ^ 2) :=
    ⟨fun h => by rw [h.deriv]; unfold Vm; ring, fun h => b2.congr_deriv (by rw [h]; unfold Vm; ring)⟩
  have e1 : Complex.I * ((1 : ℝ) : ℂ) * cz (Om η) (deriv Om η) = Complex.I * cz (Om η) (deriv Om η) := by
    rw [Complex.ofReal_one, mul_one]
  rw [CFT.UniformEYM.uniform_eym_iff l hOm hf hO, ← r2, s2, ← e1, ← r1, s1, cz_normSq, cz_normSq]
  unfold Vm
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- 定理（中）：位相の差の速さと、量子の順序の余りは、同じ U′ − V′ = 1 + 2f。
    (1) 二つの回転から (z conj ζ)′ = i(1 + 2f) z conj ζ。
    (2) 一次の組 ε(∂_x + ∂_f)Ψ = (x + 1 − f²)Φ、ε(∂_x − ∂_f)Φ = (x − 1 + f²)Ψ から
        ε²(Ψ_xx − Ψ_ff) = (x² − (1 − f²)²)Ψ + ε(1 + 2f)Φ -/
theorem one_add_two_f :
    (∀ {z ζ : ℝ → ℂ} {f t : ℝ}, HasDerivAt z (Complex.I * z t) t →
      HasDerivAt ζ (Complex.I * ((-(2 * f) : ℝ) : ℂ) * ζ t) t →
      HasDerivAt (fun s => z s * (starRingEnd ℂ) (ζ s))
        (Complex.I * ((1 + 2 * f : ℝ) : ℂ) * (z t * (starRingEnd ℂ) (ζ t))) t) ∧
    (∀ (ε : ℝ) {Ψ Ψx Ψf Φ : ℝ → ℝ → ℂ} {x f : ℝ} {Pxx Pff m Φx Φf : ℂ},
      (∀ x f, (ε : ℂ) * (Ψx x f + Ψf x f) = ((x + Vm f : ℝ) : ℂ) * Φ x f) →
      (ε : ℂ) * (Φx - Φf) = ((x - Vm f : ℝ) : ℂ) * Ψ x f →
      HasDerivAt (fun y => Ψx y f) Pxx x → HasDerivAt (fun y => Ψf y f) m x →
      HasDerivAt (fun y => Ψx x y) m f → HasDerivAt (fun y => Ψf x y) Pff f →
      HasDerivAt (fun y => Φ y f) Φx x → HasDerivAt (fun y => Φ x y) Φf f →
      (ε : ℂ) ^ 2 * (Pxx - Pff)
        = ((x ^ 2 - (1 - f ^ 2) ^ 2 : ℝ) : ℂ) * Ψ x f + ε * ((1 + 2 * f : ℝ) : ℂ) * Φ x f) := by
  constructor
  · intro z ζ f t hz hζ
    have hz' : HasDerivAt z (Complex.I * ((1 : ℝ) : ℂ) * z t) t :=
      hz.congr_deriv (by rw [Complex.ofReal_one, mul_one])
    refine (phase_diff hz' hζ).congr_deriv ?_
    push_cast
    ring
  · intro ε Ψ Ψx Ψf Φ x f Pxx Pff m Φx Φf h1 h2 hxx hfx hxf hff hΦx hΦf
    have h := factor_pair ε (U := fun y => y) (V := Vm) (Ψ := Ψ) (hasDerivAt_id' x) (Vm_deriv f) h1 h2
      hxx hfx hxf hff hΦx hΦf
    rw [h]
    unfold Vm
    push_cast
    ring

/-- 定理（中）：S = σ₁x²/2 + σ₂(f − f³/3) は S_x² − S_f² = x² − (1 − f²)² の厳密解。
    e^{S/ε} は量子の方程式の解ではなく、ε(σ₁ + 2σ₂f)e^{S/ε} が余る -/
theorem hj_uniform {ε σ₁ σ₂ : ℝ} (hε : ε ≠ 0) (h1 : σ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 = 1) (x f : ℝ) :
    deriv (fun y => σ₁ * (y ^ 2 / 2) + σ₂ * Bm f) x ^ 2 - deriv (fun y => σ₁ * (x ^ 2 / 2) + σ₂ * Bm y) f ^ 2
      = x ^ 2 - (1 - f ^ 2) ^ 2 ∧
    ε ^ 2 * (deriv (deriv fun y => exp ((σ₁ * (y ^ 2 / 2) + σ₂ * Bm f) / ε)) x
        - deriv (deriv fun y => exp ((σ₁ * (x ^ 2 / 2) + σ₂ * Bm y) / ε)) f)
      = (x ^ 2 - (1 - f ^ 2) ^ 2 + ε * (σ₁ + 2 * σ₂ * f)) * exp ((σ₁ * (x ^ 2 / 2) + σ₂ * Bm f) / ε) := by
  obtain ⟨a, b⟩ := hj_exact hε h1 h2 (A := fun y => y ^ 2 / 2) (B := Bm) (U := fun y => y) (V := Vm)
    half_sq_deriv Bm_deriv (hasDerivAt_id' x) (Vm_deriv f)
  refine ⟨a, b.trans ?_⟩
  unfold Vm
  ring

/-- 定理（中）：虚時間の自己双対の方程式 f′ = 1 − f² の解 tanh は f = −1 と 1 をつなぐ（実時間の運動方程式の解ではない）。
    両端での B の差 4/3 を ε = ħg²/(6π²) で割ると 8π²/(ħg²)。仮定：ħ ≠ 0、g ≠ 0 -/
theorem instanton_from_factor {h g : ℝ} (hh : h ≠ 0) (hg : g ≠ 0) :
    (∀ τ, HasDerivAt CFT.VISech.th (Vm (CFT.VISech.th τ)) τ) ∧
    Tendsto CFT.VISech.th atBot (𝓝 (-1)) ∧ Tendsto CFT.VISech.th atTop (𝓝 1) ∧
    Tendsto (fun τ => (Bm (CFT.VISech.th τ) - Bm (CFT.VISech.th (-τ))) / (h * g ^ 2 / (6 * π ^ 2))) atTop
      (𝓝 (8 * π ^ 2 / (h * g ^ 2))) := by
  refine ⟨fun τ => (CFT.VISech.hasDerivAt_th τ).congr_deriv ?_, CFT.VISech.th_bot, CFT.VISech.th_top, ?_⟩
  · unfold Vm
    rw [CFT.VISech.th_sq]
    ring
  · have h1 : Tendsto (fun τ => Bm (CFT.VISech.th τ)) atTop (𝓝 (1 - 1 ^ 3 / 3)) := CFT.VISech.F_top
    have h2 : Tendsto (fun τ => Bm (CFT.VISech.th (-τ))) atTop (𝓝 (-1 - (-1) ^ 3 / 3)) :=
      CFT.VISech.F_bot.comp tendsto_neg_atTop_atBot
    have h3 := (h1.sub h2).div_const (h * g ^ 2 / (6 * π ^ 2))
    have e : ((1 - 1 ^ 3 / 3 : ℝ) - (-1 - (-1) ^ 3 / 3)) / (h * g ^ 2 / (6 * π ^ 2))
        = 8 * π ^ 2 / (h * g ^ 2) := by
      have hp := pi_ne_zero
      field_simp
      ring
    rwa [e] at h3

/-- 例（軽）：帽子 Ω = ℓcos η、f = 0 では z = iℓe^{iη}、ζ = i。長さは |z| = ℓ|ζ| -/
theorem cap_rotation (l η : ℝ) :
    cz (l * cos η) (-(l * sin η)) = Complex.I * l * Complex.exp (Complex.I * η) ∧ cz (Vm 0) 0 = Complex.I ∧
    Complex.normSq (cz (l * cos η) (-(l * sin η))) = l ^ 2 * Complex.normSq (cz (Vm 0) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm Complex.I (η : ℂ), Complex.exp_mul_I]
    unfold cz
    push_cast
    linear_combination (-(l * Complex.sin η)) * Complex.I_sq
  · unfold cz Vm
    simp
  · rw [cz_normSq, cz_normSq]
    unfold Vm
    linear_combination l ^ 2 * sin_sq_add_cos_sq η

end CFT.UniformFactor
