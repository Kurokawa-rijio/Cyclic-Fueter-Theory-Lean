/-
  鍵 K2（X.12）の見出し：ダンベル（W = r′）の一重項のゼロモードをすべて求める。

  `TwistDiracReduction` により、静的なゼロエネルギーの方程式は f′ + ((r′ − W)/r) f = −img、g′ + ((r′ − W)/r) g = imf。
  W = r′ なら f′ = −img、g′ = imf。u = f − ig、v = f + ig とおくと u′ = mu、v′ = −mv なので、M′ = m として
    f = a e^{M} + b e^{−M}、 g = i(a e^{M} − b e^{−M})（`twist_system_iff`）
  がすべての解（a, b ∈ ℂ）。a の解は g = if、b の解は g = −if で、二つの向きに一つずつ（差は 0）。
  m ≥ 0 なら |e^{−M}| は左の帽子の側、|e^{M}| は右の帽子の側に局在し、首で m ≥ m₀ なら |f|² は首の長さ x について
  e^{−2m₀x} 以下に落ちる（`twist_localization`。帽子の側の評価は `twist_cap_localization`）。
  Callias の指数定理は使っていない。ここで数えたのは fε・gε の形（スピン ⊗ アイソスピンの一重項）だけ。
-/
import CFT.Quantum.TwistDiracReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace CFT.TwistDirac -- 一重項のゼロモードの全体

open Set CFT.FrameDirac CFT.BridgeTwist

/-- 補題（中）：区間の上で微分が 0 の複素数値の関数は定数 -/
theorem const_on_Ioo {h : ℝ → ℂ} {a b : ℝ} (hh : ∀ t ∈ Ioo a b, HasDerivAt h 0 t) {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t ∈ Ioo a b) : h s = h t := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := h)
    (fun x hx => (hh x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hs ht
  rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hh x hx).hasFDerivAt.fderiv]
  ext
  simp

/-- 定理（重）：f′ = −img、g′ = imf（a < ρ < b）の解は f = a e^{M} + b e^{−M}、g = i(a e^{M} − b e^{−M}) に限る。
    仮定：区間の各点で M′ = m -/
theorem twist_system_iff {α β : ℝ} {M m : ℝ → ℝ} (hM : ∀ t ∈ Ioo α β, HasDerivAt M (m t) t) (f g : ℝ → ℂ) :
    (∀ t ∈ Ioo α β, HasDerivAt f (-(Complex.I * ((m t : ℝ) : ℂ) * g t)) t ∧
        HasDerivAt g (Complex.I * ((m t : ℝ) : ℂ) * f t) t) ↔
      ∃ a b : ℂ, ∀ t ∈ Ioo α β, f t = a * ((Real.exp (M t) : ℝ) : ℂ) + b * ((Real.exp (-M t) : ℝ) : ℂ) ∧
        g t = Complex.I * (a * ((Real.exp (M t) : ℝ) : ℂ) - b * ((Real.exp (-M t) : ℝ) : ℂ)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have ep : ∀ t ∈ Ioo α β, HasDerivAt (fun s => ((Real.exp (M s) : ℝ) : ℂ)) (((Real.exp (M t) * m t : ℝ)) : ℂ) t :=
    fun t ht => ((hM t ht).exp).ofReal_comp
  have en : ∀ t ∈ Ioo α β, HasDerivAt (fun s => ((Real.exp (-M s) : ℝ) : ℂ)) (((Real.exp (-M t) * -m t : ℝ)) : ℂ) t :=
    fun t ht => ((hM t ht).neg.exp).ofReal_comp
  have pe : ∀ t, ((Real.exp (M t) : ℝ) : ℂ) * ((Real.exp (-M t) : ℝ) : ℂ) = 1 := fun t => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  constructor
  · intro h
    by_cases hne : (Ioo α β).Nonempty
    · obtain ⟨t0, h0⟩ := hne
      have c1 : ∀ t ∈ Ioo α β, HasDerivAt (fun s => (f s - Complex.I * g s) * ((Real.exp (-M s) : ℝ) : ℂ)) 0 t := by
        intro t ht
        refine (((h t ht).1.sub ((h t ht).2.const_mul Complex.I)).mul (en t ht)).congr_deriv ?_
        push_cast
        linear_combination (-(((m t : ℝ) : ℂ) * f t * Complex.exp (-((M t : ℝ) : ℂ)))) * hI
      have c2 : ∀ t ∈ Ioo α β, HasDerivAt (fun s => (f s + Complex.I * g s) * ((Real.exp (M s) : ℝ) : ℂ)) 0 t := by
        intro t ht
        refine (((h t ht).1.add ((h t ht).2.const_mul Complex.I)).mul (ep t ht)).congr_deriv ?_
        push_cast
        linear_combination (((m t : ℝ) : ℂ) * f t * Complex.exp ((M t : ℝ) : ℂ)) * hI
      refine ⟨(f t0 - Complex.I * g t0) * ((Real.exp (-M t0) : ℝ) : ℂ) / 2,
        (f t0 + Complex.I * g t0) * ((Real.exp (M t0) : ℝ) : ℂ) / 2, fun t ht => ?_⟩
      have k1 : (f t - Complex.I * g t) * ((Real.exp (-M t) : ℝ) : ℂ)
          = (f t0 - Complex.I * g t0) * ((Real.exp (-M t0) : ℝ) : ℂ) := const_on_Ioo c1 ht h0
      have k2 : (f t + Complex.I * g t) * ((Real.exp (M t) : ℝ) : ℂ)
          = (f t0 + Complex.I * g t0) * ((Real.exp (M t0) : ℝ) : ℂ) := const_on_Ioo c2 ht h0
      have p := pe t
      rw [← k1, ← k2]
      generalize ((Real.exp (M t) : ℝ) : ℂ) = X at p ⊢
      generalize ((Real.exp (-M t) : ℝ) : ℂ) = Y at p ⊢
      constructor
      · linear_combination (-(f t)) * p
      · linear_combination (-(g t)) * p + (g t * X * Y) * hI
    · exact ⟨0, 0, fun t ht => absurd ⟨t, ht⟩ hne⟩
  · rintro ⟨a, b, h⟩ t ht
    have nb : ∀ᶠ s in nhds t, s ∈ Ioo α β := isOpen_Ioo.mem_nhds ht
    have d1 := ((ep t ht).const_mul a).add ((en t ht).const_mul b)
    have d2 := (((ep t ht).const_mul a).sub ((en t ht).const_mul b)).const_mul Complex.I
    constructor
    · refine (d1.congr_of_eventuallyEq (nb.mono fun s hs => (h s hs).1)).congr_deriv ?_
      rw [(h t ht).2]
      push_cast
      linear_combination (((m t : ℝ) : ℂ) * (a * Complex.exp ((M t : ℝ) : ℂ) - b * Complex.exp (-((M t : ℝ) : ℂ)))) * hI
    · refine (d2.congr_of_eventuallyEq (nb.mono fun s hs => (h s hs).2)).congr_deriv ?_
      rw [(h t ht).1]
      push_cast
      ring1

/-- 定理（中）：首 [x₁, x₂] で m ≥ m₀ なら、e^{−M} の二乗は x₁ から x₂ へ、e^{M} の二乗は x₂ から x₁ へ
    e^{−2m₀(x₂ − x₁)} 倍以下になる。仮定：[x₁, x₂] の各点で M′ = m -/
theorem twist_localization {M m : ℝ → ℝ} {x1 x2 m0 : ℝ} (h12 : x1 ≤ x2) (hM : ∀ t ∈ Icc x1 x2, HasDerivAt M (m t) t)
    (hm : ∀ t ∈ Icc x1 x2, m0 ≤ m t) :
    Real.exp (-M x2) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (-M x1) ^ 2 ∧
    Real.exp (M x1) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (M x2) ^ 2 := by
  have mono : MonotoneOn (fun t => M t - m0 * t) (Icc x1 x2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x1 x2)
      (fun t ht => ((hM t ht).sub ((hasDerivAt_id' t).const_mul m0)).continuousAt.continuousWithinAt)
      (fun t ht => ((hM t (interior_subset ht)).sub ((hasDerivAt_id' t).const_mul m0)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have e : deriv (fun t => M t - m0 * t) t = m t - m0 * 1 :=
      ((hM t (interior_subset ht)).sub ((hasDerivAt_id' t).const_mul m0)).deriv
    rw [e]
    linarith [hm t (interior_subset ht)]
  have k : M x1 - m0 * x1 ≤ M x2 - m0 * x2 := mono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  constructor
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith

/-- 例（中）：丸い S³（r = sin ρ、W = cos ρ = r′）では、共形座標は ρ = P(s) = 2 arctan s。
    `twist_dirac_singlet` の仮定をみたす（空虚でない） -/
theorem round_slice_example {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => 2 * Real.arctan t) (Real.sin (2 * Real.arctan s) / s) s ∧
    Real.sin (2 * Real.arctan s) ≠ 0 ∧
    HasDerivAt Real.sin (Real.cos (2 * Real.arctan s)) (2 * Real.arctan s) := by
  have hc : 0 < Real.cos (Real.arctan s) := Real.cos_arctan_pos s
  have hsq : Real.cos (Real.arctan s) ^ 2 = 1 / (1 + s ^ 2) := Real.cos_sq_arctan s
  have hsin : Real.sin (Real.arctan s) = s * Real.cos (Real.arctan s) := by
    have h := Real.tan_eq_sin_div_cos (Real.arctan s)
    rw [Real.tan_arctan, eq_div_iff hc.ne'] at h
    exact h.symm
  have e : Real.sin (2 * Real.arctan s) = 2 * s * (1 / (1 + s ^ 2)) := by
    rw [Real.sin_two_mul, hsin, ← hsq]
    ring1
  refine ⟨((Real.hasDerivAt_arctan s).const_mul 2).congr_deriv ?_, ?_, Real.hasDerivAt_sin _⟩
  · rw [e]
    have h0 := hs.ne'
    field_simp
    ring1
  · rw [e]
    positivity

/-- X.12 の見出し（組立て・重）。断面 dρ² + r²dΩ²（α < ρ < β）、W = r′、Higgs Φ = m(ρ) x̂·τ とする。
    P は共形座標（ρ = P(|x|)、dP/ds = r/s）。
    (1) 縮約：D_A(fε) = [f′ + ((r′ − W)/r) f](x̂·σ)ε。スピン接続の分 (r′ − 1)/r とゲージ場の分 (1 − W)/r の和。
    (2) W = r′ なら係数は 0 で、静的なゼロエネルギーの方程式 H(fε, gε) = 0 は f′ = −img、g′ = imf。
    (3) その解の全体は f = a e^{M} + b e^{−M}、g = i(a e^{M} − b e^{−M})（M′ = m、a, b ∈ ℂ）。g = ±if が一つずつ。
    (4) 首 [x₁, x₂] で m ≥ m₀ なら、二つの解は互いに反対の端の側に e^{−2m₀(x₂−x₁)} の割合で局在する。
    (5) 極 2（W = −1）では、スピン枠とゲージの遷移が一重項の上で打ち消し合う -/
theorem x12_headline :
    (∀ (r P W : ℝ → ℝ) (f : ℝ → ℂ) (x : Fin 3 → ℝ) (r1 : ℝ) (f1 : ℂ), 0 < nr x → r (P (nr x)) ≠ 0 →
      HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r r1 (P (nr x)) → HasDerivAt f f1 (P (nr x)) →
        DA r P W (fun y => f (P (nr y)) • e2) x
          = (f1 + (((r1 - W (P (nr x))) / r (P (nr x)) : ℝ) : ℂ) * f (P (nr x))) • xe x) ∧
    (∀ (r P W m : ℝ → ℝ) (f g : ℝ → ℂ) (x : Fin 3 → ℝ) (f1 g1 : ℂ), 0 < nr x → r (P (nr x)) ≠ 0 →
      HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r (W (P (nr x))) (P (nr x)) →
      HasDerivAt f f1 (P (nr x)) → HasDerivAt g g1 (P (nr x)) →
        (Hop r P W m (fun y => f (P (nr y)) • e2) (fun y => g (P (nr y)) • e2) x = 0 ↔
          f1 = -(Complex.I * ((m (P (nr x)) : ℝ) : ℂ) * g (P (nr x))) ∧
            g1 = Complex.I * ((m (P (nr x)) : ℝ) : ℂ) * f (P (nr x)))) ∧
    (∀ (α β : ℝ) (M m : ℝ → ℝ), (∀ t ∈ Ioo α β, HasDerivAt M (m t) t) → ∀ f g : ℝ → ℂ,
      ((∀ t ∈ Ioo α β, HasDerivAt f (-(Complex.I * ((m t : ℝ) : ℂ) * g t)) t ∧
          HasDerivAt g (Complex.I * ((m t : ℝ) : ℂ) * f t) t) ↔
        ∃ a b : ℂ, ∀ t ∈ Ioo α β, f t = a * ((Real.exp (M t) : ℝ) : ℂ) + b * ((Real.exp (-M t) : ℝ) : ℂ) ∧
          g t = Complex.I * (a * ((Real.exp (M t) : ℝ) : ℂ) - b * ((Real.exp (-M t) : ℝ) : ℂ)))) ∧
    (∀ (M m : ℝ → ℝ) (x1 x2 m0 : ℝ), x1 ≤ x2 → (∀ t ∈ Icc x1 x2, HasDerivAt M (m t) t) →
      (∀ t ∈ Icc x1 x2, m0 ≤ m t) →
        Real.exp (-M x2) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (-M x1) ^ 2 ∧
        Real.exp (M x1) ^ 2 ≤ Real.exp (-2 * m0 * (x2 - x1)) * Real.exp (M x2) ^ 2) ∧
    ∀ x0 x1 x2 : ℝ, x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 →
      xs x0 x1 x2 * eps * (Complex.I • xs x0 x1 x2).transpose = -Complex.I • eps := by
  refine ⟨fun r P W f x r1 f1 hs hr0 hP hr hf => twist_dirac_singlet hs hr0 hP hr hf,
    fun r P W m f g x f1 g1 hs hr0 hP hr hf hg => ?_, fun α β M m hM f g => twist_system_iff hM f g,
    fun M m x1 x2 m0 h12 hM hm => twist_localization h12 hM hm, fun x0 x1 x2 h => pole_singlet x0 x1 x2 h⟩
  have k := yukawa_zero_iff (W := W) (m := m) hs hr0 hP hr hf hg
  rw [sub_self, zero_div, Complex.ofReal_zero, zero_mul, zero_mul, add_zero, add_zero] at k
  exact k

end CFT.TwistDirac
