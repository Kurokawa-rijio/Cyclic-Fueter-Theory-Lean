/-
  QG7c 橋の幾何・第2段 (b-3c) (2026-11-22): qg7bLap(U_β) = 0 への組立て

  命題帳 QG7c-2b-3c: 無限和 U_β の閉形式 S(β, ρ, z) = (π/β)·h(2πρ/β, 2πz/β)/ρ
  に対して、4 次元関数 U_β(x) = (ℓ/2)(1 + S(β, ρ(x), x₃))
  (ρ(x)² = x₀²+x₁²+x₂²) の多変数ラプラシアン qg7bLap が 0 になることを示す。
  鍵は 3 次元動径の補題: f(ρ(x)) の横断方向の 2 階微分は
    ∂²ᵢ f(ρ(x)) = f''(ρ)·(xᵢ/ρ)² + f'(ρ)·(ρ²-xᵢ²)/ρ³
  で、3 方向の和は Σᵢ (xᵢ/ρ)² = 1 と Σᵢ (ρ²-xᵢ²)/ρ³ = 2/ρ から
  f''(ρ) + (2/ρ)f'(ρ) になる。z 方向は ∂²₃ = f_zz なので、合計は
  (ℓ/2)·(S''_ρ + (2/ρ)S'_ρ + S''_z) = 0 (動径作用素 qg7c_radial_operator_eq_zero)。
  動径切片は一般の f に対する合成の 2 階微分の補題として証明する。
  分母 cosh a - cos b は ρ > 0・β > 0 なら自動的に > 0
  (cosh a > 1 ≥ cos b) なので、S の微分は ρ' > 0 の全体で使える。
  sympy で照合済み: 合成の 2 階微分、3 方向の和の恒等式、
  数値ラプラシアン (有限差分、誤差 1e-7 の範囲で 0)。
  定理 22 件、定義 1 件。
-/
import CFT.Quantum.QG7cRadialOperator
import CFT.Quantum.QG7cMultivarBR
import CFT.Quantum.QG7cScalarFlat
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7c

open CFT.QG7b

/-- 分母 cosh a - cos b は a > 0 なら自動的に正 (cosh a > 1 ≥ cos b)。 -/
theorem qg7c_cosh_sub_cos_pos {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    0 < Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) := by
  have ha : (0 : ℝ) < 2 * Real.pi * ρ / β := by positivity
  have hcosh : (1 : ℝ) < Real.cosh (2 * Real.pi * ρ / β) :=
    Real.one_lt_cosh.mpr (ne_of_gt ha)
  have hcos : Real.cos (2 * Real.pi * z / β) ≤ 1 := Real.cos_le_one _
  linarith

/-- 平方根切片の 1 階微分: g(t) = √((d+t)²+q) について
    g'(t) = (d+t)/g(t) (分母 ≠ 0 のとき)。 -/
theorem qg7c_sqrt_slice_hasDerivAt {d q : ℝ} {t : ℝ} (ht : 0 < (d + t) ^ 2 + q) :
    HasDerivAt (fun t => Real.sqrt ((d + t) ^ 2 + q))
      ((d + t) / Real.sqrt ((d + t) ^ 2 + q)) t := by
  have h1 : HasDerivAt (fun t => (d + t) ^ 2 + q) (2 * (d + t)) t := by
    have h2 := ((hasDerivAt_id t).const_add d).pow 2
    simpa using h2.add_const q
  have h2 := (Real.hasDerivAt_sqrt ht.ne').comp t h1
  have hsqrt : Real.sqrt ((d + t) ^ 2 + q) ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  convert h2 using 1
  field_simp
  ring

/-- 平方根切片の微分は、0 の近傍で 1 階微分の表示と一致する。 -/
theorem qg7c_sqrt_slice_deriv_eventuallyEq {d q : ℝ} (h : 0 < d ^ 2 + q) :
    deriv (fun t => Real.sqrt ((d + t) ^ 2 + q))
      =ᶠ[𝓝 0] fun t => (d + t) / Real.sqrt ((d + t) ^ 2 + q) := by
  have hcont : ContinuousAt (fun t => (d + t) ^ 2 + q) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 0, 0 < (d + t) ^ 2 + q :=
    hcont.eventually (by simpa using Ioi_mem_nhds h)
  exact hne.mono fun t ht => (qg7c_sqrt_slice_hasDerivAt ht).deriv

/-- 平方根切片の 1 階微分の、0 での微分 (2 階微分の値):
    g'(t) = (d+t)/g(t) について g''(0) = q/(d²+q)^(3/2)。 -/
theorem qg7c_sqrt_slice_deriv_hasDerivAt {d q : ℝ} (h : 0 < d ^ 2 + q) :
    HasDerivAt (fun t => (d + t) / Real.sqrt ((d + t) ^ 2 + q))
      (q / (Real.sqrt (d ^ 2 + q)) ^ 3) 0 := by
  have h0 : (0 : ℝ) < (d + 0) ^ 2 + q := by simpa using h
  have hsqrt0 : Real.sqrt ((d + 0) ^ 2 + q) ≠ 0 := Real.sqrt_ne_zero'.mpr h0
  have hnum : HasDerivAt (fun t => d + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add d
  have hden : HasDerivAt (fun t => Real.sqrt ((d + t) ^ 2 + q))
      (d / Real.sqrt (d ^ 2 + q)) 0 := by
    have h2 := qg7c_sqrt_slice_hasDerivAt (d := d) (q := q) (t := 0) h0
    simpa using h2
  have hdiv := hnum.div hden hsqrt0
  have hsqrt : Real.sqrt (d ^ 2 + q) ≠ 0 := Real.sqrt_ne_zero'.mpr h
  have hS : (0 : ℝ) ≤ d ^ 2 + q := le_of_lt h
  have hsq : (Real.sqrt (d ^ 2 + q)) ^ 2 = d ^ 2 + q := Real.sq_sqrt hS
  have hnumid : 1 * Real.sqrt (d ^ 2 + q) - d * (d / Real.sqrt (d ^ 2 + q))
      = q / Real.sqrt (d ^ 2 + q) := by
    rw [eq_div_iff hsqrt, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hsqrt, ← pow_two, hsq]
    ring
  have hval : (1 * Real.sqrt (d ^ 2 + q) - d * (d / Real.sqrt (d ^ 2 + q)))
        / (Real.sqrt (d ^ 2 + q)) ^ 2
      = q / (Real.sqrt (d ^ 2 + q)) ^ 3 := by
    rw [hnumid, div_div, ← pow_succ']
  simp only [add_zero] at hdiv
  rw [hval] at hdiv
  exact hdiv

/-- 動径切片の合成の 2 階微分: g(t) = √((d+t)²+q)、d²+q = ρ² > 0 で、
    f が ρ の近傍で微分可能、deriv f が ρ で微分可能なら
    (f∘g)''(0) = f''(ρ)·(d/ρ)² + f'(ρ)·(q/ρ³)。
    f2 は deriv f の ρ での微分値 (deriv (deriv f) ρ と同一視して使う)。 -/
theorem qg7c_comp_sqrt_slice_iteratedDeriv_two {f : ℝ → ℝ} {ρ d q : ℝ}
    (hρ : 0 < ρ) (hq : d ^ 2 + q = ρ ^ 2)
    (hf : ∀ t, 0 < t → HasDerivAt f (deriv f t) t)
    {f2 : ℝ} (hf2 : HasDerivAt (deriv f) f2 ρ) :
    iteratedDeriv 2 (fun t => f (Real.sqrt ((d + t) ^ 2 + q))) 0
      = f2 * (d / ρ) ^ 2 + deriv f ρ * (q / ρ ^ 3) := by
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hg0 : Real.sqrt ((d + 0) ^ 2 + q) = ρ := by
    simp only [add_zero]
    rw [hq, Real.sqrt_sq hρ.le]
  have hcont : Continuous (fun t => Real.sqrt ((d + t) ^ 2 + q)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hpos : ∀ᶠ t in 𝓝 0, 0 < Real.sqrt ((d + t) ^ 2 + q) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (Real.sqrt ((d + 0) ^ 2 + q)) := by
      rw [hg0]
      exact Ioi_mem_nhds hρ
    exact (hcont.continuousAt (x := 0)).eventually hmem
  have hne : ∀ᶠ t in 𝓝 0, 0 < (d + t) ^ 2 + q := by
    have hcont2 : ContinuousAt (fun t => (d + t) ^ 2 + q) 0 := by fun_prop
    exact hcont2.eventually
      (by simp only [add_zero]; rw [hq]; exact Ioi_mem_nhds (pow_pos hρ 2))
  have hderiv : deriv (fun t => f (Real.sqrt ((d + t) ^ 2 + q)))
      =ᶠ[𝓝 0] fun t => deriv f (Real.sqrt ((d + t) ^ 2 + q))
        * ((d + t) / Real.sqrt ((d + t) ^ 2 + q)) := by
    filter_upwards [hpos, hne] with t hgt ht
    exact ((hf _ hgt).comp t (qg7c_sqrt_slice_hasDerivAt ht)).deriv
  have hval : (d + 0) / Real.sqrt ((d + 0) ^ 2 + q) = d / ρ := by
    simp only [add_zero]
    rw [hq, Real.sqrt_sq hρ.le]
  have hA : HasDerivAt (fun t => deriv f (Real.sqrt ((d + t) ^ 2 + q)))
      (f2 * (d / ρ)) 0 := by
    have hf2' : HasDerivAt (deriv f) f2 (Real.sqrt ((d + 0) ^ 2 + q)) := by
      rw [hg0]
      exact hf2
    have h := hf2'.comp 0 (qg7c_sqrt_slice_hasDerivAt (d := d) (q := q) (t := 0)
      (by simp only [add_zero]; rw [hq]; exact pow_pos hρ 2))
    rw [hval] at h
    exact h
  have hB : HasDerivAt (fun t => (d + t) / Real.sqrt ((d + t) ^ 2 + q))
      (q / ρ ^ 3) 0 := by
    have h := qg7c_sqrt_slice_deriv_hasDerivAt (d := d) (q := q)
      (by rw [hq]; exact pow_pos hρ 2)
    rw [hq, Real.sqrt_sq hρ.le] at h
    exact h
  have hmul := hA.mul hB
  have hval0 : deriv f (Real.sqrt ((d + 0) ^ 2 + q)) = deriv f ρ := by
    simp only [add_zero]
    rw [hq, Real.sqrt_sq hρ.le]
  rw [hval, hval0] at hmul
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, Filter.EventuallyEq.deriv_eq hderiv]
  exact hmul.deriv.trans (by ring)

/-- S の ρ 方向の微分は、微分値そのものを値にもつ HasDerivAt (ρ' > 0)。 -/
theorem qg7c_s_hasDerivAt_rho_self {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ' => qg7cS β ρ' z) (deriv (fun ρ' => qg7cS β ρ' z) ρ) ρ := by
  have hD := (qg7c_cosh_sub_cos_pos (β := β) (ρ := ρ) (z := z) hβ hρ).ne'
  have h := qg7c_s_hasDerivAt_rho (ne_of_gt hβ) (ne_of_gt hρ) hD
  rw [h.deriv]
  exact h

/-- S の ρ 方向の微分は ρ で微分可能で、微分値は deriv (deriv S) ρ。 -/
theorem qg7c_s_deriv_hasDerivAt_rho {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    HasDerivAt (deriv (fun ρ' => qg7cS β ρ' z))
      (deriv (deriv (fun ρ' => qg7cS β ρ' z)) ρ) ρ := by
  have hD := (qg7c_cosh_sub_cos_pos (β := β) (ρ := ρ) (z := z) hβ hρ).ne'
  have hev := qg7c_s_deriv_rho_eventuallyEq (ne_of_gt hβ) (ne_of_gt hρ) hD
  have h2 := qg7c_s_deriv2_rho_hasDerivAt (ne_of_gt hβ) (ne_of_gt hρ) hD
  have hder := hev.deriv_eq
  rw [hder, h2.deriv]
  exact hev.hasDerivAt_iff.mpr h2

/-- S の z 方向の微分は、微分値そのものを値にもつ HasDerivAt (ρ > 0)。 -/
theorem qg7c_s_hasDerivAt_z_self {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    HasDerivAt (fun z' => qg7cS β ρ z') (deriv (fun z' => qg7cS β ρ z') z) z := by
  have hD := (qg7c_cosh_sub_cos_pos (β := β) (ρ := ρ) (z := z) hβ hρ).ne'
  have h := qg7c_s_hasDerivAt_z (ne_of_gt hβ) (ne_of_gt hρ) hD
  rw [h.deriv]
  exact h

/-- S の z 方向の微分は z で微分可能で、微分値は deriv (deriv S) z。 -/
theorem qg7c_s_deriv_hasDerivAt_z {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) :
    HasDerivAt (deriv (fun z' => qg7cS β ρ z'))
      (deriv (deriv (fun z' => qg7cS β ρ z')) z) z := by
  have hD := (qg7c_cosh_sub_cos_pos (β := β) (ρ := ρ) (z := z) hβ hρ).ne'
  have hev := qg7c_s_deriv_z_eventuallyEq (ne_of_gt hβ) (ne_of_gt hρ) hD
  have h2 := qg7c_s_deriv2_z_hasDerivAt (ne_of_gt hβ) (ne_of_gt hρ) hD
  have hder := hev.deriv_eq
  rw [hder, h2.deriv]
  exact hev.hasDerivAt_iff.mpr h2

/-- S の動径切片の 2 階微分: t ↦ (ℓ/2)(1 + S(β, √((d+t)²+q), z)) について
    0 での 2 階微分は (ℓ/2)(S''(ρ)·(d/ρ)² + S'(ρ)·(q/ρ³))。 -/
theorem qg7c_s_slice_iteratedDeriv_two {ℓ β ρ d q z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hq : d ^ 2 + q = ρ ^ 2) :
    iteratedDeriv 2 (fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((d + t) ^ 2 + q)) z)) 0
      = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' z)) ρ * (d / ρ) ^ 2
          + deriv (fun ρ' => qg7cS β ρ' z) ρ * (q / ρ ^ 3)) := by
  have hev : deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z))
      =ᶠ[𝓝 ρ] fun t => (ℓ / 2) * deriv (fun ρ' => qg7cS β ρ' z) t := by
    filter_upwards [eventually_gt_nhds hρ] with t ht
    have h := ((qg7c_s_hasDerivAt_rho_self (β := β) (ρ := t) (z := z) hβ ht).const_add 1).const_mul (ℓ / 2)
    exact h.deriv
  have hf : ∀ t, 0 < t → HasDerivAt (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z))
      (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z)) t) t := by
    intro t ht
    have h := ((qg7c_s_hasDerivAt_rho_self (β := β) (ρ := t) (z := z) hβ ht).const_add 1).const_mul (ℓ / 2)
    rw [h.deriv]
    exact h
  have hf2 : HasDerivAt (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z)))
      (deriv (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z))) ρ) ρ := by
    have h2 := (qg7c_s_deriv_hasDerivAt_rho (β := β) (ρ := ρ) (z := z) hβ hρ).const_mul (ℓ / 2)
    have hder := hev.deriv_eq
    rw [hder, h2.deriv]
    exact hev.hasDerivAt_iff.mpr h2
  have hgen := qg7c_comp_sqrt_slice_iteratedDeriv_two hρ hq hf hf2
  have hder1 : deriv (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z))) ρ
      = (ℓ / 2) * deriv (deriv (fun ρ' => qg7cS β ρ' z)) ρ :=
    hev.deriv_eq.trans ((qg7c_s_deriv_hasDerivAt_rho (β := β) (ρ := ρ) (z := z) hβ hρ).const_mul (ℓ / 2)).deriv
  have hder0 : deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z)) ρ
      = (ℓ / 2) * deriv (fun ρ' => qg7cS β ρ' z) ρ := by
    have h := ((qg7c_s_hasDerivAt_rho_self (β := β) (ρ := ρ) (z := z) hβ hρ).const_add 1).const_mul (ℓ / 2)
    exact h.deriv
  calc iteratedDeriv 2 (fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((d + t) ^ 2 + q)) z)) 0
      = deriv (deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z))) ρ * (d / ρ) ^ 2
        + deriv (fun ρ' => (ℓ / 2) * (1 + qg7cS β ρ' z)) ρ * (q / ρ ^ 3) := hgen
    _ = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' z)) ρ * (d / ρ) ^ 2
        + deriv (fun ρ' => qg7cS β ρ' z) ρ * (q / ρ ^ 3)) := by
        rw [hder1, hder0]; ring

/-- 無限の鎖 U_β の 4 次元関数: U_β(x) = (ℓ/2)(1 + S(β, ρ(x), x₃))。 -/
noncomputable def qg7cUbeta (ℓ β : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (ℓ / 2) * (1 + qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3))

/-- qg7cUbeta は鎖の和で定義された qg7bU と同じ (Poisson の公式経由)。 -/
theorem qg7c_ubeta_eq_qg7bU {ℓ β ρ z : ℝ} {x : Fin 4 → ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hρx : Real.sqrt (qg7cRhoSq3 x) = ρ) (hz : x 3 = z) :
    qg7cUbeta ℓ β x = qg7bU ℓ ρ z β := by
  rw [qg7c_u_eq_closed hρ hβ]
  simp only [qg7cUbeta, hρx, hz]

/-- U_β の 0 方向の切片は動径切片 (q = ρ² - x₀²)。 -/
theorem qg7c_ubeta_slice_zero {ℓ β : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUbeta ℓ β (Function.update x 0 (x 0 + t)))
      = fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((x 0 + t) ^ 2 + (qg7cRhoSq3 x - (x 0) ^ 2))) (x 3)) := by
  funext t
  have hbase : (x 0 + t) ^ 2 + (qg7cRhoSq3 x - (x 0) ^ 2)
      = (x 0 + t) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 0 (x 0 + t)) 0 = x 0 + t := Function.update_self _ _ x
  have e1 : (Function.update x 0 (x 0 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0) _ _
  have e2 : (Function.update x 0 (x 0 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0) _ _
  have e3 : (Function.update x 0 (x 0 + t)) 3 = x 3 :=
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0) _ _
  simp only [qg7cUbeta, qg7cRhoSq3]
  rw [e0, e1, e2, e3]

/-- U_β の 1 方向の切片は動径切片 (q = ρ² - x₁²)。 -/
theorem qg7c_ubeta_slice_one {ℓ β : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUbeta ℓ β (Function.update x 1 (x 1 + t)))
      = fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((x 1 + t) ^ 2 + (qg7cRhoSq3 x - (x 1) ^ 2))) (x 3)) := by
  funext t
  have hbase : (x 1 + t) ^ 2 + (qg7cRhoSq3 x - (x 1) ^ 2)
      = (x 1 + t) ^ 2 + (x 0) ^ 2 + (x 2) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 1 (x 1 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1) _ _
  have e1 : (Function.update x 1 (x 1 + t)) 1 = x 1 + t := Function.update_self _ _ x
  have e2 : (Function.update x 1 (x 1 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) _ _
  have e3 : (Function.update x 1 (x 1 + t)) 3 = x 3 :=
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1) _ _
  simp only [qg7cUbeta, qg7cRhoSq3]
  rw [e0, e1, e2, e3]
  have hsum : (x 0) ^ 2 + (x 1 + t) ^ 2 + (x 2) ^ 2
      = (x 1 + t) ^ 2 + (x 0) ^ 2 + (x 2) ^ 2 := by ring
  rw [hsum]

/-- U_β の 2 方向の切片は動径切片 (q = ρ² - x₂²)。 -/
theorem qg7c_ubeta_slice_two {ℓ β : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUbeta ℓ β (Function.update x 2 (x 2 + t)))
      = fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((x 2 + t) ^ 2 + (qg7cRhoSq3 x - (x 2) ^ 2))) (x 3)) := by
  funext t
  have hbase : (x 2 + t) ^ 2 + (qg7cRhoSq3 x - (x 2) ^ 2)
      = (x 2 + t) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
    simp only [qg7cRhoSq3]; ring
  rw [hbase]
  have e0 : (Function.update x 2 (x 2 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2) _ _
  have e1 : (Function.update x 2 (x 2 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) _ _
  have e2 : (Function.update x 2 (x 2 + t)) 2 = x 2 + t := Function.update_self _ _ x
  have e3 : (Function.update x 2 (x 2 + t)) 3 = x 3 :=
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2) _ _
  simp only [qg7cUbeta, qg7cRhoSq3]
  rw [e0, e1, e2, e3]
  have hsum : (x 0) ^ 2 + (x 1) ^ 2 + (x 2 + t) ^ 2
      = (x 2 + t) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by ring
  rw [hsum]

/-- U_β の切片 (横断方向 0, 1, 2 の一般形)。 -/
theorem qg7c_ubeta_slice_eq {ℓ β : ℝ} {x : Fin 4 → ℝ} {i : Fin 4} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    (fun t => qg7cUbeta ℓ β (Function.update x i (x i + t)))
      = fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt ((x i + t) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2))) (x 3)) := by
  rcases hi with rfl | rfl | rfl
  · exact qg7c_ubeta_slice_zero x
  · exact qg7c_ubeta_slice_one x
  · exact qg7c_ubeta_slice_two x

/-- U_β の 3 方向 (z) の切片は ρ を変えない。 -/
theorem qg7c_ubeta_slice_three {ℓ β : ℝ} (x : Fin 4 → ℝ) :
    (fun t => qg7cUbeta ℓ β (Function.update x 3 (x 3 + t)))
      = fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3 + t)) := by
  funext t
  have e0 : (Function.update x 3 (x 3 + t)) 0 = x 0 :=
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) _ _
  have e1 : (Function.update x 3 (x 3 + t)) 1 = x 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) _ _
  have e2 : (Function.update x 3 (x 3 + t)) 2 = x 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) _ _
  have e3 : (Function.update x 3 (x 3 + t)) 3 = x 3 + t := Function.update_self _ _ x
  simp only [qg7cUbeta, qg7cRhoSq3]
  rw [e0, e1, e2, e3]

/-- U_β の方向微分 (2 階、横断方向 0, 1, 2)。 -/
theorem qg7c_ubeta_dirDeriv2 {ℓ β : ℝ} {x : Fin 4 → ℝ} {i : Fin 4} (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (hβ : 0 < β) (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    CFT.QG7b.qg7bDirDeriv2 (qg7cUbeta ℓ β) x i
      = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
          * ((x i) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
          + deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
          * ((qg7cRhoSq3 x - (x i) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3)) := by
  have hq : (x i) ^ 2 + (qg7cRhoSq3 x - (x i) ^ 2) = (Real.sqrt (qg7cRhoSq3 x)) ^ 2 := by
    rw [Real.sq_sqrt (by simp only [qg7cRhoSq3]; positivity)]
    ring
  have h := qg7c_s_slice_iteratedDeriv_two (ℓ := ℓ) (β := β)
    (ρ := Real.sqrt (qg7cRhoSq3 x)) (d := x i) (q := qg7cRhoSq3 x - (x i) ^ 2) (z := x 3)
    hβ hρ hq
  simp only [CFT.QG7b.qg7bDirDeriv2]
  rw [qg7c_ubeta_slice_eq hi]
  exact h

/-- U_β の方向微分 (2 階、z 方向)。 -/
theorem qg7c_ubeta_dirDeriv2_three {ℓ β : ℝ} {x : Fin 4 → ℝ} (hβ : 0 < β)
    (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    CFT.QG7b.qg7bDirDeriv2 (qg7cUbeta ℓ β) x 3
      = (ℓ / 2) * iteratedDeriv 2 (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3) := by
  have hev : deriv (fun t => (ℓ / 2) * (1 + qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3 + t)))
      =ᶠ[𝓝 0] fun t => (ℓ / 2) * deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t) := by
    filter_upwards with t
    have hlin : HasDerivAt (fun t' => x 3 + t') 1 t := (hasDerivAt_id t).const_add (x 3)
    have hcomp : HasDerivAt (fun t' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3 + t'))
        (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t) * 1) t :=
      HasDerivAt.comp t (qg7c_s_hasDerivAt_z_self (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x))
        (z := x 3 + t) hβ hρ) hlin
    have h := (hcomp.const_add 1).const_mul (ℓ / 2)
    have hd := h.deriv
    simpa using hd
  have h2 : HasDerivAt (fun t => (ℓ / 2) * deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t))
      ((ℓ / 2) * deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3)) 0 := by
    have hz0 := qg7c_s_deriv_hasDerivAt_z (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x)) (z := x 3) hβ hρ
    rw [show x 3 = x 3 + 0 from (add_zero _).symm] at hz0
    have hlin : HasDerivAt (fun t' => x 3 + t') 1 (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 3)
    have hcomp : HasDerivAt (fun t' => deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z') (x 3 + t'))
        (deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3 + 0) * 1) 0 :=
      HasDerivAt.comp 0 hz0 hlin
    have h := hcomp.const_mul (ℓ / 2)
    simpa using h
  simp only [CFT.QG7b.qg7bDirDeriv2]
  rw [qg7c_ubeta_slice_three]
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, CFT.QG7b.qg7b_iteratedDeriv_two]
  rw [Filter.EventuallyEq.deriv_eq hev]
  exact h2.deriv

/-- 横断 3 方向の和: Σᵢ ∂²ᵢ U_β = (ℓ/2)(S''_ρ + (2/ρ)S'_ρ)。 -/
theorem qg7c_ubeta_transverse_sum {ℓ β : ℝ} {x : Fin 4 → ℝ} (hβ : 0 < β)
    (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    CFT.QG7b.qg7bDirDeriv2 (qg7cUbeta ℓ β) x 0
      + CFT.QG7b.qg7bDirDeriv2 (qg7cUbeta ℓ β) x 1
      + CFT.QG7b.qg7bDirDeriv2 (qg7cUbeta ℓ β) x 2
      = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        + (2 / Real.sqrt (qg7cRhoSq3 x)) * deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))) := by
  rw [qg7c_ubeta_dirDeriv2 (i := 0) (Or.inl rfl) hβ hρ,
      qg7c_ubeta_dirDeriv2 (i := 1) (Or.inr (Or.inl rfl)) hβ hρ,
      qg7c_ubeta_dirDeriv2 (i := 2) (Or.inr (Or.inr rfl)) hβ hρ]
  have hρ0 : Real.sqrt (qg7cRhoSq3 x) ≠ 0 := ne_of_gt hρ
  have hsum : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = (Real.sqrt (qg7cRhoSq3 x)) ^ 2 := by
    have h := Real.sq_sqrt (by simp only [qg7cRhoSq3]; positivity : (0 : ℝ) ≤ qg7cRhoSq3 x)
    simp only [qg7cRhoSq3] at h ⊢
    exact h.symm
  have e1 : ((x 0) / Real.sqrt (qg7cRhoSq3 x)) ^ 2 + ((x 1) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
      + ((x 2) / Real.sqrt (qg7cRhoSq3 x)) ^ 2 = 1 := by
    simp only [div_pow, ← add_div]
    rw [hsum]
    exact div_self (pow_ne_zero 2 hρ0)
  have e2 : (qg7cRhoSq3 x - (x 0) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3
      + (qg7cRhoSq3 x - (x 1) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3
      + (qg7cRhoSq3 x - (x 2) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3
      = 2 / Real.sqrt (qg7cRhoSq3 x) := by
    simp only [← add_div]
    have hnum : (qg7cRhoSq3 x - (x 0) ^ 2) + (qg7cRhoSq3 x - (x 1) ^ 2)
        + (qg7cRhoSq3 x - (x 2) ^ 2) = 2 * (Real.sqrt (qg7cRhoSq3 x)) ^ 2 := by
      have hR : qg7cRhoSq3 x = (Real.sqrt (qg7cRhoSq3 x)) ^ 2 :=
        (Real.sq_sqrt (by simp only [qg7cRhoSq3]; positivity)).symm
      linarith [hsum, hR]
    rw [hnum]
    field_simp
    ring
  have e3 : (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        * ((x 0) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
        + deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
        * ((qg7cRhoSq3 x - (x 0) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3))
      + (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        * ((x 1) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
        + deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
        * ((qg7cRhoSq3 x - (x 1) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3))
      + (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        * ((x 2) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
        + deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
        * ((qg7cRhoSq3 x - (x 2) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3))
      = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        * (((x 0) / Real.sqrt (qg7cRhoSq3 x)) ^ 2 + ((x 1) / Real.sqrt (qg7cRhoSq3 x)) ^ 2
          + ((x 2) / Real.sqrt (qg7cRhoSq3 x)) ^ 2)
        + deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
        * ((qg7cRhoSq3 x - (x 0) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3
          + (qg7cRhoSq3 x - (x 1) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3
          + (qg7cRhoSq3 x - (x 2) ^ 2) / (Real.sqrt (qg7cRhoSq3 x)) ^ 3)) := by ring
  rw [e3, e1, e2]
  ring

/-- 主定理: U_β の多変数ラプラシアンは 0 (ρ ≠ 0)。
    すなわち無限の鎖 U_β 自体が調和で、橋の幾何はスカラー平坦 (QG7c-1 経由)。 -/
theorem qg7c_ubeta_lap_eq_zero {ℓ β : ℝ} {x : Fin 4 → ℝ} (hβ : 0 < β)
    (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) :
    CFT.QG7b.qg7bLap (qg7cUbeta ℓ β) x = 0 := by
  have hD := (qg7c_cosh_sub_cos_pos (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x)) (z := x 3) hβ hρ).ne'
  have hrad := qg7c_radial_operator_eq_zero (β := β) (ρ := Real.sqrt (qg7cRhoSq3 x))
    (z := x 3) hβ hρ hD
  rw [CFT.QG7b.qg7b_iteratedDeriv_two, CFT.QG7b.qg7b_iteratedDeriv_two] at hrad
  simp only [CFT.QG7b.qg7bLap]
  rw [Fin.sum_univ_four, qg7c_ubeta_transverse_sum hβ hρ,
    qg7c_ubeta_dirDeriv2_three hβ hρ, CFT.QG7b.qg7b_iteratedDeriv_two]
  have hfactor : (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        + (2 / Real.sqrt (qg7cRhoSq3 x)) * deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x)))
      + (ℓ / 2) * deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3)
      = (ℓ / 2) * (deriv (deriv (fun ρ' => qg7cS β ρ' (x 3))) (Real.sqrt (qg7cRhoSq3 x))
        + (2 / Real.sqrt (qg7cRhoSq3 x)) * deriv (fun ρ' => qg7cS β ρ' (x 3)) (Real.sqrt (qg7cRhoSq3 x))
        + deriv (deriv (fun z' => qg7cS β (Real.sqrt (qg7cRhoSq3 x)) z')) (x 3)) := by ring
  rw [hfactor, hrad]
  simp

/-- 閉形式 S は正 (β > 0、ρ > 0)。 -/
theorem qg7cS_pos {β ρ z : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) : 0 < qg7cS β ρ z := by
  have ha : (0 : ℝ) < 2 * Real.pi * ρ / β := by positivity
  have hsinh : 0 < Real.sinh (2 * Real.pi * ρ / β) := Real.sinh_pos_iff.mpr ha
  have hden : 0 < Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β) :=
    qg7c_cosh_sub_cos_pos (β := β) (ρ := ρ) (z := z) hβ hρ
  have h1 : (0 : ℝ) < Real.pi / β := div_pos Real.pi_pos hβ
  have h2 : (0 : ℝ) < Real.sinh (2 * Real.pi * ρ / β)
      / (Real.cosh (2 * Real.pi * ρ / β) - Real.cos (2 * Real.pi * z / β)) :=
    div_pos hsinh hden
  simp only [qg7cS, qg7cH]
  exact div_pos (mul_pos h1 h2) hρ

/-- U_β は ℓ ≠ 0 で 0 でない (ρ ≠ 0)。 -/
theorem qg7c_ubeta_ne_zero {ℓ β : ℝ} {x : Fin 4 → ℝ} (hℓ : ℓ ≠ 0) (hβ : 0 < β)
    (hρ : 0 < Real.sqrt (qg7cRhoSq3 x)) : qg7cUbeta ℓ β x ≠ 0 := by
  simp only [qg7cUbeta]
  have hS : 0 < qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3) := qg7cS_pos hβ hρ
  have hpos : (0 : ℝ) < 1 + qg7cS β (Real.sqrt (qg7cRhoSq3 x)) (x 3) := by linarith
  exact mul_ne_zero (div_ne_zero hℓ two_ne_zero) (ne_of_gt hpos)

end CFT.QG7c
