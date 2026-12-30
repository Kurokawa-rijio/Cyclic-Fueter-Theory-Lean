/-
  XV.13 の部品（B）：`QuantumPotential` の積分の各成分が、モードの代数で重み 1 をもつこと。

  積分路の上の点 y と任意の複素数 κ について、成分 e^{a ρ − b X + κφ}、b = (1+i)y²、a = a(y) + (ħ/4π)κ²/(1 − u) の
  電荷を入れると重みはちょうど 1 で（`component_wt`）、拘束は U の 1 次まで閉じる（`component_closes`）。指数は複素数でよい。
  `Uq` に現れる φ と ρ の多項式は、この成分を κ で展開した κ⁰, κ², κ⁴ の係数の組み合わせである（この展開と、y についての積分を
  作用素として行うことは、ここでは示していない）。
-/
import CFT.Quantum.VertexWeight
import CFT.Quantum.QuantumPotential

set_option maxHeartbeats 1000000

namespace CFT.ContC

open CFT.GravC CFT.VertW CFT.QPot

/-- 電荷を入れた重みの値。指数 a, k, κ は複素数でよい -/
theorem wt_value_c {hb al a k κ lam mu nu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) :
    2 * wt (Complex.I * Real.pi * lam / hb) (-(Complex.I * Real.pi * al * mu / hb))
        (-(Complex.I * hb * a / (2 * Real.pi * lam))) (Complex.I * hb * k / (2 * Real.pi * mu))
        (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu)))
      = a + al * k + hb / (4 * Real.pi) * (2 * a * k - κ ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlm : lam * mu ≠ 0 := by rw [hl]; exact div_ne_zero hh hpi
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hlm
  have hmu : mu ≠ 0 := right_ne_zero_of_mul hlm
  have e1 : (-(Complex.I * hb * a / (2 * Real.pi * lam))) * (Complex.I * hb * k / (2 * Real.pi * mu))
      = hb * a * k / (4 * Real.pi) := by
    rw [f1, hl, Complex.I_mul_I]
    field_simp; ring
  have e2 : (Complex.I * Real.pi * lam / hb) * (-(Complex.I * hb * a / (2 * Real.pi * lam))) = a / 2 := by
    rw [f2 _ _ hpi hlam hh, Complex.I_mul_I]; ring
  have e3 : (-(Complex.I * Real.pi * al * mu / hb)) * (Complex.I * hb * k / (2 * Real.pi * mu)) = al * k / 2 := by
    rw [f3 _ _ _ hpi hmu hh, Complex.I_mul_I]; ring
  have e4 : (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu))) ^ 2 = -(hb * κ ^ 2) / (4 * Real.pi) := by
    rw [f4, hn, Complex.I_mul_I, h2_sq]
    exact f5 _ hh hpi
  unfold wt
  rw [e1, e2, e3, e4]
  ring

/-- 成分の ρ の指数（定義） -/
noncomputable def ak (c v y : ℝ) (κ : ℂ) : ℂ := aa c v y + v / 2 * κ ^ 2 * qq v y

theorem component_wt (c y : ℝ) {hb : ℝ} (hh : hb ≠ 0) (κ : ℂ) {lam mu nu : ℂ} (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) :
    wt (Complex.I * Real.pi * lam / hb) (-(Complex.I * Real.pi * (((c - 24) * hb / (24 * Real.pi) : ℝ) : ℂ) * mu / hb))
      (-(Complex.I * hb * ak c (hb / (2 * Real.pi)) y κ / (2 * Real.pi * lam)))
      (Complex.I * hb * (-bb y) / (2 * Real.pi * mu)) (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu))) = 1 := by
  have h := wt_value_c (al := (((c - 24) * hb / (24 * Real.pi) : ℝ) : ℂ)) (a := ak c (hb / (2 * Real.pi)) y κ) (k := -bb y)
    (κ := κ) (Complex.ofReal_ne_zero.mpr hh) hl hn
  obtain ⟨v, hv⟩ : ∃ v, v = hb / (2 * Real.pi) := ⟨_, rfl⟩
  have c1 : (hb : ℂ) / (4 * Real.pi) = (v : ℂ) / 2 := by rw [hv]; push_cast; ring
  have c2 : (((c - 24) * hb / (24 * Real.pi) : ℝ) : ℂ) = ((c : ℂ) - 24) / 12 * v := by rw [hv]; push_cast; ring
  have hq := qq_mul v y
  have h2 : ak c v y κ + ((c : ℂ) - 24) / 12 * v * (-bb y) + (v : ℂ) / 2 * (2 * ak c v y κ * (-bb y) - κ ^ 2) = 2 := by
    unfold ak aa
    linear_combination ((c : ℂ) / 12 + v / 2 * κ ^ 2) * hq
  rw [← hv, c1, c2, h2] at h
  rw [← hv, c2]
  linear_combination h / 2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 積分路の上の各成分について、片方の向きの拘束は U の 1 次まで閉じる -/
theorem component_closes (c y : ℝ) {hb : ℝ} (hh : hb ≠ 0) (κ : ℂ) {lam mu nu : ℂ} (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) {j k w U : ℤ → Module.End ℂ V} (h : Grav j k w)
    (hU : GVert j k w U (-(Complex.I * hb * ak c (hb / (2 * Real.pi)) y κ / (2 * Real.pi * lam)))
      (Complex.I * hb * (-bb y) / (2 * Real.pi * mu)) (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu)))) (s : ℂ) :
    let T := T h (Complex.I * Real.pi * lam / hb)
      (-(Complex.I * Real.pi * (((c - 24) * hb / (24 * Real.pi) : ℝ) : ℂ) * mu / hb)) s
    ∀ m n t : ℤ, (T m * U (t + n) - U (t + n) * T m) - (T n * U (t + m) - U (t + m) * T n)
      = ((m : ℂ) - n) • U (t + m + n) := by
  intro T m n t
  rw [closure_eq h hU, component_wt c y hh κ hl hn, mul_one]

end CFT.ContC
