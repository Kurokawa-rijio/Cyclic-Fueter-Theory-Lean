import CFT.Quantum.CapStressHeadline

/-!
# 保存則と跡：一つの時刻での仮定だけの形（V.7・V.7′ の補強）

`ConformalTrace.conserved` と `CapStress.v7_headline` (2) は、すべての時刻で a ≠ 0 を仮定するので、帽子 a = ℓ cos η（全実数では 0 になる）に
そのままでは使えない。ここでは、その時刻 t での微分と a t ≠ 0 だけを仮定する形を証明し、帽子にあてはめる。
-/

open Real

namespace CFT.CapStress

open CFT.ScalarTraceAnomaly CFT.ConformalTrace

variable {a a1 a2 a3 : ℝ → ℝ} {a4 t : ℝ}

/-- 補題（重）：□R の部分 -/
theorem rhoB_at (h : HasDerivAt a (a1 t) t) (h1 : HasDerivAt a1 (a2 t) t) (h2 : HasDerivAt a2 (a3 t) t) (h3 : HasDerivAt a3 a4 t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => rhoB (a s) (a1 s) (a2 s) (a3 s))
      (-(a1 t / a t) * (4 * rhoB (a t) (a1 t) (a2 t) (a3 t) + boxR (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
  have e : (fun s => rhoB (a s) (a1 s) (a2 s) (a3 s)) = fun s =>
      3 * (2 * (a s * (a1 s * (a3 s + a1 s))) - 4 * (a1 s ^ 2 * (a2 s + a s)) - a s * (a2 s + a s) ^ 2
        + 2 * (a s ^ 2 * (a2 s + a s))) / a s ^ 7 := by
    funext s
    unfold rhoB
    by_cases hs : a s = 0
    · simp [hs]
    · field_simp
      ring
  rw [e]
  have u := h2.add h
  refine (((((((h).mul ((h1).mul (h3.add h1))).const_mul 2).sub (((h1.pow 2).mul u).const_mul 4)).sub
    ((h).mul (u.pow 2))).add (((h.pow 2).mul u).const_mul 2)).const_mul 3
    |>.div (h.pow 7) (pow_ne_zero 7 h0)).congr_deriv ?_
  unfold rhoB boxR
  simp only [Pi.add_apply, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, show (7 - 1 : ℕ) = 6 from rfl, pow_one]
  field_simp
  ring

/-- 補題（中）：X² の部分。(X²)′ = −(a′/a)(4X² − (E の部分)) -/
theorem X2_at (h : HasDerivAt a (a1 t) t) (h1 : HasDerivAt a1 (a2 t) t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => (((a1 s / a s) ^ 2 + 1) / a s ^ 2) ^ 2)
      (-(a1 t / a t) * (4 * (((a1 t / a t) ^ 2 + 1) / a t ^ 2) ^ 2 - GB (a t) (a1 t) (a2 t) / 6)) t := by
  refine ((((((h1.div h h0).pow 2).add_const 1).div (h.pow 2) (pow_ne_zero 2 h0)).pow 2)).congr_deriv ?_
  unfold GB
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  field_simp
  ring

/-- 定理（重・主）：保存則。仮定は時刻 t だけ -/
theorem conserved_at (α β : ℝ) (h : HasDerivAt a (a1 t) t) (h1 : HasDerivAt a1 (a2 t) t) (h2 : HasDerivAt a2 (a3 t) t) (h3 : HasDerivAt a3 a4 t)
    (h0 : a t ≠ 0) : HasDerivAt (fun s => rhoC α β (a s) (a1 s) (a2 s) (a3 s))
      (-(a1 t / a t) * (4 * rhoC α β (a t) (a1 t) (a2 t) (a3 t) + TC α β (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
  have k := (((X2_at h h1 h0).const_mul α).div_const (960 * π ^ 2)).add (((rhoB_at h h1 h2 h3 h0).const_mul β).div_const (2880 * π ^ 2))
  refine k.congr_deriv ?_
  unfold rhoC ConformalTrace.TC
  ring

/-- 定理（重・主）：V.7 の (2) の、時刻 t だけの仮定の形。a が t の近くで 0 でなければ、密度の和は保存則をみたし、
    跡は ħ(β□R − (α/2)E)/(2880π²) で、a′ ≠ 0 ならただ一つ。帽子 a = ℓ cos η（cos η > 0）にも使える -/
theorem total_conserved_at (hb : ℝ) (nS nD nV : ℕ) (h : HasDerivAt a (a1 t) t) (h1 : HasDerivAt a1 (a2 t) t) (h2 : HasDerivAt a2 (a3 t) t)
    (h3 : HasDerivAt a3 a4 t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
        (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t) + hb * TC (al nS nD nV) (be nS nD nV) (a t) (a1 t) (a2 t) (a3 t) a4)) t ∧
      ∀ τ : ℝ, a1 t ≠ 0 → HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
          (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t) + τ)) t →
        τ = hb * TC (al nS nD nV) (be nS nD nV) (a t) (a1 t) (a2 t) (a3 t) a4 := by
  have hn : ∀ᶠ s in nhds t, a s ≠ 0 := h.continuousAt.eventually_ne h0
  have k : HasDerivAt (fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s))
        (-(a1 t / a t) * (4 * total hb nS nD nV (a t) (a1 t) (a2 t) (a3 t) + hb * TC (al nS nD nV) (be nS nD nV) (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
    have k1 := (conserved_at (al nS nD nV) (be nS nD nV) h h1 h2 h3 h0).const_mul hb
    have k2 := k1.congr_of_eventuallyEq (f₁ := fun s => total hb nS nD nV (a s) (a1 s) (a2 s) (a3 s)) (by
      filter_upwards [hn] with s hs using total_eq hb nS nD nV hs _ _ _)
    refine k2.congr_deriv ?_
    rw [total_eq hb nS nD nV h0]
    ring
  refine ⟨k, fun τ hd hτ => ?_⟩
  have hq := mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hd h0)) (hτ.unique k)
  linarith

/-- 定理（中・主）：帽子 a = ℓ cos η（cos η > 0）での保存則と跡 -/
theorem cap_conserved (hb : ℝ) (nS nD nV : ℕ) {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    HasDerivAt (fun s => total hb nS nD nV (l * cos s) (-(l * sin s)) (-(l * cos s)) (l * sin s))
      (-(-(l * sin η) / (l * cos η)) * (4 * total hb nS nD nV (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η)
        + hb * TC (al nS nD nV) (be nS nD nV) (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) (l * cos η))) η := by
  have d1 : HasDerivAt (fun s => l * cos s) (-(l * sin η)) η := ((hasDerivAt_cos η).const_mul l).congr_deriv (by ring)
  have d2 : HasDerivAt (fun s => -(l * sin s)) (-(l * cos η)) η := ((hasDerivAt_sin η).const_mul l).neg
  have d3 : HasDerivAt (fun s => -(l * cos s)) (l * sin η) η := d1.neg.congr_deriv (by ring)
  have d4 : HasDerivAt (fun s => l * sin s) (l * cos η) η := (hasDerivAt_sin η).const_mul l
  exact (total_conserved_at hb nS nD nV d1 d2 d3 d4 (mul_pos hl hc).ne').1

end CFT.CapStress
