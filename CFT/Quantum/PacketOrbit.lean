/-
  拘束面 h = 0 の上のどの流れも、x = R cos(η − η₀) の形で、VI.8-B の軌道の形になる（VI.8-B の道具）。

  c(η) = f(η₀ − η)、P(η) = P_f(η₀ − η) とおくと `Orb R (1 + R) c P`（`flow_orbit`）。
-/
import CFT.Quantum.PacketMain
import CFT.Quantum.SemiclassicalFlow

namespace CFT.WavePacket

open Set Filter Topology CFT.ModEnergy CFT.Semiclassical

/-- 補題（軽）：微分が 0 の関数は定数 -/
theorem const_of {g : ℝ → ℝ} (h : ∀ x, HasDerivAt g 0 x) (x : ℝ) : g x = g 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) x 0

/-- 補題（中）：x′ = v、v′ = −x の解は R cos(η − η₀) -/
theorem harm {x v : ℝ → ℝ} (hx : ∀ η, HasDerivAt x (v η) η) (hv : ∀ η, HasDerivAt v (-x η) η) (h0 : x 0 ≠ 0 ∨ v 0 ≠ 0) :
    ∃ R η0 : ℝ, 0 < R ∧ R ^ 2 = x 0 ^ 2 + v 0 ^ 2 ∧ (∀ η, x η = R * Real.cos (η - η0)) ∧ ∀ η, v η = -(R * Real.sin (η - η0)) := by
  set z : ℂ := ⟨x 0, v 0⟩ with hz
  have z0 : z ≠ 0 := fun h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hz, Complex.zero_re, Complex.zero_im] at h1 h2
    rcases h0 with h | h
    · exact h h1
    · exact h h2
  have r0 : 0 < Complex.abs z := Complex.abs.pos z0
  have e1 : x 0 = Complex.abs z * Real.cos (Complex.arg z) := by rw [Complex.cos_arg z0, mul_div_cancel₀ _ r0.ne']
  have e2 : v 0 = Complex.abs z * Real.sin (Complex.arg z) := by rw [Complex.sin_arg, mul_div_cancel₀ _ r0.ne']
  set R := Complex.abs z
  set a := Complex.arg z
  have key : ∀ η, (x η - R * Real.cos (η - a)) ^ 2 + (v η + R * Real.sin (η - a)) ^ 2 = 0 := fun η => by
    have hd : ∀ η, HasDerivAt (fun η => (x η - R * Real.cos (η - a)) ^ 2 + (v η + R * Real.sin (η - a)) ^ 2) 0 η := fun η => by
      have s : HasDerivAt (fun η : ℝ => η - a) 1 η := (hasDerivAt_id η).sub_const a
      have p1 : HasDerivAt (fun η => x η - R * Real.cos (η - a)) _ η := (hx η).sub (s.cos.const_mul R)
      have p2 : HasDerivAt (fun η => v η + R * Real.sin (η - a)) _ η := (hv η).add (s.sin.const_mul R)
      refine ((p1.pow 2).add (p2.pow 2)).congr_deriv ?_
      push_cast
      ring
    rw [const_of hd η, zero_sub, Real.cos_neg, Real.sin_neg, e1, e2]
    ring
  refine ⟨R, a, r0, ?_, fun η => ?_, fun η => ?_⟩
  · rw [e1, e2]
    linear_combination (-(R ^ 2)) * Real.sin_sq_add_cos_sq a
  · have := key η
    nlinarith [sq_nonneg (x η - R * Real.cos (η - a)), sq_nonneg (v η + R * Real.sin (η - a)), pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith [sq_nonneg (v η + R * Real.sin (η - a))]) (sq_nonneg (x η - R * Real.cos (η - a))))]
  · have := key η
    nlinarith [sq_nonneg (x η - R * Real.cos (η - a)), sq_nonneg (v η + R * Real.sin (η - a)), pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith [sq_nonneg (x η - R * Real.cos (η - a))]) (sq_nonneg (v η + R * Real.sin (η - a))))]

/-- 補題（中）：エネルギーの保存と大きさの評価 -/
theorem orb_of {R : ℝ} (hR : 0 < R) {c P : ℝ → ℝ} (hc : ∀ η, HasDerivAt c (-P η) η) (hP : ∀ η, HasDerivAt P (V1 (c η) / 2) η)
    {η1 : ℝ} (hE : P η1 ^ 2 + V (c η1) = R ^ 2) : Orb R (1 + R) c P ∧ ∀ η, P η ^ 2 + V (c η) = R ^ 2 := by
  have hd : ∀ η, HasDerivAt (fun η => P η ^ 2 + V (c η)) 0 η := fun η => by
    have p1 : HasDerivAt (fun η => P η ^ 2) _ η := (hP η).pow 2
    have p2 : HasDerivAt (fun η => V (c η)) _ η := (V_deriv (c η)).comp η (hc η)
    refine (p1.add p2).congr_deriv ?_
    push_cast
    ring
  have E : ∀ η, P η ^ 2 + V (c η) = R ^ 2 := fun η => by
    have h1 := const_of hd η
    have h2 := const_of hd η1
    simp only at h1 h2
    rw [h1, ← h2, hE]
  refine ⟨⟨hc, hP, fun η => ?_, fun η => ?_, E 0⟩, E⟩
  · have h1 := E η
    have h2 : (1 - c η ^ 2) ^ 2 ≤ R ^ 2 := by unfold V at h1; linarith [sq_nonneg (P η)]
    have h3 := (abs_le_of_sq_le_sq' h2 hR.le).1
    exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  · have h1 := E η
    have h2 : P η ^ 2 ≤ R ^ 2 := by linarith [V_nonneg (c η)]
    exact (abs_le_of_sq_le_sq h2 hR.le).trans (by linarith)

/-- 定理（重・主）：h = 0 の上の流れは、軌道の形になる -/
theorem flow_orbit {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (h0 : sym e2 G2 U2 (q 0) (P 0) = 0) (hx : (q 0).1 ≠ 0 ∨ P 0 (1, 0) ≠ 0) :
    ∃ R η0 : ℝ, 0 < R ∧ (∀ η, (q η).1 = R * Real.cos (η - η0)) ∧ (∀ η, P η (1, 0) = R * Real.sin (η - η0)) ∧
      Orb R (1 + R) (fun η => (q (η0 - η)).2) fun η => P (η0 - η) (0, 1) := by
  have u := uniform_flow h
  obtain ⟨R, η0, hR, e, x, v⟩ := harm (x := fun η => (q η).1) (v := fun η => -(P η (1, 0))) (fun η => (u η).1) (fun η => (u η).2.2.1)
    (hx.imp_right fun h => neg_ne_zero.2 h)
  refine ⟨R, η0, hR, x, fun η => by have := v η; simp only at this; linarith, ?_⟩
  have s : ∀ η, HasDerivAt (fun η => η0 - η) (-1) η := fun η => (hasDerivAt_id η).const_sub η0
  have E0 := ((u 0).2.2.2.2).1 h0
  refine (orb_of hR (η1 := η0) (fun η => ?_) (fun η => ?_) ?_).1
  · exact ((u (η0 - η)).2.1.comp η (s η)).congr_deriv (by ring)
  · exact ((u (η0 - η)).2.2.2.1.comp η (s η)).congr_deriv (by unfold V1; ring)
  · simp only [sub_self]
    simp only at e
    unfold V
    linarith

end CFT.WavePacket
