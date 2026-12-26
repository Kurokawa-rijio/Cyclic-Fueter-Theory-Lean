/-
  2 次の係数 λ₂ を決める積分（VII.4 の道具）。

  Φ = ½h(1 + 2tω₁) + t²(((N − 1)/2)ω₂ − ((N + 1)/2)qω₁) − λw(1 + 2tω₁ + t²ω₂) の球面での積分は O(t³)（`int_Phi`）。
  1 次の係数は ((N + 1)/2)q で積分は 0。2 次の係数の積分が 0 になるように λ₂ が決まる（`int_c2`）。
-/
import CFT.Quantum.EllipsoidWeights

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} {b : Fin N → ℝ}

/-- 1 次の補正から出る 2 次の項 ((N − 1)/2)ω₂ − ((N + 1)/2)qω₁（定義） -/
noncomputable def g2 (b : Fin N → ℝ) (x : Eu N) : ℝ := ((N : ℝ) - 1) / 2 * o2 b x + -(((N : ℝ) + 1) / 2) * (qF b x * o1 b x)

/-- 被積分関数 Φ（定義） -/
noncomputable def Phi (b : Fin N → ℝ) (t : ℝ) (x : Eu N) : ℝ :=
  1 / 2 * hF (mt b t) x + 2 * t * (1 / 2 * hF (mt b t) x * o1 b x) + t ^ 2 * g2 b x
    + -(lam b t * (wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)))

/-- Φ の 2 次の係数（定義） -/
noncomputable def c2 (b : Fin N → ℝ) (x : Eu N) : ℝ :=
  (∑ j, b j ^ 2 - lam2 N (∑ j, b j ^ 2)) + (-3 - ((N : ℝ) - 1) / 2) * pF b x
    + (2 + ((N : ℝ) - 1) / 4 + (al N + be N) * ((N : ℝ) + 1) / 2) * (qF b x * qF b x)

theorem g2_sm (b : Fin N → ℝ) : Sm (g2 b) := ((Sm.const _).mul (o2_sm b)).add ((Sm.const _).mul ((qF_sm b).mul (o1_sm b)))

theorem c2_sm (b : Fin N → ℝ) : Sm (c2 b) := ((Sm.const _).add ((Sm.const _).mul (pF_sm b))).add ((Sm.const _).mul ((qF_sm b).mul (qF_sm b)))

/-- 補題（中）：Φ = t((N + 1)/2)q + t²c₂ + O(t³) -/
theorem ex_Phi (hb : ∑ j, b j = 0) : Ex (fun t (w : sphere (0 : Eu N) 1) => Phi b t w) (fun _ => 0) (fun w => ((N : ℝ) + 1) / 2 * qF b w) (fun w => c2 b w) := by
  have eo1 : Ex (fun t (w : sphere (0 : Eu N) 1) => t * o1 b w) (fun _ => 0) (fun w => o1 b w) (fun _ => 0) :=
    (Ex.id.mul (Ex.const (sm_bdd (o1_sm b)))).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring
  have sq2 : ∀ {f : Eu N → ℝ}, Sm f → Ex (fun t (w : sphere (0 : Eu N) 1) => t * (t * f w)) (fun _ => 0) (fun _ => 0) (fun w => f w) := fun hf =>
    (Ex.id.mul (Ex.id.mul (Ex.const (sm_bdd hf)))).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring
  have a1 := ((ex_h hb).mul ((Ex.num 1).add (eo1.smul 2))).smul (1 / 2)
  have a2 := ((ex_lam b).mul ((ex_w b).mul (((Ex.num 1).add (eo1.smul 2)).add (sq2 (o2_sm b))))).smul (-1)
  refine (((a1.add a2).add (sq2 (g2_sm b))).congrF fun t w => by unfold Phi; ring).congr (fun w => ?_) (fun w => ?_) fun w => ?_
  · ring
  · unfold o1; ring
  · unfold c2 g2 o1 o2; ring

variable [Nontrivial (Eu N)]

theorem int_const (c : ℝ) : ∫ _w, c ∂sg N = c * vol0 N := by
  unfold vol0
  rw [← MeasureTheory.integral_mul_left]
  simp only [mul_one]

/-- 補題（中）：2 次の係数の積分は 0（λ₂ の決まり方） -/
theorem int_c2 (hb : ∑ j, b j = 0) (hN : N ≠ 0) : ∫ w, c2 b (w : Eu N) ∂sg N = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have p1 := int_p (N := N) b
  have p2 := int_qq hb
  have i1 := (Sm.const (N := N) (∑ j, b j ^ 2 - lam2 N (∑ j, b j ^ 2))).int
  have i3 := ((Sm.const (-3 - ((N : ℝ) - 1) / 2)).mul (pF_sm b)).int
  have i4 := ((Sm.const (2 + ((N : ℝ) - 1) / 4 + (al N + be N) * ((N : ℝ) + 1) / 2)).mul ((qF_sm b).mul (qF_sm b))).int
  have i13 := ((Sm.const (N := N) (∑ j, b j ^ 2 - lam2 N (∑ j, b j ^ 2))).add ((Sm.const (-3 - ((N : ℝ) - 1) / 2)).mul (pF_sm b))).int
  have q1 : ∫ w, pF b w ∂sg N = (∑ j, b j ^ 2) * vol0 N / N := by rw [eq_div_iff hN0, mul_comm]; exact p1
  have q2 : ∫ w, qF b w * qF b w ∂sg N = 2 * ((∑ j, b j ^ 2) * vol0 N / N) / (N + 2) := by rw [eq_div_iff hN2, mul_comm, p2, q1]
  unfold c2
  rw [MeasureTheory.integral_add i13 i4, MeasureTheory.integral_add i1 i3, MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left,
    int_const, q1, q2]
  unfold lam2
  field_simp
  ring

theorem Phi_sm (b : Fin N → ℝ) (t : ℝ) : Sm (Phi b t) := by
  have h := hF_sm (mt_pos b t)
  have w := wF_sm (mt_pos b t)
  have s1 : Sm (fun x : Eu N => 1 / 2 * hF (mt b t) x) := (Sm.const _).mul h
  have s2 : Sm (fun x : Eu N => 1 + 2 * t * o1 b x + t ^ 2 * o2 b x) :=
    ((Sm.const 1).add ((Sm.const (2 * t)).mul (o1_sm b))).add ((Sm.const (t ^ 2)).mul (o2_sm b))
  have s3 : Sm (fun x : Eu N => -(lam b t * (wF (mt b t) x * (1 + 2 * t * o1 b x + t ^ 2 * o2 b x)))) :=
    ((Sm.const (-lam b t)).mul (w.mul s2)).congr fun x _ => by ring
  exact ((s1.add ((Sm.const (2 * t)).mul (s1.mul (o1_sm b)))).add ((Sm.const (t ^ 2)).mul (g2_sm b))).add s3

/-- 定理（中・主）：∫Φ = O(t³) -/
theorem int_Phi (hb : ∑ j, b j = 0) (hN : N ≠ 0) : ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧ ∀ t, |t| ≤ τ → |∫ w, Phi b t (w : Eu N) ∂sg N| ≤ C * |t| ^ 3 := by
  obtain ⟨C, τ, hτ, -, hC⟩ := ((ex_Phi hb).integral (sg N) (fun t => (Phi_sm b t).int) (Sm.const (0 : ℝ)).int
    ((Sm.const _).mul (qF_sm b)).int (c2_sm b).int).err
  refine ⟨|C|, τ, abs_nonneg _, hτ, fun t ht => ?_⟩
  have h := hC t ht ()
  rw [MeasureTheory.integral_mul_left, int_q hb, int_c2 hb hN, MeasureTheory.integral_zero] at h
  simp only [mul_zero, add_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end CFT.EllipsoidSphere
