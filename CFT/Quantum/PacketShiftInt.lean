/-
  平行移動の評価と、二つの波束の積（VI.8-B の道具）。

  （1）∫|w(x + εy) − e^{iPy}w(x)|²dx ≤ y²Kε（`Loc.shift`）
  （2）二つの波束の積 w(x)u(f) でも、差の 2 乗の積分は 2(y₁² + y₂²)Kε 以下（`shift2`）
-/
import CFT.Quantum.PacketShift

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function

variable {C ε K x0 P : ℝ} {w w1 : ℝ → ℂ}

theorem Loc.int0 (h : Loc C ε K x0 P w w1) : Integrable fun x => ‖w x‖ ^ 2 := sq_int h.cont h.C0 h.b0

/-- 差（定義） -/
noncomputable def Sh (ε P y : ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ := w (x + ε * y) - cexp (I * (P * y : ℝ)) * w x

theorem Loc.Shc (h : Loc C ε K x0 P w w1) (y : ℝ) : Continuous (Sh ε P y w) := by
  have := h.cont
  unfold Sh
  fun_prop

/-- 定理（中・主）：平行移動は、ほぼ位相の掛け算 -/
theorem Loc.shift (h : Loc C ε K x0 P w w1) (y : ℝ) :
    Integrable (fun x => ‖Sh ε P y w x‖ ^ 2) ∧ ∫ x, ‖Sh ε P y w x‖ ^ 2 ≤ y ^ 2 * (K * ε) := by
  have hD := h.Dc
  set A := (|ε| + |P|) * C
  have hA : 0 ≤ A := mul_nonneg (by positivity) h.C0
  have iD := sq_int hD hA h.Db
  have hi : Integrable (uncurry fun (t x : ℝ) => y ^ 2 * ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2) ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have i1 : Integrable (fun t : ℝ => y ^ 2 * A ^ 2 * Real.exp (|t| * |ε * y|)) (volume.restrict (Ioc (0 : ℝ) 1)) := (by fun_prop : Continuous _).integrableOn_Ioc
    refine Integrable.mono' (i1.prod_mul CFT.ModEnergy.exp_abs_int) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    obtain ⟨t, x⟩ := z
    simp only [uncurry_apply_pair]
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity)]
    have b := h.Db (x + t * (ε * y))
    have e1 : Real.exp (-|x + t * (ε * y)|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg (x + t * (ε * y))])
    have e0 := Real.exp_pos (-|x + t * (ε * y)|)
    have e2 : Real.exp (-|x + t * (ε * y)|) ≤ Real.exp (|t| * |ε * y|) * Real.exp (-|x|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := abs_sub_abs_le_abs_sub x (-(t * (ε * y)))
      rw [abs_neg, sub_neg_eq_add, abs_mul t] at this
      linarith
    have b2 : ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2 ≤ A ^ 2 * Real.exp (-|x + t * (ε * y)|) := by
      calc _ ≤ (A * Real.exp (-|x + t * (ε * y)|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
        _ = A ^ 2 * (Real.exp (-|x + t * (ε * y)|) * Real.exp (-|x + t * (ε * y)|)) := by ring
        _ ≤ A ^ 2 * (Real.exp (-|x + t * (ε * y)|) * 1) := by gcongr
        _ = _ := by ring
    calc y ^ 2 * ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2 ≤ y ^ 2 * (A ^ 2 * (Real.exp (|t| * |ε * y|) * Real.exp (-|x|))) :=
          mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left e2 (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by ring
  have iR := hi.integral_prod_right
  have le : ∀ x, ‖Sh ε P y w x‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, y ^ 2 * ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2 := fun x => h.ftc y x
  have iS : Integrable fun x => ‖Sh ε P y w x‖ ^ 2 := Integrable.mono' iR ((h.Shc y).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]; exact le x)
  refine ⟨iS, (integral_mono iS iR le).trans ?_⟩
  have sw := integral_integral_swap hi
  refine (le_of_eq sw.symm).trans ?_
  have e : ∀ t : ℝ, ∫ x, y ^ 2 * ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2 = y ^ 2 * ∫ x, ‖Dd ε P w w1 x‖ ^ 2 := fun t => by
    rw [integral_mul_left, integral_add_right_eq_self (fun x => ‖Dd ε P w w1 x‖ ^ 2)]
  simp only [e]
  rw [setIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.one_toReal, one_smul]
  exact mul_le_mul_of_nonneg_left h.m2 (sq_nonneg _)

variable {C' K' f0 P' : ℝ} {u u1 : ℝ → ℂ}

/-- 定理（中・主）：積の波束の平行移動 -/
theorem shift2 (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (y1 y2 : ℝ) :
    Integrable (fun q : ℝ × ℝ => ‖w (q.1 + ε * y1) * u (q.2 + ε * y2) - cexp (I * (P * y1 + P' * y2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2) ∧
    ∫ q : ℝ × ℝ, ‖w (q.1 + ε * y1) * u (q.2 + ε * y2) - cexp (I * (P * y1 + P' * y2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2
      ≤ 2 * (y1 ^ 2 * (K * ε)) + 2 * (y2 ^ 2 * (K' * ε)) := by
  obtain ⟨a1, b1⟩ := h.shift y1
  obtain ⟨a2, b2⟩ := h'.shift y2
  have cw := h.cont
  have cu := h'.cont
  have s1 : Integrable fun f => ‖u (f + ε * y2)‖ ^ 2 := h'.int0.comp_add_right (ε * y2)
  have t1 : ∫ f, ‖u (f + ε * y2)‖ ^ 2 ≤ 1 := by
    rw [integral_add_right_eq_self (fun f => ‖u f‖ ^ 2)]
    exact h'.m0
  have p1 : Integrable fun q : ℝ × ℝ => ‖Sh ε P y1 w q.1‖ ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2 := a1.prod_mul s1
  have p2 : Integrable fun q : ℝ × ℝ => ‖w q.1‖ ^ 2 * ‖Sh ε P' y2 u q.2‖ ^ 2 := h.int0.prod_mul a2
  have le : ∀ q : ℝ × ℝ, ‖w (q.1 + ε * y1) * u (q.2 + ε * y2) - cexp (I * (P * y1 + P' * y2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2
      ≤ 2 * (‖Sh ε P y1 w q.1‖ ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2) + 2 * (‖w q.1‖ ^ 2 * ‖Sh ε P' y2 u q.2‖ ^ 2) := fun q => by
    have e : w (q.1 + ε * y1) * u (q.2 + ε * y2) - cexp (I * (P * y1 + P' * y2 : ℝ)) * (w q.1 * u q.2)
        = Sh ε P y1 w q.1 * u (q.2 + ε * y2) + cexp (I * (P * y1 : ℝ)) * (w q.1 * Sh ε P' y2 u q.2) := by
      have : cexp (I * (P * y1 + P' * y2 : ℝ)) = cexp (I * (P * y1 : ℝ)) * cexp (I * (P' * y2 : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]
      unfold Sh
      ring
    have n1 : ‖cexp (I * (P * y1 : ℝ))‖ = 1 := by rw [Complex.norm_eq_abs, mul_comm, abs_exp_ofReal_mul_I]
    rw [e]
    have t := norm_add_le (Sh ε P y1 w q.1 * u (q.2 + ε * y2)) (cexp (I * (P * y1 : ℝ)) * (w q.1 * Sh ε P' y2 u q.2))
    rw [norm_mul, norm_mul, n1, one_mul, norm_mul] at t
    have t' := pow_le_pow_left₀ (norm_nonneg _) t 2
    refine t'.trans ?_
    nlinarith [sq_nonneg (‖Sh ε P y1 w q.1‖ * ‖u (q.2 + ε * y2)‖ - ‖w q.1‖ * ‖Sh ε P' y2 u q.2‖)]
  have iB : Integrable fun q : ℝ × ℝ => 2 * (‖Sh ε P y1 w q.1‖ ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2) + 2 * (‖w q.1‖ ^ 2 * ‖Sh ε P' y2 u q.2‖ ^ 2) :=
    (p1.const_mul 2).add (p2.const_mul 2)
  have iS := Integrable.mono' iB (by fun_prop : Continuous fun q : ℝ × ℝ => ‖w (q.1 + ε * y1) * u (q.2 + ε * y2) - cexp (I * (P * y1 + P' * y2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2).aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]; exact le q)
  refine ⟨iS, (integral_mono iS iB le).trans ?_⟩
  have v1 : ∫ q : ℝ × ℝ, ‖Sh ε P y1 w q.1‖ ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2 = (∫ x, ‖Sh ε P y1 w x‖ ^ 2) * ∫ f, ‖u (f + ε * y2)‖ ^ 2 :=
    integral_prod_mul (fun x => ‖Sh ε P y1 w x‖ ^ 2) fun f => ‖u (f + ε * y2)‖ ^ 2
  have v2 : ∫ q : ℝ × ℝ, ‖w q.1‖ ^ 2 * ‖Sh ε P' y2 u q.2‖ ^ 2 = (∫ x, ‖w x‖ ^ 2) * ∫ f, ‖Sh ε P' y2 u f‖ ^ 2 :=
    integral_prod_mul (fun x => ‖w x‖ ^ 2) fun f => ‖Sh ε P' y2 u f‖ ^ 2
  rw [integral_add (p1.const_mul 2) (p2.const_mul 2), integral_mul_left, integral_mul_left, v1, v2]
  have z1 : 0 ≤ ∫ x, ‖Sh ε P y1 w x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have z2 : 0 ≤ ∫ f, ‖Sh ε P' y2 u f‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have c1 := mul_le_mul_of_nonneg_left t1 z1
  have c2 := mul_le_mul_of_nonneg_right h.m0 z2
  linarith

end CFT.WavePacket
