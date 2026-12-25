/-
  VI.6 の段 3：P V(b)T(s) P = c(b, s) P。c は表現によらない。

  c(b, s) = log(p₂p₃/(p₁p₄))、β = e^{−b}、p₁ = β + s + 1、p₂ = β + s + 2、p₃ = 2β + s + 1、p₄ = 2β + s + 2。
  証明：二重積分 ∫∫ B V(u) B V(b)T(s) B V(v) B du dv で w = u + b + v とおき、v の積分を作用素の Frullani の積分で計算する。
-/
import CFT.Quantum.AffineProjection
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

theorem V_mul_apply (u v : ℝ) (x : H) : R.V u (R.V v x) = R.V (u + v) x := by
  rw [R.V_add]
  rfl

theorem V_joint {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → H} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => R.V (f p) (g p) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have a : Tendsto (fun q => ‖g q - g p‖ + ‖R.V (f q) (g p) - R.V (f p) (g p)‖) (𝓝 p) (𝓝 0) := by
    have a1 := tendsto_iff_norm_sub_tendsto_zero.mp (hg.tendsto p)
    have a2 := tendsto_iff_norm_sub_tendsto_zero.mp (((R.V_cont (g p)).comp hf).tendsto p)
    simpa using a1.add a2
  refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_) a
  calc ‖R.V (f q) (g q) - R.V (f p) (g p)‖ = ‖R.V (f q) (g q - g p) + (R.V (f q) (g p) - R.V (f p) (g p))‖ := by
        rw [map_sub]
        congr 1
        abel
    _ ≤ ‖g q - g p‖ + ‖R.V (f q) (g p) - R.V (f p) (g p)‖ := (norm_add_le _ _).trans_eq (by rw [R.V_norm])

/-- 4 つの指数（定義） -/
def p1 (β s : ℝ) : ℝ := β + s + 1
def p2 (β s : ℝ) : ℝ := β + s + 2
def p3 (β s : ℝ) : ℝ := 2 * β + s + 1
def p4 (β s : ℝ) : ℝ := 2 * β + s + 2

/-- 表現によらない係数（定義） -/
noncomputable def cf (b s : ℝ) : ℝ :=
  Real.log (p2 (rexp (-b)) s / p1 (rexp (-b)) s) - Real.log (p4 (rexp (-b)) s / p3 (rexp (-b)) s)

/-- 4 項の和（定義） -/
noncomputable def K4 (β s e : ℝ) : H →L[ℂ] H :=
  (R.T (p1 β s * e) - R.T (p2 β s * e)) - (R.T (p3 β s * e) - R.T (p4 β s * e))

theorem K4_eq {β s e : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (he : 0 ≤ e) (x : H) :
    B R (β * e) (R.T (s * e) (B R e x)) = K4 R β s e x := by
  have h1 : 0 ≤ β * e := mul_nonneg hβ he
  have h2 : 0 ≤ 2 * (β * e) := by linarith
  have h3 : 0 ≤ s * e := mul_nonneg hs he
  have h4 : 0 ≤ 2 * e := by linarith
  have t : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R.T a (R.T (s * e) (R.T c x)) = R.T (a + (s * e + c)) x := fun a c ha hc => by
    rw [T_mul_apply R h3 hc, T_mul_apply R ha (by linarith)]
  show R.T (β * e) (R.T (s * e) (R.T e x - R.T (2 * e) x)) - R.T (2 * (β * e)) (R.T (s * e) (R.T e x - R.T (2 * e) x))
    = (R.T (p1 β s * e) x - R.T (p2 β s * e) x) - (R.T (p3 β s * e) x - R.T (p4 β s * e) x)
  simp only [map_sub]
  rw [t _ _ h1 he, t _ _ h1 h4, t _ _ h2 he, t _ _ h2 h4]
  have e1 : β * e + (s * e + e) = p1 β s * e := by unfold p1; ring
  have e2 : β * e + (s * e + 2 * e) = p2 β s * e := by unfold p2; ring
  have e3 : 2 * (β * e) + (s * e + e) = p3 β s * e := by unfold p3; ring
  have e4 : 2 * (β * e) + (s * e + 2 * e) = p4 β s * e := by unfold p4; ring
  rw [e1, e2, e3, e4]

theorem p_pos {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) : 0 < p1 β s ∧ 0 < p2 β s ∧ 0 < p3 β s ∧ 0 < p4 β s := by
  unfold p1 p2 p3 p4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- ∫ ⟨X, K₄(e^{−v})Y⟩ dv = c ⟨X, Y⟩ -/
theorem K4_integral {b s : ℝ} (hs : 0 ≤ s) (X Y : H) :
    ∫ v, (inner X (K4 R (rexp (-b)) s (rexp (-v)) Y) : ℂ) = cf b s * inner X Y := by
  obtain ⟨h1, h2, h3, h4⟩ := p_pos (Real.exp_pos (-b)).le hs
  set β := rexp (-b)
  obtain ⟨i1, v1⟩ := op_frullani R Y X h1 h2
  obtain ⟨i2, v2⟩ := op_frullani R Y X h3 h4
  have n := integral_neg_eq_self (fun v => (inner X (K4 R β s (rexp v) Y) : ℂ)) volume
  rw [n]
  have e : ∀ v, (inner X (K4 R β s (rexp v) Y) : ℂ) = inner ((R.T (p1 β s * rexp v) - R.T (p2 β s * rexp v)) X) Y
      - inner ((R.T (p3 β s * rexp v) - R.T (p4 β s * rexp v)) X) Y := fun v => by
    have ev := (Real.exp_pos v).le
    show inner X ((R.T (p1 β s * rexp v) Y - R.T (p2 β s * rexp v) Y) - (R.T (p3 β s * rexp v) Y - R.T (p4 β s * rexp v) Y))
      = inner (R.T (p1 β s * rexp v) X - R.T (p2 β s * rexp v) X) Y - inner (R.T (p3 β s * rexp v) X - R.T (p4 β s * rexp v) X) Y
    simp only [inner_sub_left, inner_sub_right]
    rw [R.T_symm _ (mul_nonneg h1.le ev), R.T_symm _ (mul_nonneg h2.le ev), R.T_symm _ (mul_nonneg h3.le ev),
      R.T_symm _ (mul_nonneg h4.le ev)]
  simp only [e]
  rw [integral_sub i1 i2, v1, v2]
  unfold cf
  push_cast
  ring

theorem V_T (u : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : H) : R.V u (R.T t x) = R.T (rexp u * t) (R.V u x) :=
  congrArg (fun A : H →L[ℂ] H => A x) (R.comm u t ht)

/-- 被積分関数：B V(u) B V(b)T(s) B V(v) B y = B V(u + b + v) K₄(e^{−v}) B y -/
theorem regroup {b s : ℝ} (hs : 0 ≤ s) (u v : ℝ) (y : H) :
    B R 1 (R.V u (B R 1 (R.V b (R.T s (B R 1 (R.V v (B R 1 y))))))) = B R 1 (R.V (u + b + v) (K4 R (rexp (-b)) s (rexp (-v)) (B R 1 y))) := by
  have ev := (Real.exp_pos (-v)).le
  have eb := (Real.exp_pos (-b)).le
  have k : rexp v * rexp (-v) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have kb : rexp b * rexp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← K4_eq R eb hs ev, ← V_mul_apply, ← V_mul_apply, V_B R v (mul_nonneg eb ev), V_T R v (mul_nonneg hs ev), V_B R v ev,
    V_B R b (mul_nonneg (Real.exp_pos v).le (mul_nonneg eb ev)),
    show rexp b * (rexp v * (rexp (-b) * rexp (-v))) = 1 by linear_combination k * (rexp b * rexp (-b)) + kb,
    show rexp v * (s * rexp (-v)) = s by linear_combination s * k, k]

variable [CompleteSpace H]

/-- 種類：定理（重）。P V(b)T(s) P = c(b, s) P -/
theorem reproducing (b : ℝ) {s : ℝ} (hs : 0 ≤ s) (y : H) : P R (R.V b (R.T s (P R y))) = (cf b s : ℂ) • P R y := by
  refine ext_inner_left ℂ fun x => ?_
  set A : H →L[ℂ] H := R.V b * R.T s
  set Φ : ℝ → ℝ → ℂ := fun u v => inner x (B R 1 (R.V u (B R 1 (A (B R 1 (R.V v (B R 1 y)))))))
  have An : ∀ z, ‖A z‖ ≤ ‖z‖ := fun z => by
    show ‖R.V b (R.T s z)‖ ≤ ‖z‖
    rw [R.V_norm]
    exact R.T_le s hs z
  have Φb : ∀ u v, ‖Φ u v‖ ≤ ‖x‖ * ‖y‖ * (rexp (-|u|) * rexp (-|v|)) := fun u v => by
    have a := sandwich R u (A (B R 1 (R.V v (B R 1 y))))
    have c := (An _).trans (sandwich R v y)
    calc ‖Φ u v‖ ≤ ‖x‖ * (rexp (-|u|) * (rexp (-|v|) * ‖y‖)) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left c (Real.exp_pos _).le)) (norm_nonneg _))
      _ = ‖x‖ * ‖y‖ * (rexp (-|u|) * rexp (-|v|)) := by ring
  have Φc : Continuous fun p : ℝ × ℝ => Φ p.1 p.2 := by
    have z : Continuous fun p : ℝ × ℝ => B R 1 (A (B R 1 (R.V p.2 (B R 1 y)))) :=
      (B R 1).continuous.comp (A.continuous.comp ((B R 1).continuous.comp ((R.V_cont _).comp continuous_snd)))
    exact Continuous.inner (𝕜 := ℂ) continuous_const ((B R 1).continuous.comp (V_joint R continuous_fst z))
  have Φi : Integrable (fun p : ℝ × ℝ => Φ p.1 p.2) (volume.prod volume) :=
    ((exp_abs_int.prod_mul exp_abs_int).const_mul (‖x‖ * ‖y‖)).mono' Φc.aestronglyMeasurable (Eventually.of_forall fun p => Φb p.1 p.2)
  set G : ℝ → ℝ → ℂ := fun w v => inner x (B R 1 (R.V w (K4 R (rexp (-b)) s (rexp (-v)) (B R 1 y))))
  have ΦG : ∀ u v, Φ u v = G (u + (b + v)) v := fun u v => by
    show inner x (B R 1 (R.V u (B R 1 (R.V b (R.T s (B R 1 (R.V v (B R 1 y)))))))) = _
    rw [regroup R hs, add_assoc]
  have GΦ : ∀ w v, G w v = Φ (w - (b + v)) v := fun w v => by rw [ΦG, sub_add_cancel]
  have Gc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    simp only [GΦ]
    exact Φc.comp ((continuous_fst.sub (continuous_const.add continuous_snd)).prod_mk continuous_snd)
  have Gi : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (volume.prod volume) := by
    refine (integrable_prod_iff' Gc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [((integrable_prod_iff' Φc.aestronglyMeasurable).mp Φi).1] with v hv
      have := hv.comp_sub_right (b + v)
      simpa only [GΦ] using this
    · refine ((integrable_prod_iff' Φc.aestronglyMeasurable).mp Φi).2.congr (Eventually.of_forall fun v => ?_)
      show ∫ u, ‖Φ u v‖ = ∫ w, ‖G w v‖
      simp only [ΦG]
      exact integral_add_right_eq_self (fun w => ‖G w v‖) (b + v)
  have inside : ∀ u, (inner x (B R 1 (R.V u (B R 1 (A (P R y))))) : ℂ) = ∫ v, Φ u v := fun u => by
    have c := ((ContinuousLinearMap.comp (B R 1) ((R.V u).comp ((B R 1).comp A))).integral_comp_comm (P_int R y))
    have i : Integrable fun v => (ContinuousLinearMap.comp (B R 1) ((R.V u).comp ((B R 1).comp A))) (B R 1 (R.V v (B R 1 y))) :=
      ContinuousLinearMap.integrable_comp _ (P_int R y)
    have d := integral_inner (𝕜 := ℂ) i x
    rw [c] at d
    exact d.symm
  have last : ∀ w, ∫ v, G w v = cf b s * inner x (B R 1 (R.V w (B R 1 y))) := fun w => by
    have m : ∀ z, (inner x (B R 1 (R.V w z)) : ℂ) = inner (R.V (-w) (B R 1 x)) z := fun z => by
      rw [← B_symm R zero_le_one, V_adj, neg_neg]
    show ∫ v, (inner x (B R 1 (R.V w (K4 R (rexp (-b)) s (rexp (-v)) (B R 1 y)))) : ℂ) = _
    simp only [m]
    exact K4_integral R hs _ _
  calc (inner x (P R (R.V b (R.T s (P R y)))) : ℂ) = ∫ u, (inner x (B R 1 (R.V u (B R 1 (A (P R y))))) : ℂ) := P_inner R x _
    _ = ∫ u, ∫ v, Φ u v := by simp only [inside]
    _ = ∫ v, ∫ u, Φ u v := integral_integral_swap Φi
    _ = ∫ v, ∫ w, G w v := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        show ∫ u, Φ u v = ∫ w, G w v
        simp only [ΦG]
        exact integral_add_right_eq_self (fun w => G w v) (b + v)
    _ = ∫ w, ∫ v, G w v := (integral_integral_swap Gi).symm
    _ = ∫ w, (cf b s : ℂ) * inner x (B R 1 (R.V w (B R 1 y))) := by simp only [last]
    _ = inner x ((cf b s : ℂ) • P R y) := by rw [integral_mul_left, inner_smul_right, P_inner]

end CFT.PhysInner
