/-
  楕円体の族の球面での平均と展開（VII.4 の道具）。

  半軸 e^{tb_j}（Σb_j = 0）、m_j = e^{−tb_j}。q = Σb_ju_j²、p = Σb_j²u_j²、T = Σb_j²。
    ∫q = 0、N∫p = T·Vol、(N + 2)∫q² = 2∫p（部分積分だけから。`int_q`・`int_p`・`int_qq`）
    w = 1 − tq + t²(p − q²/2) + O(t³)（`ex_w`）、h = (N − 1) + 2tq + t²(2T − 6p + 4q²) + O(t³)（`ex_h`）
-/
import CFT.Quantum.EllipsoidSphereModel
import CFT.Foundations.UniformExpansion

namespace CFT.EllipsoidSphere

open Finset Metric CFT.SphereCalc CFT.SphereCalc.SV

variable {N : ℕ} {b : Fin N → ℝ}

/-- q = Σb_ju_j²（定義） -/
noncomputable def qF (b : Fin N → ℝ) (x : Eu N) : ℝ := ∑ j, b j * (u j x * u j x)

/-- p = Σb_j²u_j²（定義） -/
noncomputable def pF (b : Fin N → ℝ) (x : Eu N) : ℝ := ∑ j, b j ^ 2 * (u j x * u j x)

theorem qF_sm (b : Fin N → ℝ) : Sm (qF b) := Sm.sum _ fun j _ => (Sm.const _).mul ((Sm.u j).mul (Sm.u j))
theorem pF_sm (b : Fin N → ℝ) : Sm (pF b) := Sm.sum _ fun j _ => (Sm.const _).mul ((Sm.u j).mul (Sm.u j))

/-- 補題（軽）：d_j(Σ c_ku_k²) = 2(c_j − Σ c_ku_k²)u_j -/
theorem d_quad (c : Fin N → ℝ) (j : Fin N) {x : Eu N} (hx : x ≠ 0) :
    d j (fun x => ∑ k, c k * (u k x * u k x)) x = 2 * (c j - ∑ k, c k * (u k x * u k x)) * u j x := by
  rw [d_sum j univ (fun k _ => (Sm.const (c k)).mul ((Sm.u k).mul (Sm.u k))) hx]
  have e : ∀ k, d j (fun x => c k * (u k x * u k x)) x = (if k = j then 2 * c j * u j x else 0) - 2 * u j x * (c k * (u k x * u k x)) := fun k => by
    rw [d_mul j (Sm.const (c k)) ((Sm.u k).mul (Sm.u k)) hx, d_const, d_mul j (Sm.u k) (Sm.u k) hx, d_u j k hx]
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [← mul_sum]
  ring

theorem d_qF (b : Fin N → ℝ) (j : Fin N) {x : Eu N} (hx : x ≠ 0) : d j (qF b) x = 2 * (b j - qF b x) * u j x := d_quad b j hx

variable [Nontrivial (Eu N)]

/-- 補題（中）：Σ_j∫d_j(c_ju_jF) = (N − 1)∫(Σc_ju_j²)F -/
theorem int_div (c : Fin N → ℝ) {F : Eu N → ℝ} (hF : Sm F) :
    ∫ w, (∑ j, d j (fun x => c j * (u j x * F x)) w) ∂sg N = ((N : ℝ) - 1) * ∫ w, qF c w * F w ∂sg N := by
  have hs : ∀ j, Sm (fun x => c j * (u j x * F x)) := fun j => (Sm.const _).mul ((Sm.u j).mul hF)
  rw [MeasureTheory.integral_finset_sum _ fun j _ => ((hs j).d j).int]
  have e : ∀ j, ∫ w, d j (fun x => c j * (u j x * F x)) w ∂sg N = ((N : ℝ) - 1) * ∫ w, u j w * (c j * (u j w * F w)) ∂sg N :=
    fun j => int_d (hs j) j
  simp only [e]
  rw [← mul_sum, ← MeasureTheory.integral_finset_sum _ fun j _ => ((Sm.u j).mul (hs j)).int]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ∑ j, u j (w : Eu N) * (c j * (u j w * F w)) = qF c w * F w
  unfold qF
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

/-- 補題（中）：Σc_ju_j² の平均は (Σc_j)/N -/
theorem int_quad (c : Fin N → ℝ) : (N : ℝ) * ∫ w, qF c w ∂sg N = (∑ j, c j) * vol0 N := by
  have h : ∫ w, (∑ j, d j (fun x => c j * (u j x * 1)) (w : Eu N)) ∂sg N = ((N : ℝ) - 1) * ∫ w, qF c w * 1 ∂sg N :=
    int_div c (Sm.const (1 : ℝ))
  have e : ∀ w : sphere (0 : Eu N) 1, ∑ j, d j (fun x => c j * (u j x * 1)) (w : Eu N) = (∑ j, c j) * 1 - qF c w := fun w => by
    have e1 : ∀ j, d j (fun x => c j * (u j x * 1)) (w : Eu N) = c j - c j * (u j w * u j w) := fun j => by
      simp only [mul_one]
      rw [d_mul j (Sm.const (c j)) (Sm.u j) (sph_ne w), d_const, d_u j j (sph_ne w), if_pos rfl]
      ring
    rw [sum_congr rfl fun j _ => e1 j, sum_sub_distrib, mul_one]
    rfl
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall e)] at h
  simp only [mul_one] at h
  rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (qF_sm c).int] at h
  have h1 : ∫ _w, (∑ j, c j) ∂sg N = (∑ j, c j) * vol0 N := by
    unfold vol0
    rw [← MeasureTheory.integral_mul_left]
    simp only [mul_one]
  rw [h1] at h
  linarith

theorem int_q (hb : ∑ j, b j = 0) : ∫ w, qF b w ∂sg N = 0 := by
  have h := int_quad b
  rw [hb, zero_mul] at h
  have hN : (N : ℝ) ≠ 0 := by
    intro h0
    have h1 : N = 0 := by exact_mod_cast h0
    subst h1
    exact not_subsingleton (Eu 0) inferInstance
  exact (mul_eq_zero.mp h).resolve_left hN

theorem int_p (b : Fin N → ℝ) : (N : ℝ) * ∫ w, pF b w ∂sg N = (∑ j, b j ^ 2) * vol0 N := int_quad fun j => b j ^ 2

/-- 定理（中）：(N + 2)∫q² = 2∫p（Σb_j = 0） -/
theorem int_qq (hb : ∑ j, b j = 0) : ((N : ℝ) + 2) * ∫ w, qF b w * qF b w ∂sg N = 2 * ∫ w, pF b w ∂sg N := by
  have h := int_div b (qF_sm b)
  have e : ∀ w : sphere (0 : Eu N) 1, ∑ j, d j (fun x => b j * (u j x * qF b x)) (w : Eu N) = 2 * pF b w - 3 * (qF b w * qF b w) := fun w => by
    have e1 : ∀ j, d j (fun x => b j * (u j x * qF b x)) (w : Eu N)
        = b j * qF b w - 3 * qF b w * (b j * (u j w * u j w)) + 2 * (b j ^ 2 * (u j w * u j w)) := fun j => by
      rw [d_mul j (Sm.const (b j)) ((Sm.u j).mul (qF_sm b)) (sph_ne w), d_const, d_mul j (Sm.u j) (qF_sm b) (sph_ne w),
        d_u j j (sph_ne w), if_pos rfl, d_qF b j (sph_ne w)]
      ring
    simp only [e1, sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, hb, ← mul_sum, ← mul_sum]
    show 0 * _ - 3 * qF b w * qF b w + 2 * pF b w = _
    ring
  simp only [e] at h
  rw [MeasureTheory.integral_sub ((pF_sm b).int.const_mul 2) (((qF_sm b).mul (qF_sm b)).int.const_mul 3),
    MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left] at h
  linarith

/-! ### 展開 -/

omit [Nontrivial (Eu N)]

/-- 逆の半軸 m_j = e^{−tb_j}（定義） -/
noncomputable def mt (b : Fin N → ℝ) (t : ℝ) (j : Fin N) : ℝ := Real.exp (t * -b j)

theorem mt_pos (b : Fin N → ℝ) (t : ℝ) (j : Fin N) : 0 < mt b t j := Real.exp_pos _

theorem uu_bdd (j : Fin N) : ∃ C, ∀ w : sphere (0 : Eu N) 1, |u j (w : Eu N) * u j (w : Eu N)| ≤ C :=
  ⟨1, fun w => by
    rw [abs_of_nonneg (mul_self_nonneg _)]
    refine le_trans ?_ (sum_u_sq (sph_ne w)).le
    exact single_le_sum (f := fun j => u j (w : Eu N) * u j (w : Eu N)) (fun i _ => mul_self_nonneg _) (mem_univ j)⟩

/-- 球面の上の滑らかな関数は有界 -/
theorem sm_bdd {F : Eu N → ℝ} (h : Sm F) : ∃ C, ∀ w : sphere (0 : Eu N) 1, |F w| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (h.contOn.continuousOn (s := Set.univ))
  exact ⟨C, fun w => hC w (Set.mem_univ w)⟩

theorem ex_mt (b : Fin N → ℝ) (j : Fin N) {X : Type*} :
    Ex (fun t (_ : X) => mt b t j) (fun _ => 1) (fun _ => -b j) (fun _ => b j ^ 2 / 2) :=
  (Ex.exp (-b j)).congr (fun _ => rfl) (fun _ => rfl) fun _ => by rw [neg_sq]

theorem ex_mt2 (b : Fin N → ℝ) (j : Fin N) {X : Type*} :
    Ex (fun t (_ : X) => mt b t j ^ 2) (fun _ => 1) (fun _ => -2 * b j) (fun _ => 2 * b j ^ 2) :=
  (((ex_mt b j).mul (ex_mt b j)).congrF fun t x => sq _).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring

theorem ex_mt4 (b : Fin N → ℝ) (j : Fin N) {X : Type*} :
    Ex (fun t (_ : X) => mt b t j ^ 4) (fun _ => 1) (fun _ => -4 * b j) (fun _ => 8 * b j ^ 2) :=
  (((ex_mt2 b j).mul (ex_mt2 b j)).congrF fun t x => by ring).congr (fun _ => by ring) (fun _ => by ring) fun _ => by ring

/-- a = 1 − 2tq + 2t²p + O(t³) -/
theorem ex_a (b : Fin N → ℝ) : Ex (fun t (w : sphere (0 : Eu N) 1) => aF (mt b t) w) (fun _ => 1) (fun w => -2 * qF b w) (fun w => 2 * pF b w) := by
  refine (Ex.sum univ fun j _ => (ex_mt2 b j).mul (Ex.const (uu_bdd j))).congr (fun w => ?_) (fun w => ?_) fun w => ?_
  · simp only [one_mul]; exact sum_u_sq (sph_ne w)
  · unfold qF; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  · unfold pF; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem ex_c (b : Fin N → ℝ) : Ex (fun t (w : sphere (0 : Eu N) 1) => cF (mt b t) w) (fun _ => 1) (fun w => -4 * qF b w) (fun w => 8 * pF b w) := by
  refine (Ex.sum univ fun j _ => (ex_mt4 b j).mul (Ex.const (uu_bdd j))).congr (fun w => ?_) (fun w => ?_) fun w => ?_
  · simp only [one_mul]; exact sum_u_sq (sph_ne w)
  · unfold qF; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  · unfold pF; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- 定理（中）：w = 1 − tq + t²(p − q²/2) + O(t³) -/
theorem ex_w (b : Fin N → ℝ) : Ex (fun t (w : sphere (0 : Eu N) 1) => wF (mt b t) w) (fun _ => 1) (fun w => -qF b w)
    (fun w => pF b w - qF b w ^ 2 / 2) :=
  ((ex_a b).sqrt fun t w => aF_nonneg _ _).congr (fun _ => rfl) (fun _ => by ring) fun _ => by ring

/-- 定理（中）：h = (N − 1) + 2tq + t²(2T − 6p + 4q²) + O(t³)（Σb_j = 0） -/
theorem ex_h (hb : ∑ j, b j = 0) : Ex (fun t (w : sphere (0 : Eu N) 1) => hF (mt b t) w) (fun _ => (N : ℝ) - 1) (fun w => 2 * qF b w)
    (fun w => 2 * ∑ j, b j ^ 2 - 6 * pF b w + 4 * qF b w ^ 2) := by
  have h1 : Ex (fun t (_ : sphere (0 : Eu N) 1) => ∑ j, mt b t j ^ 2) (fun _ => (N : ℝ)) (fun _ => 0) (fun _ => 2 * ∑ j, b j ^ 2) := by
    refine (Ex.sum univ fun j _ => ex_mt2 b j).congr (fun w => ?_) (fun w => ?_) fun w => ?_
    · simp
    · rw [← mul_sum, hb, mul_zero]
    · rw [mul_sum]
  refine ((h1.add ((((ex_c b).mul (ex_a b).inv)).smul (-1))).congrF fun t w => ?_).congr (fun w => ?_) (fun w => ?_) fun w => ?_
  · unfold hF; ring
  · ring
  · ring
  · ring

end CFT.EllipsoidSphere
