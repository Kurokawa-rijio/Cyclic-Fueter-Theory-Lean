/-
  Hille–Yosida の定理（Hilbert 空間、縮小半群）。VI.6 の Stone の定理の向きで使う。

  A が稠密に定義され、Re⟨x, Ax⟩ ≥ 0 で、すべての λ > 0 で 1 + λA が全射なら、−A は強連続な縮小半群 W(t) = e^{−tA} の生成子（`hille_yosida`）。
  証明は吉田近似 B_λ = λ⁻¹((1 + λA)⁻¹ − 1) → −A。e^{tB_λ} は縮小で、λ → 0 で強収束する。
-/
import CFT.Quantum.SemigroupGenerator
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H}

/-- 稠密に定義された極大に増大的な作用素（定義） -/
structure MAcc (A : H →ₗ.[ℂ] H) : Prop where
  dense : Dense (A.domain : Set H)
  acc : ∀ x : A.domain, 0 ≤ (inner (x : H) (A x) : ℂ).re
  range : ∀ s : ℝ, 0 < s → ∀ z : H, ∃ x : A.domain, (x : H) + (s : ℂ) • A x = z

theorem nsq_deriv {f : ℝ → H} {f' : H} {s : ℝ} (h : HasDerivAt f f' s) : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (inner (f s) f' : ℂ).re) s := by
  have n : ∀ v : H, ‖v‖ ^ 2 = (inner v v : ℂ).re := fun v => (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  have e := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.inner ℂ h)
  refine (e.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => n (f s))
  show (inner (f s) f' + inner f' (f s) : ℂ).re = _
  rw [Complex.add_re, ← inner_conj_symm f' (f s), Complex.conj_re]
  ring

section Yosida

variable (hA : MAcc A)
include hA

theorem macc_le {s : ℝ} (hs : 0 < s) (x : A.domain) : ‖(x : H)‖ ≤ ‖(x : H) + (s : ℂ) • A x‖ := by
  have n : (inner (x : H) (x : H) : ℂ).re = ‖(x : H)‖ * ‖(x : H)‖ := inner_self_eq_norm_mul_norm (𝕜 := ℂ) (x : H)
  have m : (inner (x : H) ((x : H) + (s : ℂ) • A x) : ℂ).re ≤ ‖(x : H)‖ * ‖(x : H) + (s : ℂ) • A x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, n] at m
  have a := mul_nonneg hs.le (hA.acc x)
  by_contra q
  push_neg at q
  have g0 : 0 < ‖(x : H)‖ := (norm_nonneg _).trans_lt q
  nlinarith

theorem macc_inj {s : ℝ} (hs : 0 < s) {x y : A.domain} (h : (x : H) + (s : ℂ) • A x = (y : H) + (s : ℂ) • A y) : x = y := by
  have k := macc_le hA hs (x - y)
  have e : ((x - y : A.domain) : H) + (s : ℂ) • A (x - y) = 0 := by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
    have := sub_eq_zero.2 h
    rw [← this]
    abel
  rw [e, norm_zero] at k
  exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 (le_antisymm k (norm_nonneg _))))

/-- (1 + sA)⁻¹（定義） -/
noncomputable def Js {s : ℝ} (hs : 0 < s) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun z => ((hA.range s hs z).choose : H)
      map_add' := fun z z' => by
        rw [← Submodule.coe_add]
        refine congrArg Subtype.val (macc_inj hA hs ?_)
        rw [(hA.range s hs (z + z')).choose_spec, LinearPMap.map_add, Submodule.coe_add, smul_add]
        nth_rewrite 1 [← (hA.range s hs z).choose_spec]
        nth_rewrite 1 [← (hA.range s hs z').choose_spec]
        abel
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← Submodule.coe_smul]
        refine congrArg Subtype.val (macc_inj hA hs ?_)
        rw [(hA.range s hs (c • z)).choose_spec, LinearPMap.map_smul, Submodule.coe_smul, smul_comm (s : ℂ) c, ← smul_add,
          (hA.range s hs z).choose_spec] }
    1 fun z => by
      rw [one_mul]
      have k := macc_le hA hs (hA.range s hs z).choose
      rwa [(hA.range s hs z).choose_spec] at k

theorem Js_spec {s : ℝ} (hs : 0 < s) (z : H) : ∃ x : A.domain, (x : H) = Js hA hs z ∧ (x : H) + (s : ℂ) • A x = z :=
  ⟨(hA.range s hs z).choose, rfl, (hA.range s hs z).choose_spec⟩

theorem Js_eq {s : ℝ} (hs : 0 < s) (x : A.domain) : Js hA hs ((x : H) + (s : ℂ) • A x) = x := by
  obtain ⟨y, h1, h2⟩ := Js_spec hA hs ((x : H) + (s : ℂ) • A x)
  rw [← h1, macc_inj hA hs h2]

theorem Js_le {s : ℝ} (hs : 0 < s) (z : H) : ‖Js hA hs z‖ ≤ ‖z‖ := by
  obtain ⟨x, h1, h2⟩ := Js_spec hA hs z
  rw [← h1]
  exact (macc_le hA hs x).trans_eq (by rw [h2])

theorem Js_sub {s : ℝ} (hs : 0 < s) (x : A.domain) : Js hA hs x - x = -((s : ℂ) • Js hA hs (A x)) := by
  have k := Js_eq hA hs x
  rw [map_add, ContinuousLinearMap.map_smul] at k
  nth_rewrite 2 [← k]
  abel

/-- 補題（中）：レゾルベントどうしは交換する -/
theorem Js_comm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : H) : Js hA hs (Js hA ht z) = Js hA ht (Js hA hs z) := by
  obtain ⟨y, y1, y2⟩ := Js_spec hA ht z
  -- A J_s y = J_s A y
  obtain ⟨x, x1, x2⟩ := Js_spec hA hs (y : H)
  have sc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have c : A x = Js hA hs (A y) := by
    have k := Js_sub hA hs y
    rw [← x1] at k
    have k2 : (s : ℂ) • A x = (s : ℂ) • Js hA hs (A y) := by
      rw [← neg_inj, ← k]
      nth_rewrite 1 [← x2]
      abel
    have k3 := congrArg (fun v => (s : ℂ)⁻¹ • v) k2
    simpa only [smul_smul, inv_mul_cancel₀ sc, one_smul] using k3
  rw [← y1, ← x1, ← Js_eq hA ht x, c, x1, ← ContinuousLinearMap.map_smul, ← map_add, y2]

/-- 吉田近似 B = s⁻¹((1 + sA)⁻¹ − 1)（定義） -/
noncomputable def Bs {s : ℝ} (hs : 0 < s) : H →L[ℂ] H := ((s⁻¹ : ℝ) : ℂ) • (Js hA hs - 1)

theorem Bs_apply {s : ℝ} (hs : 0 < s) (v : H) : Bs hA hs v = ((s⁻¹ : ℝ) : ℂ) • (Js hA hs v - v) := rfl

theorem Bs_dom {s : ℝ} (hs : 0 < s) (x : A.domain) : Bs hA hs x = -(Js hA hs (A x)) := by
  rw [Bs_apply, Js_sub, smul_neg, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]

theorem Bs_comm {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Commute (Bs hA hs) (Bs hA ht) := by
  have h : Commute (Js hA hs) (Js hA ht) := ContinuousLinearMap.ext fun v => Js_comm hA hs ht v
  have a : Commute (Js hA hs) (Js hA ht - 1) := h.sub_right (Commute.one_right _)
  exact ((a.sub_left (Commute.one_left _)).smul_left _).smul_right _

theorem Bs_diss {s : ℝ} (hs : 0 < s) (v : H) : (inner v (Bs hA hs v) : ℂ).re ≤ 0 := by
  have n : (inner v v : ℂ).re = ‖v‖ * ‖v‖ := inner_self_eq_norm_mul_norm (𝕜 := ℂ) v
  have m : (inner v (Js hA hs v) : ℂ).re ≤ ‖v‖ * ‖v‖ :=
    (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left (Js_le hA hs v) (norm_nonneg v))
  rw [Bs_apply, inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re, n]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hs).le (by linarith)

theorem Bs_dom_le {s : ℝ} (hs : 0 < s) (x : A.domain) : ‖Bs hA hs x‖ ≤ ‖A x‖ := by
  rw [Bs_dom, norm_neg]
  exact Js_le hA hs _

end Yosida

/-! ### 有界で消散的な作用素の指数関数 -/

/-- e^{tB}（定義） -/
noncomputable def Ex [CompleteSpace H] (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := NormedSpace.exp ℝ (t • B)

section Expo

variable [CompleteSpace H] {B C : H →L[ℂ] H}

theorem Ex_zero (B : H →L[ℂ] H) : Ex B 0 = 1 := by
  unfold Ex
  rw [zero_smul, NormedSpace.exp_zero]

theorem Ex_add (B : H →L[ℂ] H) (s t : ℝ) : Ex B (s + t) = Ex B s * Ex B t := by
  unfold Ex
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left s).smul_right t)

theorem Ex_comm (h : Commute B C) (t : ℝ) : Commute (Ex B t) C := (h.smul_left t).exp_left ℝ

theorem ev_deriv {F : ℝ → H →L[ℂ] H} {F' : H →L[ℂ] H} {t : ℝ} (h : HasDerivAt F F' t) (x : H) : HasDerivAt (fun t => F t x) (F' x) t :=
  ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem Ex_deriv (B : H →L[ℂ] H) (t : ℝ) : HasDerivAt (Ex B) (Ex B t * B) t := hasDerivAt_exp_smul_const B t

theorem Ex_deriv' (B : H →L[ℂ] H) (t : ℝ) : HasDerivAt (Ex B) (B * Ex B t) t := hasDerivAt_exp_smul_const' B t

theorem Ex_le (hB : ∀ v, (inner v (B v) : ℂ).re ≤ 0) {t : ℝ} (ht : 0 ≤ t) (x : H) : ‖Ex B t x‖ ≤ ‖x‖ := by
  have d : ∀ s, HasDerivAt (fun s => ‖Ex B s x‖ ^ 2) (2 * (inner (Ex B s x) (B (Ex B s x)) : ℂ).re) s := fun s =>
    nsq_deriv (ev_deriv (Ex_deriv' B s) x)
  have an : Antitone fun s => ‖Ex B s x‖ ^ 2 := antitone_of_deriv_nonpos (fun s => (d s).differentiableAt) fun s => by
    rw [(d s).deriv]
    linarith [hB (Ex B s x)]
  have k := an ht
  beta_reduce at k
  rw [Ex_zero] at k
  exact abs_le_of_sq_le_sq' k (norm_nonneg _) |>.2

theorem Ex_cmp (hB : ∀ v, (inner v (B v) : ℂ).re ≤ 0) (hC : ∀ v, (inner v (C v) : ℂ).re ≤ 0) (h : Commute B C) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖Ex B t x - Ex C t x‖ ≤ ‖B x - C x‖ * t := by
  have d : ∀ s, HasDerivAt (fun s => Ex C (t - s) (Ex B s x)) (Ex C (t - s) (Ex B s (B x - C x))) s := fun s => by
    have d1 : HasDerivAt (fun s => Ex C (t - s)) (-(Ex C (t - s) * C)) s :=
      ((Ex_deriv C (t - s)).scomp s ((hasDerivAt_id' s).const_sub t)).congr_deriv (neg_one_smul _ _)
    refine (ev_deriv (d1.mul (Ex_deriv' B s)) x).congr_deriv ?_
    have e1 : C (Ex B s x) = Ex B s (C x) := (congrArg (fun F : H →L[ℂ] H => F x) (Ex_comm h s).eq).symm
    have e2 : B (Ex B s x) = Ex B s (B x) := (congrArg (fun F : H →L[ℂ] H => F x) (Ex_comm (Commute.refl B) s).eq).symm
    show -(Ex C (t - s) (C (Ex B s x))) + Ex C (t - s) (B (Ex B s x)) = _
    rw [e1, e2, map_sub, map_sub]
    abel
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Ex C (t - s) (Ex B s x))
    (f' := fun s => Ex C (t - s) (Ex B s (B x - C x))) (s := Icc 0 t) (C := ‖B x - C x‖) (fun s _ => (d s).hasDerivWithinAt)
    (fun s hs => (Ex_le hC (sub_nonneg.2 hs.2) _).trans (Ex_le hB hs.1 _)) (convex_Icc _ _) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  beta_reduce at mv
  rw [sub_self, sub_zero, Ex_zero, Ex_zero, Real.norm_of_nonneg ht] at mv
  exact mv

/-- 時刻について Lipschitz -/
theorem Ex_lip (hB : ∀ v, (inner v (B v) : ℂ).re ≤ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) : ‖Ex B t x - Ex B s x‖ ≤ ‖B x‖ * |t - s| := by
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Ex B s x) (f' := fun s => Ex B s (B x)) (s := Ici 0) (C := ‖B x‖)
    (fun s _ => (ev_deriv (Ex_deriv B s) x).hasDerivWithinAt) (fun s hs => Ex_le hB hs _) (convex_Ici 0) hs ht
  exact mv

/-- 一次の近似 -/
theorem Ex_taylor (hB : ∀ v, (inner v (B v) : ℂ).re ≤ 0) {t K : ℝ} (ht : 0 ≤ t) (x : H) (hK : ∀ s ∈ Icc 0 t, ‖Ex B s (B x) - B x‖ ≤ K) :
    ‖Ex B t x - x - t • B x‖ ≤ K * t := by
  have d : ∀ s, HasDerivAt (fun s : ℝ => Ex B s x - s • B x) (Ex B s (B x) - B x) s := fun s =>
    ((ev_deriv (Ex_deriv B s) x).sub ((hasDerivAt_id' s).smul_const (B x))).congr_deriv (by rw [one_smul]; rfl)
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => Ex B s x - s • B x) (f' := fun s => Ex B s (B x) - B x)
    (s := Icc 0 t) (C := K) (fun s _ => (d s).hasDerivWithinAt) hK (convex_Icc _ _) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  beta_reduce at mv
  rw [Ex_zero, zero_smul, sub_zero, sub_zero, Real.norm_of_nonneg ht] at mv
  refine (congrArg norm ?_).trans_le mv
  show _ = Ex B t x - t • B x - x
  abel

end Expo

/-! ### 極限 -/

section Limit

variable [CompleteSpace H] (hA : MAcc A)

theorem lam_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat

/-- B_n = B_{1/(n+1)}（定義） -/
noncomputable def Bn (n : ℕ) : H →L[ℂ] H := Bs hA (lam_pos n)

theorem Bn_diss (n : ℕ) (v : H) : (inner v (Bn hA n v) : ℂ).re ≤ 0 := Bs_diss hA _ v

theorem Bn_dom_le (n : ℕ) (x : A.domain) : ‖Bn hA n x‖ ≤ ‖A x‖ := Bs_dom_le hA _ x

theorem Jn_lim (z : H) : Tendsto (fun n => Js hA (lam_pos n) z) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.1 (hA.dense z) (ε / 3) (by positivity)
  have l : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ‖A ⟨x, hx⟩‖) atTop (𝓝 (0 * ‖A ⟨x, hx⟩‖)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
  rw [zero_mul] at l
  obtain ⟨N, hN⟩ := (l.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have a : ‖Js hA (lam_pos n) x - x‖ ≤ 1 / ((n : ℝ) + 1) * ‖A ⟨x, hx⟩‖ := by
    have k := Js_sub hA (lam_pos n) ⟨x, hx⟩
    have k' : Js hA (lam_pos n) x - x = -(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • Js hA (lam_pos n) (A ⟨x, hx⟩)) := k
    rw [k', norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (lam_pos n).le]
    exact mul_le_mul_of_nonneg_left (Js_le hA _ _) (lam_pos n).le
  have b : ‖Js hA (lam_pos n) (z - x)‖ ≤ ‖z - x‖ := Js_le hA _ _
  rw [dist_eq_norm] at hxz ⊢
  have e : Js hA (lam_pos n) z - z = Js hA (lam_pos n) (z - x) + (Js hA (lam_pos n) x - x) - (z - x) := by
    rw [map_sub]
    abel
  rw [e]
  have t1 := norm_sub_le (Js hA (lam_pos n) (z - x) + (Js hA (lam_pos n) x - x)) (z - x)
  have t2 := norm_add_le (Js hA (lam_pos n) (z - x)) (Js hA (lam_pos n) x - x)
  linarith [hN n hn]

theorem Bn_lim (x : A.domain) : Tendsto (fun n => Bn hA n x) atTop (𝓝 (-(A x))) :=
  (Jn_lim hA (A x)).neg.congr fun n => (Bs_dom hA (lam_pos n) x).symm

theorem En_cauchy {t : ℝ} (ht : 0 ≤ t) (z : H) : CauchySeq fun n => Ex (Bn hA n) t z := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.1 (hA.dense z) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (Bn_lim hA ⟨x, hx⟩).cauchySeq (ε / 3 / (t + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have q := hN m hm n hn
  rw [dist_eq_norm] at hxz q ⊢
  have a : ‖Ex (Bn hA m) t x - Ex (Bn hA n) t x‖ < ε / 3 := by
    refine (Ex_cmp (Bn_diss hA m) (Bn_diss hA n) (Bs_comm hA _ _) ht x).trans_lt ?_
    have t1 : 0 < t + 1 := by linarith
    rw [lt_div_iff₀ t1] at q
    have q' : ‖Bn hA m x - Bn hA n x‖ * (t + 1) < ε / 3 := q
    nlinarith [norm_nonneg (Bn hA m x - Bn hA n x)]
  have b1 : ‖Ex (Bn hA m) t (z - x)‖ ≤ ‖z - x‖ := Ex_le (Bn_diss hA m) ht _
  have b2 : ‖Ex (Bn hA n) t (z - x)‖ ≤ ‖z - x‖ := Ex_le (Bn_diss hA n) ht _
  have e : Ex (Bn hA m) t z - Ex (Bn hA n) t z = Ex (Bn hA m) t (z - x) + (Ex (Bn hA m) t x - Ex (Bn hA n) t x) - Ex (Bn hA n) t (z - x) := by
    rw [map_sub, map_sub]
    abel
  rw [e]
  have t1 := norm_sub_le (Ex (Bn hA m) t (z - x) + (Ex (Bn hA m) t x - Ex (Bn hA n) t x)) (Ex (Bn hA n) t (z - x))
  have t2 := norm_add_le (Ex (Bn hA m) t (z - x)) (Ex (Bn hA m) t x - Ex (Bn hA n) t x)
  linarith

theorem En_lim (t : ℝ) (z : H) : ∃ y, Tendsto (fun n => Ex (Bn hA n) |t| z) atTop (𝓝 y) := cauchySeq_tendsto_of_complete (En_cauchy hA (abs_nonneg t) z)

/-- W(t) = lim e^{tB_n}（定義。t < 0 では |t| を使う） -/
noncomputable def WA (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun z => (En_lim hA t z).choose
      map_add' := fun x y => tendsto_nhds_unique (En_lim hA t (x + y)).choose_spec
        (((En_lim hA t x).choose_spec.add (En_lim hA t y).choose_spec).congr fun n => (map_add _ x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (En_lim hA t (c • x)).choose_spec
        (((En_lim hA t x).choose_spec.const_smul c).congr fun n => (ContinuousLinearMap.map_smul _ c x).symm) }
    1 fun z => by
      rw [one_mul]
      exact le_of_tendsto' (En_lim hA t z).choose_spec.norm fun n => Ex_le (Bn_diss hA n) (abs_nonneg t) z

theorem WA_lim {t : ℝ} (ht : 0 ≤ t) (z : H) : Tendsto (fun n => Ex (Bn hA n) t z) atTop (𝓝 (WA hA t z)) := by
  have k : Tendsto (fun n => Ex (Bn hA n) |t| z) atTop (𝓝 (WA hA t z)) := (En_lim hA t z).choose_spec
  rwa [abs_of_nonneg ht] at k

theorem WA_le {t : ℝ} (ht : 0 ≤ t) (z : H) : ‖WA hA t z‖ ≤ ‖z‖ := le_of_tendsto' (WA_lim hA ht z).norm fun n => Ex_le (Bn_diss hA n) ht z

theorem WA_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : A.domain) : ‖WA hA t x - WA hA s x‖ ≤ ‖A x‖ * |t - s| :=
  le_of_tendsto' ((WA_lim hA ht x).sub (WA_lim hA hs x)).norm fun n =>
    (Ex_lip (Bn_diss hA n) hs ht x).trans (mul_le_mul_of_nonneg_right (Bn_dom_le hA n x) (abs_nonneg _))

theorem WA_cs : Cs (WA hA) where
  zero := fun x => tendsto_nhds_unique (WA_lim hA le_rfl x) (tendsto_const_nhds.congr fun n => by rw [Ex_zero]; rfl)
  add := fun s t hs ht x => by
    refine tendsto_nhds_unique (?_ : Tendsto (fun n => Ex (Bn hA n) (s + t) x) atTop _) (WA_lim hA (add_nonneg hs ht) x)
    have a := WA_lim hA hs (WA hA t x)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 (WA_lim hA ht x)
    have c : Tendsto (fun n => Ex (Bn hA n) s (Ex (Bn hA n) t x - WA hA t x)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => Ex_le (Bn_diss hA n) hs _) b
    have k := c.add a
    rw [zero_add] at k
    refine k.congr fun n => ?_
    rw [map_sub, sub_add_cancel, Ex_add]
    rfl
  le := fun t ht x => WA_le hA ht x
  cont := fun z => by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.1 (hA.dense z) (ε / 3) (by positivity)
    have K0 : 0 < ‖A ⟨x, hx⟩‖ + 1 := by positivity
    refine ⟨ε / 3 / (‖A ⟨x, hx⟩‖ + 1), by positivity, fun a ha hab => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ K0] at hab
    rw [dist_eq_norm] at hxz ⊢
    have l : ‖WA hA a x - WA hA b x‖ ≤ ‖A ⟨x, hx⟩‖ * |a - b| := WA_lip hA hb ha ⟨x, hx⟩
    have b1 := WA_le hA ha (z - x)
    have b2 := WA_le hA hb (z - x)
    have e : WA hA a z - WA hA b z = WA hA a (z - x) + (WA hA a x - WA hA b x) - WA hA b (z - x) := by
      rw [map_sub, map_sub]
      abel
    rw [e]
    have t1 := norm_sub_le (WA hA a (z - x) + (WA hA a x - WA hA b x)) (WA hA b (z - x))
    have t2 := norm_add_le (WA hA a (z - x)) (WA hA a x - WA hA b x)
    nlinarith [abs_nonneg (a - b)]

theorem WA_taylor (x y : A.domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖WA hA t x - x + t • A x‖ ≤ (2 * ‖A x + y‖ + ‖A y‖ * t) * t := by
  have l1 : Tendsto (fun n => ‖Ex (Bn hA n) t x - x - t • Bn hA n x‖) atTop (𝓝 ‖WA hA t x - x - t • -(A x)‖) :=
    (((WA_lim hA ht x).sub tendsto_const_nhds).sub ((Bn_lim hA x).const_smul t)).norm
  have l2 : Tendsto (fun n => (2 * ‖Bn hA n x - y‖ + ‖A y‖ * t) * t) atTop (𝓝 ((2 * ‖-(A x) - y‖ + ‖A y‖ * t) * t)) :=
    ((((Bn_lim hA x).sub tendsto_const_nhds).norm.const_mul 2).add_const _).mul_const t
  have k := le_of_tendsto_of_tendsto' l1 l2 fun n => Ex_taylor (Bn_diss hA n) ht x fun s hs => by
    have b1 : ‖Ex (Bn hA n) s (Bn hA n x - y)‖ ≤ ‖Bn hA n x - y‖ := Ex_le (Bn_diss hA n) hs.1 _
    have b2 : ‖Ex (Bn hA n) s y - y‖ ≤ ‖A y‖ * t := by
      have q := Ex_lip (Bn_diss hA n) le_rfl hs.1 (y : H)
      rw [Ex_zero, sub_zero, abs_of_nonneg hs.1] at q
      exact q.trans (mul_le_mul (Bn_dom_le hA n y) hs.2 hs.1 (norm_nonneg _))
    have e : Ex (Bn hA n) s (Bn hA n x) - Bn hA n x = Ex (Bn hA n) s (Bn hA n x - y) + (Ex (Bn hA n) s y - y) - (Bn hA n x - y) := by
      rw [map_sub]
      abel
    rw [e]
    have t1 := norm_sub_le (Ex (Bn hA n) s (Bn hA n x - y) + (Ex (Bn hA n) s y - y)) (Bn hA n x - y)
    have t2 := norm_add_le (Ex (Bn hA n) s (Bn hA n x - y)) (Ex (Bn hA n) s y - y)
    linarith
  rw [smul_neg, sub_neg_eq_add] at k
  rwa [show -(A x) - (y : H) = -(A x + y) by abel, norm_neg] at k

theorem WA_gen (x : A.domain) : Gen (WA hA) x (A x) := by
  show Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • ((x : H) - WA hA t x)) (𝓝[>] 0) (𝓝 (A x))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hA.dense (-(A x))) (ε / 4) (by positivity)
  have K0 : 0 < ‖A ⟨y, hy⟩‖ + 1 := by positivity
  refine ⟨ε / 2 / (‖A ⟨y, hy⟩‖ + 1), by positivity, fun t ht hd => ?_⟩
  have t0 : (0 : ℝ) < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos t0, lt_div_iff₀ K0] at hd
  have k : ‖WA hA t x - x + t • A x‖ ≤ (2 * ‖A x + y‖ + ‖A ⟨y, hy⟩‖ * t) * t := WA_taylor hA x ⟨y, hy⟩ t0.le
  have hxy' : ‖A x + y‖ < ε / 4 := by
    rwa [dist_eq_norm, show -(A x) - y = -(A x + y) by abel, norm_neg] at hxy
  have e : ((t⁻¹ : ℝ) : ℂ) • ((x : H) - WA hA t x) - A x = -(((t⁻¹ : ℝ) : ℂ) • (WA hA t x - x + t • A x)) := by
    rw [smul_add, ← Complex.coe_smul t (A x), smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ t0.ne', Complex.ofReal_one, one_smul, neg_add,
      ← smul_neg, neg_sub, sub_eq_add_neg]
  rw [dist_eq_norm, e, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 t0).le]
  have q : t⁻¹ * ‖WA hA t x - x + t • A x‖ ≤ 2 * ‖A x + y‖ + ‖A ⟨y, hy⟩‖ * t := by
    rw [inv_mul_le_iff₀ t0]
    linarith
  nlinarith

include hA in
/-- 定理（重・主）：Hille–Yosida -/
theorem hille_yosida : ∃ W : ℝ → H →L[ℂ] H, Cs W ∧ ∀ x y : H, Gen W x y ↔ ∃ m : x ∈ A.domain, A ⟨x, m⟩ = y := by
  refine ⟨WA hA, WA_cs hA, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x', hx'⟩ := hA.range 1 one_pos (x + y)
    rw [Complex.ofReal_one, one_smul] at hx'
    have g := WA_gen hA x'
    have a : A x' = x + y - x' := eq_sub_of_add_eq' hx'
    rw [a] at g
    have e : x = x' := gen_inj1 (WA_cs hA) (z := x + y) (by rwa [add_sub_cancel_left]) g
    have m : x ∈ A.domain := by
      rw [e]
      exact x'.2
    refine ⟨m, ?_⟩
    have s : (⟨x, m⟩ : A.domain) = x' := Subtype.ext e
    rw [s, a, ← e, add_sub_cancel_left]
  · rintro ⟨m, rfl⟩
    exact WA_gen hA ⟨x, m⟩

end Limit

end CFT.PhysInner
