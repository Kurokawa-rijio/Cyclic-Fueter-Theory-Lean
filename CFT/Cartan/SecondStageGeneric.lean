/-
  II.5・II.4（一般の点を通る C2 枠はない、2）：実の点では、一般の点で 2 段目の式が解けない。

  * `eliminant_star`：有理点 x* で D ≠ 0、終結式 `FF` ≠ 0。
  * B は λ の全体のずらし λ → λ − e について一次：B(λ − e, v) = B(λ, v) − eκ、κ = p² − pq + q² > 0（`BjX_shift`）。
    だから、x と x* を直線で結び、e = B/κ だけずらすと、t の有理式の曲線 c(t) が B = 0 の上に乗る（`cv`）。c(0) = x、c(1) = x*。
  * D(c(t))、FF(c(t)) は t の有理式で、t = 1 で 0 でないので、零点は有限個（`RP.finite`）。
    よって、どの点 x のどの近くにも、D ≠ 0、FF ≠ 0 の B = 0 の点がある（`bad_dense`）。
  * `ii5_generic`：ℝ⁷ の開集合 U（`GenU`）で、λ が相異なる B = 0 の実の点の中で稠密なものがあり、U の点では、e_k B = 0 と 2 段目の 21 本の式を同時にみたす (f, E) がない。
    だから、その点を通る C2 枠はない。

  断り：実の点をもつ C2 枠があるかどうかは、ここでも未解決。(2) は、あるとしても一般の点は通らない、という主張。
  「点を通る」は、R → ℝ の環準同型 φ での (λ, α, β, γ, η) の値のこと。U の外の点（D = 0 か FF = 0）を通る C2 枠があるかどうかは述べていない。
-/
import CFT.Cartan.SecondStageEliminant
import CFT.Foundations.HypothesisType
import Mathlib.Topology.Algebra.MvPolynomial

open Polynomial Filter Topology

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ### 1. 環準同型との交換 -/

section Map

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type*} [Field K] [CharZero K]

theorem T02_map (φ : R →+* K) (P : Pt R) (v : Fin 7) : φ (T02 P v) = T02 (mapPt φ P) v := by
  have e : ∀ k, (fun i => φ (X P k i)) = X (mapPt φ P) k := fun k => funext fun i => X_map φ P k i
  unfold T02
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, DX_map, X_map, map_zero, e]
  rfl

theorem T12_map (φ : R →+* K) (P : Pt R) (v : Fin 7) : φ (T12 P v) = T12 (mapPt φ P) v := by
  have e : ∀ k, (fun i => φ (X P k i)) = X (mapPt φ P) k := fun k => funext fun i => X_map φ P k i
  unfold T12
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, DX_map, X_map, map_zero, e]
  rfl

theorem Cc1_map (φ : R →+* K) (P : Pt R) : φ (Cc1 P) = Cc1 (mapPt φ P) := by
  unfold Cc1
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, Rw_map, GB_map, T02_map, map_zero]
  rfl

theorem Cc2_map (φ : R →+* K) (P : Pt R) : φ (Cc2 P) = Cc2 (mapPt φ P) := by
  unfold Cc2
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, Rw_map, GB_map, T12_map, map_zero]
  rfl

theorem sf_map (φ : R →+* K) (P : Pt R) (a b c d : R) : mapPt φ (sf P a b c d) = sf (mapPt φ P) (φ a) (φ b) (φ c) (φ d) := rfl

theorem Lm_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (Lm P k) = Lm (mapPt φ P) k := by
  unfold Lm
  rw [Lw_map, sf_map, map_zero]
theorem M0_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (M0 P k) = M0 (mapPt φ P) k := by
  unfold M0
  rw [map_sub, Lm_map, Lw_map, sf_map, map_zero, map_one]
theorem M1_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (M1 P k) = M1 (mapPt φ P) k := by
  unfold M1
  rw [map_sub, Lm_map, Lw_map, sf_map, map_zero, map_one]
theorem M2_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (M2 P k) = M2 (mapPt φ P) k := by
  unfold M2
  rw [map_sub, Lm_map, Lw_map, sf_map, map_zero, map_one]
theorem M3_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (M3 P k) = M3 (mapPt φ P) k := by
  unfold M3
  rw [map_sub, Lm_map, Lw_map, sf_map, map_zero, map_one]

theorem Dd_map (φ : R →+* K) (P : Pt R) : φ (Dd P) = Dd (mapPt φ P) := by
  unfold Dd dt3
  simp only [map_add, map_sub, map_mul, M0_map, M1_map, M2_map]

theorem gs_map (φ : R →+* K) (P : Pt R) (i s : R) : mapPt φ (gs P i s) = gs (mapPt φ P) (φ i) (φ s) := by
  unfold gs dt3 wv
  rw [sf_map]
  simp only [map_add, map_sub, map_neg, map_mul, M0_map, M1_map, M2_map, M3_map, Lm_map]

theorem FF_map (φ : R →+* K) (P : Pt R) (i : R) : φ (FF P i) = FF (mapPt φ P) (φ i) := by
  unfold FF res6
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Cc1_map, Cc2_map, gs_map, map_zero, map_one, map_neg]

theorem BB_map (φ : R →+* K) (P : Pt R) : φ (BB P) = BB (mapPt φ P) := by
  simp only [BB, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

end Map

/-! ### 2. 基点 -/

/-- 計算（重）：x* で D ≠ 0、終結式 ≠ 0 -/
theorem eliminant_star : Dd (pt xstar 0) ≠ 0 ∧ FF (pt xstar 0) (Dd (pt xstar 0))⁻¹ ≠ 0 := by
  constructor
  · decide +kernel
  · decide +kernel

/-- x* を実の点とみたもの（定義） -/
noncomputable def sR (i : Fin 7) : ℝ := (xstar i : ℝ)

theorem pt_cast (x : Fin 7 → ℚ) : mapPt (Rat.castHom ℝ) (pt x 0) = pt (fun i => (x i : ℝ)) 0 := by
  show (⟨((1 / 2 : ℚ) : ℝ), ((x 0 - x 1 : ℚ) : ℝ), ((x 0 - x 2 : ℚ) : ℝ), ((x 1 - x 2 : ℚ) : ℝ), (((x 0 - x 1)⁻¹ : ℚ) : ℝ), (((x 0 - x 2)⁻¹ : ℚ) : ℝ), (((x 1 - x 2)⁻¹ : ℚ) : ℝ),
    ((x 2 : ℚ) : ℝ), ((x 3 : ℚ) : ℝ), ((x 4 : ℚ) : ℝ), ((x 5 : ℚ) : ℝ), ((x 6 : ℚ) : ℝ), ((0 : ℚ) : ℝ), ((0 : ℚ) : ℝ), ((0 : ℚ) : ℝ), ((0 : ℚ) : ℝ)⟩ : Pt ℝ) = _
  push_cast
  rfl

theorem star_real : Dist sR ∧ Dd (pt sR 0) ≠ 0 ∧ FF (pt sR 0) (Dd (pt sR 0))⁻¹ ≠ 0 := by
  obtain ⟨a, b⟩ := eliminant_star
  have e : mapPt (Rat.castHom ℝ) (pt xstar 0) = pt sR 0 := pt_cast xstar
  have k : Rat.castHom ℝ (Dd (pt xstar 0)) = Dd (pt sR 0) := (Dd_map _ _).trans (congrArg Dd e)
  have k' : Rat.castHom ℝ (FF (pt xstar 0) (Dd (pt xstar 0))⁻¹) = FF (pt sR 0) (Dd (pt sR 0))⁻¹ := by
    rw [FF_map, e, map_inv₀, k]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show ((0 : ℚ) : ℝ) - ((-4 : ℚ) : ℝ) ≠ 0
    norm_num
  · show ((0 : ℚ) : ℝ) - ((-2 : ℚ) : ℝ) ≠ 0
    norm_num
  · show ((-4 : ℚ) : ℝ) - ((-2 : ℚ) : ℝ) ≠ 0
    norm_num
  · rw [← k]
    exact (_root_.map_ne_zero _).2 a
  · rw [← k']
    exact (_root_.map_ne_zero _).2 b

/-! ### 3. 点のデータの多項式としての D、FF、B -/

/-- 点のデータと D の逆数を並べたもの（定義） -/
noncomputable def vec (x : Fin 7 → ℝ) (i : ℝ) : Fin 12 → ℝ :=
  ![x 0 - x 1, x 0 - x 2, x 1 - x 2, (x 0 - x 1)⁻¹, (x 0 - x 2)⁻¹, (x 1 - x 2)⁻¹, x 2, x 3, x 4, x 5, x 6, i]

abbrev MP := MvPolynomial (Fin 12) ℝ

/-- 変数を並べた点のデータ（定義） -/
noncomputable def UP : Pt MP :=
  ⟨MvPolynomial.C (1 / 2), .X 0, .X 1, .X 2, .X 3, .X 4, .X 5, .X 6, .X 7, .X 8, .X 9, .X 10, 0, 0, 0, 0⟩

theorem UP_eval (x : Fin 7 → ℝ) (i : ℝ) : mapPt (MvPolynomial.eval (vec x i)) UP = pt x 0 := by
  simp only [mapPt, UP, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero]
  rfl

theorem D_eval (x : Fin 7 → ℝ) (i : ℝ) : MvPolynomial.eval (vec x i) (Dd UP) = Dd (pt x 0) := by
  rw [Dd_map, UP_eval]

theorem F_eval (x : Fin 7 → ℝ) (i : ℝ) : MvPolynomial.eval (vec x i) (FF UP (.X 11)) = FF (pt x 0) i := by
  rw [FF_map, UP_eval, MvPolynomial.eval_X]
  rfl

theorem B_eval (x : Fin 7 → ℝ) (i : ℝ) : MvPolynomial.eval (vec x i) (BB UP) = BjX x := by
  rw [BB_map, UP_eval]
  unfold BjX
  rw [Bj_quad]
  unfold schur
  simp only [BB, pt, ptK]
  ring

/-! ### 4. t = 1 で定まる有理式 -/

/-- t の有理式で、分母が t = 1 で 0 でないもの（定義） -/
def RP (g : ℝ → ℝ) : Prop := ∃ P Q : ℝ[X], Q.eval 1 ≠ 0 ∧ ∀ t, Q.eval t ≠ 0 → g t * Q.eval t = P.eval t

theorem RP.poly (P : ℝ[X]) : RP fun t => P.eval t := ⟨P, 1, by rw [eval_one]; exact one_ne_zero, fun t _ => by rw [eval_one, mul_one]⟩

theorem RP.const (c : ℝ) : RP fun _ => c := by
  have h := RP.poly (C c)
  simp only [eval_C] at h
  exact h

theorem RP.add {g h : ℝ → ℝ} (a : RP g) (b : RP h) : RP fun t => g t + h t := by
  obtain ⟨P, Q, q, a⟩ := a
  obtain ⟨P', Q', q', b⟩ := b
  refine ⟨P * Q' + P' * Q, Q * Q', by rw [eval_mul]; exact mul_ne_zero q q', fun t ht => ?_⟩
  rw [eval_mul] at ht
  rw [eval_add, eval_mul, eval_mul, eval_mul, ← a t (left_ne_zero_of_mul ht), ← b t (right_ne_zero_of_mul ht)]
  ring

theorem RP.mul {g h : ℝ → ℝ} (a : RP g) (b : RP h) : RP fun t => g t * h t := by
  obtain ⟨P, Q, q, a⟩ := a
  obtain ⟨P', Q', q', b⟩ := b
  refine ⟨P * P', Q * Q', by rw [eval_mul]; exact mul_ne_zero q q', fun t ht => ?_⟩
  rw [eval_mul] at ht
  rw [eval_mul, eval_mul, ← a t (left_ne_zero_of_mul ht), ← b t (right_ne_zero_of_mul ht)]
  ring

theorem RP.sub {g h : ℝ → ℝ} (a : RP g) (b : RP h) : RP fun t => g t - h t := by
  have k := a.add ((RP.const (-1)).mul b)
  have e : (fun t => g t - h t) = fun t => g t + -1 * h t := funext fun t => by ring
  rwa [e]

theorem RP.inv {g : ℝ → ℝ} (a : RP g) (h : g 1 ≠ 0) : RP fun t => (g t)⁻¹ := by
  obtain ⟨P, Q, q, a⟩ := a
  have p : P.eval 1 ≠ 0 := by
    rw [← a 1 q]
    exact mul_ne_zero h q
  refine ⟨Q * Q, P * Q, by rw [eval_mul]; exact mul_ne_zero p q, fun t ht => ?_⟩
  rw [eval_mul] at ht
  have hP := left_ne_zero_of_mul ht
  have e := a t (right_ne_zero_of_mul ht)
  have g0 : g t ≠ 0 := fun z => hP (by rw [← e, z, zero_mul])
  rw [eval_mul, eval_mul, ← e, mul_assoc (g t), inv_mul_cancel_left₀ g0]

/-- 補題（中）：t = 1 で 0 でない有理式の零点は有限個 -/
theorem RP.finite {g : ℝ → ℝ} (a : RP g) (h : g 1 ≠ 0) : {t | g t = 0}.Finite := by
  obtain ⟨P, Q, q, a⟩ := a
  have p : (P * Q).eval 1 ≠ 0 := by
    rw [eval_mul, ← a 1 q]
    exact mul_ne_zero (mul_ne_zero h q) q
  have p0 : P * Q ≠ 0 := fun z => p (by rw [z, eval_zero])
  refine ((P * Q).roots.toFinset.finite_toSet).subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots p0, IsRoot.def, eval_mul]
  by_cases z : Q.eval t = 0
  · rw [z, mul_zero]
  · rw [← a t z, show g t = 0 from ht, zero_mul, zero_mul]

theorem RP.mv {g : ℝ → Fin 12 → ℝ} (h : ∀ i, RP fun t => g t i) (Q : MP) : RP fun t => MvPolynomial.eval (g t) Q := by
  induction Q using MvPolynomial.induction_on with
  | h_C a =>
    simp only [MvPolynomial.eval_C]
    exact RP.const a
  | h_add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | h_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (h i)

theorem vec_RP {c : ℝ → Fin 7 → ℝ} (h : ∀ i, RP fun t => c t i) (d : Dist (c 1)) {j : ℝ → ℝ} (hj : RP j) (i : Fin 12) : RP fun t => vec (c t) (j t) i := by
  fin_cases i
  · exact (h 0).sub (h 1)
  · exact (h 0).sub (h 2)
  · exact (h 1).sub (h 2)
  · exact ((h 0).sub (h 1)).inv d.1
  · exact ((h 0).sub (h 2)).inv d.2.1
  · exact ((h 1).sub (h 2)).inv d.2.2
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact hj

/-! ### 5. B = 0 の上の曲線 -/

/-- κ = p² − pq + q²（定義） -/
def kp (x : Fin 7 → ℝ) : ℝ := (x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + (x 0 - x 2) ^ 2

theorem kp_pos {x : Fin 7 → ℝ} (hx : Dist x) : 0 < kp x := by
  have p := hx.1
  have : 0 < (x 0 - x 1) ^ 2 := by positivity
  unfold kp
  nlinarith [sq_nonneg (x 0 - x 1 - 2 * (x 0 - x 2))]

/-- 定理（中）：B は λ の全体のずらしについて一次 -/
theorem BjX_shift (x : Fin 7 → ℝ) (e : ℝ) : BjX (mv x e 1 (x 3)) = BjX x - e * kp x := by
  have h := mv_B x 0 1 (x 3)
  rw [mv_self] at h
  rw [mv_B, h]
  unfold kp
  ring

/-- x と x* を結ぶ直線（定義） -/
noncomputable def zl (x : Fin 7 → ℝ) (t : ℝ) (i : Fin 7) : ℝ := x i + t * (sR i - x i)
/-- B = 0 の上の曲線（定義） -/
noncomputable def cv (x : Fin 7 → ℝ) (t : ℝ) : Fin 7 → ℝ := mv (zl x t) (BjX (zl x t) * (kp (zl x t))⁻¹) 1 (zl x t 3)

theorem zl_0 (x : Fin 7 → ℝ) : zl x 0 = x := funext fun i => by
  unfold zl
  ring
theorem zl_1 (x : Fin 7 → ℝ) : zl x 1 = sR := funext fun i => by
  unfold zl
  ring

theorem sR_B : BjX sR = 0 := by
  have e : BjX sR = ((BjX xstar : ℚ) : ℝ) := by
    unfold BjX
    rw [Bj_quad, Bj_quad]
    unfold schur sR
    push_cast
    ring
  rw [e, xstar_spec.2.1, Rat.cast_zero]

theorem cv_end {x : Fin 7 → ℝ} {t : ℝ} (h : BjX (zl x t) = 0) : cv x t = zl x t := by
  unfold cv
  rw [h, zero_mul, mv_self]

theorem cv_B {x : Fin 7 → ℝ} {t : ℝ} (h : kp (zl x t) ≠ 0) : BjX (cv x t) = 0 := by
  unfold cv
  rw [BjX_shift, inv_mul_cancel_right₀ h, sub_self]

theorem zl_RP (x : Fin 7 → ℝ) (i : Fin 7) : RP fun t => zl x t i := by
  have h := RP.poly (C (x i) + Polynomial.X * C (sR i - x i))
  simp only [eval_add, eval_mul, eval_C, eval_X] at h
  exact h

theorem cv_RP (x : Fin 7 → ℝ) (i : Fin 7) : RP fun t => cv x t i := by
  have z := zl_RP x
  have d1 : Dist (zl x 1) := by
    rw [zl_1]
    exact star_real.1
  have B : RP fun t => BjX (zl x t) := by
    have k := RP.mv (vec_RP z d1 (RP.const 0)) (BB UP)
    simp only [B_eval] at k
    exact k
  have κ : RP fun t => kp (zl x t) := by
    have p := (z 0).sub (z 1)
    have q := (z 0).sub (z 2)
    have k := ((p.mul p).sub (p.mul q)).add (q.mul q)
    have e : (fun t => kp (zl x t)) = _ := funext fun t => show kp (zl x t) = (zl x t 0 - zl x t 1) * (zl x t 0 - zl x t 1)
        - (zl x t 0 - zl x t 1) * (zl x t 0 - zl x t 2) + (zl x t 0 - zl x t 2) * (zl x t 0 - zl x t 2) by
      unfold kp
      ring
    rw [e]
    exact k
  have e := B.mul (κ.inv (kp_pos d1).ne')
  have o := RP.const 1
  fin_cases i
  · exact (z 0).sub e
  · exact (z 1).sub e
  · exact (z 2).sub e
  · exact o.mul (z 3)
  · exact o.mul (z 4)
  · exact o.mul (z 5)
  · exact o.mul (z 6)

/-! ### 6. 連続性 -/

theorem vec_cont {x : Fin 7 → ℝ} (hx : Dist x) (i : ℝ) : ContinuousAt (fun w : (Fin 7 → ℝ) × ℝ => vec w.1 w.2) (x, i) := by
  have c : ∀ j : Fin 7, ContinuousAt (fun w : (Fin 7 → ℝ) × ℝ => w.1 j) (x, i) := fun j => ((continuous_apply j).comp continuous_fst).continuousAt
  refine continuousAt_pi.2 fun j => ?_
  fin_cases j
  · exact (c 0).sub (c 1)
  · exact (c 0).sub (c 2)
  · exact (c 1).sub (c 2)
  · exact ((c 0).sub (c 1)).inv₀ hx.1
  · exact ((c 0).sub (c 2)).inv₀ hx.2.1
  · exact ((c 1).sub (c 2)).inv₀ hx.2.2
  · exact c 2
  · exact c 3
  · exact c 4
  · exact c 5
  · exact c 6
  · exact continuous_snd.continuousAt

theorem ev_cont {x : Fin 7 → ℝ} (hx : Dist x) (Q : MP) {j : (Fin 7 → ℝ) → ℝ} (hj : ContinuousAt j x) :
    ContinuousAt (fun y => MvPolynomial.eval (vec y (j y)) Q) x := by
  have a : ContinuousAt (fun y : Fin 7 → ℝ => vec y (j y)) x :=
    ContinuousAt.comp (g := fun w : (Fin 7 → ℝ) × ℝ => vec w.1 w.2) (f := fun y => (y, j y)) (vec_cont hx (j x)) (continuousAt_id.prod hj)
  exact ContinuousAt.comp (g := fun v => MvPolynomial.eval v Q) (MvPolynomial.continuous_eval Q).continuousAt a

theorem D_cont {x : Fin 7 → ℝ} (hx : Dist x) : ContinuousAt (fun y => Dd (pt y 0)) x := by
  have k := ev_cont hx (Dd UP) (j := fun _ => 0) continuousAt_const
  simp only [D_eval] at k
  exact k

theorem F_cont {x : Fin 7 → ℝ} (hx : Dist x) (h : Dd (pt x 0) ≠ 0) : ContinuousAt (fun y => FF (pt y 0) (Dd (pt y 0))⁻¹) x := by
  have k := ev_cont hx (FF UP (.X 11)) (j := fun y => (Dd (pt y 0))⁻¹) ((D_cont hx).inv₀ h)
  simp only [F_eval] at k
  exact k

theorem B_cont {x : Fin 7 → ℝ} (hx : Dist x) : ContinuousAt (BjX : (Fin 7 → ℝ) → ℝ) x := by
  have k := ev_cont hx (BB UP) (j := fun _ => 0) continuousAt_const
  simp only [B_eval] at k
  exact k

/-- 一般の点（定義）：λ が相異なり、D ≠ 0、終結式 ≠ 0 -/
def GenU : Set (Fin 7 → ℝ) := {y | Dist y ∧ Dd (pt y 0) ≠ 0 ∧ FF (pt y 0) (Dd (pt y 0))⁻¹ ≠ 0}

theorem Dist_open : IsOpen {y : Fin 7 → ℝ | Dist y} := by
  have o : ∀ i j : Fin 7, IsOpen {y : Fin 7 → ℝ | y i - y j ≠ 0} := fun i j => isOpen_ne.preimage ((continuous_apply i).sub (continuous_apply j))
  exact (o 0 1).inter ((o 0 2).inter (o 1 2))

/-- 定理（中）：一般の点は開 -/
theorem GenU_open : IsOpen GenU := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨h1, h2, h3⟩
  filter_upwards [Dist_open.mem_nhds h1, (D_cont h1).eventually_ne h2, (F_cont h1 h2).eventually_ne h3] with z a b c
  exact ⟨a, b, c⟩

/-- 種類：定理（重）。一般の点は、λ が相異なる B = 0 の実の点の中で稠密 -/
theorem bad_dense {x : Fin 7 → ℝ} (hx : Dist x) (hB : BjX x = 0) : x ∈ closure (GenU ∩ {y | Dist y ∧ BjX y = 0}) := by
  have c0 : cv x 0 = x := by
    rw [cv_end (by rw [zl_0, hB]), zl_0]
  have c1 : cv x 1 = sR := by
    rw [cv_end (by rw [zl_1, sR_B]), zl_1]
  have z0 : ContinuousAt (zl x) 0 := by
    refine (continuous_pi fun i => ?_).continuousAt
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hz : Dist (zl x 0) := by rwa [zl_0]
  have kc : Continuous kp := by
    unfold kp
    fun_prop
  have k0 : ContinuousAt (fun t => kp (zl x t)) 0 := ContinuousAt.comp (g := kp) kc.continuousAt z0
  have kn : kp (zl x 0) ≠ 0 := (kp_pos hz).ne'
  have ec : ContinuousAt (fun t => BjX (zl x t) * (kp (zl x t))⁻¹) 0 := (ContinuousAt.comp (g := BjX) (B_cont hz) z0).mul (k0.inv₀ kn)
  have zi : ∀ i, ContinuousAt (fun t => zl x t i) 0 := fun i => (continuous_apply i).continuousAt.comp z0
  have cc : ContinuousAt (cv x) 0 := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact (zi 0).sub ec
    · exact (zi 1).sub ec
    · exact (zi 2).sub ec
    · exact continuousAt_const.mul (zi 3)
    · exact continuousAt_const.mul (zi 4)
    · exact continuousAt_const.mul (zi 5)
    · exact continuousAt_const.mul (zi 6)
  have d1 : Dist (cv x 1) := by
    rw [c1]
    exact star_real.1
  have rD : RP fun t => Dd (pt (cv x t) 0) := by
    have k := RP.mv (vec_RP (cv_RP x) d1 (RP.const 0)) (Dd UP)
    simp only [D_eval] at k
    exact k
  have nD : Dd (pt (cv x 1) 0) ≠ 0 := by
    rw [c1]
    exact star_real.2.1
  have rF : RP fun t => FF (pt (cv x t) 0) (Dd (pt (cv x t) 0))⁻¹ := by
    have k := RP.mv (vec_RP (cv_RP x) d1 (rD.inv nD)) (FF UP (.X 11))
    simp only [F_eval] at k
    exact k
  have nF : FF (pt (cv x 1) 0) (Dd (pt (cv x 1) 0))⁻¹ ≠ 0 := by
    rw [c1]
    exact star_real.2.2
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  have U : ∀ᶠ t in 𝓝 (0 : ℝ), cv x t ∈ s ∩ {y | Dist y} ∧ kp (zl x t) ≠ 0 := by
    refine (cc.eventually ?_).and (k0.eventually_ne kn)
    rw [c0]
    exact inter_mem hs (Dist_open.mem_nhds hx)
  obtain ⟨t, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := ((infinite_of_mem_nhds (0 : ℝ) U).diff ((rD.finite nD).union (rF.finite nF))).nonempty
  exact ⟨cv x t, a1, ⟨a2, fun e => a4 (Or.inl e), fun e => a4 (Or.inr e)⟩, a2, cv_B a3⟩

/-- 種類：定理（重）。λ が相異なり D ≠ 0、FF ≠ 0 の点では、e_k B = 0（3 本）と 2 段目の 21 本の式を同時にみたす (f, E) がない -/
theorem GenU_no_solution {x : Fin 7 → ℝ} (hx : x ∈ GenU) :
    ¬ ∃ (f : Fin 4 → ℝ) (E : Fin 3 → Fin 4 → ℝ), (∀ k, Lw (pt x f) k = 0) ∧ ∀ ρ, Sys x f E ρ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  rintro ⟨f, E, hL, hS⟩
  exact (eliminant_zero h1 hS hL).elim h2 h3

universe u

/-- 種類：定理（重・主、II.5・II.4）。ℝ⁷ の開集合 U で、λ が相異なる B = 0 の実の点の中で稠密なものがあって、U の点 x では
    (1) e_k B = 0（3 本）と 2 段目の 21 本の式を同時にみたす (f, E) がない
    (2) どの C2 枠のどの実の点 φ でも、(λ, α, β, γ, η) の値は x ではない（x を通る C2 枠はない） -/
theorem ii5_generic : ∃ U : Set (Fin 7 → ℝ), IsOpen U ∧
    (∀ x : Fin 7 → ℝ, Dist x → BjX x = 0 → x ∈ closure (U ∩ {y | Dist y ∧ BjX y = 0})) ∧
    ∀ x ∈ U, (¬ ∃ (f : Fin 4 → ℝ) (E : Fin 3 → Fin 4 → ℝ), (∀ k, Lw (pt x f) k = 0) ∧ ∀ ρ, Sys x f E ρ = 0) ∧
      ∀ (R : Type u) [CommRing R] [Algebra ℚ R] (F : Frame R) (lam : Fin 3 → R), C2 F lam → ∀ φ : R →+* ℝ, xv F lam φ ≠ x := by
  refine ⟨GenU, GenU_open, fun x hx hB => bad_dense hx hB, fun x hx => ⟨GenU_no_solution hx, fun R _ _ F lam H φ e => ?_⟩⟩
  exact GenU_no_solution hx ⟨fv F lam φ, Ev F lam φ, fun k => by rw [← e]; exact L_frame H φ k, fun ρ => by rw [← e]; exact Sys_frame H φ ρ⟩

/-! ### 仮定をみたす例 -/

theorem bad_dense_nonempty : hyp% bad_dense := ⟨sR, star_real.1, sR_B, trivial⟩

theorem GenU_no_solution_nonempty : hyp% GenU_no_solution := ⟨sR, star_real, trivial⟩

theorem BjX_shift_nonempty : hyp% BjX_shift := ⟨sR, 1, trivial⟩

/-- 一般の点の集合は空でない（B = 0 の上の実の点 x* を含む） -/
theorem GenU_star : sR ∈ GenU ∩ {y | Dist y ∧ BjX y = 0} := ⟨star_real, star_real.1, sR_B⟩

end CFT.Cartan.Jet
