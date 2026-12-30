/-
  首と帽子の滑らかなつなぎ目、2 段目:厳密な首からの出発

  ℓ = 1、つなぎ目の幅を e として、長さを l = e·s、r = 1 − e² ξ(s)、W = −e ω(s) と伸ばす。
  ω(s) = ∫₀ˢ S、S は 0 → 1 の滑らかな段(s ≤ 0 で 0、s ≥ 1 で 1)。時間対称な切り口の拘束は
    r ξ'' = S² + e² ξ'²/2 + ((1 − e²ω²)²/r² − 1)/2
  となり、e = 0 では ξ'' = S²。

  定理 exists_start:T ≥ 1 ごとに e₀ > 0 があり、|e| ≤ e₀、s ≤ T でこの式の解がある。
    * s ≤ 0 では厳密な首(ξ = 0、ω = 0)
    * (e, s) について連続(e = 0 も含む)。e を止めると s < T で C^∞
    * ξ'' は S²/2 以上、2 以下。r ≥ 1/2
  定理 start_constr:e ≠ 0 なら、この (r, W) は、Λ = e(dl = e ds)として SmoothJunctionLinear の拘束 Constr をみたす。

  断り:帽子の側へのつなぎはまだ示していない。時間発展は扱わない。
-/
import CFT.Junction.SmoothJunctionLinear
import CFT.Junction.SmallSecondOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-! ### 滑らかな段 -/

/-- 滑らかな段 -/
noncomputable def st (s : ℝ) : ℝ := Real.smoothTransition s

theorem st_nonneg (s : ℝ) : 0 ≤ st s := Real.smoothTransition.nonneg s
theorem st_le (s : ℝ) : st s ≤ 1 := Real.smoothTransition.le_one s
theorem st_zero {s : ℝ} (h : s ≤ 0) : st s = 0 := Real.smoothTransition.zero_of_nonpos h
theorem st_one {s : ℝ} (h : 1 ≤ s) : st s = 1 := Real.smoothTransition.one_of_one_le h
theorem st_continuous : Continuous st := Real.smoothTransition.continuous
theorem st_contDiff : ContDiff ℝ (⊤ : ℕ∞) st := Real.smoothTransition.contDiff

theorem glue_mono {x y : ℝ} (h : x ≤ y) : expNegInvGlue x ≤ expNegInvGlue y := by
  rcases le_or_lt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y
  · have hy := hx.trans_le h
    simp only [expNegInvGlue, hx.not_le, hy.not_le, if_false]
    exact Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ hx h))

theorem st_mono {x y : ℝ} (h : x ≤ y) : st x ≤ st y := by
  have a := glue_mono h
  have b := glue_mono (show 1 - y ≤ 1 - x by linarith)
  have p := expNegInvGlue.nonneg x
  have q := expNegInvGlue.nonneg (1 - y)
  unfold st Real.smoothTransition
  rw [div_le_div_iff (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [mul_le_mul a b q (p.trans a)]

/-- ω(s) = ∫₀ˢ S -/
noncomputable def om (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, st t

theorem om_hasDeriv (s : ℝ) : HasDerivAt om (st s) s :=
  intervalIntegral.integral_hasDerivAt_right (st_continuous.intervalIntegrable _ _)
    (st_continuous.stronglyMeasurableAtFilter _ _) st_continuous.continuousAt

theorem om_continuous : Continuous om := continuous_iff_continuousAt.mpr fun s => (om_hasDeriv s).continuousAt

theorem om_contDiff : ContDiff ℝ (⊤ : ℕ∞) om :=
  contDiff_infty_iff_deriv.mpr ⟨fun s => (om_hasDeriv s).differentiableAt, by
    rw [show deriv om = st from funext fun s => (om_hasDeriv s).deriv]; exact st_contDiff⟩

theorem om_zero {s : ℝ} (h : s ≤ 0) : om s = 0 := by
  unfold om
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => st_zero ?_)]
  · simp
  · rw [uIcc_of_ge h] at ht; exact ht.2

theorem om_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ om s := intervalIntegral.integral_nonneg h fun t _ => st_nonneg t

theorem om_le {s : ℝ} (h : 0 ≤ s) : om s ≤ s * st s := by
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := st s) (f := st) (fun t ht => by
    rw [uIoc_of_le h] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (st_nonneg t)]; exact st_mono ht.2)
  rw [sub_zero, abs_of_nonneg h, Real.norm_eq_abs] at k
  exact (le_abs_self _).trans (k.trans_eq (mul_comm _ _))

/-! ### 箱の上で有界・リプシッツな関数 -/

/-- |e| ≤ 1、0 ≤ s ≤ T、0 ≤ x, y ≤ R -/
def Bx (T R e s x y : ℝ) : Prop := |e| ≤ 1 ∧ (0 ≤ s ∧ s ≤ T) ∧ (0 ≤ x ∧ x ≤ R) ∧ 0 ≤ y ∧ y ≤ R

/-- 箱の上で有界で、(x, y) についてリプシッツ -/
def LB (T R : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ e s x y x' y', Bx T R e s x y → Bx T R e s x' y' →
    |f e s x y| ≤ A ∧ |f e s x y - f e s x' y'| ≤ L * (|x - x'| + |y - y'|)

variable {T R : ℝ}

theorem LB.add {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : LB T R f) (hg : LB T R g) :
    LB T R fun e s x y => f e s x y + g e s x y := by
  obtain ⟨A, L, A0, L0, h⟩ := hf
  obtain ⟨A', L', A0', L0', h'⟩ := hg
  refine ⟨A + A', L + L', by positivity, by positivity, fun e s x y x' y' b b' => ?_⟩
  obtain ⟨p, q⟩ := h e s x y x' y' b b'
  obtain ⟨p', q'⟩ := h' e s x y x' y' b b'
  refine ⟨(abs_add _ _).trans (add_le_add p p'), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add _ _).trans (add_le_add q q')

theorem LB.mul {f g : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : LB T R f) (hg : LB T R g) :
    LB T R fun e s x y => f e s x y * g e s x y := by
  obtain ⟨A, L, A0, L0, h⟩ := hf
  obtain ⟨A', L', A0', L0', h'⟩ := hg
  refine ⟨A * A', A * L' + A' * L, by positivity, by positivity, fun e s x y x' y' b b' => ?_⟩
  obtain ⟨p, q⟩ := h e s x y x' y' b b'
  obtain ⟨p', q'⟩ := h' e s x y x' y' b b'
  have r := (h' e s x' y' x' y' b' b').1
  constructor
  · rw [abs_mul]; exact mul_le_mul p p' (abs_nonneg _) A0
  · have e1 : f e s x y * g e s x y - f e s x' y' * g e s x' y'
        = f e s x y * (g e s x y - g e s x' y') + g e s x' y' * (f e s x y - f e s x' y') := by ring
    rw [e1]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul p q' (abs_nonneg _) A0) (mul_le_mul r q (abs_nonneg _) A0')

/-- (x, y) によらない有界な関数 -/
theorem LB.const {k : ℝ → ℝ → ℝ} {A : ℝ} (A0 : 0 ≤ A) (h : ∀ e s, |e| ≤ 1 → 0 ≤ s → s ≤ T → |k e s| ≤ A) :
    LB T R fun e s _ _ => k e s :=
  ⟨A, 0, A0, le_rfl, fun e s _ _ _ _ b _ => ⟨h e s b.1 b.2.1.1 b.2.1.2, by simp⟩⟩

theorem LB.fst (R0 : 0 ≤ R) : LB T R fun _ _ x _ => x :=
  ⟨R, 1, R0, zero_le_one, fun _ _ x y x' y' b _ => ⟨by rw [abs_of_nonneg b.2.2.1.1]; exact b.2.2.1.2, by
    rw [one_mul]; exact le_add_of_nonneg_right (abs_nonneg _)⟩⟩

theorem LB.snd (R0 : 0 ≤ R) : LB T R fun _ _ _ y => y :=
  ⟨R, 1, R0, zero_le_one, fun _ _ x y x' y' b _ => ⟨by rw [abs_of_nonneg b.2.2.2.1]; exact b.2.2.2.2, by
    rw [one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)⟩⟩

/-- r を 1/2 で止めたもの -/
noncomputable def rr (e x : ℝ) : ℝ := max (1 / 2) (1 - e ^ 2 * x)

theorem rr_ge (e x : ℝ) : 1 / 2 ≤ rr e x := le_max_left _ _
theorem rr_le {e x : ℝ} (h : 0 ≤ x) : rr e x ≤ 1 :=
  max_le (by norm_num) (by linarith [mul_nonneg (sq_nonneg e) h])
theorem rr_eq {e x : ℝ} (h : e ^ 2 * x ≤ 1 / 2) : rr e x = 1 - e ^ 2 * x := max_eq_right (by linarith)

theorem LB.inv : LB T R fun e _ x _ => (rr e x)⁻¹ := by
  refine ⟨2, 4, by norm_num, by norm_num, fun e s x y x' y' b b' => ?_⟩
  have p := rr_ge e x
  have p' := rr_ge e x'
  have q : 0 < rr e x := by linarith
  have q' : 0 < rr e x' := by linarith
  have e2 : e ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one e).mpr b.1
  have d : |rr e x' - rr e x| ≤ |x - x'| := by
    rw [rr, rr, max_comm (1 / 2) (1 - e ^ 2 * x'), max_comm (1 / 2) (1 - e ^ 2 * x)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - e ^ 2 * x' - (1 - e ^ 2 * x) = e ^ 2 * (x - x') by ring, abs_mul, abs_of_nonneg (sq_nonneg e)]
    exact mul_le_of_le_one_left (abs_nonneg _) e2
  constructor
  · rw [abs_of_pos (inv_pos.mpr q)]
    exact (inv_anti₀ (by norm_num) p).trans_eq (by norm_num)
  · rw [inv_sub_inv q.ne' q'.ne', abs_div, abs_of_pos (mul_pos q q'), div_le_iff₀ (mul_pos q q')]
    have m : 1 / 4 ≤ rr e x * rr e x' := by nlinarith
    have n := abs_nonneg (y - y')
    have n' := abs_nonneg (x - x')
    nlinarith

/-- 1 − e²ω² を 0 で止めたもの -/
noncomputable def aa (e s : ℝ) : ℝ := max 0 (1 - e ^ 2 * om s ^ 2)

theorem aa_nonneg (e s : ℝ) : 0 ≤ aa e s := le_max_left _ _
theorem aa_le (e s : ℝ) : aa e s ≤ 1 := max_le zero_le_one (by linarith [mul_nonneg (sq_nonneg e) (sq_nonneg (om s))])
theorem aa_eq {e s : ℝ} (h : e ^ 2 * om s ^ 2 ≤ 1) : aa e s = 1 - e ^ 2 * om s ^ 2 := max_eq_right (by linarith)

/-! ### 右辺 -/

/-- 切り落とす前の右辺 -/
noncomputable def N0 (e s x y : ℝ) : ℝ :=
  (st s ^ 2 * x + y * y * (1 / 2) + (x + -om s ^ 2) * (aa e s * ((rr e x)⁻¹ * (rr e x)⁻¹) + (rr e x)⁻¹) * (1 / 2)) * (rr e x)⁻¹

/-- ξ'' = S² + e² N。s ≥ T + 1 で 0 になるように切り落とす -/
noncomputable def NN (T e s x y : ℝ) : ℝ := st (T + 1 - s) * N0 e s x y

theorem om_sq_le {s : ℝ} (h : 0 ≤ s) (hT : s ≤ T) : om s ^ 2 ≤ T ^ 2 * st s ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (om_nonneg h) ((om_le h).trans (mul_le_mul_of_nonneg_right hT (st_nonneg s))) 2

theorem N0_LB (R0 : 0 ≤ R) : LB T R N0 := by
  have k1 : LB T R fun _ s _ _ => st s ^ 2 := LB.const zero_le_one fun _ s _ _ _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (st_nonneg s) (st_le s)
  have k2 : LB T R fun _ _ _ _ => (1 / 2 : ℝ) := LB.const (A := 1 / 2) (by norm_num) fun _ _ _ _ _ => by
    rw [abs_of_pos (by norm_num)]
  have k3 : LB T R fun _ s _ _ => -om s ^ 2 := LB.const (sq_nonneg T) fun _ s _ h0 h1 => by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact (om_sq_le h0 h1).trans (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (st_nonneg s) (st_le s)))
  have k4 : LB T R fun e s _ _ => aa e s := LB.const zero_le_one fun e s _ _ _ => by
    rw [abs_of_nonneg (aa_nonneg e s)]; exact aa_le e s
  have i : LB T R fun e _ x _ => (rr e x)⁻¹ := LB.inv
  exact (((k1.mul (LB.fst R0)).add (((LB.snd R0).mul (LB.snd R0)).mul k2)).add
    ((((LB.fst R0).add k3).mul ((k4.mul (i.mul i)).add i)).mul k2)).mul i

theorem NN_LB (R0 : 0 ≤ R) {T' : ℝ} : LB T R (NN T') :=
  (LB.const (k := fun _ s => st (T' + 1 - s)) zero_le_one fun _ s _ _ _ => by
    rw [abs_of_nonneg (st_nonneg _)]; exact st_le _).mul (N0_LB R0)

theorem N0_lower {e s x y : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) (hx : 0 ≤ x) : -(8 * T ^ 2 * st s ^ 2) ≤ N0 e s x y := by
  have o := om_sq_le hs hT
  have o0 := sq_nonneg (om s)
  have p := rr_ge e x
  have q : 0 < rr e x := by linarith
  have i0 : 0 < (rr e x)⁻¹ := inv_pos.mpr q
  have i2 : (rr e x)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) p).trans_eq (by norm_num)
  have a0 := aa_nonneg e s
  have a1 := aa_le e s
  have t0 := sq_nonneg (st s)
  rw [show 8 * T ^ 2 * st s ^ 2 = 8 * (T ^ 2 * st s ^ 2) by ring]
  unfold N0
  generalize (rr e x)⁻¹ = i at *
  have q0 : 0 ≤ aa e s * (i * i) + i := by positivity
  have q1 : aa e s * (i * i) + i ≤ 6 := by nlinarith [mul_le_mul i2 i2 i0.le zero_le_two, mul_nonneg i0.le i0.le]
  generalize aa e s * (i * i) + i = k at *
  generalize om s ^ 2 = w at *
  generalize T ^ 2 * st s ^ 2 = z at *
  have h1 : -(w * k * (1 / 2)) ≤ st s ^ 2 * x + y * y * (1 / 2) + (x + -w) * k * (1 / 2) := by
    nlinarith [mul_nonneg t0 hx, mul_self_nonneg y, mul_nonneg hx q0]
  have h2 : w * k * (1 / 2) * i ≤ 6 * w := by
    have := mul_le_mul q1 i2 i0.le (by norm_num : (0:ℝ) ≤ 6)
    nlinarith [mul_le_mul_of_nonneg_left this o0]
  nlinarith [mul_le_mul_of_nonneg_right h1 i0.le]

theorem NN_continuous : Continuous fun q : ℝ × ℝ × ℝ × ℝ => NN T q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have ce : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.1 := continuous_fst
  have cs : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
  have cx : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cy : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have i : Continuous fun q : ℝ × ℝ × ℝ × ℝ => (rr q.1 q.2.2.1)⁻¹ :=
    (continuous_const.max (continuous_const.sub ((ce.pow 2).mul cx))).inv₀ fun q => by
      have := rr_ge q.1 q.2.2.1
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)
  have o : Continuous fun q : ℝ × ℝ × ℝ × ℝ => om q.2.1 := om_continuous.comp cs
  have a : Continuous fun q : ℝ × ℝ × ℝ × ℝ => aa q.1 q.2.1 :=
    continuous_const.max (continuous_const.sub ((ce.pow 2).mul (o.pow 2)))
  have t : Continuous fun q : ℝ × ℝ × ℝ × ℝ => st q.2.1 := st_continuous.comp cs
  have c : Continuous fun q : ℝ × ℝ × ℝ × ℝ => st (T + 1 - q.2.1) := st_continuous.comp (continuous_const.sub cs)
  exact c.mul (((((t.pow 2).mul cx).add ((cy.mul cy).mul continuous_const)).add
    (((cx.add (o.pow 2).neg).mul ((a.mul (i.mul i)).add i)).mul continuous_const)).mul i)

/-- 切り落としが効かない範囲では、ξ'' = S² + e²N は拘束の式 -/
theorem rhs_eq {e s x y g : ℝ} (hs : s ≤ T) (h1 : e ^ 2 * x ≤ 1 / 2) (h2 : e ^ 2 * om s ^ 2 ≤ 1)
    (hg : g = st s ^ 2 + e ^ 2 * NN T e s x y) :
    (1 - e ^ 2 * x) * g = st s ^ 2 + e ^ 2 * y ^ 2 / 2 + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * x) ^ 2 - 1) / 2 := by
  have p : (1 - e ^ 2 * x) ≠ 0 := by intro h; linarith
  rw [hg]
  unfold NN N0
  rw [st_one (by linarith : 1 ≤ T + 1 - s), rr_eq h1, aa_eq h2]
  field_simp
  ring

/-! ### 出発の解 -/

/-- 厳密な首からの出発 -/
theorem exists_start (hT : 1 ≤ T) :
    ∃ e0, 0 < e0 ∧ e0 ≤ 1 ∧ ∃ g : ℝ → ℝ → ℝ, (Continuous fun q : ℝ × ℝ => g q.1 q.2) ∧
      (∀ e s, st s ^ 2 / 2 ≤ g e s ∧ g e s ≤ 2) ∧ (∀ e, ∀ s ≤ 0, g e s = 0) ∧ (∀ s, g 0 s = st s ^ 2) ∧
      ∀ e, |e| ≤ e0 → ∀ s ≤ T, 1 / 2 ≤ 1 - e ^ 2 * I2 g e s ∧
        (1 - e ^ 2 * I2 g e s) * g e s = st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2
          + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * I2 g e s) ^ 2 - 1) / 2 := by
  have T1 : 1 ≤ T + 1 := by linarith
  have R0 : 0 ≤ (1 + 1) * (T + 1) * (T + 1) := by positivity
  obtain ⟨A, L, A0, L0, hAL⟩ := NN_LB (T := T + 1) R0 (T' := T)
  have hb : ∀ s, st s ^ 2 ≤ 1 := fun s => pow_le_one₀ (st_nonneg s) (st_le s)
  obtain ⟨e1, e1p, e11, g, gc, g1, g2, g3, g4⟩ := exists_small (h := fun s => st s ^ 2) (N := NN T) (T := T + 1) (C := 1)
    (B := A + 8 * (T + 1) ^ 2) (L := L) T1 (by positivity) L0 (st_continuous.pow 2) (fun s => sq_nonneg _) hb
    (fun s hs => by simp [st_zero hs]) NN_continuous (fun e s hs => by simp [NN, N0, om_zero hs])
    (fun e s x y hs => by simp [NN, st_zero (by linarith : T + 1 - s ≤ 0)]) rfl
    (fun e s x y he h0 h1 x0 x1 y0 y1 => by
      have k := (hAL e s x y x y ⟨he, ⟨h0, h1⟩, ⟨x0, x1⟩, y0, y1⟩ ⟨he, ⟨h0, h1⟩, ⟨x0, x1⟩, y0, y1⟩).1
      refine ⟨k.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
      have l := N0_lower (e := e) (y := y) h0 h1 x0
      have c0 := st_nonneg (T + 1 - s)
      have c1 := st_le (T + 1 - s)
      have z : 0 ≤ 8 * (T + 1) ^ 2 * st s ^ 2 := by positivity
      have z' : 0 ≤ A * st s ^ 2 := by positivity
      have m := mul_le_mul_of_nonneg_left l c0
      have m' := mul_le_mul_of_nonneg_right c1 z
      show -((A + 8 * (T + 1) ^ 2) * st s ^ 2) ≤ st (T + 1 - s) * N0 e s x y
      nlinarith)
    (fun e s x y x' y' he h0 h1 x0 x1 y0 y1 x0' x1' y0' y1' =>
      (hAL e s x y x' y' ⟨he, ⟨h0, h1⟩, ⟨x0, x1⟩, y0, y1⟩ ⟨he, ⟨h0, h1⟩, ⟨x0', x1'⟩, y0', y1'⟩).2)
  have z : Continuous fun q : ℝ × ℝ => (fun _ _ : ℝ => (0 : ℝ)) q.1 q.2 := continuous_const
  have x1 : ∀ e s, 0 ≤ s → s ≤ T → I2 g e s ≤ 2 * (T + 1) ^ 2 := by
    intro e s h0 h1
    have k := I2_sub (g' := fun _ _ => 0) gc z (e := e) (D := 2) (T := T + 1) zero_le_two h0 (by linarith) fun t _ _ => by
      show |g e t - 0| ≤ 2
      rw [sub_zero, abs_of_nonneg ((by positivity : 0 ≤ st t ^ 2 / 2).trans (g1 e t))]
      exact (g2 e t).trans_eq (by norm_num)
    have z2 : I2 (fun _ _ : ℝ => (0 : ℝ)) e s = 0 := by simp [I2, I1]
    rw [z2, sub_zero] at k
    exact (le_abs_self _).trans (k.trans_eq (by ring))
  refine ⟨min e1 (1 / (2 * (T + 1))), lt_min e1p (by positivity), (min_le_left _ _).trans e11, g, gc,
    fun e s => ⟨g1 e s, (g2 e s).trans_eq (by norm_num)⟩, g3, fun s => ?_, fun e he s hs => ?_⟩
  · have := g4 0 (by simpa using e1p.le) s
    simpa using this
  have he1 := he.trans (min_le_left _ _)
  have he2 := he.trans (min_le_right _ _)
  have q : e ^ 2 * (T + 1) ^ 2 ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity)).mp he2
    have p : |e| * (T + 1) ≤ 1 / 2 := by linarith
    calc e ^ 2 * (T + 1) ^ 2 = (|e| * (T + 1)) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) p 2
      _ = 1 / 4 := by norm_num
  have h12 : e ^ 2 * I2 g e s ≤ 1 / 2 ∧ e ^ 2 * om s ^ 2 ≤ 1 := by
    rcases le_total s 0 with h | h
    · rw [I2_zero (g3 e) h, om_zero h]; constructor <;> norm_num
    · have a := mul_le_mul_of_nonneg_left (x1 e s h hs) (sq_nonneg e)
      have b := (om_sq_le h (hs.trans (by linarith : T ≤ T + 1))).trans
        (mul_le_of_le_one_right (sq_nonneg _) (hb s))
      have b' := mul_le_mul_of_nonneg_left b (sq_nonneg e)
      constructor <;> linarith
  exact ⟨by linarith [h12.1], rhs_eq hs h12.1 h12.2 (g4 e he1 s)⟩

/-- e を止めると、解は s < T で C^∞ -/
theorem start_smooth {g : ℝ → ℝ → ℝ} (gc : Continuous fun q : ℝ × ℝ => g q.1 q.2) {e : ℝ}
    (h : ∀ s ≤ T, 1 / 2 ≤ 1 - e ^ 2 * I2 g e s ∧
        (1 - e ^ 2 * I2 g e s) * g e s = st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2
          + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * I2 g e s) ^ 2 - 1) / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (I2 g e) (Iio T) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (I1 g e) (Iio T) := by
  have step : ∀ (n : ℕ) (f f' : ℝ → ℝ), (∀ s, HasDerivAt f (f' s) s) → ContDiffOn ℝ n f' (Iio T) →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Iio T) := by
    intro n f f' hf hn
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : WithTop ℕ∞)) isOpen_Iio).mpr
      ⟨fun s _ => (hf s).differentiableAt.differentiableWithinAt, fun k => absurd k (WithTop.natCast_ne_top n), ?_⟩
    rw [show deriv f = f' from funext fun s => (hf s).deriv]; exact hn
  have key : ∀ n : ℕ, ContDiffOn ℝ n (I2 g e) (Iio T) ∧ ContDiffOn ℝ n (I1 g e) (Iio T) := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr (slice (I2_continuous gc) e).continuousOn,
        contDiffOn_zero.mpr (slice (I1_continuous gc) e).continuousOn⟩
    | succ n ih =>
      obtain ⟨a, b⟩ := ih
      refine ⟨step n _ _ (I2_hasDeriv gc e) b, step n _ _ (I1_hasDeriv gc e) ?_⟩
      have c1 : ContDiffOn ℝ n st (Iio T) := (contDiff_infty.mp st_contDiff n).contDiffOn
      have c2 : ContDiffOn ℝ n om (Iio T) := (contDiff_infty.mp om_contDiff n).contDiffOn
      have r : ContDiffOn ℝ n (fun s => 1 - e ^ 2 * I2 g e s) (Iio T) := contDiffOn_const.sub (contDiffOn_const.mul a)
      have r0 : ∀ s ∈ Iio T, 1 - e ^ 2 * I2 g e s ≠ 0 := fun s hs => by
        have := (h s (le_of_lt hs)).1
        intro k; linarith
      have w : ContDiffOn ℝ n (fun s => (1 - e ^ 2 * om s ^ 2) ^ 2) (Iio T) :=
        (contDiffOn_const.sub (contDiffOn_const.mul (c2.pow 2))).pow 2
      have G : ContDiffOn ℝ n (fun s => (st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2
          + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * I2 g e s) ^ 2 - 1) / 2) / (1 - e ^ 2 * I2 g e s)) (Iio T) :=
        ((c1.pow 2).add ((contDiffOn_const.mul (b.pow 2)).div_const 2)).add
          (((w.div (r.pow 2) fun s hs => pow_ne_zero 2 (r0 s hs)).sub contDiffOn_const).div_const 2) |>.div r r0
      refine G.congr ?_
      intro s hs
      exact (eq_div_iff (r0 s hs)).mpr ((mul_comm _ _).trans (h s (le_of_lt hs)).2)
  exact ⟨contDiffOn_infty.mpr fun n => (key n).1, contDiffOn_infty.mpr fun n => (key n).2⟩

/-- 出発の解は、dl = e ds として、切り口の拘束をみたす -/
theorem start_constr {g : ℝ → ℝ → ℝ} (gc : Continuous fun q : ℝ × ℝ => g q.1 q.2) {e s : ℝ} (e0 : e ≠ 0)
    (h1 : 1 / 2 ≤ 1 - e ^ 2 * I2 g e s)
    (h2 : (1 - e ^ 2 * I2 g e s) * g e s = st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2
          + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * I2 g e s) ^ 2 - 1) / 2) :
    Constr 1 (fun _ => e) (fun s => 1 - e ^ 2 * I2 g e s) (fun s => -(e * om s)) s := by
  have d1 : ∀ s, HasDerivAt (fun s => 1 - e ^ 2 * I2 g e s) (-(e ^ 2 * I1 g e s)) s := fun s =>
    ((I2_hasDeriv gc e s).const_mul (e ^ 2)).const_sub 1
  have d2 : HasDerivAt (fun s => -(e ^ 2 * I1 g e s) / e) (-(e ^ 2 * g e s) / e) s :=
    (((I1_hasDeriv gc e s).const_mul (e ^ 2)).neg).div_const e
  have d3 : HasDerivAt (fun s => -(e * om s)) (-(e * st s)) s := ((om_hasDeriv s).const_mul e).neg
  unfold Constr
  rw [show (fun y => deriv (fun s => 1 - e ^ 2 * I2 g e s) y / e) = fun y => -(e ^ 2 * I1 g e y) / e from
    funext fun y => by rw [(d1 y).deriv], d2.deriv, d3.deriv, (d1 s).deriv]
  beta_reduce
  generalize I2 g e s = x at *
  have r0 : 1 - e ^ 2 * x ≠ 0 := by intro k; linarith
  have t1 : (1 - e ^ 2 * x) * (-(e ^ 2 * g e s) / e / e) = -((1 - e ^ 2 * x) * g e s) := by field_simp; ring
  have t2 : (-(e ^ 2 * I1 g e s) / e) ^ 2 = e ^ 2 * I1 g e s ^ 2 := by field_simp; ring
  have t3 : (-(e * st s) / e) ^ 2 = st s ^ 2 := by field_simp; ring
  rw [t1, t2, t3, h2]
  field_simp
  ring

end CFT.SmoothJunction
