/-
  VI.6：首の軌道の空間の接空間と、簡約したシンプレクティック形式 σ。

  平衡点 (0, ℓ, 0, 0) の外で、w = (ρ − S) + 2iJ（`OrbitPlane`）について
  * 拘束 dh = 0 をみたすベクトルは、すべて拘束面の中の曲線の速度（`tangent_curve`）
  * dh = 0 のベクトルの上で (d Re w, d Im w) は ℝ² の全体をとり、核は流れの方向だけ（`reduced_tangent`）。
    だから dw は「面の接空間/流れの方向」から ℝ² への線形同型
  * ω は ℂ∖{0} の面積形式 σ d(Im w)∧d(Re w) の引き戻しで、 σ(w) = c/(2|w|√(ℓ² + (|w| + Re w)/2)) は w ≠ 0 で滑らかで正（`reduced_area`）
  K > K₀ の部分の軌道の空間は (K, T) で半平面 K > K₀ に同相で（`half_plane_homeo`）、そこでは ω = dT∧dK（`symp_forms`）。
-/
import CFT.Quantum.OrbitPlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.NeckOrbit

open Real Set Filter Topology CFT.AlphaVI CFT.AlphaCompleteA

set_option maxHeartbeats 1000000

variable {c l : ℝ}

/-- d(Re w)(v)（定義） -/
noncomputable def dU (c l : ℝ) (z v : Pt) : ℝ := 2 * iB c l z * dB c l z v - dS c z v
/-- d(Im w)(v)（定義） -/
noncomputable def dV (c l : ℝ) (z v : Pt) : ℝ := 2 * dJ c l z v
/-- s·v + t·w（定義） -/
def comb (s : ℝ) (v : Pt) (t : ℝ) (w : Pt) : Pt := ⟨s * v.a + t * w.a, s * v.b + t * w.b, s * v.pa + t * w.pa, s * v.pb + t * w.pb⟩
/-- 流れの速度 (∂H/∂p_a, ∂H/∂p_b, −∂H/∂a, −∂H/∂b)（定義） -/
noncomputable def flow (c l : ℝ) (z : Pt) : Pt := ⟨Hpa z.a z.b z.pa z.pb c, Hpb z.b z.pa c, -Ha z.b z.pa c l, -Hb z.a z.b z.pa z.pb c l⟩
/-- 簡約した面積形式の密度（定義） -/
noncomputable def sg (c l : ℝ) (w : ℂ) : ℝ := c / (2 * ‖w‖ * √(l ^ 2 + (‖w‖ + w.re) / 2))

theorem lin_dh (z v w : Pt) (s t : ℝ) : dh c l z (comb s v t w) = s * dh c l z v + t * dh c l z w := by
  unfold dh comb
  ring
theorem lin_dU (z v w : Pt) (s t : ℝ) : dU c l z (comb s v t w) = s * dU c l z v + t * dU c l z w := by
  unfold dU dB dS comb
  ring
theorem lin_dV (z v w : Pt) (s t : ℝ) : dV c l z (comb s v t w) = s * dV c l z v + t * dV c l z w := by
  unfold dV dJ comb
  ring
theorem lin_symp (u v w : Pt) (s t : ℝ) : symp u (comb s v t w) = s * symp u v + t * symp u w := by
  unfold symp comb
  ring

/-- 補題（中）：拘束面の条件 -/
theorem surf_of_hn (hc : 0 < c) {a b P Q : ℝ} (hb : 0 < b) (h : a * P ^ 2 - 2 * P * Q * b - a * (b ^ 2 - l ^ 2) = 0) :
    Surf c l ⟨a, b, 2 * c * P, 2 * c * Q⟩ := by
  refine ⟨hb, ?_⟩
  have k : Hfun a b (2 * c * P) (2 * c * Q) c l = c / b ^ 2 * (a * P ^ 2 - 2 * P * Q * b - a * (b ^ 2 - l ^ 2)) := by
    have := hc.ne'
    have := hb.ne'
    unfold Hfun
    field_simp
    ring
  exact k.trans (by rw [h, mul_zero])

theorem base_out (hc : 0 < c) (hl : 0 < l) {z : Pt} (hb : 0 < z.b) (h0 : z ≠ ⟨0, l, 0, 0⟩)
    (h1 : (z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2 = 0) (h2 : z.pa / (2 * c) * z.b = 0) :
    z.pa / (2 * c) = 0 ∧ z.b = l ∧ 0 < z.a ^ 2 + (z.pb / (2 * c)) ^ 2 := by
  have P0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
  have a0 : z.pa = 0 := (div_eq_zero_iff.1 P0).resolve_right (by positivity)
  rw [P0] at h1
  have bl : z.b = l := by
    have f : (l - z.b) * (l + z.b) = 0 := by linarith
    rcases mul_eq_zero.1 f with g | g <;> linarith
  refine ⟨P0, bl, lt_of_le_of_ne (by positivity) fun e => h0 ?_⟩
  have q1 := sq_nonneg z.a
  have q2 := sq_nonneg (z.pb / (2 * c))
  have g1 : z.a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have g : z.pb / (2 * c) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have g2 : z.pb = 0 := (div_eq_zero_iff.1 g).resolve_right (by positivity)
  have e : z = ⟨z.a, z.b, z.pa, z.pb⟩ := rfl
  exact e.trans (by rw [g1, bl, a0, g2])

/-! ### 接ベクトルは曲線の速度 -/

theorem lin_deriv (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 :=
  (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x).congr_deriv (one_mul y)

/-- 定理（重）：平衡点の外では、dh(v) = 0 のベクトルは拘束面の中の曲線の速度 -/
theorem tangent_curve (hc : 0 < c) (hl : 0 < l) {z v : Pt} (h : Surf c l z) (h0 : z ≠ ⟨0, l, 0, 0⟩) (hv : dh c l z v = 0) :
    ∃ γ : ℝ → Pt, γ 0 = z ∧ Vel γ v ∧ ∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ t) := by
  have hn := hn_zero hc h
  have hb := h.b
  have bo := base_out hc hl hb h0
  have c0 := hc.ne'
  have e2 : ∀ x : ℝ, 2 * c * (x / (2 * c)) = x := fun x => by field_simp
  have ez : z = ⟨z.a, z.b, 2 * c * (z.pa / (2 * c)), 2 * c * (z.pb / (2 * c))⟩ := by rw [e2, e2]
  have ep := e2 v.pa
  have eq := e2 v.pb
  unfold dh at hv
  generalize z.pa / (2 * c) = P at *
  generalize z.pb / (2 * c) = Q at *
  generalize v.pa / (2 * c) = p at *
  generalize v.pb / (2 * c) = q at *
  by_cases k : (P ^ 2 - z.b ^ 2 + l ^ 2) ^ 2 + (2 * P * z.b) ^ 2 = 0
  · have k1 := sq_nonneg (P ^ 2 - z.b ^ 2 + l ^ 2)
    have k2 := sq_nonneg (2 * P * z.b)
    have g1 : P ^ 2 - z.b ^ 2 + l ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have g2 : 2 * P * z.b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    obtain ⟨P0, bl, n⟩ := bo g1 (by linarith)
    rw [P0, bl] at hv
    have r : z.a * v.b = -(Q * p) := mul_left_cancel₀ (mul_ne_zero two_ne_zero hl.ne') (by linear_combination -hv)
    set μ := (p * z.a - v.b * Q) / (z.a ^ 2 + Q ^ 2) with hμ
    have m1 : μ * z.a = p := by
      rw [hμ, div_mul_eq_mul_div, div_eq_iff n.ne']
      linear_combination (-Q) * r
    have m2 : -(μ * Q) = v.b := by
      rw [hμ, div_mul_eq_mul_div, ← neg_div, div_eq_iff n.ne']
      linear_combination (-z.a) * r
    have dA := lin_deriv z.a v.a
    have dQ := lin_deriv Q q
    have dm : HasDerivAt (fun t : ℝ => t * μ) μ 0 := ((hasDerivAt_id' (0 : ℝ)).mul_const μ).congr_deriv (one_mul μ)
    have dx : HasDerivAt (fun t : ℝ => t * μ * (z.a + t * v.a)) p 0 := (dm.mul dA).congr_deriv (by rw [← m1]; ring)
    have dy : HasDerivAt (fun t : ℝ => t * μ * (Q + t * q)) (-v.b) 0 := (dm.mul dQ).congr_deriv (by rw [← m2]; ring)
    have du : HasDerivAt (fun t : ℝ => l ^ 2 + (t * μ * (z.a + t * v.a)) ^ 2 + (t * μ * (Q + t * q)) ^ 2) 0 0 :=
      (((dx.pow 2).const_add (l ^ 2)).add (dy.pow 2)).congr_deriv (by
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        ring)
    have l2 : 0 < l ^ 2 := by positivity
    have ds := du.sqrt (by
      have := sq_nonneg ((0 : ℝ) * μ * (z.a + 0 * v.a))
      have := sq_nonneg ((0 : ℝ) * μ * (Q + 0 * q))
      linarith)
    refine ⟨fun t => ⟨z.a + t * v.a, √(l ^ 2 + (t * μ * (z.a + t * v.a)) ^ 2 + (t * μ * (Q + t * q)) ^ 2) - t * μ * (Q + t * q),
      2 * c * (t * μ * (z.a + t * v.a)), 2 * c * (Q + t * q)⟩, ?_, ⟨dA, (ds.sub dy).congr_deriv (by rw [zero_div]; ring),
        (dx.const_mul (2 * c)).congr_deriv ep, (dQ.const_mul (2 * c)).congr_deriv eq⟩, Eventually.of_forall fun t => ?_⟩
    · have s : √(l ^ 2 + ((0 : ℝ) * μ * (z.a + 0 * v.a)) ^ 2 + ((0 : ℝ) * μ * (Q + 0 * q)) ^ 2) = l := by
        rw [show l ^ 2 + ((0 : ℝ) * μ * (z.a + 0 * v.a)) ^ 2 + ((0 : ℝ) * μ * (Q + 0 * q)) ^ 2 = l ^ 2 by ring, Real.sqrt_sq hl.le]
      refine Eq.trans ?_ ez.symm
      beta_reduce
      rw [s, P0, bl]
      simp
    · have u0 : 0 ≤ l ^ 2 + (t * μ * (z.a + t * v.a)) ^ 2 + (t * μ * (Q + t * q)) ^ 2 := by positivity
      have s := Real.sq_sqrt u0
      refine surf_of_hn hc (sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)) ?_
      · have := sq_nonneg (t * μ * (z.a + t * v.a))
        linarith
      · generalize √(l ^ 2 + (t * μ * (z.a + t * v.a)) ^ 2 + (t * μ * (Q + t * q)) ^ 2) = B at *
        linear_combination (-(z.a + t * v.a)) * s
  · set al := P ^ 2 - z.b ^ 2 + l ^ 2 with hal
    set be := 2 * P * z.b with hbe
    set L := (z.a * be + Q * al) / (al ^ 2 + be ^ 2) with hL
    have hn' : z.a * al = Q * be := by
      rw [hal, hbe]
      linear_combination hn
    have L1 : L * be = z.a := by
      rw [hL, div_mul_eq_mul_div, div_eq_iff k]
      linear_combination (-al) * hn'
    have L2 : L * al = Q := by
      rw [hL, div_mul_eq_mul_div, div_eq_iff k]
      linear_combination be * hn'
    set al' := 2 * P * p - 2 * z.b * v.b with hal'
    set be' := 2 * (p * z.b + P * v.b) with hbe'
    have hv' : (v.a - L * be') * al = (q - L * al') * be := by
      have e : v.a * al + z.a * al' - q * be - Q * be' = 0 := by
        rw [hal, hbe, hal', hbe']
        linear_combination hv
      rw [← L1, ← L2] at e
      linear_combination e
    set N := ((v.a - L * be') * be + (q - L * al') * al) / (al ^ 2 + be ^ 2) with hN
    have N1 : N * be = v.a - L * be' := by
      rw [hN, div_mul_eq_mul_div, div_eq_iff k]
      linear_combination (-al) * hv'
    have N2 : N * al = q - L * al' := by
      rw [hN, div_mul_eq_mul_div, div_eq_iff k]
      linear_combination be * hv'
    have db := lin_deriv z.b v.b
    have dP := lin_deriv P p
    have dL := lin_deriv L N
    have dbe : HasDerivAt (fun t : ℝ => 2 * (P + t * p) * (z.b + t * v.b)) be' 0 :=
      ((dP.const_mul 2).mul db).congr_deriv (by rw [hbe']; ring)
    have dal : HasDerivAt (fun t : ℝ => (P + t * p) ^ 2 - (z.b + t * v.b) ^ 2 + l ^ 2) al' 0 :=
      (((dP.pow 2).sub (db.pow 2)).add_const (l ^ 2)).congr_deriv (by
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        rw [hal']
        ring)
    refine ⟨fun t => ⟨(L + t * N) * (2 * (P + t * p) * (z.b + t * v.b)), z.b + t * v.b, 2 * c * (P + t * p),
      2 * c * ((L + t * N) * ((P + t * p) ^ 2 - (z.b + t * v.b) ^ 2 + l ^ 2))⟩, ?_, ⟨(dL.mul dbe).congr_deriv ?_, db,
        (dP.const_mul (2 * c)).congr_deriv ep, ((dL.mul dal).const_mul (2 * c)).congr_deriv ?_⟩, ?_⟩
    · beta_reduce
      simp only [zero_mul, add_zero]
      rw [← hbe, ← hal, L1, L2]
      exact ez.symm
    · simp only [zero_mul, add_zero]
      rw [← hbe, N1]
      ring
    · simp only [zero_mul, add_zero]
      rw [← hal, N2, ← eq]
      ring
    · have o : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < z.b + t * v.b := db.continuousAt.eventually (lt_mem_nhds (by simpa using hb))
      filter_upwards [o] with t ht
      refine surf_of_hn hc ht ?_
      ring

/-! ### 面積形式と接空間 -/

/-- 定理（重）：ω は ℂ∖{0} の面積形式 σ d(Im w)∧d(Re w) の引き戻し。σ は w ≠ 0 で滑らかで正 -/
theorem reduced_area (hc : 0 < c) (hl : 0 < l) :
    (∀ z v w : Pt, Surf c l z → z ≠ ⟨0, l, 0, 0⟩ → dh c l z v = 0 → dh c l z w = 0 →
      symp v w = sg c l (wm c l z) * (dV c l z v * dU c l z w - dV c l z w * dU c l z v)) ∧
    (∀ w : ℂ, w ≠ 0 → 0 < sg c l w) ∧ ContDiffOn ℝ ⊤ (sg c l) {0}ᶜ := by
  have l2 : 0 < l ^ 2 := by positivity
  have p : ∀ w : ℂ, 0 < l ^ 2 + (‖w‖ + w.re) / 2 := fun w => by
    have n := abs_le.1 (Complex.abs_re_le_abs w)
    rw [← Complex.norm_eq_abs] at n
    linarith
  refine ⟨fun z v w h h0 hv hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have k := (symp_plane hc hl).1 z v w h hv hw
    have n : ‖wm c l z‖ ≠ 0 := norm_ne_zero_iff.2 fun g => h0 (((wm_form hc hl).2 h).1 g)
    have b := (iB_ge (l := l) hc h.b).1
    have b0 : iB c l z ≠ 0 := by linarith
    have s : √(l ^ 2 + (‖wm c l z‖ + (wm c l z).re) / 2) = iB c l z := by
      have r : (wm c l z).re = iB c l z ^ 2 - l ^ 2 - iS c z := rfl
      rw [wm_norm hc hl h, r, show l ^ 2 + (iB c l z ^ 2 - l ^ 2 + iS c z + (iB c l z ^ 2 - l ^ 2 - iS c z)) / 2 = iB c l z ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    unfold sg dU dV
    rw [s, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero n) b0)]
    linear_combination 2 * k
  · have := norm_pos_iff.2 hw
    have := Real.sqrt_pos.2 (p w)
    unfold sg
    positivity
  · have w0 : w ≠ 0 := hw
    have n : ContDiffAt ℝ ⊤ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ w0
    have r : ContDiffAt ℝ ⊤ (fun w : ℂ => w.re) w := Complex.reCLM.contDiff.contDiffAt
    refine ContDiffAt.contDiffWithinAt ?_
    unfold sg
    refine contDiffAt_const.div ((contDiffAt_const.mul n).mul ((contDiffAt_const.add ((n.add r).div_const 2)).sqrt (p w).ne')) ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 w0)) (Real.sqrt_pos.2 (p w)).ne'

/-- 補題（重）：流れの速度は拘束の Hamilton ベクトル：ω(flow, w) = (c/b²) dh(w) -/
theorem flow_symp (hc : 0 < c) {z : Pt} (h : Surf c l z) (w : Pt) : symp (flow c l z) w = c / z.b ^ 2 * dh c l z w := by
  have hn := hn_zero hc h
  have c0 := hc.ne'
  have b0 := h.b.ne'
  refine sub_eq_zero.1 (Eq.trans (b := -(2 * c / z.b ^ 3) * w.b * (z.a * (z.pa / (2 * c)) ^ 2 - 2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) * z.b
    - z.a * (z.b ^ 2 - l ^ 2))) ?_ (by rw [hn, mul_zero]))
  unfold symp flow Hpa Hpb Ha Hb dh
  field_simp
  ring

/-- 定理（重）：平衡点の外では、dh = 0 のベクトルの上で (d Re w, d Im w) は ℝ² の全体をとり、核は流れの方向だけ -/
theorem reduced_tangent (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : Surf c l z) (h0 : z ≠ ⟨0, l, 0, 0⟩) :
    (∀ x y : ℝ, ∃ v, dh c l z v = 0 ∧ dU c l z v = x ∧ dV c l z v = y) ∧
    ∀ v, (dh c l z v = 0 ∧ dU c l z v = 0 ∧ dV c l z v = 0) ↔ ∃ s : ℝ, v = comb s (flow c l z) 0 (flow c l z) := by
  have sj : ∀ x y : ℝ, ∃ v, dh c l z v = 0 ∧ dU c l z v = x ∧ dV c l z v = y := by
    intro x y
    obtain ⟨v, w, hv, hw, -, D⟩ := symp_nondeg hc hl h h0
    have D' : dV c l z v * dU c l z w - dV c l z w * dU c l z v ≠ 0 := D
    refine ⟨comb ((y * dU c l z w - x * dV c l z w) / (dV c l z v * dU c l z w - dV c l z w * dU c l z v)) v
      ((x * dV c l z v - y * dU c l z v) / (dV c l z v * dU c l z w - dV c l z w * dU c l z v)) w, ?_, ?_, ?_⟩
    · rw [lin_dh, hv, hw]
      ring
    · rw [lin_dU]
      field_simp
      ring
    · rw [lin_dV]
      field_simp
      ring
  refine ⟨sj, fun v => ⟨fun ⟨hv, u0, v0⟩ => ?_, ?_⟩⟩
  · have F := flow_symp hc h
    have κ : c / z.b ^ 2 ≠ 0 := div_ne_zero hc.ne' (pow_ne_zero 2 h.b.ne')
    have vk : ∀ w, dh c l z w = 0 → symp v w = 0 := fun w hw => by
      rw [(reduced_area hc hl).1 z v w h h0 hv hw, u0, v0]
      ring
    generalize flow c l z = f at *
    have N : f.a ^ 2 + f.b ^ 2 + f.pa ^ 2 + f.pb ^ 2 ≠ 0 := by
      intro e
      have q1 := sq_nonneg f.a
      have q2 := sq_nonneg f.b
      have q3 := sq_nonneg f.pa
      have q4 := sq_nonneg f.pb
      have f1 : f.a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have f2 : f.b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have f3 : f.pa = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have f4 : f.pb = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have g : ∀ w, dh c l z w = 0 := fun w => by
        have k := F w
        unfold symp at k
        rw [f1, f2, f3, f4] at k
        exact (mul_eq_zero.1 (k.symm.trans (by ring))).resolve_left κ
      have c1 : 2 * c / (2 * c) = 1 := div_self (by positivity)
      have w1 := g ⟨1, 0, 0, 0⟩
      have w2 := g ⟨0, 1, 0, 0⟩
      have w3 := g ⟨0, 0, 2 * c, 0⟩
      have w4 := g ⟨0, 0, 0, 2 * c⟩
      unfold dh at w1 w2 w3 w4
      simp only [c1, zero_div] at w1 w2 w3 w4
      obtain ⟨P0, bl, n⟩ := base_out hc hl h.b h0 (by linarith) (by linarith)
      rw [P0] at w2 w3
      have a0 : z.a = 0 := (mul_eq_zero.1 (show z.a * z.b = 0 by linarith)).resolve_right h.b.ne'
      have q0 : z.pb / (2 * c) = 0 := (mul_eq_zero.1 (show z.pb / (2 * c) * z.b = 0 by linarith)).resolve_right h.b.ne'
      rw [a0, q0] at n
      norm_num at n
    set n := f.a ^ 2 + f.b ^ 2 + f.pa ^ 2 + f.pb ^ 2
    have fg : symp f ⟨-f.pa, -f.pb, f.a, f.b⟩ = n := by
      show f.a * f.a - f.pa * -f.pa + (f.b * f.b - f.pb * -f.pb) = f.a ^ 2 + f.b ^ 2 + f.pa ^ 2 + f.pb ^ 2
      ring
    have key : ∀ w, symp v w = symp v ⟨-f.pa, -f.pb, f.a, f.b⟩ / n * symp f w := fun w => by
      have e := vk (comb 1 w (-(symp f w / n)) ⟨-f.pa, -f.pb, f.a, f.b⟩) (by
        have k := F (comb 1 w (-(symp f w / n)) ⟨-f.pa, -f.pb, f.a, f.b⟩)
        rw [lin_symp, fg] at k
        refine (mul_eq_zero.1 (k.symm.trans ?_)).resolve_left κ
        rw [neg_mul, div_mul_cancel₀ _ N]
        ring)
      rw [lin_symp] at e
      linear_combination e
    refine ⟨symp v ⟨-f.pa, -f.pb, f.a, f.b⟩ / n, ?_⟩
    generalize symp v ⟨-f.pa, -f.pb, f.a, f.b⟩ / n = s at *
    have k1 := key ⟨0, 0, 1, 0⟩
    have k2 := key ⟨0, 0, 0, 1⟩
    have k3 := key ⟨1, 0, 0, 0⟩
    have k4 := key ⟨0, 1, 0, 0⟩
    unfold symp at k1 k2 k3 k4
    simp only at k1 k2 k3 k4
    have g1 : v.a = s * f.a + 0 * f.a := by linarith
    have g2 : v.b = s * f.b + 0 * f.b := by linarith
    have g3 : v.pa = s * f.pa + 0 * f.pa := by linarith
    have g4 : v.pb = s * f.pb + 0 * f.pb := by linarith
    have e : v = ⟨v.a, v.b, v.pa, v.pb⟩ := rfl
    exact e.trans (by rw [g1, g2, g3, g4]; rfl)
  · rintro ⟨s, rfl⟩
    have F := flow_symp hc h
    have fh : dh c l z (flow c l z) = 0 := by
      have k := F (flow c l z)
      refine (mul_eq_zero.1 (k.symm.trans ?_)).resolve_left (div_ne_zero hc.ne' (pow_ne_zero 2 h.b.ne'))
      unfold symp
      ring
    have z0 : ∀ w, dh c l z w = 0 → dV c l z (flow c l z) * dU c l z w - dV c l z w * dU c l z (flow c l z) = 0 := fun w hw => by
      have k := (reduced_area hc hl).1 z _ w h h0 fh hw
      rw [F w, hw, mul_zero] at k
      exact (mul_eq_zero.1 k.symm).resolve_left ((reduced_area hc hl).2.1 _ fun g => h0 (((wm_form hc hl).2 h).1 g)).ne'
    obtain ⟨w1, a1, a2, a3⟩ := sj 1 0
    obtain ⟨w2, b1, b2, b3⟩ := sj 0 1
    have t1 := z0 w1 a1
    have t2 := z0 w2 b1
    rw [a2, a3] at t1
    rw [b2, b3] at t2
    refine ⟨by rw [lin_dh, fh]; ring, ?_, ?_⟩
    · rw [lin_dU]
      linear_combination (-s) * t2
    · rw [lin_dV]
      linear_combination s * t1

/-! ### K > K₀ の部分は (K, T) で半平面に同相 -/

/-- 拘束面の K > K₀ の部分 ⊂ ℝ⁴（定義、相対位相） -/
abbrev Of (c l : ℝ) : Type := {p : ℝ × ℝ × ℝ × ℝ // On c l (toPt p)}

theorem orb_kt (hc : 0 < c) (hl : 0 < l) (p q : Of c l) :
    SameOrbit c l (toPt p.1) (toPt q.1) ↔ Kc c l (toPt p.1) = Kc c l (toPt q.1) ∧ Tc c l (toPt p.1) = Tc c l (toPt q.1) :=
  (vi6_orbits hc hl).1 _ _ p.2 q.2

/-- 同じ軌道の上にあるという同値関係（定義） -/
def orbO (hc : 0 < c) (hl : 0 < l) : Setoid (Of c l) where
  r p q := SameOrbit c l (toPt p.1) (toPt q.1)
  iseqv := ⟨fun p => (orb_kt hc hl p p).2 ⟨rfl, rfl⟩, fun {p q} h => (orb_kt hc hl q p).2 ⟨((orb_kt hc hl p q).1 h).1.symm, ((orb_kt hc hl p q).1 h).2.symm⟩,
    fun {p q r} h k => (orb_kt hc hl p r).2 ⟨((orb_kt hc hl p q).1 h).1.trans ((orb_kt hc hl q r).1 k).1,
      ((orb_kt hc hl p q).1 h).2.trans ((orb_kt hc hl q r).1 k).2⟩⟩

/-- 定理（重）：K > K₀ の軌道の空間は (K, T) によって半平面 {K > K₀} × ℝ に同相 -/
theorem half_plane_homeo (hc : 0 < c) (hl : 0 < l) :
    ∃ Ψ : Quotient (orbO hc hl) ≃ₜ {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1},
      ∀ p : Of c l, (Ψ (Quotient.mk (orbO hc hl) p)).1 = (Kc c l (toPt p.1), Tc c l (toPt p.1)) := by
  let F : Of c l → {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} := fun p => ⟨(Kc c l (toPt p.1), Tc c l (toPt p.1)), p.2.K⟩
  have Fc : Continuous F := by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _
    · have b0 : ∀ p : Of c l, p.1.2.1 ≠ 0 := fun p => p.2.b.ne'
      unfold Kc toPt
      exact Continuous.div (by fun_prop) (by fun_prop) b0
    · have n0 : ∀ p : Of c l, (2 * (toPt p.1).pa) ^ 2 + Dc c l (toPt p.1) ^ 2 ≠ 0 := fun p => (Tc_spec hc hl p.2).2.2
      unfold Tc
      refine Continuous.div ?_ ?_ n0
      · unfold Dc toPt
        fun_prop
      · unfold Dc toPt
        fun_prop
  have hB : ∀ q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1}, l < q.1.1 / (8 * c ^ 2) := fun q => by
    rw [lt_div_iff₀ (by positivity)]
    linarith [q.2]
  have hr : ∀ q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1}, 0 < (q.1.1 / (8 * c ^ 2)) ^ 2 - l ^ 2 := fun q => by nlinarith [hB q]
  have os := fun q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} =>
    orbit_solution hc hl (Real.sqrt_pos.2 (hr q)) (hl.trans (hB q)) (Real.sq_sqrt (hr q).le) q.1.2
  let sq : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} → Pt := fun q => orb c (q.1.1 / (8 * c ^ 2)) √((q.1.1 / (8 * c ^ 2)) ^ 2 - l ^ 2) q.1.2 0
  let G : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} → Of c l := fun q => ⟨((sq q).a, (sq q).b, (sq q).pa, (sq q).pb), ((os q).2.1 0).1⟩
  have Gc : Continuous G := by
    have K1 : Continuous fun q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} => q.1.1 / (8 * c ^ 2) :=
      (continuous_fst.comp continuous_subtype_val).div_const _
    have T1 : Continuous fun q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} => q.1.2 := continuous_snd.comp continuous_subtype_val
    have R1 : Continuous fun q : {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} => √((q.1.1 / (8 * c ^ 2)) ^ 2 - l ^ 2) :=
      ((K1.pow 2).sub continuous_const).sqrt
    have b1 : Continuous fun q => (sq q).b := K1.add (R1.mul continuous_const)
    have b0 : ∀ q, (sq q).b ≠ 0 := fun q => ((os q).2.1 0).1.b.ne'
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ (b1.prod_mk (Continuous.prod_mk ?_ ?_))) _
    · exact Continuous.div (((continuous_const.mul T1).mul R1).mul continuous_const) b1 b0
    · exact (continuous_const.mul R1).mul continuous_const
    · exact Continuous.div (((continuous_const.mul T1).mul R1).mul continuous_const).neg b1 b0
  have FG : ∀ q, F (G q) = q := fun q => by
    obtain ⟨-, k, t⟩ := (os q).2.1 0
    refine Subtype.ext (Prod.ext (k.trans ?_) t)
    have := hc.ne'
    field_simp
  let f : Quotient (orbO hc hl) → {q : ℝ × ℝ // 8 * c ^ 2 * l < q.1} := Quotient.lift F fun p r h =>
    Subtype.ext (Prod.ext ((orb_kt hc hl p r).1 h).1 ((orb_kt hc hl p r).1 h).2)
  refine ⟨⟨⟨f, fun q => Quotient.mk _ (G q), fun x => ?_, FG⟩, Fc.quotient_lift _, continuous_quotient_mk'.comp Gc⟩, fun p => rfl⟩
  refine Quotient.inductionOn x fun p => Quotient.sound ?_
  have e : F (G (F p)) = F p := FG (F p)
  have e' := congrArg Subtype.val e
  exact (orb_kt hc hl _ _).2 ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

/-! ### 仮定をみたす例（c = ℓ = 1、K = K₀ の点 (1, 1, 0, 0)） -/

theorem tangent_curve_nonempty : hyp% tangent_curve := by
  refine ⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, surf_base 1 0, fun h => one_ne_zero (congrArg Pt.a h), ?_, trivial⟩
  unfold dh
  norm_num

theorem reduced_tangent_nonempty : hyp% reduced_tangent := by
  refine ⟨⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, surf_base 1 0, fun h => one_ne_zero (congrArg Pt.a h), 0, 0, trivial⟩,
    ⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, surf_base 1 0, fun h => one_ne_zero (congrArg Pt.a h), ⟨0, 0, 0, 0⟩, trivial⟩⟩

theorem reduced_area_nonempty : hyp% reduced_area := by
  refine ⟨⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, surf_base 1 0, fun h => one_ne_zero (congrArg Pt.a h), ?_, ?_, trivial⟩,
    ⟨1, 1, one_pos, one_pos, 1, one_ne_zero, trivial⟩, ⟨1, 1, one_pos, one_pos, trivial⟩⟩
  · unfold dh
    norm_num
  · unfold dh
    norm_num

theorem half_plane_homeo_nonempty : hyp% half_plane_homeo := ⟨1, 1, one_pos, one_pos, trivial⟩

end CFT.NeckOrbit
