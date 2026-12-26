/-
  狙い撃ち法：パラメータ κ をもつ 2 階の方程式 v″ = p(κ, x)v、v(0) = 1、v′(0) = 0 の、減衰する解の存在。

  κ = k0 で解が x ≥ 0 の全体で 0 以上、κ = k1 で解がどこかで負になるなら、途中の κ で、解は x ≥ 0 で正、
  遠方で v′ ≤ −v をみたす（`shooting`）。仮定：p は x に連続で、x の有界な区間の上で κ について一様に Lipschitz、x ≥ X で p ≥ 1。
  固有値が κ に連続であることは使わない。
-/
import CFT.Foundations.LinearOdeGlobal

set_option maxHeartbeats 1000000

open Set Filter Topology

namespace CFT.Shooting

open CFT.LinearOde

/-- 区間の上で微分が 0 以上なら単調（補題・軽） -/
theorem mono_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_
  · exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · rw [(hf x (interior_subset hx)).deriv]
    exact h x (interior_subset hx)

/-- 符号の保存（補題・中）：A′ = αB、B′ = βA、α, β ≥ 0、A(a) ≥ 0、B(a) > 0 なら、B > 0、A ≥ 0 のまま -/
theorem pos_sys {A B α β : ℝ → ℝ} {a b : ℝ} (hA : ∀ x ∈ Icc a b, HasDerivAt A (α x * B x) x)
    (hB : ∀ x ∈ Icc a b, HasDerivAt B (β x * A x) x) (hα : ∀ x ∈ Icc a b, 0 ≤ α x) (hβ : ∀ x ∈ Icc a b, 0 ≤ β x)
    (hA0 : 0 ≤ A a) (hB0 : 0 < B a) : ∀ x ∈ Icc a b, 0 < B x ∧ 0 ≤ A x := by
  have h1 : ∀ x ∈ Icc a b, 0 ≤ A x * B x := by
    have hm := mono_Icc (f := fun x => A x * B x) (f' := fun x => α x * B x * B x + A x * (β x * A x))
      (fun x hx => (hA x hx).mul (hB x hx)) fun x hx => by
        have e : α x * B x * B x + A x * (β x * A x) = α x * B x ^ 2 + β x * A x ^ 2 := by ring
        beta_reduce
        rw [e]
        exact add_nonneg (mul_nonneg (hα x hx) (sq_nonneg _)) (mul_nonneg (hβ x hx) (sq_nonneg _))
    intro x hx
    have h := hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
    exact (mul_nonneg hA0 hB0.le).trans h
  have h2 : ∀ x ∈ Icc a b, B a * B a ≤ B x * B x := by
    have hm := mono_Icc (f := fun x => B x * B x) (f' := fun x => β x * A x * B x + B x * (β x * A x))
      (fun x hx => (hB x hx).mul (hB x hx)) fun x hx => by
        have e : β x * A x * B x + B x * (β x * A x) = 2 * (β x * (A x * B x)) := by ring
        beta_reduce
        rw [e]
        exact mul_nonneg two_pos.le (mul_nonneg (hβ x hx) (h1 x hx))
    intro x hx
    exact hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
  have h3 : ∀ x ∈ Icc a b, 0 < B x := by
    intro x hx
    by_contra hn
    push_neg at hn
    have cB : ContinuousOn B (Icc a x) := fun y hy => (hB y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1 cB ⟨hn, hB0.le⟩
    have h := h2 y ⟨hy.1, hy.2.trans hx.2⟩
    rw [hy0, mul_zero] at h
    exact absurd h (not_le.2 (mul_pos hB0 hB0))
  refine fun x hx => ⟨h3 x hx, ?_⟩
  have hm := mono_Icc hA fun x hx => mul_nonneg (hα x hx) (h3 x hx).le
  exact hA0.trans (hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1)

/-- p ≥ 0 の範囲では、正で増える解は正のまま（補題・軽） -/
theorem stay_pos {q v w : ℝ → ℝ} (hs : IsSol q v w) {b : ℝ} (hq : ∀ x, b ≤ x → 0 ≤ q x) (hv : 0 < v b) (hw : 0 ≤ w b) :
    ∀ x, b ≤ x → 0 < v x := fun x hx =>
  (pos_sys (A := w) (B := v) (α := q) (β := fun _ => 1) (a := b) (b := x) (fun y _ => (hs y).2)
    (fun y _ => (hs y).1.congr_deriv (one_mul _).symm) (fun y hy => hq y hy.1) (fun _ _ => zero_le_one) hw hv x
    ⟨hx, le_rfl⟩).1

/-- 係数が近い二つの方程式の解は近い（補題・中） -/
theorem sol_close {q1 q2 v1 w1 v2 w2 : ℝ → ℝ} (h1 : IsSol q1 v1 w1) (h2 : IsSol q2 v2 w2) (hv : v1 0 = v2 0) (hw : w1 0 = w2 0)
    {R P M δ : ℝ} (hP : ∀ x ∈ Icc 0 R, |q1 x| ≤ P) (hM : ∀ x ∈ Icc 0 R, |v2 x| ≤ M) (hδ : ∀ x ∈ Icc 0 R, |q1 x - q2 x| ≤ δ) :
    ∀ x ∈ Icc 0 R, (v1 x - v2 x) ^ 2 + (w1 x - w2 x) ^ 2 ≤ (δ * M) ^ 2 * (R * Real.exp ((P + 2) * R)) := by
  intro x hx
  have hR : 0 ≤ R := hx.1.trans hx.2
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP x hx)
  have dex : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-((P + 2) * y))) (Real.exp (-((P + 2) * y)) * (-((P + 2) * 1))) y := fun y =>
    (((hasDerivAt_id' y).const_mul (P + 2)).neg).exp
  have dE : ∀ y : ℝ, HasDerivAt (fun y => (v1 y - v2 y) ^ 2 + (w1 y - w2 y) ^ 2)
      (2 * (v1 y - v2 y) * (w1 y - w2 y) + 2 * (w1 y - w2 y) * (q1 y * v1 y - q2 y * v2 y)) y := fun y =>
    ((((h1 y).1.sub (h2 y).1).pow 2).add (((h1 y).2.sub (h2 y).2).pow 2)).congr_deriv (by push_cast; ring)
  have hm := mono_Icc (a := 0) (b := R)
    (f := fun y => (δ * M) ^ 2 * y - ((v1 y - v2 y) ^ 2 + (w1 y - w2 y) ^ 2) * Real.exp (-((P + 2) * y)))
    (f' := fun y => (δ * M) ^ 2 * 1 - ((2 * (v1 y - v2 y) * (w1 y - w2 y) + 2 * (w1 y - w2 y) * (q1 y * v1 y - q2 y * v2 y))
      * Real.exp (-((P + 2) * y)) + ((v1 y - v2 y) ^ 2 + (w1 y - w2 y) ^ 2) * (Real.exp (-((P + 2) * y)) * (-((P + 2) * 1)))))
    (fun y _ => ((hasDerivAt_id' y).const_mul _).sub ((dE y).mul (dex y))) fun y hy => by
      have e0 : 0 < Real.exp (-((P + 2) * y)) := Real.exp_pos _
      have e1 : Real.exp (-((P + 2) * y)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hy.1))
      set a := v1 y - v2 y with ha
      set b := w1 y - w2 y with hb
      set r := (q1 y - q2 y) * v2 y with hr
      have k0 : q1 y * v1 y - q2 y * v2 y = q1 y * a + r := by rw [ha, hr]; ring
      have k1 : |r| ≤ δ * M := by
        rw [hr, abs_mul]
        exact mul_le_mul (hδ y hy) (hM y hy) (abs_nonneg _) ((abs_nonneg _).trans (hδ y hy))
      have k2 : r ^ 2 ≤ (δ * M) ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left (abs_nonneg _) k1 2
      have k3 : 2 * b * (q1 y * a) ≤ P * (a ^ 2 + b ^ 2) := by
        obtain ⟨l1, l2⟩ := abs_le.1 (hP y hy)
        nlinarith [mul_nonneg (sub_nonneg.2 l2) (sq_nonneg (a + b)), mul_nonneg (by linarith : 0 ≤ q1 y + P) (sq_nonneg (a - b))]
      have k4 : 2 * a * b + 2 * b * (q1 y * a + r) - (P + 2) * (a ^ 2 + b ^ 2) ≤ (δ * M) ^ 2 := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - r), sq_nonneg a, sq_nonneg b]
      beta_reduce
      rw [k0]
      have e2 : (δ * M) ^ 2 * 1 - ((2 * a * b + 2 * b * (q1 y * a + r)) * Real.exp (-((P + 2) * y))
          + (a ^ 2 + b ^ 2) * (Real.exp (-((P + 2) * y)) * (-((P + 2) * 1))))
          = (δ * M) ^ 2 * (1 - Real.exp (-((P + 2) * y)))
            + Real.exp (-((P + 2) * y)) * ((δ * M) ^ 2 - (2 * a * b + 2 * b * (q1 y * a + r) - (P + 2) * (a ^ 2 + b ^ 2))) := by ring
      show 0 ≤ (δ * M) ^ 2 * 1 - ((2 * a * b + 2 * b * (q1 y * a + r)) * Real.exp (-((P + 2) * y))
          + (a ^ 2 + b ^ 2) * (Real.exp (-((P + 2) * y)) * (-((P + 2) * 1))))
      rw [e2]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 e1)) (mul_nonneg e0.le (sub_nonneg.2 k4))
  have h := hm (left_mem_Icc.2 hR) hx hx.1
  simp only [hv, hw, sub_self, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  have h' : ((v1 x - v2 x) ^ 2 + (w1 x - w2 x) ^ 2) * Real.exp (-((P + 2) * x)) ≤ (δ * M) ^ 2 * x := by linarith
  have e3 : Real.exp (-((P + 2) * x)) * Real.exp ((P + 2) * x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (v1 x - v2 x) ^ 2 + (w1 x - w2 x) ^ 2
      = ((v1 x - v2 x) ^ 2 + (w1 x - w2 x) ^ 2) * Real.exp (-((P + 2) * x)) * Real.exp ((P + 2) * x) := by rw [mul_assoc, e3, mul_one]
    _ ≤ (δ * M) ^ 2 * x * Real.exp ((P + 2) * x) := mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = (δ * M) ^ 2 * (x * Real.exp ((P + 2) * x)) := by ring
    _ ≤ (δ * M) ^ 2 * (R * Real.exp ((P + 2) * R)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul hx.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 (by linarith))) (Real.exp_pos _).le hR

/-- v(0) = 1、v′(0) = 0 の解が x ≥ 0 で 0 以上なら、正（補題・中） -/
theorem pos_of_nonneg {q v w : ℝ → ℝ} (hq : Continuous q) (hs : IsSol q v w) (v0 : v 0 = 1) (w0 : w 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ v x) : ∀ x, 0 ≤ x → 0 < v x := by
  intro x hx
  refine lt_of_le_of_ne (h x hx) fun hz => ?_
  have hx0 : 0 < x := lt_of_le_of_ne hx fun e => by
    rw [← e, v0] at hz
    exact zero_ne_one hz
  have hmin : IsLocalMin v x := by
    filter_upwards [lt_mem_nhds hx0] with y hy
    rw [← hz]
    exact h y hy.le
  have wz : w x = 0 := hmin.hasDerivAt_eq_zero (hs x).1
  obtain ⟨v2, w2, h2, a2, b2⟩ := second_order_global hq 0 0 1
  have k := wronskian_const hs h2 0 x
  rw [v0, w0, a2, b2, ← hz, wz] at k
  norm_num at k

/-- 狙い撃ち法（定理・重）。仮定：p は x に連続、[0, R] の上で κ について一様に Lipschitz、x ≥ X で p ≥ 1、κ = k0 の解は 0 以上、
    κ = k1 の解は負になる -/
theorem shooting {p : ℝ → ℝ → ℝ} {k0 k1 X : ℝ} (hk : k0 ≤ k1) (hX : 0 ≤ X) (hc : ∀ k, Continuous (p k))
    (hL : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ Icc k0 k1, ∀ k' ∈ Icc k0 k1, ∀ x ∈ Icc 0 R, |p k x - p k' x| ≤ C * |k - k'|)
    (hp : ∀ k ∈ Icc k0 k1, ∀ x, X ≤ x → 1 ≤ p k x)
    (h0 : ∀ v w : ℝ → ℝ, IsSol (p k0) v w → v 0 = 1 → w 0 = 0 → ∀ x, 0 ≤ x → 0 ≤ v x)
    (h1 : ∀ v w : ℝ → ℝ, IsSol (p k1) v w → v 0 = 1 → w 0 = 0 → ∃ x, 0 ≤ x ∧ v x < 0) :
    ∃ k ∈ Icc k0 k1, ∃ v w : ℝ → ℝ, IsSol (p k) v w ∧ v 0 = 1 ∧ w 0 = 0 ∧ (∀ x, 0 ≤ x → 0 < v x) ∧ ∀ x, X ≤ x → w x ≤ -v x := by
  choose V W hs V0 W0 using fun k => second_order_global (hc k) 0 1 0
  -- κ についての連続性
  have dep : ∀ s ∈ Icc k0 k1, ∀ R : ℝ, 0 ≤ R → ∃ D : ℝ, 0 ≤ D ∧ ∀ k ∈ Icc k0 k1, ∀ x ∈ Icc 0 R,
      |V k x - V s x| ≤ D * |k - s| ∧ |W k x - W s x| ≤ D * |k - s| := by
    intro s hsI R hR
    obtain ⟨C, hC, hL'⟩ := hL R
    obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn (hc s).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
      (f := V s) (fun x _ => (hs s x).1.continuousAt.continuousWithinAt)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hR⟩)
    set Q := P + C * (k1 - k0) with hQ
    set B := R * Real.exp ((Q + 2) * R) with hB
    have hB0 : 0 ≤ B := mul_nonneg hR (Real.exp_pos _).le
    refine ⟨C * M * Real.sqrt B, by positivity, fun k hkI x hx => ?_⟩
    have hd : |k - s| ≤ k1 - k0 := abs_sub_le_iff.2 ⟨by linarith [hkI.2, hsI.1], by linarith [hsI.2, hkI.1]⟩
    have c := sol_close (hs k) (hs s) (by rw [V0, V0]) (by rw [W0, W0]) (R := R) (P := Q) (M := M) (δ := C * |k - s|)
      (fun y hy => by
        have a1 := hL' k hkI s hsI y hy
        have a2 := hP y hy
        rw [Real.norm_eq_abs] at a2
        have a3 := abs_sub_abs_le_abs_sub (p k y) (p s y)
        have a4 := mul_le_mul_of_nonneg_left hd hC
        rw [hQ]
        linarith)
      (fun y hy => by rw [← Real.norm_eq_abs]; exact hM y hy) (fun y hy => hL' k hkI s hsI y hy) x hx
    have hD0 : 0 ≤ C * M * Real.sqrt B * |k - s| := by positivity
    have e : (C * |k - s| * M) ^ 2 * B = (C * M * Real.sqrt B * |k - s|) ^ 2 := by
      have := Real.sq_sqrt hB0
      calc (C * |k - s| * M) ^ 2 * B = (C * |k - s| * M) ^ 2 * Real.sqrt B ^ 2 := by rw [this]
        _ = _ := by ring
    rw [← hB, e] at c
    exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (W k x - W s x)]) hD0,
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (V k x - V s x)]) hD0⟩
  let S : Set ℝ := {k | k ∈ Icc k0 k1 ∧ ∀ x, 0 ≤ x → 0 ≤ V k x}
  have hS0 : k0 ∈ S := ⟨left_mem_Icc.2 hk, h0 _ _ (hs k0) (V0 k0) (W0 k0)⟩
  have hSb : BddAbove S := ⟨k1, fun k hkS => hkS.1.2⟩
  set s := sSup S with hsdef
  have hsI : s ∈ Icc k0 k1 := ⟨le_csSup hSb hS0, csSup_le ⟨k0, hS0⟩ fun k hkS => hkS.1.2⟩
  have hsS : ∀ x, 0 ≤ x → 0 ≤ V s x := by
    intro x hx
    by_contra hn
    push_neg at hn
    obtain ⟨D, hD, hd⟩ := dep s hsI x hx
    have hη : 0 < -V s x / (D + 1) := div_pos (by linarith) (by linarith)
    obtain ⟨k, hkS, hkl⟩ := exists_lt_of_lt_csSup ⟨k0, hS0⟩ (show s - -V s x / (D + 1) < sSup S by linarith)
    have hku : k ≤ s := le_csSup hSb hkS
    have a1 := (hd k hkS.1 x ⟨hx, le_rfl⟩).1
    have a2 : |k - s| < -V s x / (D + 1) := by rw [abs_of_nonpos (by linarith)]; linarith
    have a3 := hkS.2 x hx
    have a4 := le_abs_self (V k x - V s x)
    have a5 : (D + 1) * |k - s| < -V s x := by
      have := (lt_div_iff₀ (by linarith : 0 < D + 1)).1 a2
      linarith
    have a6 := abs_nonneg (k - s)
    nlinarith
  have hpos := pos_of_nonneg (hc s) (hs s) (V0 s) (W0 s) hsS
  have hs1 : s < k1 := lt_of_le_of_ne hsI.2 fun e => by
    obtain ⟨x, hx, hneg⟩ := h1 _ _ (e ▸ hs s) (V0 s) (W0 s)
    exact absurd (hsS x hx) (not_le.2 hneg)
  refine ⟨s, hsI, V s, W s, hs s, V0 s, W0 s, hpos, fun x2 hx2 => ?_⟩
  by_contra hn
  push_neg at hn
  have hx20 : 0 ≤ x2 := hX.trans hx2
  -- W + V は指数的に増える
  have hgrow : ∀ x, x2 ≤ x → (W s x2 + V s x2) * Real.exp (-x2) ≤ (W s x + V s x) * Real.exp (-x) := by
    have hm := mono_Ici (f := fun x => (W s x + V s x) * Real.exp (-x))
      (f' := fun x => (p s x * V s x + W s x) * Real.exp (-x) + (W s x + V s x) * (Real.exp (-x) * -1)) (b := x2)
      (fun x _ => ((hs s x).2.add (hs s x).1).mul ((hasDerivAt_neg' x).exp)) fun x hx => by
        have e : (p s x * V s x + W s x) * Real.exp (-x) + (W s x + V s x) * (Real.exp (-x) * -1)
            = (p s x - 1) * V s x * Real.exp (-x) := by ring
        beta_reduce
        rw [e]
        exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hp s hsI x (hx2.trans hx))) (hsS x (hx20.trans hx))) (Real.exp_pos _).le
    intro x hx
    exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  -- 微分が正になる点
  obtain ⟨x3, hx3, hw3⟩ : ∃ x3, x2 ≤ x3 ∧ 0 < W s x3 := by
    by_contra hno
    push_neg at hno
    have hc0 : 0 < W s x2 + V s x2 := by linarith
    set t := V s x2 / (W s x2 + V s x2) with ht
    have ht0 : 0 ≤ t := div_nonneg (hsS x2 hx20) hc0.le
    have hx : x2 ≤ x2 + t := by linarith
    have g := hgrow (x2 + t) hx
    have d := mono_Icc (a := x2) (b := x2 + t) (f := fun x => -V s x) (f' := fun x => -W s x) (fun x _ => (hs s x).1.neg)
      fun x hx' => neg_nonneg.2 (hno x hx'.1)
    have d1 : -V s x2 ≤ -V s (x2 + t) := d (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    have d2 := hno (x2 + t) hx
    have e1 : Real.exp (-x2) = Real.exp (-(x2 + t)) * Real.exp t := by rw [← Real.exp_add]; congr 1; ring
    rw [e1, show (W s x2 + V s x2) * (Real.exp (-(x2 + t)) * Real.exp t) = (W s x2 + V s x2) * Real.exp t * Real.exp (-(x2 + t)) by ring] at g
    have g' := le_of_mul_le_mul_right g (Real.exp_pos _)
    have e2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have e3 : (W s x2 + V s x2) * t = V s x2 := mul_div_cancel₀ _ hc0.ne'
    have e4 := mul_le_mul_of_nonneg_left e2 hc0.le
    rw [mul_add, e3, mul_one] at e4
    linarith
  have hx30 : 0 ≤ x3 := hx20.trans hx3
  -- [0, x₃] の上の最小値
  obtain ⟨xm, hxm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x3)).exists_isMinOn ⟨0, left_mem_Icc.2 hx30⟩
    (f := V s) fun x _ => (hs s x).1.continuousAt.continuousWithinAt
  have hm0 : 0 < V s xm := hpos xm hxm.1
  obtain ⟨D, hD, hd⟩ := dep s hsI x3 hx30
  set η := min (V s xm) (W s x3) / (D + 1) with hη
  have hη0 : 0 < η := div_pos (lt_min hm0 hw3) (by linarith)
  set k := min k1 (s + η) with hkdef
  have hks : s < k := lt_min hs1 (by linarith)
  have hkI : k ∈ Icc k0 k1 := ⟨hsI.1.trans hks.le, min_le_left _ _⟩
  have hkη : |k - s| ≤ η := by
    rw [abs_of_pos (by linarith)]
    have := min_le_right k1 (s + η)
    linarith
  have hsmall : D * |k - s| < min (V s xm) (W s x3) := by
    have a1 : (D + 1) * η = min (V s xm) (W s x3) := mul_div_cancel₀ _ (by linarith)
    have a2 := mul_le_mul_of_nonneg_left hkη hD
    linarith
  have hVk : ∀ x ∈ Icc 0 x3, 0 < V k x := fun x hx => by
    have a1 := (abs_le.1 (hd k hkI x hx).1).1
    have a2 : V s xm ≤ V s x := hmin hx
    have a3 := min_le_left (V s xm) (W s x3)
    linarith
  have hWk : 0 < W k x3 := by
    have a1 := (abs_le.1 (hd k hkI x3 (right_mem_Icc.2 hx30)).2).1
    have a3 := min_le_right (V s xm) (W s x3)
    linarith
  have hkS : k ∈ S := ⟨hkI, fun x hx => by
    rcases le_total x x3 with h | h
    · exact (hVk x ⟨hx, h⟩).le
    · exact (stay_pos (hs k) (fun y hy => zero_le_one.trans (hp k hkI y (hx2.trans (hx3.trans hy))))
        (hVk x3 (right_mem_Icc.2 hx30)) hWk.le x h).le⟩
  exact absurd (le_csSup hSb hkS) (not_le.2 hks)

end CFT.Shooting
