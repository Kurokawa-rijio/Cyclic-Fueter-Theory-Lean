/-
  狙い撃ち法の区間版：v″ = p(κ, x)v、v(0) = 1、v′(0) = 0 の解が、κ = k0 では [0, R] のどこかで 0 以下、κ = k1 では [0, R] で正なら、
  途中の κ で、解は [0, R) で正、v(R) = 0（`shooting_interval`）。Dirichlet 条件をみたす最低のモードの存在に使う。
-/
import CFT.Foundations.ShootingLevel

set_option maxHeartbeats 1000000

open Set Filter Topology

namespace CFT.Shooting

open CFT.LinearOde

/-- 解の κ についての連続性（補題・中）。仮定：p は x に連続、[0, R] の上で κ について一様に Lipschitz -/
theorem param_dep {p : ℝ → ℝ → ℝ} {k0 k1 R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hc : ∀ k, Continuous (p k))
    (hL : ∀ k ∈ Icc k0 k1, ∀ k' ∈ Icc k0 k1, ∀ x ∈ Icc 0 R, |p k x - p k' x| ≤ C * |k - k'|)
    {V W : ℝ → ℝ → ℝ} (hs : ∀ k, IsSol (p k) (V k) (W k)) (V0 : ∀ k, V k 0 = 1) (W0 : ∀ k, W k 0 = 0) {s : ℝ} (hsI : s ∈ Icc k0 k1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k ∈ Icc k0 k1, ∀ x ∈ Icc 0 R, |V k x - V s x| ≤ D * |k - s| := by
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
      have a1 := hL k hkI s hsI y hy
      have a2 := hP y hy
      rw [Real.norm_eq_abs] at a2
      have a3 := abs_sub_abs_le_abs_sub (p k y) (p s y)
      have a4 := mul_le_mul_of_nonneg_left hd hC
      rw [hQ]
      linarith)
    (fun y hy => by rw [← Real.norm_eq_abs]; exact hM y hy) (fun y hy => hL k hkI s hsI y hy) x hx
  have hD0 : 0 ≤ C * M * Real.sqrt B * |k - s| := by positivity
  have e : (C * |k - s| * M) ^ 2 * B = (C * M * Real.sqrt B * |k - s|) ^ 2 := by
    have := Real.sq_sqrt hB0
    calc (C * |k - s| * M) ^ 2 * B = (C * |k - s| * M) ^ 2 * Real.sqrt B ^ 2 := by rw [this]
      _ = _ := by ring
  rw [← hB, e] at c
  exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (W k x - W s x)]) hD0

/-- 区間の狙い撃ち法（定理・重） -/
theorem shooting_interval {p : ℝ → ℝ → ℝ} {k0 k1 R C : ℝ} (hk : k0 ≤ k1) (hR : 0 < R) (hC : 0 ≤ C) (hc : ∀ k, Continuous (p k))
    (hL : ∀ k ∈ Icc k0 k1, ∀ k' ∈ Icc k0 k1, ∀ x ∈ Icc 0 R, |p k x - p k' x| ≤ C * |k - k'|)
    (h0 : ∀ v w : ℝ → ℝ, IsSol (p k0) v w → v 0 = 1 → w 0 = 0 → ∃ x ∈ Icc 0 R, v x ≤ 0)
    (h1 : ∀ v w : ℝ → ℝ, IsSol (p k1) v w → v 0 = 1 → w 0 = 0 → ∀ x ∈ Icc 0 R, 0 < v x) :
    ∃ k ∈ Icc k0 k1, ∃ v w : ℝ → ℝ, IsSol (p k) v w ∧ v 0 = 1 ∧ w 0 = 0 ∧ (∀ x ∈ Ico 0 R, 0 < v x) ∧ v R = 0 := by
  choose V W hs V0 W0 using fun k => second_order_global (hc k) 0 1 0
  let S : Set ℝ := {k | k ∈ Icc k0 k1 ∧ ∃ x ∈ Icc 0 R, V k x ≤ 0}
  have hS0 : k0 ∈ S := ⟨left_mem_Icc.2 hk, h0 _ _ (hs k0) (V0 k0) (W0 k0)⟩
  have hSb : BddAbove S := ⟨k1, fun k hkS => hkS.1.2⟩
  set s := sSup S with hsdef
  have hsI : s ∈ Icc k0 k1 := ⟨le_csSup hSb hS0, csSup_le ⟨k0, hS0⟩ fun k hkS => hkS.1.2⟩
  obtain ⟨D, hD, hd⟩ := param_dep hR.le hC hc hL hs V0 W0 hsI
  have cV : ContinuousOn (V s) (Icc 0 R) := fun x _ => (hs s x).1.continuousAt.continuousWithinAt
  -- s でも 0 以下になる点がある
  obtain ⟨x0, hx0, hz0⟩ : ∃ x ∈ Icc 0 R, V s x ≤ 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩ cV
    have hm0 := hn xm hxm
    have hη : 0 < V s xm / (D + 1) := by positivity
    obtain ⟨k, hkS, hkl⟩ := exists_lt_of_lt_csSup ⟨k0, hS0⟩ (show s - V s xm / (D + 1) < sSup S by linarith)
    have hku : k ≤ s := le_csSup hSb hkS
    obtain ⟨x, hx, hvx⟩ := hkS.2
    have a1 := (abs_le.1 (hd k hkS.1 x hx)).1
    have a2 : |k - s| < V s xm / (D + 1) := by rw [abs_of_nonpos (by linarith)]; linarith
    have a3 : (D + 1) * |k - s| < V s xm := by
      have := (lt_div_iff₀ (by linarith : 0 < D + 1)).1 a2
      linarith
    have a4 : V s xm ≤ V s x := hmin hx
    have a5 := abs_nonneg (k - s)
    nlinarith
  have hs1 : s < k1 := lt_of_le_of_ne hsI.2 fun e => by
    have := h1 _ _ (e ▸ hs s) (V0 s) (W0 s) x0 hx0
    linarith
  -- s では 0 以上
  have hnn : ∀ x ∈ Icc 0 R, 0 ≤ V s x := by
    intro x hx
    by_contra hn
    push_neg at hn
    set η := -V s x / (D + 1) with hηd
    have hη : 0 < η := div_pos (by linarith) (by linarith)
    set k := min k1 (s + η / 2) with hkd
    have hks : s < k := lt_min hs1 (by linarith)
    have hkI : k ∈ Icc k0 k1 := ⟨hsI.1.trans hks.le, min_le_left _ _⟩
    have a1 := (abs_le.1 (hd k hkI x hx)).2
    have a2 : |k - s| ≤ η / 2 := by
      rw [abs_of_pos (by linarith)]
      have := min_le_right k1 (s + η / 2)
      linarith
    have a3 : (D + 1) * η = -V s x := mul_div_cancel₀ _ (by linarith)
    have a4 := mul_le_mul_of_nonneg_left a2 hD
    have hkS : k ∈ S := ⟨hkI, x, hx, by nlinarith⟩
    exact absurd (le_csSup hSb hkS) (not_le.2 hks)
  -- 0 になるのは端だけ
  have hpos : ∀ x ∈ Ico 0 R, 0 < V s x := by
    intro x hx
    refine lt_of_le_of_ne (hnn x ⟨hx.1, hx.2.le⟩) fun hz => ?_
    have hxp : 0 < x := lt_of_le_of_ne hx.1 fun e => by
      rw [← e, V0] at hz
      exact zero_ne_one hz
    have hmin : IsLocalMin (V s) x := by
      filter_upwards [Ioo_mem_nhds hxp hx.2] with y hy
      rw [← hz]
      exact hnn y ⟨hy.1.le, hy.2.le⟩
    have wz : W s x = 0 := hmin.hasDerivAt_eq_zero (hs s x).1
    obtain ⟨v2, w2, h2, a2, b2⟩ := second_order_global (hc s) 0 0 1
    have k := wronskian_const (hs s) h2 0 x
    rw [V0, W0, a2, b2, ← hz, wz] at k
    norm_num at k
  refine ⟨s, hsI, V s, W s, hs s, V0 s, W0 s, hpos, ?_⟩
  have e : x0 = R := by
    by_contra hne
    have := hpos x0 ⟨hx0.1, lt_of_le_of_ne hx0.2 hne⟩
    linarith
  rw [← e]
  exact le_antisymm hz0 (hnn x0 hx0)

end CFT.Shooting

