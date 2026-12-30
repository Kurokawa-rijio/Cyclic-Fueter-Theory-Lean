/-
  XI.7-B の重力の部分、7 段目の結論:重力を入れた単極子は、中心でも滑らか

  定理:
    * raw_sys:動径の方程式の解(Near、Rough、N ≥ 1/2 をみたすもの)から作った U、H、M、w、z を 0 での極限の値で延ばすと、
      中心の系 Sys をみたす
    * smooth_centre:[0, ∞) で C^∞ の関数 U、H、M、S があって、r > 0 で
        W = 1 − r²U(r²)、h = rH(r²)、m = r³M(r²)、σ = S(r²)、S(0) > 0
    * hedgehog_smooth:ヘッジホッグのゲージの場と計量の成分
        A_i^a = ε_aij x_j U(ρ)、φ^a = x_a H(ρ)、g_ij = δ_ij + x_i x_j 2M/(1 − 2ρM)、−g_tt = (1 − 2ρM)S²  (ρ = |x|²)
      は、原点(中心)も含めて ℝ³ 全体で C^∞
    * exists_smooth_gravitating:小さい結合で、4 次元の方程式の全成分をみたし、中心で滑らかな解がある

  断り:4 次元の方程式 EYMH4 は、ゲージ A³ = cos θ dφ の形で、r > 0、sin θ ≠ 0 の点で述べている。ヘッジホッグのゲージとは
  回転 R_z(φ)R_y(θ)R_z(π/2) で移りあう。このゲージ変換と、g_ij、g_tt が −Nσ²dt² + dr²/N + r²dΩ² の直交座標の形であることは、
  Lean では示していない(記号計算では確かめた)。ヘッジホッグの形の場が、中心も含むすべての点で
  方程式をみたすことは、CartesianSolution の exists_cartesian で直接示した。
-/
import CFT.Quantum.MonopoleCentreBounds
import CFT.Quantum.MonopoleField

namespace CFT.MonopoleCentre

open Real Set Filter Topology CFT.SingularODE
open CFT.PsMonopole (RadialEYMH Near Rough psW psh eps3 rsq rsq_nonneg rsq_contDiff yy ee yy_pos ee_pos ee_le sqrt_le_yy one_sub_W bd_h h_nonneg ps_bounds)
open CFT.MonopoleFourDim (enE enS enN enW2 enH2 nn EYMH4 lap rad exists_gravitating_four_dim)

/-! ### 0 の近くでの粗い評価 -/

theorem q14 {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 4) : ℝ) = (√√s)⁻¹ := by
  rw [rpow_neg hs.le, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hs.le]; norm_num

theorem q12 {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) = (√s)⁻¹ := by
  rw [rpow_neg hs.le, sqrt_eq_rpow]

theorem OO.div_s {θ : ℝ} {f : ℝ → ℝ} (h : OO θ (fun s => s * f s)) : OO (θ - 1) f := by
  obtain ⟨K, k0, k1⟩ := h
  refine ⟨K, k0, fun s h0 h1 => ?_⟩
  have a := k1 s h0 h1
  rw [abs_mul, abs_of_pos h0] at a
  rw [rpow_sub_one h0.ne', ← mul_div_assoc, le_div_iff₀ h0]
  linarith

theorem OO.decay {c θ : ℝ} {f g : ℝ → ℝ} (hc : 0 < c + 2 * θ) (hf : OO θ f) (hg : Sol c f g) (hv : Van c g) :
    OO θ g := by
  obtain ⟨K, k0, k1⟩ := hf
  exact ⟨K / (c + 2 * θ), by positivity, fun s h0 h1 =>
    SingularODE.decay hc one_pos (fun t a _ => hg t a) k1 hv h0 h1⟩

section raw
variable {al δ : ℝ} {W W1 h h1 m σ : ℝ → ℝ}

theorem ap_U (N : Near δ W h m) (hδ : 0 ≤ δ) : OO (-(1 / 4)) (uU W) := by
  refine ⟨1 + δ, by positivity, fun s h0 hs1 => ?_⟩
  have hr := sqrt_pos.mpr h0
  have ht := sqrt_pos.mpr hr
  have hr1 : √s ≤ 1 := sqrt_le_one.mpr hs1.le
  have ht1 : √√s ≤ 1 := sqrt_le_one.mpr hr1
  have e1 : √√s ^ 2 = √s := sq_sqrt hr.le
  have e2 : √s ^ 2 = s := sq_sqrt h0.le
  have a1 := N.W _ hr
  have a2 := one_sub_W hr
  have a3 := (ps_bounds hr).1.2
  have a4 := ee_le hr
  have a5 := ee_pos √s
  rw [q14 h0, uU, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have b1 : |1 - W √s| ≤ √s ^ 2 + δ * (√s * √√s) := by
    have c1 : 1 - W √s = (1 - psW √s) - (W √s - psW √s) := by ring
    rw [c1]
    refine (abs_sub _ _).trans (add_le_add ?_ (a1.trans ?_))
    · rw [abs_of_pos (by linarith)]; exact a2
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) a4) hδ
  have e3 : (√√s)⁻¹ * s = √s * √√s := by
    rw [inv_mul_eq_div, div_eq_iff ht.ne', mul_assoc, ← sq, e1, ← sq, e2]
  have b2 : √s ^ 2 ≤ √s * √√s := by
    have : √s ≤ √√s := by nlinarith
    nlinarith
  calc _ ≤ _ := b1
    _ ≤ √s * √√s + δ * (√s * √√s) := by linarith
    _ = (1 + δ) * ((√√s)⁻¹ * s) := by rw [e3]; ring
    _ = _ := by ring

theorem ap_H (N : Near δ W h m) (hδ : 0 ≤ δ) : OO (-(1 / 4)) (uH h) := by
  refine ⟨2 + δ, by positivity, fun s h0 hs1 => ?_⟩
  have hr := sqrt_pos.mpr h0
  have ht := sqrt_pos.mpr hr
  have hr1 : √s ≤ 1 := sqrt_le_one.mpr hs1.le
  have ht1 : √√s ≤ 1 := sqrt_le_one.mpr hr1
  have e1 : √√s ^ 2 = √s := sq_sqrt hr.le
  have a1 := N.h _ hr
  have a2 := bd_h hr
  have a3 := h_nonneg hr
  have hy := yy_pos hr
  have a6 : √s / (yy √s * (1 + √s)) ≤ √√s := by
    rw [div_le_iff₀ (by positivity)]
    have : √√s ≤ yy √s := sqrt_le_yy hr
    calc √s = √√s * √√s := by rw [← sq, e1]
      _ ≤ √√s * (yy √s * (1 + √s)) := by
          refine mul_le_mul_of_nonneg_left ?_ ht.le
          nlinarith
  have a7 : psh √s ≤ 2 * √√s := by
    refine a2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : √s ≤ √√s := by nlinarith
    nlinarith
  have b1 : |h √s| ≤ (2 + δ) * √√s := by
    have c1 : h √s = psh √s + (h √s - psh √s) := by ring
    rw [c1]
    refine (abs_add _ _).trans ?_
    rw [abs_of_nonneg a3]
    have := a1.trans (mul_le_mul_of_nonneg_left a6 hδ)
    linarith
  rw [q14 h0, uH, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have e3 : (√√s)⁻¹ * √s = √√s := by
    rw [inv_mul_eq_div, div_eq_iff ht.ne', ← sq, e1]
  rw [mul_assoc, e3]; exact b1

theorem ap_M (N : Near δ W h m) (hδ : 0 ≤ δ) : OO (-(1 / 2)) (uM m) := by
  refine ⟨δ, hδ, fun s h0 _ => ?_⟩
  have hr := sqrt_pos.mpr h0
  have a1 := N.m _ hr
  rw [q12 h0, uM, abs_div, abs_of_pos (pow_pos hr 3), div_le_iff₀ (pow_pos hr 3)]
  have e : δ * (√s)⁻¹ * √s ^ 3 = δ * √s ^ 2 := by
    have h3 : √s ^ 3 = √s * √s ^ 2 := by ring
    rw [mul_assoc, h3, inv_mul_cancel_left₀ hr.ne']
  rw [e]
  refine a1.trans (mul_le_mul_of_nonneg_left ?_ hδ)
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))

theorem ap_p (N : Near δ W h m) (hδ : 0 ≤ δ) (Q : Rough W1 h1 σ) : OO (-(1 / 4)) (fun s => s * uw W W1 s) := by
  obtain ⟨C, hC, H⟩ := Q.ex
  have a : OO (-(1 / 4)) (fun s => W1 √s / √s) := by
    refine ⟨C, hC, fun s h0 hs1 => ?_⟩
    have hr := sqrt_pos.mpr h0
    have ht := sqrt_pos.mpr hr
    have hr1 : √s < 1 := by rw [sqrt_lt' one_pos]; simpa using hs1
    have e1 : √√s ^ 2 = √s := sq_sqrt hr.le
    rw [q14 h0, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine (H _ hr hr1).1.trans (le_of_eq ?_)
    have h3 : (√√s)⁻¹ * √s = √√s := by rw [inv_mul_eq_div, div_eq_iff ht.ne', ← sq, e1]
    rw [mul_assoc, h3]
  refine (a.add ((ap_U N hδ).smul 2)).neg.congr fun s h0 _ => ?_
  have := h0.ne'
  unfold uw; field_simp; ring

theorem ap_q (N : Near δ W h m) (hδ : 0 ≤ δ) (Q : Rough W1 h1 σ) : OO (-(1 / 4)) (fun s => s * uz h h1 s) := by
  obtain ⟨C, hC, H⟩ := Q.ex
  have a : OO (-(1 / 4)) (fun s => h1 √s) := by
    refine ⟨C, hC, fun s h0 hs1 => ?_⟩
    have hr := sqrt_pos.mpr h0
    have ht := sqrt_pos.mpr hr
    have hr1 : √s < 1 := by rw [sqrt_lt' one_pos]; simpa using hs1
    rw [q14 h0, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact (H _ hr hr1).2
  refine (a.sub (ap_H N hδ)).congr fun s h0 _ => ?_
  have := h0.ne'
  unfold uz; field_simp

/-- 五つの関数は 0 の近くで有界。U と H は極限をもつ -/
theorem bounds (R : RadialEYMH al W W1 h h1 m σ) (N : Near δ W h m) (hδ : 0 ≤ δ) (Q : Rough W1 h1 σ)
    (hn : ∀ s, 0 < s → 1 / 2 ≤ pn s (uM m s)) :
    OO 0 (uM m) ∧ OO 0 (uw W W1) ∧ OO 0 (uz h h1) ∧ (∃ l, Tendsto (uU W) (𝓝[>] 0) (𝓝 l)) ∧
      ∃ l, Tendsto (uH h) (𝓝[>] 0) (𝓝 l) := by
  have nz : ∀ s, 0 < s → pn s (uM m s) ≠ 0 := fun s hs h => by
    have := hn s hs; rw [h] at this; norm_num at this
  have aU := ap_U N hδ
  have aH := ap_H N hδ
  have aM := ap_M N hδ
  have ap := ap_p N hδ Q
  have aq := ap_q N hδ Q
  have vw : Van 5 (uw W W1) := ap.div_s.van (by norm_num)
  have vz : Van 5 (uz h h1) := aq.div_s.van (by norm_num)
  have vM : Van 3 (uM m) := aM.van (by norm_num)
  have fF : ∀ {β : ℝ}, -(1 / 4) ≤ β → β ≤ 0 → OO β (uU W) → OO β (uH h) → OO (2 * β) (uM m) →
      OO β (fun s => s * uw W W1 s) → OO (3 * β) (fun s => F0 al (uU W s) (uH h s)
        + s * F1 al s (uU W s) (uH h s) (uM m s) (uw W W1 s)) := fun b1 b2 x1 x2 x3 x4 =>
    (OO.div (b_Fn (al := al) b1 b2 x1 x2 x3 x4) hn).congr fun s h0 _ => F_split al _ _ _ _ _ (nz s h0)
  have fG : ∀ {β : ℝ}, -(1 / 4) ≤ β → β ≤ 0 → OO β (uU W) → OO β (uH h) → OO (2 * β) (uM m) →
      OO β (fun s => s * uz h h1 s) → OO (3 * β) (fun s => G0 al (uU W s) (uH h s) (uM m s)
        + s * G1 al s (uU W s) (uH h s) (uM m s) (uz h h1 s)) := fun b1 b2 x1 x2 x3 x4 =>
    (OO.div (b_Gn (al := al) b1 b2 x1 x2 x3 x4) hn).congr fun s h0 _ => G_split al _ _ _ _ _ (nz s h0)
  have aM' : OO (2 * (-(1 / 4))) (uM m) := aM.mono (by norm_num)
  have w1 : OO (-(3 / 4)) (uw W W1) :=
    (OO.decay (by norm_num) (fF le_rfl (by norm_num) aU aH aM' ap) (raw_ew R) vw).mono (by norm_num)
  have z1 : OO (-(3 / 4)) (uz h h1) :=
    (OO.decay (by norm_num) (fG le_rfl (by norm_num) aU aH aM' aq) (raw_ez R) vz).mono (by norm_num)
  obtain ⟨U0, lU⟩ := bdd_lim (fun s hs => raw_dU R hs) w1
  obtain ⟨H0, lH⟩ := bdd_lim (fun s hs => raw_dH R hs) z1
  have p0 : OO 0 (fun s => s * uw W W1 s) := (OO.id.mul w1).mono (by norm_num)
  have q0 : OO 0 (fun s => s * uz h h1 s) := (OO.id.mul z1).mono (by norm_num)
  have M0 : OO 0 (uM m) := by
    refine OO.decay (by norm_num) (((b_En U0 H0 aM p0 q0).smul al).congr fun s _ _ => ?_) (raw_eM R) vM
    rw [← e_split]; ring
  have M0' : OO (2 * 0) (uM m) := M0.mono (by norm_num)
  exact ⟨M0,
    (OO.decay (by norm_num) (fF (by norm_num) le_rfl U0 H0 M0' p0) (raw_ew R) vw).mono (by norm_num),
    (OO.decay (by norm_num) (fG (by norm_num) le_rfl U0 H0 M0' q0) (raw_ez R) vz).mono (by norm_num), lU, lH⟩

/-- 極限の値で延ばすと、中心の系をみたす -/
theorem raw_sys (R : RadialEYMH al W W1 h h1 m σ) (N : Near δ W h m) (hδ : 0 ≤ δ) (Q : Rough W1 h1 σ)
    (hn : ∀ r, 0 < r → 1 / 2 ≤ nn m r) :
    ∃ a b c d e, Sys al (ex a (uU W)) (ex b (uH h)) (ex c (uM m)) (ex d (uw W W1)) (ex e (uz h h1)) := by
  have hn' : ∀ s, 0 < s → 1 / 2 ≤ pn s (uM m s) := fun s hs => by
    have h1 := hn _ (sqrt_pos.mpr hs)
    rwa [n_of hs, sq_sqrt hs.le] at h1
  obtain ⟨M0, w0, z0, ⟨a, la⟩, b, lb⟩ := bounds R N hδ Q hn'
  refine ⟨a, b, al * e0 a b / 3, F0 al a b / 5, G0 al a b (al * e0 a b / 3) / 5, ?_⟩
  constructor
  · exact ex_cont (fun s hs => (raw_dU R hs).continuousAt.continuousWithinAt) la
  · exact ex_cont (fun s hs => (raw_dH R hs).continuousAt.continuousWithinAt) lb
  · intro s hs
    rw [ex_pos _ _ hs]
    exact (raw_dU R hs).congr_of_eventuallyEq (ex_ev _ _ hs)
  · intro s hs
    rw [ex_pos _ _ hs]
    exact (raw_dH R hs).congr_of_eventuallyEq (ex_ev _ _ hs)
  · intro s hs
    rcases eq_or_lt_of_le hs with h | h
    · subst h; unfold pn; norm_num
    · rw [ex_pos _ _ h]; exact hn' s h
  · intro s hs
    have x := (raw_eM R s hs).congr_of_eventuallyEq (ex_ev (al * e0 a b / 3) _ hs)
    simpa only [ex_pos _ _ hs] using x
  · intro s hs
    have x := (raw_ew R s hs).congr_of_eventuallyEq (ex_ev (F0 al a b / 5) _ hs)
    simpa only [ex_pos _ _ hs] using x
  · intro s hs
    have x := (raw_ez R s hs).congr_of_eventuallyEq (ex_ev (G0 al a b (al * e0 a b / 3) / 5) _ hs)
    simpa only [ex_pos _ _ hs] using x
  · exact ex_OO M0
  · exact ex_OO w0
  · exact ex_OO z0
  · simp only [ex_zero, zero_mul, add_zero]
  · simp only [ex_zero, zero_mul, add_zero]
  · simp only [ex_zero, zero_mul, add_zero]

/-! ### 中心での滑らかさ -/

/-- 中心で滑らかな動径関数:r² の C^∞ 関数で書ける -/
structure SmoothCentre (W h m σ : ℝ → ℝ) (U H M S : ℝ → ℝ) : Prop where
  sU : ContDiffOn ℝ (⊤ : ℕ∞) U (Ici 0)
  sH : ContDiffOn ℝ (⊤ : ℕ∞) H (Ici 0)
  sM : ContDiffOn ℝ (⊤ : ℕ∞) M (Ici 0)
  sS : ContDiffOn ℝ (⊤ : ℕ∞) S (Ici 0)
  np : ∀ s, 0 ≤ s → 0 < 1 - 2 * s * M s
  S0 : ∀ s, 0 ≤ s → 0 < S s
  W_eq : ∀ r, 0 < r → W r = 1 - r ^ 2 * U (r ^ 2)
  h_eq : ∀ r, 0 < r → h r = r * H (r ^ 2)
  m_eq : ∀ r, 0 < r → m r = r ^ 3 * M (r ^ 2)
  σ_eq : ∀ r, 0 < r → σ r = S (r ^ 2)

theorem smooth_centre (R : RadialEYMH al W W1 h h1 m σ) (hal : 0 ≤ al) (N : Near δ W h m) (hδ : 0 ≤ δ)
    (Q : Rough W1 h1 σ) (hn : ∀ r, 0 < r → 1 / 2 ≤ nn m r) : ∃ U H M S, SmoothCentre W h m σ U H M S := by
  obtain ⟨a, b, c, d, e, S⟩ := raw_sys R N hδ Q hn
  have sm := S.reg
  set U := ex a (uU W) with hU
  set H := ex b (uH h) with hH
  set M := ex c (uM m) with hM
  set w := ex d (uw W W1) with hw
  set z := ex e (uz h h1) with hz
  -- σ
  set q : ℝ → ℝ := fun s => al * (2 * (2 * U s + s * w s) ^ 2 + (H s + s * z s) ^ 2) with hq
  have sq : ∀ k : ℕ, ContDiffOn ℝ k q (Ici 0) := fun k => by
    obtain ⟨k1, k2, -, k4, k5⟩ := sm k
    have i : ContDiffOn ℝ k (fun s : ℝ => s) (Ici 0) := contDiffOn_id
    exact contDiffOn_const.mul ((contDiffOn_const.mul (((contDiffOn_const.mul k1).add (i.mul k4)).pow 2)).add
      ((k2.add (i.mul k5)).pow 2))
  have dσ : ∀ s, 0 < s → HasDerivAt (fun t => σ √t) (σ √s * q s / 2) s := by
    intro s hs
    have hr := sqrt_pos.mpr hs
    have hr' := hr.ne'
    have x := comp_sq hs (R.lapse _ hr)
    have y := alg_S al (uU W s) (uH h s) (uw W W1 s) (uz h h1 s) hr'
    rw [← W1_of hs, ← h1_of hs, sq_sqrt hs.le] at y
    convert x using 1
    show σ √s * (al * (2 * (2 * U s + s * w s) ^ 2 + (H s + s * z s) ^ 2)) / 2
      = σ √s * enS al √s (W1 √s) (h1 √s) * (1 / (2 * √s))
    rw [y, h1_of (h := h) (h1 := h1) hs, sq_sqrt hs.le, hU, hH, hw, hz, ex_pos _ _ hs, ex_pos _ _ hs, ex_pos _ _ hs, ex_pos _ _ hs]
    field_simp; ring
  obtain ⟨σ₀, hσ0, hσ⟩ := Q.low
  have mσ : MonotoneOn (fun t => σ √t) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs => (dσ s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ioi] at hs
      exact (dσ s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      rw [(dσ s hs).deriv]
      have := R.σpos _ (sqrt_pos.mpr hs)
      rw [hq]; positivity
  have bσ : OO 0 (fun t => σ √t) := by
    refine ⟨σ √1, (R.σpos _ (sqrt_pos.mpr one_pos)).le, fun s h0 h1 => ?_⟩
    rw [rpow_zero, mul_one, abs_of_pos (R.σpos _ (sqrt_pos.mpr h0))]
    exact mσ h0 (mem_Ioi.mpr one_pos) h1.le
  have bq : OO 0 q := OO.of_cont (sq 0).continuousOn
  obtain ⟨-, l, hl⟩ := bdd_lim dσ ((bσ.mul0 bq).mono (by norm_num))
  have hl0 : σ₀ ≤ l := by
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using hσ _ (sqrt_pos.mpr hs)
  have cS : ContinuousOn (ex l fun t => σ √t) (Ici 0) :=
    ex_cont (fun s hs => (dσ s hs).continuousAt.continuousWithinAt) hl
  have dS : ∀ s, 0 < s → HasDerivAt (ex l fun t => σ √t) (((ex l fun t => σ √t) s * q s) / 2) s := by
    intro s hs
    rw [ex_pos _ _ hs]
    exact (dσ s hs).congr_of_eventuallyEq (ex_ev _ _ hs)
  have sS : ∀ k : ℕ, ContDiffOn ℝ k (ex l fun t => σ √t) (Ici 0) := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero]; exact contDiffOn_zero.mpr cS
    | succ k ih => push_cast; exact ext_deriv cS dS (ih.mul (sq k))
  have hsq : ∀ r : ℝ, 0 < r → √(r ^ 2) = r := fun r hr => sqrt_sq hr.le
  refine ⟨U, H, M, ex l fun t => σ √t, ?_⟩
  constructor
  · exact contDiffOn_infty.mpr fun k => (sm k).1
  · exact contDiffOn_infty.mpr fun k => (sm k).2.1
  · exact contDiffOn_infty.mpr fun k => (sm k).2.2.1
  · exact contDiffOn_infty.mpr sS
  · intro s hs
    have := S.np s hs
    unfold pn at this; linarith
  · intro s hs
    rcases eq_or_lt_of_le hs with h | h
    · subst h; rw [ex_zero]; linarith
    · rw [ex_pos _ _ h]; exact R.σpos _ (sqrt_pos.mpr h)
  · intro r hr
    have x := W_of (W := W) (pow_pos hr 2)
    rw [hsq r hr] at x
    rw [hU, ex_pos _ _ (pow_pos hr 2)]; exact x
  · intro r hr
    have x := h_of (h := h) (pow_pos hr 2)
    rw [hsq r hr] at x
    rw [hH, ex_pos _ _ (pow_pos hr 2)]; exact x
  · intro r hr
    have hr' := hr.ne'
    rw [hM, ex_pos _ _ (pow_pos hr 2), uM, hsq r hr]; field_simp
  · intro r hr
    rw [ex_pos _ _ (pow_pos hr 2), hsq r hr]

end raw

/-! ### ℝ³ の場 -/

section fields
variable {W h m σ U H M S : ℝ → ℝ}

/-- ゲージ場 A_i^a = Σ_j ε_aij x_j U(|x|²) -/
noncomputable def hgA (U : ℝ → ℝ) (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ := (∑ j, eps3 a i j * x j) * U (rsq x)
/-- Higgs 場 φ^a = x_a H(|x|²) -/
noncomputable def hgPhi (H : ℝ → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ := x a * H (rsq x)
/-- 空間の計量 g_ij = δ_ij + x_i x_j 2M/(1 − 2|x|²M) -/
noncomputable def hgG (M : ℝ → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (if i = j then 1 else 0) + x i * x j * (2 * M (rsq x) / (1 - 2 * rsq x * M (rsq x)))
/-- −g_tt = N σ² -/
noncomputable def hgT (M S : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ := (1 - 2 * rsq x * M (rsq x)) * S (rsq x) ^ 2

/-- 場と計量の成分は、中心も含めて ℝ³ 全体で C^∞ -/
theorem hedgehog_smooth (C : SmoothCentre W h m σ U H M S) :
    (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hgA U i a)) ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hgPhi H a)) ∧
    (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (hgG M i j)) ∧ ContDiff ℝ (⊤ : ℕ∞) (hgT M S) ∧ ∀ x, 0 < hgT M S x := by
  have hc : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0) → ContDiff ℝ (⊤ : ℕ∞) (fun x => f (rsq x)) :=
    fun hf => hf.comp_contDiff rsq_contDiff rsq_nonneg
  have hx : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => x i) := fun i => contDiff_apply ℝ ℝ i
  have hN : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1 - 2 * rsq x * M (rsq x)) :=
    contDiff_const.sub ((contDiff_const.mul rsq_contDiff).mul (hc C.sM))
  refine ⟨fun i a => ?_, fun a => (hx a).mul (hc C.sH), fun i j => ?_, hN.mul ((hc C.sS).pow 2), fun x => ?_⟩
  · exact (ContDiff.sum fun j _ => contDiff_const.mul (hx j)).mul (hc C.sU)
  · exact contDiff_const.add (((hx i).mul (hx j)).mul
      ((contDiff_const.mul (hc C.sM)).div hN fun x => (C.np _ (rsq_nonneg x)).ne'))
  · exact mul_pos (C.np _ (rsq_nonneg x)) (pow_pos (C.S0 _ (rsq_nonneg x)) 2)

end fields

/-- 小さい結合で、4 次元の方程式の全成分をみたし、中心でも滑らかな、重力を入れた単極子がある -/
theorem exists_smooth_gravitating : ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ K ∧ ∀ ε, 0 < ε → ε < ε₀ →
    ∃ W W1 h h1 m σ U H M S : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧
      (∀ r, 0 < r → EYMH4 (ε ^ 2) (lap m σ) (rad m) W h r) ∧ Near (K * ε ^ 2) W h m ∧
      (∀ r, 0 < r → 1 / 2 ≤ nn m r) ∧ Tendsto σ atTop (𝓝 1) ∧ SmoothCentre W h m σ U H M S := by
  obtain ⟨ε₀, K, h0, hK, X⟩ := exists_gravitating_four_dim
  refine ⟨ε₀, K, h0, hK, fun ε he he1 => ?_⟩
  obtain ⟨W, W1, h, h1, m, σ, a1, a2, a3, a4, a5, a6⟩ := X ε he he1
  obtain ⟨U, H, M, S, a7⟩ := smooth_centre a1 (sq_nonneg ε) a3 (by positivity) a6 (fun r hr => (a4 r hr).1)
  exact ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, a2, a3, fun r hr => (a4 r hr).1, a5, a7⟩

end CFT.MonopoleCentre
