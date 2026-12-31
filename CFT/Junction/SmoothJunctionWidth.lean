/-
  首と帽子の滑らかなつなぎ目、6 段目:つなぎ目の幅は e の程度で、r'' は有界

  首の半径 1、時間対称、電場なし、G = 1。dl = Λ ds が切り口に沿った長さで、_l は l による微分。

  定理 exists_thin_junction:m ≥ 1、e₁ > 0 と、e によらない C があり、0 < e < e₁ のどの e にも、s < m + 3/2 で
  C^∞ の Λ > 0、r ≥ 1/2、W があって、次をみたす。
    * 切り口の拘束 Constr をみたす
    * s ≤ 0 では厳密な首、1 + m ≤ s では厳密な帽子(SmoothJunctionGlue と同じ)
    * つなぎ目 0 ≤ s ≤ 1 + m の長さ ∫Λ ds は C·e 以下
    * 0 ≤ s < m + 3/2 で |r − 1| ≤ C e²、|W| ≤ C e、|r_l| ≤ C e、|W_l| ≤ C、|r_ll| ≤ C
    * r_ll は、首(s < 0)では 0、帽子(1 + m < s)では −r
  だから、つなぎ目はいくらでも短くでき、r_ll は有界のまま 0 から −r へ移る。

  断り:つなぎ目の中で r_ll が 0 と −r の間にあるとは言っていない(数値では途中で約 −1.8 まで下がる)。帽子の部分は細い帯 1 + m ≤ s < m + 3/2 だけで、
  極まで延ばして閉じることは次の段。時間発展は扱わない。
-/
import CFT.Junction.SmoothJunctionGlue

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-- r の、長さによる 1 階微分 -/
noncomputable def dl (L f : ℝ → ℝ) (s : ℝ) : ℝ := deriv f s / L s

/-- 拘束を y = r_ll について解いた形の評価(数の不等式) -/
theorem bound_alg {r y a b w A B D : ℝ}
    (h : r * y + (a ^ 2 - 1) / 2 + 1 ^ 2 * b ^ 2 + 1 ^ 2 * (1 - w ^ 2) ^ 2 / (2 * r ^ 2) = 0) (hr : 1 / 2 ≤ r)
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hD : |w| ≤ D) : |y| ≤ 1 + A ^ 2 + 2 * B ^ 2 + 4 * (1 + D ^ 2) ^ 2 := by
  have ha := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
  have hb := sq_le_sq' (abs_le.mp hB).1 (abs_le.mp hB).2
  have hd := sq_le_sq' (abs_le.mp hD).1 (abs_le.mp hD).2
  have a0 := sq_nonneg a
  have b0 := sq_nonneg b
  have w0 := sq_nonneg w
  have u : (1 - w ^ 2) ^ 2 ≤ (1 + D ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have r2 : 1 / 2 ≤ 2 * r ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr 2
    linarith
  have q0 : 0 ≤ 1 ^ 2 * (1 - w ^ 2) ^ 2 / (2 * r ^ 2) := by positivity
  have q : 1 ^ 2 * (1 - w ^ 2) ^ 2 / (2 * r ^ 2) ≤ 2 * (1 + D ^ 2) ^ 2 := by
    rw [one_pow, one_mul]
    calc (1 - w ^ 2) ^ 2 / (2 * r ^ 2) ≤ (1 + D ^ 2) ^ 2 / (1 / 2) :=
          div_le_div₀ (sq_nonneg _) u (by norm_num) r2
      _ = 2 * (1 + D ^ 2) ^ 2 := by ring
  have A0 := sq_nonneg A
  have B0 := sq_nonneg B
  have ab : |r * y| ≤ (1 + A ^ 2 + 2 * B ^ 2 + 4 * (1 + D ^ 2) ^ 2) / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)] at ab
  have := mul_le_mul_of_nonneg_right hr (abs_nonneg y)
  linarith

/-- 拘束から r_ll の評価が出る -/
theorem rll_bound {L r W : ℝ → ℝ} {s A B D : ℝ} (hc : Constr 1 L r W s) (hr : 1 / 2 ≤ r s)
    (hA : |dl L r s| ≤ A) (hB : |dl L W s| ≤ B) (hD : |W s| ≤ D) :
    |dl L (dl L r) s| ≤ 1 + A ^ 2 + 2 * B ^ 2 + 4 * (1 + D ^ 2) ^ 2 := bound_alg hc hr hA hB hD

/-- 帽子の上では r_l = −sin θ、r_ll = −r -/
theorem cap_rll {L r θ : ℝ → ℝ} {a b : ℝ} (hL : ∀ s ∈ Ioo a b, 0 < L s) (hθ : ∀ s ∈ Ioo a b, HasDerivAt θ (L s) s)
    (hr : ∀ s ∈ Ioo a b, r s = Real.cos (θ s)) {s : ℝ} (hs : s ∈ Ioo a b) : dl L (dl L r) s = -r s := by
  have near : ∀ y ∈ Ioo a b, ∀ᶠ z in 𝓝 y, z ∈ Ioo a b := fun y hy => isOpen_Ioo.mem_nhds hy
  have h1 : ∀ y ∈ Ioo a b, dl L r y = -Real.sin (θ y) := by
    intro y hy
    have e : r =ᶠ[𝓝 y] fun z => Real.cos (θ z) := (near y hy).mono hr
    unfold dl
    rw [e.deriv_eq, ((hθ y hy).cos).deriv, mul_div_assoc, div_self (hL y hy).ne', mul_one]
  have e : dl L r =ᶠ[𝓝 s] fun z => -Real.sin (θ z) := (near s hs).mono h1
  show deriv (dl L r) s / L s = _
  rw [e.deriv_eq, ((hθ s hs).sin.neg).deriv, hr s hs, neg_div, mul_div_assoc, div_self (hL s hs).ne', mul_one]

/-- 首の上では r_ll = 0 -/
theorem neck_rll {L r : ℝ → ℝ} (hr : ∀ s ≤ 0, r s = 1) {s : ℝ} (hs : s < 0) : dl L (dl L r) s = 0 := by
  have h1 : ∀ y < 0, dl L r y = 0 := by
    intro y hy
    have e : r =ᶠ[𝓝 y] fun _ => (1 : ℝ) := (gt_mem_nhds hy).mono fun z hz => hr z (le_of_lt hz)
    unfold dl; rw [e.deriv_eq, deriv_const, zero_div]
  have e : dl L r =ᶠ[𝓝 s] fun _ => (0 : ℝ) := (gt_mem_nhds hs).mono h1
  show deriv (dl L r) s / L s = 0
  rw [e.deriv_eq, deriv_const, zero_div]

/-! ### 一様な評価 -/

/-- 箱 [0, e₁] × [0, K] × [1/2, m + 3/2] の上の一様な上界と、ξ' の正の下界(ξ と ξ' の上界は s ∈ [0, m + 3/2]) -/
theorem uniform {m e1 K : ℝ} {g : ℝ → ℝ → ℝ} (hm : 0 < m) (H : IsStart (m + 2) e1 g) (h1 : 0 < e1) (hK : 0 < K) :
    ∃ M δ : ℝ, 1 ≤ M ∧ 0 < δ ∧
      (∀ e ∈ Icc 0 e1, ∀ s ∈ Icc 0 (m + 3 / 2), |I2 g e s| ≤ M ∧ |I1 g e s| ≤ M) ∧
      (∀ e ∈ Icc 0 e1, ∀ s ∈ Icc (1 / 2) (m + 3 / 2), δ ≤ I1 g e s) ∧
      ∀ e ∈ Icc 0 e1, ∀ k ∈ Icc 0 K, ∀ s ∈ Icc (1 / 2) (m + 3 / 2),
        |wE m g e k s| ≤ M ∧ |wE' m g e k s| ≤ M ∧ |ZZ m g (e, k) s| ≤ M := by
  have c2 : IsCompact (Icc 0 e1 ×ˢ Icc 0 (m + 3 / 2)) := isCompact_Icc.prod isCompact_Icc
  have c2' : IsCompact (Icc 0 e1 ×ˢ Icc (1 / 2) (m + 3 / 2)) := isCompact_Icc.prod isCompact_Icc
  have c3 : IsCompact ((Icc 0 e1 ×ˢ Icc 0 K) ×ˢ Icc (1 / 2) (m + 3 / 2)) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨M1, b1⟩ := c2.exists_bound_of_continuousOn (I2_continuous H.1).continuousOn
  obtain ⟨M2, b2⟩ := c2.exists_bound_of_continuousOn (I1_continuous H.1).continuousOn
  obtain ⟨M3, b3⟩ := c3.exists_bound_of_continuousOn (H.w_continuous (m := m)).continuousOn
  obtain ⟨M4, b4⟩ := c3.exists_bound_of_continuousOn (H.w'_continuous (m := m)).continuousOn
  obtain ⟨M5, b5⟩ := c3.exists_bound_of_continuousOn (H.ZZ_continuous (m := m)).continuousOn
  have ne : (Icc 0 e1 ×ˢ Icc (1 / 2) (m + 3 / 2)).Nonempty := ⟨(0, 1 / 2), ⟨le_rfl, h1.le⟩, le_rfl, by show (1 / 2 : ℝ) ≤ _; linarith⟩
  obtain ⟨y, hy, hmin⟩ := c2'.exists_isMinOn ne (I1_continuous H.1).continuousOn
  refine ⟨1 + |M1| + |M2| + |M3| + |M4| + |M5|, I1 g y.1 y.2, by
    have := abs_nonneg M1; have := abs_nonneg M2; have := abs_nonneg M3; have := abs_nonneg M4; have := abs_nonneg M5
    linarith, H.v_pos _ (lt_of_lt_of_le (by norm_num) hy.2.1), fun e he s hs => ?_, fun e he s hs => hmin (a := (e, s)) ⟨he, hs⟩,
    fun e he k hk s hs => ?_⟩
  all_goals
    have n1 := abs_nonneg M1; have n2 := abs_nonneg M2; have n3 := abs_nonneg M3; have n4 := abs_nonneg M4; have n5 := abs_nonneg M5
    have l1 := le_abs_self M1; have l2 := le_abs_self M2; have l3 := le_abs_self M3; have l4 := le_abs_self M4; have l5 := le_abs_self M5
  · have p1 : |I2 g e s| ≤ M1 := b1 (e, s) ⟨he, hs⟩
    have p2 : |I1 g e s| ≤ M2 := b2 (e, s) ⟨he, hs⟩
    constructor <;> linarith
  · have p3 : |wE m g e k (cl m s)| ≤ M3 := b3 ((e, k), s) ⟨⟨he, hk⟩, hs⟩
    have p4 : |wE' m g e k (cl m s)| ≤ M4 := b4 ((e, k), s) ⟨⟨he, hk⟩, hs⟩
    have p5 : |ZZ m g (e, k) s| ≤ M5 := b5 ((e, k), s) ⟨⟨he, hk⟩, hs⟩
    rw [cl_eq hs] at p3 p4
    exact ⟨by linarith, by linarith, by linarith⟩

/-- 目盛りの上下の評価 -/
theorem Glue.LG_bounds {m e1 : ℝ} {g : ℝ → ℝ → ℝ} {e k M δ c : ℝ} (G : Glue m e1 g e k) (hM : 0 < M) (hc : 0 < c)
    {s : ℝ} (hs : s ∈ Icc (1 / 2) (m + 3 / 2)) (v1 : I1 g e s ≤ M) (v2 : δ ≤ I1 g e s) (hδ : 0 < δ)
    (z1 : c ≤ ZZ m g (e, k) s) (z2 : ZZ m g (e, k) s ≤ M) :
    LG m g e k s ≤ M * √(1 / c) * e ∧ δ * √(1 / (2 * M)) * e ≤ LG m g e k s := by
  have r1 := G.r_ge (show s ≤ m + 2 by linarith [hs.2])
  have r2 : rJ g e s ≤ 1 := by
    have := mul_nonneg (sq_nonneg e) (G.H.x_pos e (show 0 < s by linarith [hs.1])).le
    unfold rJ; linarith
  have z0 : 0 < ZZ m g (e, k) s := hc.trans_le z1
  have a : √(rJ g e s / ZZ m g (e, k) s) ≤ √(1 / c) := Real.sqrt_le_sqrt (div_le_div₀ zero_le_one r2 hc z1)
  have b : √(1 / (2 * M)) ≤ √(rJ g e s / ZZ m g (e, k) s) := by
    refine Real.sqrt_le_sqrt ?_
    rw [show 1 / (2 * M) = (1 / 2) / M by field_simp]
    exact div_le_div₀ (by linarith) r1 z0 z2
  unfold LG
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul v1 a (Real.sqrt_nonneg _) hM.le) G.e0.le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul v2 b (Real.sqrt_nonneg _) (hδ.le.trans v2)) G.e0.le

/-- つなぎ目の W の微分 -/
theorem Glue.W_hasDeriv {m e1 : ℝ} {g : ℝ → ℝ → ℝ} {e k : ℝ} (G : Glue m e1 g e k) {s : ℝ} (hs : s ∈ Icc 0 (m + 3 / 2)) :
    ∃ w', HasDerivAt (WJ m g e k) (-(e * w')) s ∧ (s ≤ 1 / 2 ∧ w' = st s ∨ 1 / 2 ≤ s ∧ w' = wE' m g e k s) := by
  rcases le_total s (1 / 2) with h | h
  · refine ⟨st s, (((om_hasDeriv s).const_mul e).neg).congr_of_eventuallyEq ?_, Or.inl ⟨h, rfl⟩⟩
    filter_upwards [gt_mem_nhds (show s < 1 by linarith)] with y hy
    show -(e * ww m (qE g e) k y) = -(e * om y)
    rw [ww_start G.hm (le_of_lt hy)]
  · exact ⟨wE' m g e k s, ((G.w_hasDeriv (by linarith) (by linarith [hs.2])).const_mul e).neg, Or.inr ⟨h, rfl⟩⟩

/-- 厳密な首と厳密な帽子を、長さ O(e) の C^∞ のつなぎ目でつなぎ、拘束を厳密にみたす初期データの族。
r_ll は e によらず有界 -/
theorem exists_thin_junction : ∃ m e1 C : ℝ, 1 ≤ m ∧ 0 < e1 ∧ ∀ e, 0 < e → e < e1 → ∃ L r W θ : ℝ → ℝ,
    (ContDiffOn ℝ (⊤ : ℕ∞) L (Iio (m + 3 / 2)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) r (Iio (m + 3 / 2)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W (Iio (m + 3 / 2))) ∧
    (∀ s < m + 3 / 2, 0 < L s ∧ 1 / 2 ≤ r s ∧ Constr 1 L r W s) ∧
    (∀ s ≤ 0, L s = e ∧ r s = 1 ∧ W s = 0) ∧
    (∀ s ∈ Ico (1 + m) (m + 3 / 2), 0 < θ s ∧ θ s < Real.pi / 2 ∧ HasDerivAt θ (L s) s ∧
      r s = Real.cos (θ s) ∧ W s = -Real.sin (θ s)) ∧
    (∫ s in (0 : ℝ)..(1 + m), L s) ≤ C * e ∧
    (∀ s ∈ Ico 0 (m + 3 / 2), L s ≤ C * e ∧ |r s - 1| ≤ C * e ^ 2 ∧ |W s| ≤ C * e ∧
      |dl L r s| ≤ C * e ∧ |dl L W s| ≤ C ∧ |dl L (dl L r) s| ≤ C) ∧
    (∀ s < 0, dl L (dl L r) s = 0) ∧ ∀ s ∈ Ioo (1 + m) (m + 3 / 2), dl L (dl L r) s = -r s := by
  obtain ⟨m, K, c, e1, hm, K0, c0, e1p, g, H, h⟩ := exists_shoot
  have m0 : 0 < m := by linarith
  obtain ⟨M, δ, M1, δ0, bv, bδ, bw⟩ := uniform m0 H e1p K0
  have M0 : 0 < M := by linarith
  -- 定数
  let p := 1 + M * √(1 / c)
  let κ := min 1 (δ * √(1 / (2 * M)))
  have p1 : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have κ0 : 0 < κ := lt_min one_pos (mul_pos δ0 (Real.sqrt_pos.mpr (by positivity)))
  let N := M / κ
  have N0 : 0 < N := div_pos M0 κ0
  let R := 1 + (N * e1) ^ 2 + 2 * N ^ 2 + 4 * (1 + (M * e1) ^ 2) ^ 2
  have R0 : 0 < R := by positivity
  let C := p * (1 + m) + M + N + R
  have Cp : p ≤ C := by
    have : p * 1 ≤ p * (1 + m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    simp only [C]; linarith
  have q0 : 0 ≤ p * (1 + m) := by positivity
  have CM : M ≤ C := by simp only [C]; linarith
  have CN : N ≤ C := by simp only [C]; linarith
  have CR : R ≤ C := by simp only [C]; linarith
  refine ⟨m, e1, C, hm, e1p, fun e e0 he => ?_⟩
  have ae : |e| < e1 := by rwa [abs_of_pos e0]
  obtain ⟨k, k0, kK, hZ, hc⟩ := h e ae
  have G : Glue m e1 g e k := ⟨m0, H, e0, ae.le, hZ, fun s hs => c0.trans_le (hc s hs)⟩
  have ie : e ∈ Icc 0 e1 := ⟨e0.le, he.le⟩
  have ik : k ∈ Icc 0 K := ⟨k0.le, kK.le⟩
  -- 目盛りの評価
  have Lb : ∀ s ≤ m + 3 / 2, LJ m g e k s ≤ p * e ∧ κ * e ≤ LJ m g e k s := by
    intro s hs
    rcases le_total s (1 / 2) with h | h
    · have : LJ m g e k s = e := by unfold LJ; rw [if_pos (by linarith)]
      rw [this]
      exact ⟨le_mul_of_one_le_left e0.le p1, mul_le_of_le_one_left e0.le (min_le_left _ _)⟩
    · have hs' : s ∈ Icc (1 / 2) (m + 3 / 2) := ⟨h, hs⟩
      obtain ⟨a, b⟩ := G.LG_bounds M0 c0 hs' ((le_abs_self _).trans (bv e ie s ⟨by linarith, hs⟩).2) (bδ e ie s hs') δ0
        (hc s hs') ((le_abs_self _).trans (bw e ie k ik s hs').2.2)
      rw [G.LJ_eq h]
      exact ⟨a.trans (mul_le_mul_of_nonneg_right (by simp only [p]; linarith) e0.le),
        (mul_le_mul_of_nonneg_right (min_le_right _ _) e0.le).trans b⟩
  have cN : M = N * κ := (div_mul_cancel₀ M κ0.ne').symm
  have capθ := fun s (hs : s ∈ Ico (1 + m) (m + 3 / 2)) => G.cap hs
  refine ⟨LJ m g e k, rJ g e, WJ m g e k, thJ g e, ⟨G.L_smooth, G.r_smooth.mono fun s hs => by
      show s < m + 2; linarith [show s < m + 3 / 2 from hs], G.W_smooth⟩,
    fun s hs => ⟨G.LJ_pos hs.le, G.r_ge (by linarith), G.constr hs⟩, fun s hs => G.neck hs, capθ, ?_, fun s hs => ?_,
    fun s hs => neck_rll (fun s hs => (G.neck hs).2.1) hs, fun s hs => ?_⟩
  · have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 + m) (C := p * e) (f := LJ m g e k)
      (fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        rw [Real.norm_eq_abs, abs_of_pos (G.LJ_pos (by linarith [hs.2]))]
        exact (Lb s (by linarith [hs.2])).1)
    rw [sub_zero, abs_of_pos (by linarith : 0 < 1 + m), Real.norm_eq_abs] at b
    refine (le_abs_self _).trans (b.trans ?_)
    rw [show p * e * (1 + m) = p * (1 + m) * e by ring]
    exact mul_le_mul_of_nonneg_right (by simp only [C]; linarith) e0.le
  · have hs' : s ∈ Icc 0 (m + 3 / 2) := ⟨hs.1, hs.2.le⟩
    obtain ⟨l1, l2⟩ := Lb s hs.2.le
    have l0 := G.LJ_pos hs.2.le
    obtain ⟨x1, v1⟩ := bv e ie s hs'
    have W1 : |WJ m g e k s| ≤ M * e := by
      unfold WJ
      rw [abs_neg, abs_mul, abs_of_pos e0, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ e0.le
      rcases le_total s (1 / 2) with h | h
      · have : wE m g e k s = om s := ww_start m0 (by linarith)
        rw [this, abs_of_nonneg (om_nonneg hs.1)]
        have o := om_le hs.1
        have := mul_le_mul_of_nonneg_left (st_le s) hs.1
        linarith
      · exact (bw e ie k ik s ⟨h, hs.2.le⟩).1
    -- 微分を目盛りで割った量の評価
    have dv : ∀ y : ℝ, |y| ≤ M → |e * y| / LJ m g e k s ≤ N := by
      intro y hy
      rw [div_le_iff₀ l0, abs_mul, abs_of_pos e0]
      calc e * |y| ≤ e * M := mul_le_mul_of_nonneg_left hy e0.le
        _ = N * (κ * e) := by rw [cN]; ring
        _ ≤ N * LJ m g e k s := mul_le_mul_of_nonneg_left l2 N0.le
    have r1 : |dl (LJ m g e k) (rJ g e) s| ≤ N * e := by
      unfold dl
      rw [(G.r_hasDeriv s).deriv, abs_div, abs_of_pos l0, abs_neg,
        show e ^ 2 * I1 g e s = e * (e * I1 g e s) by ring, abs_mul, abs_of_pos e0, mul_div_assoc, mul_comm N]
      exact mul_le_mul_of_nonneg_left (dv _ v1) e0.le
    have w1 : |dl (LJ m g e k) (WJ m g e k) s| ≤ N := by
      obtain ⟨w', hw, hw'⟩ := G.W_hasDeriv hs'
      unfold dl
      rw [hw.deriv, abs_div, abs_of_pos l0, abs_neg]
      refine dv _ ?_
      rcases hw' with ⟨-, rfl⟩ | ⟨h, rfl⟩
      · rw [abs_of_nonneg (st_nonneg s)]; exact (st_le s).trans M1
      · exact (bw e ie k ik s ⟨h, hs.2.le⟩).2.1
    have r2 := rll_bound (G.constr hs.2) (G.r_ge (by linarith [hs.2]))
      (r1.trans (mul_le_mul_of_nonneg_left he.le N0.le)) w1 (W1.trans (mul_le_mul_of_nonneg_left he.le M0.le))
    refine ⟨l1.trans (mul_le_mul_of_nonneg_right Cp e0.le), ?_, W1.trans (mul_le_mul_of_nonneg_right CM e0.le),
      r1.trans (mul_le_mul_of_nonneg_right CN e0.le), w1.trans CN, r2.trans CR⟩
    rw [show rJ g e s - 1 = -(e ^ 2 * I2 g e s) by unfold rJ; ring, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg e), mul_comm]
    exact mul_le_mul_of_nonneg_right (x1.trans CM) (sq_nonneg e)
  · refine cap_rll (a := 1 + m) (b := m + 3 / 2) (θ := thJ g e) (fun y hy => G.LJ_pos hy.2.le)
      (fun y hy => (capθ y ⟨hy.1.le, hy.2⟩).2.2.1) (fun y hy => (capθ y ⟨hy.1.le, hy.2⟩).2.2.2.1) hs

end CFT.SmoothJunction
