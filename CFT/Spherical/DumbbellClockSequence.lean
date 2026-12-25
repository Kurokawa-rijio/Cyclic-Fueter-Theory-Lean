/-
  XIII.4-B の段 3：時計と、kπ を離れる時刻の列 b との一対一の対応。

  b : ℤ → [−∞, +∞]。対応（`Follows`）は θ(x) ≤ kπ ⇔ x ≤ b_k。b_k = +∞ は kπ で止まったまま（右の端が首の半直線）、
  b_k = −∞ は kπ 以下になることがない（左の端が首の半直線）。
  * `clock_to_seq`：時計 θ に対応する b はただ一つあり、b_k + π ≤ b_{k+1} をみたし、恒等的に +∞ でも −∞ でもない（`Adm`）。
  * `seq_to_clock`：`Adm` をみたす b に対応する時計はただ一つある。θ(x) = inf { kπ + max(x − β, 0) : β ≤ b_k }（β は実数）。
  * `neck_iff`：θ(x) = kπ ⇔ b_{k−1} + π ≤ x ≤ b_k。だから k 番目の首は [b_{k−1} + π, b_k]。
-/
import CFT.Spherical.DumbbellClockLift
import Mathlib.Data.Real.EReal

open Real Set Filter Topology

namespace CFT.DumbbellClock

/-- 許される列（定義） -/
def Adm (b : ℤ → EReal) : Prop := (∀ k, b k + ((π : ℝ) : EReal) ≤ b (k + 1)) ∧ (∃ k, b k ≠ ⊥) ∧ ∃ k, b k ≠ ⊤

/-- 時計と列の対応（定義）：θ(x) ≤ kπ ⇔ x ≤ b_k -/
def Follows (b : ℤ → EReal) (θ : ℝ → ℝ) : Prop := ∀ (k : ℤ) (x : ℝ), θ x ≤ k * π ↔ (x : EReal) ≤ b k

theorem ereal_eq {a c : EReal} (h : ∀ x : ℝ, (x : EReal) ≤ a ↔ (x : EReal) ≤ c) : a = c := by
  have key : ∀ {a c : EReal}, (∀ x : ℝ, (x : EReal) ≤ a → (x : EReal) ≤ c) → a ≤ c := fun {a c} h => by
    by_contra n
    obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp n)
    exact absurd (h r h2.le) (not_le.mpr h1)
  exact le_antisymm (key fun x => (h x).mp) (key fun x => (h x).mpr)

/-- 実数の下界ごとに β + π ≤ c なら a + π ≤ c -/
theorem add_le_of_real {a c : EReal} {s : ℝ} (h : ∀ β : ℝ, (β : EReal) ≤ a → ((β + s : ℝ) : EReal) ≤ c) : a + (s : EReal) ≤ c := by
  induction a using EReal.rec with
  | h_bot =>
    rw [EReal.bot_add]
    exact bot_le
  | h_real a =>
    rw [← EReal.coe_add]
    exact h a le_rfl
  | h_top =>
    have t : c = ⊤ := by
      by_contra n
      obtain ⟨r, h1, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr n)
      have := h (r - s) le_top
      rw [sub_add_cancel] at this
      exact absurd this (not_le.mpr h1)
    rw [t]
    exact le_top

theorem sin_ne {t : ℝ} {k : ℤ} (h1 : k * π < t) (h2 : t < k * π + π) : sin t ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  rw [← hn] at h1 h2
  have a : k < n := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have b : n < k + 1 := by
    have : (n : ℝ) * π < ((k : ℝ) + 1) * π := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.pi_pos.le
  omega

/-- kπ < θ < (k+1)π の区間の上で θ は速さ 1 -/
theorem run {θ : ℝ → ℝ} (h : IsClock θ) {k : ℤ} {y x : ℝ} (yx : y < x) (h1 : k * π < θ y) (h2 : θ x < k * π + π) : θ x - θ y = x - y := by
  obtain ⟨z, -, e⟩ := exists_hasDerivAt_eq_slope θ (fun _ => 1) yx h.continuous.continuousOn fun z hz =>
    h.2 z (sin_ne (k := k) (by linarith [(h.1 y z hz.1.le).1]) (by linarith [(h.1 z x hz.2.le).1]))
  rw [eq_div_iff (by linarith), one_mul] at e
  exact e.symm

/-- kπ < θ(x) < (k+1)π なら、時刻 x − (θ(x) − kπ) に θ は kπ にいる -/
theorem run_back {θ : ℝ → ℝ} (h : IsClock θ) {k : ℤ} {x : ℝ} (h1 : k * π < θ x) (h2 : θ x < k * π + π) : θ (x - (θ x - k * π)) ≤ k * π := by
  by_contra n
  have := run h (by linarith : x - (θ x - k * π) < x) (not_le.mp n) h2
  linarith

theorem floor_cases (t : ℝ) : ∃ k : ℤ, t = k * π ∨ (k * π < t ∧ t < k * π + π) := by
  have a := Int.floor_le (t / π)
  have b := Int.lt_floor_add_one (t / π)
  rw [le_div_iff₀ Real.pi_pos] at a
  rw [div_lt_iff₀ Real.pi_pos] at b
  refine ⟨⌊t / π⌋, ?_⟩
  rcases a.eq_or_lt with e | e
  · exact Or.inl e.symm
  · exact Or.inr ⟨e, by linarith⟩

/-! ### 時計から列へ -/

theorem follows_unique {b c : ℤ → EReal} {θ : ℝ → ℝ} (h : Follows b θ) (g : Follows c θ) : b = c :=
  funext fun k => ereal_eq fun x => (h k x).symm.trans (g k x)

/-- 種類：定理。時計 θ に対応する列はただ一つあり、許される列である -/
theorem clock_to_seq {θ : ℝ → ℝ} (h : IsClock θ) : ∃! b, Adm b ∧ Follows b θ := by
  set b : ℤ → EReal := fun k => sSup ((fun x : ℝ => (x : EReal)) '' {x | θ x ≤ k * π})
  have f : Follows b θ := fun k x => by
    constructor
    · exact fun hx => le_sSup ⟨x, hx, rfl⟩
    · intro hx
      by_contra n
      have o : IsOpen {y | k * π < θ y} := isOpen_lt continuous_const h.continuous
      obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp o x (not_le.mp n)
      have m : k * π < θ (x - e / 2) := he (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have s : b k ≤ ((x - e / 2 : ℝ) : EReal) := sSup_le (by
        rintro _ ⟨y, hy, rfl⟩
        show (y : EReal) ≤ _
        rw [EReal.coe_le_coe_iff]
        by_contra q
        have := (h.1 _ _ (not_le.mp q).le).1
        have hy' : θ y ≤ k * π := hy
        linarith)
      have := EReal.coe_le_coe_iff.mp (hx.trans s)
      linarith
  refine ⟨b, ⟨⟨fun k => add_le_of_real fun β hβ => (f (k + 1) _).mp ?_, ?_, ?_⟩, f⟩, fun c hc => follows_unique hc.2 f⟩
  · have a := (f k β).mpr hβ
    have c := (h.1 β (β + π) (by linarith [Real.pi_pos])).2
    push_cast
    linarith
  · refine ⟨⌈θ 0 / π⌉, fun n => ?_⟩
    have a := Int.le_ceil (θ 0 / π)
    rw [div_le_iff₀ Real.pi_pos] at a
    have c := (f _ 0).mp a
    rw [n, le_bot_iff] at c
    exact EReal.coe_ne_bot 0 c
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, k * π < θ 0 := by
      refine ⟨⌊θ 0 / π⌋ - 1, ?_⟩
      have a := Int.floor_le (θ 0 / π)
      rw [le_div_iff₀ Real.pi_pos] at a
      push_cast
      linarith [Real.pi_pos]
    refine ⟨k, fun n => ?_⟩
    have := (f k 0).mpr (by rw [n]; exact le_top)
    linarith

/-! ### 列から時計へ -/

/-- θ(x) の上からの評価の全体（定義） -/
def Up (b : ℤ → EReal) (x : ℝ) : Set ℝ := {v | ∃ (k : ℤ) (β : ℝ), (β : EReal) ≤ b k ∧ v = k * π + max (x - β) 0}

/-- 列から作る時計（定義） -/
noncomputable def clk (b : ℤ → EReal) (x : ℝ) : ℝ := sInf (Up b x)

theorem adm_step {b : ℤ → EReal} (h : Adm b) (k : ℤ) (n : ℕ) : ∀ β : ℝ, (β : EReal) ≤ b k → ((β + n * π : ℝ) : EReal) ≤ b (k + n) := by
  induction n with
  | zero =>
    intro β hβ
    simpa using hβ
  | succ n ih =>
    intro β hβ
    have a := (add_le_add_right (ih β hβ) ((π : ℝ) : EReal)).trans (h.1 (k + n))
    rw [← EReal.coe_add] at a
    have e : β + ((n + 1 : ℕ) : ℝ) * π = β + n * π + π := by
      push_cast
      ring
    have e' : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by
      push_cast
      ring
    rw [e, e']
    exact a

theorem up_lower {b : ℤ → EReal} (h : Adm b) {k : ℤ} {γ : ℝ} (hγ : b k ≤ (γ : EReal)) (x : ℝ) :
    ∀ v ∈ Up b x, min (k * π + π) (k * π + (x - γ)) ≤ v := by
  rintro v ⟨m, β, hβ, rfl⟩
  have pp := Real.pi_pos
  rcases lt_or_le k m with l | l
  · refine (min_le_left _ _).trans ?_
    have a : (k : ℝ) + 1 ≤ m := by exact_mod_cast l
    have c : ((k : ℝ) + 1) * π ≤ m * π := mul_le_mul_of_nonneg_right a pp.le
    linarith [le_max_right (x - β) 0]
  · refine (min_le_right _ _).trans ?_
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = m + n := ⟨(k - m).toNat, by omega⟩
    have a := EReal.coe_le_coe_iff.mp ((adm_step h m n β hβ).trans hγ)
    push_cast
    linarith [le_max_left (x - β) 0]

theorem real_above {a : EReal} (h : a ≠ ⊤) : ∃ γ : ℝ, a ≤ (γ : EReal) := by
  obtain ⟨r, h1, -⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr h)
  exact ⟨r, h1.le⟩

theorem real_below {a : EReal} (h : a ≠ ⊥) : ∃ γ : ℝ, (γ : EReal) ≤ a := by
  obtain ⟨r, -, h1⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_iff_ne_bot.mpr h)
  exact ⟨r, h1.le⟩

theorem up_bdd {b : ℤ → EReal} (h : Adm b) (x : ℝ) : BddBelow (Up b x) := by
  obtain ⟨k, hk⟩ := h.2.2
  obtain ⟨γ, hγ⟩ := real_above hk
  exact ⟨_, fun v hv => up_lower h hγ x v hv⟩

theorem up_ne {b : ℤ → EReal} (h : Adm b) (x : ℝ) : (Up b x).Nonempty := by
  obtain ⟨k, hk⟩ := h.2.1
  obtain ⟨β, hβ⟩ := real_below hk
  exact ⟨_, k, β, hβ, rfl⟩

theorem clk_mono {b : ℤ → EReal} (h : Adm b) (x y : ℝ) (xy : x ≤ y) : 0 ≤ clk b y - clk b x ∧ clk b y - clk b x ≤ y - x := by
  constructor
  · rw [sub_nonneg]
    refine le_csInf (up_ne h y) ?_
    rintro v ⟨k, β, hβ, rfl⟩
    refine (csInf_le (up_bdd h x) ⟨k, β, hβ, rfl⟩).trans ?_
    have := max_le_max_right 0 (sub_le_sub_right xy β)
    linarith
  · have a : clk b y - (y - x) ≤ clk b x := by
      refine le_csInf (up_ne h x) ?_
      rintro v ⟨k, β, hβ, rfl⟩
      have c : clk b y ≤ k * π + max (y - β) 0 := csInf_le (up_bdd h y) ⟨k, β, hβ, rfl⟩
      have d : max (y - β) 0 ≤ max (x - β) 0 + (y - x) :=
        max_le (by linarith [le_max_left (x - β) 0]) (by linarith [le_max_right (x - β) 0])
      linarith
    linarith

theorem clk_follows {b : ℤ → EReal} (h : Adm b) : Follows b (clk b) := fun k x => by
  constructor
  · intro hx
    by_contra n
    obtain ⟨γ, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp n)
    have a := le_csInf (up_ne h x) (up_lower h h1.le x)
    have c : γ < x := EReal.coe_lt_coe_iff.mp h2
    have d : k * π < min (k * π + π) (k * π + (x - γ)) := lt_min (by linarith [Real.pi_pos]) (by linarith)
    exact absurd (a.trans hx) (not_le.mpr d)
  · intro hx
    have a := csInf_le (up_bdd h x) (show k * π + max (x - x) 0 ∈ Up b x from ⟨k, x, hx, rfl⟩)
    rw [sub_self, max_self, add_zero] at a
    exact a

theorem clk_deriv {b : ℤ → EReal} (h : Adm b) {x : ℝ} (hx : sin (clk b x) ≠ 0) : HasDerivAt (clk b) 1 x := by
  obtain ⟨k, e | ⟨h1, h2⟩⟩ := floor_cases (clk b x)
  · exact absurd (by rw [e]; exact Real.sin_int_mul_pi k) hx
  have c : Continuous (clk b) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with l | l
    · obtain ⟨p, q⟩ := clk_mono h x y l
      rwa [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg p, abs_of_nonneg (by linarith)]
    · obtain ⟨p, q⟩ := clk_mono h y x l
      rwa [abs_of_nonneg p, abs_of_nonneg (by linarith)]).continuous
  have lt : b k < (x : EReal) := not_le.mp fun q => absurd ((clk_follows h k x).mpr q) (not_le.mpr h1)
  have low : ∀ γ : ℝ, b k ≤ (γ : EReal) → ∀ y, min (k * π + π) (k * π + (y - γ)) ≤ clk b y :=
    fun γ hγ y => le_csInf (up_ne h y) (up_lower h hγ y)
  have nb : b k ≠ ⊥ := fun q => by
    have a := low (x - π) (by rw [q]; exact bot_le) x
    rw [show k * π + (x - (x - π)) = k * π + π by ring, min_self] at a
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, b k = (β : EReal) := ⟨(b k).toReal, (EReal.coe_toReal (ne_top_of_lt lt) nb).symm⟩
  have bx : β < x := by
    rw [hβ] at lt
    exact EReal.coe_lt_coe_iff.mp lt
  have ev : clk b =ᶠ[𝓝 x] fun y => k * π + (y - β) := by
    filter_upwards [(isOpen_lt c continuous_const).mem_nhds h2, lt_mem_nhds bx] with y y1 y2
    have y1' : clk b y < k * π + π := y1
    have u := csInf_le (up_bdd h y) (show k * π + max (y - β) 0 ∈ Up b y from ⟨k, β, hβ.ge, rfl⟩)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ y - β)] at u
    refine le_antisymm u ?_
    rcases min_le_iff.mp (low β hβ.le y) with q | q
    · linarith
    · exact q
  exact (((hasDerivAt_id x).sub_const β).const_add (k * π)).congr_of_eventuallyEq ev

theorem clk_clock {b : ℤ → EReal} (h : Adm b) : IsClock (clk b) := ⟨clk_mono h, fun _ hx => clk_deriv h hx⟩

/-- 対応する時計は inf の式で決まる -/
theorem eq_clk {b : ℤ → EReal} (h : Adm b) {θ : ℝ → ℝ} (c : IsClock θ) (f : Follows b θ) (x : ℝ) : θ x = clk b x := by
  refine le_antisymm (le_csInf (up_ne h x) ?_) ?_
  · rintro v ⟨k, β, hβ, rfl⟩
    have a := (f k β).mpr hβ
    rcases le_total β x with l | l
    · linarith [(c.1 β x l).2, le_max_left (x - β) 0]
    · linarith [(c.1 x β l).1, le_max_right (x - β) 0]
  · obtain ⟨k, e | ⟨h1, h2⟩⟩ := floor_cases (θ x)
    · exact ((clk_follows h k x).mpr ((f k x).mp e.le)).trans e.ge
    · have a := (f k _).mp (run_back c h1 h2)
      refine (csInf_le (up_bdd h x) ⟨k, _, a, rfl⟩).trans ?_
      rw [show x - (x - (θ x - k * π)) = θ x - k * π by ring, max_eq_left (by linarith)]
      linarith

/-- 種類：定理。許される列に対応する時計はただ一つある -/
theorem seq_to_clock {b : ℤ → EReal} (h : Adm b) : ∃! θ, IsClock θ ∧ Follows b θ :=
  ⟨clk b, ⟨clk_clock h, clk_follows h⟩, fun _ g => funext fun x => eq_clk h g.1 g.2 x⟩

/-- 種類：定理。k 番目の首：θ(x) = kπ ⇔ b_{k−1} + π ≤ x ≤ b_k -/
theorem neck_iff {b : ℤ → EReal} {θ : ℝ → ℝ} (c : IsClock θ) (f : Follows b θ) (k : ℤ) (x : ℝ) :
    θ x = k * π ↔ b (k - 1) + ((π : ℝ) : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ b k := by
  have ck : ((k - 1 : ℤ) : ℝ) * π = k * π - π := by
    push_cast
    ring
  constructor
  · intro e
    refine ⟨add_le_of_real fun β hβ => EReal.coe_le_coe_iff.mpr ?_, (f k x).mp e.le⟩
    have a := (f (k - 1) β).mpr hβ
    rw [ck] at a
    rcases le_total β x with l | l
    · linarith [(c.1 β x l).2]
    · linarith [(c.1 x β l).1, Real.pi_pos]
  · rintro ⟨h1, h2⟩
    refine le_antisymm ((f k x).mpr h2) ?_
    by_contra n
    have n' := not_le.mp n
    have g : ((k - 1 : ℤ) : ℝ) * π < θ x := by
      by_contra q
      have a := (add_le_add_right ((f (k - 1) x).mp (not_lt.mp q)) ((π : ℝ) : EReal)).trans h1
      rw [← EReal.coe_add] at a
      linarith [EReal.coe_le_coe_iff.mp a, Real.pi_pos]
    have y := (f (k - 1) _).mp (run_back c g (by rw [ck]; linarith))
    have a := (add_le_add_right y ((π : ℝ) : EReal)).trans h1
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, ck] at a
    linarith

end CFT.DumbbellClock
