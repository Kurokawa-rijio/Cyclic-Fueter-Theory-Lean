/-
  VI.6：(K, T) は古典の軌道を一つずつ分ける。K > K₀ の部分の簡約位相空間は、(K, T) で半平面と一対一。

  首の縮約の Hamiltonian H = (1/4c)(a p_a²/b² − 2p_a p_b/b) − c a(1 − l²/b²)（`CFT.AlphaCompleteA.Hfun`）の拘束面 H = 0、b > 0、K > K₀ = 8c²l の上で
  * K = (p_a² + 4c²(b² + l²))/b と、T = ab/(2p_a) は流れで保存する（`Kc_const`・`Tc_const`）。
    T は b の折り返し点（p_a = 0。そこでは a = 0）では 0/0 なので、同じ値を与えるもう一つの式 T = b²p_b/(p_a² − 4c²(b² − l²)) と合わせた
    `Tc` で書く。p_a ≠ 0 では Tc = ab/(2p_a)（`Tc_eq`）
  * (K, T) = (C, τ) の軌道は一つで、θ を媒介変数にして（dη = b dθ）
      b = B + r cos θ、p_a = 2cr sin θ、a = 4cτr sin θ/b、p_b = −8c²τr cos θ/b、 B = C/(8c²)、r² = B² − l²
    全時間で存在する（`orbit_solution`）
  * 二つの点が同じ軌道の上にあること ⇔ (K, T) が等しいこと。(K, T) の値は半平面 K > K₀、T ∈ ℝ の全体（`vi6_orbits`）
  K = K₀（b = ℓ、p_a = 0。そこでは T が定まらず、軌道は (a, p_b) の楕円）を含む分類と、軌道の空間の位相・シンプレクティック形式は
  `OrbitInvariants`・`OrbitPlane`・`OrbitReduced`。T = 0 の軌道は a ≡ 0 で、計量は退化する。
-/
import CFT.Quantum.AffineHeadline
import CFT.Foundations.HypothesisType

namespace CFT.NeckOrbit

open Real Set Filter Topology CFT.AlphaVI CFT.AlphaCompleteA

set_option maxHeartbeats 1000000

/-- 位相空間の点 (a, b, p_a, p_b)（定義） -/
structure Pt where
  a : ℝ
  b : ℝ
  pa : ℝ
  pb : ℝ

/-- K（定義） -/
noncomputable def Kc (c l : ℝ) (z : Pt) : ℝ := (z.pa ^ 2 + 4 * c ^ 2 * (z.b ^ 2 + l ^ 2)) / z.b

/-- p_a² − 4c²(b² − l²)（定義） -/
def Dc (c l : ℝ) (z : Pt) : ℝ := z.pa ^ 2 - 4 * c ^ 2 * (z.b ^ 2 - l ^ 2)

/-- T（定義）。p_a = 0 でも意味をもつ形（H = 0、K > K₀ の上で使う。面の外では ab/(2p_a) と一致しない） -/
noncomputable def Tc (c l : ℝ) (z : Pt) : ℝ := (2 * z.pa * (z.a * z.b) + Dc c l z * (z.b ^ 2 * z.pb)) / ((2 * z.pa) ^ 2 + Dc c l z ^ 2)

/-- 拘束面の、K > K₀ の部分（定義） -/
structure On (c l : ℝ) (z : Pt) : Prop where
  b : 0 < z.b
  H : Hfun z.a z.b z.pa z.pb c l = 0
  K : 8 * c ^ 2 * l < Kc c l z

/-- 流れの方程式 a′ = ∂H/∂p_a、b′ = ∂H/∂p_b、p_a′ = −∂H/∂a、p_b′ = −∂H/∂b の、全時間の解（定義） -/
structure Traj (c l : ℝ) (z : ℝ → Pt) : Prop where
  pos : ∀ t, 0 < (z t).b
  da : ∀ t, HasDerivAt (fun t => (z t).a) (Hpa (z t).a (z t).b (z t).pa (z t).pb c) t
  db : ∀ t, HasDerivAt (fun t => (z t).b) (Hpb (z t).b (z t).pa c) t
  dpa : ∀ t, HasDerivAt (fun t => (z t).pa) (-Ha (z t).b (z t).pa c l) t
  dpb : ∀ t, HasDerivAt (fun t => (z t).pb) (-Hb (z t).a (z t).b (z t).pa (z t).pb c l) t

variable {c l : ℝ}

/-- 補題（中）：拘束面の上で ab = 2p_a T、b²p_b = (p_a² − 4c²(b² − l²)) T。分母は 0 でない -/
theorem Tc_spec (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : On c l z) :
    z.a * z.b = 2 * z.pa * Tc c l z ∧ z.b ^ 2 * z.pb = Dc c l z * Tc c l z ∧ (2 * z.pa) ^ 2 + Dc c l z ^ 2 ≠ 0 := by
  obtain ⟨a, b, pa, pb⟩ := z
  obtain ⟨hb, hH, hK⟩ := h
  simp only at hb hH hK ⊢
  have n : (2 * pa) ^ 2 + Dc c l ⟨a, b, pa, pb⟩ ^ 2 ≠ 0 := by
    intro e
    have e1 : pa = 0 := by nlinarith [sq_nonneg (2 * pa), sq_nonneg (Dc c l ⟨a, b, pa, pb⟩)]
    have e2 : Dc c l ⟨a, b, pa, pb⟩ = 0 := by
      rw [e1] at e ⊢
      have : Dc c l ⟨a, b, 0, pb⟩ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have e3 : pa ^ 2 - 4 * c ^ 2 * (b ^ 2 - l ^ 2) = 0 := e2
    rw [e1] at e3
    have e4 : (b - l) * (b + l) = 0 := by
      have : 4 * c ^ 2 * ((b - l) * (b + l)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have e5 : b = l := by
      rcases mul_eq_zero.1 e4 with h | h
      · linarith
      · linarith
    have e6 : Kc c l ⟨a, b, pa, pb⟩ = 8 * c ^ 2 * l := by
      show (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b = _
      rw [e1, e5]
      field_simp
      ring
    linarith
  -- 拘束 H = 0 は、二つのベクトルが平行であること
  have par : a * b * Dc c l ⟨a, b, pa, pb⟩ = 2 * pa * (b ^ 2 * pb) := by
    have e : a * b * Dc c l ⟨a, b, pa, pb⟩ - 2 * pa * (b ^ 2 * pb) = 4 * c * b ^ 3 * Hfun a b pa pb c l := by
      show a * b * (pa ^ 2 - 4 * c ^ 2 * (b ^ 2 - l ^ 2)) - 2 * pa * (b ^ 2 * pb) = _
      unfold Hfun
      field_simp
      ring
    rw [hH, mul_zero] at e
    linarith
  refine ⟨?_, ?_, n⟩
  · show a * b = 2 * pa * ((2 * pa * (a * b) + Dc c l ⟨a, b, pa, pb⟩ * (b ^ 2 * pb)) / ((2 * pa) ^ 2 + Dc c l ⟨a, b, pa, pb⟩ ^ 2))
    rw [mul_div_assoc', eq_div_iff n]
    linear_combination Dc c l ⟨a, b, pa, pb⟩ * par
  · show b ^ 2 * pb = Dc c l ⟨a, b, pa, pb⟩ * ((2 * pa * (a * b) + Dc c l ⟨a, b, pa, pb⟩ * (b ^ 2 * pb)) / ((2 * pa) ^ 2 + Dc c l ⟨a, b, pa, pb⟩ ^ 2))
    rw [mul_div_assoc', eq_div_iff n]
    linear_combination (-(2 * pa)) * par

/-- 補題（軽）：p_a ≠ 0 なら T = ab/(2p_a) -/
theorem Tc_eq (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : On c l z) (hp : z.pa ≠ 0) : Tc c l z = z.a * z.b / (2 * z.pa) := by
  rw [(Tc_spec hc hl h).1]
  field_simp

/-- 補題（中）：拘束面の点は (b, p_a) と T で決まる -/
theorem on_ext (hc : 0 < c) (hl : 0 < l) {z w : Pt} (h : On c l z) (h' : On c l w) (hb : z.b = w.b) (hp : z.pa = w.pa) (hT : Tc c l z = Tc c l w) : z = w := by
  have s := Tc_spec hc hl h
  have s' := Tc_spec hc hl h'
  have hD : Dc c l z = Dc c l w := by unfold Dc; rw [hb, hp]
  have b0 := h'.b.ne'
  have ea : z.a = w.a := by
    refine mul_right_cancel₀ b0 ?_
    rw [s'.1, ← hp, ← hT, ← s.1, hb]
  have eb : z.pb = w.pb := by
    refine mul_left_cancel₀ (pow_ne_zero 2 b0) ?_
    rw [s'.2.1, ← hD, ← hT, ← s.2.1, hb]
  cases z
  cases w
  simp only at ea hb hp eb
  rw [ea, hb, hp, eb]

/-! ### 保存 -/

/-- 補題（中）：K は保存 -/
theorem Kc_const (hc : 0 < c) {z : ℝ → Pt} (h : Traj c l z) (t s : ℝ) : Kc c l (z t) = Kc c l (z s) := by
  have d : ∀ t, HasDerivAt (fun t => Kc c l (z t)) 0 t := fun t => by
    have b0 := (h.pos t).ne'
    refine ((((h.dpa t).pow 2).add ((((h.db t).pow 2).add_const (l ^ 2)).const_mul (4 * c ^ 2))).div (h.db t) b0).congr_deriv ?_
    unfold Ha Hpb
    have := hc.ne'
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

/-- 補題（中）：H は保存 -/
theorem H_const (hc : 0 < c) {z : ℝ → Pt} (h : Traj c l z) (t s : ℝ) :
    Hfun (z t).a (z t).b (z t).pa (z t).pb c l = Hfun (z s).a (z s).b (z s).pa (z s).pb c l := by
  have d : ∀ t, HasDerivAt (fun t => Hfun (z t).a (z t).b (z t).pa (z t).pb c l) 0 t := fun t => by
    have b0 := (h.pos t).ne'
    have b2 : (z t).b ^ 2 ≠ 0 := pow_ne_zero 2 b0
    have k1 := ((h.da t).mul ((h.dpa t).pow 2)).div ((h.db t).pow 2) b2
    have k2 := (((h.dpa t).const_mul 2).mul (h.dpb t)).div (h.db t) b0
    have k3 := ((hasDerivAt_const t (l ^ 2)).div ((h.db t).pow 2) b2).const_sub 1
    refine (((k1.sub k2).const_mul (1 / (4 * c))).sub (((h.da t).const_mul c).mul k3)).congr_deriv ?_
    unfold Ha Hpb Hb Hpa
    have := hc.ne'
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

theorem on_traj (hc : 0 < c) {z : ℝ → Pt} (h : Traj c l z) (h0 : On c l (z 0)) (t : ℝ) : On c l (z t) :=
  ⟨h.pos t, (H_const hc h t 0).trans h0.H, by rw [Kc_const hc h t 0]; exact h0.K⟩

/-- 定理（重）：拘束面の上で T は保存 -/
theorem Tc_const (hc : 0 < c) (hl : 0 < l) {z : ℝ → Pt} (h : Traj c l z) (h0 : On c l (z 0)) (t s : ℝ) : Tc c l (z t) = Tc c l (z s) := by
  have o := on_traj hc h h0
  have dD : ∀ t, HasDerivAt (fun t => Dc c l (z t)) (2 * (z t).pa * -Ha (z t).b (z t).pa c l - 4 * c ^ 2 * (2 * (z t).b * Hpb (z t).b (z t).pa c)) t := fun t => by
    refine (((h.dpa t).pow 2).sub ((((h.db t).pow 2).sub_const (l ^ 2)).const_mul (4 * c ^ 2))).congr_deriv ?_
    push_cast
    ring
  have cc := hc.ne'
  have d : ∀ t, HasDerivAt (fun t => Tc c l (z t)) 0 t := fun t => by
    have b0 := (h.pos t).ne'
    have hH := (o t).H
    by_cases hp : (z t).pa = 0
    · have hD : Dc c l (z t) ≠ 0 := fun e => (Tc_spec hc hl (o t)).2.2 (by rw [hp, e]; ring)
      have ev : (fun t => Tc c l (z t)) =ᶠ[𝓝 t] fun t => (z t).b ^ 2 * (z t).pb / Dc c l (z t) := by
        filter_upwards [(dD t).continuousAt.eventually_ne hD] with s hs
        rw [(Tc_spec hc hl (o s)).2.1, mul_div_cancel_left₀ _ hs]
      refine HasDerivAt.congr_of_eventuallyEq ?_ ev
      refine ((((h.db t).pow 2).mul (h.dpb t)).div (dD t) hD).congr_deriv ?_
      have a0 : (z t).a = 0 := by
        have := (Tc_spec hc hl (o t)).1
        rw [hp, mul_zero, zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_right b0
      rw [div_eq_zero_iff]
      left
      unfold Ha Hpb Hb
      rw [hp, a0]
      ring
    · have ev : (fun t => Tc c l (z t)) =ᶠ[𝓝 t] fun t => (z t).a * (z t).b / (2 * (z t).pa) := by
        filter_upwards [(h.dpa t).continuousAt.eventually_ne hp] with s hs
        exact Tc_eq hc hl (o s) hs
      refine HasDerivAt.congr_of_eventuallyEq ?_ ev
      refine (((h.da t).mul (h.db t)).div ((h.dpa t).const_mul 2) (mul_ne_zero two_ne_zero hp)).congr_deriv ?_
      have e : ((Hpa (z t).a (z t).b (z t).pa (z t).pb c * (z t).b + (z t).a * Hpb (z t).b (z t).pa c) * (2 * (z t).pa)
          - (z t).a * (z t).b * (2 * -Ha (z t).b (z t).pa c l)) = 2 * (z t).b * Hfun (z t).a (z t).b (z t).pa (z t).pb c l := by
        unfold Ha Hpb Hpa Hfun
        field_simp
        ring
      rw [e, hH, mul_zero, zero_div]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

/-! ### 軌道 -/

/-- (C, τ) の軌道の点（定義）。B = C/(8c²)、r = √(B² − l²) -/
noncomputable def orb (c B r τ θ : ℝ) : Pt :=
  ⟨4 * c * τ * r * sin θ / (B + r * cos θ), B + r * cos θ, 2 * c * r * sin θ, -(8 * c ^ 2 * τ * r * cos θ) / (B + r * cos θ)⟩

/-- 時刻 η(θ) = Bθ + r sin θ（定義） -/
noncomputable def clk (B r θ : ℝ) : ℝ := B * θ + r * sin θ

theorem orb_pos {B r : ℝ} (hr : 0 ≤ r) (h : r < B) (θ : ℝ) : 0 < B + r * cos θ := by
  nlinarith [neg_one_le_cos θ, mul_nonneg hr (by linarith [neg_one_le_cos θ] : 0 ≤ 1 + cos θ)]

theorem clk_deriv (B r θ : ℝ) : HasDerivAt (clk B r) (B + r * cos θ) θ :=
  (((hasDerivAt_id' θ).const_mul B).congr_deriv (mul_one B)).add ((hasDerivAt_sin θ).const_mul r)

/-- 補題（重）：η(θ) は ℝ から ℝ への滑らかな全単射で、逆関数の微分は 1/b -/
theorem clk_inverse {B r : ℝ} (hr : 0 ≤ r) (h : r < B) :
    ∃ g : ℝ → ℝ, (∀ η, clk B r (g η) = η) ∧ (∀ θ, g (clk B r θ) = θ) ∧ ∀ η, HasDerivAt g (B + r * cos (g η))⁻¹ η := by
  have mono : StrictMono (clk B r) := strictMono_of_deriv_pos fun θ => by rw [(clk_deriv B r θ).deriv]; exact orb_pos hr h θ
  have cont : Continuous (clk B r) := continuous_iff_continuousAt.2 fun θ => (clk_deriv B r θ).continuousAt
  have B0 : 0 < B := hr.trans_lt h
  have bd : ∀ θ, B * θ - r ≤ clk B r θ ∧ clk B r θ ≤ B * θ + r := fun θ => by
    unfold clk
    constructor <;> nlinarith [neg_one_le_sin θ, sin_le_one θ]
  have top : Tendsto (clk B r) atTop atTop :=
    tendsto_atTop_mono (fun θ => (bd θ).1) (tendsto_atTop_add_const_right _ (-r) (tendsto_id.const_mul_atTop B0))
  have bot : Tendsto (clk B r) atBot atBot :=
    tendsto_atBot_mono (fun θ => (bd θ).2) (tendsto_atBot_add_const_right _ r (tendsto_id.const_mul_atBot B0))
  have surj : Function.Surjective (clk B r) := cont.surjective top bot
  let e := mono.orderIsoOfSurjective _ surj
  have e1 : ∀ η, clk B r (e.symm η) = η := fun η => e.apply_symm_apply η
  refine ⟨e.symm, e1, fun θ => e.symm_apply_apply θ, fun η => ?_⟩
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (clk_deriv B r _) (orb_pos hr h _).ne' (Eventually.of_forall e1)

/-- 定理（重）：`orb` は、時刻を η(θ) として流れの方程式の全時間の解。K = 8c²B、T = τ、H = 0 -/
theorem orbit_solution (hc : 0 < c) (hl : 0 < l) {B r : ℝ} (hr : 0 < r) (hB : 0 < B) (hr2 : r ^ 2 = B ^ 2 - l ^ 2) (τ : ℝ) :
    r < B ∧ (∀ θ, On c l (orb c B r τ θ) ∧ Kc c l (orb c B r τ θ) = 8 * c ^ 2 * B ∧ Tc c l (orb c B r τ θ) = τ) ∧
      ∀ g : ℝ → ℝ, (∀ η, HasDerivAt g (B + r * cos (g η))⁻¹ η) → Traj c l fun η => orb c B r τ (g η) := by
  have hrB : r < B := by nlinarith [sq_nonneg (r - B)]
  have hlB : l < B := by nlinarith
  have cc := hc.ne'
  have pos := orb_pos hr.le hrB
  have ls : l ^ 2 = B ^ 2 - r ^ 2 := by linarith
  have D : ∀ θ, Dc c l (orb c B r τ θ) = -(8 * c ^ 2 * (B + r * cos θ) * (r * cos θ)) := fun θ => by
    show (2 * c * r * sin θ) ^ 2 - 4 * c ^ 2 * ((B + r * cos θ) ^ 2 - l ^ 2) = _
    have s := sin_sq_add_cos_sq θ
    rw [ls]
    linear_combination 4 * c ^ 2 * r ^ 2 * s
  have K : ∀ θ, Kc c l (orb c B r τ θ) = 8 * c ^ 2 * B := fun θ => by
    show ((2 * c * r * sin θ) ^ 2 + 4 * c ^ 2 * ((B + r * cos θ) ^ 2 + l ^ 2)) / (B + r * cos θ) = _
    have s := sin_sq_add_cos_sq θ
    rw [div_eq_iff (pos θ).ne', ls]
    linear_combination 4 * c ^ 2 * r ^ 2 * s
  have O : ∀ θ, On c l (orb c B r τ θ) := fun θ => by
    refine ⟨pos θ, ?_, by rw [K]; nlinarith [mul_pos hc hc]⟩
    have p := (pos θ).ne'
    have e : 4 * c * (B + r * cos θ) ^ 3 * Hfun (orb c B r τ θ).a (orb c B r τ θ).b (orb c B r τ θ).pa (orb c B r τ θ).pb c l
        = (orb c B r τ θ).a * (orb c B r τ θ).b * Dc c l (orb c B r τ θ) - 2 * (orb c B r τ θ).pa * ((orb c B r τ θ).b ^ 2 * (orb c B r τ θ).pb) := by
      show 4 * c * (orb c B r τ θ).b ^ 3 * _ = _
      have p' : (orb c B r τ θ).b ≠ 0 := p
      unfold Hfun Dc
      field_simp
      ring
    have z : (orb c B r τ θ).a * (orb c B r τ θ).b * Dc c l (orb c B r τ θ) - 2 * (orb c B r τ θ).pa * ((orb c B r τ θ).b ^ 2 * (orb c B r τ θ).pb) = 0 := by
      rw [D]
      show 4 * c * τ * r * sin θ / (B + r * cos θ) * (B + r * cos θ) * -(8 * c ^ 2 * (B + r * cos θ) * (r * cos θ))
        - 2 * (2 * c * r * sin θ) * ((B + r * cos θ) ^ 2 * (-(8 * c ^ 2 * τ * r * cos θ) / (B + r * cos θ))) = 0
      field_simp
      ring
    rw [z] at e
    exact (mul_eq_zero.1 e).resolve_left (by positivity)
  refine ⟨hrB, fun θ => ⟨O θ, K θ, ?_⟩, fun g hg => ?_⟩
  · have s := Tc_spec hc hl (O θ)
    have p := (pos θ).ne'
    have a1 : (orb c B r τ θ).a * (orb c B r τ θ).b = 2 * (orb c B r τ θ).pa * τ := by
      show 4 * c * τ * r * sin θ / (B + r * cos θ) * (B + r * cos θ) = 2 * (2 * c * r * sin θ) * τ
      field_simp
      ring
    have a2 : (orb c B r τ θ).b ^ 2 * (orb c B r τ θ).pb = Dc c l (orb c B r τ θ) * τ := by
      rw [D]
      show (B + r * cos θ) ^ 2 * (-(8 * c ^ 2 * τ * r * cos θ) / (B + r * cos θ)) = _
      field_simp
      ring
    unfold Tc
    rw [a1, a2, div_eq_iff s.2.2]
    ring
  · have ds : ∀ η, HasDerivAt (fun η => sin (g η)) (cos (g η) * (B + r * cos (g η))⁻¹) η := fun η => (hasDerivAt_sin (g η)).comp η (hg η)
    have dk : ∀ η, HasDerivAt (fun η => cos (g η)) (-sin (g η) * (B + r * cos (g η))⁻¹) η := fun η => (hasDerivAt_cos (g η)).comp η (hg η)
    have db : ∀ η, HasDerivAt (fun η => B + r * cos (g η)) (r * (-sin (g η) * (B + r * cos (g η))⁻¹)) η := fun η => ((dk η).const_mul r).const_add B
    refine ⟨fun η => pos _, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
    · refine (((ds η).const_mul (4 * c * τ * r)).div (db η) (pos _).ne').congr_deriv ?_
      have p := (pos (g η)).ne'
      have s := sin_sq_add_cos_sq (g η)
      unfold Hpa orb
      simp only
      generalize sin (g η) = S at *
      generalize cos (g η) = Q at *
      field_simp
      ring
    · refine (db η).congr_deriv ?_
      have p := (pos (g η)).ne'
      unfold Hpb orb
      simp only
      field_simp
      ring
    · refine ((ds η).const_mul (2 * c * r)).congr_deriv ?_
      have p := (pos (g η)).ne'
      have s := sin_sq_add_cos_sq (g η)
      unfold Ha orb
      simp only
      rw [ls]
      have s2 : sin (g η) ^ 2 = 1 - cos (g η) ^ 2 := by linarith
      generalize sin (g η) = S at *
      generalize cos (g η) = Q at *
      field_simp
      ring_nf
      simp only [s2]
      ring
    · refine ((((dk η).const_mul (8 * c ^ 2 * τ * r)).neg).div (db η) (pos _).ne').congr_deriv ?_
      have p := (pos (g η)).ne'
      have s := sin_sq_add_cos_sq (g η)
      unfold Hb orb
      simp only
      rw [ls]
      have s3 : sin (g η) ^ 3 = sin (g η) * (1 - cos (g η) ^ 2) := by
        have : sin (g η) ^ 2 = 1 - cos (g η) ^ 2 := by linarith
        rw [← this]
        ring
      generalize sin (g η) = S at *
      generalize cos (g η) = Q at *
      field_simp
      ring_nf
      simp only [s3]
      ring

/-- 補題（中）：円の上の点の角 -/
theorem circle_angle {x y r : ℝ} (hr : 0 < r) (h : x ^ 2 + y ^ 2 = r ^ 2) : ∃ θ, x = r * cos θ ∧ y = r * sin θ := by
  have n : Complex.abs ⟨x, y⟩ = r := by
    rw [Complex.abs_apply, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_sq hr.le]
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · have := Complex.abs_mul_cos_arg ⟨x, y⟩
    rw [n] at this
    exact this.symm
  · have := Complex.abs_mul_sin_arg ⟨x, y⟩
    rw [n] at this
    exact this.symm

/-- 定理（重）：拘束面の点は、その K、T の値の軌道 `orb` の上にある -/
theorem on_orbit (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : On c l z) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < Kc c l z / (8 * c ^ 2) ∧ r = √((Kc c l z / (8 * c ^ 2)) ^ 2 - l ^ 2) ∧ r ^ 2 = (Kc c l z / (8 * c ^ 2)) ^ 2 - l ^ 2 ∧
      z = orb c (Kc c l z / (8 * c ^ 2)) r (Tc c l z) θ := by
  have c8 : 0 < 8 * c ^ 2 := by positivity
  set B := Kc c l z / (8 * c ^ 2) with hB
  have KB : Kc c l z = 8 * c ^ 2 * B := by rw [hB]; field_simp
  have lB : l < B := by
    rw [hB, lt_div_iff₀ c8]
    linarith [h.K]
  have B0 : 0 < B := hl.trans lB
  have p : 0 < B ^ 2 - l ^ 2 := by nlinarith
  have r0 : 0 < √(B ^ 2 - l ^ 2) := Real.sqrt_pos.2 p
  have r2 : √(B ^ 2 - l ^ 2) ^ 2 = B ^ 2 - l ^ 2 := Real.sq_sqrt p.le
  have b0 := h.b.ne'
  have ell : z.pa ^ 2 + 4 * c ^ 2 * (z.b ^ 2 + l ^ 2) = 8 * c ^ 2 * B * z.b := by
    have := KB
    unfold Kc at this
    rwa [div_eq_iff b0] at this
  have cir : (z.b - B) ^ 2 + (z.pa / (2 * c)) ^ 2 = √(B ^ 2 - l ^ 2) ^ 2 := by
    rw [r2, div_pow]
    have := hc.ne'
    field_simp
    linear_combination ell
  obtain ⟨θ, h1, h2⟩ := circle_angle r0 cir
  obtain ⟨-, hO, -⟩ := orbit_solution hc hl r0 B0 r2 (Tc c l z)
  refine ⟨_, θ, r0, B0, rfl, r2, on_ext hc hl h (hO θ).1 ?_ ?_ (hO θ).2.2.symm⟩
  · show z.b = B + _ * cos θ
    linarith
  · show z.pa = 2 * c * _ * sin θ
    have := hc.ne'
    rw [div_eq_iff (by positivity)] at h2
    rw [h2]
    ring

/-- VI.6（定理・重）：(K, T) は古典の軌道を一つずつ分ける。c, l > 0 とする。
    (1) 拘束面 H = 0（b > 0、K > K₀）の二つの点が、流れの全時間の解で結ばれること ⇔ (K, T) が等しいこと
    (2) (K, T) の値は、半平面 K > K₀ = 8c²l、T ∈ ℝ の全体
    (3) 拘束面のどの点からも、全時間の解が出る
    だから、K > K₀ の部分の軌道の空間は、集合として (K, T) で半平面と一対一。p_a ≠ 0 では T = ab/(2p_a) -/
theorem vi6_orbits (hc : 0 < c) (hl : 0 < l) :
    (∀ z w, On c l z → On c l w → ((∃ γ : ℝ → Pt, Traj c l γ ∧ γ 0 = z ∧ ∃ η, γ η = w) ↔ Kc c l z = Kc c l w ∧ Tc c l z = Tc c l w)) ∧
    (∀ C τ, 8 * c ^ 2 * l < C → ∃ z, On c l z ∧ Kc c l z = C ∧ Tc c l z = τ) ∧
    (∀ z, On c l z → ∃ γ : ℝ → Pt, Traj c l γ ∧ γ 0 = z) ∧
    ∀ z, On c l z → z.pa ≠ 0 → Tc c l z = z.a * z.b / (2 * z.pa) := by
  have c8 : 0 < 8 * c ^ 2 := by positivity
  -- 二点を結ぶ解
  have join : ∀ z w, On c l z → On c l w → Kc c l z = Kc c l w → Tc c l z = Tc c l w → ∃ γ : ℝ → Pt, Traj c l γ ∧ γ 0 = z ∧ ∃ η, γ η = w := by
    intro z w hz hw hK hT
    obtain ⟨r, θ, r0, B0, hr, r2, e⟩ := on_orbit hc hl hz
    obtain ⟨r', θ', -, -, hr', -, e'⟩ := on_orbit hc hl hw
    rw [← hK] at hr' e'
    rw [← hr] at hr'
    rw [hr', ← hT] at e'
    obtain ⟨hrB, -, hs⟩ := orbit_solution hc hl r0 B0 r2 (Tc c l z)
    obtain ⟨g, g1, g2, g3⟩ := clk_inverse r0.le hrB
    set B := Kc c l z / (8 * c ^ 2)
    have dg : ∀ η, HasDerivAt (fun η => g (η + clk B r θ)) (B + r * cos (g (η + clk B r θ)))⁻¹ η := fun η =>
      HasDerivAt.comp_add_const η (clk B r θ) (g3 _)
    refine ⟨_, hs _ dg, ?_, clk B r θ' - clk B r θ, ?_⟩
    · beta_reduce
      rw [zero_add, g2]
      exact e.symm
    · beta_reduce
      rw [sub_add_cancel, g2]
      exact e'.symm
  refine ⟨fun z w hz hw => ⟨?_, fun h => join z w hz hw h.1 h.2⟩, fun C τ hC => ?_, fun z hz => ?_, fun z hz hp => Tc_eq hc hl hz hp⟩
  · rintro ⟨γ, hγ, rfl, η, rfl⟩
    exact ⟨Kc_const hc hγ 0 η, Tc_const hc hl hγ hz 0 η⟩
  · have lB : l < C / (8 * c ^ 2) := by
      rw [lt_div_iff₀ c8]
      linarith
    have B0 : 0 < C / (8 * c ^ 2) := hl.trans lB
    have p : 0 < (C / (8 * c ^ 2)) ^ 2 - l ^ 2 := by nlinarith
    obtain ⟨-, hO, -⟩ := orbit_solution hc hl (Real.sqrt_pos.2 p) B0 (Real.sq_sqrt p.le) τ
    refine ⟨_, (hO 0).1, (hO 0).2.1.trans ?_, (hO 0).2.2⟩
    field_simp
  · obtain ⟨γ, h1, h2, -⟩ := join z z hz hz rfl rfl
    exact ⟨γ, h1, h2⟩

/-- 仮定をみたす例：c = l = 1、B = 5/4、r = 3/4、θ = π/2 -/
theorem vi6_orbits_nonempty : hyp% vi6_orbits := by
  obtain ⟨-, h, -⟩ := orbit_solution (c := 1) (l := 1) one_pos one_pos (B := 5 / 4) (r := 3 / 4) (by norm_num) (by norm_num) (by norm_num) 0
  have z := (h (π / 2)).1
  have p : (orb 1 (5 / 4) (3 / 4) 0 (π / 2)).pa ≠ 0 := by
    show 2 * 1 * (3 / 4) * sin (π / 2) ≠ (0 : ℝ)
    rw [sin_pi_div_two]
    norm_num
  exact ⟨⟨1, 1, one_pos, one_pos, _, _, z, z, trivial⟩, ⟨1, 1, one_pos, one_pos, 9, 0, by norm_num, trivial⟩, ⟨1, 1, one_pos, one_pos, _, z, trivial⟩,
    ⟨1, 1, one_pos, one_pos, _, z, p, trivial⟩⟩

end CFT.NeckOrbit
