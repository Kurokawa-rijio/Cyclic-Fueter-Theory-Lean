/-
  VI.6：首の古典の軌道の全部（K = K₀ を含む）と、簡約したシンプレクティック形式。

  P = p_a/2c、Q = p_b/2c とおく。拘束面 H = 0、b > 0 の全体で定まる三つの不変量
      B = (P² + b² + ℓ²)/(2b) = K/(8c²)、 S = (ab)² + (bQ)²、 J = ab·P − bQ(b − B)
  は流れで保存し、J² = S(B² − ℓ²)、B ≥ ℓ、S ≥ 0 をみたす。K > K₀（B > ℓ）では J = 4cT(B² − ℓ²)、S = 16c²T²(B² − ℓ²)。
  T が定まらない K = K₀（b = ℓ、p_a = 0）では S = ℓ²(a² + Q²)、J = 0 で、軌道は周期 2πℓ の楕円。
  * 面の二点が全時間の解で結ばれる ⇔ (B, S, J) が等しい（`same_orbit_iff`）。値の全体は {B ≥ ℓ、S ≥ 0、J² = S(B² − ℓ²)}（`inv_range`）
  * 面の接ベクトルの上で ω = da∧dp_a + db∧dp_b は（`symp_forms`）
      S·B·ω = c dS∧dJ、 J·ω = c dS∧dB、 (B² − ℓ²)·ω = 2c dJ∧dB、 K > K₀ では ω = dT∧dK
    つまり {S, J}、{S, B}、{J, B} が閉じた関係になり、J² = S(B² − ℓ²) が不変式。
-/
import CFT.Quantum.ClassicalOrbits

namespace CFT.NeckOrbit

open Real Set Filter Topology CFT.AlphaVI CFT.AlphaCompleteA

set_option maxHeartbeats 1000000

/-- 拘束面 H = 0、b > 0（定義） -/
structure Surf (c l : ℝ) (z : Pt) : Prop where
  b : 0 < z.b
  H : Hfun z.a z.b z.pa z.pb c l = 0

/-- B = (P² + b² + ℓ²)/(2b)（定義） -/
noncomputable def iB (c l : ℝ) (z : Pt) : ℝ := ((z.pa / (2 * c)) ^ 2 + z.b ^ 2 + l ^ 2) / (2 * z.b)
/-- S = (ab)² + (bQ)²（定義） -/
noncomputable def iS (c : ℝ) (z : Pt) : ℝ := (z.a * z.b) ^ 2 + (z.b * (z.pb / (2 * c))) ^ 2
/-- J = ab·P − Q(b² − P² − ℓ²)/2（定義）。b² − P² − ℓ² = 2b(b − B) -/
noncomputable def iJ (c l : ℝ) (z : Pt) : ℝ :=
  z.a * z.b * (z.pa / (2 * c)) - z.pb / (2 * c) * (z.b ^ 2 - (z.pa / (2 * c)) ^ 2 - l ^ 2) / 2

variable {c l : ℝ}

theorem Kc_iB (hc : 0 < c) {z : Pt} (hb : 0 < z.b) : Kc c l z = 8 * c ^ 2 * iB c l z := by
  unfold Kc iB
  have := hc.ne'
  have := hb.ne'
  field_simp
  ring

/-- 補題（中）：H = 0 は aP² − 2PQb − a(b² − ℓ²) = 0 -/
theorem hn_zero (hc : 0 < c) {z : Pt} (h : Surf c l z) :
    z.a * (z.pa / (2 * c)) ^ 2 - 2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) * z.b - z.a * (z.b ^ 2 - l ^ 2) = 0 := by
  have c0 := hc.ne'
  have b0 := h.b.ne'
  have e : z.a * (z.pa / (2 * c)) ^ 2 - 2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) * z.b - z.a * (z.b ^ 2 - l ^ 2)
      = z.b ^ 2 / c * Hfun z.a z.b z.pa z.pb c l := by
    unfold Hfun
    field_simp
    ring
  rw [e, h.H, mul_zero]

/-- 補題（中）：B ≥ ℓ、等号は b = ℓ、p_a = 0 -/
theorem iB_ge (hc : 0 < c) {z : Pt} (hb : 0 < z.b) : l ≤ iB c l z ∧ (iB c l z = l ↔ z.b = l ∧ z.pa = 0) := by
  have e : iB c l z - l = ((z.pa / (2 * c)) ^ 2 + (z.b - l) ^ 2) / (2 * z.b) := by
    unfold iB
    have := hb.ne'
    field_simp
    ring
  have n : 0 ≤ ((z.pa / (2 * c)) ^ 2 + (z.b - l) ^ 2) / (2 * z.b) := by positivity
  refine ⟨by linarith, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [h, sub_self, eq_comm, div_eq_zero_iff] at e
    have e1 := e.resolve_right (by positivity)
    have s1 := sq_nonneg (z.pa / (2 * c))
    have s2 := sq_nonneg (z.b - l)
    have t1 : (z.pa / (2 * c)) ^ 2 = 0 := by linarith
    have t2 : (z.b - l) ^ 2 = 0 := by linarith
    refine ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 t2), ?_⟩
    exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 t1)).resolve_right (by positivity)
  · rw [h2, h1] at e
    have : iB c l z - l = 0 := by
      rw [e]
      simp
    linarith

/-- 補題（中）：J² = S(B² − ℓ²)、S ≥ 0 -/
theorem inv_rel (hc : 0 < c) {z : Pt} (h : Surf c l z) : iJ c l z ^ 2 = iS c z * (iB c l z ^ 2 - l ^ 2) ∧ 0 ≤ iS c z := by
  refine ⟨?_, by unfold iS; positivity⟩
  have b0 := h.b.ne'
  have hn := hn_zero hc h
  have eB : iB c l z * (2 * z.b) = (z.pa / (2 * c)) ^ 2 + z.b ^ 2 + l ^ 2 := by
    unfold iB
    exact div_mul_cancel₀ _ (by positivity)
  refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero b0)) ?_
  have e1 : (2 * z.b) ^ 2 * (iS c z * (iB c l z ^ 2 - l ^ 2)) = iS c z * ((iB c l z * (2 * z.b)) ^ 2 - (2 * z.b) ^ 2 * l ^ 2) := by ring
  rw [e1, eB]
  unfold iS iJ
  linear_combination (-(z.b ^ 2) * (z.a * (z.pa / (2 * c)) ^ 2 - 2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) * z.b - z.a * (z.b ^ 2 - l ^ 2))) * hn

theorem on_of_lt (hc : 0 < c) {z : Pt} (h : Surf c l z) (hB : l < iB c l z) : On c l z := by
  refine ⟨h.b, h.H, ?_⟩
  rw [Kc_iB hc h.b]
  exact mul_lt_mul_of_pos_left hB (by positivity)

theorem lt_of_on (hc : 0 < c) {z : Pt} (h : On c l z) : l < iB c l z := by
  have := h.K
  rw [Kc_iB hc h.b] at this
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- 補題（重）：K > K₀ では J = 4cT(B² − ℓ²)、S = 16c²T²(B² − ℓ²) -/
theorem inv_T (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : On c l z) :
    iJ c l z = 4 * c * Tc c l z * (iB c l z ^ 2 - l ^ 2) ∧ iS c z = 16 * c ^ 2 * Tc c l z ^ 2 * (iB c l z ^ 2 - l ^ 2) := by
  obtain ⟨s1, s2, -⟩ := Tc_spec hc hl h
  have b0 := h.b.ne'
  have c0 := hc.ne'
  have eB : iB c l z * (2 * z.b) = (z.pa / (2 * c)) ^ 2 + z.b ^ 2 + l ^ 2 := by
    unfold iB
    exact div_mul_cancel₀ _ (by positivity)
  have s1' : z.a * z.b = 4 * c * (z.pa / (2 * c)) * Tc c l z := by
    rw [s1]
    field_simp
    ring
  have s2' : z.b * (z.pb / (2 * c)) = -(4 * c * Tc c l z * (z.b - iB c l z)) := by
    refine mul_left_cancel₀ b0 ?_
    have e : z.b * (z.b * (z.pb / (2 * c))) = Dc c l z * Tc c l z / (2 * c) := by
      rw [← s2]
      ring
    have d : Dc c l z = -(8 * c ^ 2 * z.b * (z.b - iB c l z)) := by
      have p : z.pa ^ 2 = 4 * c ^ 2 * (z.pa / (2 * c)) ^ 2 := by
        field_simp
        ring
      unfold Dc
      rw [p]
      linear_combination (-(4 * c ^ 2)) * eB
    rw [e, d]
    field_simp
    ring
  have w : (z.pa / (2 * c)) ^ 2 + (z.b - iB c l z) ^ 2 = iB c l z ^ 2 - l ^ 2 := by linear_combination -eB
  constructor
  · have j : iJ c l z = z.a * z.b * (z.pa / (2 * c)) - z.b * (z.pb / (2 * c)) * (z.b - iB c l z) := by
      unfold iJ
      linear_combination (-(z.pb / (2 * c)) / 2) * eB
    rw [j, s1', s2', ← w]
    ring
  · unfold iS
    rw [s1', s2', ← w]
    ring

/-! ### 保存 -/

theorem surf_traj (hc : 0 < c) {z : ℝ → Pt} (h : Traj c l z) (h0 : Surf c l (z 0)) (t : ℝ) : Surf c l (z t) :=
  ⟨h.pos t, (H_const hc h t 0).trans h0.H⟩

/-- 定理（重）：B、S、J は面の上の流れで保存（K = K₀ も含む） -/
theorem inv_const (hc : 0 < c) {z : ℝ → Pt} (h : Traj c l z) (h0 : Surf c l (z 0)) (t s : ℝ) :
    iB c l (z t) = iB c l (z s) ∧ iS c (z t) = iS c (z s) ∧ iJ c l (z t) = iJ c l (z s) := by
  have c0 := hc.ne'
  have o := surf_traj hc h h0
  refine ⟨?_, ?_, ?_⟩
  · have k := Kc_const hc h t s
    rw [Kc_iB hc (h.pos t), Kc_iB hc (h.pos s)] at k
    exact mul_left_cancel₀ (by positivity) k
  · have d : ∀ t, HasDerivAt (fun t => iS c (z t)) 0 t := fun t => by
      have b0 := (h.pos t).ne'
      have hn := hn_zero hc (o t)
      refine ((((h.da t).mul (h.db t)).pow 2).add (((h.db t).mul ((h.dpb t).div_const (2 * c))).pow 2)).congr_deriv ?_
      have pa : (z t).pa = 2 * c * ((z t).pa / (2 * c)) := by field_simp
      have pb : (z t).pb = 2 * c * ((z t).pb / (2 * c)) := by field_simp
      unfold Hpa Hpb Hb
      generalize (z t).pa / (2 * c) = P at *
      generalize (z t).pb / (2 * c) = Q at *
      rw [pa, pb]
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      refine Eq.trans (b := 2 * Q / (z t).b * ((z t).a * P ^ 2 - 2 * P * Q * (z t).b - (z t).a * ((z t).b ^ 2 - l ^ 2))) ?_ (by rw [hn, mul_zero])
      field_simp
      ring
    exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s
  · have d : ∀ t, HasDerivAt (fun t => iJ c l (z t)) 0 t := fun t => by
      have b0 := (h.pos t).ne'
      have hn := hn_zero hc (o t)
      refine ((((h.da t).mul (h.db t)).mul ((h.dpa t).div_const (2 * c))).sub ((((h.dpb t).div_const (2 * c)).mul
        ((((h.db t).pow 2).sub (((h.dpa t).div_const (2 * c)).pow 2)).sub_const (l ^ 2))).div_const 2)).congr_deriv ?_
      have pa : (z t).pa = 2 * c * ((z t).pa / (2 * c)) := by field_simp
      have pb : (z t).pb = 2 * c * ((z t).pb / (2 * c)) := by field_simp
      unfold Hpa Hpb Hb Ha
      generalize (z t).pa / (2 * c) = P at *
      generalize (z t).pb / (2 * c) = Q at *
      rw [pa, pb]
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      refine Eq.trans (b := -((z t).b ^ 2 - P ^ 2 - l ^ 2) / (2 * (z t).b ^ 3) * ((z t).a * P ^ 2 - 2 * P * Q * (z t).b - (z t).a * ((z t).b ^ 2 - l ^ 2))) ?_ (by rw [hn, mul_zero])
      field_simp
      ring
    exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t s

/-! ### 軌道 -/

/-- 補題（重）：K = K₀ の点を通る全時間の解。周期 2πℓ の楕円 a = R cos(α + η/ℓ)、Q = R sin(α + η/ℓ) -/
theorem base_traj (hc : 0 < c) (hl : 0 < l) (R α : ℝ) :
    Traj c l fun η => ⟨R * cos (α + η / l), l, 0, 2 * c * (R * sin (α + η / l))⟩ := by
  have c0 := hc.ne'
  have l0 := hl.ne'
  have dθ : ∀ η : ℝ, HasDerivAt (fun η => α + η / l) (1 / l) η := fun η => ((hasDerivAt_id' η).div_const l).const_add α
  refine ⟨fun _ => hl, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
  · refine (((hasDerivAt_cos _).comp η (dθ η)).const_mul R).congr_deriv ?_
    unfold Hpa
    field_simp
    ring
  · refine (hasDerivAt_const η l).congr_deriv ?_
    unfold Hpb
    simp
  · refine (hasDerivAt_const η (0 : ℝ)).congr_deriv ?_
    unfold Ha
    field_simp
  · refine ((((hasDerivAt_sin _).comp η (dθ η)).const_mul R).const_mul (2 * c)).congr_deriv ?_
    unfold Hb
    field_simp
    ring

/-- 補題（中）：K = K₀ の点は (R cos α, ℓ, 0, 2cR sin α) の形で、S = ℓ²R²、J = 0 -/
theorem base_form (hc : 0 < c) (hl : 0 < l) {z : Pt} (hb : 0 < z.b) (hB : iB c l z = l) :
    ∃ α, z = ⟨√(iS c z) / l * cos α, l, 0, 2 * c * (√(iS c z) / l * sin α)⟩ := by
  obtain ⟨h1, h2⟩ := (iB_ge hc hb).2.1 hB
  have eS : iS c z = l ^ 2 * (z.a ^ 2 + (z.pb / (2 * c)) ^ 2) := by
    unfold iS
    rw [h1]
    ring
  have S0 : 0 ≤ iS c z := by unfold iS; positivity
  have eq : z.a ^ 2 + (z.pb / (2 * c)) ^ 2 = (√(iS c z) / l) ^ 2 := by
    rw [div_pow (√(iS c z)) l, Real.sq_sqrt S0, eS, mul_div_cancel_left₀ _ (pow_ne_zero 2 hl.ne')]
  have mk : ∀ α, z.a = √(iS c z) / l * cos α → z.pb / (2 * c) = √(iS c z) / l * sin α →
      z = ⟨√(iS c z) / l * cos α, l, 0, 2 * c * (√(iS c z) / l * sin α)⟩ := fun α e1 e2 => by
    rw [← e1, ← e2, show 2 * c * (z.pb / (2 * c)) = z.pb by field_simp]
    have e : z = ⟨z.a, z.b, z.pa, z.pb⟩ := rfl
    exact e.trans (by rw [h1, h2])
  rcases (Real.sqrt_nonneg (iS c z)).lt_or_eq with h | h
  · obtain ⟨α, e1, e2⟩ := circle_angle (div_pos h hl) eq
    exact ⟨α, mk α e1 e2⟩
  · rw [← h, zero_div] at eq
    have s1 := sq_nonneg z.a
    have s2 := sq_nonneg (z.pb / (2 * c))
    have t1 : z.a ^ 2 = 0 := by nlinarith
    have t2 : (z.pb / (2 * c)) ^ 2 = 0 := by nlinarith
    refine ⟨0, mk 0 ?_ ?_⟩
    · rw [← h, zero_div, zero_mul]
      exact pow_eq_zero_iff two_ne_zero |>.1 t1
    · rw [← h, zero_div, zero_mul]
      exact pow_eq_zero_iff two_ne_zero |>.1 t2

/-- 同じ軌道の上にあること（定義）：全時間の解で結ばれる -/
def SameOrbit (c l : ℝ) (z w : Pt) : Prop := ∃ γ : ℝ → Pt, Traj c l γ ∧ γ 0 = z ∧ ∃ η, γ η = w

/-- 定理（重）：面の二点が同じ軌道の上にある ⇔ (B, S, J) が等しい。K = K₀ も含む -/
theorem same_orbit_iff (hc : 0 < c) (hl : 0 < l) {z w : Pt} (hz : Surf c l z) (hw : Surf c l w) :
    SameOrbit c l z w ↔ iB c l z = iB c l w ∧ iS c z = iS c w ∧ iJ c l z = iJ c l w := by
  constructor
  · rintro ⟨γ, hγ, rfl, η, rfl⟩
    exact inv_const hc hγ hz 0 η
  · rintro ⟨h1, h2, h3⟩
    rcases (iB_ge (l := l) hc hz.b).1.lt_or_eq with h | h
    · have oz := on_of_lt hc hz h
      have ow := on_of_lt hc hw (h1 ▸ h)
      have ρ : iB c l z ^ 2 - l ^ 2 ≠ 0 := by nlinarith
      refine ((vi6_orbits hc hl).1 z w oz ow).2 ⟨by rw [Kc_iB hc hz.b, Kc_iB hc hw.b, h1], ?_⟩
      rw [(inv_T hc hl oz).1, (inv_T hc hl ow).1, ← h1] at h3
      have k := mul_right_cancel₀ ρ h3
      exact mul_left_cancel₀ (by positivity) k
    · obtain ⟨α, e⟩ := base_form hc hl hz.b h.symm
      obtain ⟨β, e'⟩ := base_form hc hl hw.b (h1 ▸ h.symm)
      rw [← h2] at e'
      refine ⟨_, base_traj hc hl (√(iS c z) / l) α, ?_, l * (β - α), ?_⟩
      · beta_reduce
        rw [zero_div, add_zero]
        exact e.symm
      · beta_reduce
        rw [mul_div_cancel_left₀ _ hl.ne', add_sub_cancel]
        exact e'.symm

/-- 定理（中）：不変量の値の全体 -/
theorem inv_range (hc : 0 < c) (hl : 0 < l) (B S J : ℝ) :
    (∃ z, Surf c l z ∧ iB c l z = B ∧ iS c z = S ∧ iJ c l z = J) ↔ l ≤ B ∧ 0 ≤ S ∧ J ^ 2 = S * (B ^ 2 - l ^ 2) := by
  constructor
  · rintro ⟨z, hz, rfl, rfl, rfl⟩
    exact ⟨(iB_ge hc hz.b).1, (inv_rel hc hz).2, (inv_rel hc hz).1⟩
  · rintro ⟨h1, h2, h3⟩
    rcases h1.lt_or_eq with h | h
    · have ρ : 0 < B ^ 2 - l ^ 2 := by nlinarith
      obtain ⟨z, o, k, t⟩ := (vi6_orbits hc hl).2.1 (8 * c ^ 2 * B) (J / (4 * c * (B ^ 2 - l ^ 2))) (mul_lt_mul_of_pos_left h (by positivity))
      have eB : iB c l z = B := by
        rw [Kc_iB hc o.b] at k
        exact mul_left_cancel₀ (by positivity) k
      obtain ⟨j, s⟩ := inv_T hc hl o
      refine ⟨z, ⟨o.b, o.H⟩, eB, ?_, ?_⟩
      · rw [s, t, eB, div_pow, h3]
        field_simp
        ring
      · rw [j, t, eB]
        field_simp
        ring
    · have J0 : J = 0 := by
        rw [← h, sub_self, mul_zero] at h3
        exact pow_eq_zero_iff two_ne_zero |>.1 h3
      refine ⟨⟨√S / l, l, 0, 0⟩, ⟨hl, ?_⟩, ?_, ?_, ?_⟩
      · show Hfun (√S / l) l 0 0 c l = 0
        unfold Hfun
        have := hl.ne'
        field_simp
      · show ((0 / (2 * c)) ^ 2 + l ^ 2 + l ^ 2) / (2 * l) = B
        rw [← h]
        have := hl.ne'
        field_simp
        ring
      · show (√S / l * l) ^ 2 + (l * (0 / (2 * c))) ^ 2 = S
        rw [div_mul_cancel₀ _ hl.ne', Real.sq_sqrt h2]
        simp
      · show √S / l * l * (0 / (2 * c)) - 0 / (2 * c) * (l ^ 2 - (0 / (2 * c)) ^ 2 - l ^ 2) / 2 = J
        rw [J0]
        simp

/-! ### 簡約したシンプレクティック形式 -/

/-- 曲線 γ の時刻 0 での速度が v（定義） -/
structure Vel (γ : ℝ → Pt) (v : Pt) : Prop where
  a : HasDerivAt (fun t => (γ t).a) v.a 0
  b : HasDerivAt (fun t => (γ t).b) v.b 0
  pa : HasDerivAt (fun t => (γ t).pa) v.pa 0
  pb : HasDerivAt (fun t => (γ t).pb) v.pb 0

/-- ω = da∧dp_a + db∧dp_b の (v, w) での値（定義） -/
def symp (v w : Pt) : ℝ := v.a * w.pa - v.pa * w.a + (v.b * w.pb - v.pb * w.b)

/-- dB(v)（定義） -/
noncomputable def dB (c l : ℝ) (z v : Pt) : ℝ :=
  (z.b * ((z.pa / (2 * c)) * (v.pa / (2 * c)) + z.b * v.b) - ((z.pa / (2 * c)) ^ 2 + z.b ^ 2 + l ^ 2) * v.b / 2) / z.b ^ 2
/-- dS(v)（定義） -/
noncomputable def dS (c : ℝ) (z v : Pt) : ℝ :=
  2 * (z.a * z.b) * (v.a * z.b + z.a * v.b) + 2 * (z.b * (z.pb / (2 * c))) * (v.b * (z.pb / (2 * c)) + z.b * (v.pb / (2 * c)))
/-- dJ(v)（定義） -/
noncomputable def dJ (c l : ℝ) (z v : Pt) : ℝ :=
  (v.a * z.b + z.a * v.b) * (z.pa / (2 * c)) + z.a * z.b * (v.pa / (2 * c))
    - ((v.pb / (2 * c)) * (z.b ^ 2 - (z.pa / (2 * c)) ^ 2 - l ^ 2) + (z.pb / (2 * c)) * (2 * z.b * v.b - 2 * (z.pa / (2 * c)) * (v.pa / (2 * c)))) / 2
/-- 拘束 aP² − 2PQb − a(b² − ℓ²) の微分（定義） -/
noncomputable def dh (c l : ℝ) (z v : Pt) : ℝ :=
  v.a * ((z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2) + v.b * (-2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) - 2 * z.a * z.b)
    + (v.pa / (2 * c)) * (2 * z.a * (z.pa / (2 * c)) - 2 * (z.pb / (2 * c)) * z.b) - (v.pb / (2 * c)) * (2 * (z.pa / (2 * c)) * z.b)

/-- 補題（中）：B、S、J の曲線に沿った微分と、面に接する条件 dh(v) = 0 -/
theorem inv_deriv (hc : 0 < c) {γ : ℝ → Pt} {v : Pt} (h : Vel γ v) (hs : ∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ t)) :
    HasDerivAt (fun t => iB c l (γ t)) (dB c l (γ 0) v) 0 ∧ HasDerivAt (fun t => iS c (γ t)) (dS c (γ 0) v) 0 ∧
    HasDerivAt (fun t => iJ c l (γ t)) (dJ c l (γ 0) v) 0 ∧ dh c l (γ 0) v = 0 := by
  have b0 := hs.self_of_nhds.b.ne'
  have dP := h.pa.div_const (2 * c)
  have dQ := h.pb.div_const (2 * c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((dP.pow 2).add (h.b.pow 2)).add_const (l ^ 2)).div (h.b.const_mul 2) (mul_ne_zero two_ne_zero b0)).congr_deriv ?_
    unfold dB
    generalize (γ 0).pa / (2 * c) = P
    generalize v.pa / (2 * c) = p
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    ring
  · refine (((h.a.mul h.b).pow 2).add ((h.b.mul dQ).pow 2)).congr_deriv ?_
    unfold dS
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  · refine (((h.a.mul h.b).mul dP).sub ((dQ.mul (((h.b.pow 2).sub (dP.pow 2)).sub_const (l ^ 2))).div_const 2)).congr_deriv ?_
    unfold dJ
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  · have d := (((h.a.mul (dP.pow 2)).sub (((dP.const_mul 2).mul dQ).mul h.b)).sub (h.a.mul ((h.b.pow 2).sub_const (l ^ 2))))
    have e : (fun t => (γ t).a * ((γ t).pa / (2 * c)) ^ 2 - 2 * ((γ t).pa / (2 * c)) * ((γ t).pb / (2 * c)) * (γ t).b
        - (γ t).a * ((γ t).b ^ 2 - l ^ 2)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hs] with t ht using hn_zero hc ht
    have u := HasDerivAt.unique d ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq e)
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at u
    unfold dh
    linear_combination u

/-- 補題（重）：dh(v) = dh(w) = 0 での三つの恒等式 -/
theorem symp_alg (hc : 0 < c) {z v w : Pt} (b0 : z.b ≠ 0) (t1 : dh c l z v = 0) (t2 : dh c l z w = 0) :
    iS c z * iB c l z * symp v w = c * (dS c z v * dJ c l z w - dS c z w * dJ c l z v) ∧
    iJ c l z * symp v w = c * (dS c z v * dB c l z w - dS c z w * dB c l z v) ∧
    (iB c l z ^ 2 - l ^ 2) * symp v w = 2 * c * (dJ c l z v * dB c l z w - dJ c l z w * dB c l z v) := by
  have c0 := hc.ne'
  have om : symp v w = 2 * c * (v.a * (w.pa / (2 * c)) - v.pa / (2 * c) * w.a + (v.b * (w.pb / (2 * c)) - v.pb / (2 * c) * w.b)) := by
    unfold symp
    field_simp
    ring
  rw [om]
  unfold dh at t1 t2
  unfold iS iB iJ dS dJ dB
  generalize z.pa / (2 * c) = P at *
  generalize z.pb / (2 * c) = Q at *
  generalize v.pa / (2 * c) = p at *
  generalize v.pb / (2 * c) = q at *
  generalize w.pa / (2 * c) = p' at *
  generalize w.pb / (2 * c) = q' at *
  refine ⟨?_, ?_, ?_⟩
  · refine sub_eq_zero.1 (Eq.trans (b := c * ((v.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + v.b * (-2 * P * Q - 2 * z.a * z.b) + p * (2 * z.a * P - 2 * Q * z.b) - q * (2 * P * z.b))
      * (w.a * (z.b ^ 2 * Q) + p' * (z.b * (z.a ^ 2 + Q ^ 2)) - q' * (z.a * z.b ^ 2))
      - (w.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + w.b * (-2 * P * Q - 2 * z.a * z.b) + p' * (2 * z.a * P - 2 * Q * z.b) - q' * (2 * P * z.b))
      * (v.a * (z.b ^ 2 * Q) + p * (z.b * (z.a ^ 2 + Q ^ 2)) - q * (z.a * z.b ^ 2)))) ?_ (by rw [t1, t2]; ring))
    field_simp
    ring
  · refine sub_eq_zero.1 (Eq.trans (b := c / (2 * z.b ^ 2) * ((v.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + v.b * (-2 * P * Q - 2 * z.a * z.b) + p * (2 * z.a * P - 2 * Q * z.b) - q * (2 * P * z.b))
      * (w.b * (2 * z.a * z.b ^ 2) + p' * (2 * z.b ^ 2 * Q))
      - (w.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + w.b * (-2 * P * Q - 2 * z.a * z.b) + p' * (2 * z.a * P - 2 * Q * z.b) - q' * (2 * P * z.b))
      * (v.b * (2 * z.a * z.b ^ 2) + p * (2 * z.b ^ 2 * Q)))) ?_ (by rw [t1, t2]; ring))
    field_simp
    ring
  · refine sub_eq_zero.1 (Eq.trans (b := 2 * c / (4 * z.b ^ 3) * ((v.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + v.b * (-2 * P * Q - 2 * z.a * z.b) + p * (2 * z.a * P - 2 * Q * z.b) - q * (2 * P * z.b))
      * (w.b * (2 * z.b ^ 2 * P) + p' * (z.b * (-z.b ^ 2 + l ^ 2 + P ^ 2)))
      - (w.a * (P ^ 2 - z.b ^ 2 + l ^ 2) + w.b * (-2 * P * Q - 2 * z.a * z.b) + p' * (2 * z.a * P - 2 * Q * z.b) - q' * (2 * P * z.b))
      * (v.b * (2 * z.b ^ 2 * P) + p * (z.b * (-z.b ^ 2 + l ^ 2 + P ^ 2))))) ?_ (by rw [t1, t2]; ring))
    field_simp
    ring

/-- 定理（重）：拘束面の接ベクトルの上で S·B·ω = c dS∧dJ、J·ω = c dS∧dB、(B² − ℓ²)·ω = 2c dJ∧dB。
    K > K₀ では ω = dT∧dK（簡約した相空間の正準座標は (T, K)） -/
theorem symp_forms (hc : 0 < c) (hl : 0 < l) {γ₁ γ₂ : ℝ → Pt} {v w : Pt} (hv : Vel γ₁ v) (hw : Vel γ₂ w)
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ₁ t)) (h2 : ∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ₂ t)) (h12 : γ₂ 0 = γ₁ 0) :
    ∃ B₁ B₂ S₁ S₂ J₁ J₂ : ℝ,
      (HasDerivAt (fun t => iB c l (γ₁ t)) B₁ 0 ∧ HasDerivAt (fun t => iS c (γ₁ t)) S₁ 0 ∧ HasDerivAt (fun t => iJ c l (γ₁ t)) J₁ 0) ∧
      (HasDerivAt (fun t => iB c l (γ₂ t)) B₂ 0 ∧ HasDerivAt (fun t => iS c (γ₂ t)) S₂ 0 ∧ HasDerivAt (fun t => iJ c l (γ₂ t)) J₂ 0) ∧
      iS c (γ₁ 0) * iB c l (γ₁ 0) * symp v w = c * (S₁ * J₂ - S₂ * J₁) ∧
      iJ c l (γ₁ 0) * symp v w = c * (S₁ * B₂ - S₂ * B₁) ∧
      (iB c l (γ₁ 0) ^ 2 - l ^ 2) * symp v w = 2 * c * (J₁ * B₂ - J₂ * B₁) ∧
      (On c l (γ₁ 0) → ∃ T₁ T₂ K₁ K₂ : ℝ, HasDerivAt (fun t => Tc c l (γ₁ t)) T₁ 0 ∧ HasDerivAt (fun t => Tc c l (γ₂ t)) T₂ 0 ∧
        HasDerivAt (fun t => Kc c l (γ₁ t)) K₁ 0 ∧ HasDerivAt (fun t => Kc c l (γ₂ t)) K₂ 0 ∧ symp v w = T₁ * K₂ - T₂ * K₁) := by
  obtain ⟨b1, s1, j1, t1⟩ := inv_deriv hc hv h1
  obtain ⟨b2, s2, j2, t2⟩ := inv_deriv hc hw h2
  have b0 : (γ₁ 0).b ≠ 0 := h1.self_of_nhds.b.ne'
  obtain ⟨m1, m2, m3⟩ := symp_alg (v := v) (w := w) hc b0 t1 (h12 ▸ t2)
  refine ⟨_, _, _, _, _, _, ⟨b1, s1, j1⟩, ⟨b2, s2, j2⟩, by rw [h12]; exact m1, by rw [h12]; exact m2, by rw [h12]; exact m3, fun hO => ?_⟩
  have c0 := hc.ne'
  have key : ∀ {γ : ℝ → Pt} {B J : ℝ}, (∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ t)) → On c l (γ 0) → HasDerivAt (fun t => iB c l (γ t)) B 0 →
      HasDerivAt (fun t => iJ c l (γ t)) J 0 →
      HasDerivAt (fun t => Tc c l (γ t)) ((J * (4 * c * (iB c l (γ 0) ^ 2 - l ^ 2)) - iJ c l (γ 0) * (4 * c * (2 * iB c l (γ 0) * B)))
        / (4 * c * (iB c l (γ 0) ^ 2 - l ^ 2)) ^ 2) 0 ∧ HasDerivAt (fun t => Kc c l (γ t)) (8 * c ^ 2 * B) 0 := by
    intro γ B J hs h0 hB hJ
    have g : l < iB c l (γ 0) := lt_of_on hc h0
    have ρ : ∀ {x : ℝ}, l < x → 4 * c * (x ^ 2 - l ^ 2) ≠ 0 := fun hx => mul_ne_zero (by positivity) (by nlinarith)
    constructor
    · refine ((hJ.div (((hB.pow 2).sub_const (l ^ 2)).const_mul (4 * c)) (ρ g)).congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      · filter_upwards [hs, hB.continuousAt.eventually (lt_mem_nhds g)] with t ht gt
        rw [eq_div_iff (ρ gt), (inv_T hc hl (on_of_lt hc ht gt)).1]
        ring
    · refine (hB.const_mul (8 * c ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [hs] with t ht using Kc_iB hc ht.b
  obtain ⟨u1, k1⟩ := key h1 hO b1 j1
  obtain ⟨u2, k2⟩ := key h2 (h12 ▸ hO) b2 j2
  refine ⟨_, _, _, _, u1, u2, k1, k2, ?_⟩
  have g : l < iB c l (γ₁ 0) := lt_of_on hc hO
  have ρ : iB c l (γ₁ 0) ^ 2 - l ^ 2 ≠ 0 := by nlinarith
  rw [h12]
  refine mul_left_cancel₀ ρ (m3.trans ?_)
  field_simp
  ring

end CFT.NeckOrbit
