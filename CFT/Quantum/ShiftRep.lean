/-
  XV.13 の部品（B）：重力の部分を正規順序で書かない表現での、拘束の代数。U を 2 次まで全部入れる。

  X = φ₊ + φ₋ と分け、汎関数 G(φ₊, φ₋) の上で
    T₊[ξ] = ∫ξφ₊′ δ/δφ₊ − s∫ξ″φ₊、 T₋[ξ] = ∫ξφ₋′ δ/δφ₋ + s∫ξ″φ₋、 sκ = −1
  とする。ρ′ は δ/δφ₊ と δ/δφ₋ の差なので、e^{2ρ(y)} は φ₊ を κ·1_{x≤y} だけ減らし φ₋ を同じだけ増やす「ずらし」になる。
  このずらしは X を変えない（`sh_X`）。だから U[η] = ∫η V(X(y)) e^{2ρ(y)} dy には、二点が近づいても発散がない。
  指数の汎関数 E = exp(∫fφ₊ + ∫gφ₋) の上で次を示す。H₊ = T₊ + U、H₋ = T₋ − U、ζ = ηξ′ − ξη′。
    * [T₊[ξ], T₊[η]] = T₊[ζ]（`tt`）、[T₊, T₋] = 0（`tpm`）：余分な項はない。
    * [T₊[ξ], U[η]] + [U[ξ], T₊[η]] = U[ζ]（`pp`）、T₋ も同じ（`mm`）、[T₊[ξ], U[η]] + [T₋[η], U[ξ]] = 0（`pm`）。
    * U[ξ]U[η] = U[η]U[ξ]（`uu`）。
  まとめると [H₊[ξ], H₊[η]] = H₊[ζ]、[H₋[ξ], H₋[η]] = H₋[ζ]、[H₊[ξ], H₋[η]] = 0（`closed`）。
  元の変数との対応（手計算）：ρ′ = −(κ/2)(δ/δφ₊ − δ/δφ₋)、P_ρ = (iħ/κ)(φ₊′ − φ₋′)、P_X = −(iħ/2)(δ/δφ₊ + δ/δφ₋)、
  κ = ±iħ、V = V_古典/(2κ)。ずらしは虚数の方向なので、汎関数には解析性が要る。
  V は X の値の近くで複素微分可能ならよい（X > 0 の 1/√X も入る）。
  範囲：W は定数に止めている（W(x) が動く背景は含まない）。区間 [0, 1] で、ξ, η とその 1 階微分は端で 0。φ₊, φ₋, f, g は滑らか。
  演算子の積は、二つまで、E の上だけで計算した（E の張る空間は不変ではない）。内積、ρ(0)、端の拘束、0 でない解の存在は扱わない。
  T₊E はずらした（不連続な）配位の上では、部分積分した形 `TE` で定める。
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactness.Compact

set_option maxHeartbeats 1000000

namespace CFT.ShiftRep

open Filter Topology MeasureTheory Set

/-- 配位 (φ₊, φ₋) -/
abbrev Cf := (ℝ → ℂ) × (ℝ → ℂ)

/-- 指数の汎関数（定義） -/
noncomputable def E (f g : ℝ → ℂ) (φ : Cf) : ℂ :=
  Complex.exp ((∫ x in (0 : ℝ)..1, f x * φ.1 x) + ∫ x in (0 : ℝ)..1, g x * φ.2 x)

/-- e^{2ρ(y)} によるずらし（定義） -/
noncomputable def Sh (κ : ℂ) (y : ℝ) (φ : Cf) : Cf :=
  (fun x => φ.1 x - indicator {x | x ≤ y} (fun _ => κ) x, fun x => φ.2 x + indicator {x | x ≤ y} (fun _ => κ) x)

/-- U[η]（定義） -/
noncomputable def U (κ : ℂ) (V : ℂ → ℂ) (η : ℝ → ℂ) (G : Cf → ℂ) (φ : Cf) : ℂ :=
  ∫ y in (0 : ℝ)..1, η y * V (φ.1 y + φ.2 y) * G (Sh κ y φ)

/-- T₊[ξ]（定義。ξ2 は ξ の 2 階微分） -/
noncomputable def Tp (s : ℂ) (ξ ξ2 : ℝ → ℂ) (G : Cf → ℂ) (φ : Cf) : ℂ :=
  deriv (fun e : ℝ => G (fun x => φ.1 x + e * (ξ x * deriv φ.1 x), φ.2)) 0 - s * (∫ x in (0 : ℝ)..1, ξ2 x * φ.1 x) * G φ

/-- T₋[ξ]：φ₊ と φ₋ を入れかえたもの（定義） -/
noncomputable def Tm (s : ℂ) (ξ ξ2 : ℝ → ℂ) (G : Cf → ℂ) (φ : Cf) : ℂ := Tp s ξ ξ2 (fun ψ => G ψ.swap) φ.swap

/-- T₊E の、部分積分した形（不連続な φ₊ でも意味をもつ。定義） -/
noncomputable def TE (s : ℂ) (f f1 g ξ ξ1 ξ2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  -(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * φ.1 x) * E f g φ

/-- なめらかで、端で 1 階微分まで 0 の試験関数 -/
structure Tst (ξ ξ1 ξ2 ξ3 : ℝ → ℂ) : Prop where
  d0 : ∀ x, HasDerivAt ξ (ξ1 x) x
  d1 : ∀ x, HasDerivAt ξ1 (ξ2 x) x
  d2 : ∀ x, HasDerivAt ξ2 (ξ3 x) x
  c3 : Continuous ξ3
  a0 : ξ 0 = 0
  b0 : ξ 1 = 0
  a1 : ξ1 0 = 0
  b1 : ξ1 1 = 0

/-- 2 階まで微分できる関数 -/
structure Sm (f f1 f2 : ℝ → ℂ) : Prop where
  d0 : ∀ x, HasDerivAt f (f1 x) x
  d1 : ∀ x, HasDerivAt f1 (f2 x) x
  c2 : Continuous f2

theorem ctn {f f1 : ℝ → ℂ} (h : ∀ x, HasDerivAt f (f1 x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

/-- ずらしは X = φ₊ + φ₋ を変えない -/
theorem sh_X (κ : ℂ) (y : ℝ) (φ : Cf) (z : ℝ) : (Sh κ y φ).1 z + (Sh κ y φ).2 z = φ.1 z + φ.2 z := by
  unfold Sh
  ring

theorem ind_eq (k : ℝ → ℂ) (κ : ℂ) (y : ℝ) : (fun x => k x * indicator {x | x ≤ y} (fun _ => κ) x) = indicator {x | x ≤ y} (fun x => k x * κ) := by
  funext x
  by_cases h : x ∈ {x | x ≤ y}
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_not_mem h, indicator_of_not_mem h, mul_zero]

theorem ind_int {k : ℝ → ℂ} (hk : Continuous k) (κ : ℂ) (y : ℝ) :
    IntervalIntegrable (fun x => k x * indicator {x | x ≤ y} (fun _ => κ) x) volume 0 1 := by
  rw [ind_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h : IntervalIntegrable (fun x => k x * κ) volume 0 1 := (hk.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact Integrable.indicator h measurableSet_Iic

theorem ind_val (k : ℝ → ℂ) (κ : ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, k x * indicator {x | x ≤ y} (fun _ => κ) x = κ * ∫ x in (0 : ℝ)..y, k x := by
  rw [ind_eq, intervalIntegral.integral_indicator hy, intervalIntegral.integral_mul_const, mul_comm]

/-- ずらした後の 1 次の積分 -/
theorem lin1 {k : ℝ → ℂ} (hk : Continuous k) (κ : ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : Cf}
    (h : IntervalIntegrable (fun x => k x * φ.1 x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, k x * (Sh κ y φ).1 x = (∫ x in (0 : ℝ)..1, k x * φ.1 x) - κ * ∫ x in (0 : ℝ)..y, k x := by
  rw [← ind_val k κ hy, ← intervalIntegral.integral_sub h (ind_int hk κ y)]
  exact intervalIntegral.integral_congr fun x _ => mul_sub _ _ _

theorem lin2 {k : ℝ → ℂ} (hk : Continuous k) (κ : ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : Cf}
    (h : IntervalIntegrable (fun x => k x * φ.2 x) volume 0 1) :
    ∫ x in (0 : ℝ)..1, k x * (Sh κ y φ).2 x = (∫ x in (0 : ℝ)..1, k x * φ.2 x) + κ * ∫ x in (0 : ℝ)..y, k x := by
  rw [← ind_val k κ hy, ← intervalIntegral.integral_add h (ind_int hk κ y)]
  exact intervalIntegral.integral_congr fun x _ => mul_add _ _ _

/-- e^{2ρ(y)} の E の上での値の指数（定義） -/
noncomputable def hh (κ : ℂ) (f g : ℝ → ℂ) (y : ℝ) : ℂ := κ * ((∫ x in (0 : ℝ)..y, g x) - ∫ x in (0 : ℝ)..y, f x)

theorem shE {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (κ : ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : Cf}
    (h1 : IntervalIntegrable (fun x => f x * φ.1 x) volume 0 1) (h2 : IntervalIntegrable (fun x => g x * φ.2 x) volume 0 1) :
    E f g (Sh κ y φ) = Complex.exp (hh κ f g y) * E f g φ := by
  unfold E hh
  rw [lin1 hf κ hy h1, lin2 hg κ hy h2, ← Complex.exp_add]
  congr 1
  ring

theorem sh_int1 {k a : ℝ → ℂ} (hk : Continuous k) (ha : Continuous a) (b : ℝ → ℂ) (κ : ℂ) (y : ℝ) :
    IntervalIntegrable (fun x => k x * (Sh κ y (a, b)).1 x) volume 0 1 := by
  have h := ((hk.mul ha).intervalIntegrable (μ := volume) 0 1).sub (ind_int hk κ y)
  have e : (fun x => k x * (Sh κ y (a, b)).1 x) = fun x => k x * a x - k x * indicator {x | x ≤ y} (fun _ => κ) x :=
    funext fun x => mul_sub (k x) (a x) _
  rw [e]
  exact h

theorem sh_int2 {k b : ℝ → ℂ} (hk : Continuous k) (hb : Continuous b) (a : ℝ → ℂ) (κ : ℂ) (y : ℝ) :
    IntervalIntegrable (fun x => k x * (Sh κ y (a, b)).2 x) volume 0 1 := by
  have h := ((hk.mul hb).intervalIntegrable (μ := volume) 0 1).add (ind_int hk κ y)
  have e : (fun x => k x * (Sh κ y (a, b)).2 x) = fun x => k x * b x + k x * indicator {x | x ≤ y} (fun _ => κ) x :=
    funext fun x => mul_add (k x) (b x) _
  rw [e]
  exact h

theorem shE' {f g a b : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (κ : ℂ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : E f g (Sh κ y (a, b)) = Complex.exp (hh κ f g y) * E f g (a, b) := by
  have i1 : IntervalIntegrable (fun x => f x * a x) volume 0 1 := (hf.mul ha).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => g x * b x) volume 0 1 := (hg.mul hb).intervalIntegrable _ _
  exact shE (φ := (a, b)) hf hg κ hy i1 i2

theorem lin1' {k a : ℝ → ℂ} (hk : Continuous k) (ha : Continuous a) (b : ℝ → ℂ) (κ : ℂ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, k x * (Sh κ y (a, b)).1 x = (∫ x in (0 : ℝ)..1, k x * a x) - κ * ∫ x in (0 : ℝ)..y, k x := by
  have i1 : IntervalIntegrable (fun x => k x * a x) volume 0 1 := (hk.mul ha).intervalIntegrable _ _
  exact lin1 (φ := (a, b)) hk κ hy i1

theorem sh_X' (κ : ℂ) (y : ℝ) (a b : ℝ → ℂ) (z : ℝ) : (Sh κ y (a, b)).1 z + (Sh κ y (a, b)).2 z = a z + b z := sh_X κ y (a, b) z

theorem hh_deriv {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (κ : ℂ) (y : ℝ) :
    HasDerivAt (hh κ f g) (κ * (g y - f y)) y := by
  have a := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have b := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (a.sub b).const_mul κ

/-- 積分の中の V の微分 -/
theorem par {w X d : ℝ → ℂ} (hw : Continuous w) (hX : Continuous X) (hd : Continuous d) {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ}
    (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω) (hm : ∀ y ∈ Icc (0 : ℝ) 1, X y ∈ Ω) :
    HasDerivAt (fun e : ℝ => ∫ y in (0 : ℝ)..1, w y * V (X y + e * d y)) (∫ y in (0 : ℝ)..1, w y * (V1 (X y) * d y)) 0 := by
  have cm : Continuous fun q : ℝ × ℝ => X q.2 + (q.1 : ℂ) * d q.2 := by fun_prop
  have cV : ContinuousOn V Ω := fun z hz => (hV z hz).continuousAt.continuousWithinAt
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hΩ.preimage cm) (by
      rintro ⟨e, y⟩ ⟨he, hy⟩
      have he' : e = 0 := he
      show X y + (e : ℂ) * d y ∈ Ω
      rw [he']
      simpa using hm y hy)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  have mem : ∀ e ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Icc (0 : ℝ) 1, X y + (e : ℂ) * d y ∈ Ω := fun e he y hy => huv (mk_mem_prod (hru he) (hv hy))
  have sub : Metric.closedBall (0 : ℝ) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have cg : ContinuousOn (fun q : ℝ × ℝ => w q.2 * (V1 (X q.2 + (q.1 : ℂ) * d q.2) * d q.2)) (Metric.closedBall (0 : ℝ) (r / 2) ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ (by fun_prop))
    exact hV1.comp cm.continuousOn fun q hq => mem q.1 (sub hq.1) q.2 hq.2
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn cg
  have cF : ∀ e ∈ Metric.ball (0 : ℝ) r, ContinuousOn (fun y => w y * V (X y + (e : ℂ) * d y)) (Icc 0 1) := fun e he =>
    hw.continuousOn.mul (cV.comp (by fun_prop) fun y hy => mem e he y hy)
  have uI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := (0 : ℝ)) (bound := fun _ => C)
    (F := fun (e y : ℝ) => w y * V (X y + (e : ℂ) * d y)) (F' := fun (e y : ℝ) => w y * (V1 (X y + (e : ℂ) * d y) * d y)) (ε := r / 2) (by linarith)
    ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · have e0 : (∫ y in (0 : ℝ)..1, w y * (V1 (X y + ((0 : ℝ) : ℂ) * d y) * d y)) = ∫ y in (0 : ℝ)..1, w y * (V1 (X y) * d y) :=
      intervalIntegral.integral_congr fun y _ => by
        beta_reduce
        rw [Complex.ofReal_zero, zero_mul, add_zero]
    rw [← e0]
    exact key
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with e he
    rw [uI]
    exact ((cF e he).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cF 0 (Metric.mem_ball_self hr))
  · rw [uI]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (hw.continuousOn.mul ((hV1.comp (f := fun y => X y + ((0 : ℝ) : ℂ) * d y) (by fun_prop) fun y hy => ?_).mul hd.continuousOn))
    exact mem 0 (Metric.mem_ball_self hr) y (Ioc_subset_Icc_self hy)
  · refine Eventually.of_forall fun y hy e he => ?_
    rw [uI] at hy
    exact hC (e, y) ⟨Metric.ball_subset_closedBall he, Ioc_subset_Icc_self hy⟩
  · refine Eventually.of_forall fun y hy e he => ?_
    rw [uI] at hy
    have h1 : HasDerivAt (fun e : ℝ => X y + (e : ℂ) * d y) (d y) e := by
      have := ((hasDerivAt_id e).ofReal_comp.mul_const (d y)).const_add (X y)
      simpa using this
    have h2 := hV _ (mem e (sub (Metric.ball_subset_closedBall he)) y (Ioc_subset_Icc_self hy))
    exact (HasDerivAt.comp e h2 h1).const_mul (w y)

/-- 端で 0 の関数 a をかけた部分積分 -/
theorem parts {a a1 φ φ1 : ℝ → ℂ} (ha : ∀ x, HasDerivAt a (a1 x) x) (ca : Continuous a1) (hp : ∀ x, HasDerivAt φ (φ1 x) x) (cp : Continuous φ1)
    (h0 : a 0 = 0) (h1 : a 1 = 0) : ∫ x in (0 : ℝ)..1, a x * φ1 x = -∫ x in (0 : ℝ)..1, a1 x * φ x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => ha x) (fun x _ => hp x) (ca.intervalIntegrable _ _) (cp.intervalIntegrable _ _), h0, h1]
  ring

/-- 1 次の汎関数に沿った微分 -/
theorem lin_line {k a d : ℝ → ℂ} (hk : Continuous k) (ha : Continuous a) (hd : Continuous d) (e : ℝ) :
    ∫ x in (0 : ℝ)..1, k x * (a x + e * d x) = (∫ x in (0 : ℝ)..1, k x * a x) + e * ∫ x in (0 : ℝ)..1, k x * d x := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((hk.mul ha).intervalIntegrable _ _)
    ((continuous_const.mul (hk.mul hd)).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by ring

theorem aff_deriv (a b : ℂ) : HasDerivAt (fun e : ℝ => a + (e : ℂ) * b) b 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const b).const_add a
  simpa using this

theorem E_line {f g a b d : ℝ → ℂ} (hf : Continuous f) (ha : Continuous a) (hd : Continuous d) :
    HasDerivAt (fun e : ℝ => E f g (fun x => a x + e * d x, b)) ((∫ x in (0 : ℝ)..1, f x * d x) * E f g (a, b)) 0 := by
  have e1 : (fun e : ℝ => E f g (fun x => a x + e * d x, b)) = fun e : ℝ =>
      Complex.exp (((∫ x in (0 : ℝ)..1, f x * a x) + ∫ x in (0 : ℝ)..1, g x * b x) + e * ∫ x in (0 : ℝ)..1, f x * d x) := funext fun e => by
    unfold E
    beta_reduce
    rw [lin_line hf ha hd]
    congr 1
    ring
  rw [e1]
  have := (aff_deriv ((∫ x in (0 : ℝ)..1, f x * a x) + ∫ x in (0 : ℝ)..1, g x * b x) (∫ x in (0 : ℝ)..1, f x * d x)).cexp
  convert this using 1
  unfold E
  simp [mul_comm]

theorem E_swap (f g : ℝ → ℂ) : (fun ψ : Cf => E f g ψ.swap) = E g f := by
  funext ψ
  show Complex.exp ((∫ x in (0 : ℝ)..1, f x * ψ.2 x) + ∫ x in (0 : ℝ)..1, g x * ψ.1 x) = _
  unfold E
  rw [add_comm]

theorem hh_swap (κ : ℂ) (f g : ℝ → ℂ) (y : ℝ) : hh (-κ) g f y = hh κ f g y := by
  unfold hh
  ring

theorem hh_cont {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (κ : ℂ) : Continuous fun y => Complex.exp (hh κ f g y) :=
  Complex.continuous_exp.comp (ctn (hh_deriv hf hg κ))

theorem Sh_swap (κ : ℂ) (y : ℝ) (φ : Cf) : (Sh (-κ) y φ.swap).swap = Sh κ y φ := by
  unfold Sh
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · show φ.1 x + indicator {x | x ≤ y} (fun _ => -κ) x = φ.1 x - indicator {x | x ≤ y} (fun _ => κ) x
    by_cases hx : x ∈ {x | x ≤ y}
    · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
    · rw [indicator_of_not_mem hx, indicator_of_not_mem hx]; ring
  · show φ.2 x - indicator {x | x ≤ y} (fun _ => -κ) x = φ.2 x + indicator {x | x ≤ y} (fun _ => κ) x
    by_cases hx : x ∈ {x | x ≤ y}
    · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
    · rw [indicator_of_not_mem hx, indicator_of_not_mem hx]; ring

attribute [local irreducible] E Sh hh

section main

variable {f f1 f2 g g1 g2 ξ ξ1 ξ2 ξ3 η η1 η2 η3 a a1 a2 b b1 b2 : ℝ → ℂ}

theorem k_cont (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (s : ℂ) : Continuous fun x => f1 x * ξ x + f x * ξ1 x + s * ξ2 x := by
  have := ctn hf.d0
  have := ctn hf.d1
  have := ctn hξ.d0
  have := ctn hξ.d1
  have := ctn hξ.d2
  fun_prop

theorem k_prim (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (s : ℂ) (y : ℝ) :
    ∫ x in (0 : ℝ)..y, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) = f y * ξ y + s * ξ1 y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f x * ξ x + s * ξ1 x)
    (fun x _ => ((hf.d0 x).mul (hξ.d0 x)).add ((hξ.d1 x).const_mul s)) ((k_cont hf hξ s).intervalIntegrable _ _), hξ.a0, hξ.a1]
  ring

/-- なめらかな配位の上で、T₊E は部分積分した形 `TE` に等しい -/
theorem tE (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (ha : Sm a a1 a2) (s : ℂ) :
    Tp s ξ ξ2 (E f g) (a, b) = TE s f f1 g ξ ξ1 ξ2 (a, b) := by
  have cf := ctn hf.d0
  have cf1 := ctn hf.d1
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have c2 := ctn hξ.d2
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  unfold Tp TE
  simp only [hd]
  rw [(E_line (g := g) (b := b) cf ca (c0.mul ca1)).deriv]
  have p := parts (a := fun x => f x * ξ x) (a1 := fun x => f1 x * ξ x + f x * ξ1 x) (fun x => (hf.d0 x).mul (hξ.d0 x)) (by fun_prop) ha.d0 ca1
    (by simp [hξ.a0]) (by simp [hξ.b0])
  have q : ∫ x in (0 : ℝ)..1, f x * (ξ x * a1 x) = ∫ x in (0 : ℝ)..1, f x * ξ x * a1 x := intervalIntegral.integral_congr fun x _ => by ring
  have r : ∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x
      = (∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x) * a x) + s * ∫ x in (0 : ℝ)..1, ξ2 x * a x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [q, p, r]
  ring

/-- U E の値 -/
theorem uE (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (κ : ℂ) (V : ℂ → ℂ) (η : ℝ → ℂ) :
    U κ V η (E f g) (a, b) = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y)) * E f g (a, b) := by
  unfold U
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  beta_reduce
  rw [shE' hf hg ha hb κ hy]
  ring

/-- [T₊[ξ], U[η]]E -/
theorem comm_plus (hf : Sm f f1 f2) (hg : Continuous g) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Sm a a1 a2) (hb : Continuous b)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) (κ s : ℂ) :
    Tp s ξ ξ2 (U κ V η (E f g)) (a, b) - U κ V η (TE s f f1 g ξ ξ1 ξ2) (a, b)
      = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y))) * E f g (a, b) := by
  have cf := ctn hf.d0
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have ch := hh_cont cf hg κ
  have cd : Continuous fun x => ξ x * a1 x := c0.mul ca1
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have cV : ContinuousOn (fun y => V (a y + b y)) (Icc 0 1) :=
    ContinuousOn.comp (t := Ω) (fun z hz => (hV z hz).continuousAt.continuousWithinAt) (by fun_prop) hm
  have cV1 : ContinuousOn (fun y => V1 (a y + b y)) (Icc 0 1) := hV1.comp (by fun_prop) hm
  have ii : ∀ {q : ℝ → ℂ}, ContinuousOn q (Icc 0 1) → IntervalIntegrable q volume 0 1 := fun h =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have P := par (hη.mul ch) (ca.add hb) cd hΩ hV hV1 hm
  have D := P.mul (E_line (g := g) (b := b) cf ca cd)
  have e1 : (fun e : ℝ => U κ V η (E f g) (fun x => a x + e * (ξ x * a1 x), b)) = fun e : ℝ =>
      (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y + e * (ξ y * a1 y))) * E f g (fun x => a x + e * (ξ x * a1 x), b) := funext fun e => by
    rw [uE cf hg (by fun_prop) hb]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    rw [show a y + (e : ℂ) * (ξ y * a1 y) + b y = a y + b y + e * (ξ y * a1 y) by ring]
  have e2 : U κ V η (TE s f f1 g ξ ξ1 ξ2) (a, b) = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y) *
      (-(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x) + κ * (f y * ξ y + s * ξ1 y))) * E f g (a, b) := by
    unfold U
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    beta_reduce
    unfold TE
    rw [shE' cf hg ca hb κ hy, lin1' (k_cont hf hξ s) ca b κ hy, k_prim hf hξ s y]
    ring
  have t := tE (g := g) (b := b) hf hξ ha s
  unfold Tp TE at t
  simp only [hd] at t
  rw [(E_line (g := g) (b := b) cf ca cd).deriv] at t
  have eU := uE cf hg ca hb κ V η
  have e3 : (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y) *
      (-(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x) + κ * (f y * ξ y + s * ξ1 y)))
      = -(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * a x) * (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y))
        + ∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (κ * (f y * ξ y + s * ξ1 y) * V (a y + b y)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ii (continuousOn_const.mul ((hη.mul ch).continuousOn.mul cV)))
      (ii ((hη.mul ch).continuousOn.mul ((Continuous.continuousOn (by fun_prop)).mul cV)))]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have e4 : (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y)))
      = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y)))
        - ∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (κ * (f y * ξ y + s * ξ1 y) * V (a y + b y)) := by
    rw [← intervalIntegral.integral_sub (ii ((hη.mul ch).continuousOn.mul (cV1.mul cd.continuousOn)))
      (ii ((hη.mul ch).continuousOn.mul ((Continuous.continuousOn (by fun_prop)).mul cV)))]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [e2, e3, e4]
  unfold Tp
  simp only [hd]
  rw [e1, D.deriv, eU]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  linear_combination (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y)) * t

theorem U_swap (κ : ℂ) (V : ℂ → ℂ) (η : ℝ → ℂ) (G : Cf → ℂ) (φ : Cf) : U κ V η G φ = U (-κ) V η (fun ψ => G ψ.swap) φ.swap := by
  unfold U
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  show _ = η y * V (φ.2 y + φ.1 y) * G (Sh (-κ) y φ.swap).swap
  rw [Sh_swap, add_comm (φ.2 y)]

/-- T₋E の、部分積分した形（定義） -/
noncomputable def TEm (s : ℂ) (f g g1 ξ ξ1 ξ2 : ℝ → ℂ) (φ : Cf) : ℂ := TE s g g1 f ξ ξ1 ξ2 φ.swap

theorem tEm (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hb : Sm b b1 b2) (s : ℂ) :
    Tm s ξ ξ2 (E f g) (a, b) = TEm s f g g1 ξ ξ1 ξ2 (a, b) := by
  unfold Tm TEm
  rw [E_swap]
  exact tE hg hξ hb s

/-- [T₋[ξ], U[η]]E -/
theorem comm_minus (hf : Continuous f) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Continuous η) (ha : Continuous a) (hb : Sm b b1 b2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) (κ s : ℂ) :
    Tm s ξ ξ2 (U κ V η (E f g)) (a, b) - U κ V η (TEm s f g g1 ξ ξ1 ξ2) (a, b)
      = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * b1 y) + κ * (g y * ξ y + s * ξ1 y) * V (a y + b y))) * E f g (a, b) := by
  have c := comm_plus (g := f) hg hf hξ hη hb ha hΩ hV hV1 (fun y hy => by rw [add_comm]; exact hm y hy) (-κ) s
  have e1 : (fun ψ : Cf => U κ V η (E f g) ψ.swap) = U (-κ) V η (E g f) := funext fun ψ => by
    rw [U_swap, E_swap]
    rfl
  have e2 : U κ V η (TEm s f g g1 ξ ξ1 ξ2) (a, b) = U (-κ) V η (TE s g g1 f ξ ξ1 ξ2) (b, a) := by
    rw [U_swap]
    rfl
  have e3 : E g f (b, a) = E f g (a, b) := by
    rw [← E_swap f g]
    rfl
  unfold Tm
  rw [e1, e2]
  refine c.trans ?_
  rw [e3]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  rw [hh_swap, add_comm (b y)]
  ring

/-- [T₊[ξ], U[η]] + [U[ξ], T₊[η]] = U[ηξ′ − ξη′]（E の上） -/
theorem pp (hf : Sm f f1 f2) (hg : Continuous g) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (hb : Continuous b)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) {κ s : ℂ} (hs : s * κ = -1) :
    (Tp s ξ ξ2 (U κ V η (E f g)) (a, b) - U κ V η (TE s f f1 g ξ ξ1 ξ2) (a, b))
      + (U κ V ξ (TE s f f1 g η η1 η2) (a, b) - Tp s η η2 (U κ V ξ (E f g)) (a, b))
      = U κ V (fun x => η x * ξ1 x - ξ x * η1 x) (E f g) (a, b) := by
  have cf := ctn hf.d0
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have n0 := ctn hη.d0
  have n1 := ctn hη.d1
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have ch := hh_cont cf hg κ
  have cV : ContinuousOn (fun y => V (a y + b y)) (Icc 0 1) :=
    ContinuousOn.comp (t := Ω) (fun z hz => (hV z hz).continuousAt.continuousWithinAt) (by fun_prop) hm
  have cV1 : ContinuousOn (fun y => V1 (a y + b y)) (Icc 0 1) := hV1.comp (by fun_prop) hm
  have ii : ∀ {q : ℝ → ℂ}, ContinuousOn q (Icc 0 1) → IntervalIntegrable q volume 0 1 := fun h =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have A := comm_plus (g := g) hf hg hξ n0 ha hb hΩ hV hV1 hm κ s
  have B := comm_plus (g := g) hf hg hη c0 ha hb hΩ hV hV1 hm κ s
  have R : ∀ {p p1 q : ℝ → ℂ}, Continuous p → Continuous p1 → Continuous q → IntervalIntegrable
      (fun y => q y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (p y * a1 y) - κ * (f y * p y + s * p1 y) * V (a y + b y))) volume 0 1 := fun hp hp1 hq =>
    ii ((hq.mul ch).continuousOn.mul ((cV1.mul (hp.mul ca1).continuousOn).sub
      ((continuous_const.mul ((cf.mul hp).add (continuous_const.mul hp1))).continuousOn.mul cV)))
  rw [uE cf hg ca hb]
  have S : (∫ y in (0 : ℝ)..1, (η y * ξ1 y - ξ y * η1 y) * Complex.exp (hh κ f g y) * V (a y + b y))
      = (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y)))
        - ∫ y in (0 : ℝ)..1, ξ y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (η y * a1 y) - κ * (f y * η y + s * η1 y) * V (a y + b y)) := by
    rw [← intervalIntegral.integral_sub (R c0 c1 n0) (R n0 n1 c0)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    beta_reduce
    linear_combination ((η y * ξ1 y - ξ y * η1 y) * Complex.exp (hh κ f g y) * V (a y + b y)) * hs
  rw [S]
  linear_combination A - B

/-- [T₋[ξ], U[η]] + [U[ξ], T₋[η]] = U[ηξ′ − ξη′]（E の上） -/
theorem mm (hf : Continuous f) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Continuous a) (hb : Sm b b1 b2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) {κ s : ℂ} (hs : s * κ = 1) :
    (Tm s ξ ξ2 (U κ V η (E f g)) (a, b) - U κ V η (TEm s f g g1 ξ ξ1 ξ2) (a, b))
      + (U κ V ξ (TEm s f g g1 η η1 η2) (a, b) - Tm s η η2 (U κ V ξ (E f g)) (a, b))
      = U κ V (fun x => η x * ξ1 x - ξ x * η1 x) (E f g) (a, b) := by
  have c := pp (g := f) hg hf hξ hη hb ha hΩ hV hV1 (fun y hy => by rw [add_comm]; exact hm y hy) (κ := -κ) (s := s) (by rw [mul_neg, hs])
  have e1 : ∀ q : ℝ → ℂ, (fun ψ : Cf => U κ V q (E f g) ψ.swap) = U (-κ) V q (E g f) := fun q => funext fun ψ => by
    rw [U_swap, E_swap]
    rfl
  have e2 : ∀ q p p1 p2 : ℝ → ℂ, U κ V q (TEm s f g g1 p p1 p2) (a, b) = U (-κ) V q (TE s g g1 f p p1 p2) (b, a) := fun q p p1 p2 => by
    rw [U_swap]
    rfl
  have e3 : U κ V (fun x => η x * ξ1 x - ξ x * η1 x) (E f g) (a, b) = U (-κ) V (fun x => η x * ξ1 x - ξ x * η1 x) (E g f) (b, a) := by
    rw [U_swap, E_swap]
    rfl
  unfold Tm
  rw [e1, e1, e2, e2, e3]
  exact c

/-- [T₊[ξ], U[η]] + [T₋[η], U[ξ]] = 0（E の上）。全微分になる -/
theorem pm (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (hb : Sm b b1 b2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) {κ s : ℂ} (hs : s * κ = -1) :
    (Tp s ξ ξ2 (U κ V η (E f g)) (a, b) - U κ V η (TE s f f1 g ξ ξ1 ξ2) (a, b))
      + (Tm (-s) η η2 (U κ V ξ (E f g)) (a, b) - U κ V ξ (TEm (-s) f g g1 η η1 η2) (a, b)) = 0 := by
  have cf := ctn hf.d0
  have cg := ctn hg.d0
  have c0 := ctn hξ.d0
  have c1 := ctn hξ.d1
  have n0 := ctn hη.d0
  have n1 := ctn hη.d1
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have cb := ctn hb.d0
  have cb1 := ctn hb.d1
  have ch := hh_cont cf cg κ
  have cV : ContinuousOn (fun y => V (a y + b y)) (Icc 0 1) :=
    ContinuousOn.comp (t := Ω) (fun z hz => (hV z hz).continuousAt.continuousWithinAt) (by fun_prop) hm
  have cV1 : ContinuousOn (fun y => V1 (a y + b y)) (Icc 0 1) := hV1.comp (by fun_prop) hm
  have ii : ∀ {q : ℝ → ℂ}, ContinuousOn q (Icc 0 1) → IntervalIntegrable q volume 0 1 := fun h =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  rw [comm_plus hf cg hξ n0 ha cb hΩ hV hV1 hm κ s, comm_minus cf hg hη c0 ca hb hΩ hV hV1 hm κ (-s), ← add_mul]
  have I1 : IntervalIntegrable (fun y => η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y))) volume 0 1 :=
    ii ((n0.mul ch).continuousOn.mul ((cV1.mul (c0.mul ca1).continuousOn).sub
      ((continuous_const.mul ((cf.mul c0).add (continuous_const.mul c1))).continuousOn.mul cV)))
  have I2 : IntervalIntegrable (fun y => ξ y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (η y * b1 y) + κ * (g y * η y + -s * η1 y) * V (a y + b y))) volume 0 1 :=
    ii ((c0.mul ch).continuousOn.mul ((cV1.mul (n0.mul cb1).continuousOn).add
      ((continuous_const.mul ((cg.mul n0).add (continuous_const.mul n1))).continuousOn.mul cV)))
  rw [← intervalIntegral.integral_add I1 I2]
  have F : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => ξ y * η y * Complex.exp (hh κ f g y) * V (a y + b y))
      (η y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (ξ y * a1 y) - κ * (f y * ξ y + s * ξ1 y) * V (a y + b y))
        + ξ y * Complex.exp (hh κ f g y) * (V1 (a y + b y) * (η y * b1 y) + κ * (g y * η y + -s * η1 y) * V (a y + b y))) y := fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy
    have v : HasDerivAt (fun y => V (a y + b y)) (V1 (a y + b y) * (a1 y + b1 y)) y := HasDerivAt.comp y (hV _ (hm y hy)) ((ha.d0 y).add (hb.d0 y))
    have w := (((hξ.d0 y).mul (hη.d0 y)).mul (hh_deriv cf cg κ y).cexp).mul v
    refine w.congr_deriv ?_
    linear_combination ((ξ1 y * η y + ξ y * η1 y) * Complex.exp (hh κ f g y) * V (a y + b y)) * hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt F (I1.add I2), hξ.a0, hξ.b0]
  ring

/-- [T₊[ξ], T₊[η]] = T₊[ηξ′ − ξη′]（E の上）。余分な項はない -/
theorem tt (hf : Sm f f1 f2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (s : ℂ) :
    Tp s ξ ξ2 (TE s f f1 g η η1 η2) (a, b) - Tp s η η2 (TE s f f1 g ξ ξ1 ξ2) (a, b)
      = TE s f f1 g (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (a, b) := by
  have cf := ctn hf.d0
  have cf1 := ctn hf.d1
  have cf2 := hf.c2
  have ca := ctn ha.d0
  have ca1 := ctn ha.d1
  have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
  have key : ∀ {p p1 p2 p3 q q1 q2 q3 : ℝ → ℂ}, Tst p p1 p2 p3 → Tst q q1 q2 q3 →
      Tp s p p2 (TE s f f1 g q q1 q2) (a, b) = (∫ x in (0 : ℝ)..1, ((f2 x * q x + 2 * f1 x * q1 x + f x * q2 x + s * q3 x) * p x
          + (f1 x * q x + f x * q1 x + s * q2 x) * p1 x) * a x) * E f g (a, b)
        + (∫ x in (0 : ℝ)..1, (f1 x * p x + f x * p1 x + s * p2 x) * a x) * (∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) * E f g (a, b) := by
    intro p p1 p2 p3 q q1 q2 q3 hp hq
    have c0 := ctn hp.d0
    have c1 := ctn hp.d1
    have n0 := ctn hq.d0
    have n1 := ctn hq.d1
    have n2 := ctn hq.d2
    have n3 := hq.c3
    have cd : Continuous fun x => p x * a1 x := c0.mul ca1
    have ck := k_cont hf hq s
    have t := tE (g := g) (b := b) hf hp ha s
    unfold Tp TE at t
    simp only [hd] at t
    rw [(E_line (g := g) (b := b) cf ca cd).deriv] at t
    have e1 : (fun e : ℝ => TE s f f1 g q q1 q2 (fun x => a x + e * (p x * a1 x), b)) = fun e : ℝ =>
        -((∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x) + e * ∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * (p x * a1 x))
          * E f g (fun x => a x + e * (p x * a1 x), b) := funext fun e => by
      unfold TE
      beta_reduce
      rw [← lin_line ck ca cd e]
    have D := (aff_deriv (∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x)
      (∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * (p x * a1 x))).neg.mul (E_line (g := g) (b := b) cf ca cd)
    have P := parts (a := fun x => (f1 x * q x + f x * q1 x + s * q2 x) * p x)
      (a1 := fun x => (f2 x * q x + 2 * f1 x * q1 x + f x * q2 x + s * q3 x) * p x + (f1 x * q x + f x * q1 x + s * q2 x) * p1 x)
      (fun x => by
        have := ((((hf.d1 x).mul (hq.d0 x)).add ((hf.d0 x).mul (hq.d1 x))).add ((hq.d2 x).const_mul s)).mul (hp.d0 x)
        refine this.congr_deriv ?_
        ring) (by fun_prop) ha.d0 ca1 (by simp [hp.a0]) (by simp [hp.b0])
    have Q : ∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * (p x * a1 x) = ∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * p x * a1 x :=
      intervalIntegral.integral_congr fun x _ => by ring
    unfold Tp
    simp only [hd]
    rw [e1, D.deriv, Q, P]
    unfold TE
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    linear_combination (-(∫ x in (0 : ℝ)..1, (f1 x * q x + f x * q1 x + s * q2 x) * a x)) * t
  have x0 := ctn hξ.d0
  have x1 := ctn hξ.d1
  have x2 := ctn hξ.d2
  have x3 := hξ.c3
  have n0 := ctn hη.d0
  have n1 := ctn hη.d1
  have n2 := ctn hη.d2
  have n3 := hη.c3
  rw [key hξ hη, key hη hξ]
  unfold TE
  have S : -(∫ x in (0 : ℝ)..1, (f1 x * (η x * ξ1 x - ξ x * η1 x) + f x * (η x * ξ2 x - ξ x * η2 x)
        + s * (η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x))) * a x)
      = (∫ x in (0 : ℝ)..1, ((f2 x * η x + 2 * f1 x * η1 x + f x * η2 x + s * η3 x) * ξ x + (f1 x * η x + f x * η1 x + s * η2 x) * ξ1 x) * a x)
        - ∫ x in (0 : ℝ)..1, ((f2 x * ξ x + 2 * f1 x * ξ1 x + f x * ξ2 x + s * ξ3 x) * η x + (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * η1 x) * a x := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  beta_reduce
  rw [S]
  ring

/-- U どうしは可換で、積に発散はない（E の上）。V に条件を置かないが、積分できないとき、積分は Lean の約束で 0 -/
theorem uu (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (κ : ℂ) (V : ℂ → ℂ) (ξ η : ℝ → ℂ) :
    U κ V ξ (U κ V η (E f g)) (a, b)
        = (∫ y in (0 : ℝ)..1, ξ y * Complex.exp (hh κ f g y) * V (a y + b y)) * (∫ y in (0 : ℝ)..1, η y * Complex.exp (hh κ f g y) * V (a y + b y)) * E f g (a, b) ∧
      U κ V ξ (U κ V η (E f g)) (a, b) = U κ V η (U κ V ξ (E f g)) (a, b) := by
  have key : ∀ p q : ℝ → ℂ, U κ V p (U κ V q (E f g)) (a, b) = (∫ y in (0 : ℝ)..1, p y * Complex.exp (hh κ f g y) * V (a y + b y)) *
      (∫ y in (0 : ℝ)..1, q y * Complex.exp (hh κ f g y) * V (a y + b y)) * E f g (a, b) := by
    intro p q
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    unfold U
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    beta_reduce
    have e : (∫ z in (0 : ℝ)..1, q z * V ((Sh κ y (a, b)).1 z + (Sh κ y (a, b)).2 z) * E f g (Sh κ z (Sh κ y (a, b))))
        = (∫ z in (0 : ℝ)..1, q z * Complex.exp (hh κ f g z) * V (a z + b z)) * (Complex.exp (hh κ f g y) * E f g (a, b)) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le zero_le_one] at hz
      beta_reduce
      rw [sh_X', shE hf hg κ hz (sh_int1 hf ha b κ y) (sh_int2 hg hb a κ y), shE' hf hg ha hb κ hy]
      ring
    rw [e]
    ring
  refine ⟨key ξ η, ?_⟩
  rw [key, key]
  ring

/-- [T₊[ξ], T₋[η]] = 0（E の上） -/
theorem tpm (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (hb : Sm b b1 b2) (s t : ℂ) :
    Tp s ξ ξ2 (TEm t f g g1 η η1 η2) (a, b) = Tm t η η2 (TE s f f1 g ξ ξ1 ξ2) (a, b) := by
  have key : ∀ {f f1 f2 p p1 p2 p3 a a1 a2 : ℝ → ℂ} (g b k : ℝ → ℂ) (s : ℂ), Sm f f1 f2 → Tst p p1 p2 p3 → Sm a a1 a2 →
      Tp s p p2 (fun φ => -(∫ x in (0 : ℝ)..1, k x * φ.2 x) * E f g φ) (a, b)
        = -(∫ x in (0 : ℝ)..1, k x * b x) * (-(∫ x in (0 : ℝ)..1, (f1 x * p x + f x * p1 x + s * p2 x) * a x) * E f g (a, b)) := by
    intro f f1 f2 p p1 p2 p3 a a1 a2 g b k s hf hp ha
    have hd : deriv a = a1 := funext fun x => (ha.d0 x).deriv
    have cd : Continuous fun x => p x * a1 x := (ctn hp.d0).mul (ctn ha.d1)
    have t := tE (g := g) (b := b) hf hp ha s
    unfold Tp TE at t
    simp only [hd] at t
    have L := E_line (g := g) (b := b) (ctn hf.d0) (ctn ha.d0) cd
    rw [L.deriv] at t
    unfold Tp
    simp only [hd]
    rw [(L.const_mul (-(∫ x in (0 : ℝ)..1, k x * b x))).deriv]
    linear_combination (-(∫ x in (0 : ℝ)..1, k x * b x)) * t
  have sw : ∀ ψ : Cf, E g f ψ.swap = E f g ψ := fun ψ => congrFun (E_swap g f) ψ
  have l : TEm t f g g1 η η1 η2 = fun φ : Cf => -(∫ x in (0 : ℝ)..1, (g1 x * η x + g x * η1 x + t * η2 x) * φ.2 x) * E f g φ := funext fun φ => by
    unfold TEm TE
    rw [sw]
    rfl
  have r : (fun ψ : Cf => TE s f f1 g ξ ξ1 ξ2 ψ.swap) = fun φ : Cf => -(∫ x in (0 : ℝ)..1, (f1 x * ξ x + f x * ξ1 x + s * ξ2 x) * φ.2 x) * E g f φ := funext fun φ => by
    unfold TE
    rw [congrFun (E_swap f g) φ]
    rfl
  unfold Tm
  rw [l, r, key g b _ s hf hξ ha]
  refine Eq.trans ?_ (key f a _ t hg hη hb).symm
  rw [show E g f (b, a) = E f g (a, b) from sw (a, b)]
  ring

/-- 二つの演算子の積 H₊[ξ]H₊[η]E を展開したもの（定義） -/
noncomputable def Hpp (κ s : ℂ) (V : ℂ → ℂ) (f f1 g ξ ξ2 η η1 η2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  Tp s ξ ξ2 (TE s f f1 g η η1 η2) φ + Tp s ξ ξ2 (U κ V η (E f g)) φ + U κ V ξ (TE s f f1 g η η1 η2) φ + U κ V ξ (U κ V η (E f g)) φ

/-- H₋[ξ]H₋[η]E（定義） -/
noncomputable def Hmm (κ s : ℂ) (V : ℂ → ℂ) (f g g1 ξ ξ2 η η1 η2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  Tm s ξ ξ2 (TEm s f g g1 η η1 η2) φ - Tm s ξ ξ2 (U κ V η (E f g)) φ - U κ V ξ (TEm s f g g1 η η1 η2) φ + U κ V ξ (U κ V η (E f g)) φ

/-- H₊[ξ]H₋[η]E（定義） -/
noncomputable def Hpm (κ s : ℂ) (V : ℂ → ℂ) (f g g1 ξ ξ2 η η1 η2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  Tp s ξ ξ2 (TEm (-s) f g g1 η η1 η2) φ - Tp s ξ ξ2 (U κ V η (E f g)) φ + U κ V ξ (TEm (-s) f g g1 η η1 η2) φ - U κ V ξ (U κ V η (E f g)) φ

/-- H₋[η]H₊[ξ]E（定義） -/
noncomputable def Hmp (κ s : ℂ) (V : ℂ → ℂ) (f f1 g η η2 ξ ξ1 ξ2 : ℝ → ℂ) (φ : Cf) : ℂ :=
  Tm (-s) η η2 (TE s f f1 g ξ ξ1 ξ2) φ + Tm (-s) η η2 (U κ V ξ (E f g)) φ - U κ V η (TE s f f1 g ξ ξ1 ξ2) φ - U κ V η (U κ V ξ (E f g)) φ

/-- XV.13 の部品：W を止めた拘束の代数は、U を 2 次まで全部入れて、余分な項も発散もなく閉じる（E の上） -/
theorem closed (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : Tst ξ ξ1 ξ2 ξ3) (hη : Tst η η1 η2 η3) (ha : Sm a a1 a2) (hb : Sm b b1 b2)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {V V1 : ℂ → ℂ} (hV : ∀ z ∈ Ω, HasDerivAt V (V1 z) z) (hV1 : ContinuousOn V1 Ω)
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, a y + b y ∈ Ω) {κ s : ℂ} (hs : s * κ = -1) :
    let ζ := fun x => η x * ξ1 x - ξ x * η1 x
    let ζ1 := fun x => η x * ξ2 x - ξ x * η2 x
    let ζ2 := fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)
    Hpp κ s V f f1 g ξ ξ2 η η1 η2 (a, b) - Hpp κ s V f f1 g η η2 ξ ξ1 ξ2 (a, b) = TE s f f1 g ζ ζ1 ζ2 (a, b) + U κ V ζ (E f g) (a, b) ∧
    Hmm κ (-s) V f g g1 ξ ξ2 η η1 η2 (a, b) - Hmm κ (-s) V f g g1 η η2 ξ ξ1 ξ2 (a, b) = TEm (-s) f g g1 ζ ζ1 ζ2 (a, b) - U κ V ζ (E f g) (a, b) ∧
    Hpm κ s V f g g1 ξ ξ2 η η1 η2 (a, b) - Hmp κ s V f f1 g η η2 ξ ξ1 ξ2 (a, b) = 0 := by
  intro ζ ζ1 ζ2
  have cf := ctn hf.d0
  have cg := ctn hg.d0
  have ca := ctn ha.d0
  have cb := ctn hb.d0
  have u := (uu cf cg ca cb κ V ξ η).2
  have t1 := tt (g := g) (b := b) hf hξ hη ha s
  have t2 : Tm (-s) ξ ξ2 (TEm (-s) f g g1 η η1 η2) (a, b) - Tm (-s) η η2 (TEm (-s) f g g1 ξ ξ1 ξ2) (a, b) = TEm (-s) f g g1 ζ ζ1 ζ2 (a, b) :=
    tt (g := f) (b := a) hg hξ hη hb (-s)
  have p1 := pp hf cg hξ hη ha cb hΩ hV hV1 hm hs
  have p2 := mm (s := -s) cf hg hξ hη ca hb hΩ hV hV1 hm (by rw [neg_mul, hs, neg_neg])
  have p3 := pm hf hg hξ hη ha hb hΩ hV hV1 hm hs
  have p4 := tpm hf hg hξ hη ha hb s (-s)
  refine ⟨?_, ?_, ?_⟩
  · unfold Hpp
    linear_combination t1 + p1 + u
  · unfold Hmm
    linear_combination t2 - p2 + u
  · unfold Hpm Hmp
    linear_combination p4 - p3 - u

end main

end CFT.ShiftRep
