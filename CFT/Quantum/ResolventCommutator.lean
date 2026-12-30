/-
  VI.6：無限小の交換関係と、積分した形の交換関係の同値。

  T(t) = e^{−tk̂} を縮小半群、V(u) = e^{−iuD̂/ħ} を 1 径数ユニタリ群とし、R = (k̂ + 1)⁻¹ とおく。
      V(u)T(t) = T(e^u t)V(u)（u ∈ ℝ、t ≥ 0）  ⇔  R は D̂ の定義域を保ち、そこで [D̂, R] = −iħR(1 − R)
  左から右：ρ(u) = V(u)RV(−u) = (1 + e^u k̂)⁻¹ の微分。ρ はロジスティック方程式 ρ′ = −ρ(1 − ρ) をみたす。
  右から左：ロジスティック方程式は線形にできる。Y(u) = ρ(u)(R + e^u(1 − R)) − R は Y′ = ρY、Y(0) = 0 をみたすので Y = 0。
  これは ρ(u) = R(R + e^u(1 − R))⁻¹ = (1 + e^u k̂)⁻¹ を言っている。
  （`commutator_iff`。k̂ の対称性は使わない。V(u) の生成子 A は D̂ = −iħA なので、[A, R] = R(1 − R) と書く。）
-/
import CFT.Quantum.SemigroupGenerator
import Mathlib.Data.Complex.ExponentialBounds

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T V : ℝ → H →L[ℂ] H}

/-- 積分した形の交換関係（定義） -/
def IntComm (T V : ℝ → H →L[ℂ] H) : Prop := ∀ u t, 0 ≤ t → V u * T t = T (rexp u * t) * V u

/-- 無限小の交換関係 [A, R] = R(1 − R)、R は A の定義域を保つ（定義）。A は V の生成子 -/
def InfComm (R : H →L[ℂ] H) (V : ℝ → H →L[ℂ] H) : Prop := ∀ x y, Gen V x y → Gen V (R x) (R y + (R x - R (R x)))

/-- 時間の目盛を変えた半群 T(at) -/
theorem cs_scale (hT : Cs T) {a : ℝ} (ha : 0 < a) : Cs fun t => T (a * t) where
  zero := fun x => by rw [mul_zero, hT.zero]
  add := fun s t hs ht x => by rw [hT.add _ _ (mul_nonneg ha.le hs) (mul_nonneg ha.le ht), mul_add]
  le := fun t ht x => hT.le _ (mul_nonneg ha.le ht) x
  cont := fun x => (hT.cont x).comp (continuous_const.mul continuous_id).continuousOn fun t ht => mul_nonneg ha.le ht

omit [CompleteSpace H] in
theorem gen_scale {a : ℝ} (ha : 0 < a) {x y : H} (h : Gen T x y) : Gen (fun t => T (a * t)) x ((a : ℂ) • y) := by
  have m : Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have k : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 (a * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at k
      exact k.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha (mem_Ioi.1 ht)
  refine (Tendsto.const_smul (h.comp m) (a : ℂ)).congr fun t => ?_
  show (a : ℂ) • (((a * t)⁻¹ : ℝ) : ℂ) • (x - T (a * t) x) = ((t⁻¹ : ℝ) : ℂ) • (x - T (a * t) x)
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv, mul_inv_cancel_left₀ ha.ne']

omit [CompleteSpace H] in
/-- 補題（中）：稠密な集合の上の内積で押さえれば、ノルムも押さえられる -/
theorem norm_le_of_dense {S : Set H} (hS : Dense S) {y : H} {K : ℝ} (K0 : 0 ≤ K) (h : ∀ w ∈ S, ‖(inner y w : ℂ)‖ ≤ K * ‖w‖) : ‖y‖ ≤ K := by
  have cl : IsClosed {w : H | ‖(inner y w : ℂ)‖ ≤ K * ‖w‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
  have k : closure S ⊆ {w : H | ‖(inner y w : ℂ)‖ ≤ K * ‖w‖} := closure_minimal h cl
  have a : ‖(inner y y : ℂ)‖ ≤ K * ‖y‖ := k (hS y)
  have n : ‖(inner y y : ℂ)‖ = ‖y‖ * ‖y‖ := by
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
  rw [n] at a
  by_contra q
  push_neg at q
  exact absurd (le_of_mul_le_mul_right a (K0.trans_lt q)) (not_le.2 q)

section Converse

variable (hT : Cs T) (hV : Ug V)
include hV

/-- 補題（重）：z(u) = R V(−u)a について、⟨z(u), V(−u)w⟩ の微分は −⟨(1 − R)z(u), V(−u)w⟩（ロジスティック方程式の弱い形） -/
theorem logistic {R : H →L[ℂ] H} (hc : InfComm R V) {a a' w w' : H} (ha : Gen V a a') (hw : Gen V w w') (u : ℝ) :
    HasDerivAt (fun u => (inner (R (V (-u) a)) (V (-u) w) : ℂ)) (-inner (R (V (-u) a) - R (R (V (-u) a))) (V (-u) w)) u := by
  have q1 : HasDerivAt (fun u => R (V (-u) a)) (R (V (-u) a')) u :=
    (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (ug_deriv_neg hV ha u)
  have k := ug_skew hV (hc _ _ (ug_gen_inv hV ha (-u))) (ug_gen_inv hV hw (-u))
  refine (q1.inner ℂ (ug_deriv_neg hV hw u)).congr_deriv ?_
  rw [inner_add_left] at k
  linear_combination k

/-- 補題（重）：|u| ≤ 1/2 で R V(−u)(R + e^u(1 − R))x = V(−u)Rx。線形にした方程式 Y′ = ρY、Y(0) = 0 から -/
theorem mobius_small (hc : InfComm (resL hT) V) {u : ℝ} (hu : u ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (x : H) :
    resL hT (V (-u) (resL hT x + ((rexp u : ℝ) : ℂ) • (x - resL hT x))) = V (-u) (resL hT x) := by
  set R := resL hT with hR
  have dom : ∀ x x', Gen V x x' → ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      R (V (-u) (R x + ((rexp u : ℝ) : ℂ) • (x - R x))) - V (-u) (R x) = 0 := by
    intro x x' hx
    have gq := hc _ _ hx
    have gp := hx.sub gq
    set q := R x
    set p := x - R x
    set y : ℝ → H := fun u => R (V (-u) (q + ((rexp u : ℝ) : ℂ) • p)) - V (-u) q
    have ye : ∀ u, y u = R (V (-u) q) + ((rexp u : ℝ) : ℂ) • R (V (-u) p) - V (-u) q := fun u => by
      show R (V (-u) (q + ((rexp u : ℝ) : ℂ) • p)) - V (-u) q = _
      rw [map_add, ContinuousLinearMap.map_smul, map_add, ContinuousLinearMap.map_smul]
    have y0 : y 0 = 0 := by
      rw [ye, neg_zero, ug_zero hV, ug_zero hV, Real.exp_zero, Complex.ofReal_one, one_smul, ← map_add]
      show R (R x + (x - R x)) - R x = 0
      rw [add_sub_cancel, sub_self]
    have Ry : ∀ u, R (y u) = R (R (V (-u) q)) + ((rexp u : ℝ) : ℂ) • R (R (V (-u) p)) - R (V (-u) q) := fun u => by
      rw [ye, map_sub, map_add, ContinuousLinearMap.map_smul]
    have dG : ∀ w w', Gen V w w' → ∀ u, HasDerivAt (fun u => (inner (y u) (V (-u) w) : ℂ)) (inner (R (y u)) (V (-u) w)) u := fun w w' hw u => by
      have l1 := logistic hV hc gq hw u
      have l2 := logistic hV hc gp hw u
      have l3 : HasDerivAt (fun u : ℝ => ((rexp u : ℝ) : ℂ)) ((rexp u : ℝ) : ℂ) u := (Real.hasDerivAt_exp u).ofReal_comp
      have e : (fun u => (inner (y u) (V (-u) w) : ℂ)) = fun u => (inner (R (V (-u) q)) (V (-u) w) : ℂ)
          + ((rexp u : ℝ) : ℂ) * inner (R (V (-u) p)) (V (-u) w) - inner q w := funext fun u => by
        rw [ye, inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal, ug_adj hV (-u) q, neg_neg, ug_mul hV, add_neg_cancel, ug_zero hV]
      rw [e]
      refine ((l1.add (l3.mul l2)).sub_const _).congr_deriv ?_
      rw [Ry]
      simp only [inner_sub_left, inner_add_left, inner_smul_left, Complex.conj_ofReal]
      ring
    set C := 2 * ‖q‖ + 3 * ‖p‖
    have C0 : 0 ≤ C := by positivity
    have it : ∀ n : ℕ, ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ‖y u‖ ≤ C * (1 / 2) ^ n := by
      intro n
      induction n with
      | zero =>
        intro u hu
        have e3 : rexp u ≤ 3 := (Real.exp_le_exp.2 (hu.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans (by linarith [Real.exp_one_lt_d9])
        have b1 : ‖R (V (-u) q)‖ ≤ ‖q‖ := (resL_le hT _).trans (hV.norm _ _).le
        have b2 : ‖((rexp u : ℝ) : ℂ) • R (V (-u) p)‖ ≤ 3 * ‖p‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le]
          exact mul_le_mul e3 ((resL_le hT _).trans (hV.norm _ _).le) (norm_nonneg _) (by norm_num)
        have b3 : ‖V (-u) q‖ = ‖q‖ := hV.norm _ _
        rw [ye, pow_zero, mul_one]
        have t1 := norm_sub_le (R (V (-u) q) + ((rexp u : ℝ) : ℂ) • R (V (-u) p)) (V (-u) q)
        have t2 := norm_add_le (R (V (-u) q)) (((rexp u : ℝ) : ℂ) • R (V (-u) p))
        show _ ≤ 2 * ‖q‖ + 3 * ‖p‖
        linarith
      | succ n ih =>
        intro u hu
        have K0 : 0 ≤ C * (1 / 2) ^ (n + 1) := by positivity
        have e : ‖y u‖ = ‖V u (y u)‖ := (hV.norm _ _).symm
        rw [e]
        refine norm_le_of_dense (gen_dense (ug_cs hV) 1) K0 fun w hw => ?_
        obtain ⟨w', hw⟩ := hw
        rw [ug_adj hV]
        have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (inner (y u) (V (-u) w) : ℂ))
          (f' := fun u => inner (R (y u)) (V (-u) w)) (s := Icc (-(1 / 2) : ℝ) (1 / 2)) (C := C * (1 / 2) ^ n * ‖w‖)
          (fun r _ => (dG w w' hw r).hasDerivWithinAt) (fun r hr => by
            refine (norm_inner_le_norm _ _).trans ?_
            rw [hV.norm]
            exact mul_le_mul_of_nonneg_right ((resL_le hT _).trans (ih r hr)) (norm_nonneg w)) (convex_Icc _ _)
          (show (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) by constructor <;> norm_num) hu
        beta_reduce at mv
        rw [y0, inner_zero_left, sub_zero, sub_zero, Real.norm_eq_abs] at mv
        have hu' : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
        refine mv.trans ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans_eq ?_)
        rw [pow_succ]
        ring
    intro u hu
    have l : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at l
    exact norm_eq_zero.1 (le_antisymm (ge_of_tendsto' l fun n => it n u hu) (norm_nonneg _))
  have cR : Continuous R := R.continuous
  have cV : Continuous (V (-u)) := (V (-u)).continuous
  refine sub_eq_zero.1 (congrFun (Continuous.ext_on (f := fun x => R (V (-u) (R x + ((rexp u : ℝ) : ℂ) • (x - R x))) - V (-u) (R x)) (g := fun _ => 0)
    (gen_dense (ug_cs hV) 1) ?_ continuous_const fun x hx => ?_) x)
  · exact (cR.comp (cV.comp (cR.add ((continuous_id.sub cR).const_smul _)))).sub (cV.comp cR)
  · obtain ⟨x', hx⟩ := hx
    exact dom x x' hx u hu

theorem intComm_small (hc : InfComm (resL hT) V) {v : ℝ} (hv : v ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    V v (T t x) = T (rexp v * t) (V v x) := by
  refine intertwine_of_gen (W' := fun t => T (rexp v * t)) hT (cs_scale hT (Real.exp_pos v)) (V v) (fun g y h => ?_) ht x
  have k := mobius_small hT hV hc (u := -v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (g + y)
  rw [resL_eq hT h, neg_neg, add_sub_cancel_left] at k
  have m := resL_gen hT (V v (g + ((rexp (-v) : ℝ) : ℂ) • y))
  rw [k, map_add, add_sub_cancel_left, ContinuousLinearMap.map_smul] at m
  have n := gen_scale (Real.exp_pos v) m
  rwa [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul] at n

theorem intComm_of_infComm (hc : InfComm (resL hT) V) : IntComm T V := by
  have st : ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ n : ℕ, ∀ t, 0 ≤ t → ∀ x, V (n * v) (T t x) = T (rexp (n * v) * t) (V (n * v) x) := by
    intro v hv n
    induction n with
    | zero =>
      intro t _ x
      rw [Nat.cast_zero, zero_mul, ug_zero hV, ug_zero hV, Real.exp_zero, one_mul]
    | succ n ih =>
      intro t ht x
      have e : ((n + 1 : ℕ) : ℝ) * v = n * v + v := by
        push_cast
        ring
      rw [e, ← ug_mul hV, ← ug_mul hV, intComm_small hT hV hc hv ht, ih _ (mul_nonneg (Real.exp_pos v).le ht), Real.exp_add, mul_assoc]
  intro u t ht
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |u|)
  have n0 : (0 : ℝ) < n := (by positivity : 0 ≤ 2 * |u|).trans_lt hn
  have hv : u / n ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    have a : |u / n| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
      linarith
    exact ⟨(abs_le.1 a).1, (abs_le.1 a).2⟩
  have k := st _ hv n t ht x
  rwa [mul_div_cancel₀ _ n0.ne'] at k

omit [CompleteSpace H] in
theorem ug_tend {f : ℝ → H} {v : H} (h : Tendsto f (𝓝[>] 0) (𝓝 v)) : Tendsto (fun t => V t (f t)) (𝓝[>] 0) (𝓝 v) := by
  have c : Tendsto (fun t => V t v) (𝓝[>] 0) (𝓝 v) := by
    have k := (hV.cont v).tendsto 0
    rw [ug_zero hV] at k
    exact k.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have s := (tendsto_iff_norm_sub_tendsto_zero.1 h).add (tendsto_iff_norm_sub_tendsto_zero.1 c)
  rw [add_zero] at s
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) s
  calc ‖V t (f t) - v‖ = ‖V t (f t - v) + (V t v - v)‖ := by
        rw [map_sub]
        congr 1
        abel
    _ ≤ ‖V t (f t - v)‖ + ‖V t v - v‖ := norm_add_le _ _
    _ = ‖f t - v‖ + ‖V t v - v‖ := by rw [hV.norm]

omit [CompleteSpace H] in
/-- 補題（中）：積分した形から、k̂V(u) = e^{−u}V(u)k̂ -/
theorem gen_cov (h : IntComm T V) {g y : H} (hg : Gen T g y) (u : ℝ) : Gen T (V u g) (((rexp (-u) : ℝ) : ℂ) • V u y) := by
  have a : Gen (fun t => T (rexp u * t)) (V u g) (V u y) := by
    refine (((V u).continuous.tendsto y).comp hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show V u (((t⁻¹ : ℝ) : ℂ) • (g - T t g)) = ((t⁻¹ : ℝ) : ℂ) • (V u g - T (rexp u * t) (V u g))
    have k : V u (T t g) = T (rexp u * t) (V u g) := congrArg (fun A : H →L[ℂ] H => A g) (h u t (le_of_lt ht))
    rw [ContinuousLinearMap.map_smul, map_sub, k]
  have b := gen_scale (Real.exp_pos (-u)) a
  have e : (fun t => T (rexp u * (rexp (-u) * t))) = T := funext fun t => by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [e] at b

theorem infComm_of_intComm (h : IntComm T V) : InfComm (resL hT) V := by
  intro x x' hx
  set R := resL hT with hR
  set s : ℝ → H := fun u => V u (R (V (-u) x))
  have se : ∀ u, R x - s u = ((1 - rexp (-u) : ℝ) : ℂ) • R (x - s u) := fun u => by
    have g := gen_cov hV h (resL_gen hT (V (-u) x)) u
    rw [map_sub, ug_mul hV, add_neg_cancel, ug_zero hV] at g
    have k := resL_eq hT g
    have k' : R (s u + ((rexp (-u) : ℝ) : ℂ) • (x - s u)) = s u := k
    rw [map_add, ContinuousLinearMap.map_smul] at k'
    have m : R (x - s u) = R x - R (s u) := map_sub R _ _
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    nth_rewrite 1 [← k']
    rw [m]
    abel
  have cx : Tendsto (fun t => V (-t) x) (𝓝[>] 0) (𝓝 x) := by
    have k := ((hV.cont x).comp continuous_neg).tendsto 0
    simp only [Function.comp_apply, neg_zero, ug_zero hV] at k
    exact k.mono_left nhdsWithin_le_nhds
  have ls : Tendsto s (𝓝[>] 0) (𝓝 (R x)) := ug_tend hV ((R.continuous.tendsto x).comp cx)
  have l0 : Tendsto (fun t : ℝ => ((t⁻¹ * (1 - rexp (-t)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have d : HasDerivAt (fun r : ℝ => -rexp (-r)) 1 0 := by
      refine ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))).neg.congr_deriv ?_
      rw [neg_zero, Real.exp_zero]
      norm_num
    have k := d.tendsto_slope_zero_right
    have c := (Complex.continuous_ofReal.tendsto 1).comp k
    rw [Complex.ofReal_one] at c
    refine c.congr fun t => ?_
    show (((t⁻¹ • (-rexp (-(0 + t)) - -rexp (-0))) : ℝ) : ℂ) = _
    rw [zero_add, neg_zero, Real.exp_zero, smul_eq_mul]
    congr 2
    ring
  have l1 := l0.smul ((R.continuous.tendsto (x - R x)).comp (tendsto_const_nhds.sub ls))
  have l2 := (ug_tend hV ((R.continuous.tendsto (-x')).comp (ug_gen_neg hV hx))).neg
  have l := l2.add l1
  rw [one_smul, map_neg, neg_neg, map_sub] at l
  refine l.congr fun t => ?_
  show -(V t (R (((t⁻¹ : ℝ) : ℂ) • (x - V (-t) x)))) + ((t⁻¹ * (1 - rexp (-t)) : ℝ) : ℂ) • R (x - s t) = ((t⁻¹ : ℝ) : ℂ) • (R x - V t (R x))
  rw [Complex.ofReal_mul, mul_smul, ← se t, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, map_sub, map_sub, ← smul_neg, ← smul_add]
  congr 1
  show -(V t (R x) - s t) + (R x - s t) = _
  abel

/-- 定理（重・主）：V(u)T(t) = T(e^u t)V(u) ⇔ R = (k̂ + 1)⁻¹ が A の定義域を保ち、[A, R] = R(1 − R)（D̂ = −iħA なので [D̂, R] = −iħR(1 − R)） -/
theorem commutator_iff : IntComm T V ↔ InfComm (resL hT) V := ⟨infComm_of_intComm hT hV, intComm_of_infComm hT hV⟩

end Converse

end CFT.PhysInner
