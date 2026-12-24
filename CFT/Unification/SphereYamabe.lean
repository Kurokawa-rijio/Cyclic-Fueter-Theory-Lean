/-
  単位球面 Sⁿ の上の山辺の汎関数の第二変分（X.10-B）。

  a = 4(n−1)/(n−2)、p = 2n/(n−2)、丸い Sⁿ のスカラー曲率 n(n−1) について
  * 分子 `yamNum w = ∫ (a|∇_S w|² + n(n−1) w²) dσ`、体積 `yamVol w = ∫ w^p dσ`
  * 体積で規格化した山辺の汎関数 `yamabe w = yamNum w / (yamVol w)^{2/p}`
  * 宇宙項つきの作用 `ehLam w = yamNum w − 2Λ yamVol w`、2Λ = (n−1)(n−2)（丸い Sⁿ が停留点になる値）
  を考え、曲線 w_t = (1 + t f)^m（m は任意の実数。m = 1 は w = 1 + t f、m = (n−2)/2 は計量 (1 + t f)²g₀）に沿う
  t についての 2 階微分を、積分記号の下での微分だけで直接計算する。第二変分の公式は引用しない。
  * `yamabe_second`：∫f = 0 なら 1 階微分は 0、2 階微分は 2am²·Vol^{−2/p}·(∫|∇_S f|² − n∫f²)
  * `ehLam_second`：どの f でも 1 階微分は 0、2 階微分は 2am²·(∫|∇_S f|² − n∫f²)
-/
import CFT.Unification.SphereDivergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace CFT.SphereVar -- 山辺の汎関数の第二変分（X.10-B）。

open Finset MeasureTheory Metric Filter Topology

section

variable {N : ℕ}

/-- 補題（中）：小さい t では 1 + t f は球面の上で正 -/
theorem exists_delta {f : V N → ℝ} (hf : CS f) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : V N, ‖x‖ = 1 → 0 < 1 + t * f x := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Sph N)).exists_bound_of_continuousOn (Continuous.continuousOn hf)
  have hp : (0 : ℝ) < |C| + 1 := by positivity
  refine ⟨1 / (|C| + 1), by positivity, fun t ht x hx => ?_⟩
  have h1 : |f x| ≤ |C| :=
    (hC ⟨x, by rw [mem_sphere_zero_iff_norm]; exact hx⟩ (Set.mem_univ _)).trans (le_abs_self C)
  have h2 : |t| * (|C| + 1) < 1 := by rwa [lt_div_iff₀ hp] at ht
  have h3 : |t * f x| ≤ |t| * |C| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  have h4 := neg_abs_le (t * f x)
  nlinarith [abs_nonneg t]

/-- 積分 J_s[g](t) = ∫ (1 + t f)^s g dσ（定義） -/
noncomputable def J (f : V N → ℝ) (s : ℝ) (g : V N → ℝ) (t : ℝ) : ℝ := sint fun x => (1 + t * f x) ^ s * g x

/-- 補題（軽）：t = 0 での値 -/
theorem J_zero (f : V N → ℝ) (s : ℝ) (g : V N → ℝ) : J f s g 0 = sint g := by
  unfold J
  refine sint_congr fun x _ => ?_
  rw [zero_mul, add_zero, Real.one_rpow, one_mul]

/-- 定理（重）：J_s[g]′ = s J_{s−1}[fg] -/
theorem J_deriv {f g : V N → ℝ} (hf : CS f) (hg : CS g) {δ : ℝ}
    (hpos : ∀ t : ℝ, |t| < δ → ∀ x : V N, ‖x‖ = 1 → 0 < 1 + t * f x) (s : ℝ) {t : ℝ} (ht : |t| < δ) :
    HasDerivAt (J f s g) (s * J f (s - 1) (fun x => f x * g x) t) t := by
  have hd : 0 < δ - |t| := by linarith
  have hf' : Continuous fun ω : Sph N => f ω := hf
  have hg' : Continuous fun ω : Sph N => g ω := hg
  have hball : ∀ r ∈ ball t (δ - |t|), |r| < δ := by
    intro r hr
    rw [mem_ball, Real.dist_eq] at hr
    have := abs_sub_abs_le_abs_sub r t
    linarith
  have hcb : ∀ r ∈ closedBall t ((δ - |t|) / 2), |r| < δ := fun r hr =>
    hball r (closedBall_subset_ball (by linarith) hr)
  have hlin : ∀ r : ℝ, Continuous fun ω : Sph N => 1 + r * f ω := fun r =>
    continuous_const.add (continuous_const.mul hf)
  have hF : ∀ r ∈ ball t (δ - |t|), Continuous fun ω : Sph N => (1 + r * f ω) ^ s * g ω := fun r hr =>
    ((hlin r).rpow_const fun ω => Or.inl (hpos r (hball r hr) ω (norm_sph ω)).ne').mul hg
  have hF' : ContinuousOn (fun q : ℝ × Sph N => s * ((1 + q.1 * f q.2) ^ (s - 1) * (f q.2 * g q.2)))
      (closedBall t ((δ - |t|) / 2) ×ˢ Set.univ) := by
    have h1 : Continuous fun q : ℝ × Sph N => 1 + q.1 * f q.2 :=
      continuous_const.add (continuous_fst.mul (hf'.comp continuous_snd))
    have h2 : Continuous fun q : ℝ × Sph N => f q.2 * g q.2 :=
      (hf'.comp continuous_snd).mul (hg'.comp continuous_snd)
    exact continuousOn_const.mul ((h1.continuousOn.rpow_const fun q hq =>
      Or.inl (hpos q.1 (hcb q.1 hq.1) q.2 (norm_sph q.2)).ne').mul h2.continuousOn)
  have h : HasDerivAt (fun r : ℝ => ∫ ω : Sph N, (1 + r * f ω) ^ s * g ω ∂(sig N))
      (∫ ω : Sph N, s * ((1 + t * f ω) ^ (s - 1) * (f ω * g ω)) ∂(sig N)) t := by
    refine hasDerivAt_param (sig N) (F := fun r (ω : Sph N) => (1 + r * f ω) ^ s * g ω)
      (F' := fun r (ω : Sph N) => s * ((1 + r * f ω) ^ (s - 1) * (f ω * g ω))) hd hF hF' ?_
    intro r hr ω
    have h1 : HasDerivAt (fun q : ℝ => 1 + q * f ω) (f ω) r := by
      simpa using ((hasDerivAt_id r).mul_const (f ω)).const_add 1
    have h2 := (h1.rpow_const (p := s) (Or.inl (hpos r (hball r hr) ω (norm_sph ω)).ne')).mul_const (g ω)
    convert h2 using 1
    ring
  have h3 : (∫ ω : Sph N, s * ((1 + t * f ω) ^ (s - 1) * (f ω * g ω)) ∂(sig N))
      = s * J f (s - 1) (fun x => f x * g x) t := integral_mul_left s _
  rw [← h3]
  exact h

/-- 球面の体積（定義） -/
noncomputable def vol (N : ℕ) : ℝ := sint fun _ : V N => (1 : ℝ)

/-- 補題（中）：球面の体積は正（N ≥ 1） -/
theorem vol_pos (hN : 1 ≤ N) : 0 < vol N := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h : vol N = ((sig N) Set.univ).toReal := by
    unfold vol sint
    rw [integral_const, smul_eq_mul, mul_one]
  rw [h]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  show (volume : Measure (V N)).toSphere Set.univ ≠ 0
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (measure_ball_pos _ _ one_pos).ne'

/-- 補題（重、計算）：E·I^{−q} の 2 階微分（E′(0) = I′(0) = 0） -/
theorem second_quot {E E1 I I1 : ℝ → ℝ} {E2 I2 δ q : ℝ} (hδ : 0 < δ)
    (hE : ∀ t, |t| < δ → HasDerivAt E (E1 t) t) (hE2 : HasDerivAt E1 E2 0)
    (hI : ∀ t, |t| < δ → HasDerivAt I (I1 t) t) (hI2 : HasDerivAt I1 I2 0) (hI0 : 0 < I 0)
    (hE10 : E1 0 = 0) (hI10 : I1 0 = 0) :
    HasDerivAt (fun t => E t * I t ^ (-q)) 0 0 ∧
      HasDerivAt (deriv fun t => E t * I t ^ (-q)) (E2 * I 0 ^ (-q) - q * E 0 * I2 * I 0 ^ (-q - 1)) 0 := by
  have h00 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ := by
    have := (continuous_abs : Continuous fun x : ℝ => |x|).tendsto 0
    exact this.eventually (gt_mem_nhds h00)
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < I t := (hI 0 h00).continuousAt.eventually (lt_mem_nhds hI0)
  have hD : ∀ t, |t| < δ → 0 < I t → HasDerivAt (fun t => E t * I t ^ (-q))
      (E1 t * I t ^ (-q) + E t * (I1 t * (-q) * I t ^ (-q - 1))) t := fun t h1 h2 =>
    (hE t h1).mul ((hI t h1).rpow_const (Or.inl h2.ne'))
  have hr : ∀ r : ℝ, HasDerivAt (fun t => I t ^ r) (I1 0 * r * I 0 ^ (r - 1)) 0 := fun r =>
    (hI 0 h00).rpow_const (Or.inl hI0.ne')
  constructor
  · have h := hD 0 h00 hI0
    rw [hE10, hI10] at h
    simpa using h
  · have h1 : (deriv fun t => E t * I t ^ (-q)) =ᶠ[𝓝 0]
        fun t => E1 t * I t ^ (-q) + E t * (I1 t * (-q) * I t ^ (-q - 1)) := by
      filter_upwards [hev, hev2] with t h1 h2
      exact (hD t h1 h2).deriv
    have h2 := (hE2.mul (hr (-q))).add ((hE 0 h00).mul ((hI2.mul_const (-q)).mul (hr (-q - 1))))
    refine (h2.congr_of_eventuallyEq h1).congr_deriv ?_
    rw [hE10, hI10]
    ring

/-- 補題（軽）：接方向の勾配の二乗の定数倍 -/
theorem gradSq_of_fderiv {w f : V N → ℝ} {x : V N} {c : ℝ} (h : fderiv ℝ w x = c • fderiv ℝ f x) :
    gradSq w x = c ^ 2 * gradSq f x := by
  unfold gradSq
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow]
  rw [← mul_sum]
  ring

/-- 曲線 w_t = (1 + t f)^m（定義） -/
noncomputable def wCurve (f : V N → ℝ) (m t : ℝ) (x : V N) : ℝ := (1 + t * f x) ^ m

/-- 補題（中）：w_t の勾配の二乗 -/
theorem gradSq_wCurve {f : V N → ℝ} (hf : Differentiable ℝ f) (m t : ℝ) {x : V N} (hx : 0 < 1 + t * f x) :
    gradSq (wCurve f m t) x = (m ^ 2 * t ^ 2) * ((1 + t * f x) ^ (2 * m - 2) * gradSq f x) := by
  have h1 : HasFDerivAt (fun y => 1 + t * f y) (t • fderiv ℝ f x) x :=
    ((hf x).hasFDerivAt.const_mul t).const_add 1
  have h2 := h1.rpow_const (p := m) (Or.inl hx.ne')
  have h3 : fderiv ℝ (wCurve f m t) x = (m * (1 + t * f x) ^ (m - 1) * t) • fderiv ℝ f x := by
    have : fderiv ℝ (wCurve f m t) x = _ := h2.fderiv
    rw [this, smul_smul]
  have h4 : ((1 + t * f x) ^ (m - 1)) ^ 2 = (1 + t * f x) ^ (2 * m - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  rw [gradSq_of_fderiv h3, mul_pow, mul_pow, h4]
  ring

end

/-- 山辺の定数 a = 4(n−1)/(n−2)（定義） -/
noncomputable def ya (n : ℕ) : ℝ := 4 * ((n : ℝ) - 1) / ((n : ℝ) - 2)

/-- 山辺の指数 p = 2n/(n−2)（定義） -/
noncomputable def yp (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)

/-- 山辺の汎関数の分子 ∫ (a|∇_S w|² + n(n−1)w²) dσ（定義） -/
noncomputable def yamNum (n : ℕ) (w : V (n + 1) → ℝ) : ℝ :=
  sint fun x => ya n * gradSq w x + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2

/-- 計量 w^{4/(n−2)}g₀ の体積 ∫ w^p dσ（定義） -/
noncomputable def yamVol (n : ℕ) (w : V (n + 1) → ℝ) : ℝ := sint fun x => w x ^ yp n

/-- 体積で規格化した山辺の汎関数（定義） -/
noncomputable def yamabe (n : ℕ) (w : V (n + 1) → ℝ) : ℝ := yamNum n w * yamVol n w ^ (-(2 / yp n))

/-- 宇宙項つきの作用 ∫(R − 2Λ)√g、2Λ = (n−1)(n−2)（定義、共形な計量 w^{4/(n−2)}g₀ の上） -/
noncomputable def ehLam (n : ℕ) (w : V (n + 1) → ℝ) : ℝ :=
  yamNum n w - ((n : ℝ) - 1) * ((n : ℝ) - 2) * yamVol n w

section

variable {n : ℕ} {f : V (n + 1) → ℝ}

/-- 補題（中）：曲線に沿う分子 -/
theorem yamNum_curve (hf : ContDiff ℝ 2 f) (m : ℝ) {δ : ℝ}
    (hpos : ∀ t : ℝ, |t| < δ → ∀ x : V (n + 1), ‖x‖ = 1 → 0 < 1 + t * f x) {t : ℝ} (ht : |t| < δ) :
    yamNum n (wCurve f m t) = ya n * m ^ 2 * (t ^ 2 * J f (2 * m - 2) (gradSq f) t)
      + (n : ℝ) * ((n : ℝ) - 1) * J f (2 * m) (fun _ => 1) t := by
  have hcs : ∀ (s : ℝ) {g : V (n + 1) → ℝ}, CS g → CS fun x => (1 + t * f x) ^ s * g x := by
    intro s g hg
    have h1 : Continuous fun ω : Sph (n + 1) => 1 + t * f ω :=
      continuous_const.add (continuous_const.mul (CS.of hf.continuous))
    exact (h1.rpow_const fun ω => Or.inl (hpos t ht ω (norm_sph ω)).ne').mul hg
  have c1 : CS fun x => ya n * m ^ 2 * t ^ 2 * ((1 + t * f x) ^ (2 * m - 2) * gradSq f x) :=
    continuous_const.mul (hcs (2 * m - 2) (CS.of (continuous_gradSq hf)))
  have c2 : CS fun x : V (n + 1) => (n : ℝ) * ((n : ℝ) - 1) * ((1 + t * f x) ^ (2 * m) * 1) :=
    continuous_const.mul (hcs (2 * m) (CS.of continuous_const))
  have h : yamNum n (wCurve f m t) = sint fun x =>
      ya n * m ^ 2 * t ^ 2 * ((1 + t * f x) ^ (2 * m - 2) * gradSq f x)
        + (n : ℝ) * ((n : ℝ) - 1) * ((1 + t * f x) ^ (2 * m) * 1) := by
    unfold yamNum
    refine sint_congr fun x hx => ?_
    have hp := hpos t ht x hx
    have h2 : wCurve f m t x ^ 2 = (1 + t * f x) ^ (2 * m) := by
      unfold wCurve
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      congr 1
      push_cast
      ring
    rw [gradSq_wCurve (hf.differentiable (by norm_num)) m t hp, h2]
    ring
  rw [h, sint_add c1 c2, sint_cmul, sint_cmul]
  unfold J
  ring

/-- 補題（中）：曲線に沿う体積 -/
theorem yamVol_curve (m : ℝ) {δ : ℝ}
    (hpos : ∀ t : ℝ, |t| < δ → ∀ x : V (n + 1), ‖x‖ = 1 → 0 < 1 + t * f x) {t : ℝ} (ht : |t| < δ) :
    yamVol n (wCurve f m t) = J f (m * yp n) (fun _ => 1) t := by
  unfold yamVol J
  refine sint_congr fun x hx => ?_
  unfold wCurve
  rw [← Real.rpow_mul (hpos t ht x hx).le, mul_one]

/-- 補題（重）：分子と体積の 1 階・2 階微分 -/
theorem curve_data (hf : ContDiff ℝ 2 f) (m : ℝ) : ∃ (δ : ℝ) (E1 I1 : ℝ → ℝ), 0 < δ
    ∧ (∀ t, |t| < δ → HasDerivAt (fun s => yamNum n (wCurve f m s)) (E1 t) t)
    ∧ (∀ t, |t| < δ → HasDerivAt (fun s => yamVol n (wCurve f m s)) (I1 t) t)
    ∧ HasDerivAt E1 (2 * ya n * m ^ 2 * sint (gradSq f)
        + (n : ℝ) * ((n : ℝ) - 1) * (2 * m * (2 * m - 1)) * sint fun x => f x ^ 2) 0
    ∧ HasDerivAt I1 (m * yp n * (m * yp n - 1) * sint fun x => f x ^ 2) 0
    ∧ E1 0 = (n : ℝ) * ((n : ℝ) - 1) * (2 * m) * sint f ∧ I1 0 = m * yp n * sint f
    ∧ yamNum n (wCurve f m 0) = (n : ℝ) * ((n : ℝ) - 1) * vol (n + 1)
    ∧ yamVol n (wCurve f m 0) = vol (n + 1) := by
  obtain ⟨δ, hδ, hpos⟩ := exists_delta (CS.of hf.continuous)
  have h00 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hopen : ∀ t : ℝ, |t| < δ → ∀ᶠ s in 𝓝 t, |s| < δ := fun t ht =>
    ((continuous_abs : Continuous fun x : ℝ => |x|).tendsto t).eventually (gt_mem_nhds ht)
  have cf : CS f := CS.of hf.continuous
  have cg : CS (gradSq f) := CS.of (continuous_gradSq hf)
  have c1 : CS fun _ : V (n + 1) => (1 : ℝ) := CS.of continuous_const
  have cf1 : CS fun x => f x * (1 : ℝ) := Continuous.mul cf c1
  have cfg : CS fun x => f x * gradSq f x := Continuous.mul cf cg
  have e1 : ∀ s, J f s (fun x => f x * (1 : ℝ)) 0 = sint f := fun s => by
    rw [J_zero]
    exact sint_congr fun x _ => mul_one _
  have e2 : ∀ s, J f s (fun x => f x * (f x * (1 : ℝ))) 0 = sint fun x => f x ^ 2 := fun s => by
    rw [J_zero]
    exact sint_congr fun x _ => by ring
  set s1 := 2 * m - 2 with hs1
  set c := (n : ℝ) * ((n : ℝ) - 1) with hc
  refine ⟨δ, fun t => ya n * m ^ 2 * (2 * t * J f s1 (gradSq f) t
      + t ^ 2 * (s1 * J f (s1 - 1) (fun x => f x * gradSq f x) t))
      + c * (2 * m * J f (2 * m - 1) (fun x => f x * (1 : ℝ)) t),
    fun t => m * yp n * J f (m * yp n - 1) (fun x => f x * (1 : ℝ)) t, hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := (((hasDerivAt_id t).pow 2).mul (J_deriv cf cg hpos s1 ht)).const_mul (ya n * m ^ 2)
    have h2 := (J_deriv cf c1 hpos (2 * m) ht).const_mul c
    have h3 := h1.add h2
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hopen t ht] with s hs
      exact yamNum_curve hf m hpos hs
    · simp only [id_eq, Nat.reduceSub, pow_one]
      push_cast
      ring
  · intro t ht
    refine (J_deriv cf c1 hpos (m * yp n) ht).congr_of_eventuallyEq ?_
    filter_upwards [hopen t ht] with s hs
    exact yamVol_curve m hpos hs
  · have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul (J_deriv cf cg hpos s1 h00)
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul ((J_deriv cf cfg hpos (s1 - 1) h00).const_mul s1)
    have h3 := ((J_deriv cf cf1 hpos (2 * m - 1) h00).const_mul (2 * m)).const_mul c
    have h4 := ((h1.add h2).const_mul (ya n * m ^ 2)).add h3
    refine h4.congr_deriv ?_
    rw [e2, J_zero f s1]
    simp only [id_eq, Nat.reduceSub, pow_one]
    push_cast
    ring
  · refine ((J_deriv cf cf1 hpos (m * yp n - 1) h00).const_mul (m * yp n)).congr_deriv ?_
    rw [e2]
    ring
  · show ya n * m ^ 2 * (2 * 0 * J f s1 (gradSq f) 0
      + 0 ^ 2 * (s1 * J f (s1 - 1) (fun x => f x * gradSq f x) 0))
      + c * (2 * m * J f (2 * m - 1) (fun x => f x * (1 : ℝ)) 0) = _
    rw [e1]
    ring
  · show m * yp n * J f (m * yp n - 1) (fun x => f x * (1 : ℝ)) 0 = _
    rw [e1]
  · rw [yamNum_curve hf m hpos h00, J_zero f (2 * m), hc]
    unfold vol
    ring
  · rw [yamVol_curve m hpos h00, J_zero]
    rfl

/-- 補題（軽）：(n−2)p = 2n、a = (n−1)(p−2)、p ≠ 0 -/
theorem yp_facts (hn : 3 ≤ n) :
    ((n : ℝ) - 2) * yp n = 2 * n ∧ ya n = ((n : ℝ) - 1) * (yp n - 2) ∧ yp n ≠ 0 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : ((n : ℝ) - 2) * yp n = 2 * n := by
    unfold yp
    exact mul_div_cancel₀ _ hn2
  have h2 : ((n : ℝ) - 2) * ya n = 4 * ((n : ℝ) - 1) := by
    unfold ya
    exact mul_div_cancel₀ _ hn2
  refine ⟨h1, mul_left_cancel₀ hn2 ?_, fun h => hn0 ?_⟩
  · linear_combination h2 - ((n : ℝ) - 1) * h1
  · rw [h, mul_zero] at h1
    linarith

/-- 定理（重）：体積で規格化した山辺の汎関数の第二変分。∫f dσ = 0 なら、w_t = (1 + t f)^m に沿って
    1 階微分は 0、2 階微分は 2am²·Vol^{−2/p}·(∫|∇_S f|² − n∫f²)。 -/
theorem yamabe_second (hn : 3 ≤ n) (hf : ContDiff ℝ 2 f) (h0 : sint f = 0) (m : ℝ) :
    HasDerivAt (fun t => yamabe n (wCurve f m t)) 0 0
      ∧ HasDerivAt (deriv fun t => yamabe n (wCurve f m t))
          (2 * ya n * m ^ 2 * vol (n + 1) ^ (-(2 / yp n)) * (sint (gradSq f) - (n : ℝ) * sint fun x => f x ^ 2)) 0 := by
  obtain ⟨δ, E1, I1, hδ, hE, hI, hE2, hI2, hE0, hI0, hE00, hI00⟩ := curve_data hf m
  have hV : 0 < vol (n + 1) := vol_pos (by omega)
  obtain ⟨_, hA, hp⟩ := yp_facts hn
  rw [h0, mul_zero] at hE0 hI0
  have h := second_quot (q := 2 / yp n) hδ hE hE2 hI hI2 (by rw [hI00]; exact hV) hE0 hI0
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  rw [hE00, hI00, Real.rpow_sub_one hV.ne']
  have hq : 2 / yp n * yp n = 2 := div_mul_cancel₀ _ hp
  generalize vol (n + 1) ^ (-(2 / yp n)) = W
  generalize 2 / yp n = q at hq ⊢
  have hv : vol (n + 1) * (W / vol (n + 1)) = W := mul_div_cancel₀ _ hV.ne'
  generalize W / vol (n + 1) = U at hv ⊢
  generalize sint (gradSq f) = D
  generalize (sint fun x => f x ^ 2) = S
  linear_combination 2 * m ^ 2 * n * S * W * hA
    - (n : ℝ) * (n - 1) * m * (m * yp n - 1) * S * (vol (n + 1) * U) * hq
    - 2 * (n : ℝ) * (n - 1) * m * (m * yp n - 1) * S * hv

/-- 定理（重）：宇宙項つきの作用の第二変分。どの f でも、w_t = (1 + t f)^m に沿って
    1 階微分は 0（丸い球面は停留点）、2 階微分は 2am²·(∫|∇_S f|² − n∫f²)。 -/
theorem ehLam_second (hn : 3 ≤ n) (hf : ContDiff ℝ 2 f) (m : ℝ) :
    HasDerivAt (fun t => ehLam n (wCurve f m t)) 0 0
      ∧ HasDerivAt (deriv fun t => ehLam n (wCurve f m t))
          (2 * ya n * m ^ 2 * (sint (gradSq f) - (n : ℝ) * sint fun x => f x ^ 2)) 0 := by
  obtain ⟨δ, E1, I1, hδ, hE, hI, hE2, hI2, hE0, hI0, _, _⟩ := curve_data hf m
  obtain ⟨hp, hA, _⟩ := yp_facts hn
  have h00 : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ :=
    ((continuous_abs : Continuous fun x : ℝ => |x|).tendsto 0).eventually (gt_mem_nhds h00)
  have hD : ∀ t, |t| < δ → HasDerivAt (fun t => ehLam n (wCurve f m t))
      (E1 t - ((n : ℝ) - 1) * ((n : ℝ) - 2) * I1 t) t := fun t ht =>
    (hE t ht).sub ((hI t ht).const_mul _)
  constructor
  · refine (hD 0 h00).congr_deriv ?_
    rw [hE0, hI0]
    linear_combination (-((n : ℝ) - 1) * m * sint f) * hp
  · have h1 : (deriv fun t => ehLam n (wCurve f m t)) =ᶠ[𝓝 0]
        fun t => E1 t - ((n : ℝ) - 1) * ((n : ℝ) - 2) * I1 t := by
      filter_upwards [hev] with t ht
      exact (hD t ht).deriv
    refine ((hE2.sub (hI2.const_mul (((n : ℝ) - 1) * ((n : ℝ) - 2)))).congr_of_eventuallyEq h1).congr_deriv ?_
    generalize sint (gradSq f) = D
    generalize (sint fun x => f x ^ 2) = S
    linear_combination (-((n : ℝ) - 1) * m * (m * yp n - 1) * S) * hp + 2 * m ^ 2 * n * S * hA

/-- 定理（中）：w が正の定数のとき（半径を変えるだけ）、規格化した山辺の汎関数は変わらない -/
theorem yamabe_const (hn : 3 ≤ n) {u : ℝ} (hu : 0 < u) :
    yamabe n (fun _ => u) = (n : ℝ) * ((n : ℝ) - 1) * vol (n + 1) * vol (n + 1) ^ (-(2 / yp n)) := by
  have hV : 0 < vol (n + 1) := vol_pos (by omega)
  obtain ⟨_, _, hp⟩ := yp_facts hn
  have h1 : yamNum n (fun _ => u) = (n : ℝ) * ((n : ℝ) - 1) * u ^ 2 * vol (n + 1) := by
    unfold yamNum vol
    rw [← sint_cmul]
    refine sint_congr fun x _ => ?_
    have h2 : fderiv ℝ (fun _ : V (n + 1) => u) x = 0 := (hasFDerivAt_const u x).fderiv
    unfold gradSq
    rw [h2]
    simp
  have h2 : yamVol n (fun _ => u) = u ^ yp n * vol (n + 1) := by
    unfold yamVol vol
    rw [← sint_cmul]
    exact sint_congr fun x _ => (mul_one _).symm
  have h3 : (u ^ yp n) ^ (-(2 / yp n)) = (u ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hu.le, show yp n * -(2 / yp n) = -((2 : ℕ) : ℝ) by
      push_cast
      linear_combination (-1 : ℝ) * mul_div_cancel₀ (2 : ℝ) hp, Real.rpow_neg hu.le, Real.rpow_natCast]
  unfold yamabe
  rw [h1, h2, Real.mul_rpow (Real.rpow_nonneg hu.le _) hV.le, h3]
  have hu2 : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hu 2).ne'
  linear_combination ((n : ℝ) * ((n : ℝ) - 1) * vol (n + 1) * vol (n + 1) ^ (-(2 / yp n))) * hu2

/-- 定理（中）：m = (n−2)/2 の曲線の共形因子 w^{4/(n−2)} は (1 + t f)²、体積の密度 w^p は (1 + t f)ⁿ -/
theorem wCurve_metric (hn : 3 ≤ n) {t : ℝ} {x : V (n + 1)} (hx : 0 < 1 + t * f x) :
    wCurve f (((n : ℝ) - 2) / 2) t x ^ (4 / ((n : ℝ) - 2)) = (1 + t * f x) ^ 2
      ∧ wCurve f (((n : ℝ) - 2) / 2) t x ^ yp n = (1 + t * f x) ^ n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold wCurve yp
  constructor
  · rw [← Real.rpow_mul hx.le, show ((n : ℝ) - 2) / 2 * (4 / ((n : ℝ) - 2)) = ((2 : ℕ) : ℝ) by
      push_cast
      linear_combination (1 / 2 : ℝ) * mul_div_cancel₀ (4 : ℝ) hn2, Real.rpow_natCast]
  · rw [← Real.rpow_mul hx.le, show ((n : ℝ) - 2) / 2 * (2 * (n : ℝ) / ((n : ℝ) - 2)) = (n : ℝ) by
      linear_combination (1 / 2 : ℝ) * mul_div_cancel₀ (2 * (n : ℝ)) hn2, Real.rpow_natCast]

end

end CFT.SphereVar
