/-
  XIII.4-E（5）：測地線の辺なら ∮k ds = 0。

  測地線は、測地的曲率 0 とは定義せず、首の 4 次元のユークリッド計量 ℓ²(dx² + dy²)/sin²y + ℓ²(dθ² + sin²θ dφ²) の Christoffel 記号
  （`diagJet` の `chr2`、計量の成分と微分から）による測地線の方程式 ∇_v v = λv で定義する（`Geo`。λ は媒介変数の取り方の自由度）。
  * `geo_iff`：θ, φ = 一定の曲線では、測地線 ⇔ k = 0
  * `xiii4e_geodesic`：境界の辺がすべて測地線なら ∮k ds = 0。GHY の項は 0 で、体積の項だけで (ℓ²/2G)(Σ(π − θ_i) − 2πχ)
  * `geo_volume_eq`：だから、測地線の辺をもつ二つの領域は、角の和と χ が同じなら、体積の項が等しい
  * `geoQuad_geo`：四辺とも測地線の四辺形の例。0 ≤ x ≤ sin 1、π/2 ≤ y、上の辺は sin(y − π/2) = ½cosh x
-/
import CFT.Geometry.NeckActionHeadline
import CFT.Foundations.HypothesisType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace CFT.NeckPatch

open Real Set MeasureTheory CFT.DiagonalMetricCurvature

set_option maxHeartbeats 1000000

/-- 首の 4 次元のユークリッド計量の Christoffel 記号 Γ^i_jk（定義、計量の成分と微分から） -/
noncomputable def nG (l y θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  (diagJet (nH (fN l y) l (sin θ)) (nDh l (sin θ) (cos θ) (fN1 l y)) (nDdh l (sin θ) (cos θ) (fN2 l y))).chr2

/-- 共変加速度 (∇_v v)^i = a^i + Γ^i_jk v^j v^k（定義）。速度 v と加速度 a は (x, y) の向き -/
noncomputable def covA (l θ : ℝ) (z v a : ℂ) (i : Fin 4) : ℝ :=
  (![a.re, a.im, 0, 0] : Fin 4 → ℝ) i
    + ∑ j, ∑ k, nG l z.im θ i j k * ((![v.re, v.im, 0, 0] : Fin 4 → ℝ) j * (![v.re, v.im, 0, 0] : Fin 4 → ℝ) k)

/-- 測地線の方程式 ∇_v v = λv（定義） -/
def Geo (l θ : ℝ) (z v a : ℂ) : Prop := ∃ lam : ℝ, ∀ i, covA l θ z v a i = lam * (![v.re, v.im, 0, 0] : Fin 4 → ℝ) i

/-- 計算（重）：共変加速度の成分 -/
theorem covA_eq {l θ : ℝ} (hl : l ≠ 0) (hθ : sin θ ≠ 0) {z : ℂ} (hz : sin z.im ≠ 0) (v a : ℂ) :
    covA l θ z v a 0 = a.re + 2 * (-(cos z.im / sin z.im)) * (v.re * v.im) ∧
    covA l θ z v a 1 = a.im + cos z.im / sin z.im * v.re ^ 2 + -(cos z.im / sin z.im) * v.im ^ 2 ∧
    covA l θ z v a 2 = 0 ∧ covA l θ z v a 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [covA, nG, nH, nDh, fN, fN1, CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, diagJet, diagInv, diagDg,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons] <;>
    field_simp <;> ring

/-- 定理（重）：θ, φ = 一定の曲線では、測地線であることと、測地的曲率が 0 であることは同じ -/
theorem geo_iff {l θ : ℝ} (hl : l ≠ 0) (hθ : sin θ ≠ 0) {z v a : ℂ} (hz : sin z.im ≠ 0) (hv : v ≠ 0) :
    Geo l θ z v a ↔ kgd z v a = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := covA_eq hl hθ hz v a
  have hn : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h
    refine hv (Complex.ext ?_ ?_)
    · show v.re = 0
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    · show v.im = 0
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  rw [← kgd_eq z v a hv, ← h0, ← h1]
  generalize covA l θ z v a = X at h2 h3 ⊢
  constructor
  · rintro ⟨m, hm⟩
    have m0 : X 0 = m * v.re := hm 0
    have m1 : X 1 = m * v.im := hm 1
    rw [m0, m1, div_eq_zero_iff]
    left
    ring
  · intro h
    have h' : -v.im * X 0 + v.re * X 1 = 0 := (div_eq_zero_iff.1 h).resolve_right hn
    refine ⟨(X 0 * v.re + X 1 * v.im) / (v.re ^ 2 + v.im ^ 2), fun i => ?_⟩
    fin_cases i
    · show X 0 = (X 0 * v.re + X 1 * v.im) / (v.re ^ 2 + v.im ^ 2) * v.re
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination -v.im * h'
    · show X 1 = (X 0 * v.re + X 1 * v.im) / (v.re ^ 2 + v.im ^ 2) * v.im
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination v.re * h'
    · exact h2.trans (mul_zero _).symm
    · exact h3.trans (mul_zero _).symm

/-- 四辺形の i 番の辺が測地線であること（定義） -/
def GeoSide (l θ : ℝ) (Φ : ℝ × ℝ → ℂ) (i : Fin 4) : Prop := ∀ t ∈ Ioo (0 : ℝ) 1, Geo l θ (side Φ i t) (sideV Φ i t) (sideA Φ i t)

/-- 補題（中）：辺の上では 0 < y < π、速度は 0 でない -/
theorem side_reg {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sin (side Φ i t).im ≠ 0 ∧ sideV Φ i t ≠ 0 := by
  have key : ∀ p ∈ Q, sin (Φ p).im ≠ 0 := fun p hp => (sin_pos_of_pos_of_lt_pi (H.strip p hp).1 (H.strip p hp).2).ne'
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have r : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  fin_cases i
  · exact ⟨key (t, 0) ⟨ht, z⟩, (ds_ne H (p := (t, 0)) ⟨ht, z⟩).1⟩
  · exact ⟨key (1, t) ⟨o, ht⟩, (ds_ne H (p := (1, t)) ⟨o, ht⟩).2⟩
  · exact ⟨key (1 - t, 1) ⟨r, o⟩, neg_ne_zero.2 (ds_ne H (p := (1 - t, 1)) ⟨r, o⟩).1⟩
  · exact ⟨key (0, 1 - t) ⟨z, r⟩, neg_ne_zero.2 (ds_ne H (p := (0, 1 - t)) ⟨z, r⟩).2⟩

/-- 定理（中）：測地線の辺では ∫k ds = 0 -/
theorem sideK_zero {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) {l θ : ℝ} (hl : l ≠ 0) (hθ : sin θ ≠ 0) {i : Fin 4} (h : GeoSide l θ Φ i) :
    sideK Φ i = 0 := by
  have e : ∫ t in (0 : ℝ)..1, kgd (side Φ i t) (sideV Φ i t) (sideA Φ i t) = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_not_mem volume] with t ht hm
    rw [uIoc_of_le zero_le_one] at hm
    obtain ⟨h1, h2⟩ := side_reg H i (t := t) ⟨hm.1.le, hm.2⟩
    exact (geo_iff hl hθ h1 h2).1 (h t ⟨hm.1, lt_of_le_of_ne hm.2 ht⟩)
  rw [sideK_eq, e, intervalIntegral.integral_zero]

/-- 境界の辺がすべて測地線であること（定義） -/
def Region.GeoBd {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] (D : Region F E V) (l θ : ℝ) : Prop :=
  ∀ x, (Finset.univ.filter fun z => D.e z = D.e x).card = 1 → GeoSide l θ (D.Φ x.1) x.2

/-- XIII.4-E（定理・重）：境界の辺がすべて測地線なら、∮k ds = 0。だから
    −A/ℓ² + Σ(π − θ_v) = 2πχ、GHY の項は 0、体積の項だけで (ℓ²/2G)(Σ(π − θ_v) − 2πχ) -/
theorem xiii4e_geodesic {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] (D : Region F E V)
    {G l θ : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) (hθ : sin θ ≠ 0) (h : D.GeoBd l θ) :
    D.K = 0 ∧ (-(D.A l) / l ^ 2 + ∑ w ∈ D.VB, (π - D.ang w) = 2 * π * D.chi) ∧ ghy G l D = 0 ∧
      ∑ f, volAct G l (D.Φ f) = l ^ 2 / (2 * G) * (∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi) := by
  have k : D.K = 0 := by
    unfold Region.K
    refine Finset.sum_eq_zero fun ε hε => Finset.sum_eq_zero fun x hx => ?_
    have hx' : D.e x = ε := (Finset.mem_filter.1 hx).2
    refine sideK_zero (D.patch x.1) hl hθ (h x ?_)
    rw [hx']
    exact (Finset.mem_filter.1 hε).2
  have g := region_gauss_bonnet D hl
  rw [k, add_zero] at g
  refine ⟨k, g, ?_, (action_formula D hG hl).2.2.1 k⟩
  unfold ghy
  rw [k, mul_zero]

/-- 定理（中）：測地線の辺をもつ二つの領域は、角の和と χ が同じなら、体積の項が等しい -/
theorem geo_volume_eq {F E V F' E' V' : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Fintype F'] [Fintype E'] [Fintype V'] [DecidableEq E'] [DecidableEq V'] (D : Region F E V) (D' : Region F' E' V')
    {G l θ : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) (hθ : sin θ ≠ 0) (h : D.GeoBd l θ) (h' : D'.GeoBd l θ)
    (ha : ∑ w ∈ D'.VB, (π - D'.ang w) = ∑ w ∈ D.VB, (π - D.ang w)) (hc : D'.chi = D.chi) :
    ∑ f, volAct G l (D'.Φ f) = ∑ f, volAct G l (D.Φ f) := by
  rw [(xiii4e_geodesic D hG hl hθ h).2.2.2, (xiii4e_geodesic D' hG hl hθ h').2.2.2, ha, hc]

/-! ### 例：四辺とも測地線の四辺形 -/

/-- 上の辺の高さ θ(s) = arcsin(½cosh(sin s)) と、その微分（定義） -/
noncomputable def qq (s : ℝ) : ℝ := cosh (sin s) / 2
noncomputable def q1 (s : ℝ) : ℝ := sinh (sin s) * cos s / 2
noncomputable def q2 (s : ℝ) : ℝ := (cosh (sin s) * cos s * cos s + sinh (sin s) * -sin s) / 2
noncomputable def th (s : ℝ) : ℝ := arcsin (qq s)
noncomputable def th1 (s : ℝ) : ℝ := q1 s / cos (th s)
noncomputable def th2 (s : ℝ) : ℝ := (q2 s * cos (th s) - q1 s * (-sin (th s) * th1 s)) / cos (th s) ^ 2

theorem qq_bound (s : ℝ) : 0 < qq s ∧ qq s < 1 := by
  have h1 : cosh (sin s) ≤ cosh 1 := by
    rw [cosh_le_cosh, abs_one]
    exact abs_sin_le_one s
  have h2 : cosh 1 < 2 := by
    rw [cosh_eq]
    have a := exp_one_lt_d9
    have b : rexp (-1) < 1 := exp_lt_one (by norm_num)
    linarith
  unfold qq
  exact ⟨half_pos (cosh_pos _), by linarith⟩

theorem sin_th (s : ℝ) : sin (th s) = qq s := sin_arcsin (by linarith [(qq_bound s).1]) (qq_bound s).2.le

theorem th_bound (s : ℝ) : 0 < th s ∧ th s < π / 2 := ⟨arcsin_pos.2 (qq_bound s).1, arcsin_lt_pi_div_two.2 (qq_bound s).2⟩

theorem cos_th (s : ℝ) : 0 < cos (th s) := cos_pos_of_mem_Ioo ⟨by linarith [(th_bound s).1, pi_pos], (th_bound s).2⟩

theorem qq_deriv (s : ℝ) : HasDerivAt qq (q1 s) s ∧ HasDerivAt q1 (q2 s) s := by
  have a := (hasDerivAt_cosh (sin s)).comp s (hasDerivAt_sin s)
  have b := (hasDerivAt_sinh (sin s)).comp s (hasDerivAt_sin s)
  exact ⟨a.div_const 2, (b.mul (hasDerivAt_cos s)).div_const 2⟩

theorem th_deriv (s : ℝ) : HasDerivAt th (th1 s) s ∧ HasDerivAt th1 (th2 s) s := by
  have b := qq_bound s
  have h1 : HasDerivAt th (th1 s) s := by
    refine ((hasDerivAt_arcsin (x := qq s) (by linarith) b.2.ne).comp s (qq_deriv s).1).congr_deriv ?_
    unfold th1 th
    rw [cos_arcsin]
    ring
  exact ⟨h1, (qq_deriv s).2.div ((hasDerivAt_cos (th s)).comp s h1) (cos_th s).ne'⟩

theorem th_smooth : ContDiff ℝ 3 th := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have b := qq_bound s
  have h : ContDiff ℝ 3 qq := (contDiff_cosh.comp contDiff_sin).div_const 2
  exact (contDiffAt_arcsin (x := qq s) (by linarith) b.2.ne).comp s h.contDiffAt

/-- 四辺とも測地線の四辺形（定義） -/
noncomputable def geoQuad (p : ℝ × ℝ) : ℂ := ((sin p.1 : ℝ) : ℂ) + ((π / 2 + p.2 * th p.1 : ℝ) : ℂ) * Complex.I

theorem geoQuad_smooth : ContDiff ℝ 3 geoQuad :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_sin.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_snd.mul (th_smooth.comp contDiff_fst)))).mul contDiff_const)

/-- 補題（中）：geoQuad の偏微分 -/
theorem geoQuad_ds : (ds geoQuad = fun p => ((cos p.1 : ℝ) : ℂ) + ((p.2 * th1 p.1 : ℝ) : ℂ) * Complex.I) ∧
    dt geoQuad = fun p => ((th p.1 : ℝ) : ℂ) * Complex.I := by
  constructor <;> funext ⟨s, t⟩ <;> have k := line_ds (geoQuad_smooth.differentiable (by norm_num)) s t
  · have g : HasDerivAt (fun s : ℝ => ((sin s : ℝ) : ℂ) + ((π / 2 + t * th s : ℝ) : ℂ) * Complex.I)
        (((cos s : ℝ) : ℂ) + ((t * th1 s : ℝ) : ℂ) * Complex.I) s :=
      (hasDerivAt_sin s).ofReal_comp.add ((((th_deriv s).1.const_mul t).const_add (π / 2)).ofReal_comp.mul_const Complex.I)
    exact k.1.unique g
  · have g0 : HasDerivAt (fun t : ℝ => π / 2 + t * th s) (th s) t :=
      (((hasDerivAt_id' t).mul_const (th s)).congr_deriv (one_mul _)).const_add (π / 2)
    have g : HasDerivAt (fun t : ℝ => ((sin s : ℝ) : ℂ) + ((π / 2 + t * th s : ℝ) : ℂ) * Complex.I) (((th s : ℝ) : ℂ) * Complex.I) t :=
      (g0.ofReal_comp.mul_const Complex.I).const_add ((sin s : ℝ) : ℂ)
    exact k.2.unique g

theorem geoQuad_dds (s t : ℝ) : ds (ds geoQuad) (s, t) = ((-sin s : ℝ) : ℂ) + ((t * th2 s : ℝ) : ℂ) * Complex.I ∧ dt (dt geoQuad) (s, t) = 0 := by
  obtain ⟨c1, c2⟩ := smooth_ds (n := 2) geoQuad_smooth
  have k1 := (line_ds (c1.differentiable (by norm_num)) s t).1
  have k2 := (line_ds (c2.differentiable (by norm_num)) s t).2
  constructor
  · have g : HasDerivAt (fun s : ℝ => ((cos s : ℝ) : ℂ) + ((t * th1 s : ℝ) : ℂ) * Complex.I)
        (((-sin s : ℝ) : ℂ) + ((t * th2 s : ℝ) : ℂ) * Complex.I) s :=
      (hasDerivAt_cos s).ofReal_comp.add (((th_deriv s).2.const_mul t).ofReal_comp.mul_const Complex.I)
    refine k1.unique ?_
    rw [geoQuad_ds.1]
    exact g
  · refine k2.unique ?_
    rw [geoQuad_ds.2]
    exact hasDerivAt_const t _

theorem re_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  constructor <;> simp

theorem geoQuad_im (s t : ℝ) : (geoQuad (s, t)).im = π / 2 + t * th s := (re_im _ _).2

theorem geoQuad_patch : Patch geoQuad := by
  refine ⟨geoQuad_smooth, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨-, ht⟩
    have b := th_bound s
    have h1 : 0 ≤ t * th s := mul_nonneg ht.1 b.1.le
    have h2 : t * th s ≤ th s := mul_le_of_le_one_left b.1.le ht.2
    rw [geoQuad_im]
    exact ⟨by linarith [pi_pos], by linarith⟩
  · rintro ⟨s, t⟩ ⟨hs, -⟩
    have b := th_bound s
    have c : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2, pi_gt_three]⟩
    rw [geoQuad_ds.1, geoQuad_ds.2]
    beta_reduce
    rw [(re_im _ _).1, (re_im _ _).2, Complex.mul_I_im, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    have := mul_pos c b.1
    linarith

/-- 計算（重）：s の向きの線は、t = 0 と t = 1 で測地的曲率 0 -/
theorem geoQuad_kS {s : ℝ} (hs : cos s ≠ 0) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    kgd (geoQuad (s, t)) (ds geoQuad (s, t)) (ds (ds geoQuad) (s, t)) = 0 := by
  rw [(geoQuad_dds s t).1, geoQuad_ds.1]
  unfold kgd
  rw [geoQuad_im, im_div, Complex.normSq_apply]
  beta_reduce
  rw [(re_im _ _).1, (re_im _ _).2, (re_im _ _).1, (re_im _ _).2]
  rcases ht with rfl | rfl
  · rw [zero_mul, add_zero, cos_pi_div_two]
    simp
  · rw [one_mul, one_mul, one_mul, add_comm (π / 2) (th s), cos_add_pi_div_two, sin_add_pi_div_two]
    have c := (cos_th s).ne'
    have S := sin_th s
    have hq : qq s = cosh (sin s) / 2 := rfl
    have e1 : cos (th s) * th1 s = q1 s := by
      unfold th1
      field_simp
    have e2 : cos (th s) * th2 s = q2 s + sin (th s) * th1 s ^ 2 := by
      have : q1 s = cos (th s) * th1 s := e1.symm
      unfold th2
      rw [this]
      field_simp
      ring
    have n : cos s * cos s + th1 s * th1 s ≠ 0 := by
      have := mul_self_pos.2 hs
      nlinarith [mul_self_nonneg (th1 s)]
    unfold q1 at e1
    unfold q2 at e2
    rw [hq] at S
    generalize cos (th s) = C at c e1 e2 ⊢
    generalize sin (th s) = T at S e2 ⊢
    generalize th1 s = u at e1 e2 n ⊢
    generalize th2 s = w at e2 ⊢
    rw [div_add' _ _ _ n, div_eq_zero_iff]
    left
    have k : C * (cos s * w - -sin s * u + -T / C * cos s * (cos s * cos s + u * u)) = 0 := by
      have k2 : C * (-T / C) = -T := by field_simp
      linear_combination cos s * e2 + sin s * e1 + cos s * (cos s * cos s + u * u) * k2 - cos s * cos s * cos s * S
    exact (mul_eq_zero.1 k).resolve_left c

/-- 例（重）：geoQuad の四つの辺は、すべて測地線 -/
theorem geoQuad_geo {l θ : ℝ} (hl : l ≠ 0) (hθ : sin θ ≠ 0) (i : Fin 4) : GeoSide l θ geoQuad i := by
  intro t ht
  obtain ⟨h1, h2⟩ := side_reg geoQuad_patch i (t := t) ⟨ht.1.le, ht.2.le⟩
  refine (geo_iff hl hθ h1 h2).2 ?_
  have c : ∀ s ∈ Ioo (0 : ℝ) 1, cos s ≠ 0 := fun s hs =>
    (cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2, pi_gt_three]⟩).ne'
  have kv : ∀ s t, kgd (geoQuad (s, t)) (dt geoQuad (s, t)) (dt (dt geoQuad) (s, t)) = 0 := fun s t => by
    rw [(geoQuad_dds s t).2, geoQuad_ds.2]
    unfold kgd
    simp
  fin_cases i
  · exact geoQuad_kS (c t ht) (Or.inl rfl)
  · exact kv 1 t
  · show kgd (geoQuad (1 - t, 1)) (-ds geoQuad (1 - t, 1)) (ds (ds geoQuad) (1 - t, 1)) = 0
    rw [kgd_reverse, geoQuad_kS (c (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (Or.inr rfl), neg_zero]
  · show kgd (geoQuad (0, 1 - t)) (-dt geoQuad (0, 1 - t)) (dt (dt geoQuad) (0, 1 - t)) = 0
    rw [kgd_reverse, kv, neg_zero]

/-- 仮定をみたす例 -/
theorem xiii4e_geodesic_nonempty : hyp% xiii4e_geodesic := by
  have hs : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  exact ⟨Unit, Fin 4, Fin 4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, box geoQuad_patch, 1, 1, π / 2,
    one_ne_zero, one_ne_zero, hs, fun x _ => geoQuad_geo one_ne_zero hs x.2, trivial⟩

end CFT.NeckPatch
