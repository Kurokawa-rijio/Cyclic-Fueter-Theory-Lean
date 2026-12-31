/-
  首と帽子の滑らかなつなぎ目、7 段目:長さを座標にとり、帽子を極まで延ばす

  exists_thin_junction の解(目盛り Λ、dl = Λ ds)を、首の端 s = 0 からの長さ l を座標にとって書き直す。
  帽子の上では θ = l − c なので r = cos(l − c)、W = −sin(l − c) で、そのまま極 l = c + π/2 まで延びる。

  定理 exists_profile:e によらない C と e₁ > 0 があり、0 < e < e₁ のどの e にも、全直線で C^∞ の R、W と c、l₀ があって
    * l ≤ 0 では厳密な首 R = 1、W = 0
    * l₀ ≤ l では厳密な帽子 R = cos(l − c)、W = −sin(l − c)。0 ≤ l₀ ≤ Ce、|c| ≤ Ce、0 < l₀ − c < π/2
    * 0 ≤ l ≤ l₀ で |R − 1| ≤ Ce²、|W|, |R'| ≤ Ce、|W'|, |R''| ≤ C
    * l < c + π/2 で R > 0、切り口の拘束 e2HamC(ℓ = 1、K = 2ℓ² = 2)をみたす(' は長さ l による本当の微分)

  断り:極 l = c + π/2 では拘束を述べていない(r = 0 で割るため)。極の近くは厳密な帽子。
-/
import CFT.Junction.SmoothJunctionWidth
import CFT.Junction.E2GeneralConstraint
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Hom.Set

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-- 正の目盛りから、長さを座標にとる -/
theorem chart {lam : ℝ → ℝ} (hc : Continuous lam) {κ : ℝ} (κ0 : 0 < κ) (hκ : ∀ s, κ ≤ lam s) :
    ∃ φ : ℝ → ℝ, StrictMono φ ∧ (∀ s, φ (∫ t in (0 : ℝ)..s, lam t) = s) ∧ (∀ x, ∫ t in (0 : ℝ)..(φ x), lam t = x) ∧
      ∀ x, HasDerivAt φ (lam (φ x))⁻¹ x := by
  let f : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, lam t
  have fd : ∀ s, HasDerivAt f (lam s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have pos : ∀ s, 0 < lam s := fun s => κ0.trans_le (hκ s)
  have mono : StrictMono f := strictMono_of_deriv_pos fun s => by rw [(fd s).deriv]; exact pos s
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun s => (fd s).continuousAt
  have dd : ∀ s, HasDerivAt (fun s => f s - κ * s) (lam s - κ) s := fun s =>
    ((fd s).sub ((hasDerivAt_id' s).const_mul κ)).congr_deriv (by ring)
  have m2 : Monotone fun s => f s - κ * s := monotone_of_deriv_nonneg (fun s => (dd s).differentiableAt) fun s => by
    rw [(dd s).deriv]; linarith [hκ s]
  have f0 : f 0 = 0 := intervalIntegral.integral_same
  have top : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop κ0)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have := m2 hs
    simp only [f0, mul_zero, sub_zero] at this
    show κ * s ≤ f s
    linarith
  have bot : Tendsto f atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot κ0)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have := m2 hs
    simp only [f0, mul_zero, sub_zero] at this
    show f s ≤ κ * s
    linarith
  let E := StrictMono.orderIsoOfSurjective f mono (fc.surjective top bot)
  have r1 : ∀ s, E.symm (f s) = s := fun s => E.symm_apply_apply s
  have r2 : ∀ x, f (E.symm x) = x := fun x => E.apply_symm_apply x
  exact ⟨E.symm, E.symm.strictMono, r1, r2, fun x =>
    HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (fd _) (pos _).ne' (Eventually.of_forall r2)⟩

/-- 目盛りつきの拘束 Constr は、長さによる微分で書いた一般の拘束 e2HamC(K = 2)と同じ -/
theorem ham_of_constr {L r W : ℝ → ℝ} {s : ℝ} (h : Constr 1 L r W s) (r0 : 0 < r s) :
    CFT.E2.e2HamC 2 (r s) (dl L r s) (dl L (dl L r) s) (W s) (dl L W s) := by
  have h' : r s * dl L (dl L r) s + ((dl L r s) ^ 2 - 1) / 2 + 1 ^ 2 * (dl L W s) ^ 2
      + 1 ^ 2 * (1 - W s ^ 2) ^ 2 / (2 * r s ^ 2) = 0 := h
  have r1 := r0.ne'
  unfold CFT.E2.e2HamC
  have e : r s * dl L (dl L r) s = -(((dl L r s) ^ 2 - 1) / 2 + (dl L W s) ^ 2 + (1 - W s ^ 2) ^ 2 / (2 * r s ^ 2)) := by
    linear_combination h'
  rw [show 1 - dl L r s ^ 2 - 2 * r s * dl L (dl L r) s = 1 - dl L r s ^ 2 - 2 * (r s * dl L (dl L r) s) by ring, e]
  field_simp
  ring

/-- 帽子は拘束をみたす -/
theorem ham_cap {x : ℝ} (h : 0 < Real.cos x) :
    CFT.E2.e2HamC 2 (Real.cos x) (-Real.sin x) (-Real.cos x) (-Real.sin x) (-Real.cos x) := by
  have h1 := h.ne'
  unfold CFT.E2.e2HamC
  have s : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [neg_sq, neg_sq, s]
  field_simp
  ring

theorem cos_shift (c l : ℝ) : HasDerivAt (fun l => Real.cos (l - c)) (-Real.sin (l - c)) l :=
  (((hasDerivAt_id' l).sub_const c).cos).congr_deriv (by ring)

theorem sin_shift (c l : ℝ) : HasDerivAt (fun l => -Real.sin (l - c)) (-Real.cos (l - c)) l :=
  (((hasDerivAt_id' l).sub_const c).sin.neg).congr_deriv (by ring)

/-- 長さを座標にとった、首から極までの断面 -/
def IsProfile (C e : ℝ) (R W : ℝ → ℝ) (c l0 : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) R ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧ (0 ≤ l0 ∧ l0 ≤ C * e) ∧ |c| ≤ C * e ∧
    (0 < l0 - c ∧ l0 - c < Real.pi / 2) ∧ (∀ l ≤ 0, R l = 1 ∧ W l = 0) ∧
    (∀ l, l0 ≤ l → R l = Real.cos (l - c) ∧ W l = -Real.sin (l - c)) ∧
    (∀ l ∈ Icc 0 l0, |R l - 1| ≤ C * e ^ 2 ∧ |W l| ≤ C * e ∧ |deriv R l| ≤ C * e ∧ |deriv W l| ≤ C ∧
      |deriv (deriv R) l| ≤ C) ∧
    ∀ l < c + Real.pi / 2, 0 < R l ∧
      CFT.E2.e2HamC 2 (R l) (deriv R l) (deriv (deriv R) l) (W l) (deriv W l)

/-- 首から極までの、滑らかで拘束をみたす断面の族 -/
theorem exists_profile : ∃ C e1 : ℝ, 0 ≤ C ∧ 0 < e1 ∧ ∀ e, 0 < e → e < e1 → ∃ (R W : ℝ → ℝ) (c l0 : ℝ),
    IsProfile C e R W c l0 := by
  obtain ⟨m, e1, C, hm, e1p, H⟩ := exists_thin_junction
  refine ⟨3 * |C| + 1, e1, by positivity, e1p, fun e e0 he => ?_⟩
  obtain ⟨L, r, W, θ, ⟨Ls, rs, Ws⟩, Hc, Hn, Hcap, Hlen, Hb, -, -⟩ := H e e0 he
  have CC := le_abs_self C
  have C0 := abs_nonneg C
  -- 止めた目盛り
  let b := m + 5 / 4
  have b1 : 1 + m < b := by simp only [b]; linarith
  have b2 : b < m + 3 / 2 := by simp only [b]; linarith
  let lam : ℝ → ℝ := fun s => L (min s b)
  have lamc : Continuous lam := Ls.continuousOn.comp_continuous (continuous_id.min continuous_const)
    fun s => (min_le_right s b).trans_lt b2
  have lame : ∀ s ≤ b, lam s = L s := fun s hs => by simp only [lam]; rw [min_eq_left hs]
  have lamp : ∀ s, 0 < lam s := fun s => (Hc _ ((min_le_right s b).trans_lt b2)).1
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_isMinOn ⟨0, le_rfl, by linarith⟩ lamc.continuousOn
  have κ : ∀ s, min e (lam y) ≤ lam s := by
    intro s
    rcases le_total s 0 with h | h
    · rw [lame s (by linarith), (Hn s h).1]; exact min_le_left _ _
    · rcases le_total s b with h' | h'
      · exact (min_le_right _ _).trans (hy ⟨h, h'⟩)
      · have : lam s = lam b := by simp only [lam]; rw [min_eq_right h', min_self]
        rw [this]; exact (min_le_right _ _).trans (hy ⟨by linarith, le_rfl⟩)
  obtain ⟨φ, φm, φ1, φ2, φd⟩ := chart lamc (lt_min e0 (lamp y)) κ
  let f : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, lam t
  have fd : ∀ s, HasDerivAt f (lam s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (lamc.intervalIntegrable _ _) (lamc.stronglyMeasurableAtFilter _ _) lamc.continuousAt
  have f0 : f 0 = 0 := intervalIntegral.integral_same
  have φf : ∀ s, φ (f s) = s := φ1
  have φ0 : φ 0 = 0 := by have h := φf 0; rwa [f0] at h
  let l0 := f (1 + m)
  let l1 := f b
  have φl0 : φ l0 = 1 + m := φf _
  have φl1 : φ l1 = b := φf _
  have l01 : l0 < l1 := φm.lt_iff_lt.mp (by rw [φl0, φl1]; exact b1)
  have l00 : 0 < l0 := φm.lt_iff_lt.mp (by rw [φl0, φ0]; linarith)
  have l0le : l0 ≤ C * e := by
    refine le_trans (le_of_eq ?_) Hlen
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    exact lame s (hs.2.trans b1.le)
  -- 帽子の角
  let c := l0 - θ (1 + m)
  have capm := Hcap (1 + m) ⟨le_rfl, by linarith⟩
  have θf : ∀ s ∈ Icc (1 + m) b, θ s = f s - c := by
    intro s hs
    have d : ∀ s ∈ Icc (1 + m) b, HasDerivAt (fun s => θ s - f s) 0 s := fun s hs =>
      ((Hcap s ⟨hs.1, hs.2.trans_lt b2⟩).2.2.1.sub (fd s)).congr_deriv (by rw [lame s hs.2, sub_self])
    have k := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) s hs
    simp only [c, l0]
    simp only at k
    linarith
  -- 断面
  let Rr : ℝ → ℝ := fun l => if l ≤ l0 then r (φ l) else Real.cos (l - c)
  let Ww : ℝ → ℝ := fun l => if l ≤ l0 then W (φ l) else -Real.sin (l - c)
  have capφ : ∀ l, l0 ≤ l → l ≤ l1 → r (φ l) = Real.cos (l - c) ∧ W (φ l) = -Real.sin (l - c) := by
    intro l h1 h2
    have m1 : φ l ∈ Icc (1 + m) b := ⟨by rw [← φl0]; exact φm.monotone h1, by rw [← φl1]; exact φm.monotone h2⟩
    obtain ⟨-, -, -, a, a'⟩ := Hcap (φ l) ⟨m1.1, m1.2.trans_lt b2⟩
    rw [a, a', θf _ m1, show f (φ l) = l from φ2 l]
    exact ⟨rfl, rfl⟩
  have eA : ∀ l < l1, Rr l = r (φ l) ∧ Ww l = W (φ l) := by
    intro l hl
    simp only [Rr, Ww]
    split_ifs with h
    · exact ⟨rfl, rfl⟩
    · obtain ⟨a, a'⟩ := capφ l (not_le.mp h).le hl.le
      exact ⟨a.symm, a'.symm⟩
  have eB : ∀ l, l0 ≤ l → Rr l = Real.cos (l - c) ∧ Ww l = -Real.sin (l - c) := by
    intro l hl
    simp only [Rr, Ww]
    split_ifs with h
    · exact capφ l hl (h.trans l01.le)
    · exact ⟨rfl, rfl⟩
  have φb : ∀ l < l1, φ l < b := fun l hl => by rw [← φl1]; exact φm hl
  -- 滑らかさ
  have maps : MapsTo φ (Iio l1) (Iio (m + 3 / 2)) := fun l hl => (φb l hl).trans b2
  have φs : ContDiffOn ℝ (⊤ : ℕ∞) φ (Iio l1) := by
    refine contDiffOn_infty.mpr fun n => ?_
    induction n with
    | zero => exact contDiffOn_zero.mpr fun l _ => (φd l).continuousAt.continuousWithinAt
    | succ n ih =>
      refine cdo_succ isOpen_Iio (f' := fun l => (L (φ l))⁻¹) (fun l hl => ?_) ?_
      · show HasDerivAt φ (L (φ l))⁻¹ l
        rw [← lame _ (φb l hl).le]; exact φd l
      · exact ((contDiffOn_infty.mp Ls n).comp ih maps).inv fun l hl => (Hc _ (maps hl)).1.ne'
  have cov : ∀ l ∈ (univ : Set ℝ), l ∈ Iio l1 ∨ l ∈ Ioi l0 := fun l _ => by
    rcases lt_or_le l l1 with h | h
    · exact Or.inl h
    · exact Or.inr (l01.trans_le h)
  have Rs : ContDiff ℝ (⊤ : ℕ∞) Rr := contDiffOn_univ.mp (cdo_cover isOpen_Iio isOpen_Ioi cov
    ((rs.comp φs maps).congr fun l hl => (eA l hl).1)
    ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).contDiffOn.congr fun l hl => (eB l (le_of_lt hl)).1))
  have Wws : ContDiff ℝ (⊤ : ℕ∞) Ww := contDiffOn_univ.mp (cdo_cover isOpen_Iio isOpen_Ioi cov
    ((Ws.comp φs maps).congr fun l hl => (eA l hl).2)
    ((Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)).neg.contDiffOn.congr fun l hl => (eB l (le_of_lt hl)).2))
  -- 長さによる微分
  have dA : ∀ (u v : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) u (Iio (m + 3 / 2)) → (∀ l < l1, v l = u (φ l)) →
      ∀ l < l1, deriv v l = dl L u (φ l) := by
    intro u v hu hv l hl
    have ev : v =ᶠ[𝓝 l] fun l => u (φ l) := (gt_mem_nhds hl).mono hv
    have du : HasDerivAt u (deriv u (φ l)) (φ l) :=
      ((hu.differentiableOn (by simp)).differentiableAt (isOpen_Iio.mem_nhds (maps hl))).hasDerivAt
    have dc : HasDerivAt (fun l => u (φ l)) (deriv u (φ l) * (lam (φ l))⁻¹) l := du.comp l (φd l)
    rw [ev.deriv_eq, dc.deriv, lame _ (φb l hl).le]
    rfl
  have dls : ContDiffOn ℝ (⊤ : ℕ∞) (dl L r) (Iio (m + 3 / 2)) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp rs).2.div Ls fun s hs => (Hc s hs).1.ne'
  have R1 := dA r Rr rs fun l hl => (eA l hl).1
  have R2 := dA (dl L r) (deriv Rr) dls R1
  have W1 := dA W Ww Ws fun l hl => (eA l hl).2
  have cl : |c| ≤ (3 * |C| + 1) * e := by
    have t0 := capm.1
    have t1 := capm.2.1
    have b := (Hb (1 + m) ⟨by linarith, by linarith⟩).2.2.1
    rw [capm.2.2.2.2, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos]))] at b
    have k := Real.mul_le_sin t0.le t1.le
    have k2 : 1 / 2 * θ (1 + m) ≤ 2 / Real.pi * θ (1 + m) := by
      refine mul_le_mul_of_nonneg_right ?_ t0.le
      rw [div_le_div_iff two_pos Real.pi_pos]; linarith [Real.pi_le_four]
    have k3 : C * e ≤ |C| * e := mul_le_mul_of_nonneg_right CC e0.le
    simp only [c]
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨Rr, Ww, c, l0, Rs, Wws, ⟨l00.le, l0le.trans (mul_le_mul_of_nonneg_right (by linarith) e0.le)⟩, cl,
    ⟨by simp only [c]; linarith [capm.1], by simp only [c]; linarith [capm.2.1]⟩, fun l hl => ?_, eB, fun l hl => ?_, fun l hl => ?_⟩
  · have h : φ l ≤ 0 := by rw [← φ0]; exact φm.monotone hl
    obtain ⟨a, a'⟩ := eA l (by linarith)
    rw [a, a']; exact (Hn _ h).2
  · have h1 : l < l1 := hl.2.trans_lt l01
    have h2 : φ l ∈ Ico 0 (m + 3 / 2) := ⟨by rw [← φ0]; exact φm.monotone hl.1, maps h1⟩
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := Hb _ h2
    rw [R2 l h1, R1 l h1, W1 l h1, (eA l h1).1, (eA l h1).2]
    have g : C ≤ 3 * |C| + 1 := by linarith
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right g (sq_nonneg e)), a2.trans (mul_le_mul_of_nonneg_right g e0.le),
      a3.trans (mul_le_mul_of_nonneg_right g e0.le), a4.trans g, a5.trans g⟩
  · rcases lt_or_le l l1 with h1 | h1
    · obtain ⟨-, p, q⟩ := Hc _ (maps h1)
      have r0 : 0 < r (φ l) := by linarith
      rw [R2 l h1, R1 l h1, W1 l h1, (eA l h1).1, (eA l h1).2]
      exact ⟨r0, ham_of_constr q r0⟩
    · have h : l0 < l := l01.trans_le h1
      have nR : Rr =ᶠ[𝓝 l] fun l => Real.cos (l - c) := (lt_mem_nhds h).mono fun y hy => (eB y (le_of_lt hy)).1
      have nW : Ww =ᶠ[𝓝 l] fun l => -Real.sin (l - c) := (lt_mem_nhds h).mono fun y hy => (eB y (le_of_lt hy)).2
      have dR : deriv Rr =ᶠ[𝓝 l] fun l => -Real.sin (l - c) :=
        nR.eventuallyEq_nhds.mono fun y hy => by rw [hy.deriv_eq, (cos_shift c y).deriv]
      have x0 : 0 < l - c := by have := capm.1; simp only [c]; linarith
      have p : 0 < Real.cos (l - c) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [dR.deriv_eq, dR.self_of_nhds, nW.deriv_eq, nR.self_of_nhds, nW.self_of_nhds, (sin_shift c l).deriv]
      exact ⟨p, ham_cap p⟩

end CFT.SmoothJunction
