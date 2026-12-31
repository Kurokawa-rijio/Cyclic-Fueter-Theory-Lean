/-
  滑らかなダンベル:角のあるダンベルは、拘束を厳密にみたす C^∞ のダンベルの極限

  首の半径 1、時間対称、電場なし、G = 1。ρ は切り口に沿った長さで、0 < ρ < π + L(両端が極)。
  角のあるダンベル rD、WD(TwistDumbbellExample の定義。r は C¹、W は連続で、r'' と W' がつなぎ目で跳ぶ):
    左の帽子 ρ ≤ π/2:r = sin ρ、W = cos ρ。首 π/2 ≤ ρ ≤ π/2 + L:r = 1、W = 0。
    右の帽子 π/2 + L ≤ ρ:r = sin(ρ − L)、W = cos(ρ − L)

  定理 exists_smooth_dumbbell:どの L > 0 にも、δ によらない C と 0 < δ₀ ≤ 1 があり、0 < δ < δ₀ のどの δ にも、
  全直線で C^∞ の r、W があって
    * 0 < ρ < π + L で r > 0、切り口の拘束 e2HamC(K = 2ℓ² = 2)を厳密にみたす
    * 二つのつなぎ目 π/2、π/2 + L から δ 以上離れた所では、角のあるダンベルと厳密に一致する
      (δ < 1 < π/2 なので、極の近くでは厳密に帽子)
    * 全体で |r − rD| ≤ Cδ²、|r' − WD| ≤ Cδ、|W − WD| ≤ Cδ、|r''| ≤ C、|W'| ≤ C
    * 折り返し ρ ↦ π + L − ρ で、r は変わらず、W は符号を変える

  断り:
    * r'' は rD'' に一様収束しない(rD は C² でない。CFT.DumbbellClock.not_c2)。r'' は有界なだけ
    * つなぎ目の全体で W = r' とはなっていない。W = r' のまま滑らかにつなげないことは、ここでは示していない
    * 首の半径 1、L > 0 の場合だけ。切り口の拘束だけ。時間発展と、3 次元の多様体・SU(2) の接続としての書き直しはここでは述べていない
      (四元数 q と θ = q̄ dq からの枠・接続・拘束は SliceFromQuaternions)
-/
import CFT.Junction.SmoothJunctionProfile
import CFT.Quantum.TwistDumbbellExample

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory CFT.TwistDirac.Dumbbell

/-! ### 角のある断面(首の端を x = 0 とする) -/

/-- 角のある断面の r -/
noncomputable def r0c (x : ℝ) : ℝ := if x ≤ 0 then 1 else Real.cos x

/-- 角のある断面の W -/
noncomputable def w0c (x : ℝ) : ℝ := if x ≤ 0 then 0 else -Real.sin x

theorem r0c_near {x η : ℝ} (h : |x| ≤ η) : |1 - r0c x| ≤ η ^ 2 / 2 := by
  have e : x ^ 2 ≤ η ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  unfold r0c
  split_ifs with k
  · rw [sub_self, abs_zero]; positivity
  · have a := Real.one_sub_sq_div_two_le_cos (x := x)
    have b := Real.cos_le_one x
    rw [abs_of_nonneg (by linarith)]; linarith

theorem w0c_near {x η : ℝ} (h : |x| ≤ η) : |w0c x| ≤ η := by
  unfold w0c
  split_ifs with k
  · rw [abs_zero]; exact (abs_nonneg x).trans h
  · rw [abs_neg]; exact Real.abs_sin_le_abs.trans h

/-- 断面と、角のある断面の差 -/
theorem profile_close {C e : ℝ} {R W : ℝ → ℝ} {c l0 : ℝ} (P : IsProfile C e R W c l0) (hC : 0 ≤ C) (he : 0 < e) (l : ℝ) :
    ((2 * C + 1) * e ≤ |l - c| → R l = r0c (l - c) ∧ W l = w0c (l - c)) ∧
    |R l - r0c (l - c)| ≤ (C + 2 * C ^ 2) * e ^ 2 ∧ |deriv R l - w0c (l - c)| ≤ 3 * C * e ∧
    |W l - w0c (l - c)| ≤ 3 * C * e ∧ |deriv (deriv R) l| ≤ C + 1 ∧ |deriv W l| ≤ C + 1 := by
  obtain ⟨-, -, ⟨l00, l01⟩, hc, ⟨x0, x1⟩, hn, hcap, hb, -⟩ := P
  have Ce : 0 ≤ C * e := mul_nonneg hC he.le
  have Ce2 : 0 ≤ C * e ^ 2 := mul_nonneg hC (sq_nonneg e)
  have hc' := abs_le.mp hc
  rcases lt_or_le l 0 with h | h
  · -- 首
    obtain ⟨a, b⟩ := hn l h.le
    have nR : R =ᶠ[𝓝 l] fun _ => (1 : ℝ) := (gt_mem_nhds h).mono fun y hy => (hn y (le_of_lt hy)).1
    have nW : W =ᶠ[𝓝 l] fun _ => (0 : ℝ) := (gt_mem_nhds h).mono fun y hy => (hn y (le_of_lt hy)).2
    have dR : deriv R =ᶠ[𝓝 l] fun _ => (0 : ℝ) := nR.eventuallyEq_nhds.mono fun y hy => by rw [hy.deriv_eq, deriv_const]
    rw [a, b, dR.self_of_nhds, dR.deriv_eq, nW.deriv_eq, deriv_const, abs_zero, zero_sub, abs_neg]
    by_cases k : l - c ≤ 0
    · have e1 : r0c (l - c) = 1 := by unfold r0c; rw [if_pos k]
      have e2 : w0c (l - c) = 0 := by unfold w0c; rw [if_pos k]
      rw [e1, e2, sub_self, abs_zero]
      exact ⟨fun _ => ⟨rfl, rfl⟩, by positivity, by positivity, by positivity, by linarith, by linarith⟩
    · have k' := not_le.mp k
      have n : |l - c| ≤ C * e := by rw [abs_of_pos k']; linarith
      refine ⟨fun g => ?_, ?_, ?_, ?_, by linarith, by linarith⟩
      · exfalso; nlinarith
      · refine (r0c_near n).trans ?_
        nlinarith [sq_nonneg (C * e)]
      · refine (w0c_near n).trans ?_; linarith
      · refine (w0c_near n).trans ?_; linarith
  rcases le_or_lt l l0 with h' | h'
  · -- つなぎ目
    obtain ⟨a1, a2, a3, a4, a5⟩ := hb l ⟨h, h'⟩
    have n : |l - c| ≤ 2 * (C * e) := by rw [abs_le]; constructor <;> linarith
    have m1 := r0c_near n
    have m2 := w0c_near n
    refine ⟨fun g => ?_, ?_, ?_, ?_, by linarith, by linarith⟩
    · exfalso; nlinarith
    · calc |R l - r0c (l - c)| = |(R l - 1) + (1 - r0c (l - c))| := by ring_nf
        _ ≤ |R l - 1| + |1 - r0c (l - c)| := abs_add _ _
        _ ≤ C * e ^ 2 + (2 * (C * e)) ^ 2 / 2 := add_le_add a1 m1
        _ = (C + 2 * C ^ 2) * e ^ 2 := by ring
    · exact (abs_sub _ _).trans (by linarith)
    · exact (abs_sub _ _).trans (by linarith)
  · -- 帽子
    have p : 0 < l - c := by linarith
    have e1 : r0c (l - c) = Real.cos (l - c) := by unfold r0c; rw [if_neg (not_le.mpr p)]
    have e2 : w0c (l - c) = -Real.sin (l - c) := by unfold w0c; rw [if_neg (not_le.mpr p)]
    obtain ⟨a, b⟩ := hcap l h'.le
    have nR : R =ᶠ[𝓝 l] fun l => Real.cos (l - c) := (lt_mem_nhds h').mono fun y hy => (hcap y (le_of_lt hy)).1
    have nW : W =ᶠ[𝓝 l] fun l => -Real.sin (l - c) := (lt_mem_nhds h').mono fun y hy => (hcap y (le_of_lt hy)).2
    have dR : deriv R =ᶠ[𝓝 l] fun l => -Real.sin (l - c) :=
      nR.eventuallyEq_nhds.mono fun y hy => by rw [hy.deriv_eq, (cos_shift c y).deriv]
    rw [a, b, e1, e2, dR.self_of_nhds, dR.deriv_eq, nW.deriv_eq, (sin_shift c l).deriv, sub_self, sub_self, abs_zero, abs_neg]
    have q := Real.abs_cos_le_one (l - c)
    exact ⟨fun _ => ⟨rfl, rfl⟩, by positivity, by positivity, by positivity, by linarith, by linarith⟩

/-! ### 角のあるダンベルとの関係 -/

variable {L : ℝ}

theorem rD_right (hL : 0 < L) {ρ : ℝ} (h : (Real.pi + L) / 2 ≤ ρ) : rD L ρ = r0c (ρ - L - Real.pi / 2) := by
  unfold rD gl r0c
  rw [if_neg (by linarith)]
  by_cases k : ρ ≤ Real.pi / 2 + L
  · rw [if_pos k, if_pos (by linarith)]
  · rw [if_neg k, if_neg (by linarith), Real.cos_sub_pi_div_two]

theorem WD_right (hL : 0 < L) {ρ : ℝ} (h : (Real.pi + L) / 2 ≤ ρ) : WD L ρ = w0c (ρ - L - Real.pi / 2) := by
  unfold WD gl w0c
  rw [if_neg (by linarith)]
  by_cases k : ρ ≤ Real.pi / 2 + L
  · rw [if_pos k, if_pos (by linarith)]
  · rw [if_neg k, if_neg (by linarith), Real.sin_sub_pi_div_two, neg_neg]

theorem D1 {ρ : ℝ} (h : ρ ≤ Real.pi / 2) : rD L ρ = Real.sin ρ ∧ WD L ρ = Real.cos ρ := by
  unfold rD WD gl; exact ⟨if_pos h, if_pos h⟩

theorem D2 {ρ : ℝ} (h : Real.pi / 2 < ρ) (h' : ρ ≤ Real.pi / 2 + L) : rD L ρ = 1 ∧ WD L ρ = 0 := by
  unfold rD WD gl; exact ⟨(if_neg (not_le.mpr h)).trans (if_pos h'), (if_neg (not_le.mpr h)).trans (if_pos h')⟩

theorem D3 {ρ : ℝ} (h : Real.pi / 2 < ρ) (h' : Real.pi / 2 + L < ρ) :
    rD L ρ = Real.sin (ρ - L) ∧ WD L ρ = Real.cos (ρ - L) := by
  unfold rD WD gl
  exact ⟨(if_neg (not_le.mpr h)).trans (if_neg (not_le.mpr h')), (if_neg (not_le.mpr h)).trans (if_neg (not_le.mpr h'))⟩

/-- rD は折り返しで変わらず、WD は符号を変える -/
theorem D_symm (hL : 0 < L) (ρ : ℝ) : rD L (Real.pi + L - ρ) = rD L ρ ∧ WD L (Real.pi + L - ρ) = -WD L ρ := by
  have key : ∀ ρ, (Real.pi + L) / 2 ≤ ρ → rD L (Real.pi + L - ρ) = rD L ρ ∧ WD L (Real.pi + L - ρ) = -WD L ρ := by
    intro ρ h
    have h0 : Real.pi / 2 < ρ := by linarith
    rcases lt_trichotomy ρ (Real.pi / 2 + L) with k | k | k
    · obtain ⟨a, b⟩ := D2 (L := L) h0 k.le
      obtain ⟨a', b'⟩ := D2 (L := L) (ρ := Real.pi + L - ρ) (by linarith) (by linarith)
      rw [a, b, a', b', neg_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨a, b⟩ := D2 (L := L) h0 k.le
      have y : Real.pi + L - ρ = Real.pi / 2 := by rw [k]; ring
      obtain ⟨a', b'⟩ := D1 (L := L) (ρ := Real.pi + L - ρ) y.le
      rw [a, b, a', b', y, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨a, b⟩ := D3 (L := L) h0 k
      obtain ⟨a', b'⟩ := D1 (L := L) (ρ := Real.pi + L - ρ) (by linarith)
      rw [a, b, a', b', show Real.pi + L - ρ = Real.pi - (ρ - L) by ring]
      exact ⟨Real.sin_pi_sub _, Real.cos_pi_sub _⟩
  rcases le_total ((Real.pi + L) / 2) ρ with h | h
  · exact key ρ h
  · obtain ⟨a, b⟩ := key (Real.pi + L - ρ) (by linarith)
    rw [show Real.pi + L - (Real.pi + L - ρ) = ρ by ring] at a b
    exact ⟨a.symm, by rw [b, neg_neg]⟩

/-- 滑らかなダンベルの性質を、点 ρ で述べたもの -/
def Good (L C δ : ℝ) (r W : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (ρ ∈ Ioo 0 (Real.pi + L) → 0 < r ρ ∧ CFT.E2.e2HamC 2 (r ρ) (deriv r ρ) (deriv (deriv r) ρ) (W ρ) (deriv W ρ)) ∧
  (δ ≤ |ρ - Real.pi / 2| → δ ≤ |ρ - (Real.pi / 2 + L)| → r ρ = rD L ρ ∧ W ρ = WD L ρ) ∧
  |r ρ - rD L ρ| ≤ C * δ ^ 2 ∧ |deriv r ρ - WD L ρ| ≤ C * δ ∧ |W ρ - WD L ρ| ≤ C * δ ∧
  |deriv (deriv r) ρ| ≤ C ∧ |deriv W ρ| ≤ C

/-- 【J2・J3】角のあるダンベルは、拘束を厳密にみたす C^∞ のダンベルの極限 -/
theorem exists_smooth_dumbbell (hL : 0 < L) : ∃ C δ0 : ℝ, 0 < C ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ δ, 0 < δ → δ < δ0 → ∃ r W : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧
    (∀ ρ ∈ Ioo 0 (Real.pi + L), 0 < r ρ ∧
      CFT.E2.e2HamC 2 (r ρ) (deriv r ρ) (deriv (deriv r) ρ) (W ρ) (deriv W ρ)) ∧
    (∀ ρ, δ ≤ |ρ - Real.pi / 2| → δ ≤ |ρ - (Real.pi / 2 + L)| → r ρ = rD L ρ ∧ W ρ = WD L ρ) ∧
    (∀ ρ, |r ρ - rD L ρ| ≤ C * δ ^ 2 ∧ |deriv r ρ - WD L ρ| ≤ C * δ ∧ |W ρ - WD L ρ| ≤ C * δ ∧
      |deriv (deriv r) ρ| ≤ C ∧ |deriv W ρ| ≤ C) ∧
    ∀ ρ, r (Real.pi + L - ρ) = r ρ ∧ W (Real.pi + L - ρ) = -W ρ := by
  obtain ⟨C, e1, C0, e1p, H⟩ := exists_profile
  have q0 : 0 < 2 * C + 1 := by linarith
  refine ⟨1 + 3 * C + 2 * C ^ 2, min (min ((2 * C + 1) * e1) (L / 2)) 1, by positivity,
    lt_min (lt_min (mul_pos q0 e1p) (by linarith)) one_pos, min_le_right _ _,
    fun δ δ0 hδ => ?_⟩
  replace hδ := hδ.trans_le (min_le_left _ _)
  let e := δ / (2 * C + 1)
  have ep : 0 < e := div_pos δ0 q0
  have eδ : (2 * C + 1) * e = δ := mul_div_cancel₀ δ q0.ne'
  have e1' : e < e1 := (div_lt_iff₀' q0).mpr (hδ.trans_le (min_le_left _ _))
  have eL : (2 * C + 1) * e < L / 2 := by rw [eδ]; exact hδ.trans_le (min_le_right _ _)
  have Ce : 0 ≤ C * e := mul_nonneg C0 ep.le
  have ele : e ≤ δ := by linarith
  have e2le : e ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ ep.le ele 2
  obtain ⟨R, W, c, l0, P⟩ := H e ep e1'
  have cl := abs_le.mp P.2.2.2.1
  have hn := P.2.2.2.2.2.1
  -- 右半分の長さの座標
  let σ : ℝ → ℝ := fun ρ => ρ - (L + Real.pi / 2 - c)
  have σd : ∀ ρ, HasDerivAt σ 1 ρ := fun ρ => (hasDerivAt_id' ρ).sub_const _
  let τ : ℝ → ℝ := fun ρ => σ (Real.pi + L - ρ)
  have τd : ∀ ρ, HasDerivAt τ (-1) ρ := fun ρ =>
    (((hasDerivAt_id' ρ).const_sub (Real.pi + L)).sub_const (L + Real.pi / 2 - c))
  let r : ℝ → ℝ := fun ρ => R (σ ρ) + R (τ ρ) - 1
  let w : ℝ → ℝ := fun ρ => W (σ ρ) - W (τ ρ)
  have σs : ContDiff ℝ (⊤ : ℕ∞) σ := contDiff_id.sub contDiff_const
  have τs : ContDiff ℝ (⊤ : ℕ∞) τ := σs.comp (contDiff_const.sub contDiff_id)
  have rs : ContDiff ℝ (⊤ : ℕ∞) r := ((P.1.comp σs).add (P.1.comp τs)).sub contDiff_const
  have ws : ContDiff ℝ (⊤ : ℕ∞) w := (P.2.1.comp σs).sub (P.2.1.comp τs)
  have sym : ∀ ρ, r (Real.pi + L - ρ) = r ρ ∧ w (Real.pi + L - ρ) = -w ρ := by
    intro ρ
    have h : τ (Real.pi + L - ρ) = σ ρ := by simp only [τ]; congr 1; ring
    have h' : σ (Real.pi + L - ρ) = τ ρ := rfl
    simp only [r, w, h, h']
    constructor <;> ring
  -- 右半分
  have right : ∀ ρ, (Real.pi + L) / 2 ≤ ρ → Good L (1 + 3 * C + 2 * C ^ 2) δ r w ρ := by
    intro ρ hρ
    have τ0 : ∀ y, ρ - L / 8 < y → τ y < 0 := fun y hy => by simp only [τ, σ]; nlinarith
    have hy0 : ρ - L / 8 < ρ := by linarith
    have rr : ∀ y, ρ - L / 8 < y → r y = R (σ y) := fun y hy => by
      simp only [r]; rw [(hn _ (τ0 y hy).le).1]; ring
    have wr : ∀ y, ρ - L / 8 < y → w y = W (σ y) := fun y hy => by
      simp only [w]; rw [(hn _ (τ0 y hy).le).2, sub_zero]
    have dcomp : ∀ (u : ℝ → ℝ) (v : ℝ → ℝ), Differentiable ℝ u → (∀ y, ρ - L / 8 < y → v y = u (σ y)) →
        ∀ y, ρ - L / 8 < y → deriv v y = deriv u (σ y) := by
      intro u v hu hv y hy
      have ev : v =ᶠ[𝓝 y] fun y => u (σ y) := (lt_mem_nhds hy).mono hv
      have d : HasDerivAt (fun y => u (σ y)) (deriv u (σ y) * 1) y := (hu (σ y)).hasDerivAt.comp y (σd y)
      rw [ev.deriv_eq, d.deriv, mul_one]
    have r1 := dcomp R r (P.1.differentiable (by simp)) rr
    have r2 := dcomp (deriv R) (deriv r) ((contDiff_infty_iff_deriv.mp P.1).2.differentiable (by simp)) r1
    have w1 := dcomp W w (P.2.1.differentiable (by simp)) wr
    have x : σ ρ - c = ρ - L - Real.pi / 2 := by simp only [σ]; ring
    obtain ⟨k0, k1, k2, k3, k4, k5⟩ := profile_close P C0 ep (σ ρ)
    rw [x] at k0 k1 k2 k3
    unfold Good
    rw [rr ρ hy0, wr ρ hy0, r1 ρ hy0, r2 ρ hy0, w1 ρ hy0, rD_right hL hρ, WD_right hL hρ]
    have b1 : 3 * C * e ≤ (1 + 3 * C + 2 * C ^ 2) * δ :=
      mul_le_mul (by nlinarith [sq_nonneg C]) ele ep.le (by positivity)
    refine ⟨fun h => P.2.2.2.2.2.2.2.2 (σ ρ) (by simp only [σ]; linarith [h.2]), fun _ h => k0 ?_, k1.trans ?_,
      k2.trans b1, k3.trans b1, k4.trans ?_, k5.trans ?_⟩
    · rw [eδ, show ρ - L - Real.pi / 2 = ρ - (Real.pi / 2 + L) by ring]; exact h
    · exact mul_le_mul (by linarith) e2le (sq_nonneg e) (by positivity)
    · nlinarith [sq_nonneg C]
    · nlinarith [sq_nonneg C]
  -- 左半分は折り返し
  have all : ∀ ρ, Good L (1 + 3 * C + 2 * C ^ 2) δ r w ρ := by
    intro ρ
    rcases le_total ((Real.pi + L) / 2) ρ with h | h
    · exact right ρ h
    have g := right (Real.pi + L - ρ) (by linarith)
    have sd : ∀ y, HasDerivAt (fun y => Real.pi + L - y) (-1) y := fun y => (hasDerivAt_id' y).const_sub _
    have refl : ∀ (u v : ℝ → ℝ), Differentiable ℝ u → (∀ y, v y = u (Real.pi + L - y)) →
        ∀ y, deriv v y = -deriv u (Real.pi + L - y) := by
      intro u v hu hv y
      have d : HasDerivAt (fun y => u (Real.pi + L - y)) (deriv u (Real.pi + L - y) * -1) y :=
        (hu (Real.pi + L - y)).hasDerivAt.comp y (sd y)
      rw [show v = fun y => u (Real.pi + L - y) from funext hv, d.deriv, mul_neg_one]
    have r1 : ∀ y, deriv r (Real.pi + L - y) = -deriv r y := fun y => by
      rw [refl r r (rs.differentiable (by simp)) (fun y => (sym y).1.symm) y, neg_neg]
    have r2 : deriv (deriv r) (Real.pi + L - ρ) = deriv (deriv r) ρ := by
      have k := refl (deriv r) (fun y => -deriv r y) ((contDiff_infty_iff_deriv.mp rs).2.differentiable (by simp))
        (fun y => (r1 y).symm) ρ
      rw [deriv.neg] at k
      linarith
    have w1 : deriv w (Real.pi + L - ρ) = deriv w ρ := by
      have k := refl w (fun y => -w y) (ws.differentiable (by simp)) (fun y => (sym y).2.symm) ρ
      rw [deriv.neg] at k
      linarith
    obtain ⟨s1, s2⟩ := D_symm hL ρ
    unfold Good at g ⊢
    rw [(sym ρ).1, (sym ρ).2, r1 ρ, r2, w1, s1, s2] at g
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := g
    refine ⟨fun h => ?_, fun h h' => ?_, g2, ?_, ?_, g5, g6⟩
    · obtain ⟨a, b⟩ := g0 ⟨by linarith [h.2], by linarith [h.1]⟩
      refine ⟨a, ?_⟩
      unfold CFT.E2.e2HamC at b ⊢
      rwa [neg_sq, neg_sq] at b
    · obtain ⟨a, b⟩ := g1
        (by rw [show Real.pi + L - ρ - Real.pi / 2 = -(ρ - (Real.pi / 2 + L)) by ring, abs_neg]; exact h')
        (by rw [show Real.pi + L - ρ - (Real.pi / 2 + L) = -(ρ - Real.pi / 2) by ring, abs_neg]; exact h)
      exact ⟨a, neg_injective b⟩
    · rwa [neg_sub_neg, abs_sub_comm] at g3
    · rwa [neg_sub_neg, abs_sub_comm] at g4
  exact ⟨r, w, rs, ws, fun ρ h => (all ρ).1 h, fun ρ => (all ρ).2.1, fun ρ => (all ρ).2.2, sym⟩

end CFT.SmoothJunction
