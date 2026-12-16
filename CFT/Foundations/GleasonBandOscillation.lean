/-
  3次元実枠関数の連続性における赤道帯の振動。

  f を非負な枠関数（重み W）、北極での値 f(北極) ≤ η とし、
  g(x) = f(x) + f(ux)（u は北極のまわりの π/2 回転）と置く。
  g は重み 2W の枠関数で、赤道上では定数 W − f(北極) になる。

  EW 大円 C(r) は r と方位方向を含む大円であり、r はその最高緯度点
  である。s ∈ C(r) なら g(r) ≤ g(s) + 2η が成り立つ（1段評価）。
  したがって EW の段は緯度を下げる方向にしか進めず、極でない点から
  北極へは到達できない。

  ここでは、北半球にあって極でない近似最小点 z（g(z) ≤ 3η）が
  与えられたという仮定の下で、赤道帯の振動が 23η 以下であることを
  証明する。帯の幅は z の緯度に依存して小さく取る。帯の点 x に対し
  子午方向 m(x) は北極近傍にあり、m(x) から z へは、平面への
  中心射影（gnomonic 射影）の座標で、45°回転ステップを高々7回と
  線と円の交点による2段で到達できる。各段で誤差は 2η 増える。
  恒等式 g(x) = W + f(北極) − g(m(x)) から帯での下界が出て、
  上界 g(x) ≤ W − f(北極) + 2η と合わせて振動が抑えられる。

  近似最小点 z の存在そのもの（とくに極に孤立した最小点の場合の
  排除）はここでは証明しない。それが残る核心である。
-/
import CFT.Foundations.GleasonGeometricExistence

namespace CFT.GleasonBand

open CFT.GleasonFrame CFT.GleasonGeom

/-- 極回転による和 g(x) = f(x) + f(ux)。 -/
def gfun (f : Vec → ℝ) (u : Vec) : ℝ := f u + f (polarRot u)

/-- EW 大円の条件：s が C(r) 上にあることの代数的な形。
    子午方向との直交と同値である。 -/
def EWCond (r s : Vec) : Prop :=
  rhoSq r * s 2 = r 2 * (r 0 * s 0 + r 1 * s 1)

/-- 北極の値は重み以下である。 -/
theorem f_north_le_weight {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) :
    f north ≤ W := by
  have h := hf north ![1, 0, 0] ![0, 1, 0] north_unit
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, Fin.sum_univ_three])
  have h1 := hnn ![1, 0, 0]
  have h2 := hnn ![0, 1, 0]
  linarith

/-- 南極での値は北極での値に等しい。 -/
theorem f_neg_north {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W) :
    f (-north) = f north := by
  have h1 := hf north ![1, 0, 0] ![0, 1, 0] north_unit
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, Fin.sum_univ_three])
  have h2 := hf (-north) ![1, 0, 0] ![0, 1, 0]
    (by simp [CFT.GleasonFrame.IsUnit, dot, north, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, Fin.sum_univ_three])
  linarith

theorem gfun_nonneg {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) (u : Vec) :
    0 ≤ gfun f u :=
  add_nonneg (hnn u) (hnn _)

theorem gfun_north (f : Vec → ℝ) : gfun f north = 2 * f north := by
  unfold gfun
  rw [polarRot_north]
  ring

/-- g は赤道上で定数 W − f(北極)。 -/
theorem gfun_equator {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (hq2 : q 2 = 0) :
    gfun f q = W - f north :=
  polar_sum_equator hf hq hq2

/-- EW 条件は子午方向との直交と同値である。 -/
theorem ewCond_iff_orth_meridian {r s : Vec} (h : 0 < rhoSq r) :
    EWCond r s ↔ Orth s (meridianAux r) := by
  set ρ := Real.sqrt (rhoSq r) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr h
  have hρ2 : ρ ^ 2 = rhoSq r := Real.sq_sqrt (le_of_lt h)
  have hm0 : meridianAux r 0 = -(r 2 * r 0) / ρ := by
    simp [meridianAux, cross, azimuth]
    ring
  have hm1 : meridianAux r 1 = -(r 2 * r 1) / ρ := by
    simp [meridianAux, cross, azimuth]
    ring
  have hm2 : meridianAux r 2 = ρ := meridianAux_two h
  have hdot : dot s (meridianAux r)
      = (rhoSq r * s 2 - r 2 * (r 0 * s 0 + r 1 * s 1)) / ρ := by
    rw [eq_div_iff (ne_of_gt hρ)]
    unfold dot
    simp [Fin.sum_univ_three, hm0, hm1, hm2]
    field_simp
    have hmul : s 2 * ρ ^ 2 = s 2 * rhoSq r := by rw [hρ2]
    nlinarith [hmul]
  unfold EWCond Orth
  rw [hdot]
  constructor
  · intro heq
    rw [heq]
    simp
  · intro heq
    have : rhoSq r * s 2 - r 2 * (r 0 * s 0 + r 1 * s 1) = 0 := by
      exact (div_eq_zero_iff.mp heq).resolve_right (ne_of_gt hρ)
    linarith

/-- 極でない点から EW の段で北極には到達できない。
    EW の段は緯度を下げる方向にしか進めないことの代数的な形。 -/
theorem ewCond_north_iff {r : Vec} :
    EWCond r north ↔ rhoSq r = 0 := by
  unfold EWCond north rhoSq
  simp

/-- g の上界：任意の単位点で g(t) ≤ W + f(北極)。 -/
theorem gfun_le {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    (hnn : ∀ u, 0 ≤ f u) {t : Vec} (ht : CFT.GleasonFrame.IsUnit t) :
    gfun f t ≤ W + f north := by
  by_cases hρ : 0 < rhoSq t
  · have hg := polar_sum_frame hf
    have hpair := pair_sum_le hg (polar_sum_nonneg hnn) ht
      (azimuth_unit hρ) (meridianAux_unit ht hρ)
      (orth_q_azimuth hρ) (orth_q_meridianAux t)
      (by
        have h := orth_meridianAux_azimuth t
        unfold Orth at h ⊢
        rw [dot_comm]
        exact h)
    have haz : gfun f (azimuth t) = W - f north :=
      gfun_equator hf (azimuth_unit hρ) (azimuth_equator t)
    unfold gfun at hpair haz ⊢
    linarith
  · have hρ0 : rhoSq t = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg t)
    obtain ⟨ht0, ht1, ht2⟩ := unit_of_rhoSq_eq_zero ht hρ0
    have hpol : polarRot t = t := by
      funext i
      fin_cases i <;> simp [polarRot, ht0, ht1]
    have hft : f t = f north := by
      rcases ht2 with h2 | h2
      · have : t = north := by
          funext i
          fin_cases i <;> simp [north, ht0, ht1, h2]
        rw [this]
      · have : t = -north := by
          funext i
          fin_cases i <;> simp [north, ht0, ht1, h2]
        rw [this, f_neg_north hf]
    have hle := f_north_le_weight hf hnn
    unfold gfun
    rw [hpol, hft]
    linarith

/-- EW 大円に沿う1段評価：s ∈ C(r) なら g(r) ≤ g(s) + 2η。
    ただし η は f(北極) の上界。 -/
theorem ew_step_gfun {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) {r s : Vec}
    (hr : CFT.GleasonFrame.IsUnit r) (hs : CFT.GleasonFrame.IsUnit s) (hρ : 0 < rhoSq r)
    (hcond : EWCond r s) :
    gfun f r ≤ gfun f s + 2 * η := by
  set n := meridianAux r with hndef
  set q := cross r n with hqdef
  set t := cross s n with htdef
  have hn : CFT.GleasonFrame.IsUnit n := meridianAux_unit hr hρ
  have hrn : Orth r n := orth_q_meridianAux r
  have hsn : Orth s n := (ewCond_iff_orth_meridian hρ).mp hcond
  have hq : CFT.GleasonFrame.IsUnit q := cross_unit_of_orth_unit hr hn hrn
  have ht : CFT.GleasonFrame.IsUnit t := cross_unit_of_orth_unit hs hn hsn
  have hrq : Orth r q := cross_orth_left r n
  have hqn : Orth q n := by
    have h := cross_orth_right r n
    unfold Orth at h ⊢
    rw [dot_comm]
    exact h
  have hst : Orth s t := cross_orth_left s n
  have htn : Orth t n := by
    have h := cross_orth_right s n
    unfold Orth at h ⊢
    rw [dot_comm]
    exact h
  have hq2 : q 2 = 0 := by
    set ρ := Real.sqrt (rhoSq r) with hρdef
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρ
    have hn0 : n 0 = -(r 2 * r 0) / ρ := by
      simp [hndef, meridianAux, cross, azimuth]
      ring
    have hn1 : n 1 = -(r 2 * r 1) / ρ := by
      simp [hndef, meridianAux, cross, azimuth]
      ring
    simp [hqdef, cross, hn0, hn1]
    field_simp
    ring
  have hg := polar_sum_frame hf
  have hpair := pair_sum_eq_shared_third hg hr hq hs ht hn
    hrq hrn hqn hst hsn htn
  have hgq : gfun f q = W - f north := gfun_equator hf hq hq2
  have hgt : gfun f t ≤ W + f north := gfun_le hf hnn ht
  unfold gfun at hpair hgq hgt ⊢
  linarith

/-! ### 平面への中心射影の座標 -/

/-- 平面の点。 -/
abbrev Plane := ℝ × ℝ

/-- 平面の内積。 -/
def dot2 (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2

/-- 平面のノルムの二乗。 -/
def normSq2 (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem normSq2_nonneg (v : Plane) : 0 ≤ normSq2 v := by
  unfold normSq2
  positivity

theorem normSq2_pos_of_ne {v : Plane} (hv : v ≠ 0) : 0 < normSq2 v := by
  unfold normSq2
  rcases eq_or_ne v.1 0 with h1 | h1
  · have h2 : v.2 ≠ 0 := by
      intro h2
      apply hv
      ext <;> simp [h1, h2]
    positivity
  · have : 0 < v.1 ^ 2 := by positivity
    nlinarith [sq_nonneg v.2]

/-- Lagrange 恒等式の平面版。 -/
theorem lagrange2 (v w : Plane) :
    normSq2 v * normSq2 w - (dot2 v w) ^ 2
      = (v.1 * w.2 - v.2 * w.1) ^ 2 := by
  unfold normSq2 dot2
  ring

/-- 45°回転して √2 倍するステップ。中心射影の座標では
    EW 大円上の点への移動に対応する。 -/
def rotStep (v : Plane) : Plane := (v.1 - v.2, v.1 + v.2)

theorem rotStep_normSq (v : Plane) :
    normSq2 (rotStep v) = 2 * normSq2 v := by
  unfold rotStep normSq2
  simp
  ring

theorem dot2_rotStep_self (v : Plane) :
    dot2 v (rotStep v) = normSq2 v := by
  unfold rotStep dot2 normSq2
  simp
  ring

/-- 回転ステップの反復。 -/
def rotIter : ℕ → Plane → Plane
  | 0, v => v
  | k + 1, v => rotStep (rotIter k v)

theorem rotIter_normSq (k : ℕ) (v : Plane) :
    normSq2 (rotIter k v) = 2 ^ k * normSq2 v := by
  induction k with
  | zero => simp [rotIter]
  | succ k ih =>
    simp only [rotIter]
    rw [rotStep_normSq, ih]
    ring

theorem rotIter_add (m n : ℕ) (v : Plane) :
    rotIter (m + n) v = rotIter m (rotIter n v) := by
  induction m with
  | zero => simp [rotIter]
  | succ m ih =>
    have : m + 1 + n = (m + n) + 1 := by ring
    rw [this]
    simp only [rotIter]
    rw [ih]

theorem rotIter_four (v : Plane) :
    rotIter 4 v = (-4 * v.1, -4 * v.2) := by
  ext <;> simp [rotIter, rotStep] <;> ring

theorem rotIter_add_four (k : ℕ) (v : Plane) :
    rotIter (k + 4) v
      = (-4 * (rotIter k v).1, -4 * (rotIter k v).2) := by
  have h : k + 4 = 4 + k := by ring
  rw [h, rotIter_add, rotIter_four]

/-- 平面の点に対応する北半球の単位点（中心射影の逆写像）。 -/
noncomputable def pointOfPlane (v : Plane) : Vec :=
  fun i => ![v.1, v.2, 1] i / Real.sqrt (normSq2 v + 1)

theorem pointOfPlane_apply (v : Plane) :
    pointOfPlane v 0 = v.1 / Real.sqrt (normSq2 v + 1) ∧
    pointOfPlane v 1 = v.2 / Real.sqrt (normSq2 v + 1) ∧
    pointOfPlane v 2 = 1 / Real.sqrt (normSq2 v + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pointOfPlane]

theorem pointOfPlane_unit (v : Plane) : CFT.GleasonFrame.IsUnit (pointOfPlane v) := by
  set D := Real.sqrt (normSq2 v + 1) with hDdef
  have hD : 0 < D := by
    rw [hDdef]
    apply Real.sqrt_pos.mpr
    nlinarith [normSq2_nonneg v]
  have hD2 : D ^ 2 = normSq2 v + 1 :=
    Real.sq_sqrt (by nlinarith [normSq2_nonneg v])
  obtain ⟨h0, h1, h2⟩ := pointOfPlane_apply v
  unfold CFT.GleasonFrame.IsUnit dot
  simp [Fin.sum_univ_three, h0, h1, h2]
  field_simp
  unfold normSq2 at *
  nlinarith [hD2]

theorem pointOfPlane_two_pos (v : Plane) : 0 < pointOfPlane v 2 := by
  obtain ⟨-, -, h2⟩ := pointOfPlane_apply v
  rw [h2]
  apply div_pos one_pos
  apply Real.sqrt_pos.mpr
  nlinarith [normSq2_nonneg v]

theorem pointOfPlane_rhoSq (v : Plane) :
    rhoSq (pointOfPlane v) = normSq2 v / (normSq2 v + 1) := by
  set D := Real.sqrt (normSq2 v + 1) with hDdef
  have hD : 0 < D := by
    rw [hDdef]
    apply Real.sqrt_pos.mpr
    nlinarith [normSq2_nonneg v]
  have hD2 : D ^ 2 = normSq2 v + 1 :=
    Real.sq_sqrt (by nlinarith [normSq2_nonneg v])
  obtain ⟨h0, h1, -⟩ := pointOfPlane_apply v
  have hDne : D ≠ 0 := ne_of_gt hD
  unfold rhoSq
  rw [h0, h1]
  have hcalc : (v.1 / D) ^ 2 + (v.2 / D) ^ 2 = normSq2 v / D ^ 2 := by
    unfold normSq2
    field_simp
  rw [hcalc, hD2]

/-- 北半球の単位点は平面の点から復元できる。 -/
theorem pointOfPlane_of_unit {u : Vec} (hu : CFT.GleasonFrame.IsUnit u) (hu2 : 0 < u 2) :
    pointOfPlane (u 0 / u 2, u 1 / u 2) = u := by
  have hrho : rhoSq u + u 2 ^ 2 = 1 := unit_rhoSq_add hu
  have hnorm : normSq2 (u 0 / u 2, u 1 / u 2) + 1 = (1 / u 2) ^ 2 := by
    unfold normSq2 rhoSq at *
    simp
    field_simp
    nlinarith [hrho]
  have hD : Real.sqrt (normSq2 (u 0 / u 2, u 1 / u 2) + 1) = 1 / u 2 := by
    rw [hnorm]
    exact Real.sqrt_sq (by positivity)
  funext i
  fin_cases i <;> simp [pointOfPlane, hD] <;> field_simp

/-- 平面座標での EW 1段評価。 -/
theorem ew_step_plane {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) {V : Plane} {s : Vec}
    (hs : CFT.GleasonFrame.IsUnit s) (hs2 : 0 < s 2)
    (hdot : dot2 V (s 0 / s 2, s 1 / s 2) = normSq2 V) :
    gfun f (pointOfPlane V) ≤ gfun f s + 2 * η := by
  by_cases hV : V = 0
  · have hpoint : pointOfPlane V = north := by
      rw [hV]
      funext i
      fin_cases i <;> simp [pointOfPlane, normSq2, north]
    rw [hpoint, gfun_north]
    have := gfun_nonneg hnn s
    linarith
  · have hVpos : 0 < normSq2 V := normSq2_pos_of_ne hV
    have hrho : 0 < rhoSq (pointOfPlane V) := by
      rw [pointOfPlane_rhoSq]
      positivity
    apply ew_step_gfun hf hnn hη (pointOfPlane_unit V) hs hrho
    set D := Real.sqrt (normSq2 V + 1) with hDdef
    have hD : 0 < D := by
      rw [hDdef]
      apply Real.sqrt_pos.mpr
      nlinarith [normSq2_nonneg V]
    have hD2 : D ^ 2 = normSq2 V + 1 :=
      Real.sq_sqrt (by nlinarith [normSq2_nonneg V])
    obtain ⟨h0, h1, h2⟩ := pointOfPlane_apply V
    have hdot' : V.1 * s 0 + V.2 * s 1 = normSq2 V * s 2 := by
      unfold dot2 at hdot
      simp at hdot
      field_simp at hdot
      linarith [hdot]
    unfold EWCond
    rw [pointOfPlane_rhoSq, h0, h1, h2]
    field_simp
    nlinarith [hdot', hD2]

/-- 回転ステップを k 回繰り返す鎖に沿った評価。 -/
theorem chain_rotIter {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) (Q : Plane) :
    ∀ k : ℕ, gfun f (pointOfPlane Q)
      ≤ gfun f (pointOfPlane (rotIter k Q)) + 2 * k * η := by
  intro k
  induction k with
  | zero => simp [rotIter]
  | succ k ih =>
    have hstep : gfun f (pointOfPlane (rotIter k Q))
        ≤ gfun f (pointOfPlane (rotIter (k + 1) Q)) + 2 * η := by
      apply ew_step_plane hf hnn hη (pointOfPlane_unit _)
        (pointOfPlane_two_pos _)
      have hcoord : ((pointOfPlane (rotIter (k + 1) Q)) 0
            / (pointOfPlane (rotIter (k + 1) Q)) 2,
          (pointOfPlane (rotIter (k + 1) Q)) 1
            / (pointOfPlane (rotIter (k + 1) Q)) 2)
          = rotIter (k + 1) Q := by
        obtain ⟨h0, h1, h2⟩ := pointOfPlane_apply (rotIter (k + 1) Q)
        have hDne : Real.sqrt (normSq2 (rotIter (k + 1) Q) + 1) ≠ 0 := by
          apply ne_of_gt
          apply Real.sqrt_pos.mpr
          nlinarith [normSq2_nonneg (rotIter (k + 1) Q)]
        ext <;> simp [h0, h1, h2, hDne]
      rw [hcoord]
      simp only [rotIter]
      exact dot2_rotStep_self _
    push_cast
    linarith [ih, hstep]

/-! ### 中間点の選択と2段の組立て -/

/-- 方向の選択：8方向のうち、Z とのなす角が 45° 以下になるものが
    回転ステップ高々7回で得られる。 -/
theorem exists_rotIter_aligned {Q Z : Plane} (hQ : Q ≠ 0) :
    ∃ k : ℕ, k ≤ 7 ∧ 0 ≤ dot2 (rotIter k Q) Z ∧
      normSq2 Z * normSq2 (rotIter k Q)
        ≤ 2 * (dot2 (rotIter k Q) Z) ^ 2 ∧
      normSq2 (rotIter k Q) ≤ 128 * normSq2 Q := by
  have hQpos : 0 < normSq2 Q := normSq2_pos_of_ne hQ
  -- 直交する2方向についての二乗和の恒等式
  have hpair : ∀ V : Plane, V ≠ 0 →
      (dot2 V Z) ^ 2 / normSq2 V
        + (dot2 (rotIter 2 V) Z) ^ 2 / normSq2 (rotIter 2 V)
        = normSq2 Z := by
    intro V hV
    have hVpos : 0 < normSq2 V := normSq2_pos_of_ne hV
    have h2 : rotIter 2 V = (-2 * V.2, 2 * V.1) := by
      ext <;> simp [rotIter, rotStep] <;> ring
    rw [h2]
    have hnorm : normSq2 (-2 * V.2, 2 * V.1) = 4 * normSq2 V := by
      unfold normSq2
      simp
      ring
    have hdot2 : dot2 (-2 * V.2, 2 * V.1) Z
        = 2 * (-V.2 * Z.1 + V.1 * Z.2) := by
      unfold dot2
      simp
      ring
    rw [hnorm, hdot2]
    field_simp [ne_of_gt hVpos]
    unfold dot2 normSq2
    ring
  have hrotQ : rotStep Q ≠ 0 := by
    intro h
    have : normSq2 (rotStep Q) = 0 := by rw [h]; simp [normSq2]
    rw [rotStep_normSq] at this
    linarith
  have hsum1 := hpair Q hQ
  have hsum2 := hpair (rotStep Q) hrotQ
  have h3 : rotIter 2 (rotStep Q) = rotIter 3 Q := rfl
  rw [h3] at hsum2
  have h1 : rotIter 1 Q = rotStep Q := rfl
  -- 4方向のうち1つは二乗比が normSq2 Z / 2 以上
  obtain ⟨k0, hk0le, hk0⟩ : ∃ k0 : ℕ, k0 ≤ 3 ∧
      normSq2 Z / 2
        ≤ (dot2 (rotIter k0 Q) Z) ^ 2 / normSq2 (rotIter k0 Q) := by
    by_contra hcon
    push_neg at hcon
    have a0 := hcon 0 (by norm_num)
    have a1 := hcon 1 (by norm_num)
    have a2 := hcon 2 (by norm_num)
    have a3 := hcon 3 (by norm_num)
    simp only [rotIter] at a0
    rw [h1] at a1
    linarith [hsum1, hsum2, a0, a1, a2, a3]
  have hnormk0 : 0 < normSq2 (rotIter k0 Q) := by
    rw [rotIter_normSq]
    positivity
  have hsq : normSq2 Z * normSq2 (rotIter k0 Q)
      ≤ 2 * (dot2 (rotIter k0 Q) Z) ^ 2 := by
    have h := (le_div_iff₀ hnormk0).mp hk0
    linarith [h]
  by_cases hsign : 0 ≤ dot2 (rotIter k0 Q) Z
  · refine ⟨k0, by omega, hsign, hsq, ?_⟩
    rw [rotIter_normSq]
    have hpow : (2 : ℝ) ^ k0 ≤ 128 := by
      have : (2 : ℝ) ^ k0 ≤ 2 ^ 7 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢
      linarith
    nlinarith [hpow, hQpos, normSq2_nonneg Q]
  · refine ⟨k0 + 4, by omega, ?_, ?_, ?_⟩
    · rw [rotIter_add_four]
      unfold dot2
      simp
      have : dot2 (rotIter k0 Q) Z
          = (rotIter k0 Q).1 * Z.1 + (rotIter k0 Q).2 * Z.2 := rfl
      linarith [hsign, this]
    · rw [rotIter_add_four]
      unfold dot2 normSq2
      simp
      have hsq' := hsq
      unfold dot2 normSq2 at hsq'
      nlinarith [hsq']
    · rw [rotIter_normSq]
      have hpow : (2 : ℝ) ^ (k0 + 4) ≤ 128 := by
        have : (2 : ℝ) ^ (k0 + 4) ≤ 2 ^ 7 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at this ⊢
        linarith
      nlinarith [hpow, hQpos, normSq2_nonneg Q]

/-- 線と円の交点：V·Z > |V|² かつ |V| ≤ |Z| なら、
    V·W = |V|² かつ W·Z = |W|² を満たす W が存在する。
    これは EW の2段 V → W → Z に対応する。 -/
theorem exists_two_step_plane {V Z : Plane} (hV : V ≠ 0)
    (hbetween : normSq2 V < dot2 V Z)
    (hle : normSq2 V ≤ normSq2 Z) :
    ∃ W : Plane, W ≠ 0 ∧ dot2 V W = normSq2 V ∧ dot2 W Z = normSq2 W := by
  set N := normSq2 V with hNdef
  have hN : 0 < N := normSq2_pos_of_ne hV
  set perp : ℝ := -V.2 * Z.1 + V.1 * Z.2 with hperpdef
  set Δ : ℝ := perp ^ 2 - 4 * N * (N - dot2 V Z) with hΔdef
  have hΔ : 0 ≤ Δ := by
    have hlag := lagrange2 V Z
    have hΔeq : Δ = N * normSq2 Z - (dot2 V Z - 2 * N) ^ 2 := by
      unfold Δ perp N normSq2 dot2 at *
      ring_nf
    rw [hΔeq]
    have hcauchy : (dot2 V Z) ^ 2 ≤ N * normSq2 Z := by
      have h := lagrange2 V Z
      nlinarith [sq_nonneg (V.1 * Z.2 - V.2 * Z.1), h]
    by_cases hsign : 0 ≤ dot2 V Z - 2 * N
    · have hsq : (dot2 V Z - 2 * N) ^ 2 ≤ (dot2 V Z) ^ 2 := by
        nlinarith [hsign, hbetween, hN]
      linarith [hcauchy, hsq]
    · have hsq : (dot2 V Z - 2 * N) ^ 2 < N ^ 2 := by
        nlinarith [hsign, hbetween, hN]
      have hNsq : N ^ 2 ≤ N * normSq2 Z := by
        nlinarith [hle, hN]
      linarith [hsq, hNsq]
  set lam : ℝ := (perp + Real.sqrt Δ) / (2 * N) with hlamdef
  have hquad : N * lam ^ 2 - perp * lam + (N - dot2 V Z) = 0 := by
    have h1 : 2 * N * lam - perp = Real.sqrt Δ := by
      rw [hlamdef]
      field_simp
    have h2 : (2 * N * lam - perp) ^ 2 = Δ := by
      rw [h1]
      exact Real.sq_sqrt hΔ
    rw [hΔdef] at h2
    nlinarith [h2, hN]
  refine ⟨(V.1 - lam * V.2, V.2 + lam * V.1), ?_, ?_, ?_⟩
  · intro hW
    have hdot : dot2 V (V.1 - lam * V.2, V.2 + lam * V.1) = N := by
      unfold dot2 N normSq2
      simp
      ring
    rw [hW] at hdot
    simp [dot2] at hdot
    linarith [hN, hdot]
  · unfold dot2 N normSq2
    simp
    ring
  · unfold dot2 normSq2 perp N at *
    simp at *
    nlinarith [hquad]

/-! ### 赤道帯の振動（条件付き） -/

/-- 帯の点での g の上界。 -/
theorem gfun_band_upper {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) {x : Vec} (hx : CFT.GleasonFrame.IsUnit x) (hρ : 0 < rhoSq x) :
    gfun f x ≤ W - f north + 2 * η := by
  have hstep := ew_step_gfun hf hnn hη hx (azimuth_unit hρ) hρ
    (by
      unfold EWCond
      rw [azimuth_equator]
      have horth := orth_q_azimuth hρ
      unfold Orth dot at horth
      simp [Fin.sum_univ_three, azimuth_equator] at horth
      have hsum : x 0 * azimuth x 0 + x 1 * azimuth x 1 = 0 := by
        linarith [horth]
      rw [hsum]
      simp)
  rw [gfun_equator hf (azimuth_unit hρ) (azimuth_equator x)] at hstep
  linarith [hstep]

set_option maxHeartbeats 800000 in
/-- 帯の点での g の下界。北半球にあって極でない近似最小点 z の
    存在を仮定し、帯の幅 δ は z の中心射影座標 Z に対して
    1024 δ² < |Z|² を満たすものとする。 -/
theorem gfun_band_lower {f : Vec → ℝ} {W η δ : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) (hη0 : 0 ≤ η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2) (hzρ : 0 < rhoSq z)
    (hgz : gfun f z ≤ 3 * η)
    (hδ : δ ≤ 1 / 2)
    (hδZ : 1024 * δ ^ 2
      < normSq2 (z 0 / z 2, z 1 / z 2))
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x) (hxband : |x 2| < δ) :
    W - f north - 21 * η ≤ gfun f x := by
  have hx2sq : x 2 ^ 2 < 1 / 4 := by
    have hδpos : 0 < δ := by
      by_contra hcon
      push_neg at hcon
      have : |x 2| < 0 := lt_of_lt_of_le hxband hcon
      exact absurd this (not_lt.mpr (abs_nonneg _))
    nlinarith [hxband, hδ, hδpos, abs_nonneg (x 2),
      sq_abs (x 2)]
  have hρx : 0 < rhoSq x := by
    have h := unit_rhoSq_add hx
    nlinarith [h, hx2sq]
  -- 枠 {x, 方位方向, 子午方向} での恒等式
  have hgframe : IsFrameFunction (gfun f) (2 * W) := polar_sum_frame hf
  have hid := hgframe x (azimuth x) (meridianAux x) hx
    (azimuth_unit hρx) (meridianAux_unit hx hρx)
    (orth_q_azimuth hρx) (orth_q_meridianAux x)
    (by
      have h := orth_meridianAux_azimuth x
      unfold Orth at h ⊢
      rw [dot_comm]
      exact h)
  rw [gfun_equator hf (azimuth_unit hρx) (azimuth_equator x)] at hid
  -- 子午方向での g の上界が本質
  have hm : gfun f (meridianAux x) ≤ 21 * η := by
    by_cases hx2 : x 2 = 0
    · -- x が赤道上なら子午方向は北極
      have hm2 : meridianAux x 2 = 1 := by
        rw [meridianAux_two hρx]
        have h := unit_rhoSq_add hx
        rw [hx2] at h
        have : rhoSq x = 1 := by linarith [h]
        rw [this]
        simp
      have hρm : rhoSq (meridianAux x) = 0 := by
        have h := unit_rhoSq_add (meridianAux_unit hx hρx)
        rw [hm2] at h
        linarith [h]
      obtain ⟨hm0, hm1, -⟩ :=
        unit_of_rhoSq_eq_zero (meridianAux_unit hx hρx) hρm
      have hmeq : meridianAux x = north := by
        funext i
        fin_cases i <;> simp [north, hm0, hm1, hm2]
      rw [hmeq, gfun_north]
      linarith [hη, hη0, hnn north]
    · -- 一般の場合：回転ステップと2段で z へ到達する
      set m := meridianAux x with hmdef
      have hmunit : CFT.GleasonFrame.IsUnit m := meridianAux_unit hx hρx
      have hm2 : m 2 = Real.sqrt (rhoSq x) := meridianAux_two hρx
      have hm2pos : 0 < m 2 := by
        rw [hm2]
        exact Real.sqrt_pos.mpr hρx
      set Q : Plane := (m 0 / m 2, m 1 / m 2) with hQdef
      set Z : Plane := (z 0 / z 2, z 1 / z 2) with hZdef
      have hQne : Q ≠ 0 := by
        intro hQ0
        have hm0 : m 0 = 0 := by
          have h := congrArg Prod.fst hQ0
          simp [hQdef] at h
          exact h.resolve_right (ne_of_gt hm2pos)
        have hm1 : m 1 = 0 := by
          have h := congrArg Prod.snd hQ0
          simp [hQdef] at h
          exact h.resolve_right (ne_of_gt hm2pos)
        have hρm : rhoSq m = 0 := by
          unfold rhoSq
          rw [hm0, hm1]
          simp
        have h := unit_rhoSq_add hmunit
        rw [hρm, hm2] at h
        have hρx1 : rhoSq x = 1 := by
          have hsq : Real.sqrt (rhoSq x) ^ 2 = rhoSq x :=
            Real.sq_sqrt (le_of_lt hρx)
          nlinarith [h, hsq]
        have hxunit := unit_rhoSq_add hx
        rw [hρx1] at hxunit
        have : x 2 ^ 2 = 0 := by linarith [hxunit]
        exact hx2 (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp this)
      obtain ⟨k, hk7, hkdot, hksq, hknorm⟩ := exists_rotIter_aligned hQne
      set V := rotIter k Q with hVdef
      have hVne : V ≠ 0 := by
        intro hV0
        have : normSq2 V = 0 := by rw [hV0]; simp [normSq2]
        rw [hVdef, rotIter_normSq] at this
        have hQpos : 0 < normSq2 Q := normSq2_pos_of_ne hQne
        have hpos : (0:ℝ) < 2 ^ k * normSq2 Q := by positivity
        linarith [this, hpos]
      -- |V|² < |Z|² / 2
      have hQnorm : normSq2 Q < 4 * δ ^ 2 / 3 := by
        have hρm : rhoSq m = x 2 ^ 2 := by
          have h1 := unit_rhoSq_add hmunit
          have h2 := unit_rhoSq_add hx
          rw [hm2] at h1
          have hsq : Real.sqrt (rhoSq x) ^ 2 = rhoSq x :=
            Real.sq_sqrt (le_of_lt hρx)
          nlinarith [h1, h2, hsq]
        have hm2sq : m 2 ^ 2 = rhoSq x := by
          rw [hm2]
          exact Real.sq_sqrt (le_of_lt hρx)
        have hQeq : normSq2 Q = x 2 ^ 2 / rhoSq x := by
          have hnum : m 0 ^ 2 + m 1 ^ 2 = x 2 ^ 2 := hρm
          unfold normSq2
          simp only [hQdef, Prod.fst, Prod.snd]
          rw [div_pow, div_pow, ← add_div, hnum, hm2sq]
        rw [hQeq]
        have hρxgt : 3 / 4 < rhoSq x := by
          have h := unit_rhoSq_add hx
          nlinarith [h, hx2sq]
        have hx2lt : x 2 ^ 2 < δ ^ 2 := by
          have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hxband
          nlinarith [hxband, hδpos, abs_nonneg (x 2), sq_abs (x 2),
            sq_abs δ]
        rw [div_lt_iff₀ hρx]
        nlinarith [hx2lt, hρxgt, sq_nonneg δ]
      have hVnorm : normSq2 V < normSq2 Z / 2 := by
        have h1 : normSq2 V ≤ 128 * normSq2 Q := hknorm
        have h2 : normSq2 Q < 4 * δ ^ 2 / 3 := hQnorm
        have h3 : 1024 * δ ^ 2 < normSq2 Z := hδZ
        nlinarith [h1, h2, h3]
      have hbetween : normSq2 V < dot2 V Z := by
        have hVpos : 0 < normSq2 V := normSq2_pos_of_ne hVne
        by_contra hcon
        push_neg at hcon
        have hsq1 : (dot2 V Z) ^ 2 ≤ (normSq2 V) ^ 2 := by
          nlinarith [hcon, hkdot, hVpos]
        have hsq2 : normSq2 Z * normSq2 V ≤ 2 * (normSq2 V) ^ 2 := by
          linarith [hksq, hsq1]
        have : normSq2 Z ≤ 2 * normSq2 V := by
          have h := (mul_le_mul_right hVpos).mp (by
            calc normSq2 Z * normSq2 V ≤ 2 * (normSq2 V) ^ 2 := hsq2
              _ = (2 * normSq2 V) * normSq2 V := by ring)
          exact h
        linarith [hVnorm, this]
      obtain ⟨Wplane, hWne, hVW, hWZ⟩ := exists_two_step_plane hVne
        hbetween (le_of_lt (lt_trans hVnorm (by
          have : 0 < normSq2 Z := by
            have hZne : Z ≠ 0 := by
              intro hZ0
              have hz0 : z 0 = 0 := by
                have h := congrArg Prod.fst hZ0
                simp [hZdef] at h
                exact h.resolve_right (ne_of_gt hz2)
              have hz1 : z 1 = 0 := by
                have h := congrArg Prod.snd hZ0
                simp [hZdef] at h
                exact h.resolve_right (ne_of_gt hz2)
              unfold rhoSq at hzρ
              rw [hz0, hz1] at hzρ
              simp at hzρ
            exact normSq2_pos_of_ne hZne
          linarith [this])))
      -- 鎖に沿った評価
      have hchain : gfun f (pointOfPlane Q)
          ≤ gfun f (pointOfPlane V) + 2 * k * η :=
        chain_rotIter hf hnn hη Q k
      have hstep1 : gfun f (pointOfPlane V)
          ≤ gfun f (pointOfPlane Wplane) + 2 * η := by
        apply ew_step_plane hf hnn hη (pointOfPlane_unit _)
          (pointOfPlane_two_pos _)
        have hcoord : ((pointOfPlane Wplane) 0 / (pointOfPlane Wplane) 2,
            (pointOfPlane Wplane) 1 / (pointOfPlane Wplane) 2) = Wplane := by
          obtain ⟨h0, h1, h2⟩ := pointOfPlane_apply Wplane
          have hDne : Real.sqrt (normSq2 Wplane + 1) ≠ 0 := by
            apply ne_of_gt
            apply Real.sqrt_pos.mpr
            nlinarith [normSq2_nonneg Wplane]
          ext <;> simp [h0, h1, h2, hDne]
        rw [hcoord]
        exact hVW
      have hstep2 : gfun f (pointOfPlane Wplane)
          ≤ gfun f z + 2 * η := by
        apply ew_step_plane hf hnn hη hz hz2
        exact hWZ
      have hpointQ : pointOfPlane Q = m :=
        pointOfPlane_of_unit hmunit hm2pos
      rw [hpointQ] at hchain
      have hkη : 2 * (k : ℝ) * η ≤ 14 * η := by
        have hk : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
        nlinarith [hk, hη0]
      linarith [hchain, hstep1, hstep2, hgz, hkη]
  have hfp0 : 0 ≤ f north := hnn north
  linarith [hid, hm, hfp0]

/-- 赤道帯での g の振動は 23η 以下（近似最小点 z の存在を仮定）。 -/
theorem gfun_band_osc {f : Vec → ℝ} {W η δ : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) (hη0 : 0 ≤ η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2) (hzρ : 0 < rhoSq z)
    (hgz : gfun f z ≤ 3 * η)
    (hδ : δ ≤ 1 / 2)
    (hδZ : 1024 * δ ^ 2 < normSq2 (z 0 / z 2, z 1 / z 2))
    {x₁ x₂ : Vec} (hx₁ : CFT.GleasonFrame.IsUnit x₁) (hx₂ : CFT.GleasonFrame.IsUnit x₂)
    (hb₁ : |x₁ 2| < δ) (hb₂ : |x₂ 2| < δ) :
    |gfun f x₁ - gfun f x₂| ≤ 23 * η := by
  have hρ : ∀ x : Vec, CFT.GleasonFrame.IsUnit x → |x 2| < δ → 0 < rhoSq x := by
    intro x hx hb
    have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hb
    have hx2sq : x 2 ^ 2 < 1 / 4 := by
      nlinarith [hb, hδ, hδpos, abs_nonneg (x 2), sq_abs (x 2)]
    have h := unit_rhoSq_add hx
    nlinarith [h, hx2sq]
  have hu₁ := gfun_band_upper hf hnn hη hx₁ (hρ x₁ hx₁ hb₁)
  have hu₂ := gfun_band_upper hf hnn hη hx₂ (hρ x₂ hx₂ hb₂)
  have hl₁ := gfun_band_lower hf hnn hη hη0 hz hz2 hzρ hgz hδ hδZ hx₁ hb₁
  have hl₂ := gfun_band_lower hf hnn hη hη0 hz hz2 hzρ hgz hδ hδZ hx₂ hb₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- 帯の振動から北極近傍での f の振動へ（伝播の適用）。
    近似最小点 z の存在を仮定した条件付きの形である。 -/
theorem f_pole_osc_of_band {f : Vec → ℝ} {W η δ : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : f north ≤ η) (hη0 : 0 ≤ η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2) (hzρ : 0 < rhoSq z)
    (hgz : gfun f z ≤ 3 * η)
    (hδ : δ ≤ 1 / 2) (hδpos : 0 < δ)
    (hδZ : 1024 * δ ^ 2 < normSq2 (z 0 / z 2, z 1 / z 2))
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (hρq : 0 < rhoSq q)
    (hδq : Real.sqrt (rhoSq q) < δ) :
    |f q - f north| ≤ 25 * η := by
  have hgframe : IsFrameFunction (gfun f) (2 * W) := polar_sum_frame hf
  have hosc : ∀ u v : Vec, CFT.GleasonFrame.IsUnit u → CFT.GleasonFrame.IsUnit v →
      u ∈ band δ → v ∈ band δ → |gfun f u - gfun f v| ≤ 23 * η := by
    intro u v hu hv hu_band hv_band
    exact gfun_band_osc hf hnn hη hη0 hz hz2 hzρ hgz hδ hδZ hu hv
      hu_band hv_band
  have hpole := osc_pole hgframe hδpos hosc hq hρq hδq
  have hfq_le : f q ≤ gfun f q := by
    unfold gfun
    have := hnn (polarRot q)
    linarith
  have hgnorth : gfun f north = 2 * f north := gfun_north f
  have hfq0 : 0 ≤ f q := hnn q
  have hfp0 : 0 ≤ f north := hnn north
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [hpole, hfq_le, hgnorth, hη, hfq0, hfp0,
    abs_le.mp hpole |>.2]

end CFT.GleasonBand
