/-
  大域 Lipschitz なベクトル場の流れ（常微分方程式の道具）。

  V が K-Lipschitz なら、どの初期値からも ℝ 全体の解がある（`glob`）。流れ S_t について（`fl`）：
      S_{t+s} = S_t ∘ S_s、  |S_t(x − y) − (S_t x − y)| ≤ (e^{Kt} − 1)|y|（t ≥ 0、`fl_com`）
-/
import Mathlib.Analysis.ODE.Gronwall
import CFT.Quantum.SemiclassicalExamples

namespace CFT.LipFlow

open Set Filter Topology Metric
open scoped NNReal

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : Z → Z} {K : ℝ≥0}

/-- 切り落としの関数（定義） -/
noncomputable def ct (R r : ℝ) : ℝ := max 0 (min 1 (2 - r / R))

theorem ct_nn (R r : ℝ) : 0 ≤ ct R r := le_max_left _ _
theorem ct_le (R r : ℝ) : ct R r ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ct_one {R r : ℝ} (hR : 0 < R) (h : r ≤ R) : ct R r = 1 := by
  have : r / R ≤ 1 := (div_le_one hR).2 h
  unfold ct
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem ct_zero {R r : ℝ} (hR : 0 < R) (h : 2 * R ≤ r) : ct R r = 0 := by
  have : 2 ≤ r / R := (le_div_iff₀ hR).2 h
  unfold ct
  exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem ct_lip {R : ℝ} (hR : 0 < R) (r s : ℝ) : |ct R r - ct R s| ≤ |r - s| / R := by
  have h1 := abs_max_sub_max_le_abs (min 1 (2 - r / R)) (min 1 (2 - s / R)) 0
  have h2 := abs_min_sub_min_le_max 1 (2 - r / R) 1 (2 - s / R)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
  have e : |2 - r / R - (2 - s / R)| = |r - s| / R := by
    rw [show 2 - r / R - (2 - s / R) = -((r - s) / R) by ring, abs_neg, abs_div, abs_of_pos hR]
  unfold ct
  rw [max_comm 0, max_comm 0]
  exact h1.trans (h2.trans_eq e)

/-- 補題（中）：切り落とした場は有界で Lipschitz -/
theorem ct_field (hV : LipschitzWith K V) {R : ℝ} (hR : 0 < R) :
    ∃ (K' : ℝ≥0) (C : ℝ), LipschitzWith K' (fun x => ct R ‖x‖ • V x) ∧ ∀ x, ‖ct R ‖x‖ • V x‖ ≤ C := by
  have g : ∀ x, ‖V x‖ ≤ ‖V 0‖ + K * ‖x‖ := fun x => by
    have h1 := hV.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖V x‖ ≤ ‖V x - V 0‖ + ‖V 0‖ := by simpa using norm_add_le (V x - V 0) (V 0)
    linarith
  set M : ℝ := ‖V 0‖ + K * (2 * R)
  have M0 : 0 ≤ M := by positivity
  have gM : ∀ x, ‖x‖ ≤ 2 * R → ‖V x‖ ≤ M := fun x hx => (g x).trans (add_le_add_left (mul_le_mul_of_nonneg_left hx K.2) _)
  have key : ∀ x y, ‖y‖ ≤ 2 * R → ‖ct R ‖x‖ • V x - ct R ‖y‖ • V y‖ ≤ (K + M / R) * ‖x - y‖ := fun x y hy => by
    have e : ct R ‖x‖ • V x - ct R ‖y‖ • V y = ct R ‖x‖ • (V x - V y) + (ct R ‖x‖ - ct R ‖y‖) • V y := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ct_nn _ _), Real.norm_eq_abs, add_mul]
    have h1 : ‖V x - V y‖ ≤ K * ‖x - y‖ := by simpa only [dist_eq_norm] using hV.dist_le_mul x y
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (ct_le _ _)).trans h1) ?_
    calc |ct R ‖x‖ - ct R ‖y‖| * ‖V y‖ ≤ |‖x‖ - ‖y‖| / R * M := mul_le_mul (ct_lip hR _ _) (gM y hy) (norm_nonneg _) (by positivity)
      _ ≤ ‖x - y‖ / R * M := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hR.le) M0
      _ = M / R * ‖x - y‖ := by ring
  have c0 : 0 ≤ (K : ℝ) + M / R := add_nonneg K.2 (by positivity)
  refine ⟨⟨K + M / R, c0⟩, M, LipschitzWith.of_dist_le_mul fun x y => ?_, fun x => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    show _ ≤ (K + M / R) * ‖x - y‖
    rcases le_total ‖y‖ (2 * R) with hy | hy
    · exact key x y hy
    · rcases le_total ‖x‖ (2 * R) with hx | hx
      · rw [norm_sub_rev, norm_sub_rev x]; exact key y x hx
      · rw [ct_zero hR hx, ct_zero hR hy, zero_smul, zero_smul, sub_zero, norm_zero]; positivity
  · rcases le_total ‖x‖ (2 * R) with hx | hx
    · rw [norm_smul, Real.norm_of_nonneg (ct_nn _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ct_le _ _)).trans (gM x hx)
    · rw [ct_zero hR hx, zero_smul, norm_zero]; exact M0

/-- 補題（中）：先験評価（t ≥ 0） -/
theorem apri {W : Z → Z} {A : ℝ} (hW : ∀ x, ‖W x‖ ≤ K * ‖x‖ + A) {y : ℝ → Z} (hy : ∀ t, HasDerivAt y (W (y t)) t) {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ≤ gronwallBound ‖y 0‖ K A t := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := fun t => W (y t)) (δ := ‖y 0‖) (K := K) (ε := A) (a := 0) (b := T)
    (fun t _ => (hy t).continuousAt.continuousWithinAt) (fun t _ => (hy t).hasDerivWithinAt) le_rfl (fun t _ => hW _) t ht
  rwa [sub_zero] at h

/-- 定理（重・主）：両側で時間 T まで -/
theorem loc [CompleteSpace Z] (hV : LipschitzWith K V) (x0 : Z) {T : ℝ} (hT : 0 ≤ T) : ∃ y : ℝ → Z, y 0 = x0 ∧ ∀ t ∈ Icc (-T) T, HasDerivAt y (V (y t)) t := by
  have g : ∀ x, ‖V x‖ ≤ K * ‖x‖ + ‖V 0‖ := fun x => by
    have h1 := hV.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖V x‖ ≤ ‖V x - V 0‖ + ‖V 0‖ := by simpa using norm_add_le (V x - V 0) (V 0)
    linarith
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t => gronwallBound ‖x0‖ K ‖V 0‖ t) (s := Icc 0 T)
    (fun t _ => (hasDerivAt_gronwallBound ‖x0‖ K ‖V 0‖ t).continuousAt.continuousWithinAt)
  have R0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨K', C, h1, h2⟩ := ct_field hV R0
  obtain ⟨y, y0, hy⟩ := CFT.Semiclassical.global_bdd h1 h2 x0
  have gW : ∀ x, ‖ct (max R 1) ‖x‖ • V x‖ ≤ K * ‖x‖ + ‖V 0‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (ct_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ct_le _ _)).trans (g x)
  have hy' : ∀ t, HasDerivAt (fun t => y (-t)) (-(ct (max R 1) ‖y (-t)‖ • V (y (-t)))) t := fun t => by
    have := (hy (-t)).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul] at this
  have b : ∀ t ∈ Icc (-T) T, ‖y t‖ ≤ max R 1 := fun t ht => by
    have k : ∀ s ∈ Icc 0 T, gronwallBound ‖x0‖ K ‖V 0‖ s ≤ max R 1 := fun s hs => ((le_abs_self _).trans (hR s hs)).trans (le_max_left _ _)
    rcases le_total 0 t with h | h
    · have := apri gW hy (T := T) ⟨h, ht.2⟩
      rw [y0] at this
      exact this.trans (k t ⟨h, ht.2⟩)
    · have m : -t ∈ Icc 0 T := ⟨neg_nonneg.2 h, by linarith [ht.1]⟩
      have := apri (W := fun x => -(ct (max R 1) ‖x‖ • V x)) (fun x => by rw [norm_neg]; exact gW x) hy' m
      simp only [neg_zero, neg_neg, y0] at this
      exact this.trans (k _ m)
  refine ⟨y, y0, fun t ht => ?_⟩
  have := hy t
  rwa [ct_one R0 (b t ht), one_smul] at this

/-- 定理（中）：解の一致 -/
theorem uni (hV : LipschitzWith K V) {T : ℝ} (hT : 0 < T) {y z : ℝ → Z} (hy : ∀ t ∈ Icc (-T) T, HasDerivAt y (V (y t)) t) (hz : ∀ t ∈ Icc (-T) T, HasDerivAt z (V (z t)) t)
    (h0 : y 0 = z 0) : EqOn y z (Icc (-T) T) :=
  ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0) (fun t _ => hV.lipschitzOnWith)
    ⟨by linarith, hT⟩ (fun t ht => (hy t ht).continuousAt.continuousWithinAt) (fun t ht => hy t (Ioo_subset_Icc_self ht)) (fun _ _ => mem_univ _)
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt) (fun t ht => hz t (Ioo_subset_Icc_self ht)) (fun _ _ => mem_univ _) h0

/-- 定理（重・主）：ℝ 全体の解 -/
theorem glob [CompleteSpace Z] (hV : LipschitzWith K V) (x0 : Z) : ∃ y : ℝ → Z, y 0 = x0 ∧ ∀ t, HasDerivAt y (V (y t)) t := by
  choose Y hY0 hY using fun n : ℕ => loc hV x0 (T := (n : ℝ) + 1) (by positivity)
  have ag : ∀ n m : ℕ, n ≤ m → EqOn (Y n) (Y m) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := fun n m hnm => by
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    exact uni hV (by positivity) (hY n) (fun t ht => hY m t ⟨by linarith [ht.1], by linarith [ht.2]⟩) ((hY0 n).trans (hY0 m).symm)
  refine ⟨fun t => Y ⌈|t|⌉₊ t, hY0 _, fun t => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have hMt : |t| + 1 ≤ M := by
    rw [hM]; push_cast; linarith [Nat.le_ceil |t|]
  have near : ∀ s ∈ ball t 1, Y ⌈|s|⌉₊ s = Y M s := fun s hs => by
    rw [mem_ball, Real.dist_eq] at hs
    have h1 : |s| ≤ M := by
      have : |s| ≤ |s - t| + |t| := by
        have := abs_add (s - t) t
        rwa [sub_add_cancel] at this
      linarith
    refine ag _ _ (Nat.ceil_le.2 h1) ?_
    have h2 := Nat.le_ceil |s|
    exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have h1 : HasDerivAt (Y M) (V (Y M t)) t := hY M t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h2 : (fun t => Y ⌈|t|⌉₊ t) =ᶠ[𝓝 t] Y M := by
    filter_upwards [ball_mem_nhds t one_pos] with s hs
    exact near s hs
  have h3 : Y ⌈|t|⌉₊ t = Y M t := near t (mem_ball_self one_pos)
  show HasDerivAt _ (V (Y ⌈|t|⌉₊ t)) t
  rw [h3]
  exact h1.congr_of_eventuallyEq h2

/-- 流れの性質（定義） -/
structure Fl (V : Z → Z) (S : ℝ → Z → Z) : Prop where
  zero : ∀ x, S 0 x = x
  der : ∀ x t, HasDerivAt (fun t => S t x) (V (S t x)) t

theorem fl [CompleteSpace Z] (hV : LipschitzWith K V) : ∃ S : ℝ → Z → Z, Fl V S := by
  choose y h0 h using glob hV
  exact ⟨fun t x => y x t, h0, h⟩

variable {S : ℝ → Z → Z}

theorem Fl.add (h : Fl V S) (hV : LipschitzWith K V) (t s : ℝ) (x : Z) : S (t + s) x = S t (S s x) := by
  have h1 : ∀ t, HasDerivAt (fun t => S (t + s) x) (V (S (t + s) x)) t := fun t => by
    have := (h.der x (t + s)).scomp t ((hasDerivAt_id t).add_const s)
    rwa [one_smul] at this
  exact uni hV (T := |t| + 1) (by positivity) (y := fun t => S (t + s) x) (z := fun t => S t (S s x)) (fun t _ => h1 t) (fun t _ => h.der _ t)
    (by show S (0 + s) x = S 0 (S s x); rw [zero_add, h.zero]) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem Fl.inv (h : Fl V S) (hV : LipschitzWith K V) (t : ℝ) (x : Z) : S (-t) (S t x) = x := by rw [← h.add hV, neg_add_cancel, h.zero]

/-- 定理（重・主）：平行移動との交換 -/
theorem Fl.com (h : Fl V S) (hV : LipschitzWith K V) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) (x y : Z) :
    ‖S t (x - y) - (S t x - y)‖ ≤ (Real.exp (K * t) - 1) * ‖y‖ := by
  have K0 : (0 : ℝ) < K := hK
  have d : ∀ t, HasDerivAt (fun t => S t (x - y) - (S t x - y)) (V (S t (x - y)) - V (S t x)) t := fun t => (h.der _ t).sub ((h.der x t).sub_const y)
  have b := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => S t (x - y) - (S t x - y)) (f' := fun t => V (S t (x - y)) - V (S t x)) (δ := 0) (K := K) (ε := K * ‖y‖) (a := 0) (b := t)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt) (by show ‖S 0 (x - y) - (S 0 x - y)‖ ≤ 0; rw [h.zero, h.zero, sub_self, norm_zero]) (fun s _ => by
      have h1 : ‖V (S s (x - y)) - V (S s x)‖ ≤ K * ‖S s (x - y) - S s x‖ := by simpa only [dist_eq_norm] using hV.dist_le_mul _ _
      have h2 : ‖S s (x - y) - S s x‖ ≤ ‖S s (x - y) - (S s x - y)‖ + ‖y‖ := by
        have e : S s (x - y) - S s x = (S s (x - y) - (S s x - y)) - y := by abel
        rw [e]; exact norm_sub_le _ _
      calc _ ≤ K * ‖S s (x - y) - S s x‖ := h1
        _ ≤ K * (‖S s (x - y) - (S s x - y)‖ + ‖y‖) := mul_le_mul_of_nonneg_left h2 K.2
        _ = _ := by ring) t (right_mem_Icc.2 ht)
  simp only [gronwallBound_of_K_ne_0 K0.ne', sub_zero, zero_mul, zero_add] at b
  rw [mul_div_cancel_left₀ _ K0.ne', mul_comm ‖y‖] at b
  exact b

/-- 定理（中）：S_t は Lipschitz -/
theorem Fl.lip (h : Fl V S) (hV : LipschitzWith K V) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) (x x' : Z) : ‖S t x - S t x'‖ ≤ Real.exp (K * t) * ‖x - x'‖ := by
  have b := h.com hV hK ht x (x - x')
  rw [sub_sub_cancel] at b
  have e : S t x - S t x' = (x - x') - (S t x' - (S t x - (x - x'))) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

end CFT.LipFlow
