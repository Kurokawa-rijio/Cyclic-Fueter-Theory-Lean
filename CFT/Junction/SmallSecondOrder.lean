/-
  首と帽子の滑らかなつなぎ目、2 段目の道具:小さいパラメータ e を含む 2 階の方程式

    ξ'' = h(s) + e² N(e, s, ξ, ξ')、 ξ = ξ' = 0(s ≤ 0)

  の解を、e も変数に含めて作る。未知の関数を g = ξ'' にとると、右辺は e² の因子を通してしか g に
  よらないので、e が小さければ縮小写像になる。解は (e, s) について連続で、e = 0 でも連続(g(0, s) = h(s))。

  定理 exists_small:T ≥ 1、h ≥ 0 が有界、s ≤ 0 で h = 0 かつ N(e, s, 0, 0) = 0、N が連続で、s ≥ T で 0、箱 0 ≤ x, y ≤ R の上で有界・リプシッツ、
  −Bh ≤ N なら、ある e₀ > 0 があって、|e| ≤ e₀ で解があり、h/2 ≤ g ≤ C + 1。
-/
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-- ∫₀ˢ g(e, ·) -/
noncomputable def I1 (g : ℝ → ℝ → ℝ) (e s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, g e t

/-- 2 回の積分 -/
noncomputable def I2 (g : ℝ → ℝ → ℝ) (e s : ℝ) : ℝ := I1 (I1 g) e s

theorem I1_continuous {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) :
    Continuous fun q : ℝ × ℝ => I1 g q.1 q.2 := by
  have h : Continuous (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) => g q.1 s) :=
    hg.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_snd

theorem I2_continuous {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) :
    Continuous fun q : ℝ × ℝ => I2 g q.1 q.2 := I1_continuous (I1_continuous hg)

theorem slice {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (e : ℝ) : Continuous (g e) :=
  hg.comp (continuous_const.prod_mk continuous_id)

theorem I1_hasDeriv {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (e s : ℝ) :
    HasDerivAt (I1 g e) (g e s) s :=
  have c := slice hg e
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem I2_hasDeriv {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (e s : ℝ) :
    HasDerivAt (I2 g e) (I1 g e s) s := I1_hasDeriv (I1_continuous hg) e s

theorem I1_zero {g : ℝ → ℝ → ℝ} {e : ℝ} (h : ∀ s ≤ 0, g e s = 0) {s : ℝ} (hs : s ≤ 0) : I1 g e s = 0 := by
  unfold I1
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => h t ?_)]
  · simp
  · rw [uIcc_of_ge hs] at ht; exact ht.2

theorem I2_zero {g : ℝ → ℝ → ℝ} {e : ℝ} (h : ∀ s ≤ 0, g e s = 0) {s : ℝ} (hs : s ≤ 0) : I2 g e s = 0 :=
  I1_zero (fun _ ht => I1_zero h ht) hs

theorem I1_nonneg {g : ℝ → ℝ → ℝ} {e s : ℝ} (h : ∀ t, 0 ≤ g e t) (hs : 0 ≤ s) : 0 ≤ I1 g e s :=
  intervalIntegral.integral_nonneg hs fun t _ => h t

/-- 差の評価(g' = 0 とおけば大きさの評価) -/
theorem I1_sub {g g' : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2)
    (hg' : Continuous fun q : ℝ × ℝ => g' q.1 q.2) {e s D T : ℝ} (D0 : 0 ≤ D) (hs : 0 ≤ s) (hT : s ≤ T)
    (h : ∀ t, 0 ≤ t → t ≤ T → |g e t - g' e t| ≤ D) : |I1 g e s - I1 g' e s| ≤ D * T := by
  unfold I1
  rw [← intervalIntegral.integral_sub ((slice hg e).intervalIntegrable _ _) ((slice hg' e).intervalIntegrable _ _)]
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := D)
    (f := fun t => g e t - g' e t) (fun t ht => by
      rw [uIoc_of_le hs] at ht
      exact h t ht.1.le (ht.2.trans hT))
  rw [sub_zero, abs_of_nonneg hs, Real.norm_eq_abs] at k
  exact k.trans (mul_le_mul_of_nonneg_left hT D0)

theorem I2_sub {g g' : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2)
    (hg' : Continuous fun q : ℝ × ℝ => g' q.1 q.2) {e s D T : ℝ} (D0 : 0 ≤ D) (hs : 0 ≤ s) (hT : s ≤ T)
    (h : ∀ t, 0 ≤ t → t ≤ T → |g e t - g' e t| ≤ D) : |I2 g e s - I2 g' e s| ≤ D * T * T :=
  I1_sub (I1_continuous hg) (I1_continuous hg') (mul_nonneg D0 (hs.trans hT)) hs hT
    fun _ h0 h1 => I1_sub hg hg' D0 h0 h1 h

/-- 2 変数の関数として見る -/
def cur (u : BoundedContinuousFunction (ℝ × ℝ) ℝ) (e s : ℝ) : ℝ := u (e, s)

theorem cur_continuous (u : BoundedContinuousFunction (ℝ × ℝ) ℝ) : Continuous fun q : ℝ × ℝ => cur u q.1 q.2 :=
  u.continuous

/-- 小さい e での解 -/
theorem exists_small {h : ℝ → ℝ} {N : ℝ → ℝ → ℝ → ℝ → ℝ} {T C B L R : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hh : Continuous h) (h0 : ∀ s, 0 ≤ h s) (hC : ∀ s, h s ≤ C) (hz : ∀ s ≤ 0, h s = 0)
    (hN : Continuous fun q : ℝ × ℝ × ℝ × ℝ => N q.1 q.2.1 q.2.2.1 q.2.2.2)
    (Nz : ∀ e, ∀ s ≤ 0, N e s 0 0 = 0) (NT : ∀ e s x y, T ≤ s → N e s x y = 0) (hR : R = (C + 1) * T * T)
    (NB : ∀ e s x y, |e| ≤ 1 → 0 ≤ s → s ≤ T → 0 ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      |N e s x y| ≤ B ∧ -(B * h s) ≤ N e s x y)
    (NL : ∀ e s x y x' y', |e| ≤ 1 → 0 ≤ s → s ≤ T → 0 ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      0 ≤ x' → x' ≤ R → 0 ≤ y' → y' ≤ R → |N e s x y - N e s x' y'| ≤ L * (|x - x'| + |y - y'|)) :
    ∃ e0, 0 < e0 ∧ e0 ≤ 1 ∧ ∃ g : ℝ → ℝ → ℝ, (Continuous fun q : ℝ × ℝ => g q.1 q.2) ∧
      (∀ e s, h s / 2 ≤ g e s) ∧ (∀ e s, g e s ≤ C + 1) ∧ (∀ e, ∀ s ≤ 0, g e s = 0) ∧
      ∀ e, |e| ≤ e0 → ∀ s, g e s = h s + e ^ 2 * N e s (I2 g e s) (I1 g e s) := by
  have T0 : 0 < T := by linarith
  have C0 : 0 ≤ C := (h0 0).trans (hC 0)
  -- e₀ の選び方
  obtain ⟨e0, e0p, e01, eB, eL⟩ : ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 ∧ e0 ^ 2 * B ≤ 1 / 2 ∧ e0 ^ 2 * (L * (T * T + T)) ≤ 1 / 2 := by
    have M0 : 0 ≤ L * (T * T + T) := by positivity
    refine ⟨1 / (2 * (B + L * (T * T + T) + 1)), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    all_goals
      generalize L * (T * T + T) = M at *
      have p : 0 < B + M + 1 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hB M0, sq_nonneg B, sq_nonneg M]
  let c : ℝ → ℝ := fun e => max (-e0) (min e e0)
  have cc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have c1 : ∀ e, |c e| ≤ e0 := fun e => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have c2 : ∀ e, c e ^ 2 ≤ e0 ^ 2 := fun e => sq_le_sq' (abs_le.mp (c1 e)).1 (abs_le.mp (c1 e)).2
  have c3 : ∀ e, |e| ≤ e0 → c e = e := fun e he => by
    simp only [c]; rw [min_eq_left (abs_le.mp he).2, max_eq_right (abs_le.mp he).1]
  let S : Set (BoundedContinuousFunction (ℝ × ℝ) ℝ) :=
    {u | (∀ q, 0 ≤ u q) ∧ (∀ q, u q ≤ C + 1) ∧ ∀ q : ℝ × ℝ, q.2 ≤ 0 → u q = 0}
  have ev : ∀ q : ℝ × ℝ, Continuous fun u : BoundedContinuousFunction (ℝ × ℝ) ℝ => u q := fun q =>
    BoundedContinuousFunction.continuous_eval_const (x := q)
  have Scl : IsClosed S := by
    have e : S = (⋂ q, {u : BoundedContinuousFunction (ℝ × ℝ) ℝ | 0 ≤ u q}) ∩ ((⋂ q, {u | u q ≤ C + 1}) ∩
        ⋂ q : ℝ × ℝ, ⋂ _ : q.2 ≤ 0, {u | u q = 0}) := by
      ext u; simp only [S, mem_inter_iff, mem_iInter, mem_setOf_eq]
    rw [e]
    exact (isClosed_iInter fun q => isClosed_le continuous_const (ev q)).inter
      ((isClosed_iInter fun q => isClosed_le (ev q) continuous_const).inter
        (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_eq (ev q) continuous_const))
  -- 積分の範囲
  have G : ∀ u : S, Continuous fun q : ℝ × ℝ => cur u.1 q.1 q.2 := fun u => cur_continuous u.1
  have box : ∀ (u : S) (e s : ℝ), 0 ≤ s → s ≤ T →
      (0 ≤ I2 (cur u.1) e s ∧ I2 (cur u.1) e s ≤ R) ∧
      (0 ≤ I1 (cur u.1) e s ∧ I1 (cur u.1) e s ≤ R) := by
    intro u e s hs hsT
    have z : Continuous fun q : ℝ × ℝ => (fun _ _ : ℝ => (0 : ℝ)) q.1 q.2 := continuous_const
    have b : ∀ t, 0 ≤ t → t ≤ T → |cur u.1 e t - (fun _ _ : ℝ => (0 : ℝ)) e t| ≤ C + 1 := fun t _ _ => by
      show |u.1 (e, t) - 0| ≤ C + 1
      rw [sub_zero, abs_of_nonneg (u.2.1 _)]; exact u.2.2.1 _
    have z1 : ∀ s, I1 (fun _ _ : ℝ => (0 : ℝ)) e s = 0 := fun s => by simp [I1]
    have z2 : ∀ s, I2 (fun _ _ : ℝ => (0 : ℝ)) e s = 0 := fun s => by simp [I2, I1]
    have k1 := I1_sub (g := cur u.1) (g' := fun _ _ => 0) (G u) z (e := e) (by linarith : 0 ≤ C + 1) hs hsT b
    have k2 := I2_sub (g := cur u.1) (g' := fun _ _ => 0) (G u) z (e := e) (by linarith : 0 ≤ C + 1) hs hsT b
    rw [z1, sub_zero] at k1
    rw [z2, sub_zero] at k2
    have n1 : ∀ t, 0 ≤ t → 0 ≤ I1 (cur u.1) e t := fun t ht => I1_nonneg (fun t => u.2.1 _) ht
    have n2 : 0 ≤ I2 (cur u.1) e s := intervalIntegral.integral_nonneg hs fun t ht => n1 t ht.1
    have : (C + 1) * T ≤ R := by rw [hR]; exact le_mul_of_one_le_right (by positivity) hT
    exact ⟨⟨n2, by rw [hR]; exact (le_abs_self _).trans k2⟩, n1 s hs, ((le_abs_self _).trans k1).trans this⟩
  -- 右辺
  let F : S → ℝ × ℝ → ℝ := fun u q => h q.2 + c q.1 ^ 2 *
    N (c q.1) q.2 (I2 (cur u.1) q.1 q.2) (I1 (cur u.1) q.1 q.2)
  have Fc : ∀ u, Continuous (F u) := fun u =>
    (hh.comp continuous_snd).add (((cc.comp continuous_fst).pow 2).mul
      (hN.comp ((cc.comp continuous_fst).prod_mk (continuous_snd.prod_mk
        ((I2_continuous (g := cur u.1) (G u)).prod_mk (I1_continuous (g := cur u.1) (G u)))))))
  have Fz : ∀ u (q : ℝ × ℝ), q.2 ≤ 0 → F u q = 0 := by
    intro u q hq
    have z : ∀ s ≤ 0, cur u.1 q.1 s = 0 := fun s hs => u.2.2.2 (q.1, s) hs
    simp only [F]
    rw [I2_zero z hq, I1_zero z hq, Nz _ _ hq, hz _ hq]; ring
  have Fb : ∀ u q, h q.2 / 2 ≤ F u q ∧ F u q ≤ C + 1 := by
    intro u q
    have a0 := h0 q.2
    have a1 := hC q.2
    rcases le_total q.2 0 with hq | hq
    · rw [Fz u q hq, hz _ hq]; constructor <;> linarith
    rcases le_total T q.2 with ht | ht
    · simp only [F]; rw [NT _ _ _ _ ht]; constructor <;> linarith
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := box u q.1 q.2 hq ht
    obtain ⟨b1, b2⟩ := NB (c q.1) q.2 _ _ ((c1 _).trans e01) hq ht x0 x1 y0 y1
    simp only [F]
    generalize N (c q.1) q.2 _ _ = n at *
    have p := c2 q.1
    have p0 := sq_nonneg (c q.1)
    generalize c q.1 ^ 2 = d at *
    have q1 : d * B ≤ 1 / 2 := (mul_le_mul_of_nonneg_right p hB).trans eB
    have q2 := mul_le_mul_of_nonneg_left b2 p0
    have q3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) p0
    have q4 := mul_le_mul_of_nonneg_right q1 a0
    constructor <;> nlinarith
  let Φ : S → S := fun u => ⟨BoundedContinuousFunction.ofNormedAddCommGroup (F u) (Fc u) (C + 1) fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((div_nonneg (h0 q.2) zero_le_two).trans (Fb u q).1)]
      exact (Fb u q).2,
    fun q => le_trans (div_nonneg (h0 q.2) zero_le_two) (Fb u q).1, fun q => (Fb u q).2, fun q hq => Fz u q hq⟩
  have Φe : ∀ u q, (Φ u).1 q = F u q := fun _ _ => rfl
  haveI : CompleteSpace S := Scl.completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, fun _ => le_rfl, fun _ => by simpa using by linarith, fun _ _ => rfl⟩⟩
  have K : ContractingWith (1 / 2) Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    have D0 : 0 ≤ dist u w := dist_nonneg
    have e12 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [e12]
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun q => ?_
    rw [Φe, Φe, Real.dist_eq]
    rcases le_total q.2 0 with hq | hq
    · rw [Fz u q hq, Fz w q hq, sub_zero, abs_zero]; positivity
    rcases le_total T q.2 with ht | ht
    · simp only [F]; rw [NT _ _ _ _ ht, NT _ _ _ _ ht, sub_self, abs_zero]; positivity
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := box u q.1 q.2 hq ht
    obtain ⟨⟨x0', x1'⟩, y0', y1'⟩ := box w q.1 q.2 hq ht
    have n := NL (c q.1) q.2 _ _ _ _ ((c1 _).trans e01) hq ht x0 x1 y0 y1 x0' x1' y0' y1'
    have b : ∀ t, 0 ≤ t → t ≤ T → |cur u.1 q.1 t - cur w.1 q.1 t| ≤ dist u w := fun t _ _ => by
      show |u.1 (q.1, t) - w.1 (q.1, t)| ≤ _
      rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := w.1) _
    have k1 := I1_sub (G u) (G w) (e := q.1) D0 hq ht b
    have k2 := I2_sub (G u) (G w) (e := q.1) D0 hq ht b
    simp only [F]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (c q.1))]
    have n' := n.trans (mul_le_mul_of_nonneg_left (add_le_add k2 k1) hL)
    refine (mul_le_mul (c2 q.1) n' (abs_nonneg _) (sq_nonneg _)).trans ?_
    calc e0 ^ 2 * (L * (dist u w * T * T + dist u w * T)) = e0 ^ 2 * (L * (T * T + T)) * dist u w := by ring
      _ ≤ 1 / 2 * dist u w := mul_le_mul_of_nonneg_right eL D0
  obtain ⟨u, hu⟩ : ∃ u, Φ u = u := ⟨_, K.fixedPoint_isFixedPt⟩
  have ue : ∀ q, u.1 q = F u q := fun q => by rw [← Φe, hu]
  refine ⟨e0, e0p, e01, cur u.1, G u, fun e s => ?_, fun e s => u.2.2.1 _, fun e s hs => u.2.2.2 (e, s) hs,
    fun e he s => ?_⟩
  · show _ ≤ u.1 (e, s); rw [ue]; exact (Fb u (e, s)).1
  · show u.1 (e, s) = _
    rw [ue]; simp only [F]; rw [c3 e he]

end CFT.SmoothJunction
