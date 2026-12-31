/-
  首と帽子の滑らかなつなぎ目、4 段目:小さい e > 0 でも、ちょうど帽子の値に着くこぶの大きさ λ がある

  出発の解 ξ(exists_start、T = m + 2)から r = 1 − e²ξ とし、W = −e·w、r(dr/dl)² = e²Z とおくと、拘束は
    Z' = a Z + b、 a = 2w'²/(rξ')、 b = −e² ξ'(w² − ξ)(r + 1 − e²w²)/r²
  w は出発の ω から帽子の値 q = √(ξ(1 + r)) = √(2ξ − e²ξ²) へつなぎ、こぶ λχ(1 − χ) を足したもの。
  s = 1 で Z = rξ'²(出発の解の値)から始め、s = 1 + m で帽子の値 rq² に着けばよい。

  係数は s ∈ [1/2, m + 3/2] の外では端の値で止めて、全体で連続にしてある(滑らかさはこの区間の中で見る)。

  定理:
    * ZZ_continuous:Z は (e, λ, s) について連続
    * ZZ_limit:e = 0 では、終点の値は V(1)² exp E(λ)(SmoothJunctionLimit の値)
    * exists_shoot:ある e₁ > 0 があり、|e| < e₁ のどの e にも、終点の値がちょうど rq² になる λ ∈ (0, L) がある。
      そのとき [1/2, m + 3/2] の上で Z ≥ c > 0(m、L、c は e によらない)

  断り:上の Z の式が拘束と同じであること、q'、w' と書いた式が q、w の微分であることは、このファイルでは
  定理にしていない。両端で厳密な首・帽子と一致することと、つないだ全体が拘束をみたし C^∞ であることとともに、次の段。
-/
import CFT.Junction.SmoothJunctionLimit
import Mathlib.Topology.Compactness.Compact

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-- exists_start の結論:g = ξ'' は、|e| ≤ e₀、s ≤ T で出発の解 -/
def IsStart (T e0 : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  (Continuous fun q : ℝ × ℝ => g q.1 q.2) ∧
    (∀ e s, st s ^ 2 / 2 ≤ g e s ∧ g e s ≤ 2) ∧ (∀ e, ∀ s ≤ 0, g e s = 0) ∧ (∀ s, g 0 s = st s ^ 2) ∧
    ∀ e, |e| ≤ e0 → ∀ s ≤ T, 1 / 2 ≤ 1 - e ^ 2 * I2 g e s ∧
      (1 - e ^ 2 * I2 g e s) * g e s = st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2
        + ((1 - e ^ 2 * om s ^ 2) ^ 2 / (1 - e ^ 2 * I2 g e s) ^ 2 - 1) / 2

theorem exists_isStart {T : ℝ} (hT : 1 ≤ T) : ∃ e0, 0 < e0 ∧ e0 ≤ 1 ∧ ∃ g, IsStart T e0 g := exists_start hT

section

variable (m : ℝ) (g : ℝ → ℝ → ℝ)

/-- r(1/2 で止めたもの。|e| ≤ e₀、s ≤ T では 1 − e²ξ に等しい) -/
noncomputable def rE (e s : ℝ) : ℝ := rr e (I2 g e s)

/-- 帽子の値 q = √(ξ(1 + r)) -/
noncomputable def qE (e s : ℝ) : ℝ := √(I2 g e s * (1 + rE g e s))

/-- その微分 ξ'r/q -/
noncomputable def qE' (e s : ℝ) : ℝ := I1 g e s * rE g e s / qE g e s

/-- つなぎの w -/
noncomputable def wE (e k s : ℝ) : ℝ := ww m (qE g e) k s

/-- つなぎの w' -/
noncomputable def wE' (e k s : ℝ) : ℝ := ww' m (qE g e) (qE' g e) k s

/-- 係数 a -/
noncomputable def aE (e k s : ℝ) : ℝ := 2 * wE' m g e k s ^ 2 / (rE g e s * I1 g e s)

/-- 係数 b -/
noncomputable def bE (e k s : ℝ) : ℝ :=
  -(e ^ 2 * I1 g e s * (wE m g e k s ^ 2 - I2 g e s) * (rE g e s + 1 - e ^ 2 * wE m g e k s ^ 2) / rE g e s ^ 2)

/-- s を [1/2, m + 3/2] に止める -/
noncomputable def cl (s : ℝ) : ℝ := max (1 / 2) (min s (m + 3 / 2))

/-- 始まりの値 Z(1) = rξ'² -/
noncomputable def Z1 (e : ℝ) : ℝ := rE g e 1 * I1 g e 1 ^ 2

/-- 止めた係数 a、p = (e, λ) -/
noncomputable def aC (p : ℝ × ℝ) (s : ℝ) : ℝ := aE m g p.1 p.2 (cl m s)

/-- 止めた係数 b、p = (e, λ) -/
noncomputable def bC (p : ℝ × ℝ) (s : ℝ) : ℝ := bE m g p.1 p.2 (cl m s)

/-- Z:p = (e, λ) -/
noncomputable def ZZ (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  linY (aC m g) (bC m g) 1 (Z1 g p.1) p s

/-- 終点の目標 rq² = rξ(1 + r) -/
noncomputable def Zt (e s : ℝ) : ℝ := rE g e s * (I2 g e s * (1 + rE g e s))

end

variable {m T e0 : ℝ} {g : ℝ → ℝ → ℝ}

/-- s を止めて e について連続 -/
theorem slice1 {f : ℝ → ℝ → ℝ} (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2) (s : ℝ) : Continuous fun e => f e s :=
  Continuous.comp (g := fun q : ℝ × ℝ => f q.1 q.2) (f := fun e : ℝ => (e, s)) hf (continuous_id.prod_mk continuous_const)

/-- 連続な F(e, λ, s) に連続な関数を代入する -/
theorem sub3 {Y : Type*} [TopologicalSpace Y] {F : ℝ × ℝ → ℝ → ℝ} (hF : Continuous fun z : (ℝ × ℝ) × ℝ => F z.1 z.2)
    {u v w : Y → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) : Continuous fun y => F (u y, v y) (w y) :=
  Continuous.comp (g := fun z : (ℝ × ℝ) × ℝ => F z.1 z.2) (f := fun y => ((u y, v y), w y)) hF
    ((hu.prod_mk hv).prod_mk hw)

theorem cl_continuous : Continuous (cl m) := continuous_const.max (continuous_id.min continuous_const)
theorem cl_pos (s : ℝ) : 0 < cl m s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem cl_eq {s : ℝ} (h : s ∈ Icc (1 / 2) (m + 3 / 2)) : cl m s = s := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

theorem rE_pos (e s : ℝ) : 0 < rE g e s := lt_of_lt_of_le (by norm_num) (rr_ge e (I2 g e s))

namespace IsStart

variable (H : IsStart T e0 g)
include H

theorem gpos (e : ℝ) {t : ℝ} (ht : 0 < t) : 0 < g e t :=
  lt_of_lt_of_le (div_pos (pow_pos (st_pos ht) 2) two_pos) (H.2.1 e t).1

theorem v_pos (e : ℝ) {s : ℝ} (h : 0 < s) : 0 < I1 g e s := I1_pos H.1 (fun _ ht => H.gpos e ht) h
theorem x_pos (e : ℝ) {s : ℝ} (h : 0 < s) : 0 < I2 g e s := I2_pos H.1 (fun _ ht => H.gpos e ht) h
theorem q_pos (e : ℝ) {s : ℝ} (h : 0 < s) : 0 < qE g e s :=
  Real.sqrt_pos.mpr (mul_pos (H.x_pos e h) (by linarith [rE_pos (g := g) e s]))

theorem r_continuous : Continuous fun q : ℝ × ℝ => rE g q.1 q.2 :=
  continuous_const.max (continuous_const.sub ((continuous_fst.pow 2).mul (I2_continuous H.1)))

theorem q_continuous : Continuous fun q : ℝ × ℝ => qE g q.1 q.2 :=
  ((I2_continuous H.1).mul (continuous_const.add H.r_continuous)).sqrt

/-! ### e = 0 -/

theorem v0 (s : ℝ) : I1 g 0 s = V s := by simp only [V, I1, G0, H.2.2.2.1]
theorem x0 (s : ℝ) : I2 g 0 s = X s := by
  have h : I1 g 0 = I1 G0 0 := funext fun s => H.v0 s
  show ∫ t in (0 : ℝ)..s, I1 g 0 t = ∫ t in (0 : ℝ)..s, I1 G0 0 t
  rw [h]

theorem r0 (s : ℝ) : rE g 0 s = 1 := by
  unfold rE rr
  rw [max_eq_right] <;> norm_num

theorem q0 : qE g 0 = Q := funext fun s => by
  unfold qE Q; rw [H.r0, H.x0]; congr 1; ring

theorem w0 (k s : ℝ) : wE' m g 0 k s = wL m k s := by
  have h : qE' g 0 = fun s => V s / Q s := funext fun s => by
    unfold qE'; rw [H.r0, H.v0, H.q0, mul_one]
  unfold wE' wL; rw [H.q0, h]

theorem a0 (k s : ℝ) : aE m g 0 k s = 2 * wL m k s ^ 2 / V s := by
  unfold aE; rw [H.w0, H.r0, H.v0, one_mul]

theorem b0 (k s : ℝ) : bE m g 0 k s = 0 := by simp [bE]

theorem Zt0 (s : ℝ) : Zt g 0 s = 2 * X s := by
  unfold Zt; rw [H.r0, H.x0]; ring

theorem Z10 : Z1 g 0 = V 1 ^ 2 := by unfold Z1; rw [H.r0, H.v0, one_mul]

/-- e = 0 での終点の値 -/
theorem ZZ_limit (hm : 0 < m) (k : ℝ) : ZZ m g (0, k) (1 + m) = V 1 ^ 2 * Real.exp (E m k) := by
  unfold ZZ
  have hb : ∀ t, bC m g (0, k) t = 0 := fun t => H.b0 k _
  rw [linY_of_b_zero 1 _ hb, show Z1 g (0, k).1 = V 1 ^ 2 from H.Z10, mul_comm]
  congr 2
  unfold linA E
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (by linarith)] at hs
  show aE m g 0 k (cl m s) = _
  rw [cl_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩, H.a0]

theorem ZZ_zero_pos (k s : ℝ) : 0 < ZZ m g (0, k) s :=
  have hb : ∀ t, bC m g (0, k) t = 0 := fun t => H.b0 k _
  have h : 0 < Z1 g 0 := by rw [H.Z10]; exact pow_pos (V_pos zero_lt_one) 2
  linY_pos_of_b_zero (a := aC m g) (b := bC m g) (p := (0, k)) 1 (Z1 g 0) hb h s

/-! ### 連続性 -/

/-- 係数の連続性のための、(e, λ, s) ↦ (e, 止めた s) -/
theorem comp_cl {f : ℝ → ℝ → ℝ} (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2) :
    Continuous fun z : (ℝ × ℝ) × ℝ => f z.1.1 (cl m z.2) :=
  hf.comp ((continuous_fst.comp continuous_fst).prod_mk (cl_continuous.comp continuous_snd))

theorem w_continuous : Continuous fun z : (ℝ × ℝ) × ℝ => wE m g z.1.1 z.1.2 (cl m z.2) := by
  have c : Continuous fun z : (ℝ × ℝ) × ℝ => ch m (cl m z.2) := (ch_continuous m).comp (cl_continuous.comp continuous_snd)
  have o : Continuous fun z : (ℝ × ℝ) × ℝ => om (cl m z.2) := om_continuous.comp (cl_continuous.comp continuous_snd)
  have q := H.comp_cl (m := m) H.q_continuous
  have k : Continuous fun z : (ℝ × ℝ) × ℝ => z.1.2 := continuous_snd.comp continuous_fst
  exact (((continuous_const.sub c).mul o).add (c.mul q)).add (k.mul (c.mul (continuous_const.sub c)))

theorem w'_continuous : Continuous fun z : (ℝ × ℝ) × ℝ => wE' m g z.1.1 z.1.2 (cl m z.2) := by
  have c : Continuous fun z : (ℝ × ℝ) × ℝ => ch m (cl m z.2) := (ch_continuous m).comp (cl_continuous.comp continuous_snd)
  have c' : Continuous fun z : (ℝ × ℝ) × ℝ => ch' m (cl m z.2) := (ch'_continuous m).comp (cl_continuous.comp continuous_snd)
  have o : Continuous fun z : (ℝ × ℝ) × ℝ => om (cl m z.2) := om_continuous.comp (cl_continuous.comp continuous_snd)
  have t : Continuous fun z : (ℝ × ℝ) × ℝ => st (cl m z.2) := st_continuous.comp (cl_continuous.comp continuous_snd)
  have q := H.comp_cl (m := m) H.q_continuous
  have q' : Continuous fun z : (ℝ × ℝ) × ℝ => qE' g z.1.1 (cl m z.2) :=
    ((H.comp_cl (m := m) (I1_continuous H.1)).mul (H.comp_cl H.r_continuous)).div q fun z =>
      (H.q_pos _ (cl_pos _)).ne'
  have k : Continuous fun z : (ℝ × ℝ) × ℝ => z.1.2 := continuous_snd.comp continuous_fst
  exact ((((continuous_const.sub c).mul t).add (c.mul q')).sub (c'.mul (o.sub q))).add
    (k.mul (c'.mul (continuous_const.sub (continuous_const.mul c))))

theorem a_continuous : Continuous fun z : (ℝ × ℝ) × ℝ => aE m g z.1.1 z.1.2 (cl m z.2) :=
  (continuous_const.mul (H.w'_continuous.pow 2)).div
    ((H.comp_cl H.r_continuous).mul (H.comp_cl (I1_continuous H.1))) fun _ =>
      (mul_pos (rE_pos _ _) (H.v_pos _ (cl_pos _))).ne'

theorem b_continuous : Continuous fun z : (ℝ × ℝ) × ℝ => bE m g z.1.1 z.1.2 (cl m z.2) := by
  have e : Continuous fun z : (ℝ × ℝ) × ℝ => z.1.1 := continuous_fst.comp continuous_fst
  have w := H.w_continuous (m := m)
  have r := H.comp_cl (m := m) H.r_continuous
  have v := H.comp_cl (m := m) (I1_continuous H.1)
  have x := H.comp_cl (m := m) (I2_continuous H.1)
  exact ((((((e.pow 2).mul v).mul ((w.pow 2).sub x)).mul
    ((r.add continuous_const).sub ((e.pow 2).mul (w.pow 2)))).div (r.pow 2) fun _ =>
      (pow_pos (rE_pos _ _) 2).ne')).neg

theorem Z1_continuous : Continuous (Z1 g) :=
  (slice1 H.r_continuous 1).mul ((slice1 (I1_continuous H.1) 1).pow 2)

theorem Zt_continuous (s : ℝ) : Continuous fun e => Zt g e s := by
  have r : Continuous fun e => rE g e s := slice1 H.r_continuous s
  have x : Continuous fun e => I2 g e s := slice1 (I2_continuous H.1) s
  exact r.mul (x.mul (continuous_const.add r))

/-- Z は (e, λ, s) について連続 -/
theorem ZZ_continuous : Continuous fun z : (ℝ × ℝ) × ℝ => ZZ m g z.1 z.2 := by
  have a : Continuous fun z : (ℝ × ℝ) × ℝ => aC m g z.1 z.2 := H.a_continuous
  have b : Continuous fun z : (ℝ × ℝ) × ℝ => bC m g z.1 z.2 := H.b_continuous
  have h := linY_continuous (a := aC m g) (b := bC m g) 1 0 a b
  have hA := linA_continuous (a := aC m g) 1 a
  have y : Continuous fun z : (ℝ × ℝ) × ℝ => Z1 g z.1.1 := H.Z1_continuous.comp (continuous_fst.comp continuous_fst)
  have k : (fun z : (ℝ × ℝ) × ℝ => ZZ m g z.1 z.2) = fun z : (ℝ × ℝ) × ℝ =>
      linY (aC m g) (bC m g) 1 0 z.1 z.2 + Real.exp (linA (aC m g) 1 z.1 z.2) * Z1 g z.1.1 := by
    funext z; unfold ZZ linY; ring
  rw [k]
  exact h.add ((Real.continuous_exp.comp hA).mul y)

theorem aC_continuous (p : ℝ × ℝ) : Continuous (aC m g p) := by
  have h : Continuous fun z : (ℝ × ℝ) × ℝ => aC m g z.1 z.2 := H.a_continuous
  exact h.comp (f := fun s : ℝ => (p, s)) (continuous_const.prod_mk continuous_id)

theorem bC_continuous (p : ℝ × ℝ) : Continuous (bC m g p) := by
  have h : Continuous fun z : (ℝ × ℝ) × ℝ => bC m g z.1 z.2 := H.b_continuous
  exact h.comp (f := fun s : ℝ => (p, s)) (continuous_const.prod_mk continuous_id)

theorem ZZ_hasDeriv (p : ℝ × ℝ) {s : ℝ} (h : s ∈ Icc (1 / 2) (m + 3 / 2)) :
    HasDerivAt (ZZ m g p) (aE m g p.1 p.2 s * ZZ m g p s + bE m g p.1 p.2 s) s := by
  have k := linY_hasDeriv (a := aC m g) (b := bC m g) 1 (Z1 g p.1) (p := p) (H.aC_continuous p) (H.bC_continuous p) s
  rw [show aC m g p s = aE m g p.1 p.2 s by unfold aC; rw [cl_eq h],
    show bC m g p s = bE m g p.1 p.2 s by unfold bC; rw [cl_eq h]] at k
  exact k

theorem ZZ_one (p : ℝ × ℝ) : ZZ m g p 1 = Z1 g p.1 := linY_start _ _ _

end IsStart

/-- 小さい e で、終点の値がちょうど帽子の値になる λ がある -/
theorem exists_shoot : ∃ m L c e1 : ℝ, 1 ≤ m ∧ 0 < L ∧ 0 < c ∧ 0 < e1 ∧ ∃ g, IsStart (m + 2) e1 g ∧
    ∀ e, |e| < e1 → ∃ k, 0 < k ∧ k < L ∧ ZZ m g (e, k) (1 + m) = Zt g e (1 + m) ∧
      ∀ s ∈ Icc (1 / 2) (m + 3 / 2), c ≤ ZZ m g (e, k) s := by
  obtain ⟨m, hm, lo, L, L0, hi, -⟩ := limit_shoot
  have m0 : 0 < m := by linarith
  obtain ⟨e0, e0p, -, g, H⟩ := exists_isStart (T := m + 2) (by linarith)
  have cZ := H.ZZ_continuous (m := m)
  have ce : ∀ k s, Continuous fun e => ZZ m g (e, k) s := fun k s =>
    sub3 (F := ZZ m g) cZ (u := fun e : ℝ => e) (v := fun _ => k) (w := fun _ => s) continuous_id continuous_const continuous_const
  have ct := H.Zt_continuous (1 + m)
  -- 両端の不等式
  have p1 : ∀ᶠ e in 𝓝 (0 : ℝ), ZZ m g (e, 0) (1 + m) < Zt g e (1 + m) :=
    (ce 0 _).continuousAt.eventually_lt ct.continuousAt (by
      show ZZ m g (0, 0) (1 + m) < Zt g 0 (1 + m)
      rw [H.ZZ_limit m0, H.Zt0]; exact lo)
  have p2 : ∀ᶠ e in 𝓝 (0 : ℝ), Zt g e (1 + m) < ZZ m g (e, L) (1 + m) :=
    ct.continuousAt.eventually_lt (ce L _).continuousAt (by
      show Zt g 0 (1 + m) < ZZ m g (0, L) (1 + m)
      rw [H.ZZ_limit m0, H.Zt0]; exact hi)
  -- 途中の正値:e = 0 での最小値の半分を下界にとる
  obtain ⟨c, c0, hc⟩ : ∃ c, 0 < c ∧ ∀ y ∈ Icc (0 : ℝ) L ×ˢ Icc (1 / 2 : ℝ) (m + 3 / 2), c < ZZ m g (0, y.1) y.2 := by
    have c1 : Continuous fun y : ℝ × ℝ => ZZ m g (0, y.1) y.2 :=
      sub3 (F := ZZ m g) cZ (u := fun _ : ℝ × ℝ => 0) (v := fun y => y.1) (w := fun y => y.2)
        continuous_const continuous_fst continuous_snd
    have ne : (Icc (0 : ℝ) L ×ˢ Icc (1 / 2 : ℝ) (m + 3 / 2)).Nonempty :=
      ⟨(0, 1), ⟨le_rfl, L0.le⟩, by norm_num, by show (1 : ℝ) ≤ m + 3 / 2; linarith⟩
    obtain ⟨y0, -, hy0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ne c1.continuousOn
    have p := H.ZZ_zero_pos (m := m) y0.1 y0.2
    exact ⟨ZZ m g (0, y0.1) y0.2 / 2, half_pos p, fun y hy => (half_lt_self p).trans_le (hy0 hy)⟩
  have p3 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) L ×ˢ Icc (1 / 2 : ℝ) (m + 3 / 2), c < ZZ m g (e, y.1) y.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    have cc : Continuous fun z : ℝ × (ℝ × ℝ) => ZZ m g (z.1, z.2.1) z.2.2 :=
      sub3 (F := ZZ m g) cZ (u := fun z : ℝ × (ℝ × ℝ) => z.1) (v := fun z => z.2.1) (w := fun z => z.2.2)
        continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    exact cc.continuousAt.eventually (lt_mem_nhds (hc y hy))
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.mp (p1.and (p2.and p3))
  refine ⟨m, L, c, min e0 d, hm, L0, c0, lt_min e0p d0, g,
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun e he => H.2.2.2.2 e (he.trans (min_le_left _ _))⟩, fun e he => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hd (y := e) (by rw [Real.dist_eq, sub_zero]; exact he.trans_le (min_le_right _ _))
  have ck : Continuous fun k => ZZ m g (e, k) (1 + m) :=
    sub3 (F := ZZ m g) cZ (u := fun _ : ℝ => e) (v := fun k => k) (w := fun _ => 1 + m) continuous_const continuous_id continuous_const
  obtain ⟨k, hk, ek⟩ := intermediate_value_Ioo L0.le ck.continuousOn ⟨q1, q2⟩
  exact ⟨k, hk.1, hk.2, ek, fun s hs => (q3 (k, s) ⟨⟨hk.1.le, hk.2.le⟩, hs⟩).le⟩

end CFT.SmoothJunction
