/-
  首と帽子の滑らかなつなぎ目、1 段目:拘束を F = (dr/dl)² の一次の式として解く

  切り口の計量 Λ(x)²dx² + r(x)²dΩ²、ゲージ場 W(x)、時間対称、電場なし、G = 1。dl = Λdx として、拘束は
    r r_ll + (r_l² − 1)/2 + ℓ² W_l² + ℓ²(1 − W²)²/(2r²) = 0
  r' < 0 の所で F = r_l² > 0 とおき、Y = rF とすると、拘束は Y の一次の式になる:
    Y' = −(2ℓ²W'²/(r r')) Y + r'(1 − ℓ²(1 − W²)²/r²)

  定理:
    * constr_of_linear:Y = rF がこの式をみたせば、Λ = −r'/√F は拘束をみたす
    * linY_hasDeriv、linY_continuous:Y' = aY + b の解の公式と、パラメータ λ と x についての連続性
    * linY_contDiff:a、b が C^∞ なら Y も C^∞
    * shoot:終点での値は λ について連続なので、値が符号を変えれば、目標の値をちょうどとる λ がある

  断り:つなぎ目の存在はまだ示していない(a、b の具体形と、符号が変わることは次の段)。時間発展は扱わない。
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-! ### 拘束 -/

/-- 点 x での拘束。p = r'/Λ は単位の長さあたりの r の変化。微分は実際の微分 -/
def Constr (l : ℝ) (Lam r W : ℝ → ℝ) (x : ℝ) : Prop :=
  r x * (deriv (fun y => deriv r y / Lam y) x / Lam x) + ((deriv r x / Lam x) ^ 2 - 1) / 2
    + l ^ 2 * (deriv W x / Lam x) ^ 2 + l ^ 2 * (1 - W x ^ 2) ^ 2 / (2 * r x ^ 2) = 0

/-- 一次の式の解から、拘束をみたす Λ ができる(r' < 0 の開いた範囲) -/
theorem constr_of_linear {l : ℝ} {r r1 W Y : ℝ → ℝ} {W1 : ℝ} {x : ℝ}
    (hr : ∀ᶠ y in 𝓝 x, HasDerivAt r (r1 y) y) (h1 : r1 x < 0) (r0 : 0 < r x) (Y0 : 0 < Y x)
    (c1 : ContinuousAt r1 x) (hW : HasDerivAt W W1 x)
    (hY : HasDerivAt Y (-(2 * l ^ 2 * W1 ^ 2 / (r x * r1 x)) * Y x
      + r1 x * (1 - l ^ 2 * (1 - W x ^ 2) ^ 2 / r x ^ 2)) x) :
    Constr l (fun y => -r1 y / √(Y y / r y)) r W x := by
  have hrx := hr.self_of_nhds
  have F0 : 0 < Y x / r x := div_pos Y0 r0
  have cY := hY.continuousAt
  have cr := hrx.continuousAt
  have e1 : ∀ᶠ y in 𝓝 x, r1 y < 0 := c1.eventually_lt continuousAt_const h1
  have e2 : ∀ᶠ y in 𝓝 x, 0 < Y y / r y := (cY.div cr r0.ne').eventually (lt_mem_nhds F0)
  have ep : (fun y => deriv r y / (-r1 y / √(Y y / r y))) =ᶠ[𝓝 x] fun y => -√(Y y / r y) := by
    filter_upwards [hr, e1, e2] with y a b c
    have b' := b.ne
    have c' := (Real.sqrt_pos.mpr c).ne'
    rw [a.deriv, div_eq_iff (div_ne_zero (neg_ne_zero.mpr b') c')]
    generalize √(Y y / r y) = s at *
    field_simp
  have dF := hY.div hrx r0.ne'
  have dS := (dF.sqrt F0.ne').neg
  have S0 := Real.sqrt_pos.mpr F0
  have S2 : √(Y x / r x) ^ 2 = Y x / r x := Real.sq_sqrt F0.le
  unfold Constr
  rw [ep.deriv_eq, dS.deriv, hW.deriv, hrx.deriv]
  beta_reduce
  have eY : Y x = r x * √(Y x / r x) ^ 2 := by rw [S2]; field_simp
  generalize √(Y x / r x) = s at *
  rw [eY]
  have h1' := h1.ne
  have r0' := r0.ne'
  have s' := S0.ne'
  field_simp; ring

/-! ### 一次の式の解 -/

variable (a b : ℝ → ℝ → ℝ) (t1 y1 : ℝ)

/-- ∫ a -/
noncomputable def linA (p t : ℝ) : ℝ := ∫ s in t1..t, a p s

/-- Y' = aY + b、Y(t₁) = y₁ の解(p はパラメータ) -/
noncomputable def linY (p t : ℝ) : ℝ :=
  Real.exp (linA a t1 p t) * (y1 + ∫ s in t1..t, Real.exp (-linA a t1 p s) * b p s)

variable {a b}

theorem linA_continuous (ha : Continuous fun q : ℝ × ℝ => a q.1 q.2) :
    Continuous fun q : ℝ × ℝ => linA a t1 q.1 q.2 := by
  have h : Continuous (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) => a q.1 s) :=
    ha.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_snd

theorem linY_continuous (ha : Continuous fun q : ℝ × ℝ => a q.1 q.2) (hb : Continuous fun q : ℝ × ℝ => b q.1 q.2) :
    Continuous fun q : ℝ × ℝ => linY a b t1 y1 q.1 q.2 := by
  have hA := linA_continuous (a := a) t1 ha
  unfold linY
  generalize linA a t1 = A at hA ⊢
  have g : Continuous fun q : ℝ × ℝ => Real.exp (-A q.1 q.2) * b q.1 q.2 :=
    (Real.continuous_exp.comp hA.neg).mul hb
  have k : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2) :=
    (continuous_fst.comp continuous_fst).prod_mk continuous_snd
  have h : Continuous (Function.uncurry fun (q : ℝ × ℝ) (s : ℝ) => Real.exp (-A q.1 s) * b q.1 s) :=
    Continuous.comp (g := fun q : ℝ × ℝ => Real.exp (-A q.1 q.2) * b q.1 q.2) g k
  have hI : Continuous fun q : ℝ × ℝ => ∫ s in t1..q.2, Real.exp (-A q.1 s) * b q.1 s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) (s : ℝ) => Real.exp (-A q.1 s) * b q.1 s) h continuous_snd
  exact (Real.continuous_exp.comp hA).mul (continuous_const.add hI)

theorem linY_start (p : ℝ) : linY a b t1 y1 p t1 = y1 := by simp [linY, linA]

theorem linA_hasDeriv {p : ℝ} (ha : Continuous (a p)) (t : ℝ) : HasDerivAt (linA a t1 p) (a p t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

theorem linY_hasDeriv {p : ℝ} (ha : Continuous (a p)) (hb : Continuous (b p)) (t : ℝ) :
    HasDerivAt (linY a b t1 y1 p) (a p t * linY a b t1 y1 p t + b p t) t := by
  have hA := linA_hasDeriv t1 ha
  have cA : Continuous (linA a t1 p) := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have g : Continuous fun s => Real.exp (-linA a t1 p s) * b p s := (Real.continuous_exp.comp cA.neg).mul hb
  have hI : HasDerivAt (fun t => ∫ s in t1..t, Real.exp (-linA a t1 p s) * b p s) (Real.exp (-linA a t1 p t) * b p t) t :=
    intervalIntegral.integral_hasDerivAt_right (g.intervalIntegrable _ _) (g.stronglyMeasurableAtFilter _ _) g.continuousAt
  refine ((hA t).exp.mul (hI.const_add y1)).congr_deriv ?_
  have e : Real.exp (linA a t1 p t) * Real.exp (-linA a t1 p t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold linY
  linear_combination b p t * e

theorem linY_contDiff {p : ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) (a p)) (hb : ContDiff ℝ (⊤ : ℕ∞) (b p)) :
    ContDiff ℝ (⊤ : ℕ∞) (linY a b t1 y1 p) := by
  have h := linY_hasDeriv (a := a) (b := b) t1 y1 (p := p) ha.continuous hb.continuous
  refine contDiff_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
  | succ n ih =>
    have e : deriv (linY a b t1 y1 p) = fun t => a p t * linY a b t1 y1 p t + b p t := funext fun t => (h t).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine (contDiff_succ_iff_deriv (n := (n : WithTop ℕ∞))).mpr
      ⟨fun t => (h t).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    rw [e]
    exact ((contDiff_infty.mp ha n).mul ih).add (contDiff_infty.mp hb n)

/-- 終点の値が目標をまたげば、ちょうど目標になるパラメータがある -/
theorem shoot (ha : Continuous fun q : ℝ × ℝ => a q.1 q.2) (hb : Continuous fun q : ℝ × ℝ => b q.1 q.2)
    {p0 p1 t2 y2 : ℝ} (hp : p0 ≤ p1) (h0 : linY a b t1 y1 p0 t2 ≤ y2) (h1 : y2 ≤ linY a b t1 y1 p1 t2) :
    ∃ p ∈ Icc p0 p1, linY a b t1 y1 p t2 = y2 := by
  have c : Continuous fun p => linY a b t1 y1 p t2 :=
    (linY_continuous (a := a) (b := b) t1 y1 ha hb).comp
      (g := fun q : ℝ × ℝ => linY a b t1 y1 q.1 q.2) (f := fun p : ℝ => (p, t2)) (continuous_id.prod_mk continuous_const)
  exact intermediate_value_Icc hp c.continuousOn ⟨h0, h1⟩

end CFT.SmoothJunction
