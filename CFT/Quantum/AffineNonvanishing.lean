/-
  VI.6 の段 4：P ≠ 0。

  V_μ(u) = e^{iμu}V(u) も、同じ T(t) で要請 (P1)(P2) をみたす（`twist`）。
  H ≠ 0 なら、ある μ で P_μ ≠ 0（`exists_P_ne_zero`）：すべての μ で P_μ = 0 なら、u ↦ ⟨x, B V(u) B y⟩ の Fourier 変換が 0 で、
  反転公式から B² = 0、よって B = 0、T(1) = T(2)。これは t → ∞ で T(t) → 0 かつ T(0) = 1 に反する。
-/
import CFT.Quantum.AffineReproducing
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

/-- 位相 e^{iμu}（定義） -/
noncomputable def ph (μ u : ℝ) : ℂ := Complex.exp ((μ * u : ℝ) * Complex.I)

theorem ph_norm (μ u : ℝ) : ‖ph μ u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ph_add (μ u v : ℝ) : ph μ (u + v) = ph μ u * ph μ v := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ph_zero (μ : ℝ) : ph μ 0 = 1 := by
  unfold ph
  rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem ph_cont (μ : ℝ) : Continuous (ph μ) := by
  unfold ph
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

/-- 位相をつけた表現（定義） -/
noncomputable def twist (μ : ℝ) : Rep H where
  T := R.T
  V := fun u => ph μ u • R.V u
  T_zero := R.T_zero
  T_add := R.T_add
  T_symm := R.T_symm
  T_le := R.T_le
  T_cont := R.T_cont
  T_lim := R.T_lim
  V_zero := by
    show ph μ 0 • R.V 0 = 1
    rw [ph_zero, one_smul, R.V_zero]
  V_add := fun u v => by
    show ph μ (u + v) • R.V (u + v) = (ph μ u • R.V u) * (ph μ v • R.V v)
    rw [ph_add, R.V_add, smul_mul_smul_comm]
  V_norm := fun u x => by
    show ‖ph μ u • R.V u x‖ = ‖x‖
    rw [norm_smul, ph_norm, one_mul, R.V_norm]
  V_cont := fun x => (ph_cont μ).smul (R.V_cont x)
  comm := fun u t ht => by rw [smul_mul_assoc, R.comm u t ht, mul_smul_comm]

theorem T_one_two {y : H} (h : R.T 2 y = R.T 1 y) : y = 0 := by
  have st : ∀ n : ℕ, R.T ((n : ℝ) + 1) y = R.T 1 y := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_add]
    | succ n ih =>
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc R.T (((n + 1 : ℕ) : ℝ) + 1) y = R.T n (R.T 2 y) := by
            rw [T_mul_apply R n0 two_pos.le]
            congr 2
            push_cast
            ring
        _ = R.T ((n : ℝ) + 1) y := by rw [h, T_mul_apply R n0 zero_le_one]
        _ = R.T 1 y := ih
  have t1 : R.T 1 y = 0 := by
    have l : Tendsto (fun n : ℕ => R.T ((n : ℝ) + 1) y) atTop (𝓝 0) :=
      (R.T_lim y).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simp only [st] at l
    exact tendsto_nhds_unique tendsto_const_nhds l
  have hf : ∀ n : ℕ, R.T ((1 / 2 : ℝ) ^ n) y = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero, t1]
    | succ n ih =>
      have p : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have f := form_eq R p y
      rw [ih, inner_zero_left] at f
      have f' : ‖R.T ((1 / 2 : ℝ) ^ n / 2) y‖ ^ 2 = 0 := (Complex.ofReal_eq_zero.mp f.symm)
      rw [show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 by ring]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp f')
  have c : Tendsto (fun t => R.T t y) (𝓝[≥] 0) (𝓝 (R.T 0 y)) := R.T_cont y 0 left_mem_Ici
  have e : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => by show (0 : ℝ) ≤ (1 / 2) ^ n; positivity⟩
  have g := c.comp e
  rw [R.T_zero] at g
  have g' : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 y) := g.congr hf
  exact tendsto_nhds_unique g' tendsto_const_nhds

/-- 連続で可積分な f のすべての振動積分 ∫ e^{iμu}f(u)du が 0 なら f = 0 -/
theorem zero_of_modes {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (h : ∀ μ, ∫ u, ph μ u * f u = 0) (u : ℝ) : f u = 0 := by
  have F : Real.fourierIntegral f = 0 := funext fun w => by
    rw [Real.fourierIntegral_eq', Pi.zero_apply, ← h (-2 * π * w)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    show Complex.exp (((-2 * π * inner v w : ℝ) : ℂ) * Complex.I) • f v = ph (-2 * π * w) v * f v
    unfold ph
    rw [smul_eq_mul]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    ring_nf
  have inv := fc.fourier_inversion fi (by rw [F]; exact integrable_zero _ _ _)
  rw [← inv, F, Real.fourierIntegralInv_eq']
  simp

variable [CompleteSpace H]

/-- 種類：定理（重）。H ≠ 0 なら、ある μ で P_μ ≠ 0 -/
theorem exists_P_ne_zero [Nontrivial H] : ∃ μ, P (twist R μ) ≠ 0 := by
  by_contra k
  push_neg at k
  have z : ∀ x y : H, (inner x (B R 1 (B R 1 y)) : ℂ) = 0 := fun x y => by
    set f : ℝ → ℂ := fun u => inner x (B R 1 (R.V u (B R 1 y)))
    have fc : Continuous f := Continuous.inner (𝕜 := ℂ) continuous_const (sandwich_cont R y)
    have fi : Integrable f := (P_int R y).const_inner x
    have m : ∀ μ, ∫ u, ph μ u * f u = 0 := fun μ => by
      have a := P_inner (twist R μ) x y
      rw [k μ, ContinuousLinearMap.zero_apply, inner_zero_right] at a
      rw [a]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show ph μ u * inner x (B R 1 (R.V u (B R 1 y))) = inner x (B R 1 (ph μ u • R.V u (B R 1 y)))
      rw [_root_.map_smul, inner_smul_right]
    have f0 := zero_of_modes fc fi m 0
    have f0' : (inner x (B R 1 (R.V 0 (B R 1 y))) : ℂ) = 0 := f0
    rwa [R.V_zero] at f0'
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  refine hy (T_one_two R ?_)
  have b : B R 1 y = 0 := by
    have q := z y y
    rw [← B_symm R zero_le_one, inner_self_eq_zero] at q
    exact q
  have b' : R.T 1 y - R.T (2 * 1) y = 0 := b
  rw [mul_one] at b'
  exact (sub_eq_zero.mp b').symm

end CFT.PhysInner
