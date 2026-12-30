/-
  XV.13 の部品（B）：モードの切断をはずした U(θ)U(θ′) と、拘束の g² の項。

  すべての番号のモードを残し、減衰 ζⁿ（0 ≤ ζ < 1）だけをつけた U_ζ(θ) を、連続な関数 F(x, p) の上で考える
  （x の位相は成分ごとの収束）。
  * U_ζ(θ)U′_ζ(θ′)F は、番号の大きい所が 0 の x で exp(2γ ln|1 − ζ²e^{i(θ′−θ)}|)·N_ζ に等しい（`split_reg`）。
    γ = A₁B₂ + A₂B₁ + D₁D₂、N_ζ は掛け算の順序によらない。よって、ζ < 1 では厳密に交換する（`reg_commute`）。
  * θ ≠ θ′（2π の整数倍を除く）なら、電荷によらず ζ → 1 の極限が存在し、二つの順序で一致する（`split_limit`）。
  * Re γ > −½ なら、θ について連続関数 φ をかけて積分したものも ζ → 1 で収束し、極限は二つの順序で一致する
    （`smeared_limit`）。θ と θ′ の両方をならしても同じ（`double_limit`）。交換子は ζ < 1 ですでに 0 なので、新しい内容は
    「積そのものが有限の極限をもつ」こと。
  * W によらない成分 e^{aρ − bX}、a = 2 + u/(12(1−u))、u = ħb/2π（c = 26、重み 1）では、0 ≤ u ≤ 6/25 の範囲の
    どの二つでも Re γ > −½ がみたされる（`window`）。g¹ の条件と `smeared_limit` の十分条件が同時に成り立つ範囲は空ではない。
  * Re γ ≤ −½ では、この積分は一般には絶対収束しない（ここでは示していない）。a = 2 の成分 e^{2ρ − bX} では |…|^{2γ} = e^{(b+b′)δ}、
    δ = (ħ/π)ln(1/|…|) で、X を X − δ にずらすのと同じ（`shift`）。b の重ね合わせは X > δ のときだけ収束し（`shift_iff`）、
    X = r²/2 では 4πr² > 8ħ ln(1/|…|) と同じである（`area_bound`、G = 1）。
  範囲：x と p の関数としての等式。Re γ > −½ の成分の対に限る。すべての b を重ね合わせた実際の U の積は含まない。
  `shift` の a = 2 は古典の値で、c = 26 では b ≠ 0 のとき重み 1 ではない。b は実数だけを扱う。
-/
import CFT.Quantum.UCommute
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 1000000

namespace CFT.PSplit

open Filter Topology Finset CFT.UComm

/-- 振動子の変数 x（向き、場、番号）と運動量 p（略記） -/
abbrev Xs := Bool → Fin 3 → ℕ → ℂ
abbrev St := Xs × (Fin 3 → ℂ)

/-- 指数の係数と、ずらす量（定義） -/
noncomputable def ca (c : Fin 3 → ℂ) : Fin 3 → ℂ := ![c 1, c 0, c 2]
noncomputable def uu (c : Fin 3 → ℂ) (ζ θ : ℝ) : Xs := fun s a n => ca c a * ((ζ : ℂ) ^ (n + 1) * ph s θ ^ (n + 1) / ((n : ℂ) + 1))
noncomputable def vv (c : Fin 3 → ℂ) (ζ θ : ℝ) : Xs := fun s a n => -(c a * ((ζ : ℂ) ^ (n + 1) * ph (!s) θ ^ (n + 1)))

/-- 減衰をつけた U（定義）。モードの切断はない -/
noncomputable def Uz (c : Fin 3 → ℂ) (ζ θ : ℝ) (F : St → ℂ) : St → ℂ := fun y =>
  Complex.exp (∑ s, ∑ a, ∑' n, uu c ζ θ s a n * y.1 s a n) * F (y.1 + vv c ζ θ, y.2 - c)

/-- 対の指数 γ（定義） -/
def gam (c c' : Fin 3 → ℂ) : ℂ := c 0 * c' 1 + c 1 * c' 0 + c 2 * c' 2

theorem gam_symm (c c' : Fin 3 → ℂ) : gam c c' = gam c' c := by unfold gam; ring

/-- 番号 M 以上で 0（定義） -/
def Fs (M : ℕ) (x : Xs) : Prop := ∀ s a n, M ≤ n → x s a n = 0

/-- 有限の和になる指数（定義） -/
noncomputable def Ex (c : Fin 3 → ℂ) (M : ℕ) (x : Xs) (ζ θ : ℝ) : ℂ := ∑ s, ∑ a, ∑ n ∈ range M, uu c ζ θ s a n * x s a n

theorem ph_norm (s : Bool) (θ : ℝ) : ‖ph s θ‖ = 1 := by
  unfold ph
  cases s
  · rw [if_neg (by simp), show -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [if_pos rfl, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _

theorem ph_cont (s : Bool) : Continuous (ph s) := by
  unfold ph
  cases s
  · simp only [Bool.false_eq_true, if_false]; fun_prop
  · simp only [if_true]; fun_prop

/-- e = e^{i(θ′−θ)}（定義） -/
noncomputable def ee (θ θ' : ℝ) : ℂ := Complex.exp (Complex.I * ((θ' - θ : ℝ) : ℂ))

theorem ph_t (θ θ' : ℝ) : ph true θ' * ph false θ = ee θ θ' := by
  unfold ph ee
  rw [if_pos rfl, if_neg (by simp), ← Complex.exp_add]
  congr 1; push_cast; ring

theorem ph_f (θ θ' : ℝ) : ph false θ' * ph true θ = (starRingEnd ℂ) (ee θ θ') := by
  unfold ph ee
  rw [if_pos rfl, if_neg (by simp), ← Complex.exp_add, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

theorem ee_norm (θ θ' : ℝ) : ‖ee θ θ'‖ = 1 := by
  rw [← ph_t, norm_mul, ph_norm, ph_norm, one_mul]

/-! ### 級数の和 -/

theorem hcg {f g : ℕ → ℂ} {a : ℂ} (h : HasSum g a) (e : ∀ n, f n = g n) : HasSum f a := by
  rw [show f = g from funext e]; exact h

theorem logs {w : ℂ} (hw : ‖w‖ < 1) : HasSum (fun n : ℕ => w ^ (n + 1) / ((n : ℂ) + 1)) (-Complex.log (1 - w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hw)
  simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h
  refine hcg h fun n => ?_
  push_cast
  rfl

theorem log_pair (w : ℂ) : Complex.log w + (starRingEnd ℂ) (Complex.log w) = ((2 * Real.log ‖w‖ : ℝ) : ℂ) := by
  rw [Complex.add_conj, Complex.log_re, Complex.norm_eq_abs]

theorem uv_sum (c c' : Fin 3 → ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (θ θ' : ℝ) :
    (∀ s a, Summable fun n => uu c' ζ θ' s a n * vv c ζ θ s a n) ∧
    ∑ s, ∑ a, ∑' n, uu c' ζ θ' s a n * vv c ζ θ s a n
      = 2 * gam c c' * ((Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'‖ : ℝ) : ℂ) := by
  obtain ⟨w, hw⟩ : ∃ w, w = ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ' := ⟨_, rfl⟩
  have wn : ‖w‖ < 1 := by
    rw [hw, norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have k1 := logs wn
  have k2 := Complex.hasSum_conj'.mpr k1
  have t : ∀ a, HasSum (fun n => uu c' ζ θ' true a n * vv c ζ θ true a n) (-(ca c' a * c a) * -Complex.log (1 - w)) := fun a => by
    refine hcg (k1.mul_left (-(ca c' a * c a))) fun n => ?_
    unfold uu vv
    rw [hw, ← ph_t, Bool.not_true]
    push_cast
    ring
  have f : ∀ a, HasSum (fun n => uu c' ζ θ' false a n * vv c ζ θ false a n)
      (-(ca c' a * c a) * (starRingEnd ℂ) (-Complex.log (1 - w))) := fun a => by
    refine hcg (k2.mul_left (-(ca c' a * c a))) fun n => ?_
    have e : (starRingEnd ℂ) (w ^ (n + 1) / ((n : ℂ) + 1)) = (((ζ ^ 2 : ℝ) : ℂ) * (ph false θ' * ph true θ)) ^ (n + 1) / ((n : ℂ) + 1) := by
      rw [hw, ph_f, map_div₀, map_pow, map_mul, Complex.conj_ofReal, map_add, Complex.conj_natCast, map_one]
    rw [e]
    unfold uu vv
    rw [Bool.not_false]
    push_cast
    ring
  refine ⟨fun s a => by cases s; exacts [(f a).summable, (t a).summable], ?_⟩
  rw [Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three, (t 0).tsum_eq, (t 1).tsum_eq, (t 2).tsum_eq,
    (f 0).tsum_eq, (f 1).tsum_eq, (f 2).tsum_eq, ← hw]
  have hl := log_pair (1 - w)
  unfold gam
  show -(c' 1 * c 0) * _ + -(c' 0 * c 1) * _ + -(c' 2 * c 2) * _ + (-(c' 1 * c 0) * _ + -(c' 0 * c 1) * _ + -(c' 2 * c 2) * _) = _
  rw [map_neg]
  push_cast at hl
  linear_combination (c 0 * c' 1 + c 1 * c' 0 + c 2 * c' 2) * hl

theorem ex_tsum (c : Fin 3 → ℂ) {M : ℕ} {x : Xs} (hx : Fs M x) (ζ θ : ℝ) :
    (∀ s a, Summable fun n => uu c ζ θ s a n * x s a n) ∧ ∑ s, ∑ a, ∑' n, uu c ζ θ s a n * x s a n = Ex c M x ζ θ := by
  have z : ∀ s a n, n ∉ range M → uu c ζ θ s a n * x s a n = 0 := fun s a n hn => by
    rw [hx s a n (by simpa using hn), mul_zero]
  exact ⟨fun s a => summable_of_ne_finset_zero (z s a), sum_congr rfl fun s _ => sum_congr rfl fun a _ => tsum_eq_sum (z s a)⟩

/-- 順序によらない部分（定義） -/
noncomputable def Nz (c c' : Fin 3 → ℂ) (M : ℕ) (F : St → ℂ) (x : Xs) (p : Fin 3 → ℂ) (ζ θ θ' : ℝ) : ℂ :=
  Complex.exp (Ex c M x ζ θ + Ex c' M x ζ θ') * F (x + vv c ζ θ + vv c' ζ θ', p - c - c')

/-- 係数 |1 − ζ²e|^{2γ}（定義） -/
noncomputable def Kz (γ : ℂ) (ζ θ θ' : ℝ) : ℂ := Complex.exp (2 * γ * ((Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'‖ : ℝ) : ℂ))

theorem split_reg (c c' : Fin 3 → ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (θ θ' : ℝ) (F : St → ℂ) {M : ℕ} {x : Xs} (hx : Fs M x)
    (p : Fin 3 → ℂ) : Uz c ζ θ (Uz c' ζ θ' F) (x, p) = Kz (gam c c') ζ θ θ' * Nz c c' M F x p ζ θ θ' := by
  obtain ⟨s1, e1⟩ := uv_sum c c' h0 h1 θ θ'
  obtain ⟨s2, e2⟩ := ex_tsum c' hx ζ θ'
  obtain ⟨_, e3⟩ := ex_tsum c hx ζ θ
  have e4 : ∑ s, ∑ a, ∑' n, uu c' ζ θ' s a n * (x + vv c ζ θ) s a n
      = Ex c' M x ζ θ' + 2 * gam c c' * ((Real.log ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'‖ : ℝ) : ℂ) := by
    rw [← e1, ← e2, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← tsum_add (s2 s a) (s1 s a)]
    exact tsum_congr fun n => by simp only [Pi.add_apply]; ring
  unfold Uz Kz Nz
  simp only
  rw [e3, e4, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

theorem Kz_symm (γ : ℂ) (ζ θ θ' : ℝ) : Kz γ ζ θ' θ = Kz γ ζ θ θ' := by
  unfold Kz
  have : ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ' θ‖ = ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'‖ := by
    rw [← RCLike.norm_conj (1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'), map_sub, map_one, map_mul, Complex.conj_ofReal, ← ph_f, ← ph_t, mul_comm (ph false θ')]
  rw [this]

theorem Nz_symm (c c' : Fin 3 → ℂ) (M : ℕ) (F : St → ℂ) (x : Xs) (p : Fin 3 → ℂ) (ζ θ θ' : ℝ) :
    Nz c' c M F x p ζ θ' θ = Nz c c' M F x p ζ θ θ' := by
  unfold Nz
  rw [add_comm (Ex c' M x ζ θ'), add_right_comm x, sub_right_comm p]

/-- 減衰があれば、切断なしで厳密に交換する -/
theorem reg_commute (c c' : Fin 3 → ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (θ θ' : ℝ) (F : St → ℂ) {M : ℕ} {x : Xs} (hx : Fs M x)
    (p : Fin 3 → ℂ) : Uz c ζ θ (Uz c' ζ θ' F) (x, p) = Uz c' ζ θ' (Uz c ζ θ F) (x, p) := by
  rw [split_reg c c' h0 h1 θ θ' F hx p, split_reg c' c h0 h1 θ' θ F hx p, gam_symm c' c, Kz_symm, Nz_symm]

/-! ### ζ → 1 -/

theorem uu_cont (c : Fin 3 → ℂ) (s : Bool) (a : Fin 3) (n : ℕ) : Continuous fun q : ℝ × ℝ => uu c q.1 q.2 s a n := by
  unfold uu
  exact continuous_const.mul ((((Complex.continuous_ofReal.comp continuous_fst).pow _).mul (((ph_cont s).comp continuous_snd).pow _)).div_const _)

theorem vv_cont (c : Fin 3 → ℂ) : Continuous fun q : ℝ × ℝ => vv c q.1 q.2 := by
  refine continuous_pi fun s => continuous_pi fun a => continuous_pi fun n => ?_
  unfold vv
  exact (continuous_const.mul (((Complex.continuous_ofReal.comp continuous_fst).pow _).mul (((ph_cont (!s)).comp continuous_snd).pow _))).neg

theorem Ex_cont (c : Fin 3 → ℂ) (M : ℕ) (x : Xs) : Continuous fun q : ℝ × ℝ => Ex c M x q.1 q.2 := by
  unfold Ex
  exact continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun n _ =>
    (uu_cont c s a n).mul continuous_const

theorem Nz_cont (c c' : Fin 3 → ℂ) (M : ℕ) {F : St → ℂ} (hF : Continuous F) (x : Xs) (p : Fin 3 → ℂ) :
    Continuous fun q : ℝ × ℝ × ℝ => Nz c c' M F x p q.1 q.2.1 q.2.2 := by
  have m1 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have m2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2) := by fun_prop
  unfold Nz
  exact (Complex.continuous_exp.comp (((Ex_cont c M x).comp m1).add ((Ex_cont c' M x).comp m2))).mul
    (hF.comp (((continuous_const.add ((vv_cont c).comp m1)).add ((vv_cont c').comp m2)).prod_mk continuous_const))

theorem Kz_cont (γ : ℂ) {ζ θ θ' : ℝ} (h : 1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ' ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => Kz γ q.1 q.2 θ') (ζ, θ) := by
  have ce : Continuous fun q : ℝ × ℝ => ‖1 - ((q.1 ^ 2 : ℝ) : ℂ) * ee q.2 θ'‖ := by unfold ee; fun_prop
  unfold Kz
  exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
    (Complex.continuous_ofReal.continuousAt.comp (ce.continuousAt.log (norm_ne_zero_iff.mpr h))))

theorem Kz_z (γ : ℂ) (z θ θ' : ℝ) (h : 1 - ((z ^ 2 : ℝ) : ℂ) * ee θ θ' ≠ 0) :
    Tendsto (fun ζ => Kz γ ζ θ θ') (𝓝 z) (𝓝 (Kz γ z θ θ')) := by
  have h1 : ContinuousAt (fun ζ : ℝ => (ζ, θ)) z := by fun_prop
  exact ContinuousAt.comp (f := fun ζ : ℝ => (ζ, θ)) (g := fun q : ℝ × ℝ => Kz γ q.1 q.2 θ') (x := z) (Kz_cont γ h) h1

theorem Kz_s (γ : ℂ) (z θ' : ℝ) (h : ∀ θ, 1 - ((z ^ 2 : ℝ) : ℂ) * ee θ θ' ≠ 0) : Continuous fun s : ℝ => Kz γ z (θ' + s) θ' := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have h1 : ContinuousAt (fun s : ℝ => (z, θ' + s)) s := by fun_prop
  exact ContinuousAt.comp (f := fun s : ℝ => (z, θ' + s)) (g := fun q : ℝ × ℝ => Kz γ q.1 q.2 θ') (x := s) (Kz_cont γ (h (θ' + s))) h1

theorem Nz_z (c c' : Fin 3 → ℂ) (M : ℕ) {F : St → ℂ} (hF : Continuous F) (x : Xs) (p : Fin 3 → ℂ) (z θ θ' : ℝ) :
    Tendsto (fun ζ => Nz c c' M F x p ζ θ θ') (𝓝 z) (𝓝 (Nz c c' M F x p z θ θ')) := by
  have h1 : Continuous fun ζ : ℝ => (ζ, θ, θ') := by fun_prop
  exact (Continuous.comp (f := fun ζ : ℝ => (ζ, θ, θ')) (g := fun q : ℝ × ℝ × ℝ => Nz c c' M F x p q.1 q.2.1 q.2.2)
    (Nz_cont c c' M hF x p) h1).tendsto z

theorem Nz_zs (c c' : Fin 3 → ℂ) (M : ℕ) {F : St → ℂ} (hF : Continuous F) (x : Xs) (p : Fin 3 → ℂ) (θ' : ℝ) :
    Continuous fun q : ℝ × ℝ => Nz c c' M F x p q.1 (θ' + q.2) θ' := by
  have h1 : Continuous fun q : ℝ × ℝ => (q.1, θ' + q.2, θ') := by fun_prop
  exact Continuous.comp (f := fun q : ℝ × ℝ => (q.1, θ' + q.2, θ')) (g := fun q : ℝ × ℝ × ℝ => Nz c c' M F x p q.1 q.2.1 q.2.2)
    (Nz_cont c c' M hF x p) h1

attribute [local irreducible] Kz Nz

theorem ev1 : ∀ᶠ ζ : ℝ in 𝓝[<] 1, 0 ≤ ζ ∧ ζ < 1 := by
  filter_upwards [Ioo_mem_nhdsLT_of_mem (show (1 : ℝ) ∈ Set.Ioc 0 1 from ⟨one_pos, le_rfl⟩)] with ζ h
  exact ⟨h.1.le, h.2⟩

theorem ne_reg {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (θ θ' : ℝ) : 1 - ((ζ ^ 2 : ℝ) : ℂ) * ee θ θ' ≠ 0 := fun h => by
  have h2 : ‖((ζ ^ 2 : ℝ) : ℂ) * ee θ θ'‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  nlinarith

/-- 離れた 2 点では、電荷によらず、減衰をはずした極限があり、二つの順序で一致する -/
theorem split_limit (c c' : Fin 3 → ℂ) {θ θ' : ℝ} (hne : ee θ θ' ≠ 1) {F : St → ℂ} (hF : Continuous F) {M : ℕ} {x : Xs}
    (hx : Fs M x) (p : Fin 3 → ℂ) :
    Tendsto (fun ζ => Uz c ζ θ (Uz c' ζ θ' F) (x, p)) (𝓝[<] 1) (𝓝 (Kz (gam c c') 1 θ θ' * Nz c c' M F x p 1 θ θ')) ∧
    Tendsto (fun ζ => Uz c' ζ θ' (Uz c ζ θ F) (x, p)) (𝓝[<] 1) (𝓝 (Kz (gam c c') 1 θ θ' * Nz c c' M F x p 1 θ θ')) := by
  have ev := ev1
  have hk : 1 - (((1 : ℝ) ^ 2 : ℝ) : ℂ) * ee θ θ' ≠ 0 := by
    rw [one_pow, Complex.ofReal_one, one_mul]
    exact sub_ne_zero.mpr (Ne.symm hne)
  have k := Kz_z (gam c c') 1 θ θ' hk
  have n := Nz_z c c' M hF x p 1 θ θ'
  have m := (k.mul n).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  refine ⟨m.congr' (ev.mono fun ζ h => (split_reg c c' h.1 h.2 θ θ' F hx p).symm), m.congr' (ev.mono fun ζ h => ?_)⟩
  beta_reduce
  rw [← reg_commute c c' h.1 h.2 θ θ' F hx p, split_reg c c' h.1 h.2 θ θ' F hx p]

/-! ### ならした極限 -/

theorem half_le {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (e : ℂ) (he : ‖e‖ = 1) : ‖1 - e‖ / 2 ≤ ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * e‖ := by
  have hz : 0 ≤ 1 - ζ ^ 2 := by nlinarith
  have a1 : 1 - ζ ^ 2 ≤ ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * e‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (((ζ ^ 2 : ℝ) : ℂ) * e)
    rw [norm_one, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    exact h
  have a2 : ‖1 - e‖ ≤ ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * e‖ + ‖((1 - ζ ^ 2 : ℝ) : ℂ) * e‖ := by
    rw [show 1 - e = (1 - ((ζ ^ 2 : ℝ) : ℂ) * e) - ((1 - ζ ^ 2 : ℝ) : ℂ) * e by push_cast; ring]
    exact norm_sub_le _ _
  rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hz] at a2
  linarith

theorem chord (s : ℝ) (θ' : ℝ) (h : s ∈ Set.Ioo 0 (2 * Real.pi)) : ‖1 - ee (θ' + s) θ'‖ = 2 * Real.sin (s / 2) := by
  have hs : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have e : ee (θ' + s) θ' = Complex.exp (((-s : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  have n : ‖1 - ee (θ' + s) θ'‖ ^ 2 = (2 * Real.sin (s / 2)) ^ 2 := by
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      zero_add, zero_sub]
    have h1 := Real.sin_sq_add_cos_sq (-s)
    have h2 : Real.cos (-s) = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      rw [Real.cos_neg, show s = 2 * (s / 2) by ring, Real.cos_two_mul, show 2 * (s / 2) / 2 = s / 2 by ring]
      linarith [Real.sin_sq_add_cos_sq (s / 2)]
    linear_combination h1 - 2 * h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp n

theorem sin_low {s : ℝ} (h : s ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 / Real.pi * s ≤ Real.sin (s / 2) ∨ 1 / Real.pi * (2 * Real.pi - s) ≤ Real.sin (s / 2) := by
  rcases le_total s Real.pi with hs | hs
  · left
    have := Real.mul_le_sin (x := s / 2) (by linarith [h.1]) (by linarith)
    calc _ = 2 / Real.pi * (s / 2) := by ring
      _ ≤ _ := this
  · right
    have := Real.mul_le_sin (x := Real.pi - s / 2) (by linarith [h.2]) (by linarith)
    rw [Real.sin_pi_sub] at this
    calc _ = 2 / Real.pi * (Real.pi - s / 2) := by ring
      _ ≤ _ := this

/-- 上からの評価に使う関数（定義） -/
noncomputable def bd (r s : ℝ) : ℝ := Real.exp (|r| * Real.log 2) + (1 / Real.pi) ^ r * (s ^ r + (2 * Real.pi - s) ^ r)

theorem bd_int {r : ℝ} (hr : -1 < r) : IntervalIntegrable (bd r) MeasureTheory.volume 0 (2 * Real.pi) := by
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ r) MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegral.intervalIntegrable_rpow' hr
  have h2 : IntervalIntegrable (fun s : ℝ => (2 * Real.pi - s) ^ r) MeasureTheory.volume 0 (2 * Real.pi) := by
    have := (h1.comp_sub_left (2 * Real.pi)).symm
    simpa using this
  exact intervalIntegrable_const.add ((h1.add h2).const_mul _)

theorem Kz_bound (γ : ℂ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (θ' : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo 0 (2 * Real.pi)) :
    ‖Kz γ ζ (θ' + s) θ'‖ ≤ bd (2 * γ.re) s := by
  have hsin : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨n, hn⟩ : ∃ n, n = ‖1 - ((ζ ^ 2 : ℝ) : ℂ) * ee (θ' + s) θ'‖ := ⟨_, rfl⟩
  have l1 : Real.sin (s / 2) ≤ n := by
    have := half_le h0 h1 (ee (θ' + s) θ') (ee_norm _ _)
    rw [chord s θ' hs, ← hn] at this
    linarith
  have l2 : n ≤ 2 := by
    rw [hn]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have np : 0 < n := lt_of_lt_of_le hsin l1
  have e : ‖Kz γ ζ (θ' + s) θ'‖ = n ^ (2 * γ.re) := by
    unfold Kz
    rw [← hn, Complex.norm_eq_abs, Complex.abs_exp, Real.rpow_def_of_pos np]
    congr 1
    rw [Complex.re_mul_ofReal]
    simp
    ring
  have q1 : 0 ≤ (1 / Real.pi) ^ (2 * γ.re) * (s ^ (2 * γ.re) + (2 * Real.pi - s) ^ (2 * γ.re)) := by
    have : 0 ≤ 2 * Real.pi - s := by linarith [hs.2]
    have := hs.1.le
    positivity
  rw [e]
  unfold bd
  rcases le_total 0 (2 * γ.re) with hr | hr
  · have : n ^ (2 * γ.re) ≤ Real.exp (|2 * γ.re| * Real.log 2) := by
      rw [abs_of_nonneg hr, mul_comm (2 * γ.re) (Real.log 2), ← Real.rpow_def_of_pos two_pos]
      exact Real.rpow_le_rpow np.le l2 hr
    linarith
  · have a : n ^ (2 * γ.re) ≤ (1 / Real.pi) ^ (2 * γ.re) * (s ^ (2 * γ.re) + (2 * Real.pi - s) ^ (2 * γ.re)) := by
      have p0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
      have b1 : 0 ≤ s ^ (2 * γ.re) := Real.rpow_nonneg hs.1.le _
      have b2 : 0 ≤ (2 * Real.pi - s) ^ (2 * γ.re) := Real.rpow_nonneg (by linarith [hs.2]) _
      have b0 : 0 ≤ (1 / Real.pi) ^ (2 * γ.re) := Real.rpow_nonneg p0 _
      rcases sin_low hs with h | h
      · have : n ^ (2 * γ.re) ≤ (1 / Real.pi * s) ^ (2 * γ.re) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hs.1) (h.trans l1) hr
        rw [Real.mul_rpow p0 hs.1.le] at this
        nlinarith [mul_nonneg b0 b2]
      · have : n ^ (2 * γ.re) ≤ (1 / Real.pi * (2 * Real.pi - s)) ^ (2 * γ.re) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (by linarith [hs.2])) (h.trans l1) hr
        rw [Real.mul_rpow p0 (by linarith [hs.2])] at this
        nlinarith [mul_nonneg b0 b1]
    have := Real.exp_pos (|2 * γ.re| * Real.log 2)
    linarith

/-- XV.13 の部品：Re γ > −½ なら、ならした積は、減衰をはずした極限をもち、二つの順序で一致する。
    つまり、この成分の対の交換子の極限は 0（各点 x, p で） -/
theorem smeared_limit (c c' : Fin 3 → ℂ) (hγ : -(1 / 2) < (gam c c').re) {φ : ℝ → ℂ} (hφ : Continuous φ) (θ' : ℝ) {F : St → ℂ}
    (hF : Continuous F) {M : ℕ} {x : Xs} (hx : Fs M x) (p : Fin 3 → ℂ) :
    Tendsto (fun ζ => ∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * Uz c ζ (θ' + s) (Uz c' ζ θ' F) (x, p)) (𝓝[<] 1)
        (𝓝 (∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * (Kz (gam c c') 1 (θ' + s) θ' * Nz c c' M F x p 1 (θ' + s) θ'))) ∧
      Tendsto (fun ζ => ∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * Uz c' ζ θ' (Uz c ζ (θ' + s) F) (x, p)) (𝓝[<] 1)
        (𝓝 (∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * (Kz (gam c c') 1 (θ' + s) θ' * Nz c c' M F x p 1 (θ' + s) θ'))) := by
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have ev := ev1
  have cN := Nz_zs c c' M hF x p θ'
  -- N はコンパクトな範囲で有界
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (s := Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => φ (θ' + q.2) * Nz c c' M F x p q.1 (θ' + q.2) θ')
    ((hφ.comp (by fun_prop : Continuous fun q : ℝ × ℝ => θ' + q.2)).mul
      cN).continuousOn
  have lim : Tendsto (fun ζ => ∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * (Kz (gam c c') ζ (θ' + s) θ' * Nz c c' M F x p ζ (θ' + s) θ'))
      (𝓝[<] 1) (𝓝 (∫ s in (0 : ℝ)..(2 * Real.pi), φ (θ' + s) * (Kz (gam c c') 1 (θ' + s) θ' * Nz c c' M F x p 1 (θ' + s) θ'))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => bd (2 * (gam c c').re) s * C) ?_ ?_
      ((bd_int (by linarith)).mul_const C) ?_
    · filter_upwards [ev] with ζ h
      refine Continuous.aestronglyMeasurable ?_
      have k := Kz_s (gam c c') ζ θ' fun θ => ne_reg h.1 h.2 θ θ'
      have n : Continuous fun s : ℝ => Nz c c' M F x p ζ (θ' + s) θ' :=
        Continuous.comp (f := fun s : ℝ => (ζ, s)) (g := fun q : ℝ × ℝ => Nz c c' M F x p q.1 (θ' + q.2) θ') cN (by fun_prop)
      exact (hφ.comp (by fun_prop : Continuous fun s : ℝ => θ' + s)).mul (k.mul n)
    · filter_upwards [ev] with ζ h
      have h2p : ∀ᵐ s : ℝ, s ≠ 2 * Real.pi := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
      filter_upwards [h2p] with s hs2 hs
      rw [Set.uIoc_of_le tp] at hs
      have hs' : s ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩
      have b1 := Kz_bound (gam c c') h.1 h.2.le θ' hs'
      have b2 := hC (ζ, s) ⟨⟨h.1, h.2.le⟩, ⟨hs.1.le, hs.2⟩⟩
      rw [mul_left_comm, norm_mul]
      exact mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
    · have h2p : ∀ᵐ s : ℝ, s ≠ 2 * Real.pi := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
      filter_upwards [h2p] with s hs2 hs
      rw [Set.uIoc_of_le tp] at hs
      have hs' : s ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩
      have hk : 1 - (((1 : ℝ) ^ 2 : ℝ) : ℂ) * ee (θ' + s) θ' ≠ 0 := by
        rw [one_pow, Complex.ofReal_one, one_mul, ← norm_ne_zero_iff, chord s θ' hs']
        have : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hs'.1]) (by linarith [hs'.2])
        positivity
      have k := Kz_z (gam c c') 1 (θ' + s) θ' hk
      have n := Nz_z c c' M hF x p 1 (θ' + s) θ'
      exact ((k.mul n).const_mul _).mono_left nhdsWithin_le_nhds
  refine ⟨lim.congr' (ev.mono fun ζ h => ?_), lim.congr' (ev.mono fun ζ h => ?_)⟩
  · exact intervalIntegral.integral_congr fun s _ => by
      beta_reduce
      rw [split_reg c c' h.1 h.2 (θ' + s) θ' F hx p]
  · exact intervalIntegral.integral_congr fun s _ => by
      beta_reduce
      rw [← reg_commute c c' h.1 h.2 (θ' + s) θ' F hx p, split_reg c c' h.1 h.2 (θ' + s) θ' F hx p]

/-- θ と θ′ の両方をならしても、減衰をはずした極限があり、二つの順序で一致する -/
theorem double_limit (c c' : Fin 3 → ℂ) (hγ : -(1 / 2) < (gam c c').re) {φ φ' : ℝ → ℂ} (hφ : Continuous φ) (hφ' : Continuous φ')
    {F : St → ℂ} (hF : Continuous F) {M : ℕ} {x : Xs} (hx : Fs M x) (p : Fin 3 → ℂ) :
    ∃ L : ℂ, L = ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * (Kz (gam c c') 1 (t + s) t * Nz c c' M F x p 1 (t + s) t) ∧
      Tendsto (fun ζ => ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c ζ (t + s) (Uz c' ζ t F) (x, p))
        (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (fun ζ => ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c' ζ t (Uz c ζ (t + s) F) (x, p))
        (𝓝[<] 1) (𝓝 L) := by
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have cJ : Continuous fun q : ℝ × ℝ × ℝ => φ (q.2.1 + q.2.2) * Nz c c' M F x p q.1 (q.2.1 + q.2.2) q.2.1 := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 + q.2.2 := by fun_prop
    have h2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.1) := by fun_prop
    exact (hφ.comp h1).mul (Continuous.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.1))
      (g := fun q : ℝ × ℝ × ℝ => Nz c c' M F x p q.1 q.2.1 q.2.2) (Nz_cont c c' M hF x p) h2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 2 * Real.pi))) (s := Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn cJ.continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hφ'.continuousOn
  have C'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0 ⟨le_rfl, tp⟩)
  have h2p : ∀ᵐ s : ℝ, s ≠ 2 * Real.pi := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
  have bI := (bd_int (r := 2 * (gam c c').re) (by linarith)).mul_const C
  obtain ⟨B, hB⟩ : ∃ B, B = |∫ s in (0 : ℝ)..(2 * Real.pi), bd (2 * (gam c c').re) s * C| := ⟨_, rfl⟩
  have eq1 : ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → ∀ t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c ζ (t + s) (Uz c' ζ t F) (x, p))
      = ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * (Kz (gam c c') ζ (t + s) t * Nz c c' M F x p ζ (t + s) t) := fun {ζ} a b t =>
    intervalIntegral.integral_congr fun s _ => by
      beta_reduce
      rw [split_reg c c' a b (t + s) t F hx p]
  have eq2 : ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → ∀ t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c' ζ t (Uz c ζ (t + s) F) (x, p))
      = ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c ζ (t + s) (Uz c' ζ t F) (x, p) := fun {ζ} a b t =>
    intervalIntegral.integral_congr fun s _ => by
      beta_reduce
      rw [reg_commute c c' a b (t + s) t F hx p]
  have bdd : ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < 1 → ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      ‖∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * (Kz (gam c c') ζ (t + s) t * Nz c c' M F x p ζ (t + s) t)‖ ≤ B := fun {ζ} a b t ht => by
    rw [hB]
    refine intervalIntegral.norm_integral_le_of_norm_le ?_ bI
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [h2p] with s hs2 hs
    rw [Set.uIoc_of_le tp] at hs
    have hs' : s ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩
    have b1 := Kz_bound (gam c c') a b.le t hs'
    have b2 := hC (ζ, t, s) ⟨⟨a, b.le⟩, ht, ⟨hs.1.le, hs.2⟩⟩
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
  have lim : Tendsto (fun ζ => ∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi), φ (t + s) * Uz c ζ (t + s) (Uz c' ζ t F) (x, p))
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), φ' t * ∫ s in (0 : ℝ)..(2 * Real.pi),
        φ (t + s) * (Kz (gam c c') 1 (t + s) t * Nz c c' M F x p 1 (t + s) t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C' * B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [ev1] with ζ h
      refine Continuous.aestronglyMeasurable (hφ'.mul ?_)
      have e := funext (eq1 h.1 h.2)
      rw [e]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      have k : Continuous fun q : ℝ × ℝ => Kz (gam c c') ζ (q.1 + q.2) q.1 := by
        have e2 : (fun q : ℝ × ℝ => Kz (gam c c') ζ (q.1 + q.2) q.1) = fun q : ℝ × ℝ => Kz (gam c c') ζ (0 + q.2) 0 := funext fun q => by
          unfold Kz ee
          rw [show q.1 - (q.1 + q.2) = 0 - (0 + q.2) by ring]
        rw [e2]
        exact (Kz_s (gam c c') ζ 0 fun θ => ne_reg h.1 h.2 θ 0).comp continuous_snd
      have n : Continuous fun q : ℝ × ℝ => φ (q.1 + q.2) * Nz c c' M F x p ζ (q.1 + q.2) q.1 :=
        Continuous.comp (f := fun q : ℝ × ℝ => (ζ, q.1, q.2)) (g := fun q : ℝ × ℝ × ℝ => φ (q.2.1 + q.2.2) * Nz c c' M F x p q.1 (q.2.1 + q.2.2) q.2.1)
          cJ (by fun_prop)
      refine (k.mul n).congr fun q => ?_
      show _ = φ (q.1 + q.2) * (Kz (gam c c') ζ (q.1 + q.2) q.1 * Nz c c' M F x p ζ (q.1 + q.2) q.1)
      ring
    · filter_upwards [ev1] with ζ h
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le tp] at ht
      have ht' : t ∈ Set.Icc 0 (2 * Real.pi) := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, eq1 h.1 h.2 t]
      exact mul_le_mul (hC' t ht') (bdd h.1 h.2 t ht') (norm_nonneg _) C'0
    · exact Eventually.of_forall fun t _ => (smeared_limit c c' hγ hφ t hF hx p).1.const_mul _
  refine ⟨_, rfl, lim, lim.congr' (ev1.mono fun ζ h => ?_)⟩
  exact intervalIntegral.integral_congr fun t _ => by
    beta_reduce
    rw [eq2 h.1 h.2 t]

/-- c = 26 で重み 1 の成分（W によらない部分）の ρ の指数（定義）。u = ħb/(2π) -/
noncomputable def au (u : ℝ) : ℝ := 2 + u / (12 * (1 - u))

/-- g¹ の条件（重み 1）と、`smeared_limit` の十分条件（Re γ > −½）は、0 ≤ u, u′ ≤ 6/25 の範囲で同時に成り立つ -/
theorem window {hb u u' : ℝ} (hh : hb ≠ 0) (h0 : 0 ≤ u) (h1 : u ≤ 6 / 25) (h0' : 0 ≤ u') (h1' : u' ≤ 6 / 25) {lam mu : ℂ}
    (hl : lam * mu = hb / Real.pi) :
    au u + -(23 * hb / (24 * Real.pi)) * -(2 * Real.pi * u / hb) + hb / (4 * Real.pi) * (2 * au u * -(2 * Real.pi * u / hb)) = 2 ∧
    let A : ℝ → ℂ := fun u => -(Complex.I * hb * au u / (2 * Real.pi * lam))
    let B : ℝ → ℂ := fun u => Complex.I * hb * ((-(2 * Real.pi * u / hb) : ℝ) : ℂ) / (2 * Real.pi * mu)
    gam ![A u, B u, 0] ![A u', B u', 0] = ((-((au u * u' + au u' * u) / 2) : ℝ) : ℂ) ∧
      -(1 / 2) < (gam ![A u, B u, 0] ![A u', B u', 0]).re := by
  have hpi := Real.pi_ne_zero
  have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have d : (0 : ℝ) < 1 - u := by linarith
  have ab : ∀ {v : ℝ}, 0 ≤ v → v ≤ 6 / 25 → 2 ≤ au v ∧ au v ≤ 2 + 1 / 38 := fun {v} a b => by
    have hv : (0 : ℝ) < 1 - v := by linarith
    unfold au
    constructor
    · have : 0 ≤ v / (12 * (1 - v)) := by positivity
      linarith
    · have : v / (12 * (1 - v)) ≤ 1 / 38 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  constructor
  · unfold au
    have := d.ne'
    field_simp
    ring
  · intro A B
    have e : gam ![A u, B u, 0] ![A u', B u', 0] = ((-((au u * u' + au u' * u) / 2) : ℝ) : ℂ) := by
      show A u * B u' + B u * A u' + 0 * 0 = _
      have e1 : ∀ v v' : ℝ, A v * B v' = ((-(au v * v' / 2) : ℝ) : ℂ) := fun v v' => by
        show -(Complex.I * hb * au v / (2 * Real.pi * lam)) * (Complex.I * hb * ((-(2 * Real.pi * v' / hb) : ℝ) : ℂ) / (2 * Real.pi * mu)) = _
        have : -(Complex.I * hb * au v / (2 * Real.pi * lam)) * (Complex.I * hb * ((-(2 * Real.pi * v' / hb) : ℝ) : ℂ) / (2 * Real.pi * mu))
            = -(Complex.I * Complex.I) * hb ^ 2 * au v * ((-(2 * Real.pi * v' / hb) : ℝ) : ℂ) / (4 * Real.pi ^ 2 * (lam * mu)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [this, hl, Complex.I_mul_I]
        push_cast
        have i1 := mul_inv_cancel₀ hhc
        have i2 := mul_inv_cancel₀ hpc
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        linear_combination (-(1 / 2) * (au v : ℂ) * v') * (((hb : ℂ) * (hb : ℂ)⁻¹ + 1) * ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) ^ 2 * i1
          + ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ + 1) * i2)
      rw [mul_comm (B u), e1, e1]
      push_cast
      ring
    refine ⟨e, ?_⟩
    rw [e, Complex.ofReal_re]
    have k := ab h0 h1
    have k' := ab h0' h1'
    nlinarith [mul_le_mul k.2 h1' h0' (by linarith [k.1]), mul_le_mul k'.2 h1 h0 (by linarith [k'.1])]

/-! ### 実際の U の成分：X のずれ -/

/-- a = 2 の二つの成分では、2γ ln d = (b + b′)(ħ/π)ln(1/d) で、X を δ = (ħ/π)ln(1/d) だけずらすのと同じ -/
theorem shift (hb b b' X X' d : ℝ) (lam mu : ℂ) (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) :
    let A := -(Complex.I * hb * 2 / (2 * Real.pi * lam))
    let B : ℝ → ℂ := fun b => Complex.I * hb * (-b) / (2 * Real.pi * mu)
    gam ![A, B b, 0] ![A, B b', 0] = ((-(hb * (b + b') / (2 * Real.pi)) : ℝ) : ℂ) ∧
    Real.exp (-(b * X) - b' * X') * Real.exp (2 * -(hb * (b + b') / (2 * Real.pi)) * Real.log d)
      = Real.exp (-(b * (X - hb / Real.pi * Real.log (1 / d)))) * Real.exp (-(b' * (X' - hb / Real.pi * Real.log (1 / d)))) := by
  intro A B
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  constructor
  · show A * B b' + B b * A + 0 * 0 = _
    have e : A * B b' + B b * A = (Complex.I * Complex.I) * hb ^ 2 * (b + b') / (2 * Real.pi ^ 2 * (lam * mu)) := by
      show -(Complex.I * hb * 2 / (2 * Real.pi * lam)) * (Complex.I * hb * (-(b' : ℂ)) / (2 * Real.pi * mu))
        + Complex.I * hb * (-(b : ℂ)) / (2 * Real.pi * mu) * -(Complex.I * hb * 2 / (2 * Real.pi * lam)) = _
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [e, hl, Complex.I_mul_I]
    push_cast
    field_simp
    ring
  · rw [← Real.exp_add, ← Real.exp_add, one_div, Real.log_inv]
    congr 1
    have := Real.pi_ne_zero
    field_simp
    ring

/-- b の重ね合わせ ∫b^{q−1}e^{−b(X−δ)}db は、X > δ のときだけ収束する -/
theorem shift_iff {q X δ : ℝ} (hq : 0 < q) :
    MeasureTheory.IntegrableOn (fun b : ℝ => b ^ (q - 1) * Real.exp (-(b * (X - δ)))) (Set.Ioi 0) ↔ δ < X := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    refine not_integrableOn_Ioi_rpow (q - 1) (h.mono' ?_ ?_)
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun b hb => ?_
      have hb' : 0 < b := hb
      have h1 : 0 ≤ b ^ (q - 1) := Real.rpow_nonneg hb'.le _
      rw [Real.norm_of_nonneg h1]
      have h2 : 1 ≤ Real.exp (-(b * (X - δ))) := Real.one_le_exp (by nlinarith)
      nlinarith
  · intro h
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (p := 1) (by linarith) le_rfl (sub_pos.mpr h)
    refine this.congr_fun (fun b _ => ?_) measurableSet_Ioi
    beta_reduce
    rw [Real.rpow_one]
    congr 2
    ring

/-- X = r²/2 では、X > (ħ/π)L は 4πr² > 8ħL と同じ -/
theorem area_bound (hb L r : ℝ) : hb / Real.pi * L < r ^ 2 / 2 ↔ 8 * hb * L < 4 * Real.pi * r ^ 2 := by
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpi]
  constructor <;> intro h <;> nlinarith

end CFT.PSplit
