/-
  実効結合のマッチング：モード和の有限部、スケール定数の地位、
  自己双対部門の係数の同定可能性

  基本表現ディラック場 1 味・質量ゼロのもとでは b₀ = 20/3、β の漂い係数は
  5/2 である。残る問題は次の三つに分かれる。

  (1) 高エネルギーモードを積分したときの実効結合の直接計算。
      殻縮退 d_k = 2(k² − 1) の重み付き和
        S(M) = Σ_{k=2}^{M+1} 2(1/k − 1/k³)
      について、対数項の係数 2 と有限部
        F = lim (S(M) − 2 log(M+1)) = 2γ − 2 − 2C,
        C = Σ_{k≥2} 1/k³
      を直接計算し、F の有理数区間 −155/108 < F < −107/108 を与える。
      ここで γ は Euler–Mascheroni 定数である。

  (2) マッチングスケールの導出。スケーリング（次元勘定）だけでは
      μ = c/a の定数 c は決まらないことを、同じスケーリング則を満たす
      異なる c の明示で示す。c が決まるのは、閾値固有値 s を指定して
      μ² = s/a² と置く場合か、有限部 F を吸収する条件を課す場合であり、
      そのとき β のずれはそれぞれ (5/4) log s、吸収条件からは
      c = exp(−2F/5) と一意に決まる。どの閾値・どの吸収条件を
      低エネルギー有効ハミルトニアンの定義から導くかは未決定であり、
      ここでは決まったとは数えない。

  (3) 自己双対部門の係数 β̃₀。純ゲージの値 8 を質量ゼロのディラック場の
      ある部門へそのまま運ぶことはできない：零モード因子が消えるため、
      挿入なしの重みは β̃₀ の値によらず 0 になり、重みからは係数が
      同定できない。挿入が非零なら重みは係数について単射で、比から
      漂いが読み取れる。候補 8、22/3、20/3 の漂いは 3、11/4、5/2 で
      1 e-fold あたり 1/4 ずつ離れており、零モードの数え上げが
      どの候補を与えるかは未決定である。
-/
import Mathlib
import CFT.Quantum.DiracDecisionConsequences
import CFT.Quantum.DiracZeroModeAmplitude

namespace CFT.EffectiveCouplingMatching

open Filter Topology
open CFT.DiracDecisionConsequences

/-! ### (1) 殻モード和の直接計算 -/

/-- 殻モード和：k = 2 から M+1 までの 2(1/k − 1/k³) の和。
    殻縮退 d_k = 2(k² − 1) に対して d_k/k³ = 2(1/k − 1/k³) である。 -/
noncomputable def shellSum (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, 2 * (1 / (k + 2 : ℝ) - 1 / (k + 2 : ℝ) ^ 3)

/-- 立方項の部分和 C(M) = Σ_{k=2}^{M+1} 1/k³。 -/
noncomputable def cubeSum (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ) ^ 3

/-- 立方項の無限和 C = Σ_{k≥2} 1/k³。 -/
noncomputable def cubeConst : ℝ :=
  ∑' k : ℕ, 1 / (k + 2 : ℝ) ^ 3

/-- モード和の有限部 F = 2γ − 2 − 2C。 -/
noncomputable def finitePart : ℝ :=
  2 * Real.eulerMascheroniConstant - 2 - 2 * cubeConst

theorem shellSum_zero : shellSum 0 = 0 := by simp [shellSum]

theorem shellSum_succ (M : ℕ) :
    shellSum (M + 1) = shellSum M
      + 2 * (1 / (M + 2 : ℝ) - 1 / (M + 2 : ℝ) ^ 3) := by
  simp [shellSum, Finset.sum_range_succ]

/-- 殻モード和は逆数和と立方和の差に分解する。 -/
theorem shellSum_eq (M : ℕ) :
    shellSum M
      = 2 * (∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ)) - 2 * cubeSum M := by
  unfold shellSum cubeSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- 逆数和は調和数で書ける：Σ_{k<M} 1/(k+2) = H_{M+1} − 1。 -/
theorem recipSum_eq_harmonic (M : ℕ) :
    (∑ k ∈ Finset.range M, 1 / (k + 2 : ℝ)) = (harmonic (M + 1) : ℝ) - 1 := by
  induction M with
  | zero => simp [harmonic_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- 立方項の望遠鏡 bound：
    1/(k+2)³ ≤ (1/2)(1/(k+1)² − 1/(k+2)²)。差の分子は 3k+4 > 0。 -/
theorem cube_term_le_telescope (k : ℕ) :
    1 / (k + 2 : ℝ) ^ 3
      ≤ 1 / 2 * (1 / (k + 1 : ℝ) ^ 2 - 1 / (k + 2 : ℝ) ^ 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k + 2 : ℝ) ^ 3)]
  have h : (1 : ℝ) / 2 * (1 / (k + 1 : ℝ) ^ 2 - 1 / (k + 2 : ℝ) ^ 2)
        * (k + 2 : ℝ) ^ 3 - 1
      = (3 * k + 4) / (2 * (k + 1 : ℝ) ^ 2) := by
    field_simp
    ring
  have hpos : (0 : ℝ) ≤ (3 * k + 4) / (2 * (k + 1 : ℝ) ^ 2) := by positivity
  linarith

/-- 望遠鏡和の閉形式。 -/
theorem telescope_sq_sum (M : ℕ) :
    (∑ k ∈ Finset.range M,
        (1 / 2 : ℝ) * (1 / (k + 1 : ℝ) ^ 2 - 1 / (k + 2 : ℝ) ^ 2))
      = 1 / 2 * (1 - 1 / (M + 1 : ℝ) ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

/-- 立方部分和は 1/2 以下である。 -/
theorem cubeSum_le_half (M : ℕ) : cubeSum M ≤ 1 / 2 := by
  unfold cubeSum
  refine le_trans (Finset.sum_le_sum fun k _ => cube_term_le_telescope k) ?_
  rw [telescope_sq_sum]
  have h : (0 : ℝ) ≤ 1 / (M + 1 : ℝ) ^ 2 := by positivity
  linarith

theorem cubeSum_nonneg (M : ℕ) : 0 ≤ cubeSum M := by
  unfold cubeSum
  apply Finset.sum_nonneg
  intro k _
  positivity

/-- 立方項は可和である。 -/
theorem cube_summable : Summable (fun k : ℕ => 1 / (k + 2 : ℝ) ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 := (summable_nat_add_iff 2).mpr h
  refine h2.congr fun k => ?_
  push_cast
  ring_nf

/-- 立方部分和は C に収束する。 -/
theorem cubeSum_tendsto : Tendsto cubeSum atTop (𝓝 cubeConst) :=
  cube_summable.hasSum.tendsto_sum_nat

/-- ずらした望遠鏡和の閉形式。 -/
theorem telescope_sq_sum_shift (N : ℕ) :
    (∑ k ∈ Finset.range N,
        (1 / 2 : ℝ) * (1 / (k + 3 : ℝ) ^ 2 - 1 / (k + 4 : ℝ) ^ 2))
      = 1 / 2 * (1 / 9 - 1 / (N + 3 : ℝ) ^ 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

/-- 立方部分和の鋭い上界：最初の 2 項と望遠鏡尾部から 47/216 以下。 -/
theorem cubeSum_le (M : ℕ) : cubeSum M ≤ 47 / 216 := by
  rcases le_or_lt M 2 with hM | hM
  · interval_cases M <;> norm_num [cubeSum, Finset.sum_range_succ]
  · obtain ⟨N, rfl⟩ : ∃ N, M = 2 + N := ⟨M - 2, by omega⟩
    have hsplit : cubeSum (2 + N)
        = cubeSum 2 + ∑ k ∈ Finset.range N, 1 / (k + 4 : ℝ) ^ 3 := by
      unfold cubeSum
      rw [Finset.sum_range_add]
      apply congrArg
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring_nf
    have htail : (∑ k ∈ Finset.range N, 1 / (k + 4 : ℝ) ^ 3) ≤ 1 / 18 := by
      have hterm : ∀ k : ℕ, 1 / (k + 4 : ℝ) ^ 3
          ≤ 1 / 2 * (1 / (k + 3 : ℝ) ^ 2 - 1 / (k + 4 : ℝ) ^ 2) := by
        intro k
        have := cube_term_le_telescope (k + 2)
        push_cast at this ⊢
        convert this using 2 <;> ring
      refine le_trans (Finset.sum_le_sum fun k _ => hterm k) ?_
      rw [telescope_sq_sum_shift]
      have h : (0 : ℝ) ≤ 1 / (N + 3 : ℝ) ^ 2 := by positivity
      linarith
    rw [hsplit]
    have h2 : cubeSum 2 = 35 / 216 := by
      norm_num [cubeSum, Finset.sum_range_succ]
    rw [h2]
    linarith

/-- 立方定数の有理数区間：35/216 ≤ C ≤ 47/216。 -/
theorem cubeConst_bounds : 35 / 216 ≤ cubeConst ∧ cubeConst ≤ 47 / 216 := by
  constructor
  · have h2 : cubeSum 2 = 35 / 216 := by
      norm_num [cubeSum, Finset.sum_range_succ]
    have hle : cubeSum 2 ≤ cubeConst := by
      unfold cubeSum cubeConst
      apply sum_le_tsum
      · intro k _
        positivity
      · exact cube_summable
    rw [h2] at hle
    exact hle
  · exact le_of_tendsto_of_tendsto cubeSum_tendsto tendsto_const_nhds
      (Filter.Eventually.of_forall fun M => cubeSum_le M)

/-- 殻モード和の対数 bound：対数項の係数は 2 で、有限部は有界である。
    2 log(M+2) − 3 ≤ S(M) ≤ 2 log(M+1)。 -/
theorem shellSum_bounds (M : ℕ) :
    2 * Real.log (M + 2 : ℝ) - 3 ≤ shellSum M
      ∧ shellSum M ≤ 2 * Real.log (M + 1 : ℝ) := by
  rw [shellSum_eq, recipSum_eq_harmonic]
  have hlow := log_add_one_le_harmonic (M + 1)
  have hhigh := harmonic_le_one_add_log (M + 1)
  have hc0 := cubeSum_nonneg M
  have hc1 := cubeSum_le_half M
  push_cast at hlow hhigh
  have hcast : (M : ℝ) + 1 + 1 = M + 2 := by ring
  rw [hcast] at hlow
  constructor <;> linarith [hlow, hhigh, hc0, hc1]

/-- 有限部の極限：S(M) − 2 log(M+1) → F = 2γ − 2 − 2C。
    対数係数 2 と有限部がモード和から直接出る。 -/
theorem shellSum_sub_log_tendsto :
    Tendsto (fun M : ℕ => shellSum M - 2 * Real.log (M + 1 : ℝ))
      atTop (𝓝 finitePart) := by
  have hharm : Tendsto
      (fun M : ℕ => (harmonic (M + 1) : ℝ) - Real.log (M + 1 : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun M => ?_
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have heq : (fun M : ℕ => shellSum M - 2 * Real.log (M + 1 : ℝ))
      = fun M : ℕ =>
        2 * ((harmonic (M + 1) : ℝ) - Real.log (M + 1 : ℝ) - 1)
          - 2 * cubeSum M := by
    funext M
    rw [shellSum_eq, recipSum_eq_harmonic]
    ring
  rw [heq]
  unfold finitePart
  have hlim := ((hharm.sub_const 1).const_mul 2).sub
    (cubeSum_tendsto.const_mul 2)
  have hval : 2 * Real.eulerMascheroniConstant - 2 - 2 * cubeConst
      = 2 * (Real.eulerMascheroniConstant - 1) - 2 * cubeConst := by ring
  rw [hval]
  exact hlim

/-- 有限部の有理数区間：−155/108 < F < −107/108。特に F は負で非零である。 -/
theorem finitePart_bounds :
    -155 / 108 < finitePart ∧ finitePart < -107 / 108 := by
  unfold finitePart
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  obtain ⟨hc1, hc2⟩ := cubeConst_bounds
  constructor <;> linarith

/-! ### (2) マッチングスケールの定数の地位 -/

/-- マッチングスケール μ = c/a。 -/
noncomputable def matchScale (c a : ℝ) : ℝ := c / a

/-- スケーリング則：a を t 倍すると μ は 1/t 倍になる。定数 c によらない。 -/
theorem matchScale_scaling {c a t : ℝ} (ht : t ≠ 0) :
    matchScale c (t * a) = matchScale c a / t := by
  unfold matchScale
  field_simp
  ring

/-- 定数 c を変えたときの β のずれは (5/2) log c である。 -/
theorem matchScale_beta_sub {β₀ c a μ₀ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    betaRun β₀ (matchScale c a) μ₀ - betaRun β₀ (matchScale 1 a) μ₀
      = 5 / 2 * Real.log c := by
  unfold matchScale
  rw [betaRun_sub β₀ (c / a) (1 / a) μ₀ (by positivity) (by positivity) hμ₀]
  congr 1
  congr 1
  field_simp

/-- β のずれが消えるのは c = 1 のときに限る。 -/
theorem matchScale_beta_eq_iff {β₀ c a μ₀ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    betaRun β₀ (matchScale c a) μ₀ = betaRun β₀ (matchScale 1 a) μ₀
      ↔ c = 1 := by
  have h := matchScale_beta_sub (β₀ := β₀) hc ha hμ₀
  constructor
  · intro heq
    rw [heq, sub_self] at h
    have hlog : Real.log c = 0 := by linarith
    rcases Real.log_eq_zero.mp hlog with h1 | h1 | h1
    · linarith
    · exact h1
    · linarith
  · intro hc1
    rw [hc1]

/-- スケーリングだけでは定数は決まらない：c = 1 と c = 2 は同じ
    スケーリング則を満たすが、β の値は異なる。 -/
theorem scaling_not_determine_constant :
    (∀ a t : ℝ, t ≠ 0 → matchScale 1 (t * a) = matchScale 1 a / t)
      ∧ (∀ a t : ℝ, t ≠ 0 → matchScale 2 (t * a) = matchScale 2 a / t)
      ∧ betaRun 0 (matchScale 1 1) 1 ≠ betaRun 0 (matchScale 2 1) 1 := by
  refine ⟨fun a t ht => matchScale_scaling ht,
    fun a t ht => matchScale_scaling ht, ?_⟩
  have h := matchScale_beta_sub (β₀ := (0 : ℝ)) (c := 2) (a := 1) (μ₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  intro heq
  rw [heq, sub_self] at h
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- 閾値条件 μ² = s/a²（s > 0、μ > 0）は μ = √s/a を一意に決める。 -/
theorem threshold_matchScale {μ s a : ℝ}
    (hμ : 0 < μ) (hs : 0 < s) (ha : 0 < a) (h : μ ^ 2 = s / a ^ 2) :
    μ = Real.sqrt s / a := by
  have h2 : μ ^ 2 = (Real.sqrt s / a) ^ 2 := by
    rw [h, div_pow, Real.sq_sqrt hs.le]
  have hpos : (0 : ℝ) < Real.sqrt s / a := by positivity
  nlinarith [sq_nonneg (μ - Real.sqrt s / a), h2, hμ, hpos,
    mul_pos (add_pos hμ hpos) (show (0 : ℝ) < 1 by norm_num)]

/-- 閾値 s で決めたマッチングでの β のずれは (5/4) log s である。 -/
theorem threshold_beta_shift {β₀ s a μ₀ : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    betaRun β₀ (Real.sqrt s / a) μ₀ - betaRun β₀ (1 / a) μ₀
      = 5 / 4 * Real.log s := by
  have h := matchScale_beta_sub (β₀ := β₀) (c := Real.sqrt s) (a := a)
    (μ₀ := μ₀) (Real.sqrt_pos.mpr hs) ha hμ₀
  unfold matchScale at h
  rw [one_div] at h ⊢
  rw [h, Real.log_sqrt hs.le]
  ring

/-- 閾値固有値 s = 3 を取る場合のずれは (5/4) log 3 である。 -/
theorem threshold_three_shift {β₀ a μ₀ : ℝ} (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    betaRun β₀ (Real.sqrt 3 / a) μ₀ - betaRun β₀ (1 / a) μ₀
      = 5 / 4 * Real.log 3 :=
  threshold_beta_shift (by norm_num) ha hμ₀

/-- 閾値 s = 9/4（最低レベル 3/(2a) の二乗）を取る場合のずれは
    (5/2) log(3/2) である。 -/
theorem threshold_nine_quarter_shift {β₀ a μ₀ : ℝ}
    (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    betaRun β₀ (3 / (2 * a)) μ₀ - betaRun β₀ (1 / a) μ₀
      = 5 / 2 * Real.log (3 / 2) := by
  have h := threshold_beta_shift (β₀ := β₀) (s := 9 / 4) (a := a) (μ₀ := μ₀)
    (by norm_num) ha hμ₀
  have hsqrt : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  have hlog : Real.log (9 / 4 : ℝ) = 2 * Real.log (3 / 2) := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog] at h
  have heq : (3 : ℝ) / 2 / a = 3 / (2 * a) := by field_simp
  rw [heq] at h
  linarith

/-- 負の固有値は閾値にならない：μ² = −2/a² を満たす実数 μ はない。 -/
theorem negative_threshold_impossible {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ μ : ℝ, μ ^ 2 = -2 / a ^ 2 := by
  rintro ⟨μ, hμ⟩
  have h1 : (0 : ℝ) ≤ μ ^ 2 := sq_nonneg μ
  have h2 : -2 / a ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos (by norm_num)
    positivity
  linarith

/-- 有限部の吸収条件 (5/2) log c + K = 0 は正の定数 c を一意に決める。 -/
theorem absorption_exists_unique (K : ℝ) :
    ∃! c : ℝ, 0 < c ∧ 5 / 2 * Real.log c + K = 0 := by
  refine ⟨Real.exp (-2 * K / 5), ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · rw [Real.log_exp]
    ring
  · rintro c ⟨hc, hceq⟩
    have hlog : Real.log c = -2 * K / 5 := by linarith
    rw [← Real.exp_log hc, hlog]

/-- モード和の有限部 F を吸収する定数は exp(107/270) と exp(31/54) の間にある。 -/
theorem absorption_const_bounds :
    Real.exp (107 / 270) < Real.exp (-2 * finitePart / 5)
      ∧ Real.exp (-2 * finitePart / 5) < Real.exp (31 / 54)
      ∧ 5 / 2 * Real.log (Real.exp (-2 * finitePart / 5)) + finitePart = 0 := by
  obtain ⟨h1, h2⟩ := finitePart_bounds
  refine ⟨Real.exp_lt_exp.mpr (by linarith),
    Real.exp_lt_exp.mpr (by linarith), ?_⟩
  rw [Real.log_exp]
  ring

/-! ### (3) 自己双対部門の係数の同定可能性 -/

/-- 自己双対部門の重み：作用の指数因子に零モード因子（挿入 z、指数 1）を
    掛けたもの。 -/
noncomputable def selfDualWeight (s z : ℝ) : ℝ :=
  CFT.DiracZeroModeAmplitude.amplitude (Real.exp (-s)) z 1

/-- 挿入がなければ重みは消える（質量ゼロの零モード因子）。 -/
theorem selfDualWeight_no_insertion (s : ℝ) : selfDualWeight s 0 = 0 :=
  CFT.DiracZeroModeAmplitude.amplitude_vanishes_massless _ (by norm_num)

/-- 挿入なしでは係数は同定できない：異なる作用の値が同じ重み 0 を与える。
    純ゲージの β̃₀ = 8 をこの部門へそのまま運ぶ根拠にはならない。 -/
theorem selfDualWeight_not_identifiable :
    ∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ selfDualWeight s₁ 0 = selfDualWeight s₂ 0 :=
  ⟨0, 1, by norm_num, by
    rw [selfDualWeight_no_insertion, selfDualWeight_no_insertion]⟩

/-- 挿入が非零なら重みは作用の値について単射であり、係数が読み取れる。 -/
theorem selfDualWeight_injective {z : ℝ} (hz : z ≠ 0) :
    Function.Injective (fun s : ℝ => selfDualWeight s z) := by
  intro s₁ s₂ h
  unfold selfDualWeight CFT.DiracZeroModeAmplitude.amplitude
    CFT.DiracZeroModeAmplitude.zeroModeFactor at h
  simp only [pow_one] at h
  have hexp : Real.exp (-s₁) = Real.exp (-s₂) :=
    mul_right_cancel₀ hz h
  have := Real.exp_injective hexp
  linarith

/-- 挿入が非零なら重みの比は作用の差の指数である。 -/
theorem selfDualWeight_ratio {s₁ s₂ z : ℝ} (hz : z ≠ 0) :
    selfDualWeight s₂ z / selfDualWeight s₁ z = Real.exp (s₁ - s₂) := by
  unfold selfDualWeight CFT.DiracZeroModeAmplitude.amplitude
    CFT.DiracZeroModeAmplitude.zeroModeFactor
  simp only [pow_one]
  rw [mul_div_mul_right _ _ hz, ← Real.exp_sub]
  congr 1
  ring

/-- 候補 β̃₀ ∈ {8, 22/3, 20/3} の漂い 3β̃₀/8 は {3, 11/4, 5/2} で、
    隣同士は 1/4 ずつ離れている。どの候補が実現するかは零モードの
    数え上げが決める未決定の段である。 -/
theorem betaTilde_candidate_drifts :
    (3 : ℚ) / 8 * 8 = 3 ∧ (3 : ℚ) / 8 * (22 / 3) = 11 / 4
      ∧ (3 : ℚ) / 8 * (20 / 3) = 5 / 2
      ∧ (3 : ℚ) - 11 / 4 = 1 / 4 ∧ (11 : ℚ) / 4 - 5 / 2 = 1 / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 味によるずれ δ で β̃₀ = 8 − δ と書くと、22/3 になるのは δ = 2/3、
    20/3 になるのは δ = 4/3 のときに限る。 -/
theorem betaTilde_shift_iff (δ : ℚ) :
    (8 - δ = 22 / 3 ↔ δ = 2 / 3) ∧ (8 - δ = 20 / 3 ↔ δ = 4 / 3) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- 組立て：有限部の区間、吸収定数の区間、挿入なしでの同定不可能性、
    候補の漂いの分離。閾値・吸収条件の選択と δ の決定は残る。 -/
theorem matching_assembly :
    (-155 / 108 < finitePart ∧ finitePart < -107 / 108)
      ∧ (∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ selfDualWeight s₁ 0 = selfDualWeight s₂ 0)
      ∧ ((3 : ℚ) / 8 * 8 = 3 ∧ (3 : ℚ) / 8 * (20 / 3) = 5 / 2) := by
  refine ⟨finitePart_bounds, selfDualWeight_not_identifiable, ?_⟩
  constructor <;> norm_num

end CFT.EffectiveCouplingMatching
