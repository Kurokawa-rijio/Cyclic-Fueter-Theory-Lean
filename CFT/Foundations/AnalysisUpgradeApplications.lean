import Mathlib

/-!
# 解析的な格上げの応用：切断・変分・誤差評価・尾部評価

有限次元・有限モードの計算を無限次元の対象へ移すとき、どの位相で極限を
取るかは定義の選択であり、定理ではない。本モジュールはその選択が
結果をどう変えるかを、具体的な模型で固定する。

* `ℓ²(ℕ, ℂ)` 上の有限モード切断は、各ベクトルに対しては収束する
  （強収束）が、作用素ノルムでは収束しない。有限切断そのものと
  その極限は別の対象であり、混同してはならない。
* 二次形式のエネルギーの Fréchet 微分は、自己随伴性の下で
  `2⟪δ, Aψ⟫` の形になる。作用素列の和については、作用素ノルムの
  可和性が微分と無限和の交換を正当化する。
* `K / c²` 型の誤差評価は `c → ∞` での収束を与え、定数が枝に
  依らなければ収束の閾値も枝に依らない（一様性）。
* 幾何級数的に減衰するモード重みの尾部は、等比級数の和で評価できる。
-/

namespace CFT.AnalysisUpgradeApp

open Filter Topology
open scoped ENNReal

noncomputable section

/-! ## 有限モード切断作用素 -/

/-- 可算モードの複素ヒルベルト空間 `ℓ²(ℕ, ℂ)`。 -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- 座標汎関数 `x ↦ x i`。座標の絶対値は `ℓ²` ノルム以下である。 -/
noncomputable def coordCLM (i : ℕ) : L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun x y => by simp [lp.coeFn_add]
      map_smul' := fun c x => by simp [lp.coeFn_smul] }
    1
    (fun x => by
      simpa using lp.norm_apply_le_norm (show (2 : ℝ≥0∞) ≠ 0 by norm_num) x i)

theorem coordCLM_apply (i : ℕ) (x : L2) : coordCLM i x = x i :=
  rfl

/-- 最初の `N` モードだけを残す切断作用素。座標汎関数と基底ベクトルへの
`smulRight` の有限和として構成する。 -/
noncomputable def truncOp (N : ℕ) : L2 →L[ℂ] L2 :=
  ∑ i ∈ Finset.range N, (coordCLM i).smulRight ((lp.single 2 i (1 : ℂ) : L2))

theorem truncOp_apply (N : ℕ) (x : L2) :
    truncOp N x = ∑ i ∈ Finset.range N, x i • (lp.single 2 i (1 : ℂ) : L2) := by
  simp only [truncOp, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, coordCLM_apply]

/-- 切断の座標表示：残したモードはそのまま、捨てたモードは `0`。 -/
theorem truncOp_apply_coord (N : ℕ) (x : L2) (j : ℕ) :
    truncOp N x j = if j < N then x j else 0 := by
  have hterm : ∀ i : ℕ, (x i • (lp.single 2 i (1 : ℂ) : L2)) j = if i = j then x j else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      simp [lp.single_apply_self]
    · have hji : j ≠ i := fun hj => h hj.symm
      simp [h, lp.single_apply, hji]
  rw [truncOp_apply, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [hterm]
  by_cases hj : j < N <;> simp [hj, Finset.mem_range]

/-- 強収束：各ベクトル `x` に対して切断 `P_N x` は `x` に収束する。
これは `ℓ²` の元が座標基底で展開できることの言い換えである。 -/
theorem tendsto_truncOp_apply (x : L2) :
    Tendsto (fun N => truncOp N x) atTop (𝓝 x) := by
  have hsingle : ∀ i : ℕ, x i • (lp.single 2 i (1 : ℂ) : L2) = (lp.single 2 i (x i) : L2) := by
    intro i
    simpa using (lp.single_smul (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) (x i)).symm
  have hsum : HasSum (fun i : ℕ => (lp.single 2 i (x i) : L2)) x :=
    lp.hasSum_single (by norm_num) x
  have htend := hsum.tendsto_sum_nat
  refine htend.congr (fun N => ?_)
  rw [truncOp_apply]
  exact Finset.sum_congr rfl (fun i _ => (hsingle i).symm)

/-- 切断は縮小である：`‖P_N‖ ≤ 1`。直交性（Bessel 不等式）の帰結で、
残したモードの二乗和は全体の二乗和以下である。 -/
theorem norm_truncOp_le_one (N : ℕ) : ‖truncOp N‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have hsingle : ∀ i : ℕ, x i • (lp.single 2 i (1 : ℂ) : L2) = (lp.single 2 i (x i) : L2) := by
    intro i
    simpa using (lp.single_smul (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) (x i)).symm
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := lp.norm_sum_single hp (fun i : ℕ => x i) (Finset.range N)
  have hle := lp.sum_rpow_le_norm_rpow hp x (Finset.range N)
  have hpow : ‖truncOp N x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [truncOp_apply]
    simp_rw [hsingle]
    rw [hsum]
    exact hle
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2] at hpow
  have hnorm : ‖truncOp N x‖ ≤ ‖x‖ :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) two_pos).mp hpow
  simpa using hnorm

/-- 一方、恒等作用素との差の作用素ノルムは常に `1` 以上である。
捨てられる最初のモード `e_N` は切断で消えるが、恒等作用素では残る。 -/
theorem one_sub_truncOp_norm_ge_one (N : ℕ) :
    1 ≤ ‖(1 : L2 →L[ℂ] L2) - truncOp N‖ := by
  set e : L2 := (lp.single 2 N (1 : ℂ) : L2) with he
  have hPe : truncOp N e = 0 := by
    apply lp.ext
    funext j
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rw [truncOp_apply_coord]
    by_cases hj : j < N
    · simp [hj, he, lp.single_apply, ne_of_lt hj]
    · simp [hj]
  have hnorm : ‖e‖ = 1 := by
    have h := lp.norm_single (show (0 : ℝ) < (2 : ℝ≥0∞).toReal by norm_num)
      (fun _ : ℕ => (1 : ℂ)) N
    simpa [he] using h
  have h := ContinuousLinearMap.le_opNorm ((1 : L2 →L[ℂ] L2) - truncOp N) e
  have happly : ((1 : L2 →L[ℂ] L2) - truncOp N) e = e := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPe, sub_zero]
  rw [happly, hnorm, mul_one] at h
  exact h

/-- したがって切断は作用素ノルムの位相では恒等作用素に収束しない。
強収束とノルム収束のどちらを極限の定義に採用するかで結論が変わる。
無限モードへの移行を描く模型では、この選択を明示しなければならない。 -/
theorem not_tendsto_truncOp_norm :
    ¬ Tendsto truncOp atTop (𝓝 (1 : L2 →L[ℂ] L2)) := by
  intro h
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 h) (1 / 2) (by norm_num)
  have hdist := hN₀ N₀ le_rfl
  rw [dist_eq_norm] at hdist
  have hge := one_sub_truncOp_norm_ge_one N₀
  have hnorm_eq : ‖truncOp N₀ - 1‖ = ‖(1 : L2 →L[ℂ] L2) - truncOp N₀‖ := by
    rw [← norm_neg (truncOp N₀ - 1), neg_sub]
  linarith

/-! ## 二次形式のエネルギーとその変分 -/

section Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open InnerProductSpace in
/-- 有界作用素 `A` の定める二次形式のエネルギー `⟪ψ, Aψ⟫_ℝ`。 -/
noncomputable def energy (A : E →L[ℝ] E) (ψ : E) : ℝ :=
  ⟪ψ, A ψ⟫_ℝ

open InnerProductSpace in
/-- エネルギーの微分候補：`δ ↦ ⟪δ, Aψ⟫ + ⟪ψ, Aδ⟫`。 -/
noncomputable def energyDeriv (A : E →L[ℝ] E) (ψ : E) : E →L[ℝ] ℝ :=
  innerSL ℝ (A ψ) + (innerSL ℝ ψ).comp A

open InnerProductSpace in
theorem energyDeriv_apply (A : E →L[ℝ] E) (ψ δ : E) :
    energyDeriv A ψ δ = ⟪δ, A ψ⟫_ℝ + ⟪ψ, A δ⟫_ℝ := by
  simp [energyDeriv, real_inner_comm δ (A ψ)]

open InnerProductSpace in
/-- エネルギーの Fréchet 微分は上記の二項の和である。内積の微分公式と
有界作用素自身の微分（自分自身）から従う。 -/
theorem hasFDerivAt_energy (A : E →L[ℝ] E) (ψ : E) :
    HasFDerivAt (energy A) (energyDeriv A ψ) ψ := by
  have h := (hasFDerivAt_id ψ).inner ℝ A.hasFDerivAt
  refine h.congr_fderiv ?_
  ext δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, energyDeriv_apply, id_eq]
  exact add_comm _ _

open InnerProductSpace in
/-- `A` が自己随伴（対称）なら、二項は一致して微分は
`δ ↦ 2⟪δ, Aψ⟫` になる。 -/
theorem hasFDerivAt_energy_of_selfAdjoint (A : E →L[ℝ] E)
    (hA : ∀ x y : E, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ) (ψ : E) :
    HasFDerivAt (energy A) (2 • innerSL ℝ (A ψ)) ψ := by
  refine (hasFDerivAt_energy A ψ).congr_fderiv ?_
  ext δ
  rw [energyDeriv_apply, hA ψ δ]
  simp [real_inner_comm δ (A ψ), two_mul]

/-- 作用素ノルムが可和な作用素列については、和のエネルギーは
エネルギーの和に等しい。 -/
theorem energy_tsum_eq [CompleteSpace E] (A : ℕ → E →L[ℝ] E)
    (hA : Summable fun n => ‖A n‖) (ψ : E) :
    energy (∑' n, A n) ψ = ∑' n, energy (A n) ψ := by
  have hAsum : Summable A := Summable.of_norm hA
  have happly : (∑' n, A n) ψ = ∑' n, A n ψ := by
    have h := (ContinuousLinearMap.apply ℝ E ψ).map_tsum hAsum
    simpa only [ContinuousLinearMap.apply_apply] using h
  have hψ : Summable fun n => A n ψ :=
    Summable.of_norm_bounded (fun n => ‖A n‖ * ‖ψ‖)
      (Summable.mul_right ‖ψ‖ hA) (fun n => (A n).le_opNorm ψ)
  simpa [energy, happly] using (innerSL ℝ ψ).map_tsum hψ

/-- 作用素ノルムの可和性の下では、和のエネルギーの微分は微分の和に
等しい（微分と無限和の交換）。微分の評価は点 `ψ` の近傍の球上で
行うため、全体での一様評価は要らない。 -/
theorem hasFDerivAt_energy_tsum [CompleteSpace E] (A : ℕ → E →L[ℝ] E)
    (hA : Summable fun n => ‖A n‖) (ψ : E) :
    HasFDerivAt (energy (∑' n, A n)) (∑' n, energyDeriv (A n) ψ) ψ := by
  have hderiv_norm : ∀ (B : E →L[ℝ] E) (x : E),
      ‖energyDeriv B x‖ ≤ 2 * ‖B‖ * ‖x‖ := by
    intro B x
    calc ‖energyDeriv B x‖
        ≤ ‖innerSL ℝ (B x)‖ + ‖(innerSL ℝ x).comp B‖ := norm_add_le _ _
      _ = ‖B x‖ + ‖(innerSL ℝ x).comp B‖ := by rw [innerSL_apply_norm]
      _ ≤ ‖B‖ * ‖x‖ + ‖x‖ * ‖B‖ := by
          refine add_le_add (B.le_opNorm x) ?_
          calc ‖(innerSL ℝ x).comp B‖ ≤ ‖innerSL ℝ x‖ * ‖B‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖x‖ * ‖B‖ := by rw [innerSL_apply_norm]
      _ = 2 * ‖B‖ * ‖x‖ := by ring
  have hu : Summable fun n => (2 * (‖ψ‖ + 1)) * ‖A n‖ :=
    Summable.mul_left _ hA
  have hbound : ∀ n, ∀ x ∈ Metric.ball ψ 1,
      ‖energyDeriv (A n) x‖ ≤ (2 * (‖ψ‖ + 1)) * ‖A n‖ := by
    intro n x hx
    have hxnorm : ‖x‖ ≤ ‖ψ‖ + 1 := by
      have hdist : ‖x - ψ‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      calc ‖x‖ = ‖ψ + (x - ψ)‖ := by rw [show ψ + (x - ψ) = x by abel]
        _ ≤ ‖ψ‖ + ‖x - ψ‖ := norm_add_le _ _
        _ ≤ ‖ψ‖ + 1 := by linarith
    refine (hderiv_norm (A n) x).trans ?_
    nlinarith [mul_nonneg (norm_nonneg (A n))
      (show (0 : ℝ) ≤ ‖ψ‖ + 1 - ‖x‖ by linarith)]
  have hf0 : Summable fun n => energy (A n) ψ := by
    refine Summable.of_norm_bounded (fun n => ‖ψ‖ ^ 2 * ‖A n‖)
      (Summable.mul_left _ hA) (fun n => ?_)
    calc ‖energy (A n) ψ‖ ≤ ‖ψ‖ * ‖A n ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖A n‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left ((A n).le_opNorm ψ) (norm_nonneg _)
      _ = ‖ψ‖ ^ 2 * ‖A n‖ := by ring
  have hderiv := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball ψ 1).isPreconnected
    (fun n x _ => hasFDerivAt_energy (A n) x) hbound
    (Metric.mem_ball_self one_pos) hf0 (Metric.mem_ball_self one_pos)
  refine hderiv.congr_of_eventuallyEq ?_
  exact Filter.EventuallyEq.of_eq (funext fun y => energy_tsum_eq A hA y)

end Variation

/-! ## 誤差評価つきの極限 -/

section ErrorBound

variable {F ι : Type*} [NormedAddCommGroup F]

/-- `K / c²` 型の誤差評価からは `c → ∞` での収束が従う。
評価が成り立つ範囲 `c ≥ 1` の外の振る舞いは結論に影響しない。 -/
theorem tendsto_of_norm_sub_le_div_sq {f : ℝ → F} {L : F} {K : ℝ}
    (h : ∀ c : ℝ, 1 ≤ c → ‖f c - L‖ ≤ K / c ^ 2) :
    Tendsto f atTop (𝓝 L) := by
  have hlim : Tendsto (fun c : ℝ => K / c ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    simpa [div_eq_mul_inv] using h1.const_mul K
  have hzero : Tendsto (fun c => f c - L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    exact h c hc
  have := hzero.add (tendsto_const_nhds (x := L))
  simpa using this

/-- 一様版：誤差評価の定数 `K` が枝 `i` に依らなければ、収束の閾値も
枝に依らない形で取れる。枝ごとに定数が異なる場合には、この一様性は
一般には成り立たない。 -/
theorem uniform_threshold_of_norm_sub_le_div_sq {f : ι → ℝ → F} {L : ι → F}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, ∀ c : ℝ, 1 ≤ c → ‖f i c - L i‖ ≤ K / c ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i, ∀ c : ℝ, C ≤ c → ‖f i c - L i‖ < ε := by
  intro ε hε
  have hlim : Tendsto (fun c : ℝ => K / c ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    simpa [div_eq_mul_inv] using h1.const_mul K
  obtain ⟨C₀, hC₀⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  refine ⟨max C₀ 1, fun i c hc => ?_⟩
  have hc1 : (1 : ℝ) ≤ c := le_trans (le_max_right C₀ 1) hc
  have hc0 : C₀ ≤ c := le_trans (le_max_left C₀ 1) hc
  have hdist := hC₀ c hc0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg hK (pow_nonneg (by linarith) 2))] at hdist
  exact lt_of_le_of_lt (h i c hc1) hdist

end ErrorBound

/-! ## モード和の尾部評価 -/

/-- 非負の重みが幾何級数的に減衰すれば、`N` 以降の尾部は
`C r^N / (1 - r)` 以下である。尾部は等比級数の和との比較で評価する。 -/
theorem tsum_tail_le_of_geometric_bound {w : ℕ → ℝ} {C r : ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ n, w n ≤ C * r ^ n) (N : ℕ) :
    ∑' n, w (n + N) ≤ C * r ^ N / (1 - r) := by
  have hbound : ∀ n, w (n + N) ≤ (C * r ^ N) * r ^ n := by
    intro n
    refine (hw (n + N)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have hsumm : Summable fun n => (C * r ^ N) * r ^ n :=
    Summable.mul_left _ (summable_geometric_of_lt_one hr0 hr1)
  have hwsumm : Summable fun n => w (n + N) :=
    Summable.of_nonneg_of_le (fun n => hw0 (n + N)) hbound hsumm
  calc ∑' n, w (n + N) ≤ ∑' n, (C * r ^ N) * r ^ n :=
        tsum_le_tsum hbound hwsumm hsumm
    _ = (C * r ^ N) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = C * r ^ N / (1 - r) := by rw [div_eq_mul_inv]

end

end CFT.AnalysisUpgradeApp
