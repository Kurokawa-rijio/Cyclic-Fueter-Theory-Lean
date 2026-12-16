/-
  位相和・α セクターと L²(ℝ, dK) の同定に向けた一段。

  喉の生成を重み w の幾何級数として模型化し、次の小葉に分けて証明する。

  (i)   位相和の収束分類：幾何級数 ∑ wᵏ が収束するのは ‖w‖ < 1 のときに
        限る。とくに位相 w = e^{iα}（‖w‖ = 1）そのものの位相和は収束
        しない。α セクターの重みは、減衰 r < 1 を入れた r·e^{iα} の
        和として初めて定義でき、r → 1⁻ の極限は α ≢ 0 (mod 2π) では
        1/(1 − e^{iα}) に、α ≡ 0 では発散する。w ≠ 1、‖w‖ = 1 では
        部分和は有界で、Cesàro 平均は 0 に収束する。
  (ii)  L²(ℝ, dK) 本体：スカラー倍 c • f（c ≠ 0）は全単射であり、
        ノルムを ‖c‖ 倍する。したがって α セクターで位相和がスカラー倍に
        潰れても、L²(ℝ, dK) 自体は 1 次元には潰れない。実際、互いに
        素な台を持つ指示関数は直交する非零ベクトルを与え、一次独立である。
        1 次元化が起こりうるのは、固定される側の自由度についてであり、
        残る側のヒルベルト空間についてではない。
  (iii) 座標 K の固有ベクトルは L²(ℝ, dK) に存在しない：
        (K − α) f(K) = 0 がほとんど至る所で成り立てば f = 0 である。
        α は L² のベクトルとしてではなく、スペクトルの値として現れる。
  (iv)  離散模型 ℓ²(ℤ) でも、単位位相を固有値とするシフトの固有ベクトルは
        存在しない。係数の絶対値が一定になるため、二乗可和性と両立
        しない。あわせて ℓ²(ℤ) の Parseval 等式 ‖c‖² = ∑' ‖cₙ‖² と
        有限部分和による近似（完全性の有限段）を明示する。

  ここでは位相和の物理的な定義（どの減衰・どの正則化を選ぶか）と、
  連続スペクトルに対する一般化固有ベクトルの枠組みは証明しない。
  θ_YM は固定せず、α はセクターのラベルとして扱う。
-/
import Mathlib

namespace CFT.AlphaSectorL2

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- L²(ℝ, dK)：座標 K についての二乗可積分関数の空間。 -/
abbrev L2K : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- 位相和の有限部分和：重み w の喉を N 個まで足す。 -/
def topologyPartial (w : ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range N, w ^ k

/-! ## (i) 位相和の収束分類 -/

theorem topologyPartial_succ (w : ℂ) (N : ℕ) :
    topologyPartial w (N + 1) = topologyPartial w N + w ^ N := by
  simp [topologyPartial, Finset.sum_range_succ]

theorem topologyPartial_eq (w : ℂ) (hw : w ≠ 1) (N : ℕ) :
    topologyPartial w N = (1 - w ^ N) / (1 - w) := by
  rw [topologyPartial, geom_sum_eq hw]
  have h1 : (w - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  have h2 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  field_simp
  ring

/-- 位相和が収束するのは重みの絶対値が 1 未満のときに限る。 -/
theorem summable_topology_iff (w : ℂ) :
    Summable (fun k : ℕ => w ^ k) ↔ ‖w‖ < 1 := by
  constructor
  · intro h
    by_contra hw
    push_neg at hw
    have hterm := h.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hterm
    obtain ⟨N, hN⟩ := hterm 1 one_pos
    have h1 : (1 : ℝ) ≤ ‖w ^ N‖ := by
      rw [norm_pow]
      exact one_le_pow₀ hw
    have h2 := hN N le_rfl
    rw [dist_zero_right] at h2
    linarith
  · intro h
    exact summable_geometric_of_norm_lt_one h

theorem tsum_topology (w : ℂ) (hw : ‖w‖ < 1) :
    ∑' k : ℕ, w ^ k = (1 - w)⁻¹ :=
  tsum_geometric_of_norm_lt_one hw

/-- 位相そのものの重み e^{iα} では位相和は収束しない。 -/
theorem phase_not_summable (α : ℝ) :
    ¬ Summable (fun k : ℕ => (Complex.exp (α * Complex.I)) ^ k) := by
  rw [summable_topology_iff]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- w = 1 では部分和は N であり、無限に大きくなる。 -/
theorem topologyPartial_one (N : ℕ) :
    topologyPartial 1 N = N := by
  simp [topologyPartial]

theorem topologyPartial_one_norm (N : ℕ) :
    ‖topologyPartial 1 N‖ = N := by
  rw [topologyPartial_one]
  simp

/-- ‖w‖ = 1、w ≠ 1 では部分和は一様に有界である。 -/
theorem topologyPartial_bounded {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (N : ℕ) :
    ‖topologyPartial w N‖ ≤ 2 / ‖1 - w‖ := by
  rw [topologyPartial_eq w hw1 N, norm_div]
  have hnum : ‖(1 : ℂ) - w ^ N‖ ≤ 2 := by
    calc ‖(1 : ℂ) - w ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ N‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw]; norm_num
  have hpos : 0 < ‖(1 : ℂ) - w‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (Ne.symm hw1)
  exact div_le_div_of_nonneg_right hnum hpos.le |>.trans_eq (by ring)

/-- ‖w‖ = 1、w ≠ 1 では Cesàro 平均は 0 に収束する。 -/
theorem topologyPartial_cesaro {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    Tendsto (fun N : ℕ => topologyPartial w N / N) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ => (2 / ‖1 - w‖) / N) (fun N => ?_) ?_
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [norm_div, Complex.norm_natCast]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      exact div_le_div_of_nonneg_right (topologyPartial_bounded hw hw1 N) hNpos.le
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- 減衰 r < 1 を入れた位相和は収束し、閉じた形を持つ。 -/
theorem damped_phase_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    ∑' k : ℕ, ((r : ℂ) * Complex.exp (α * Complex.I)) ^ k
      = (1 - (r : ℂ) * Complex.exp (α * Complex.I))⁻¹ := by
  apply tsum_topology
  rw [norm_mul]
  have hphase : ‖Complex.exp (α * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
  rw [hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact hr1

/-- α ≢ 0 (mod 2π) では、減衰を外す極限 r → 1⁻ が存在する。 -/
theorem damped_phase_limit {α : ℝ}
    (hα : Complex.exp (α * Complex.I) ≠ 1) :
    Tendsto (fun r : ℝ => (1 - (r : ℂ) * Complex.exp (α * Complex.I))⁻¹)
      (𝓝[<] 1) (𝓝 (1 - Complex.exp (α * Complex.I))⁻¹) := by
  have hcont : Tendsto (fun r : ℝ => (1 : ℂ) - (r : ℂ) * Complex.exp (α * Complex.I))
      (𝓝 1) (𝓝 (1 - Complex.exp (α * Complex.I))) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 1) (𝓝 1) :=
      Complex.continuous_ofReal.tendsto 1
    simpa using tendsto_const_nhds.sub (h1.mul tendsto_const_nhds)
  have hne : (1 : ℂ) - Complex.exp (α * Complex.I) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hα)
  exact (hcont.inv₀ hne).mono_left nhdsWithin_le_nhds

/-- α = 0 では減衰を外す極限は発散する：和は 1/(1 − r) である。 -/
theorem damped_zero_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, (r : ℂ) ^ k = ((1 - r : ℝ) : ℂ)⁻¹ := by
  have h := damped_phase_tsum hr0 hr1 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h]
  push_cast
  ring_nf

theorem damped_zero_blowup :
    Tendsto (fun r : ℝ => (1 - r)⁻¹) (𝓝[<] 1) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((continuous_id : Continuous (fun r : ℝ => r)).tendsto 1)
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_Iio] at hr
    simp only [Set.mem_Ioi]
    linarith

/-! ## (ii) L²(ℝ, dK) 本体：スカラー倍は次元を潰さない -/

theorem l2k_smul_norm (c : ℂ) (f : L2K) : ‖c • f‖ = ‖c‖ * ‖f‖ :=
  norm_smul c f

theorem l2k_smul_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (fun f : L2K => c • f) := by
  intro f g h
  have := congrArg (fun x : L2K => c⁻¹ • x) h
  simpa [smul_smul, inv_mul_cancel₀ hc] using this

theorem l2k_smul_surjective {c : ℂ} (hc : c ≠ 0) :
    Function.Surjective (fun f : L2K => c • f) := by
  intro g
  exact ⟨c⁻¹ • g, by show c • (c⁻¹ • g) = g; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem l2k_smul_bijective {c : ℂ} (hc : c ≠ 0) :
    Function.Bijective (fun f : L2K => c • f) :=
  ⟨l2k_smul_injective hc, l2k_smul_surjective hc⟩

/-- 台 [0,1] の指示関数（L² の元として）。 -/
def indicator01 : L2K :=
  indicatorConstLp (s := Set.Icc (0:ℝ) 1) 2 measurableSet_Icc (by simp) 1

/-- 台 [2,3] の指示関数（L² の元として）。 -/
def indicator23 : L2K :=
  indicatorConstLp (s := Set.Icc (2:ℝ) 3) 2 measurableSet_Icc (by simp) 1

theorem indicator01_norm : ‖indicator01‖ = 1 := by
  rw [indicator01, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

theorem indicator23_norm : ‖indicator23‖ = 1 := by
  rw [indicator23, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num

theorem indicator01_ne_zero : indicator01 ≠ 0 := by
  intro h
  have hn := indicator01_norm
  rw [h, norm_zero] at hn
  exact one_ne_zero hn.symm

theorem indicator23_ne_zero : indicator23 ≠ 0 := by
  intro h
  have hn := indicator23_norm
  rw [h, norm_zero] at hn
  exact one_ne_zero hn.symm

/-- 素な台を持つ指示関数は直交する。 -/
theorem indicator_orthogonal :
    @inner ℂ L2K _ indicator01 indicator23 = 0 := by
  have hinner := L2.inner_indicatorConstLp_eq_setIntegral_inner (𝕜 := ℂ) (s := Set.Icc (0:ℝ) 1)
    indicator23 measurableSet_Icc (1 : ℂ) (by simp)
  rw [show indicator01 =
      indicatorConstLp (s := Set.Icc (0:ℝ) 1) 2 measurableSet_Icc (by simp) 1 from rfl,
    hinner]
  apply integral_eq_zero_of_ae
  have hmem := indicatorConstLp_coeFn_nmem (μ := (volume : Measure ℝ))
    (s := Set.Icc (2 : ℝ) 3) (c := (1 : ℂ)) (p := 2)
    (hs := measurableSet_Icc) (hμs := by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hmem] with x hx hx23
  have hx23' : x ∉ Set.Icc (2 : ℝ) 3 := by
    simp only [Set.mem_Icc] at hx ⊢
    intro hmem2
    linarith [hx.2, hmem2.1]
  have h0 : indicator23 x = 0 := hx23 hx23'
  rw [h0]
  simp

/-- L²(ℝ, dK) は 1 次元ではない：直交する非零ベクトルが一次独立である。 -/
theorem l2k_not_one_dim (a b : ℂ)
    (h : a • indicator01 + b • indicator23 = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    have h1 := congrArg (fun x : L2K => @inner ℂ L2K _ indicator01 x) h
    simp only [inner_add_right, inner_smul_right, indicator_orthogonal,
      mul_zero, add_zero, inner_zero_right] at h1
    have hnorm : @inner ℂ L2K _ indicator01 indicator01 = 1 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) indicator01
      rw [indicator01_norm] at this
      simpa using this
    rw [hnorm, mul_one] at h1
    exact h1
  have hb : b = 0 := by
    have h2 := congrArg (fun x : L2K => @inner ℂ L2K _ indicator23 x) h
    have horth : @inner ℂ L2K _ indicator23 indicator01 = 0 := by
      rw [← inner_conj_symm, indicator_orthogonal]
      simp
    simp only [inner_add_right, inner_smul_right, horth,
      mul_zero, zero_add, inner_zero_right] at h2
    have hnorm : @inner ℂ L2K _ indicator23 indicator23 = 1 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) indicator23
      rw [indicator23_norm] at this
      simpa using this
    rw [hnorm, mul_one] at h2
    exact h2
  exact ⟨ha, hb⟩

/-- 位相倍は L² のノルムと直交性を保つ。 -/
theorem phase_smul_norm (α : ℝ) (f : L2K) :
    ‖Complex.exp (α * Complex.I) • f‖ = ‖f‖ := by
  rw [l2k_smul_norm]
  simp [Complex.norm_exp_ofReal_mul_I]

theorem phase_smul_orthogonal (α : ℝ) :
    @inner ℂ L2K _ (Complex.exp (α * Complex.I) • indicator01)
      (Complex.exp (α * Complex.I) • indicator23) = 0 := by
  rw [inner_smul_left, inner_smul_right, indicator_orthogonal]
  simp

/-! ## (iii) 座標 K の固有ベクトルは L² に存在しない -/

/-- (K − α) f(K) = 0 a.e. ならば f = 0。α はスペクトルの値であり、
L² のベクトルではない。 -/
theorem coord_eigen_trivial (α : ℝ) (f : L2K)
    (h : ∀ᵐ K : ℝ ∂(volume : Measure ℝ), ((K : ℂ) - α) * f K = 0) : f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hne : ∀ᵐ K : ℝ ∂(volume : Measure ℝ), K ≠ α := by
    rw [ae_iff]
    simp [Real.volume_singleton]
  filter_upwards [h, hne] with K hK hKne
  have hfactor : ((K : ℂ) - α) ≠ 0 := by
    simp only [ne_eq, sub_eq_zero, Complex.ofReal_inj]
    exact hKne
  exact (mul_eq_zero.mp hK).resolve_left hfactor

/-- 座標の固有値方程式 K·f = α·f（a.e.）の解は自明なもののみ。 -/
theorem coord_eigen_eq_trivial (α : ℝ) (f : L2K)
    (h : ∀ᵐ K : ℝ ∂(volume : Measure ℝ), (K : ℂ) * f K = α * f K) : f = 0 := by
  apply coord_eigen_trivial α f
  filter_upwards [h] with K hK
  rw [sub_mul, hK, sub_self]

/-! ## (iv) 離散模型 ℓ²(ℤ)：シフトの固有ベクトルと Parseval -/

/-- ℓ²(ℤ) の Parseval 等式（ノルムの二乗の形）。 -/
theorem l2z_parseval (c : lp (fun _ : ℤ => ℂ) 2) :
    ‖c‖ ^ 2 = ∑' n : ℤ, ‖c n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) c
  norm_num at h
  rw [h]
  apply tsum_congr
  intro n
  rw [Complex.norm_eq_abs]

/-- 有限部分和は全体のノルム以下（Bessel 不等式の有限段）。 -/
theorem l2z_bessel_finite (c : lp (fun _ : ℤ => ℂ) 2) (s : Finset ℤ) :
    ∑ n ∈ s, ‖c n‖ ^ 2 ≤ ‖c‖ ^ 2 := by
  rw [l2z_parseval]
  have hsumm := (lp.memℓp c).summable (p := (2 : ℝ≥0∞)) (by norm_num)
  norm_num at hsumm
  have hsumm' : Summable (fun n : ℤ => ‖c n‖ ^ 2) :=
    hsumm.congr (fun n => by rw [Complex.norm_eq_abs])
  exact sum_le_tsum s (fun n _ => sq_nonneg _) hsumm'

/-- 有限台近似は ℓ²(ℤ) で収束する（完全性の有限段）。 -/
theorem l2z_hasSum_single (c : lp (fun _ : ℤ => ℂ) 2) :
    HasSum (fun n : ℤ => lp.single 2 n (c n)) c :=
  lp.hasSum_single (by norm_num) c

/-- 単位位相を固有値とするシフトの固有ベクトルは ℓ²(ℤ) に存在しない。 -/
theorem shift_eigen_trivial {lam : ℂ} (hlam : ‖lam‖ = 1)
    (c : lp (fun _ : ℤ => ℂ) 2)
    (h : ∀ n : ℤ, c (n + 1) = lam * c n) : c = 0 := by
  have hnorm_nat : ∀ n : ℕ, ‖c n‖ = ‖c 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : c ((k : ℤ) + 1) = lam * c k := h k
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, hk, norm_mul, hlam, one_mul]
      exact ih
  have hsumm := (lp.memℓp c).summable (p := (2 : ℝ≥0∞)) (by norm_num)
  norm_num at hsumm
  have hsumm_nat : Summable (fun n : ℕ => ‖c (n : ℤ)‖ ^ 2) :=
    (hsumm.comp_injective Int.ofNat_injective).congr
      (fun n => by simp [Complex.norm_eq_abs])
  have hconst : Summable (fun _ : ℕ => ‖c 0‖ ^ 2) :=
    hsumm_nat.congr (fun n => by rw [hnorm_nat n])
  have hc0 : ‖c 0‖ ^ 2 = 0 := by
    have hlim := hconst.tendsto_atTop_zero
    simpa using hlim
  have hc0' : c 0 = 0 := by
    have : ‖c 0‖ = 0 := by
      nlinarith [norm_nonneg (c 0)]
    exact norm_eq_zero.mp this
  apply lp.ext
  funext n
  simp only [lp.coeFn_zero, Pi.zero_apply]
  -- 前方向と後方向の帰納法で全成分が消える。
  have hforward : ∀ n : ℕ, c (n : ℤ) = 0 := by
    intro n
    induction n with
    | zero => simpa using hc0'
    | succ k ih =>
      have hk : c ((k : ℤ) + 1) = lam * c k := h k
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, hk]
      have : c (k : ℤ) = 0 := ih
      rw [this, mul_zero]
  have hbackward : ∀ n : ℕ, c (-(n : ℤ)) = 0 := by
    intro n
    induction n with
    | zero => simpa using hc0'
    | succ k ih =>
      have hk : c (-(k : ℤ)) = lam * c (-(k : ℤ) - 1) := by
        have := h (-(k : ℤ) - 1)
        rwa [sub_add_cancel] at this
      rw [ih] at hk
      have hlam0 : lam ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hlam
        exact one_ne_zero hlam.symm
      have hcast : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 := by push_cast; ring
      rw [hcast]
      exact (mul_eq_zero.mp hk.symm).resolve_left hlam0
  rcases le_or_lt 0 n with hn | hn
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hm]
    exact hforward m
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [hm]
    exact hbackward m

end

end CFT.AlphaSectorL2
