/-
  二つの β の同一性：鎖の周期と量子化パラメータの分離

  同じ文字 β が二つの量に使われている。
  * 鎖の周期 β_chain：中心の間隔。β_chain → ∞ が単一中心の極限、
    β_chain → 0 が円柱型の極限に対応し、β_chain = π/2 で先頭項の
    係数が円柱型の係数と一致する。
  * 量子化パラメータ β_q = 3π²/g²：真空定数 c₀ = β_q·E と、
    スケール μ での走り β_q(μ) = β₀ + (5/2)·log(μ/μ₀)
    （基本表現ディラック場 1 味・質量ゼロのもとでの漂い係数 5/2）
    に現れる。

  両者はどちらも無次元であるため、次元だけでは同一性は否定されない。
  しかし同一性は定義からは従わない。座標のスケール変換は周期だけを
  動かし、結合定数から決まる β_q は動かさない。したがって
  β_chain = β_q は、スケールを固定する追加の条件（マッチング条件）
  として課されるべきものであり、記号の同一視で済ませることはできない。

  境界項の評価 ΔS(β_chain) = π³ℓ²/(4G·β_chain²) については注意が要る。
  これは解でない配位の上での境界項の評価であり、鞍点の作用ではない。
  ここではこの形を仮定したときの帰結だけを条件付きで閉じる：
  * ΔS は β_chain の狭義減少関数で、有限の β_chain に停留点はない。
    作用が周期に依らない平坦なモジュライ（カロロン型）とは異なる。
    したがって β_chain は ΔS の最小化では決まらず、同一性・マッチング・
    測度のいずれか、あるいは真の鞍点の異なる作用形によって決まるほかない。
  * 同一性 β_chain = β_q と関係 ℓ²/G = 4π/g²（ħ = 1 の規約）のもとでは
    ΔS = g²/9 となり、振幅は単独の重み exp(−g²/9) になる。逆に
    ΔS = g²/9 からは同一性が戻る。
  * β_chain が独立な集団座標で測度が dβ_chain のままなら、族の上の
    積分 ∫exp(−ΔS(β_chain)) dβ_chain は発散する。β_chain ≥ 1 では
    被積分関数が正の定数以上に留まるためである。独立な周期を取るなら、
    減衰する測度・切断・同一性のいずれかが別途必要である。

  走りとの両立も条件を与える。β_chain がスケールに依らない幾何的な
  周期である限り、同一性 β_chain = β_q(μ) は高々一つのスケールでしか
  成り立たない。β_q は 1 e-fold あたり 5/2 だけ漂うからである。
  同一性を全スケールで保つなら周期自体が同じ漂いを持たなければならず、
  スケールを周期で決める読み μ ~ 1/β_chain では自己無撞着条件
  β_chain + (5/2)·log β_chain = 定数 が現れ、その解は一意である。

  量子化との両立も離散性を与える。同一性のもとで c₀ = β_q·E が
  偶整数（指標 1 の部門）なら、周期は β_chain = 2n/E という離散集合に
  入る。とくに係数一致点 β_chain = π/2 は、E = 1 の読みでは整数にも
  半整数にもならず、β_q = π/2 は g² = 6π を強制する。

  残る核心は真の鞍点そのものである。真の解の族に周期パラメータが
  あるか、その作用が周期にどう依るか、周期が結合定数で決まるかは、
  ここでは決めていない。上の帰結はすべて、境界項の形と走りの形を
  入力とした条件付きのものである。
-/
import Mathlib

open Filter Topology Set intervalIntegral

namespace CFT.TwoBeta

/-- 量子化パラメータ β_q = 3π²/g²。 -/
noncomputable def betaQ (g : ℝ) : ℝ := 3 * Real.pi ^ 2 / g ^ 2

/-- 鎖の周期 β_chain に対する境界項の評価
    ΔS(β_chain) = π³ℓ²/(4G·β_chain²)。
    解でない配位の上での評価であり、鞍点の作用ではない。 -/
noncomputable def deltaS (ell G betaChain : ℝ) : ℝ :=
  (Real.pi ^ 3 * ell ^ 2 / (4 * G)) / betaChain ^ 2

/-- スケール μ での走り β_q(μ) = β₀ + (5/2)·log(μ/μ₀)。
    漂い係数 5/2 は基本表現ディラック場 1 味・質量ゼロの読みによる。 -/
noncomputable def betaRun (beta0 mu mu0 : ℝ) : ℝ :=
  beta0 + (5 / 2) * Real.log (mu / mu0)

/-! ### 記号の分離：同一性は定義から従わない -/

theorem betaQ_pos {g : ℝ} (hg : g ≠ 0) : 0 < betaQ g := by
  unfold betaQ
  positivity

/-- β_q が決めるのは g² であり、g の符号は決まらない。 -/
theorem betaQ_eq_iff_sq_eq {g₁ g₂ : ℝ} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    betaQ g₁ = betaQ g₂ ↔ g₁ ^ 2 = g₂ ^ 2 := by
  unfold betaQ
  have hpi : (3 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have := (div_eq_div_iff (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)).mp h
    have h' : g₂ ^ 2 = g₁ ^ 2 := by
      apply mul_left_cancel₀ hpi
      linear_combination this
    exact h'.symm
  · intro h
    rw [h]

/-- 正であること（無次元性）だけでは二つの β は同一にならない。
    等しい組と等しくない組の両方が正の範囲に存在する。 -/
theorem identity_not_forced_by_positivity :
    (∃ bc bq : ℝ, 0 < bc ∧ 0 < bq ∧ bc = bq) ∧
    (∃ bc bq : ℝ, 0 < bc ∧ 0 < bq ∧ bc ≠ bq) :=
  ⟨⟨1, 1, one_pos, one_pos, rfl⟩, ⟨1, 2, one_pos, by norm_num, by norm_num⟩⟩

/-- 座標のスケール変換は周期だけを動かす。λ ≠ 1 のスケール変換の
    後では、もとの同一性 β_chain = β_q は保たれない。同一性は
    スケールを固定する追加の条件である。 -/
theorem scale_breaks_identity {lam bc bq : ℝ} (hbc : bc ≠ 0)
    (hlam : lam ≠ 1) (hid : bc = bq) : lam * bc ≠ bq := by
  intro h
  rw [← hid] at h
  have : (lam - 1) * bc = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h2
  · exact hlam (by linarith)
  · exact hbc h2

/-- 周期がスケール変換で不変なのは λ = 1 か周期が消える場合に限る。 -/
theorem scale_fixed_iff {lam bc : ℝ} :
    lam * bc = bc ↔ lam = 1 ∨ bc = 0 := by
  constructor
  · intro h
    have : (lam - 1) * bc = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  · rintro (rfl | rfl) <;> simp

/-! ### 境界項の評価の周期依存性（条件付き） -/

theorem deltaS_pos {ell G bc : ℝ} (hell : ell ≠ 0) (hG : 0 < G)
    (hbc : bc ≠ 0) : 0 < deltaS ell G bc := by
  unfold deltaS
  positivity

/-- ΔS は周期の狭義減少関数である。平坦なモジュライではない。 -/
theorem deltaS_strictAnti {ell G bc₁ bc₂ : ℝ} (hell : ell ≠ 0)
    (hG : 0 < G) (h₁ : 0 < bc₁) (h₂ : bc₁ < bc₂) :
    deltaS ell G bc₂ < deltaS ell G bc₁ := by
  unfold deltaS
  have hC : 0 < Real.pi ^ 3 * ell ^ 2 / (4 * G) := by positivity
  have hsq : bc₁ ^ 2 < bc₂ ^ 2 := by
    apply pow_lt_pow_left₀ h₂ (le_of_lt h₁) (by norm_num)
  exact div_lt_div_of_pos_left hC (by positivity) hsq

/-- 周期を 2 倍にすると ΔS は 1/4 になる。 -/
theorem deltaS_two_mul {ell G bc : ℝ} (hbc : bc ≠ 0) :
    deltaS ell G (2 * bc) = deltaS ell G bc / 4 := by
  unfold deltaS
  field_simp
  ring

/-- ΔS の微分は −2ΔS/β_chain。 -/
theorem deltaS_deriv {ell G bc : ℝ} (hbc : bc ≠ 0) :
    deriv (deltaS ell G) bc = -2 * deltaS ell G bc / bc := by
  have h : HasDerivAt (deltaS ell G)
      (-2 * deltaS ell G bc / bc) bc := by
    unfold deltaS
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * bc) bc := by
      simpa using hasDerivAt_pow 2 bc
    have hinv := hpow.inv (pow_ne_zero 2 hbc)
    have hmul := hinv.const_mul (Real.pi ^ 3 * ell ^ 2 / (4 * G))
    convert hmul using 1
    field_simp
    have key : bc * bc⁻¹ ^ 4 = bc⁻¹ ^ 3 := by field_simp; ring
    linear_combination
      -(Real.pi ^ 3 * ell ^ 2 * G⁻¹ * (-1 / 2)) * key
  exact h.deriv

/-- ΔS の微分は負である。有限の周期に停留点はない。 -/
theorem deltaS_deriv_neg {ell G bc : ℝ} (hell : ell ≠ 0) (hG : 0 < G)
    (hbc : 0 < bc) : deriv (deltaS ell G) bc < 0 := by
  rw [deltaS_deriv (ne_of_gt hbc)]
  have hpos := deltaS_pos hell hG (ne_of_gt hbc)
  have hpos2 : 0 < 2 * deltaS ell G bc / bc := by positivity
  have heq : -2 * deltaS ell G bc / bc = -(2 * deltaS ell G bc / bc) := by ring
  rw [heq]
  linarith

/-- 停留条件 dΔS/dβ_chain = 0 は有限の正の周期では満たされない。
    周期は ΔS の最小化では決まらない。 -/
theorem deltaS_no_stationary {ell G bc : ℝ} (hell : ell ≠ 0)
    (hG : 0 < G) (hbc : 0 < bc) : deriv (deltaS ell G) bc ≠ 0 :=
  ne_of_lt (deltaS_deriv_neg hell hG hbc)

/-- ΔS は定数関数ではない（作用が周期に依らない場合との対照）。 -/
theorem deltaS_not_constant {ell G : ℝ} (hell : ell ≠ 0) (hG : 0 < G) :
    deltaS ell G 1 ≠ deltaS ell G 2 :=
  ne_of_gt (deltaS_strictAnti hell hG one_pos (by norm_num))

/-- 周期を大きくすると ΔS は 0 に近づく。下限 0 は有限の周期では
    達成されない。 -/
theorem deltaS_tendsto_zero {ell G : ℝ} :
    Tendsto (deltaS ell G) atTop (𝓝 0) := by
  unfold deltaS
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))

/-- 周期を 0 に近づけると ΔS は発散する。 -/
theorem deltaS_tendsto_atTop {ell G : ℝ} (hell : ell ≠ 0) (hG : 0 < G) :
    Tendsto (deltaS ell G) (𝓝[>] 0) atTop := by
  have hC : 0 < Real.pi ^ 3 * ell ^ 2 / (4 * G) := by positivity
  have hsq : Tendsto (fun bc : ℝ => bc ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun bc : ℝ => bc ^ 2) := by continuity
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with bc hbc
      simp only [mem_Ioi] at hbc ⊢
      positivity
  have hinv : Tendsto (fun bc : ℝ => (bc ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hmul := hinv.const_mul_atTop hC
  refine hmul.congr (fun bc => ?_)
  unfold deltaS
  exact (div_eq_mul_inv _ _).symm

/-! ### 同一性のもとでの診断的な値 -/

/-- 同一性 β_chain = β_q と関係 ℓ²/G = 4π/g²（ħ = 1 の規約）の
    もとでは ΔS = g²/9。境界項の形を入力とした条件付きの帰結であり、
    鞍点の作用の値ではない。 -/
theorem deltaS_eq_g_sq_div_nine {ell G g bc : ℝ} (hg : g ≠ 0)
    (hG : G ≠ 0) (hrel : ell ^ 2 / G = 4 * Real.pi / g ^ 2)
    (hid : bc = betaQ g) : deltaS ell G bc = g ^ 2 / 9 := by
  unfold deltaS betaQ at *
  rw [hid]
  have hell : ell ^ 2 = 4 * Real.pi * G / g ^ 2 := by
    field_simp at hrel ⊢
    linear_combination hrel
  rw [hell]
  field_simp
  ring

/-- 逆向き：関係 ℓ²/G = 4π/g² のもとで ΔS = g²/9 ならば、
    正の周期については同一性 β_chain = β_q が戻る。 -/
theorem identity_of_deltaS_eq {ell G g bc : ℝ} (hg : g ≠ 0)
    (hG : 0 < G) (hbc : 0 < bc)
    (hrel : ell ^ 2 / G = 4 * Real.pi / g ^ 2)
    (hval : deltaS ell G bc = g ^ 2 / 9) : bc = betaQ g := by
  have hell : ell ^ 2 = 4 * Real.pi * G / g ^ 2 := by
    field_simp at hrel ⊢
    linear_combination hrel
  have hsq : bc ^ 2 = (betaQ g) ^ 2 := by
    unfold deltaS at hval
    rw [hell] at hval
    unfold betaQ
    field_simp at hval ⊢
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hG' : G ≠ 0 := ne_of_gt hG
    nlinarith [hval, sq_pos_of_ne_zero hg, sq_pos_of_ne_zero hpi]
  have hbq : 0 < betaQ g := betaQ_pos hg
  nlinarith [hsq, hbc, hbq, sq_nonneg (bc - betaQ g),
    mul_pos hbc hbq]

/-- 同一性のもとでの単独の重み exp(−ΔS) = exp(−g²/9) は (0, 1) にある。 -/
theorem weight_single_mem {ell G g bc : ℝ} (hg : g ≠ 0) (hG : G ≠ 0)
    (hrel : ell ^ 2 / G = 4 * Real.pi / g ^ 2) (hid : bc = betaQ g) :
    Real.exp (-deltaS ell G bc) = Real.exp (-(g ^ 2 / 9)) ∧
    0 < Real.exp (-(g ^ 2 / 9)) ∧ Real.exp (-(g ^ 2 / 9)) < 1 := by
  rw [deltaS_eq_g_sq_div_nine hg hG hrel hid]
  refine ⟨rfl, Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  have : 0 < g ^ 2 / 9 := by positivity
  linarith

/-- 重み exp(−ΔS) は周期の狭義増加関数である。 -/
theorem weight_strictMono {ell G bc₁ bc₂ : ℝ} (hell : ell ≠ 0)
    (hG : 0 < G) (h₁ : 0 < bc₁) (h₂ : bc₁ < bc₂) :
    Real.exp (-deltaS ell G bc₁) < Real.exp (-deltaS ell G bc₂) := by
  apply Real.exp_lt_exp.mpr
  have := deltaS_strictAnti hell hG h₁ h₂
  linarith

/-! ### 独立な周期の族の積分は発散する -/

/-- β_chain ≥ 1 では重みが正の定数 exp(−ΔS(1)) 以上に留まるため、
    区間 [1, R] 上の族の積分は (R − 1)·exp(−ΔS(1)) 以上である。 -/
theorem family_integral_lower {ell G R : ℝ} (hell : ell ≠ 0)
    (hG : 0 < G) (hR : 1 ≤ R) :
    (R - 1) * Real.exp (-deltaS ell G 1) ≤
      ∫ bc in (1 : ℝ)..R, Real.exp (-deltaS ell G bc) := by
  have hcont : ContinuousOn (fun bc : ℝ => Real.exp (-deltaS ell G bc))
      (Set.uIcc 1 R) := by
    apply ContinuousOn.rexp
    apply ContinuousOn.neg
    unfold deltaS
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro bc hbc
      simp only [Set.uIcc_of_le hR, Set.mem_Icc] at hbc
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le one_pos hbc.1))
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hR
    (intervalIntegral.intervalIntegrable_const (Real.exp (-deltaS ell G 1)))
    hcont.intervalIntegrable
    (fun bc hbc => by
      simp only [Set.mem_Icc] at hbc
      by_cases h1 : bc = 1
      · rw [h1]
      · have hlt : (1 : ℝ) < bc := lt_of_le_of_ne hbc.1 (Ne.symm h1)
        exact le_of_lt (weight_strictMono hell hG one_pos hlt))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono

/-- したがって族の積分は有界でない。独立な周期を集団座標として
    積分するなら、減衰する測度・切断・同一性のいずれかが別途必要である。 -/
theorem family_integral_unbounded {ell G : ℝ} (hell : ell ≠ 0)
    (hG : 0 < G) :
    ∀ M : ℝ, ∃ R : ℝ, 1 ≤ R ∧
      M < ∫ bc in (1 : ℝ)..R, Real.exp (-deltaS ell G bc) := by
  intro M
  have hw : 0 < Real.exp (-deltaS ell G 1) := Real.exp_pos _
  refine ⟨max 1 (M / Real.exp (-deltaS ell G 1) + 2), le_max_left _ _, ?_⟩
  have hR : (1 : ℝ) ≤ max 1 (M / Real.exp (-deltaS ell G 1) + 2) :=
    le_max_left _ _
  have hbound := family_integral_lower hell hG hR
  have hge : M / Real.exp (-deltaS ell G 1) + 2 ≤
      max 1 (M / Real.exp (-deltaS ell G 1) + 2) := le_max_right _ _
  have hmul : M < (max 1 (M / Real.exp (-deltaS ell G 1) + 2) - 1) *
      Real.exp (-deltaS ell G 1) := by
    have h1 : M / Real.exp (-deltaS ell G 1) + 1 ≤
        max 1 (M / Real.exp (-deltaS ell G 1) + 2) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hw)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hw), one_mul] at h2
    linarith
  linarith

/-! ### 走りとの両立 -/

/-- 走りの差はスケールの比の対数で決まる。 -/
theorem betaRun_sub {beta0 mu₁ mu₂ mu0 : ℝ} (h₁ : 0 < mu₁)
    (h₂ : 0 < mu₂) (h0 : 0 < mu0) :
    betaRun beta0 mu₂ mu0 - betaRun beta0 mu₁ mu0 =
      (5 / 2) * Real.log (mu₂ / mu₁) := by
  unfold betaRun
  rw [Real.log_div (ne_of_gt h₂) (ne_of_gt h0),
    Real.log_div (ne_of_gt h₁) (ne_of_gt h0),
    Real.log_div (ne_of_gt h₂) (ne_of_gt h₁)]
  ring

/-- 1 e-fold あたりの漂いは 5/2 である。 -/
theorem betaRun_efold {beta0 mu mu0 : ℝ} (hmu : 0 < mu)
    (h0 : 0 < mu0) :
    betaRun beta0 (Real.exp 1 * mu) mu0 - betaRun beta0 mu mu0 = 5 / 2 := by
  rw [betaRun_sub hmu (by positivity) h0]
  have : Real.exp 1 * mu / mu = Real.exp 1 := by
    field_simp
  rw [this, Real.log_exp]
  norm_num

/-- スケールに依らない周期との同一性は高々一つのスケールでしか
    成り立たない。二つのスケールで同一性が成り立てばスケールは等しい。 -/
theorem identity_at_most_one_scale {bc beta0 mu₁ mu₂ mu0 : ℝ}
    (h₁ : 0 < mu₁) (h₂ : 0 < mu₂) (h0 : 0 < mu0)
    (hid₁ : bc = betaRun beta0 mu₁ mu0)
    (hid₂ : bc = betaRun beta0 mu₂ mu0) : mu₁ = mu₂ := by
  have hdiff : betaRun beta0 mu₂ mu0 - betaRun beta0 mu₁ mu0 = 0 := by
    rw [← hid₁, ← hid₂]; ring
  rw [betaRun_sub h₁ h₂ h0] at hdiff
  have hlog : Real.log (mu₂ / mu₁) = 0 := by linarith
  have hratio : mu₂ / mu₁ = 1 := by
    have := Real.exp_log (show (0:ℝ) < mu₂ / mu₁ by positivity)
    rw [hlog, Real.exp_zero] at this
    exact this.symm
  field_simp at hratio
  linarith

/-- 同一性を保つ周期は β_q と同じ漂いを持たなければならない。 -/
theorem running_identity_drift {bc₁ bc₂ beta0 mu₁ mu₂ mu0 : ℝ}
    (h₁ : 0 < mu₁) (h₂ : 0 < mu₂) (h0 : 0 < mu0)
    (hid₁ : bc₁ = betaRun beta0 mu₁ mu0)
    (hid₂ : bc₂ = betaRun beta0 mu₂ mu0) :
    bc₂ - bc₁ = (5 / 2) * Real.log (mu₂ / mu₁) := by
  rw [hid₁, hid₂, betaRun_sub h₁ h₂ h0]

/-- スケールを周期で決める読み μ ~ 1/β_chain の自己無撞着条件
    β + (5/2)·log β = K は、正の解をちょうど一つ持つ。 -/
theorem self_consistent_unique (K : ℝ) :
    ∃! bc : ℝ, 0 < bc ∧ bc + (5 / 2) * Real.log bc = K := by
  set h : ℝ → ℝ := fun bc => bc + (5 / 2) * Real.log bc with hh
  have hmono : StrictMonoOn h (Set.Ioi 0) := by
    intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    have hlog : Real.log a < Real.log b := Real.log_lt_log ha hab
    simp only [hh]
    linarith
  have hex : ∃ bc : ℝ, 0 < bc ∧ h bc = K := by
    set a : ℝ := Real.exp (-|K| - 1) with ha
    set b : ℝ := |K| + 3 with hb
    have ha_pos : 0 < a := Real.exp_pos _
    have hb_pos : 0 < b := by positivity
    have hab : a ≤ b := by
      have h1 : a ≤ 1 := by
        rw [ha, Real.exp_le_one_iff]
        have : (0:ℝ) ≤ |K| := abs_nonneg K
        linarith
      have h2 : (1:ℝ) ≤ b := by
        have : (0:ℝ) ≤ |K| := abs_nonneg K
        linarith
      linarith
    have hcont : ContinuousOn h (Set.Icc a b) := by
      apply ContinuousOn.add continuousOn_id
      apply ContinuousOn.mul continuousOn_const
      apply Real.continuousOn_log.mono
      intro x hx
      simp only [Set.mem_Icc] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
    have hle : h a ≤ K := by
      have hloga : Real.log a = -|K| - 1 := by rw [ha, Real.log_exp]
      have ha1 : a ≤ 1 := by
        rw [ha, Real.exp_le_one_iff]
        have : (0:ℝ) ≤ |K| := abs_nonneg K
        linarith
      simp only [hh]
      rw [hloga]
      have hK : -|K| ≤ K := neg_abs_le K
      nlinarith [abs_nonneg K]
    have hge : K ≤ h b := by
      have hlogb : 0 ≤ Real.log b := by
        apply Real.log_nonneg
        have : (0:ℝ) ≤ |K| := abs_nonneg K
        linarith
      simp only [hh]
      have hK : K ≤ |K| := le_abs_self K
      linarith
    obtain ⟨bc, hbc_mem, hbc_eq⟩ :=
      intermediate_value_Icc hab hcont ⟨hle, hge⟩
    exact ⟨bc, lt_of_lt_of_le ha_pos hbc_mem.1, hbc_eq⟩
  obtain ⟨bc, hbc_pos, hbc_eq⟩ := hex
  refine ⟨bc, ⟨hbc_pos, hbc_eq⟩, ?_⟩
  rintro bc' ⟨hbc'_pos, hbc'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hbc'_pos hbc_pos hlt
    simp only [hh] at this
    have hbc_eq' : bc + (5 / 2) * Real.log bc = K := hbc_eq
    rw [hbc'_eq, hbc_eq'] at this
    exact lt_irrefl _ this
  · have := hmono hbc_pos hbc'_pos hgt
    simp only [hh] at this
    have hbc_eq' : bc + (5 / 2) * Real.log bc = K := hbc_eq
    rw [hbc_eq', hbc'_eq] at this
    exact lt_irrefl _ this

/-! ### 量子化との両立 -/

/-- 同一性のもとで真空定数 c₀ = β_q·E が偶整数なら、周期は
    離散集合 {2n/E} に入る。連続なモジュライではない。 -/
theorem identity_quantization_discrete {bc g E : ℝ} {n : ℤ}
    (hE : E ≠ 0) (hid : bc = betaQ g)
    (hc0 : betaQ g * E = 2 * n) : bc = 2 * n / E := by
  rw [hid]
  field_simp
  linarith [hc0]

/-- 係数一致点 π/2 は整数ではない。 -/
theorem pi_half_not_int : ¬ ∃ n : ℤ, Real.pi / 2 = n := by
  rintro ⟨n, hn⟩
  have hpi : Real.pi = 2 * n := by linarith [hn]
  have hirr := irrational_pi
  rw [hpi] at hirr
  exact hirr ⟨2 * n, by push_cast; ring⟩

/-- 係数一致点 π/2 は半整数でもない。 -/
theorem pi_half_not_half_int :
    ¬ ∃ n : ℤ, Real.pi / 2 = n + 1 / 2 := by
  rintro ⟨n, hn⟩
  have hpi : Real.pi = 2 * n + 1 := by linarith [hn]
  have hirr := irrational_pi
  rw [hpi] at hirr
  exact hirr ⟨2 * n + 1, by push_cast; ring⟩

/-- β_q = π/2 は g² = 6π を強制する。 -/
theorem g_sq_of_betaQ_pi_half {g : ℝ} (hg : g ≠ 0)
    (h : betaQ g = Real.pi / 2) : g ^ 2 = 6 * Real.pi := by
  unfold betaQ at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at h
  exact mul_left_cancel₀ hpi
    (by linear_combination -h : Real.pi * g ^ 2 = Real.pi * (6 * Real.pi))

/-- 係数一致点 β_chain = π/2 と同一性と E = 1 の整数・半整数量子化は
    両立しない。 -/
theorem br_matching_incompatible {bc g : ℝ}
    (hbc : bc = Real.pi / 2) (hid : bc = betaQ g) :
    (¬ ∃ n : ℤ, betaQ g = n) ∧ (¬ ∃ n : ℤ, betaQ g = n + 1 / 2) := by
  have h : betaQ g = Real.pi / 2 := by rw [← hid, hbc]
  constructor
  · rintro ⟨n, hn⟩
    exact pi_half_not_int ⟨n, by rw [← h, hn]⟩
  · rintro ⟨n, hn⟩
    exact pi_half_not_half_int ⟨n, by rw [← h, hn]⟩

/-- β_q から g² が戻る：g² = 3π²/β_q。 -/
theorem g_sq_eq_of_betaQ {g : ℝ} (hg : g ≠ 0) :
    g ^ 2 = 3 * Real.pi ^ 2 / betaQ g := by
  unfold betaQ
  field_simp

end CFT.TwoBeta
