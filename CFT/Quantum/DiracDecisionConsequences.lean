/-
  基本表現ディラック場 1 味・質量ゼロの定義から従う帰結の組立て

  味数・表現・裸の質量は定義として選んだ値であり、証明で導かれた値ではない。
  この定義のもとで、θ̄ の消去と θ_YM 自体の地位の区別、b₀ = 20/3 のもとでの
  結合定数の走りとマッチング、ワイル二重項の偶数性による大域アノマリーの符号、
  実効質量 W/r の符号・大きさ・ギャップへの寄与を証明する。
  θ_YM の値そのものは固定されず、消去できるのは質量ゼロであることによる。
  存在定理に属する問題（真の鞍点とその上の零モードの数え）は扱わない。
-/
import Mathlib
import CFT.Quantum.DiracFundamentalDecision
import CFT.Quantum.DiracZeroModeAmplitude

namespace CFT.DiracDecisionConsequences

open CFT.DiracDecision

/-! ### θ̄ の消去と θ_YM の地位

質量ゼロではカイラル回転で θ_YM を消去できるが、これは θ_YM の値が
幾何から固定されたことではない。回転の角度は θ_YM ごとに選び直すものであり、
質量が非零になれば組の位相は消えず、物理的なのは組の位相だけである。 -/

/-- θ − 2α = 0 と θ − 2β = 0 なら α = β（実数としての一意性。角度として見れば π を法とする一意性に当たる） -/
theorem chiral_angle_unique_mod_pi {θ α β : ℝ}
    (hα : θ - 2 * α = 0) (hβ : θ - 2 * β = 0) : α - β = 0 := by
  linarith

/-- 質量が非零なら、どのカイラル回転でも組の位相は消えない。
    すなわち消去は質量ゼロの場合に限る。 -/
theorem thetaPhase_ne_zero_all_chiral {θ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (α : ℝ) :
    thetaPhase (θ - 2 * α) (Complex.exp (2 * α * Complex.I) * z) ≠ 0 := by
  rw [thetaPhase_chiral_invariant]
  exact thetaPhase_ne_zero_of_mass_ne_zero hz

/-- 組の位相は θ_YM の 2π 周期である。 -/
theorem thetaPhase_periodic (θ : ℝ) (z : ℂ) :
    thetaPhase (θ + 2 * Real.pi) z = thetaPhase θ z := by
  simp only [thetaPhase]
  have h : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, mul_assoc]
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- 質量ゼロでは組の位相そのものが消え、θ_YM の値によらない。 -/
theorem thetaPhase_mass_zero (θ : ℝ) : thetaPhase θ 0 = 0 := by
  simp [thetaPhase]

/-- 質量ゼロの消去は θ_YM の固定ではない：異なる θ_YM には
    異なる回転角が必要であり、共通の回転角では両方は消えない。 -/
theorem no_common_chiral_angle {θ₁ θ₂ : ℝ} (h : θ₁ ≠ θ₂) :
    ¬ ∃ α : ℝ, θ₁ - 2 * α = 0 ∧ θ₂ - 2 * α = 0 := by
  rintro ⟨α, h1, h2⟩
  exact h (by linarith)

/-! ### b₀ = 20/3 のもとでの走りとマッチング

β = 3π²/g² と置くと dβ/d ln μ = 3b₀/8 である。基本表現ディラック 1 味では
3b₀/8 = 5/2 であり、純ゲージの場合の 11/4 より 1/4 小さい。
マッチングスケール μ = 1/a では対数項が消え、スケールを変えると
β は傾き 5/2 で漂う。 -/

/-- 漂い係数：3b₀/8 = 5/2（b₀ = 20/3）。 -/
theorem drift_coefficient : (3 : ℚ) / 8 * (20 / 3) = 5 / 2 := by norm_num

/-- 純ゲージの場合との差は −1/4 である。 -/
theorem drift_difference_pure : (5 : ℚ) / 2 - 11 / 4 = -1 / 4 := by norm_num

/-- 味数に対する b₀ の公式と漸近自由性の条件：b₀ > 0 ⟺ 味数 < 11。 -/
theorem b0_flavours (n : ℚ) :
    CFT.F7.b0General 2 (1 / 2) n (1 / 2) 0 = 22 / 3 - 2 / 3 * n := by
  unfold CFT.F7.b0General
  ring

theorem b0_pos_iff_flavours_lt (n : ℚ) :
    0 < CFT.F7.b0General 2 (1 / 2) n (1 / 2) 0 ↔ n < 11 := by
  rw [b0_flavours]
  constructor <;> intro h <;> linarith

/-- 定義として選んだ味数 1 は漸近自由性の範囲内にある。 -/
theorem b0_decision_pos :
    0 < CFT.F7.b0General 2 (1 / 2) diracFlavours (1 / 2) 0 := by
  rw [b0_pos_iff_flavours_lt]
  norm_num [diracFlavours]

/-- スケール μ での β：β(μ) = β₀ + (5/2) log(μ/μ₀)。 -/
noncomputable def betaRun (β₀ μ μ₀ : ℝ) : ℝ :=
  β₀ + 5 / 2 * Real.log (μ / μ₀)

theorem betaRun_at_matching (β₀ μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0) :
    betaRun β₀ μ₀ μ₀ = β₀ := by
  simp [betaRun, div_self hμ₀]

/-- マッチングスケールを 1/a と取る形：μ = 1/a では
    β = β₀ + (5/2) log(1/(a μ₀)) であり、a μ₀ = 1 で対数項は消える。 -/
theorem betaRun_matching_inv (β₀ a μ₀ : ℝ) (ha : a ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (h : a * μ₀ = 1) : betaRun β₀ (1 / a) μ₀ = β₀ := by
  have h1 : (1 / a) / μ₀ = 1 := by
    rw [div_div, h, div_self one_ne_zero]
  simp only [betaRun, h1, Real.log_one, mul_zero, add_zero]

theorem betaRun_sub (β₀ μ₁ μ₂ μ₀ : ℝ) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂)
    (h₀ : 0 < μ₀) :
    betaRun β₀ μ₁ μ₀ - betaRun β₀ μ₂ μ₀ = 5 / 2 * Real.log (μ₁ / μ₂) := by
  simp only [betaRun]
  rw [Real.log_div (ne_of_gt h₁) (ne_of_gt h₀),
    Real.log_div (ne_of_gt h₂) (ne_of_gt h₀),
    Real.log_div (ne_of_gt h₁) (ne_of_gt h₂)]
  ring

/-- β はスケールの増加関数である（漸近自由性：μ が大きいほど g は小さい）。 -/
theorem betaRun_strictMono (β₀ μ₀ : ℝ) (h₀ : 0 < μ₀) :
    StrictMonoOn (fun μ => betaRun β₀ μ μ₀) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have h := betaRun_sub β₀ y x μ₀ hy hx h₀
  have hlog : 0 < Real.log (y / x) :=
    Real.log_pos (by rw [one_lt_div hx]; exact hxy)
  simp only []
  linarith

/-- 量子化条件 c₀ = βE はスケールとともに漂い、全スケールでは保たれない：
    E ≠ 0 なら β(μ)E の値は μ によって変わる。 -/
theorem c0_drifts {β₀ μ₀ E : ℝ} (h₀ : 0 < μ₀) (hE : E ≠ 0) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ 0 < μ₂ ∧
      betaRun β₀ μ₁ μ₀ * E ≠ betaRun β₀ μ₂ μ₀ * E := by
  refine ⟨μ₀, 2 * μ₀, h₀, by linarith, ?_⟩
  rw [betaRun_at_matching β₀ μ₀ (ne_of_gt h₀)]
  have hsub := betaRun_sub β₀ (2 * μ₀) μ₀ μ₀ (by linarith) h₀ h₀
  rw [betaRun_at_matching β₀ μ₀ (ne_of_gt h₀)] at hsub
  have hlog : Real.log (2 * μ₀ / μ₀) = Real.log 2 := by
    congr 1
    field_simp
  rw [hlog] at hsub
  intro heq
  have hβ : betaRun β₀ (2 * μ₀) μ₀ = β₀ := by
    have hcancel := mul_right_cancel₀ hE heq
    exact hcancel.symm
  rw [hβ] at hsub
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ### ワイル二重項の偶数性と大域アノマリーの符号

ディラック場 1 味はワイル二重項 2 個からなるため、符号 (−1)^{二重項数} は
味数によらず +1 である。ワイル二重項 1 個だけでは符号は −1 になる。 -/

theorem global_anomaly_sign_flavours (f : ℕ) :
    (-1 : ℤ) ^ (f * weylDoubletsPerDirac) = 1 := by
  rw [show f * weylDoubletsPerDirac = 2 * f by
    simp [weylDoubletsPerDirac]; ring]
  exact global_anomaly_sign_even f

theorem global_anomaly_sign_single_weyl : (-1 : ℤ) ^ 1 = -1 := by norm_num

/-- 符号は二重項数の偶奇で決まる。 -/
theorem global_anomaly_sign_eq_one_iff_even (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ↔ Even n := by
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    rw [hk, global_anomaly_sign_odd] at h
    norm_num at h
  · rintro ⟨k, rfl⟩
    simpa [two_mul] using global_anomaly_sign_even k

/-- 符号は積について乗法的である：二つの部門を合わせると符号は積になる。 -/
theorem global_anomaly_sign_add (m n : ℕ) :
    (-1 : ℤ) ^ (m + n) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ n := by
  rw [pow_add]

/-! ### 実効質量 m_eff = W/r の帰結

裸の質量はゼロであり、質量として現れるのは縮約で生じる W/r のみである。
符号は W と r の符号で決まり、大きさは |W|/|r|、ギャップ λ² + (W/r)² は
(W/r)² 以上であり、消えるのは λ = W = 0 の場合に限る（r ≠ 0）。 -/

theorem effMass_sign {W r : ℝ} (hW : 0 < W) (hr : 0 < r) :
    0 < effMass W r := by
  simp [effMass, div_pos hW hr]

theorem effMass_abs (W r : ℝ) : |effMass W r| = |W| / |r| := by
  simp [effMass, abs_div]

theorem effMass_smul_left (c W r : ℝ) : effMass (c * W) r = c * effMass W r := by
  simp [effMass, mul_div_assoc]

theorem effMass_eq_zero_iff {W r : ℝ} (hr : r ≠ 0) :
    effMass W r = 0 ↔ W = 0 := by
  simp [effMass, div_eq_zero_iff, hr]

/-- ギャップの下界：λ² + (W/r)² ≥ (W/r)²。 -/
theorem gap_ge_effMass_sq (lam W r : ℝ) :
    (W / r) ^ 2 ≤ lam ^ 2 + (W / r) ^ 2 := by
  have h : (0:ℝ) ≤ lam ^ 2 := sq_nonneg lam
  linarith

/-- ギャップが消えるのは λ = 0 かつ W = 0 の場合に限る（r ≠ 0）。
    首（W = 0）以外では実効質量がギャップを開く。 -/
theorem gap_eq_zero_iff {lam W r : ℝ} (hr : r ≠ 0) :
    lam ^ 2 + (W / r) ^ 2 = 0 ↔ lam = 0 ∧ W = 0 := by
  constructor
  · intro h
    have h1 : lam ^ 2 = 0 ∧ (W / r) ^ 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg lam, sq_nonneg (W / r)]
    refine ⟨pow_eq_zero h1.1, ?_⟩
    have h2 : W / r = 0 := pow_eq_zero h1.2
    exact (effMass_eq_zero_iff hr).mp h2
  · rintro ⟨rfl, rfl⟩
    simp

/-- 零モード因子への反映：W ≠ 0 では因子は消えず、W = 0 で消える。
    質量ゼロの定義のもとでも、幾何的質量が振幅を残す。 -/
theorem zero_mode_factor_decision {W r : ℝ} (hW : W ≠ 0) (hr : r ≠ 0)
    (n : ℕ) :
    CFT.DiracZeroModeAmplitude.zeroModeFactor (effMass W r) n ≠ 0 := by
  apply CFT.DiracZeroModeAmplitude.zero_mode_factor_massive _ n
  exact fun h => hW ((effMass_eq_zero_iff hr).mp h)

theorem zero_mode_factor_decision_neck {r : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    CFT.DiracZeroModeAmplitude.zeroModeFactor (effMass 0 r) n = 0 := by
  rw [effMass_neck]
  exact CFT.DiracZeroModeAmplitude.zero_mode_factor_massless hn

/-- 基本表現・電荷 1 では零モード指数は 1 であり、
    挿入 1 回の頂点が質量ゼロで非零になる形と両立する。 -/
theorem index_decision : (2 : ℝ) * (1 / 2) * 1 = 1 := by norm_num

/-! ### 組立て

定義として選んだ値（基本表現・1 味・質量ゼロ）のもとで証明された帰結：
θ̄ は消去可能だが θ_YM は固定されず、b₀ = 20/3 で漂い係数は 5/2、
大域アノマリーの符号は +1、実効質量は W/r で首以外ではギャップを開く。 -/

theorem decision_consequences_assembly (θ : ℝ) {W r : ℝ} (hr : r ≠ 0) :
    (∃ α : ℝ, θ - 2 * α = 0) ∧
    (¬ ∃ α : ℝ, θ - 2 * α = 0 ∧ (θ + 1) - 2 * α = 0) ∧
    CFT.F7.b0General 2 (1 / 2) diracFlavours (1 / 2) 0 = 20 / 3 ∧
    (3 : ℚ) / 8 * (20 / 3) = 5 / 2 ∧
    (-1 : ℤ) ^ (diracFlavours * weylDoubletsPerDirac) = 1 ∧
    (effMass W r = 0 ↔ W = 0) := by
  refine ⟨⟨θ / 2, by ring⟩, no_common_chiral_angle (by norm_num), ?_,
    drift_coefficient, global_anomaly_sign_flavours diracFlavours,
    effMass_eq_zero_iff hr⟩
  norm_num [diracFlavours, CFT.F7.b0General]

end CFT.DiracDecisionConsequences
