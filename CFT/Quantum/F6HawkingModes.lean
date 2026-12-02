/-
  F6: ホーキング温度を「周期の規則」なしでモードの解析から

  命題帳 F6。通常の導出（足場 `BlackHoleThermodynamics.conical_period`、
  `SchwarzschildTemperature`、`ReissnerNordstromTemperature`）はすべて
  Euclid 時間の周期性「円錐特異点がない ⇔ β = 4π/f₁」から温度を読む。
  ここではその規則を使わず、モード解析の代数的な核を形式化する:

  * 地平線を横切るモードの解析接続は、Kruskal 正振動数モードと
    外向きモードの混合を与え、その Bogoliubov 係数の比は
    |β_ω/α_ω|² = e^{−2πω/κ}（κ は表面重力）になる（解析接続そのものの
    厳密な構成は本モジュールの範囲外。下記「残り」参照）。
  * ボソン規格化 |α|² − |β|² = 1 と合わせると
    |α_ω|² = 1/(1 − e^{−2πω/κ})、|β_ω|² = e^{−2πω/κ}/(1 − e^{−2πω/κ})、
    したがって平均粒子数 ⟨n_ω⟩ = |β_ω|² は Planck 分布
    1/(e^{2πω/κ} − 1) の形になる。
  * これが熱分布 e^{−ω/T} の形と一致するのはちょうど T = κ/(2π) のときで、
    温度はこの同定から読む。Schwarzschild（κ = 1/(4M)）では
    T = 1/(8πM)、RN では T = (r₊ − r₋)/(4πr₊²) となり、周期の規則で得た
    既存の値と一致する（`schwarzschild_modeTemp`、
    `rn_modeTemp`、`rn_horizons_modeTemp`）。極限 RN では κ = 0 で
    温度 0 に整合する（`rn_extremal_modeTemp_zero`）。

  残り（正直な記録）:
  * 解析接続そのもの（Kruskal 座標でのモードの正則性、対数分岐の
    e^{−πω/κ} 因子の出現）の厳密な形式化はしていない。ここで形式化した
    のは、解析接続が出力する係数比を入力とした後の代数・同定の核である。
  * T → 0 極限での占有数の極限（ω > 0 で ⟨n_ω⟩ → 0）の
    Filter.Tendsto 形の証明も残る（指数の発散の形式化が要る）。

  sympy による照合: ω/T = 2πω/κ（T = κ/(2π)）、
  r/(1−r) = 1/(e^{2πω/κ} − 1)（r = e^{−2πω/κ}）、
  規格化からの A = 1/(1−r)・B = r/(1−r)、
  Schwarzschild で κ = f₁/2 = 1/(4M)、2π/κ = 8πM、
  RN で κ/(2π) = (r₊ − r₋)/(4πr₊²)。いずれも閉形式で一致。
-/
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Quantum.SchwarzschildTemperature
import CFT.Quantum.RNHorizons

namespace CFT.F6

open Real

/-! ### 定義:表面重力・モード由来の温度・Bogoliubov 係数比・Planck 占有数 -/

/-- モード解析から読む温度:T = κ/(2π)。周期の規則は使わない。 -/
noncomputable def modeTemp (κ : ℝ) : ℝ := κ / (2 * π)

/-- 解析接続が与える Bogoliubov 係数比 |β_ω/α_ω|² = e^{−2πω/κ}。 -/
noncomputable def modeRatioSq (κ ω : ℝ) : ℝ := Real.exp (-(2 * π * ω / κ))

/-- 平均粒子数 ⟨n_ω⟩ = |β_ω|² = 比/(1 − 比)(規格化 |α|² − |β|² = 1 のもと)。 -/
noncomputable def planckOcc (κ ω : ℝ) : ℝ :=
  modeRatioSq κ ω / (1 - modeRatioSq κ ω)

/-- Schwarzschild の表面重力:κ = f₁/2、f₁ = 1/(2M) なので κ = 1/(4M)。 -/
noncomputable def schwarzschildKappa (M : ℝ) : ℝ := 1 / (4 * M)

/-- RN の表面重力:κ = f′(r₊)/2 = (r₊ − r₋)/(2r₊²)。 -/
noncomputable def rnKappa (rp rm : ℝ) : ℝ := (rp - rm) / (2 * rp ^ 2)

/-! ### 温度の同定:比は e^{−ω/T} の形になる -/

/-- 傾き f₁ から κ = f₁/2 を作ると、モード温度は f₁/(4π)(周期側の値と同値)。 -/
theorem modeTemp_of_slope (f1 : ℝ) : modeTemp (f1 / 2) = f1 / (4 * π) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold modeTemp
  rw [div_div]
  congr 1
  ring

/-- 係数比は熱因子の形:比 = e^{−ω/T}、T = κ/(2π)。これが温度の同定。 -/
theorem ratio_eq_exp_neg_omega_div_temp (κ ω : ℝ) (hκ : κ ≠ 0) :
    modeRatioSq κ ω = Real.exp (-(ω / modeTemp κ)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold modeRatioSq modeTemp
  congr 1
  rw [div_div_eq_mul_div]
  congr 1
  ring

/-- 係数比は正。 -/
theorem ratio_pos (κ ω : ℝ) : 0 < modeRatioSq κ ω := by
  unfold modeRatioSq
  exact Real.exp_pos _

/-- κ, ω > 0 では係数比は 1 未満(地平線の外向きモードの抑制)。 -/
theorem ratio_lt_one (κ ω : ℝ) (hκ : 0 < κ) (hω : 0 < ω) :
    modeRatioSq κ ω < 1 := by
  have hneg : -(2 * π * ω / κ) < 0 := by
    have hpos : 0 < 2 * π * ω / κ :=
      div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hω) hκ
    linarith
  have h := Real.exp_lt_exp.mpr hneg
  rwa [Real.exp_zero] at h

/-- ω = 0 では比は 1(抑制なし)。 -/
theorem ratio_zero_freq (κ : ℝ) : modeRatioSq κ 0 = 1 := by
  simp [modeRatioSq]

/-- 係数比の乗法性:比(ω₁ + ω₂) = 比(ω₁)・比(ω₂)(指数の加法性)。 -/
theorem ratio_add (κ ω1 ω2 : ℝ) (hκ : κ ≠ 0) :
    modeRatioSq κ (ω1 + ω2) = modeRatioSq κ ω1 * modeRatioSq κ ω2 := by
  unfold modeRatioSq
  rw [← Real.exp_add]
  congr 1
  field_simp <;> ring

/-- 2 倍の振動数では比は 2 乗になる。 -/
theorem ratio_double (κ ω : ℝ) (hκ : κ ≠ 0) :
    modeRatioSq κ (2 * ω) = (modeRatioSq κ ω) ^ 2 := by
  rw [show (2 : ℝ) * ω = ω + ω by ring, ratio_add κ ω ω hκ, pow_two]

/-- 自然数倍の振動数では比は冪になる。 -/
theorem ratio_nat_mul (κ ω : ℝ) (n : ℕ) (hκ : κ ≠ 0) :
    modeRatioSq κ ((n : ℝ) * ω) = (modeRatioSq κ ω) ^ n := by
  unfold modeRatioSq
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- 係数比の逆数は e^{+2πω/κ}(詳細釣合いの逆向き)。 -/
theorem ratio_inv (κ ω : ℝ) :
    (modeRatioSq κ ω)⁻¹ = Real.exp (2 * π * ω / κ) := by
  have h : Real.exp (-(2 * π * ω / κ)) = (Real.exp (2 * π * ω / κ))⁻¹ := by
    rw [← Real.exp_neg]
  rw [modeRatioSq, h, inv_inv]

/-! ### 規格化からの |α|²・|β|² と Planck 分布 -/

/-- 規格化 A − B = 1 と B = rA から |α|² = A = 1/(1 − r)。 -/
theorem alpha_sq_of_ratio (A B r : ℝ) (hnorm : A - B = 1) (hrel : B = r * A)
    (hr : r ≠ 1) : A = 1 / (1 - r) := by
  have key : A * (1 - r) = 1 := by linear_combination hnorm + hrel
  have hne : (1 : ℝ) - r ≠ 0 := sub_ne_zero_of_ne (Ne.symm hr)
  exact (eq_div_iff hne).mpr key

/-- 同じ仮定で |β|² = B = r/(1 − r)。 -/
theorem beta_sq_of_ratio (A B r : ℝ) (hnorm : A - B = 1) (hrel : B = r * A)
    (hr : r ≠ 1) : B = r / (1 - r) := by
  rw [hrel, alpha_sq_of_ratio A B r hnorm hrel hr, mul_one_div]

/-- 平均粒子数は Planck 分布:⟨n_ω⟩ = 1/(e^{2πω/κ} − 1)。 -/
theorem occupation_eq_planck (κ ω : ℝ) (hκ : 0 < κ) (hω : 0 < ω) :
    planckOcc κ ω = 1 / (Real.exp (2 * π * ω / κ) - 1) := by
  have hlt : modeRatioSq κ ω < 1 := ratio_lt_one κ ω hκ hω
  have hpos : 0 < modeRatioSq κ ω := ratio_pos κ ω
  have h1 : (1 : ℝ) - modeRatioSq κ ω ≠ 0 := sub_ne_zero_of_ne (Ne.symm (ne_of_lt hlt))
  have he : (0 : ℝ) < Real.exp (2 * π * ω / κ) - 1 := by
    have hgt : (1 : ℝ) < Real.exp (2 * π * ω / κ) := by
      have h := Real.exp_lt_exp.mpr
        (show (0 : ℝ) < 2 * π * ω / κ from
          div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hω) hκ)
      rwa [Real.exp_zero] at h
    linarith
  have h2 : Real.exp (2 * π * ω / κ) - 1 ≠ 0 := ne_of_gt he
  have hinv : modeRatioSq κ ω = (Real.exp (2 * π * ω / κ))⁻¹ := by
    rw [modeRatioSq, ← Real.exp_neg]
  have h1' : (1 : ℝ) - (Real.exp (2 * π * ω / κ))⁻¹ ≠ 0 := by
    rw [← hinv]
    exact h1
  unfold planckOcc
  rw [hinv]
  field_simp <;> ring

/-- Planck 分布の温度表示:⟨n_ω⟩ = 1/(e^{ω/T} − 1)、T = κ/(2π)。 -/
theorem occupation_eq_planck_temp (κ ω : ℝ) (hκ : 0 < κ) (hω : 0 < ω) :
    planckOcc κ ω = 1 / (Real.exp (ω / modeTemp κ) - 1) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hexp : ω / modeTemp κ = 2 * π * ω / κ := by
    unfold modeTemp
    field_simp <;> ring
  rw [occupation_eq_planck κ ω hκ hω, ← hexp]

/-- 平均粒子数は正。 -/
theorem occupation_pos (κ ω : ℝ) (hκ : 0 < κ) (hω : 0 < ω) :
    0 < planckOcc κ ω := by
  unfold planckOcc
  exact div_pos (ratio_pos κ ω) (sub_pos.mpr (ratio_lt_one κ ω hκ hω))

/-! ### Schwarzschild での照合 -/

/-- Schwarzschild の κ は傾き f₁ = 1/(2M) の半分。 -/
theorem schwarzschild_kappa_eq_half_slope (M : ℝ) (hM : M ≠ 0) :
    schwarzschildKappa M = (1 / (2 * M)) / 2 := by
  unfold schwarzschildKappa
  field_simp <;> ring

/-- Schwarzschild のモード温度は 1/(8πM):周期側の既存値
`CFT.Thermo.schwarzschild_temperature` と一致する。 -/
theorem schwarzschild_modeTemp (M : ℝ) (hM : M ≠ 0) :
    modeTemp (schwarzschildKappa M) = 1 / (8 * π * M) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold modeTemp schwarzschildKappa
  field_simp <;> ring

/-- Schwarzschild の係数比は e^{−8πMω}(指数は βω、β = 8πM)。 -/
theorem schwarzschild_ratio (M ω : ℝ) (hM : M ≠ 0) :
    modeRatioSq (schwarzschildKappa M) ω = Real.exp (-(8 * π * M * ω)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold modeRatioSq schwarzschildKappa
  congr 1
  field_simp <;> ring

/-- Schwarzschild の占有数は 1/(e^{8πMω} − 1)。 -/
theorem schwarzschild_occupation (M ω : ℝ) (hM : 0 < M) (hω : 0 < ω) :
    planckOcc (schwarzschildKappa M) ω = 1 / (Real.exp (8 * π * M * ω) - 1) := by
  have hκ : 0 < schwarzschildKappa M := by
    unfold schwarzschildKappa
    positivity
  have hexp : 2 * π * ω / schwarzschildKappa M = 8 * π * M * ω := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    unfold schwarzschildKappa
    field_simp <;> ring
  rw [occupation_eq_planck _ ω hκ hω, hexp]

/-! ### RN での照合と極限の整合 -/

/-- RN のモード温度は (r₊ − r₋)/(4πr₊²):周期側の既存公式と一致。 -/
theorem rn_modeTemp (rp rm : ℝ) (hp : rp ≠ 0) :
    modeTemp (rnKappa rp rm) = (rp - rm) / (4 * π * rp ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  unfold modeTemp rnKappa
  rw [div_div]
  congr 1
  ring

/-- RN のモード温度は足場の温度式 ((r₊ − r₋)/r₊²)/(4π) そのもの
(`CFT.Thermo.rn_temperature` の左辺)。 -/
theorem rn_modeTemp_eq_scaffold (rp rm : ℝ) (hp : rp ≠ 0) :
    modeTemp (rnKappa rp rm) = ((rp - rm) / rp ^ 2) / (4 * π) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [rn_modeTemp rp rm hp, div_div]
  congr 1
  ring

/-- 非極限 RN では表面重力は正。 -/
theorem rn_kappa_pos (rp rm : ℝ) (hp : 0 < rp) (hm : rm < rp) :
    0 < rnKappa rp rm := by
  unfold rnKappa
  exact div_pos (sub_pos.mpr hm) (mul_pos (by norm_num) (pow_pos hp 2))

/-- 極限 RN では表面重力は 0。 -/
theorem rn_extremal_kappa_zero (rp : ℝ) : rnKappa rp rp = 0 := by
  simp [rnKappa]

/-- 極限 RN ではモード温度も 0:既存の `CFT.Thermo.rn_extremal_temperature`
(T = 0)と整合する。 -/
theorem rn_extremal_modeTemp_zero (rp : ℝ) : modeTemp (rnKappa rp rp) = 0 := by
  rw [rn_extremal_kappa_zero]
  unfold modeTemp
  simp

/-- 地平線を M, Q から構成した場合(`CFT.RNHorizons`)の RN モード温度は
√(M² − Q²)/(2πr₊²):既存の `rn_temperature_explicit` と一致する形。 -/
theorem rn_horizons_modeTemp (M Q : ℝ) (hM : 0 < M) :
    modeTemp (rnKappa (CFT.RNHorizons.rPlus M Q) (CFT.RNHorizons.rMinus M Q))
      = Real.sqrt (M ^ 2 - Q ^ 2)
        / (2 * π * (CFT.RNHorizons.rPlus M Q) ^ 2) := by
  have hp : CFT.RNHorizons.rPlus M Q ≠ 0 :=
    ne_of_gt (CFT.RNHorizons.rPlus_pos hM)
  rw [rn_modeTemp _ _ hp, CFT.RNHorizons.rPlus_sub_rMinus]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

end CFT.F6
