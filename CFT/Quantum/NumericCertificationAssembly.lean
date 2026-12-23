/-
  数値確認に依存していた三つの主張を、証明として閉じる形に置き換える。

  帽子の上の磁気的な実の W の試験場は、Gegenbauer 方程式をみたす空間モード
  ごとに時間方向の振動数 2 乗 κ = n² + 4n + 1 = (n + 2)² − 3 をもち、
  κ ≥ 1 である。したがって時間依存性は cos(√κ η)、sin(√κ η) の
  線形結合に限られ、指数関数的に成長するモードはこの ansatz の中にない。
  n = 0 では κ = 1 で、時間依存性は cos η、sin η の結合になる。

  首の不安定性では、成長率の下限に現れる定数 3/4 − π²/16 を π の
  有理数上下界から区間評価し、下限が 1 以上になる首の長さの範囲を
  対数による正確な閾値で表す。L/ℓ ≥ 7 は十分条件であり、この下限に
  関しては L/ℓ ≥ 13/2 でも足り、閾値は 6 より大きく 13/2 以下である。

  一様な YM モードについては、井戸の底のまわりの調和近似の準位
  2m + 1 と Ω の準位 n + ½ の差が常に ½ 以上であることを示す。
  これは弱結合の調和近似の準位についての主張であり、有限の K での
  非調和なハミルトニアンの固有値そのものは主張に含めない。
-/
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.NeckDilatonEquation
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.ConformalFrameOmega

open Real intervalIntegral

namespace CFT.NumericCertification

/-! ### 振動方程式の一般解 -/

/-- κ > 0 のとき、g″ = −κg の解は cos(√κ η)、sin(√κ η) の結合だけである。
    初期値で係数が決まる。 -/
theorem osc_solution_of_pos {g g1 : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (-(κ * g x)) x) :
    ∀ x, g x = g 0 * cos (Real.sqrt κ * x)
      + (g1 0 / Real.sqrt κ) * sin (Real.sqrt κ * x) := by
  set ω := Real.sqrt κ with hωdef
  have hω : 0 < ω := Real.sqrt_pos.2 hκ
  have hωne : ω ≠ 0 := hω.ne'
  have hω2 : ω ^ 2 = κ := Real.sq_sqrt hκ.le
  have hcos : ∀ x, HasDerivAt (fun x => cos (ω * x)) (-sin (ω * x) * ω) x :=
    fun x => (hasDerivAt_cos (ω * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul ω)
  have hsin : ∀ x, HasDerivAt (fun x => sin (ω * x)) (cos (ω * x) * ω) x :=
    fun x => (hasDerivAt_sin (ω * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul ω)
  have key := CFT.OQ.oq_osc_unique (κ := κ) hκ
    (y := fun x => g x - (g 0 * cos (ω * x) + (g1 0 / ω) * sin (ω * x)))
    (y1 := fun x => g1 x
      - (g 0 * (-sin (ω * x) * ω) + (g1 0 / ω) * (cos (ω * x) * ω)))
    (fun x => (hg x).sub (((hcos x).const_mul (g 0)).add
      ((hsin x).const_mul (g1 0 / ω))))
    (fun x => by
      have h := (hg1 x).sub
        (((((hsin x).neg).mul_const ω).const_mul (g 0)).add
          (((hcos x).mul_const ω).const_mul (g1 0 / ω)))
      convert h using 1
      rw [← hω2]
      field_simp
      ring)
    (by simp)
    (by simp [hωne])
  intro x
  have hx := key x
  simp only at hx
  linarith

/-! ### 帽子の上の W 試験場 -/

/-- 振動数の 2 乗 κ = n² + 4n + 1 は (n + 2)² − 3 に等しく、1 以上で、
    1 に等しいのは n = 0 のときだけである。n = 0, 1, 2 では 1, 6, 13。 -/
theorem cap_mode_frequency (n : ℕ) :
    (n : ℝ) ^ 2 + 4 * n + 1 = ((n : ℝ) + 2) ^ 2 - 3
    ∧ 1 ≤ (n : ℝ) ^ 2 + 4 * n + 1
    ∧ ((n : ℝ) ^ 2 + 4 * n + 1 = 1 ↔ n = 0)
    ∧ ((0 : ℝ) ^ 2 + 4 * 0 + 1 = 1 ∧ (1 : ℝ) ^ 2 + 4 * 1 + 1 = 6
      ∧ (2 : ℝ) ^ 2 + 4 * 2 + 1 = 13) := by
  refine ⟨by ring, ?_, ?_, by norm_num⟩
  · have h : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 4 * n := by positivity
    linarith
  · constructor
    · intro h
      by_contra hn
      have h1 : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
    · intro h
      rw [h]
      norm_num

/-- 帽子の上の磁気的な実の W の試験場。空間モードが Gegenbauer 方程式
    (1 − x²)u″ − 5xu′ + n(n + 4)u = 0 をみたし、時間モードが
    g″ = −(n² + 4n + 1)g をみたすとき、試験場の恒等式、固有値
    −(n² + 4n + 1)、ポテンシャルの +3 のずれ、振動数の正値性と
    時間依存性の明示形がすべて成り立つ。n = 0 では振動数は 1 で、
    時間依存性は cos η、sin η の結合である。モードへの分解そのものと
    n = 0 モードのゲージ変換としての同定は、仮定の形で型に明示した
    入力である。 -/
theorem headline_cap_testfield_spectrum (n : ℕ) (S C x U U1 U2 : ℝ)
    {g g1 : ℝ → ℝ}
    (hSC : S ^ 2 + C ^ 2 = 1) (hS : S ≠ 0)
    (hGegen : (1 - x ^ 2) * U2 - 5 * x * U1 + (n : ℝ) * (n + 4) * U = 0)
    (hg : ∀ η, HasDerivAt g (g1 η) η)
    (hg1 : ∀ η, HasDerivAt g1 (-(((n : ℝ) ^ 2 + 4 * n + 1) * g η)) η) :
    (2 * (C ^ 2 - S ^ 2) * U - 5 * S ^ 2 * C * U1 + S ^ 4 * U2)
        + (1 - 3 * C ^ 2) * U
      = S ^ 2 * ((1 - C ^ 2) * U2 - 5 * C * U1 - U)
    ∧ (1 - x ^ 2) * U2 - 5 * x * U1 - U
        = -((n : ℝ) ^ 2 + 4 * n + 1) * U
    ∧ (n : ℝ) ^ 2 + 4 * n + 1 = ((n : ℝ) + 2) ^ 2 - 3
    ∧ 1 ≤ (n : ℝ) ^ 2 + 4 * n + 1
    ∧ ((n : ℝ) ^ 2 + 4 * n + 1 = 1 ↔ n = 0)
    ∧ (1 - 3 * C ^ 2) / S ^ 2 = (1 - 3 * 1 ^ 2) / S ^ 2 + 3
    ∧ (∀ η, g η = g 0 * cos (Real.sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η)
        + (g1 0 / Real.sqrt ((n : ℝ) ^ 2 + 4 * n + 1))
          * sin (Real.sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η))
    ∧ (n = 0 → ∀ η, g η = g 0 * cos η + g1 0 * sin η) := by
  obtain ⟨hfreq, hge1, hiff, -⟩ := cap_mode_frequency n
  obtain ⟨heig, hpos⟩ := CFT.OQ.oq_spectrum n x U U1 U2 hGegen
  refine ⟨CFT.OQ.oq_testfield S C U U1 U2 hSC, heig, hfreq, hge1, hiff,
    CFT.OQ.oq_potential_shift S C hS hSC,
    osc_solution_of_pos hpos hg hg1, ?_⟩
  intro hn
  apply CFT.OQ.oq_osc_solution hg
  intro η
  have hκ : (n : ℝ) ^ 2 + 4 * n + 1 = 1 := hiff.2 hn
  rw [hκ] at hg1
  simpa using hg1 η

/-! ### 首の成長率の定数と閾値 -/

/-- π² の有理数区間評価と、それから従う定数 3/4 − π²/16 の区間評価。
    π の上下界 3.1415 < π < 3.15 を使う。 -/
theorem neck_growth_constant_interval :
    9.86 < π ^ 2 ∧ π ^ 2 < 9.93
    ∧ 0.12 ≤ 3 / 4 - π ^ 2 / 16 ∧ 3 / 4 - π ^ 2 / 16 ≤ 0.134
    ∧ 0 < 3 / 4 - π ^ 2 / 16 := by
  have hupper : π ^ 2 < 9.93 := by nlinarith [pi_lt_d2, pi_pos]
  have hlower : 9.86 < π ^ 2 := by nlinarith [Real.pi_gt_d4, pi_pos]
  refine ⟨hlower, hupper, by linarith, by linarith, by linarith⟩

/-- 成長率の下限 c·e^{2(r−4)}/π²（c > 0）が 1 以上になるのは、
    r が閾値 4 + log(π²/c)/2 以上のとき、そのときに限る。 -/
theorem growth_bound_threshold {c r : ℝ} (hc : 0 < c) :
    1 ≤ c * Real.exp (2 * (r - 4)) / π ^ 2
    ↔ 4 + Real.log (π ^ 2 / c) / 2 ≤ r := by
  have hπ2 : (0 : ℝ) < π ^ 2 := by positivity
  have hquot : (0 : ℝ) < π ^ 2 / c := div_pos hπ2 hc
  constructor
  · intro h
    rw [le_div_iff₀ hπ2] at h
    have h1 : π ^ 2 / c ≤ Real.exp (2 * (r - 4)) := by
      rw [div_le_iff₀ hc]
      calc π ^ 2 = 1 * π ^ 2 := (one_mul _).symm
        _ ≤ c * Real.exp (2 * (r - 4)) := h
        _ = Real.exp (2 * (r - 4)) * c := mul_comm _ _
    have h2 := Real.log_le_log hquot h1
    rw [Real.log_exp] at h2
    linarith
  · intro h
    have h1 : Real.log (π ^ 2 / c) ≤ 2 * (r - 4) := by linarith
    have h2 : π ^ 2 / c ≤ Real.exp (2 * (r - 4)) := by
      rw [← Real.exp_log hquot]
      exact Real.exp_le_exp.2 h1
    rw [le_div_iff₀ hπ2]
    have h3 := (div_le_iff₀ hc).mp h2
    calc 1 * π ^ 2 = π ^ 2 := one_mul _
      _ ≤ Real.exp (2 * (r - 4)) * c := h3
      _ = c * Real.exp (2 * (r - 4)) := mul_comm _ _

/-- r ≥ 13/2 なら、定数の区間評価と e > 2.7 だけから
    成長率の下限は 1 以上である。 -/
theorem growth_bound_one_at {r : ℝ} (hr : 13 / 2 ≤ r) :
    1 ≤ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (r - 4)) / π ^ 2 := by
  obtain ⟨-, hπ2upper, hc, -, -⟩ := neck_growth_constant_interval
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have he5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 5
  have hE : Real.exp 5 ≤ Real.exp (2 * (r - 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have hX : (143 : ℝ) ≤ Real.exp (2 * (r - 4)) := by
    have hnum : (143 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
    linarith
  have key : π ^ 2
      ≤ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (r - 4)) := by
    have hmul := mul_le_mul hc hX (by norm_num) (by linarith)
    linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]
  calc 1 * π ^ 2 = π ^ 2 := one_mul _
    _ ≤ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (r - 4)) := key

/-- r = 6 では、定数の区間評価と e < 2.72 だけから
    成長率の下限は 1 未満である。閾値は 6 より大きい。 -/
theorem growth_bound_below_one_at_six :
    (3 / 4 - π ^ 2 / 16) * Real.exp (2 * ((6 : ℝ) - 4)) / π ^ 2 < 1 := by
  obtain ⟨hπ2lower, -, -, hcub, -⟩ := neck_growth_constant_interval
  have he1 : Real.exp 1 ≤ 2.72 :=
    le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have he4 : Real.exp 4 ≤ (2.72 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
  have hprod : (3 / 4 - π ^ 2 / 16) * Real.exp 4
      ≤ 0.134 * (2.72 : ℝ) ^ 4 :=
    mul_le_mul hcub he4 (Real.exp_pos 4).le (by norm_num)
  have hnum : (0.134 : ℝ) * (2.72 : ℝ) ^ 4 < 9.86 := by norm_num
  rw [show 2 * ((6 : ℝ) - 4) = 4 by norm_num,
    div_lt_one (by positivity : (0 : ℝ) < π ^ 2)]
  linarith

/-- 首の不安定性の時間スケール。Liouville 変換による本当の二次形式の
    表示と負値性、成長率の下限 λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π²、
    L/ℓ ≥ 7 での λ² ≥ 1、帽子の崩壊時間 ∫₀^{π/2} ℓ cos η dη = ℓ を
    一つの連言で述べる。定数は区間評価され、下限が 1 以上になる
    L/ℓ の範囲は閾値 4 + log(π²/(3/4 − π²/16))/2 以上と正確に一致し、
    閾値は 6 より大きく 13/2 以下である。したがって L/ℓ ≥ 13/2 でも
    λ² ≥ 1 が従う。min–max による Rayleigh 商の入力 hRay、接合での
    Dirichlet 条件と時計の同定は、仮定の形で型に明示した入力である。 -/
theorem headline_neck_instability_timescale
    (L l uc lam2 u1 Y : ℝ)
    (huc : 0 < uc) (huc2 : uc ≤ π / 2)
    (hjoin : sin uc = 1 / cosh (L / l)) (hL : 7 ≤ L / l)
    (hlam : 0 ≤ lam2)
    (hRay : -lam2 * (∫ y in (0 : ℝ)..4, (uc * Real.exp y) ^ 2
        * sin (π / 4 * y) ^ 2)
      ≤ ∫ y in (0 : ℝ)..4, CFT.FixNeck.G2 uc 4 y)
    (hu1 : 0 < u1) (hY : 2 * π / Real.sqrt 3 < Y)
    (hwin : u1 * Real.exp Y < π) :
    (∫ u in u1..(u1 * Real.exp Y),
      (((sin (π / Y * (Real.log u - Real.log u1)) / 2
          + π / Y * cos (π / Y * (Real.log u - Real.log u1)))
        / Real.sqrt u) ^ 2
        - (Real.sqrt u * sin (π / Y * (Real.log u - Real.log u1))) ^ 2
          / sin u ^ 2)
      = ∫ y in (0 : ℝ)..Y, CFT.FixNeck.G2 u1 Y y)
    ∧ (∫ y in (0 : ℝ)..Y, CFT.FixNeck.G2 u1 Y y) < 0
    ∧ 0.12 ≤ 3 / 4 - π ^ 2 / 16 ∧ 3 / 4 - π ^ 2 / 16 ≤ 0.134
    ∧ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (L / l - 4)) / π ^ 2 ≤ lam2
    ∧ 1 ≤ lam2
    ∧ 1 ≤ Real.sqrt lam2
    ∧ (∫ η in (0 : ℝ)..(π / 2), l * cos η) = l
    ∧ (∀ r : ℝ, 1 ≤ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (r - 4)) / π ^ 2
        ↔ 4 + Real.log (π ^ 2 / (3 / 4 - π ^ 2 / 16)) / 2 ≤ r)
    ∧ 6 < 4 + Real.log (π ^ 2 / (3 / 4 - π ^ 2 / 16)) / 2
    ∧ 4 + Real.log (π ^ 2 / (3 / 4 - π ^ 2 / 16)) / 2 ≤ 13 / 2
    ∧ (13 / 2 ≤ L / l → 1 ≤ lam2) := by
  obtain ⟨-, -, hc_lower, hc_upper, hc_pos⟩ :=
    neck_growth_constant_interval
  have hY0 : 0 < Y := by
    have hpos : 0 < 2 * π / Real.sqrt 3 := by positivity
    linarith
  have hgrowth := CFT.FixNeck.growth_rate_bound L l uc lam2 huc huc2 hjoin
    (by linarith) hlam hRay
  have hone := CFT.FixNeck.one_efold_before_collapse L l uc lam2 huc huc2
    hjoin hL hlam hRay
  have hthreshold : ∀ r : ℝ,
      1 ≤ (3 / 4 - π ^ 2 / 16) * Real.exp (2 * (r - 4)) / π ^ 2
      ↔ 4 + Real.log (π ^ 2 / (3 / 4 - π ^ 2 / 16)) / 2 ≤ r :=
    fun r => growth_bound_threshold hc_pos
  refine ⟨CFT.FixNeck.liouville_actual u1 Y hu1 hY0 hwin,
    CFT.FixNeck.actual_form_neg u1 Y hu1 hY hwin,
    hc_lower, hc_upper, hgrowth, hone, ?_,
    CFT.FixNeck.cap_collapse_time l, hthreshold, ?_, ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp only [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hone
  · by_contra h
    push_neg at h
    have hle := (hthreshold 6).2 h
    linarith [growth_bound_below_one_at_six]
  · exact (hthreshold (13 / 2)).1 (growth_bound_one_at le_rfl)
  · intro hr
    have hb := CFT.FixNeck.growth_rate_bound L l uc lam2 huc huc2 hjoin
      (by linarith) hlam hRay
    exact le_trans (growth_bound_one_at hr) hb

/-! ### 弱結合の準位と Ω の準位 -/

/-- 弱結合の調和近似の準位 2m + 1 と Ω の準位 n + ½ の差は
    常に ½ 以上である。偶奇による分離であり、K によらない。 -/
theorem level_separation (m n : ℕ) :
    1 / 2 ≤ |(2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)|
    ∧ (2 * (m : ℝ) + 1) ≠ (n : ℝ) + 1 / 2 := by
  refine ⟨?_, CFT.OC.oc_parity m n⟩
  by_contra h
  push_neg at h
  have h2 : |(2 : ℝ) * ((2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2))| < 1 := by
    have habs : |(2 : ℝ) * ((2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2))|
        = 2 * |(2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)| := by
      rw [abs_mul]
      norm_num
    linarith
  set a : ℤ := 4 * (m : ℤ) - 2 * (n : ℤ) + 1 with ha_def
  have ha : (a : ℝ)
      = 2 * ((2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)) := by
    rw [ha_def]
    push_cast
    ring
  rw [← ha] at h2
  have hb := abs_lt.mp h2
  have hb' : -1 < a ∧ a < 1 := by exact_mod_cast hb
  omega

/-- 一様な YM のポテンシャル K(1 − f²)² は障壁の頂上 f = 0 で値 K をとり、
    井戸の底 f = 1 のまわりでは質量 2K に対して振動数 2 をもつ。
    調和近似の準位は 2(m + ½) = 2m + 1 である。K ≠ 0 のすべての K で
    成り立ち、特定の K の数値確認は要らない。 -/
theorem well_frequency (K : ℝ) (hK : K ≠ 0) :
    K * (1 - 0 ^ 2) ^ 2 = K
    ∧ Real.sqrt (K * (12 * 1 ^ 2 - 4) / (2 * K)) = 2
    ∧ ∀ m : ℕ, 2 * ((m : ℝ) + 1 / 2) = 2 * (m : ℝ) + 1 := by
  obtain ⟨hpeak, hratio⟩ := CFT.OC.oc_well K hK
  refine ⟨hpeak, ?_, fun m => by ring⟩
  rw [hratio, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- 半古典の候補 α = 3π/(4n + 2) の由来と、弱結合の準位との不一致。
    障壁の頂上の値 K = 3π²/g² を Ω の準位 n + ½ とおく半古典の同定
    のもとで g²/(4π) = 3π/(4n + 2) である。一方、井戸の調和近似の
    準位 2m + 1 はどの m、n でも n + ½ と一致せず、差は ½ 以上である。
    したがって K が調和近似の準位に等しいことはありえない。
    有限の K での非調和な固有値そのものは主張に含めない。 -/
theorem headline_weak_coupling_no_coincidence
    (G g K : ℝ) (n : ℕ) (hg : g ≠ 0) (hK : K ≠ 0)
    (hKdef : K = 3 * π ^ 2 / g ^ 2) (hsemi : K = (n : ℝ) + 1 / 2) :
    4 * π * G / g ^ 2 = 4 * G / (3 * π) * ((n : ℝ) + 1 / 2)
    ∧ g ^ 2 / (4 * π) = 3 * π / (4 * (n : ℝ) + 2)
    ∧ K * (1 - 0 ^ 2) ^ 2 = K
    ∧ Real.sqrt (K * (12 * 1 ^ 2 - 4) / (2 * K)) = 2
    ∧ (∀ m : ℕ, 2 * ((m : ℝ) + 1 / 2) = 2 * (m : ℝ) + 1)
    ∧ (∀ m n' : ℕ, 1 / 2 ≤ |(2 * (m : ℝ) + 1) - ((n' : ℝ) + 1 / 2)|
        ∧ (2 * (m : ℝ) + 1) ≠ (n' : ℝ) + 1 / 2)
    ∧ (∀ m : ℕ, K ≠ 2 * (m : ℝ) + 1)
    ∧ ((5 : ℝ) * (1 - 0 ^ 2) ^ 2 = 5
        ∧ (5 : ℝ) * (12 * 1 ^ 2 - 4) / (2 * 5) = 4)
    ∧ ((20 : ℝ) * (1 - 0 ^ 2) ^ 2 = 20
        ∧ (20 : ℝ) * (12 * 1 ^ 2 - 4) / (2 * 20) = 4)
    ∧ ((80 : ℝ) * (1 - 0 ^ 2) ^ 2 = 80
        ∧ (80 : ℝ) * (12 * 1 ^ 2 - 4) / (2 * 80) = 4) := by
  have hquant := CFT.Conformal.quantized G g (n : ℝ) hg
    (Nat.cast_nonneg n) (by rw [← hKdef]; exact hsemi)
  obtain ⟨hpeak, hfreq, hlevels⟩ := well_frequency K hK
  refine ⟨hquant.1, hquant.2, hpeak, hfreq, hlevels,
    fun m n' => level_separation m n', ?_,
    CFT.OC.oc_well 5 (by norm_num), CFT.OC.oc_well 20 (by norm_num),
    CFT.OC.oc_well 80 (by norm_num)⟩
  intro m hKm
  exact (level_separation m n).2 (by rw [← hKm, hsemi])

end CFT.NumericCertification
