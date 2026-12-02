/-
  R3 第2段 (2026-11-22 夜間): 重力子モードの励起準位と波束への組み込み

  命題帳 R3: 球対称でない線形摂動（重力波）: トールマン宇宙の上では
  v = a·h が v″ + n²v = 0（ω = n、n ≥ 3、縮退 2(n²−4)）となることは済。
  第1段（QG5c-2）で、重力子は「E に加わる零点エネルギー」の形で QG5 の
  シュレディンガー方程式に入ったが、和は四次発散で切断依存のため、完全な
  組み込み（繰り込み済みの有限な寄与）は残る。この段は、重力子モードの
  励起状態（m ≥ 1 の準位）を波束に組み込む。

  物理の入力（紙の上で済）: 各重力子モードは振動数 n の調和振動子で、
  準位は E_m = n(m + 1/2)（m ∈ ℕ）。E_0 = n/2 は第1段の零点と一致し、
  準位間隔は n、励起エネルギー（零点からの差）は E_m − E_0 = n·m。
  殻 n の全モード（2(n²−4) 本）が準位 m にあるとき、その寄与は
  2(n²−4)·n(m+1/2) = n(n²−4)(2m+1) = (2m+1)·(殻の零点)。
  切断 N までの和は T(N, m) = (2m+1)·S(N)（S(N) は第1段の零点和）。

  主結果: 2m+1 は奇数なので、T(N, m) のパリティは S(N) のパリティと
  同じ。すなわち c₀ へのずれ Δc₀ = β·T(N, m) の整数・半整数の別も、
  全 c₀ = β(E + T(N, m)) の整数・半整数の別も、一周期の位相 ±1 も、
  励起準位 m によらず第1段（零点だけ）の場合と同じ。重力子モードを
  励起しても、QG5c のパリティの二分岐（N mod 4 で決まる）は変わらない。
  具体例: β = 7/2、E = 1、N = 3 では m = 1 で T = 45、全 c₀ = 161、
  m = 2 で T = 75、全 c₀ = 266（どちらも整数で一周期の位相は +1）。
  波束側: 準位上の重み w_m（和 1、平均 m̄）の波束の期待値は
  ⟨E⟩ = n(m̄ + 1/2)。すなわち準位 m̄ にピークする波束は、モードの
  エネルギーとして n(m̄+1/2) をもつ。
  注意: この段も切断 N に依存する条件付きの評価である（第1段と同じ）。
  切断に依らない答えには零点和の繰り込みが要り、F4 のアノマリー照合と
  ともに残る。WDW の順序づけによる ½ 自体のずれも未着手。
  sympy による照合: E_0 = n/2、間隔 n、励起 n·m、殻の式、
  T(N, 3) = 7·S(N)（N = 3..12）、S(N) のパリティ、
  T(3, 1) = 45・T(3, 2) = 75、全 c₀ 161・266、離散ガウス重みの
  期待値 ⟨E⟩ = n(m̄+1/2) の数値確認。
-/
import CFT.Quantum.QG5cGravityZeroPoint

open Real Complex

namespace CFT.R3

/-- 重力子モード（振動数 n）の第 m 準位のエネルギー E_m = n(m + 1/2) -/
def r3GravitonLevelEnergy (n m : ℕ) : ℚ :=
  (n : ℚ) * ((m : ℚ) + 1 / 2)

/-- 殻 n の全モードが準位 m にあるときの寄与 n(n²−4)(2m+1) -/
def r3GravitonShellLevel (n m : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) ^ 2 - 4) * (2 * (m : ℤ) + 1)

/-- 切断 N まで、殻の全モードが準位 m にあるときの寄与の和 -/
def r3GravitonLevelTotal (N m : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 3 N, r3GravitonShellLevel n m

/-- 基底準位は零点 n/2（第1段の零点と一致） -/
theorem r3_level_zero (n : ℕ) :
    r3GravitonLevelEnergy n 0 = (n : ℚ) / 2 := by
  simp only [r3GravitonLevelEnergy]
  push_cast
  ring

/-- 準位間隔は n -/
theorem r3_level_gap (n m : ℕ) :
    r3GravitonLevelEnergy n (m + 1) - r3GravitonLevelEnergy n m = (n : ℚ) := by
  simp only [r3GravitonLevelEnergy]
  push_cast
  ring

/-- 励起エネルギー（零点からの差）は n·m -/
theorem r3_level_excitation (n m : ℕ) :
    r3GravitonLevelEnergy n m - r3GravitonLevelEnergy n 0 = (n : ℚ) * (m : ℚ) := by
  simp only [r3GravitonLevelEnergy]
  push_cast
  ring

/-- 殻の寄与 = 縮退 × 準位エネルギー -/
theorem r3_shell_level_eq (n m : ℕ) :
    (r3GravitonShellLevel n m : ℚ)
      = 2 * ((n : ℚ) ^ 2 - 4) * r3GravitonLevelEnergy n m := by
  simp only [r3GravitonShellLevel, r3GravitonLevelEnergy]
  push_cast
  ring

/-- 殻の寄与 = (2m+1) × 殻の零点 -/
theorem r3_shell_level_factor (n m : ℕ) :
    r3GravitonShellLevel n m
      = (2 * (m : ℤ) + 1) * CFT.QG5c.qg5cGravitonShellZP n := by
  simp only [r3GravitonShellLevel, CFT.QG5c.qg5cGravitonShellZP]
  ring

/-- 切断までの和 T(N, m) = (2m+1)·S(N) -/
theorem r3_total_level_sum (N m : ℕ) :
    r3GravitonLevelTotal N m
      = (2 * (m : ℤ) + 1) * CFT.QG5c.qg5cGravitonZP N := by
  simp only [r3GravitonLevelTotal, CFT.QG5c.qg5cGravitonZP]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact r3_shell_level_factor n m

/-- T(N, m) のパリティは S(N) のパリティと同じ（2m+1 は奇数） -/
theorem r3_total_level_parity (N m : ℕ) :
    (r3GravitonLevelTotal N m) % 2 = (CFT.QG5c.qg5cGravitonZP N) % 2 := by
  rw [r3_total_level_sum]
  have h : (2 * (m : ℤ) + 1) * CFT.QG5c.qg5cGravitonZP N
      = CFT.QG5c.qg5cGravitonZP N + 2 * ((m : ℤ) * CFT.QG5c.qg5cGravitonZP N) := by
    ring
  rw [h, Int.add_mul_emod_self_left]

/-- S(N) が偶なら T(N, m) も偶 -/
theorem r3_total_level_even (N m : ℕ)
    (h : Even (CFT.QG5c.qg5cGravitonZP N)) :
    Even (r3GravitonLevelTotal N m) := by
  obtain ⟨t, ht⟩ := h
  rw [r3_total_level_sum, ht]
  exact ⟨(2 * (m : ℤ) + 1) * t, by ring⟩

/-- S(N) が奇なら T(N, m) も奇 -/
theorem r3_total_level_odd (N m : ℕ)
    (h : Odd (CFT.QG5c.qg5cGravitonZP N)) :
    Odd (r3GravitonLevelTotal N m) := by
  obtain ⟨t, ht⟩ := h
  rw [r3_total_level_sum, ht]
  refine ⟨(2 * (m : ℤ) + 1) * t + m, by ring⟩

/-- β = k + 1/2、T(N, m) が偶ならずれ Δc₀ = β·T(N, m) は整数 -/
theorem r3_shift_int (k : ℤ) (N m : ℕ)
    (h : Even (r3GravitonLevelTotal N m)) :
    ∃ j : ℤ, ((k : ℝ) + 1 / 2) * (r3GravitonLevelTotal N m : ℝ) = j := by
  obtain ⟨t, ht⟩ := h
  refine ⟨2 * k * t + t, ?_⟩
  rw [ht]
  push_cast
  ring

/-- β = k + 1/2、T(N, m) が奇ならずれ Δc₀ = β·T(N, m) は半整数 -/
theorem r3_shift_half_int (k : ℤ) (N m : ℕ)
    (h : Odd (r3GravitonLevelTotal N m)) :
    ∃ j : ℤ, ((k : ℝ) + 1 / 2) * (r3GravitonLevelTotal N m : ℝ) = j + 1 / 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨2 * k * t + k + t, ?_⟩
  rw [ht]
  push_cast
  ring

/-- YM 側がスピノル的で T(N, m) が奇なら、全 c₀ = β(E + T(N, m)) は整数 -/
theorem r3_total_int (k j₀ : ℤ) (E : ℝ) (N m : ℕ)
    (hE : ((k : ℝ) + 1 / 2) * E = j₀ + 1 / 2)
    (h : Odd (r3GravitonLevelTotal N m)) :
    ∃ j : ℤ, ((k : ℝ) + 1 / 2) * (E + (r3GravitonLevelTotal N m : ℝ)) = j := by
  obtain ⟨t, ht⟩ := h
  refine ⟨j₀ + k * (2 * t + 1) + t + 1, ?_⟩
  rw [ht]
  push_cast
  linear_combination hE

/-- YM 側がスピノル的で T(N, m) が偶なら、全 c₀ = β(E + T(N, m)) は半整数のまま -/
theorem r3_total_half_int (k j₀ : ℤ) (E : ℝ) (N m : ℕ)
    (hE : ((k : ℝ) + 1 / 2) * E = j₀ + 1 / 2)
    (h : Even (r3GravitonLevelTotal N m)) :
    ∃ j : ℤ, ((k : ℝ) + 1 / 2) * (E + (r3GravitonLevelTotal N m : ℝ)) = j + 1 / 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨j₀ + 2 * k * t + t, ?_⟩
  rw [ht]
  push_cast
  linear_combination hE

/-- T(N, m) が奇なら、一周期の位相は +1（偶奇の二分岐が復活） -/
theorem r3_phase_id (k j₀ : ℤ) (E : ℝ) (N m : ℕ)
    (hE : ((k : ℝ) + 1 / 2) * E = j₀ + 1 / 2)
    (h : Odd (r3GravitonLevelTotal N m)) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((k : ℝ) + 1 / 2) * (E + (r3GravitonLevelTotal N m : ℝ)))) = 1 := by
  rw [CFT.QG5b.qg5b_full_period_id_iff]
  exact r3_total_int k j₀ E N m hE h

/-- T(N, m) が偶なら、一周期の位相は −1 のまま（スピノル的） -/
theorem r3_phase_neg_one (k j₀ : ℤ) (E : ℝ) (N m : ℕ)
    (hE : ((k : ℝ) + 1 / 2) * E = j₀ + 1 / 2)
    (h : Even (r3GravitonLevelTotal N m)) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((k : ℝ) + 1 / 2) * (E + (r3GravitonLevelTotal N m : ℝ)))) = -1 := by
  rw [CFT.QG5b.qg5b_full_period_neg_one_iff]
  obtain ⟨j, hj⟩ := r3_total_half_int k j₀ E N m hE h
  refine ⟨j, ?_⟩
  rw [hj]
  push_cast
  ring

/-- 数値: 最低の殻だけ、準位 1 では T(3, 1) = 45 -/
theorem r3_total_three_one : r3GravitonLevelTotal 3 1 = 45 := by
  norm_num [r3GravitonLevelTotal, r3GravitonShellLevel]

/-- 数値: 最低の殻だけ、準位 2 では T(3, 2) = 75 -/
theorem r3_total_three_two : r3GravitonLevelTotal 3 2 = 75 := by
  norm_num [r3GravitonLevelTotal, r3GravitonShellLevel]

/-- 数値: β = 7/2、E = 1、N = 3、m = 1 では全 c₀ = 161 -/
theorem r3_total_c0_n3_m1 :
    ((7 : ℝ) / 2) * (1 + (r3GravitonLevelTotal 3 1 : ℝ)) = 161 := by
  rw [r3_total_three_one]
  norm_num

/-- 数値: β = 7/2、E = 1、N = 3、m = 2 では全 c₀ = 266 -/
theorem r3_total_c0_n3_m2 :
    ((7 : ℝ) / 2) * (1 + (r3GravitonLevelTotal 3 2 : ℝ)) = 266 := by
  rw [r3_total_three_two]
  norm_num

/-- 具体例: β = 7/2、E = 1、N = 3、m = 1 では一周期の位相は +1 -/
theorem r3_phase_id_n3_m1 :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((3 : ℝ) + 1 / 2) * (1 + (r3GravitonLevelTotal 3 1 : ℝ)))) = 1 := by
  apply r3_phase_id 3 3 1 3 1 (by norm_num)
  rw [r3_total_three_one]
  exact ⟨22, by norm_num⟩

/-- 具体例: β = 7/2、E = 1、N = 3、m = 2 では一周期の位相は +1 -/
theorem r3_phase_id_n3_m2 :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((3 : ℝ) + 1 / 2) * (1 + (r3GravitonLevelTotal 3 2 : ℝ)))) = 1 := by
  apply r3_phase_id 3 3 1 3 2 (by norm_num)
  rw [r3_total_three_two]
  exact ⟨37, by norm_num⟩

/-- 波束の期待値: 準位上の重み w_m（和 1、平均 m̄）の波束の
    モードの期待エネルギーは n(m̄ + 1/2) -/
theorem r3_expected_level_energy (n M : ℕ) (w : ℕ → ℝ)
    (hw : ∑ m ∈ Finset.range (M + 1), w m = 1) :
    ∑ m ∈ Finset.range (M + 1), w m * (r3GravitonLevelEnergy n m : ℝ)
      = (n : ℝ) * ((∑ m ∈ Finset.range (M + 1), w m * (m : ℝ)) + 1 / 2) := by
  have h1 : ∑ m ∈ Finset.range (M + 1), w m * (r3GravitonLevelEnergy n m : ℝ)
      = (n : ℝ) * ∑ m ∈ Finset.range (M + 1), (w m * (m : ℝ) + (1 / 2) * w m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [r3GravitonLevelEnergy]
    push_cast
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
  ring

/-- 波束が準位 m̄ にピークする（平均が m̄）なら期待エネルギーは n(m̄ + 1/2) -/
theorem r3_expected_level_energy_peaked (n M : ℕ) (w : ℕ → ℝ)
    (hw : ∑ m ∈ Finset.range (M + 1), w m = 1)
    (mbar : ℝ) (hmean : ∑ m ∈ Finset.range (M + 1), w m * (m : ℝ) = mbar) :
    ∑ m ∈ Finset.range (M + 1), w m * (r3GravitonLevelEnergy n m : ℝ)
      = (n : ℝ) * (mbar + 1 / 2) := by
  rw [r3_expected_level_energy n M w hw, hmean]

end CFT.R3
