/-
  R3 第3段 : 重力子零点和の繰り込み——切断に依らない有限な寄与

  命題帳 R3: 球対称でない線形摂動（重力波）: トールマン宇宙の上では
  v = a·h が v″ + n²v = 0（ω = n、n ≥ 3、縮退 2(n²−4)）。
  第1段（CFT.Quantum.QG5cGravityZeroPoint）で重力子は零点エネルギー
  S(N) = Σ_{n=3}^{N} n(n²−4) = (N−2)(N−1)(N+2)(N+3)/4 の形で QG5 の
  シュレディンガー方程式に入ったが、和は四次発散で切断依存だった。
  第2段（CFT.R3.R3GravitonExcitedLevels）で励起準位も組み込んだ。
  この段は残り: 完全な組み込み——繰り込み済みの有限な寄与。

  繰り込みの候補と結論:
  (a) ゼータ関数繰り込み: 殻の零点 n(n²−4) = n³ − 4n の和を
      ζ(−3) = 1/120、ζ(−1) = −1/12（厳密値）で解析接続すると、
      全域（n ≥ 1）の値は ζ(−3) − 4ζ(−1) = 41/120。
      物理的な殻は n ≥ 3 なので、n = 1 の項（多項式の値 −3）と
      n = 2 の項（0）を差し引いて（解析接続では差し引きは符号反転）、
      繰り込み済みの零点は 41/120 + 3 = 401/120。
      これは F4 の重力子零点エネルギー 401/120（ゼータ繰り込み、
      CFT.Quantum.QG5bF4ZeroPoint で使用）と完全一致する。
      注意: 縮退 2(n²−4) は n = 1 では負（−6）で物理的な TT モード
      ではない。ゼータ値は多項式 n³−4n の解析接続として n = 1, 2 を
      含む形で定義され、その寄与を差し引くことで 401/120 が出る。
  (b) 差し引き処方（切断多項式の有限部分）: S(N) の展開
      N⁴/4 + N³/2 − 7N²/4 − 2N + 3 のうち正の冪を落とした定数項は 3 で、
      ゼータ値 401/120 とは 41/120（＝全域ゼータ値そのもの）だけずれる。
      すなわち「有限部分」は処方依存であり、ゼータ処方と多項式の
      定数項処方は一致しない。F4（アノマリー側）との整合がゼータ処方を
      選ぶ根拠になる。
  (c) QG5 への有限のずれ: 繰り込んだ Δc₀ = β·(401/120)。
      401 は素数で 240 と互いに素なため、β = k + 1/2（半整数の量子化）
      のもとで Δc₀ は整数にも半整数にもならない（すべての k で）。
      YM 側がスピノル的（βE = j + 1/2）でも、全 c₀ = β(E + 401/120) は
      整数にも半整数にもならず、一周期の位相は +1 にも −1 にもならない。
      これは切断 N を含まない文であり、第1・2段のパリティ結論
      （N mod 4 で反転する切断依存の結論）を置き換える、切断に依らない
      結論である。F4 の値を入れた QG5b-2c の結論（位相は ±1 のどちら
      でもない）とも整合する。数値: β = 7/2 では Δc₀ = 2807/240、
      E = 1 と合わせた全 c₀ = 3647/240。
      また繰り込み値はどの切断和 S(N)（N ≥ 3）とも一致しない
      （S(N) は整数、401/120 は非整数）。

  検証方法: ζ(−1) = −1/12、ζ(−3) = 1/120 の厳密値を sympy で照合し、
  41/120 + 3 = 401/120、S(N) の展開の定数項 3、差 41/120、
  β = 7/2 での 2807/240・3647/240、401 の素数性を確認した。
  フロートの桁は根拠にしていない（すべて有理数の恒等式）。
  残り: ゼータ関数の解析接続そのものの Lean 形式化（この段では
  ζ(−1), ζ(−3) の値は厳密な有理定数として置いた）、励起準位の
  繰り込み（励起は有限個モードの物理的状態として扱うのが標準で、
  ここでは零点のみ繰り込んだ）、WDW の順序づけによる ½ のずれ。
-/
import CFT.Quantum.R3GravitonExcitedLevels

open Real Complex

namespace CFT.R3

/-- ゼータ値 ζ(−1) = −1/12（厳密値、sympy 照合済み） -/
def r3renZetaNegOne : ℚ := -1 / 12

/-- ゼータ値 ζ(−3) = 1/120（厳密値、sympy 照合済み） -/
def r3renZetaNegThree : ℚ := 1 / 120

/-- 全域（n ≥ 1）のゼータ正規化値 ζ(−3) − 4ζ(−1):
    Σ n³ − 4 Σ n の解析接続 -/
def r3renZetaFull : ℚ := r3renZetaNegThree - 4 * r3renZetaNegOne

/-- 繰り込み済みの重力子零点: 全域ゼータ値から n = 1, 2 の殻の
    多項式項を差し引いたもの（物理的な殻 n ≥ 3 の和の解析接続） -/
def r3renGravitonZP : ℚ :=
  r3renZetaFull - (CFT.QG5c.qg5cGravitonShellZP 1 : ℚ)
    - (CFT.QG5c.qg5cGravitonShellZP 2 : ℚ)

/-- 差し引き処方の有限部分: 切断多項式 S(N) の定数項 -/
def r3renCutoffFinite : ℚ := 3

/-- 全域ゼータ値 = 41/120 -/
theorem r3ren_zeta_full_value : r3renZetaFull = 41 / 120 := by
  norm_num [r3renZetaFull, r3renZetaNegThree, r3renZetaNegOne]

/-- n = 1 の殻の多項式項は −3 -/
theorem r3ren_shell_one : CFT.QG5c.qg5cGravitonShellZP 1 = -3 := by
  norm_num [CFT.QG5c.qg5cGravitonShellZP]

/-- n = 2 の殻の多項式項は 0 -/
theorem r3ren_shell_two : CFT.QG5c.qg5cGravitonShellZP 2 = 0 := by
  norm_num [CFT.QG5c.qg5cGravitonShellZP]

/-- 繰り込み済みの重力子零点 = 401/120 -/
theorem r3ren_graviton_zp_value : r3renGravitonZP = 401 / 120 := by
  unfold r3renGravitonZP
  rw [r3ren_zeta_full_value, r3ren_shell_one, r3ren_shell_two]
  norm_num

/-- 繰り込み済みの重力子零点（実数版） = 401/120 -/
theorem r3ren_graviton_zp_value_real : (r3renGravitonZP : ℝ) = 401 / 120 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) r3ren_graviton_zp_value
  refine h.trans ?_
  norm_num

/-- 繰り込み済みの重力子零点は正 -/
theorem r3ren_graviton_zp_pos : 0 < r3renGravitonZP := by
  rw [r3ren_graviton_zp_value]
  norm_num

-- 【訂正 （点検）】下の 33/40 は YM の零点を 3 倍二重にかけた誤り。
-- 正しい YM の零点は 11/40 で、和は `r3ren_f4_eym_consistency_corrected`（217/60）。
/-- 【警告：誤読】33/40 は YM 零点 11/40（3 本分合計）の 3 倍の二重数えであり、正しい和は訂正版定理を参照。本定理は算術の記録として残すもので、物理的な零点の和として引用しないこと。 旧読み: 33/40 + 401/120 = 25/6（訂正版 `r3ren_f4_eym_consistency_corrected`: 217/60） -/
theorem r3ren_f4_eym_consistency :
    (33 / 40 : ℚ) + r3renGravitonZP = 25 / 6 := by
  rw [r3ren_graviton_zp_value]
  norm_num

/-- 【訂正】正しい YM の零点 11/40 と繰り込み済み重力子 401/120 の和は 217/60 -/
theorem r3ren_f4_eym_consistency_corrected :
    (11 / 40 : ℚ) + r3renGravitonZP = 217 / 60 := by
  rw [r3ren_graviton_zp_value]
  norm_num

/-- 切断和の分離: S(N) = 発散部分（N の正の冪）+ 有限部分 3 -/
theorem r3ren_cutoff_decomp (N : ℕ) (hN : 3 ≤ N) :
    (CFT.QG5c.qg5cGravitonZP N : ℚ)
      = ((N : ℚ) ^ 4 + 2 * (N : ℚ) ^ 3 - 7 * (N : ℚ) ^ 2 - 8 * (N : ℚ)) / 4
        + r3renCutoffFinite := by
  rw [CFT.QG5c.qg5c_graviton_zp_expand N hN]
  simp only [r3renCutoffFinite]
  ring

/-- 数値確認: N = 3 では発散部分 12 と有限部分 3 で S(3) = 15 -/
theorem r3ren_cutoff_decomp_three :
    (CFT.QG5c.qg5cGravitonZP 3 : ℚ)
      = ((3 : ℚ) ^ 4 + 2 * (3 : ℚ) ^ 3 - 7 * (3 : ℚ) ^ 2 - 8 * (3 : ℚ)) / 4
        + r3renCutoffFinite := by
  rw [CFT.QG5c.qg5c_graviton_zp_three]
  norm_num [r3renCutoffFinite]

/-- 処方のずれ: ゼータ値 − 切断の有限部分 = 全域ゼータ値 41/120 -/
theorem r3ren_scheme_difference :
    r3renGravitonZP - r3renCutoffFinite = r3renZetaFull := by
  rw [r3ren_graviton_zp_value, r3ren_zeta_full_value]
  norm_num [r3renCutoffFinite]

/-- 切断の有限部分（3）とゼータ値（401/120）は異なる（処方依存性） -/
theorem r3ren_cutoff_finite_ne_zeta : r3renCutoffFinite ≠ r3renGravitonZP := by
  rw [r3ren_graviton_zp_value]
  norm_num [r3renCutoffFinite]

/-- 繰り込み値はどの切断和 S(N)（N ≥ 3）とも一致しない:
    S(N) は整数だが 401/120 は非整数 -/
theorem r3ren_ne_cutoff_sum (N : ℕ) :
    (CFT.QG5c.qg5cGravitonZP N : ℚ) ≠ r3renGravitonZP := by
  intro h
  rw [r3ren_graviton_zp_value] at h
  have h1 : (CFT.QG5c.qg5cGravitonZP N : ℚ) * 120 = 401 := by
    rw [h]
    norm_num
  have hZ : CFT.QG5c.qg5cGravitonZP N * 120 = 401 := by exact_mod_cast h1
  omega

/-- 整数補題: 奇数 × 401 は 240 の倍数にならない（401 は奇数） -/
theorem r3ren_int_401_ne_mul_240 (k m : ℤ) : (2 * k + 1) * 401 ≠ m * 240 := by
  omega

/-- 整数補題: 奇数 × 401 は 240m + 120 の形にもならない -/
theorem r3ren_int_401_ne_mul_240_add_120 (k m : ℤ) :
    (2 * k + 1) * 401 ≠ m * 240 + 120 := by
  omega

/-- 繰り込んだずれ Δc₀ = β·(401/120) は、β = k + 1/2 なら整数にならない -/
theorem r3ren_shift_not_int (k m : ℤ) :
    ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ) ≠ (m : ℝ) := by
  intro h
  rw [r3ren_graviton_zp_value_real] at h
  have hZ : (2 * k + 1) * 401 = m * 240 := by
    have h1 : (((2 * k + 1) * 401 : ℤ) : ℝ) = ((m * 240 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact r3ren_int_401_ne_mul_240 k m hZ

/-- 繰り込んだずれ Δc₀ = β·(401/120) は、β = k + 1/2 なら半整数にもならない -/
theorem r3ren_shift_not_half_int (k m : ℤ) :
    ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  rw [r3ren_graviton_zp_value_real] at h
  have hZ : (2 * k + 1) * 401 = m * 240 + 120 := by
    have h1 : (((2 * k + 1) * 401 : ℤ) : ℝ) = ((m * 240 + 120 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact r3ren_int_401_ne_mul_240_add_120 k m hZ

/-- YM 側がスピノル的（βE = j + 1/2）でも、繰り込み済みの全
    c₀ = β(E + 401/120) は整数にならない -/
theorem r3ren_total_not_int (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = j + 1 / 2) (m : ℤ) :
    ((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ)) ≠ (m : ℝ) := by
  intro h
  have hsplit : ((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ))
      = ((k : ℝ) + 1 / 2) * E + ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ) := by
    ring
  rw [hsplit, hE] at h
  have hsh : ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ)
      = ((m - j - 1 : ℤ) : ℝ) + 1 / 2 := by
    push_cast
    linarith [h]
  exact r3ren_shift_not_half_int k (m - j - 1) hsh

/-- YM 側がスピノル的でも、繰り込み済みの全 c₀ は半整数にもならない -/
theorem r3ren_total_not_half_int (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = j + 1 / 2) (m : ℤ) :
    ((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ)) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  have hsplit : ((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ))
      = ((k : ℝ) + 1 / 2) * E + ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ) := by
    ring
  rw [hsplit, hE] at h
  have hsh : ((k : ℝ) + 1 / 2) * (r3renGravitonZP : ℝ)
      = ((m - j : ℤ) : ℝ) := by
    push_cast
    linarith [h]
  exact r3ren_shift_not_int k (m - j) hsh

/-- 繰り込み済みの全 c₀ では、一周期の位相は +1 にならない
    （切断に依らない文: N を含まない） -/
theorem r3ren_phase_not_one (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = j + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ)))) ≠ 1 := by
  intro h
  rw [CFT.QG5b.qg5b_full_period_id_iff] at h
  obtain ⟨m, hm⟩ := h
  exact r3ren_total_not_int k j E hE m hm

/-- 繰り込み済みの全 c₀ では、一周期の位相は −1 にもならない -/
theorem r3ren_phase_not_neg_one (k j : ℤ) (E : ℝ)
    (hE : ((k : ℝ) + 1 / 2) * E = j + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((k : ℝ) + 1 / 2) * (E + (r3renGravitonZP : ℝ)))) ≠ -1 := by
  intro h
  rw [CFT.QG5b.qg5b_full_period_neg_one_iff] at h
  obtain ⟨m, hm⟩ := h
  exact r3ren_total_not_half_int k j E hE m (by linarith [hm])

/-- 数値: β = 7/2 では繰り込んだずれ Δc₀ = 2807/240 -/
theorem r3ren_shift_beta_seven_halves :
    (7 / 2 : ℝ) * (r3renGravitonZP : ℝ) = 2807 / 240 := by
  rw [r3ren_graviton_zp_value_real]
  norm_num

/-- 数値: β = 7/2、E = 1 では繰り込み済みの全 c₀ = 3647/240 -/
theorem r3ren_total_beta_seven_halves :
    (7 / 2 : ℝ) * (1 + (r3renGravitonZP : ℝ)) = 3647 / 240 := by
  rw [r3ren_graviton_zp_value_real]
  norm_num

end CFT.R3
