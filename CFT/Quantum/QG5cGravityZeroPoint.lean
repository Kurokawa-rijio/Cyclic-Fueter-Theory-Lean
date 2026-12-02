/-
  QG5c Ω の偶奇・第2段 (2026-11-22 夜間): 重力の零点の寄与 (QG5c-2) と R3 の第1段

  命題帳 QG5c: 物理的な状態が Ω について偶か奇か（重力と YM の零点の
  相対値 mod 2）。第1段で、半周期の発展 U の偶奇の二分岐は c₀ ∈ ℤ の
  ときにだけ存在し、検討済みの三つの量子化（古典 β = n+1/2、E₀ による
  修正、F4 による修正）はいずれも c₀ = n+1/2（スピノル的）を与えることを
  示した。この段は、c₀ mod 2 への重力の零点の寄与を定量化する。

  物理の入力（命題帳 R3 より、紙の上で済）: トールマン宇宙の上の
  球対称でない線形摂動（重力波）のモード v = a·h は v″ + n²v = 0、
  ω = n、n ≥ 3、縮退 2(n²−4) を満たす。各モードは振動数 n の調和振動子
  で、QG5 の [f, π] = i と同じ無次元のエネルギー単位では準位は
  (m + 1/2)·n、零点エネルギーは n/2。殻 n の零点は縮退 × n/2 =
  n(n²−4)。切断 N までの和 S(N) = Σ_{n=3}^{N} n(n²−4) は
  (N−2)(N−1)(N+2)(N+3)/4 = N⁴/4 + N³/2 − 7N²/4 − 2N + 3 で、
  N → ∞ で四次発散する（零点和の期待どおりの発散。繰り込みが必要）。

  主結果: β = m + 1/2（半整数の量子化）のとき、重力の零点による
  c₀ のずれ Δc₀ = β·S(N) は、S(N) が偶なら整数、奇なら半整数。
  S(N) のパリティは N mod 4 で決まる（N ≡ 0, 3 で奇、N ≡ 1, 2 で偶）。
  すなわち YM 側がスピノル的（βE = k+1/2）なら、重力の零点を入れると
  全 c₀ = β(E + S(N)) は S(N) が奇のときに整数（偶奇の二分岐が復活し、
  一周期の位相は +1）、S(N) が偶のときに半整数のまま（一周期の位相は
  −1）。具体例: β = 7/2、E = 1、N = 3 では S(3) = 15、全 c₀ = 56。
  注意: この結論は切断 N に依存する（N mod 4 で反転する）ため、
  QG5c のパリティの問いを切断に依らない形では決めない。切断に依らない
  答えには零点和の繰り込み（ゼータ関数等）が要り、F4 のアノマリー照合と
  ともに残る。WDW の順序づけによる ½ 自体のずれも未着手。
  sympy による照合: S(N) の閉形式と N = 3..20 での和との一致、
  パリティ (N mod 4 = 0, 3 で奇、1, 2 で偶)、S(3) = 15・S(4) = 63・
  S(5) = 168、β = 7/2・E = 1 での全 c₀ = 56・224・1183/2。
-/
import CFT.Quantum.QG5bBouncePhase

open Real Complex

namespace CFT.QG5c

/-- 重力子モードの殻 n の零点エネルギー: 縮退 2(n²−4) × (1/2)·n -/
def qg5cGravitonShellZP (n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) ^ 2 - 4)

/-- 切断 N までの重力の零点エネルギー: Σ_{n=3}^{N} n(n²−4) -/
def qg5cGravitonZP (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 3 N, qg5cGravitonShellZP n

/-- 殻の零点 = 縮退 × モードあたりの零点 -/
theorem qg5c_graviton_shell_zp (n : ℕ) :
    (qg5cGravitonShellZP n : ℚ) = 2 * ((n : ℚ) ^ 2 - 4) * ((n : ℚ) / 2) := by
  simp only [qg5cGravitonShellZP]
  push_cast
  ring

/-- モード関数の第1微分 -/
theorem qg5c_graviton_mode_hasDerivAt (A B : ℝ) (n : ℕ) (η : ℝ) :
    HasDerivAt (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))
      (-A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η)) η := by
  have hlin : HasDerivAt (fun η : ℝ => (n : ℝ) * η) (n : ℝ) η := by
    simpa using (hasDerivAt_id η).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun η => Real.cos ((n : ℝ) * η))
      (-(Real.sin ((n : ℝ) * η)) * (n : ℝ)) η := hlin.cos
  have hsin : HasDerivAt (fun η => Real.sin ((n : ℝ) * η))
      (Real.cos ((n : ℝ) * η) * (n : ℝ)) η := hlin.sin
  have h3 := (hcos.const_mul A).add (hsin.const_mul B)
  exact h3.congr_deriv (by ring)

/-- モード関数の第2微分 -/
theorem qg5c_graviton_mode_hasDerivAt₂ (A B : ℝ) (n : ℕ) (η : ℝ) :
    HasDerivAt
      (fun η => -A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η))
      (-A * (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * η)
        - B * (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * η)) η := by
  have hlin : HasDerivAt (fun η : ℝ => (n : ℝ) * η) (n : ℝ) η := by
    simpa using (hasDerivAt_id η).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun η => Real.cos ((n : ℝ) * η))
      (-(Real.sin ((n : ℝ) * η)) * (n : ℝ)) η := hlin.cos
  have hsin : HasDerivAt (fun η => Real.sin ((n : ℝ) * η))
      (Real.cos ((n : ℝ) * η) * (n : ℝ)) η := hlin.sin
  have h3 := (hsin.const_mul (-A * (n : ℝ))).add (hcos.const_mul (B * (n : ℝ)))
  exact h3.congr_deriv (by ring)

/-- モード方程式 v″ + n²v = 0（R3 の紙の上の式の Lean での確認） -/
theorem qg5c_graviton_mode_ode (A B : ℝ) (n : ℕ) (η : ℝ) :
    deriv (deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))) η
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η)) = 0 := by
  have hderiv : deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))
      = fun η => -A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η) := by
    funext x
    exact (qg5c_graviton_mode_hasDerivAt A B n x).deriv
  rw [hderiv, (qg5c_graviton_mode_hasDerivAt₂ A B n η).deriv]
  ring

/-- モードの古典エネルギー (1/2)(v′² + n²v²) = (n²/2)(A² + B²) は η によらない -/
theorem qg5c_graviton_mode_energy (A B : ℝ) (n : ℕ) (η : ℝ) :
    (1 / 2 : ℝ) * ((-A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η)) ^ 2
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η)
        + B * Real.sin ((n : ℝ) * η)) ^ 2)
    = ((n : ℝ) ^ 2 / 2) * (A ^ 2 + B ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * η)
  linear_combination ((n : ℝ) ^ 2 * (A ^ 2 + B ^ 2) / 2) * hsc

/-- 切断 N までの重力の零点和の閉形式 -/
theorem qg5c_graviton_zp_sum (N : ℕ) (hN : 3 ≤ N) :
    (qg5cGravitonZP N : ℚ) =
      ((N : ℚ) - 2) * ((N : ℚ) - 1) * ((N : ℚ) + 2) * ((N : ℚ) + 3) / 4 := by
  induction N, hN using Nat.le_induction with
  | base =>
      norm_num [qg5cGravitonZP, qg5cGravitonShellZP]
  | succ n hn ih =>
      have hsum : (qg5cGravitonZP (n + 1) : ℚ)
          = (qg5cGravitonZP n : ℚ) + (qg5cGravitonShellZP (n + 1) : ℚ) := by
        have h : qg5cGravitonZP (n + 1)
            = qg5cGravitonZP n + qg5cGravitonShellZP (n + 1) := by
          simp only [qg5cGravitonZP]
          rw [Finset.sum_Icc_succ_top (show 3 ≤ n + 1 by omega)]
        rw [h]
        push_cast
        ring
      rw [hsum, ih]
      simp only [qg5cGravitonShellZP]
      push_cast
      ring

/-- 零点和の四次式への展開（四次発散の明示） -/
theorem qg5c_graviton_zp_expand (N : ℕ) (hN : 3 ≤ N) :
    (qg5cGravitonZP N : ℚ) =
      ((N : ℚ) ^ 4 + 2 * (N : ℚ) ^ 3 - 7 * (N : ℚ) ^ 2 - 8 * (N : ℚ) + 12) / 4 := by
  rw [qg5c_graviton_zp_sum N hN]
  ring

/-- 零点和は正（N ≥ 3） -/
theorem qg5c_graviton_zp_pos (N : ℕ) (hN : 3 ≤ N) : 0 < qg5cGravitonZP N := by
  have h : (0 : ℚ) < (qg5cGravitonZP N : ℚ) := by
    rw [qg5c_graviton_zp_sum N hN]
    have hN' : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    apply div_pos _ (by norm_num : (0 : ℚ) < 4)
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  exact_mod_cast h

/-- 零点和のパリティは N mod 4 で決まる -/
theorem qg5c_graviton_zp_parity (N : ℕ) (hN : 3 ≤ N) :
    (qg5cGravitonZP N) % 2 = if N % 4 = 0 ∨ N % 4 = 3 then 1 else 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
      norm_num [qg5cGravitonZP, qg5cGravitonShellZP]
  | succ n hn ih =>
      have hsum : qg5cGravitonZP (n + 1)
          = qg5cGravitonZP n + qg5cGravitonShellZP (n + 1) := by
        simp only [qg5cGravitonZP]
        rw [Finset.sum_Icc_succ_top (show 3 ≤ n + 1 by omega)]
      have hterm : (qg5cGravitonShellZP (n + 1)) % 2 = ((n + 1 : ℕ) : ℤ) % 2 := by
        have hshell : qg5cGravitonShellZP (n + 1)
            = ((n + 1 : ℕ) : ℤ) * ((((n + 1 : ℕ) : ℤ)) ^ 2 - 4) := rfl
        rw [hshell]
        rcases Int.even_or_odd (((n + 1 : ℕ) : ℤ)) with hev | hodd
        · have h2 : Even ((((n + 1 : ℕ) : ℤ)) * ((((n + 1 : ℕ) : ℤ)) ^ 2 - 4)) :=
            hev.mul_right _
          rw [Int.even_iff] at hev h2
          rw [h2, hev]
        · have hodd2 : Odd ((((n + 1 : ℕ) : ℤ)) ^ 2 - 4) :=
            hodd.pow.sub_even ⟨2, by norm_num⟩
          have hodd3 : Odd ((((n + 1 : ℕ) : ℤ)) * ((((n + 1 : ℕ) : ℤ)) ^ 2 - 4)) :=
            hodd.mul hodd2
          rw [Int.odd_iff] at hodd hodd3
          rw [hodd3, hodd]
      rw [hsum, Int.add_emod, ih, hterm]
      omega

/-- N ≡ 1, 2 (mod 4) なら零点和は偶 -/
theorem qg5c_graviton_zp_even (N : ℕ) (hN : 3 ≤ N) (h : N % 4 = 1 ∨ N % 4 = 2) :
    Even (qg5cGravitonZP N) := by
  rw [Int.even_iff, qg5c_graviton_zp_parity N hN]
  have hneg : ¬(N % 4 = 0 ∨ N % 4 = 3) := by omega
  rw [if_neg hneg]

/-- N ≡ 0, 3 (mod 4) なら零点和は奇 -/
theorem qg5c_graviton_zp_odd (N : ℕ) (hN : 3 ≤ N) (h : N % 4 = 0 ∨ N % 4 = 3) :
    Odd (qg5cGravitonZP N) := by
  rw [Int.odd_iff, qg5c_graviton_zp_parity N hN, if_pos h]

/-- β = m + 1/2、S(N) が偶ならずれ Δc₀ = β·S(N) は整数 -/
theorem qg5c_graviton_shift_int (m : ℤ) (N : ℕ) (hN : 3 ≤ N)
    (h : Even (qg5cGravitonZP N)) :
    ∃ k : ℤ, ((m : ℝ) + 1 / 2) * (qg5cGravitonZP N : ℝ) = k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨2 * m * t + t, ?_⟩
  rw [ht]
  push_cast
  ring

/-- β = m + 1/2、S(N) が奇ならずれ Δc₀ = β·S(N) は半整数 -/
theorem qg5c_graviton_shift_half_int (m : ℤ) (N : ℕ) (hN : 3 ≤ N)
    (h : Odd (qg5cGravitonZP N)) :
    ∃ k : ℤ, ((m : ℝ) + 1 / 2) * (qg5cGravitonZP N : ℝ) = k + 1 / 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨2 * m * t + m + t, ?_⟩
  rw [ht]
  push_cast
  ring

/-- YM 側がスピノル的で S(N) が奇なら、全 c₀ = β(E + S(N)) は整数になる -/
theorem qg5c_graviton_total_int (m k : ℤ) (E : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hE : ((m : ℝ) + 1 / 2) * E = k + 1 / 2)
    (h : Odd (qg5cGravitonZP N)) :
    ∃ j : ℤ, ((m : ℝ) + 1 / 2) * (E + (qg5cGravitonZP N : ℝ)) = j := by
  obtain ⟨t, ht⟩ := h
  refine ⟨k + m * (2 * t + 1) + t + 1, ?_⟩
  rw [ht]
  push_cast
  linear_combination hE

/-- YM 側がスピノル的で S(N) が偶なら、全 c₀ = β(E + S(N)) は半整数のまま -/
theorem qg5c_graviton_total_half_int (m k : ℤ) (E : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hE : ((m : ℝ) + 1 / 2) * E = k + 1 / 2)
    (h : Even (qg5cGravitonZP N)) :
    ∃ j : ℤ, ((m : ℝ) + 1 / 2) * (E + (qg5cGravitonZP N : ℝ)) = j + 1 / 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨k + 2 * m * t + t, ?_⟩
  rw [ht]
  push_cast
  linear_combination hE

/-- S(N) が奇なら、一周期の位相は +1（偶奇の二分岐が復活） -/
theorem qg5c_graviton_phase_id (m k : ℤ) (E : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hE : ((m : ℝ) + 1 / 2) * E = k + 1 / 2)
    (h : Odd (qg5cGravitonZP N)) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((m : ℝ) + 1 / 2) * (E + (qg5cGravitonZP N : ℝ)))) = 1 := by
  rw [CFT.QG5b.qg5b_full_period_id_iff]
  exact qg5c_graviton_total_int m k E N hN hE h

/-- S(N) が偶なら、一周期の位相は −1 のまま（スピノル的） -/
theorem qg5c_graviton_phase_neg_one (m k : ℤ) (E : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (hE : ((m : ℝ) + 1 / 2) * E = k + 1 / 2)
    (h : Even (qg5cGravitonZP N)) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((m : ℝ) + 1 / 2) * (E + (qg5cGravitonZP N : ℝ)))) = -1 := by
  rw [CFT.QG5b.qg5b_full_period_neg_one_iff]
  obtain ⟨j, hj⟩ := qg5c_graviton_total_half_int m k E N hN hE h
  refine ⟨j, ?_⟩
  rw [hj]
  push_cast
  ring

/-- 数値: 最低の殻だけの零点 S(3) = 15 -/
theorem qg5c_graviton_zp_three : qg5cGravitonZP 3 = 15 := by
  norm_num [qg5cGravitonZP, qg5cGravitonShellZP]

/-- 数値: S(4) = 63 -/
theorem qg5c_graviton_zp_four : qg5cGravitonZP 4 = 63 := by
  have h : qg5cGravitonZP 4 = qg5cGravitonZP 3 + qg5cGravitonShellZP 4 := by
    show qg5cGravitonZP (3 + 1) = qg5cGravitonZP 3 + qg5cGravitonShellZP (3 + 1)
    simp only [qg5cGravitonZP]
    rw [Finset.sum_Icc_succ_top (show 3 ≤ 3 + 1 by norm_num)]
  rw [h, qg5c_graviton_zp_three]
  norm_num [qg5cGravitonShellZP]

/-- 数値: S(5) = 168 -/
theorem qg5c_graviton_zp_five : qg5cGravitonZP 5 = 168 := by
  have h : qg5cGravitonZP 5 = qg5cGravitonZP 4 + qg5cGravitonShellZP 5 := by
    show qg5cGravitonZP (4 + 1) = qg5cGravitonZP 4 + qg5cGravitonShellZP (4 + 1)
    simp only [qg5cGravitonZP]
    rw [Finset.sum_Icc_succ_top (show 3 ≤ 4 + 1 by norm_num)]
  rw [h, qg5c_graviton_zp_four]
  norm_num [qg5cGravitonShellZP]

/-- 数値: β = 7/2、E = 1、N = 3 では全 c₀ = 56 -/
theorem qg5c_graviton_total_n3 :
    ((7 : ℝ) / 2) * (1 + (qg5cGravitonZP 3 : ℝ)) = 56 := by
  rw [qg5c_graviton_zp_three]
  norm_num

/-- 具体例: β = 7/2、E = 1、N = 3 では一周期の位相は +1 -/
theorem qg5c_graviton_phase_id_n3 :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I
      * Complex.ofReal (((3 : ℝ) + 1 / 2) * (1 + (qg5cGravitonZP 3 : ℝ)))) = 1 := by
  apply qg5c_graviton_phase_id 3 3 1 3 (by norm_num) (by norm_num)
  rw [qg5c_graviton_zp_three]
  exact ⟨7, by norm_num⟩

end CFT.QG5c
