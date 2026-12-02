/-
  F3: 自由マクスウェル場・線形化した YM 場の S³ 上の量子化 (2026-11-24)

  命題帳 F3: S³ 上のベクトル場（横波モード）の量子化。電磁場のモード
  周波数・縮退と零点エネルギー 11/120（F4 で計算済み）、SU(2) YM の
  線形化（3 本、各 11/120 で計 11/40）との関係。ゲージ固定
  （クーロンゲージ）と物理モード（横波のみ）の同定が要点。

  物理の入力（標準的なスペクトル、紙の上の結果として引用）:
  単位 S³ 上、クーロンゲージ（A₀ = 0、div A = 0）でのマクスウェル場の
  横波（余完全）ベクトル球面調和関数は、殻 n ≥ 2 に対して
    周波数 ω_n = n、縮退 2(n² − 1)（ヘリシティ ± の 2 系列、各 n² − 1）
  をもつ。n = 1 では縮退 0（物理モードなし：n = 1 は純ゲージ／縦波側）。
  4 成分のポテンシャルから時間成分（A₀ = 0）と縦波（div A = 0）を
  除いた 2 つの横波偏光だけが物理的であることの数え上げが要点で、
  縮退の 2 系列（ヘリシティ）がそれに対応する。
  各横波モードは周波数 n の調和振動子で、準位は n(m + 1/2)
  （F1 のスカラーの振動子と同じ代数構造）。殻の零点エネルギーは
  (1/2)·2(n²−1)·n = n³ − n。切断和は四次発散し、その閉形式は
  N(N−1)(N+1)(N+2)/4。ゼータ繰り込みでは Σ(n³ − n) →
  ζ(−3) − ζ(−1) = 1/120 − (−1/12) = 11/120 となり、F4 の値と一致する
  （ζ(−3) = 1/120、ζ(−1) = −1/12 は既知の値として引用し、有理数演算
  の部分だけを Lean で確かめる。QG5bF4ZeroPoint が F4 の値を引用する
  のと同じ流儀）。
  線形化した SU(2) YM 場は、2 次作用が色ごとにマクスウェル型になる
  ため、各色（3 本）が同じスペクトルをもち、縮退・零点は 3 倍：
  零点エネルギーは 3 × 11/120 = 11/40（F4 の値と一致）。

  足場との関係:
  * 古典側の運動方程式・Bianchi 恒等式は CFT.Maxwell
    （MaxwellEquationsDerivation: Fd, L4, Eom, bianchi, first_variation）
    で済。本モジュールはその量子化（モード側）を扱う。
  * モード方程式 v″ + n²v = 0 と古典エネルギーの形は R3/QG5c の
    重力子モード（ω = n）と同型で、証明の型もそれに倣う。
  * 零点エネルギー 11/120・11/40 の値は F4 由来で、QG5bF4ZeroPoint
    が既に引用している。本モジュールはモード和からの再現を記録する。

  sympy による照合 (2026-11-24): 縮退 n = 2..6 で 6, 16, 30, 48, 70、
  殻零点 6, 24, 60, 120, 210、切断和の閉形式 N(N−1)(N+1)(N+2)/4
  （N = 2..6 で 6, 30, 90, 210, 420）、ζ(−3) − ζ(−1) = 11/120、
  3 倍 = 11/40、スカラーとの合計 1/240 + 11/120 + 11/40 = 89/240。

  残り: ベクトル球面調和関数のスペクトル自体の導出（S³ の余完全
  1-形式の固有値問題）は紙の入力として引用したままで、Lean での
  導出はしていない。フォック空間の構成（生成消滅演算子の交換関係
  からの構成）も行っていない（準位の代数まで）。
-/
import Mathlib

namespace CFT.F3

/-- 横波モードの周波数 ω_n = n（単位 S³、殻 n ≥ 2） -/
def f3Omega (n : ℕ) : ℚ := n

/-- ヘリシティ 1 系列あたりの縮退 n² − 1 -/
def f3HelicityDeg (n : ℕ) : ℤ := (n : ℤ) ^ 2 - 1

/-- 横波モードの縮退 2(n² − 1)（ヘリシティ ± の 2 系列） -/
def f3Deg (n : ℕ) : ℤ := 2 * ((n : ℤ) ^ 2 - 1)

/-- 殻 n の零点エネルギー (1/2)·縮退·ω = n³ − n -/
def f3ShellZP (n : ℕ) : ℚ := (n : ℚ) ^ 3 - n

/-- 切断 N までの零点和 Σ_{n=2}^{N} (n³ − n) -/
def f3Cutoff (N : ℕ) : ℚ := ∑ n ∈ Finset.Icc 2 N, ((n : ℚ) ^ 3 - n)

/-- モードの振動子準位 E_m = n(m + 1/2)（F1 と同じ代数構造） -/
def f3Level (n m : ℕ) : ℚ := (n : ℚ) * ((m : ℚ) + 1 / 2)

/-- SU(2) YM（線形化）の縮退：3 色 × マクスウェルの縮退 -/
def f3YMDeg (n : ℕ) : ℤ := 3 * f3Deg n

/-- クーロンゲージでの物理偏光の数：4 成分 − 時間成分 1 − 縦波 1 = 2 -/
theorem f3_physical_polarizations : 4 - 1 - 1 = 2 := by norm_num

/-- 縮退はヘリシティ 2 系列の和 -/
theorem f3_deg_eq_two_helicity (n : ℕ) : f3Deg n = 2 * f3HelicityDeg n := by
  simp only [f3Deg, f3HelicityDeg]

/-- n = 1 では物理モードはない（縮退 0、純ゲージ／縦波側） -/
theorem f3_deg_one : f3Deg 1 = 0 := by norm_num [f3Deg]

/-- 縮退の具体値：n = 2 で 6 -/
theorem f3_deg_two : f3Deg 2 = 6 := by norm_num [f3Deg]

/-- 縮退の具体値：n = 3 で 16 -/
theorem f3_deg_three : f3Deg 3 = 16 := by norm_num [f3Deg]

/-- 縮退の具体値：n = 4 で 30 -/
theorem f3_deg_four : f3Deg 4 = 30 := by norm_num [f3Deg]

/-- n ≥ 2 では縮退は正 -/
theorem f3_deg_pos (n : ℕ) (hn : 2 ≤ n) : 0 < f3Deg n := by
  have h : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hnn : (0 : ℤ) ≤ ((n : ℤ) - 2) * ((n : ℤ) + 2) :=
    mul_nonneg (by linarith) (by linarith)
  simp only [f3Deg]
  nlinarith

/-- 殻の零点 = (1/2)·縮退·周波数 -/
theorem f3_shell_zp_eq (n : ℕ) :
    f3ShellZP n = (1 / 2 : ℚ) * (f3Deg n : ℚ) * f3Omega n := by
  simp only [f3ShellZP, f3Deg, f3Omega]
  push_cast
  ring

/-- 殻零点の具体値：n = 2 で 6 -/
theorem f3_shell_two : f3ShellZP 2 = 6 := by norm_num [f3ShellZP]

/-- 殻零点の具体値：n = 3 で 24 -/
theorem f3_shell_three : f3ShellZP 3 = 24 := by norm_num [f3ShellZP]

/-- モード関数の第 1 微分（モード方程式の確認用） -/
theorem f3_mode_hasDerivAt (A B : ℝ) (n : ℕ) (η : ℝ) :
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

/-- モード関数の第 2 微分 -/
theorem f3_mode_hasDerivAt₂ (A B : ℝ) (n : ℕ) (η : ℝ) :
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

/-- モード方程式 v″ + n²v = 0（横波モードの時間発展） -/
theorem f3_mode_ode (A B : ℝ) (n : ℕ) (η : ℝ) :
    deriv (deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))) η
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η)) = 0 := by
  have hderiv : deriv (fun η => A * Real.cos ((n : ℝ) * η) + B * Real.sin ((n : ℝ) * η))
      = fun η => -A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η) := by
    funext x
    exact (f3_mode_hasDerivAt A B n x).deriv
  rw [hderiv, (f3_mode_hasDerivAt₂ A B n η).deriv]
  ring

/-- モードの古典エネルギー (1/2)(v′² + n²v²) = (n²/2)(A² + B²) は η によらない -/
theorem f3_mode_energy (A B : ℝ) (n : ℕ) (η : ℝ) :
    (1 / 2 : ℝ) * ((-A * (n : ℝ) * Real.sin ((n : ℝ) * η)
        + B * (n : ℝ) * Real.cos ((n : ℝ) * η)) ^ 2
      + (n : ℝ) ^ 2 * (A * Real.cos ((n : ℝ) * η)
        + B * Real.sin ((n : ℝ) * η)) ^ 2)
    = ((n : ℝ) ^ 2 / 2) * (A ^ 2 + B ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * η)
  linear_combination ((n : ℝ) ^ 2 * (A ^ 2 + B ^ 2) / 2) * hsc

/-- 振動子の零点準位：E₀ = n/2（モードあたりの零点） -/
theorem f3_level_zero (n : ℕ) : f3Level n 0 = (n : ℚ) / 2 := by
  simp only [f3Level]
  push_cast
  ring

/-- 準位間隔は n（等間隔の振動子スペクトル） -/
theorem f3_level_spacing (n m : ℕ) : f3Level n (m + 1) - f3Level n m = (n : ℚ) := by
  simp only [f3Level]
  push_cast
  ring

/-- 殻の全モードが準位 m のときの寄与は (2m + 1) × 殻零点 -/
theorem f3_shell_excited (n m : ℕ) :
    (f3Deg n : ℚ) * f3Level n m = (2 * (m : ℚ) + 1) * f3ShellZP n := by
  simp only [f3Deg, f3Level, f3ShellZP]
  push_cast
  ring

/-- 切断和の閉形式 Σ_{n=2}^{N} (n³ − n) = N(N−1)(N+1)(N+2)/4（四次発散の明示） -/
theorem f3_cutoff_closed (N : ℕ) (hN : 2 ≤ N) :
    f3Cutoff N = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) + 1) * ((N : ℚ) + 2) / 4 := by
  induction N, hN using Nat.le_induction with
  | base =>
      norm_num [f3Cutoff]
  | succ n hn ih =>
      have hsum : f3Cutoff (n + 1) = f3Cutoff n + ((n + 1 : ℚ) ^ 3 - (n + 1 : ℚ)) := by
        simp only [f3Cutoff]
        rw [Finset.sum_Icc_succ_top (show 2 ≤ n + 1 by omega)]
        push_cast
        ring
      rw [hsum, ih]
      push_cast
      ring

/-- 切断和の具体値：N = 3 で 30 -/
theorem f3_cutoff_three : f3Cutoff 3 = 30 := by
  rw [f3_cutoff_closed 3 (by norm_num)]
  norm_num

/-- 切断和の具体値：N = 4 で 90 -/
theorem f3_cutoff_four : f3Cutoff 4 = 90 := by
  rw [f3_cutoff_closed 4 (by norm_num)]
  norm_num

/-- 切断和は正（N ≥ 2） -/
theorem f3_cutoff_pos (N : ℕ) (hN : 2 ≤ N) : 0 < f3Cutoff N := by
  rw [f3_cutoff_closed N hN]
  have hN' : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  apply div_pos _ (by norm_num : (0 : ℚ) < 4)
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- ζ 値（引用）からの零点エネルギー：a = ζ(−3) = 1/120、b = ζ(−1) = −1/12 なら a − b = 11/120 -/
theorem f3_zp_from_zeta (a b : ℚ) (ha : a = 1 / 120) (hb : b = -1 / 12) :
    a - b = 11 / 120 := by
  rw [ha, hb]
  norm_num

/-- 繰り込まれたマクスウェル零点エネルギー 11/120（F4 の値の再現） -/
theorem f3_maxwell_zp : (1 / 120 : ℚ) - (-1 / 12 : ℚ) = 11 / 120 := by norm_num

/-- YM の縮退は 6(n² − 1)（3 色 × ヘリシティ 2 系列） -/
theorem f3_ym_deg (n : ℕ) : f3YMDeg n = 6 * ((n : ℤ) ^ 2 - 1) := by
  simp only [f3YMDeg, f3Deg]
  ring

/-- YM の殻零点はマクスウェルの 3 倍 -/
theorem f3_ym_shell (n : ℕ) :
    (1 / 2 : ℚ) * (f3YMDeg n : ℚ) * f3Omega n = 3 * f3ShellZP n := by
  simp only [f3YMDeg, f3Deg, f3Omega, f3ShellZP]
  push_cast
  ring

/-- YM の零点エネルギー：3 色 × 11/120 = 11/40（F4 の値と一致） -/
theorem f3_ym_zp : 3 * (11 / 120 : ℚ) = 11 / 40 := by norm_num

/-- 参考：スカラー + 電磁場 + YM の零点の合計 1/240 + 11/120 + 11/40 = 89/240 -/
theorem f3_scalar_em_ym_sum : (1 / 240 : ℚ) + 11 / 120 + 11 / 40 = 89 / 240 := by
  norm_num

end CFT.F3
