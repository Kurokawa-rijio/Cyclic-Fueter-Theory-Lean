import CFT.Spherical.R2PhiAuxACapAssembly

/-
  PHI-0.94-d2b1b1b5b1a2a1a2: 3因子のうち F_W = [W/(1-W²)]/[W₀/(1-W₀²)] ≤ 7/5 を、
  v の3帯での W の値・増分の bound へ帰着する。

  log F_W = ∫₀^v T2 dt、T2 = W_v·g(W)、g(W) = (1+W²)/(W(1-W²))。
  g'(W) = (W⁴+4W²-1)/(W(1-W²))² で、W ≥ 1/2 では分子 ≥ 1/16 > 0、
  すなわち g は [1/2,1) で増加（差の因数分解で形式化）。
  W_v ≥ 0（W は v 増加）なら各帯で
    ∫ T2 ≤ g(W(帯右端))·(W(帯右端) − W(帯左端))。
  帯 [0,0.3]・[0.3,0.6]・[0.6,0.885] に対し
    W(0.3) ≤ 623/1000、W(0.6) ≤ 652/1000、W(0.885) ≤ 673/1000、
    増分 ≤ 37/1000、293/10000、213/10000
  が立てば和 ≤ 331/1000（有理数厳密、診断和 0.330189…）で、
  e^{331/1000} < 7/5（50桁 1.392359…）から F_W < 7/5。
  診断（u=0.885）: W 帯右端 0.622329・0.651482・0.672626、
  増分 0.036592・0.029153・0.021144（いずれも bound の内側、
  余裕 0.0001〜0.0007 と薄い）。6個の W bound の区間認定が
  残る本体（新葉 a1a2a、OPEN・重い）。

  否定的結果: T2 の減衰 route は使えない。(log T2)_v の診断最大は
  −0.447985 で、帽子 T2(u,0) ≤ 47/100（50桁 0.467720…）と
  減衰率 11/25 を仮定しても積分 bound は 0.344527… > log(7/5)
  = 0.336472… で届かない。帽子では W_uv = sinθ/2（θ = u/√2、
  Ω = r = cos²θ、W = sinθ）ゆえ W_v(u,0) = (√2/2)(1−cosθ)。
  検証 検証記録 全 PASS。
-/

namespace CFT.R2PhiAuxAFwBand

/-- g の差の因数分解（代数核）:
    g(b) − g(a) = (b−a)(a²b²+a²+2ab+b²−1) / (ab(1−a²)(1−b²))。 -/
theorem g_diff_factor {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : (1:ℝ) - a ^ 2 ≠ 0) (hb2 : (1:ℝ) - b ^ 2 ≠ 0) :
    (1 + b ^ 2) / (b * (1 - b ^ 2)) - (1 + a ^ 2) / (a * (1 - a ^ 2))
      = (b - a) * (a ^ 2 * b ^ 2 + a ^ 2 + 2 * a * b + b ^ 2 - 1)
        / (a * b * (1 - a ^ 2) * (1 - b ^ 2)) := by
  field_simp
  ring

/-- g は [1/2,1) で単調増加: 1/2 ≤ a ≤ b < 1 なら g(a) ≤ g(b)。
    鍵は a²+2ab+b² = (a+b)² ≥ 1。 -/
theorem g_mono {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (1 + a ^ 2) / (a * (1 - a ^ 2)) ≤ (1 + b ^ 2) / (b * (1 - b ^ 2)) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have ha2 : (0:ℝ) < 1 - a ^ 2 := by nlinarith
  have hb2 : (0:ℝ) < 1 - b ^ 2 := by nlinarith
  have hdiff := g_diff_factor (a := a) (b := b) (ne_of_gt ha0)
    (ne_of_gt hb0) (ne_of_gt ha2) (ne_of_gt hb2)
  have hnum : (0:ℝ) ≤ (b - a) * (a ^ 2 * b ^ 2 + a ^ 2 + 2 * a * b + b ^ 2 - 1) := by
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg (a + b), mul_pos ha0 hb0]
  have hden : (0:ℝ) < a * b * (1 - a ^ 2) * (1 - b ^ 2) := by positivity
  have hnn := div_nonneg hnum hden.le
  linarith [hdiff, hnn]

/-- 帽子の W_uv: Ω = r = cs²、W = sn、1 − sn² = cs² なら
    ΩW(1−W²)/(2r²) = sn/2（θ = u/√2 で sinθ/2、
    u 積分で W_v(u,0) = (√2/2)(1−cosθ)）。 -/
theorem cap_wuv_eq {sn cs : ℝ} (hcs : cs ≠ 0)
    (hsc : (1:ℝ) - sn ^ 2 = cs ^ 2) :
    cs ^ 2 * sn * (1 - sn ^ 2) / (2 * (cs ^ 2) ^ 2) = sn / 2 := by
  rw [hsc]
  field_simp
  ring

/-- 3帯の数値核: 提案 bound での帯和は 331/1000 以下（有理数厳密）。 -/
theorem band_sum_le :
    (1 + ((623:ℝ) / 1000) ^ 2) / (623 / 1000 * (1 - ((623:ℝ) / 1000) ^ 2))
        * (37 / 1000)
      + (1 + ((652:ℝ) / 1000) ^ 2) / (652 / 1000 * (1 - ((652:ℝ) / 1000) ^ 2))
        * (293 / 10000)
      + (1 + ((673:ℝ) / 1000) ^ 2) / (673 / 1000 * (1 - ((673:ℝ) / 1000) ^ 2))
        * (213 / 10000)
      ≤ 331 / 1000 := by
  norm_num

/-- 帯ごとの積分 bound から log F_W ≤ 331/1000 への組立て。 -/
theorem log_fw_le_of_bands {p1 p2 p3 : ℝ}
    (h1 : p1 ≤ (1 + ((623:ℝ) / 1000) ^ 2)
      / (623 / 1000 * (1 - ((623:ℝ) / 1000) ^ 2)) * (37 / 1000))
    (h2 : p2 ≤ (1 + ((652:ℝ) / 1000) ^ 2)
      / (652 / 1000 * (1 - ((652:ℝ) / 1000) ^ 2)) * (293 / 10000))
    (h3 : p3 ≤ (1 + ((673:ℝ) / 1000) ^ 2)
      / (673 / 1000 * (1 - ((673:ℝ) / 1000) ^ 2)) * (213 / 10000)) :
    p1 + p2 + p3 ≤ 331 / 1000 := by
  have h := band_sum_le
  linarith

/-- e^{331/1000} < 7/5（Real.exp_bound'、n = 4、有理数厳密）。 -/
theorem exp_331_lt : Real.exp (331 / 1000) < 7 / 5 := by
  have h := Real.exp_bound' (x := 331 / 1000) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [h]

/-- log F ≤ 331/1000 なら F < 7/5（F > 0）。 -/
theorem fw_lt_of_log {F : ℝ} (hF : 0 < F)
    (hlog : Real.log F ≤ 331 / 1000) : F < 7 / 5 := by
  have h1 : F ≤ Real.exp (331 / 1000) := by
    rw [← Real.exp_log hF]
    exact Real.exp_le_exp.mpr hlog
  exact lt_of_le_of_lt h1 exp_331_lt

end CFT.R2PhiAuxAFwBand
