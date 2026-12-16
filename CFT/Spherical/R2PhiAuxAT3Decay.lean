import CFT.Spherical.R2PhiAuxAFrTransport

/-
  PHI-0.94-d2b1b1b5b1a2a1a3:
  3因子のうち F_Wu = W_u/W_u0 ≤ 4/3 を、T3 := (log W_u)_v
  = ΩW(1-W²)/(2r²W_u) の v 減衰へ帰着する。

  厳密式（sympy 差0）:
    (log T3)_v = Ω_v/Ω − 2r_v/r + W_v(1−3W²)/(W(1−W²)) − T3。
  帽子では T3(u,0) = tan(u/√2)/√2（θ = u/√2、Ω = r = cos²θ、
  W = sinθ、W_u = cosθ/√2）で、u ≤ 0.885 なら T3(u,0) ≤ 103/200
  （50桁: tan(0.885/√2)/√2 = 0.5110158839…、余裕 0.00398）。

  帯 u ∈ [0.87, 0.885] 全体では (log T3)_v の診断最大は −1.372845
  だが、項別最大の和は −1.095645 で −5/4 に届かない（否定的結果:
  項の最大が異なる v で起きる）。v を3帯 [0, 0.3]・[0.3, 0.6]・
  [0.6, 0.885] に分けると項別 bound の和が各帯で −5/4 以下になる
  （診断最大との余裕は各項 0.002〜0.015）。帯ごとの12個のプロファイル
  bound の区間認定が残る本体（新葉 a1a3a、OPEN・重い）。

  (log T3)_v ≤ −5/4 と T3(u,0) ≤ 103/200 が立てば
    log F_Wu = ∫₀^v T3 dt ≤ (103/200)/(5/4)·(1 − e^{−5v/4})
             ≤ (103/250)·(67/100) = 6901/25000 = 0.27604
             < 7/25 = 0.28 ≤ log(4/3)
  （v ≤ 0.885 で e^{−5v/4} ≥ e^{−1.10625} = 0.33079… > 33/100、
  e^{7/25} = 1.32312… < 4/3、いずれも50桁）で F_Wu < 4/3。
  帽子の tan bound（a1a3b）と減衰→積分の解析的組立て（a1a3c）は
  OPEN のまま。本モジュールは恒等式・帯の算術・組立ての定数のみ。
  検証 検証記録 全 PASS。
-/

namespace CFT.R2PhiAuxAT3Decay

/-- (log T3)_v の厳密式の代数核:
    Ω_v/Ω + W_v/W − 2WW_v/(1−W²) − 2r_v/r − W_uv/W_u
    （W_uv = ΩW(1−W²)/(2r²)）は
    Ω_v/Ω − 2r_v/r + W_v(1−3W²)/(W(1−W²)) − T3 に等しい。 -/
theorem log_t3_v_formula {Om r W Wu Ov rv Wv : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0) (hW : W ≠ 0) (hWu : Wu ≠ 0)
    (hs : (1:ℝ) - W ^ 2 ≠ 0) :
    Ov / Om + Wv / W - 2 * W * Wv / (1 - W ^ 2) - 2 * rv / r
        - (Om * W * (1 - W ^ 2) / (2 * r ^ 2)) / Wu
      = Ov / Om - 2 * rv / r + Wv * (1 - 3 * W ^ 2) / (W * (1 - W ^ 2))
        - Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu) := by
  field_simp
  ring

/-- 帽子の T3: Ω = r = cs²、W = sn、1 − sn² = cs²、W_u = cs/a なら
    T3 = a·sn/(2cs)（a = √2 で tanθ/√2）。 -/
theorem t3_cap_eq {a sn cs : ℝ} (ha : a ≠ 0) (hcs : cs ≠ 0)
    (hsc : (1:ℝ) - sn ^ 2 = cs ^ 2) :
    cs ^ 2 * sn * (1 - sn ^ 2) / (2 * (cs ^ 2) ^ 2 * (cs / a))
      = a * sn / (2 * cs) := by
  rw [hsc]
  field_simp
  ring

/-- 帯1（v ∈ [0, 0.3]）: 項別 bound から (log T3)_v ≤ −5/4。 -/
theorem band1_decay {x y z t : ℝ}
    (hx : x ≤ -99 / 100) (hy : y ≤ 1 / 25) (hz : z ≤ 1 / 1000)
    (ht : 8 / 25 ≤ t) :
    x + y + z - t ≤ -5 / 4 := by
  linarith

/-- 帯2（v ∈ [0.3, 0.6]）: 項別 bound から (log T3)_v ≤ −5/4。 -/
theorem band2_decay {x y z t : ℝ}
    (hx : x ≤ -107 / 100) (hy : y ≤ 1 / 20) (hz : z ≤ -3 / 100)
    (ht : 21 / 100 ≤ t) :
    x + y + z - t ≤ -5 / 4 := by
  linarith

/-- 帯3（v ∈ [0.6, 0.885]）: 項別 bound から (log T3)_v ≤ −5/4。 -/
theorem band3_decay {x y z t : ℝ}
    (hx : x ≤ -57 / 50) (hy : y ≤ 1 / 20) (hz : z ≤ -1 / 25)
    (ht : 7 / 50 ≤ t) :
    x + y + z - t ≤ -5 / 4 := by
  linarith

/-- 積分 bound の定数: (103/200)/(5/4)·(67/100) = 6901/25000 < 7/25。 -/
theorem integral_const_lt : (103:ℝ) / 200 / (5 / 4) * (67 / 100)
      = 6901 / 25000 ∧ (6901:ℝ) / 25000 < 7 / 25 := by
  constructor <;> norm_num

/-- 組立て: log F_Wu ≤ 6901/25000 かつ 7/25 ≤ log(4/3) なら
    log F_Wu < log(4/3)（後者は e^{7/25} < 4/3 の50桁確認による入力）。 -/
theorem log_fwu_lt_of_integral {I L : ℝ}
    (hI : I ≤ 6901 / 25000) (hL : 7 / 25 ≤ L) : I < L := by
  have h : (6901:ℝ) / 25000 < 7 / 25 := by norm_num
  linarith

end CFT.R2PhiAuxAT3Decay
