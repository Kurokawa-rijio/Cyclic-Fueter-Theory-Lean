import CFT.Junction.E2DtildeDeriv

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第19段 (E2-2c-19) (2026-11-24 日中): Du D̃ の分子の D̃-二次式と、
  Du D̃ < 0 への帰着。

  命題帳 E2: c-17 で Du D̃ の分子 N_u (分母 2r³s > 0) の明示式が閉じ、
  c-18 で Du D̃ < 0 なら内部で D̃ < 0 という一段の単調性の橋が閉じた。
  残るは Du D̃ < 0 の解析的な証明 (分子の鋭い評価) である。
  この段はその評価の代数的な核心を閉じる: 分子を D̃ についての二次式に
  書き換え、Du D̃ < 0 を二つの純粋な一階微分の評価に帰着させる。

  記号 (s := √Ω、a := Du r、b := Dv r、p := Du Ω、q := Du W、w := W):
    N_u = -s³(w²-1)² + r²s³ + √2·w·r³·p + 2r³·a·p/s + 2r²·s·a·b
          - 4r²·s·q² + 2√2·q·r³·s²   (c-17 の分子形、su = p/(2s) を代入)
    D := D̃ = √2·s·w - (b - a)
    A := r²s² (> 0)、C1 := 2r³p + 2√2·r²s³w、
    E := r³(a+b)p + (r²s²(a+b)²)/2 - 4r²s²q² + 2√2·q·r³s³
         + s⁴(1-w²)(r²-(1-w²))   (= s·D0、D0 は D̃ = 0 での分子の定数項)
  主恒等式 (`e2_num_u_quad`、sympy で照合):
    2·s·N_u = -A·D² + C1·D + 2·E
  これは D についての (下向きの) 二次式で、最大値は 2E + C1²/(4A)
  (頂点 D = C1/(2A))。したがって
    E < 0 かつ C1² < 8·A·|E|  (判別式条件)
  ならば D の符号によらず 2·s·N_u < 0、すなわち Du D̃ < 0
  (`e2_num_u_neg_of_estimates`、`e2_dtilde_Du_neg_of_estimates`)。
  仮定は D̃ を含まない純粋な一階微分の評価だけである
  (ブートストラップの循環はない)。

  E の分解 (`e2_num_E_decomp`):
    E = r²(a+b)(r·p + s²(a+b)/2)          [Rd-piece、符号は正]
        + 2r²s²q(√2·r·s - 2q)             [q-pair]
        + s⁴(1-w²)(r²-(1-w²))             [最後の項]
  `e2_num_E_pieces`: a+b < 0、p < 0 なら Rd-piece ≥ 0;
  √2·r·s ≤ 2q なら q-pair ≤ 0; w² ≤ 1 かつ r² ≤ 1-w² なら最後の項 ≤ 0。
  したがって E < 0 を示すには |q-pair| + |最後の項| > Rd-piece という
  一つの定量的な比較だけが残る。

  数値による照合 (numerics/e2_dtilde_numerator.py・
  e2_dtilde_numerator2.py・e2_dtilde_numerator3.py、WedgeEvolution.py の
  発展、N = 200/400、u, v ∈ [0, 1]):
  - 二次式の再構成は直接の分子と 2×10⁻¹⁵ 精度で一致。
  - c1 = C1/s < 0 は全点で成立 (100%)。z := √2·q/s ≥ r も全点で成立
    (z - r ≥ 0、角で等号)。r² + w² ≤ 1 も全点で成立 (角で等号)。
    この三つは定量的な補題として残る (微分した系からの導出が要る)。
  - E < 0 は 99.97% の点で成立。判別式条件 C1² < 8A|E| は 99.95% の
    点で成立。破れるのは (u ≳ 0.98, v ≲ 0.035) の角の近くの薄い領域
    だけで、そこでは E ≈ 0、C1 ≈ 0 で破れの大きさは 10⁻⁴ レベル
    (N = 200 で比の最大 45、N = 400 で 70 と、解像度を上げると増える)。
    これは Duv D̃ の符号変化が起きたのと同じ角であり、本物か数値解法の
    人工物かは未確定 (c-18 と同じ未確定事項として記録する)。
    条件付き定理そのものはこの角の問題とは無関係に正しい。
  - なお D1 (q だけの平方完成) では残り R1 が常に正 (最小 +0.17) で、
    符号補題だけの項別・対別の分解では符号は決まらないことも確認した。
    D̃-二次式への帰着が、代数的な道筋としては実質的に最良の形である。

  正直な記録 — この段では閉じていない: E < 0 と判別式条件の証明
  (微分した系・最大値原理からの導出)、および角 (u ≈ 1, v ≈ 0) の
  近くでの評価の真偽。E2 は「着手」のまま。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open scoped Topology

namespace CFT.E2

/-- Du D̃ の分子 (c-17 の分子形。su = Du Ω/(2√Ω) を変数として取る)。 -/
noncomputable def e2NumU (r s w a b q su : ℝ) : ℝ :=
  -s^3*(w^2-1)^2 + r^2*s^3 + 2*Real.sqrt 2*w*r^3*s*su
    - 4*q^2*r^2*s + 2*Real.sqrt 2*q*r^3*s^2 + 4*r^3*a*su + 2*r^2*a*b*s

/-- D̃-二次式の一次の係数の cleared 形 (C1 = s·c1)。 -/
noncomputable def e2NumC1 (r s w p : ℝ) : ℝ :=
  2*r^3*p + 2*Real.sqrt 2*r^2*s^3*w

/-- D̃-二次式の定数項の cleared 形 (E = s·D0)。 -/
noncomputable def e2NumE (r s w a b p q : ℝ) : ℝ :=
  r^3*(a+b)*p + (r^2*s^2*(a+b)^2)/2 - 4*r^2*s^2*q^2
    + 2*Real.sqrt 2*q*r^3*s^3 + s^4*(1-w^2)*(r^2-(1-w^2))

/-- Du D̃ の分子形 (c-17 の明示式の分子への帰着)。 -/
theorem e2_dtilde_Du_num {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hCon : CFT.Wedge.WedgeConstraints F)
    (hOm : HasDerivAt (fun u' => F.Om u' v) (CFT.Wedge.Du F.Om u v) u)
    (hW : HasDerivAt (fun u' => F.W u' v) (CFT.Wedge.Du F.W u v) u)
    (hDv : HasDerivAt (fun u' => CFT.Wedge.Dv F.r u' v) (CFT.Wedge.Duv F.r u v) u)
    (hDu : HasDerivAt (fun u' => CFT.Wedge.Du F.r u' v) (CFT.Wedge.Duu F.r u v) u)
    (hOmpos : 0 < F.Om u v) (hr : F.r u v ≠ 0) :
    deriv (fun u' => e2Dtilde F.Om F.W F.r u' v) u
      = e2NumU (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
          (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v) (CFT.Wedge.Du F.W u v)
          (CFT.Wedge.Du F.Om u v / (2 * Real.sqrt (F.Om u v)))
        / (2 * (F.r u v)^3 * Real.sqrt (F.Om u v)) := by
  rw [e2_dtilde_Du_eq u v hEv hCon hOm hW hDv hDu hOmpos]
  have hs : Real.sqrt (F.Om u v) ≠ 0 := (Real.sqrt_pos.mpr hOmpos).ne'
  have hOm2 : (Real.sqrt (F.Om u v))^2 = F.Om u v :=
    Real.sq_sqrt (le_of_lt hOmpos)
  set s := Real.sqrt (F.Om u v) with hs_def
  rw [← hOm2]
  simp only [CFT.Wedge.rhsR, e2NumU]
  field_simp
  ring

/-- 分子の cleared 形 (su = p/(2s) の分母を払ったもの)。 -/
theorem e2_num_u_clear (r s w a b p q : ℝ) (hs : s ≠ 0) :
    s * e2NumU r s w a b q (p / (2 * s))
      = -s^4*(w^2-1)^2 + r^2*s^4 + Real.sqrt 2*w*r^3*s*p
        - 4*q^2*r^2*s^2 + 2*Real.sqrt 2*q*r^3*s^3 + 2*r^3*a*p
        + 2*r^2*a*b*s^2 := by
  simp only [e2NumU]
  field_simp
  ring

/-- 分子の D̃-二次式 (主恒等式)。 -/
theorem e2_num_u_quad (r s w a b p q : ℝ) (hs : s ≠ 0) :
    2 * s * e2NumU r s w a b q (p / (2 * s))
      = -(r^2*s^2)*(Real.sqrt 2*s*w - (b-a))^2
        + e2NumC1 r s w p * (Real.sqrt 2*s*w - (b-a))
        + 2 * e2NumE r s w a b p q := by
  have ht : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hclear := e2_num_u_clear r s w a b p q hs
  calc 2 * s * e2NumU r s w a b q (p / (2 * s))
      = 2 * (s * e2NumU r s w a b q (p / (2 * s))) := by ring
    _ = 2 * (-s^4*(w^2-1)^2 + r^2*s^4 + Real.sqrt 2*w*r^3*s*p
        - 4*q^2*r^2*s^2 + 2*Real.sqrt 2*q*r^3*s^3 + 2*r^3*a*p
        + 2*r^2*a*b*s^2) := by rw [hclear]
    _ = -(r^2*s^2)*(Real.sqrt 2*s*w - (b-a))^2
        + e2NumC1 r s w p * (Real.sqrt 2*s*w - (b-a))
        + 2 * e2NumE r s w a b p q := by
      simp only [e2NumC1, e2NumE]
      linear_combination (-r^2*s^4*w^2) * ht

/-- 分子の符号: E < 0 と判別式条件から N_u < 0 (D̃ の符号によらない)。 -/
theorem e2_num_u_neg_of_estimates (r s w a b p q : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hE : e2NumE r s w a b p q < 0)
    (hdisc : (e2NumC1 r s w p)^2 < 8*(r^2*s^2)*|e2NumE r s w a b p q|) :
    e2NumU r s w a b q (p / (2 * s)) < 0 := by
  have hA : (0:ℝ) < r^2*s^2 := by positivity
  have hB := e2_num_u_quad r s w a b p q (ne_of_gt hs)
  have hEabs : |e2NumE r s w a b p q| = -e2NumE r s w a b p q := abs_of_neg hE
  have hC : (e2NumC1 r s w p)^2/(4*(r^2*s^2)) < -2*e2NumE r s w a b p q := by
    have hC2 : (e2NumC1 r s w p)^2
        < (-2*e2NumE r s w a b p q)*(4*(r^2*s^2)) := by
      have h3 : (-2*e2NumE r s w a b p q)*(4*(r^2*s^2))
          = 8*(r^2*s^2)*|e2NumE r s w a b p q| := by
        rw [hEabs]; ring
      rw [h3]; exact hdisc
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 4*(r^2*s^2))).mpr hC2
  have hsq : -(r^2*s^2)*(Real.sqrt 2*s*w - (b-a))^2
        + e2NumC1 r s w p*(Real.sqrt 2*s*w - (b-a)) + 2*e2NumE r s w a b p q
      = -(r^2*s^2)*(Real.sqrt 2*s*w - (b-a) - e2NumC1 r s w p/(2*(r^2*s^2)))^2
        + (2*e2NumE r s w a b p q + (e2NumC1 r s w p)^2/(4*(r^2*s^2))) := by
    have hA' : r^2*s^2 ≠ 0 := ne_of_gt hA
    field_simp
    ring
  have hkey : -(r^2*s^2)*(Real.sqrt 2*s*w - (b-a))^2
        + e2NumC1 r s w p*(Real.sqrt 2*s*w - (b-a)) + 2*e2NumE r s w a b p q < 0 := by
    rw [hsq]
    have hnn : (0:ℝ)
        ≤ (r^2*s^2)*(Real.sqrt 2*s*w - (b-a)
          - e2NumC1 r s w p/(2*(r^2*s^2)))^2 := by positivity
    linarith [hC, hnn]
  have h2sN : 2*s*e2NumU r s w a b q (p/(2*s)) < 0 := by
    rw [hB]; exact hkey
  have h2s : (0:ℝ) < 2*s := by linarith
  rcases lt_or_ge (e2NumU r s w a b q (p/(2*s))) 0 with h | h
  · exact h
  · exfalso
    have hnn : (0:ℝ) ≤ 2*s*e2NumU r s w a b q (p/(2*s)) :=
      mul_nonneg (le_of_lt h2s) h
    exact absurd hnn (not_le_of_gt h2sN)

/-- Du D̃ < 0: 二つの一階微分の評価 (E < 0 と判別式条件) からの帰着。 -/
theorem e2_dtilde_Du_neg_of_estimates {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hCon : CFT.Wedge.WedgeConstraints F)
    (hOm : HasDerivAt (fun u' => F.Om u' v) (CFT.Wedge.Du F.Om u v) u)
    (hW : HasDerivAt (fun u' => F.W u' v) (CFT.Wedge.Du F.W u v) u)
    (hDv : HasDerivAt (fun u' => CFT.Wedge.Dv F.r u' v) (CFT.Wedge.Duv F.r u v) u)
    (hDu : HasDerivAt (fun u' => CFT.Wedge.Du F.r u' v) (CFT.Wedge.Duu F.r u v) u)
    (hOmpos : 0 < F.Om u v) (hr : 0 < F.r u v)
    (hE : e2NumE (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
        (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v)
        (CFT.Wedge.Du F.Om u v) (CFT.Wedge.Du F.W u v) < 0)
    (hdisc : (e2NumC1 (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
        (CFT.Wedge.Du F.Om u v))^2
      < 8*((F.r u v)^2*(Real.sqrt (F.Om u v))^2)
        * |e2NumE (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
            (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v)
            (CFT.Wedge.Du F.Om u v) (CFT.Wedge.Du F.W u v)|) :
    deriv (fun u' => e2Dtilde F.Om F.W F.r u' v) u < 0 := by
  have hs : (0:ℝ) < Real.sqrt (F.Om u v) := Real.sqrt_pos.mpr hOmpos
  have hN : e2NumU (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
      (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v) (CFT.Wedge.Du F.W u v)
      (CFT.Wedge.Du F.Om u v / (2 * Real.sqrt (F.Om u v))) < 0 :=
    e2_num_u_neg_of_estimates (F.r u v) (Real.sqrt (F.Om u v)) (F.W u v)
      (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v)
      (CFT.Wedge.Du F.Om u v) (CFT.Wedge.Du F.W u v) hr hs hE hdisc
  rw [e2_dtilde_Du_num u v hEv hCon hOm hW hDv hDu hOmpos (ne_of_gt hr)]
  exact div_neg_of_neg_of_pos hN (by positivity)

/-- E の三つの piece への分解。 -/
theorem e2_num_E_decomp (r s w a b p q : ℝ) :
    e2NumE r s w a b p q
      = r^2*(a+b)*(r*p + s^2*(a+b)/2)
        + 2*r^2*s^2*q*(Real.sqrt 2*r*s - 2*q)
        + s^4*(1-w^2)*(r^2-(1-w^2)) := by
  simp only [e2NumE]
  ring

/-- E の各 piece の符号 (定量的な仮定のもとで)。 -/
theorem e2_num_E_pieces (r s w a b p q : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hsum : a + b < 0) (hp : p < 0)
    (hz : Real.sqrt 2 * r * s ≤ 2 * q)
    (hw : w^2 ≤ 1) (hrw : r^2 ≤ 1 - w^2) :
    0 ≤ r^2*(a+b)*(r*p + s^2*(a+b)/2)
    ∧ 2*r^2*s^2*q*(Real.sqrt 2*r*s - 2*q) ≤ 0
    ∧ s^4*(1-w^2)*(r^2-(1-w^2)) ≤ 0 := by
  have hq : 0 < q := by
    have hpos : (0:ℝ) < Real.sqrt 2 * r * s := by positivity
    linarith [hz, hpos]
  have hbr : r*p + s^2*(a+b)/2 < 0 := by
    have h1 : r*p < 0 := mul_neg_of_pos_of_neg hr hp
    have h2 : s^2*(a+b)/2 < 0 := by
      have h2' : s^2*(a+b) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hsum
      linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hsum))
      (le_of_lt hbr)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hz])
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (by linarith [hw])) (by linarith [hrw])

end CFT.E2
