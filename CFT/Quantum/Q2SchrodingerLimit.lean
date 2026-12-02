/-
  Q2: シュレディンガー方程式 — ディラック → パウリの先、スピンのない非相対論極限
  (命題帳 Q の節、Q2。種類: 代数、難しさ: 易)

  意味: ディラック方程式に Foldy–Wouthuysen (FW) 変換を施し、非相対論極限
  (c → ∞、あるいは 1/m 展開) でパウリ方程式を経て、スピンに依存しない部分が
  シュレディンガー方程式 iħ ∂_t ψ = −(ħ²/2m)Δψ + Vψ になることを示す。

  足場の棚卸し (既にあるもの、本ファイルはこれを受ける):
  * `CFT.AlphaV.fw_exact` (FoldyWouthuysenExact.lean): 自由ディラック
    ハミルトニアン H = mβ + α·p の厳密な FW 対角化。E² = m² + |p|² のもとで
    U H V = 2E²(E+m) β、U V = 2E(E+m)、すなわち規格化した Û はユニタリで
    Û H Û† = βE。ここで E = √(p² + m²) (c = 1 単位)。
  * `CFT.FWOrder.fw_order2` (FoldyWouthuysenExpansion.lean): c = 1/(2m) での
    FW 展開の次数分類。偶の部分は 1/m² までで
      β(m + O²/(2m)) + E − [O, [O, E]]/(8m²)、
    奇の部分は β[O, E]/(2m) − O³/(3m²)、残りは c³ = 1/(8m³) の次数。
  * `CFT.FWOrder.pauli_minimal`: (σ·π)² = π² − eσ·B (g = 2 の磁気モーメント)。
    `double_comm` / `so_form` / `darwin_form`: 二重交換子のスピン軌道・
    ダーウィンへの分解の代数形。
  * `CFT.FixFW.second_fw` (FoldyWouthuysenSecond.lean): 2 回目の変換でも
    偶の部分は c³ 以上の次数でしか変わらない (1/m² までの偶部分は確定)。
    `double_comm_pi`: [π_k, [π_k, φ]] f = −(∂_k∂_kφ) f (ダーウィン項の読み)。

  本ファイルで新たに示すこと (Q2 の残り):
  1. 自由粒子のエネルギー E = √(p²c² + m²c⁴) の展開
     E = mc² + p²/(2m) − p⁴/(8m³c²) + p⁶/(16m⁵c⁴) − …
     の係数と、打ち切り多項式に対する「厳密な」剰余表示
     (√(1+x) − P₂(x) = x³(8−x) / (64(√(1+x) + P₂(x)))) と次数評価
     |√(1+x) − P₂(x)| ≤ x³/8 (0 ≤ x ≤ 1)。浮動小数点ではなく
     多項式恒等式 (1+x) − P₂(x)² = x³(8−x)/64 からの帰結。
     係数は sympy で照合済み (series √(1+x) = 1 + x/2 − x²/8 + x³/16 − 5x⁴/128 + …)。
  2. 静止エネルギー mc² の分離: 展開の第 0 項が mc² で、残りから mc² を引くと
     シュレディンガー部分 p²/(2m) + V が残ること。位相因子の除去については、
     exp の逆因子対と、方程式 iħψ' = Eψ が位相回転で iħΨ' = (mc² + E)Ψ に移る
     代数的な中核を形式化する (指数関数の微分そのものは未形式化、レポート参照)。
  3. スピンに依存する項の次数の同定: パウリ項は (σ·π)² のスピン部分に
     係数 1/(2m) が掛かったもの (次数 1/m)、ダーウィン・スピン軌道項は
     二重交換子に係数 1/(8m²) (次数 1/m²)、相対論的補正 −p⁴/(8m³c²) は
     運動エネルギー × (p/(mc))²/4 で、c → ∞ で 0 に行くこと (Tendsto)。
  4. スピンなし部分の運動量表示: p = ħk と置くと p²/(2m) = ħ²k²/(2m)、
     すなわち演算子 −(ħ²/2m)Δ のシンボルになること。

  未形式化 (正直な残り): 作用素としての極限操作 (強収束・レゾルベント収束)、
  時間依存ポテンシャル、波束の時間発展の収束。これらは解析の仕事で、
  本ファイルの範囲 (代数) の外。状態はレポート Q2.md に記録。
-/
import CFT.Quantum.FoldyWouthuysenExact
import CFT.Quantum.FoldyWouthuysenSecond

open Filter Topology
open CFT.FWOrder

namespace CFT.Q2

/-! ### 1. √(1+x) の打ち切り多項式と厳密な剰余 -/

/-- 2 次までの打ち切り: 1 + x/2 − x²/8 (係数は sympy で照合) -/
noncomputable def fwPoly2 (x : ℝ) : ℝ := 1 + x / 2 - x ^ 2 / 8

/-- 3 次までの打ち切り: P₂ + x³/16 -/
noncomputable def fwPoly3 (x : ℝ) : ℝ := fwPoly2 x + x ^ 3 / 16

/-- 多項式恒等式: (1+x) − P₂(x)² = x³(8−x)/64 (sympy: factor で確認) -/
theorem sq_sub_fwPoly2 (x : ℝ) : (1 + x) - (fwPoly2 x) ^ 2 = x ^ 3 * (8 - x) / 64 := by
  simp only [fwPoly2]
  ring

/-- 多項式恒等式: (1+x) − P₃(x)² = x⁴(−x²+4x−20)/256 (sympy: factor で確認) -/
theorem sq_sub_fwPoly3 (x : ℝ) :
    (1 + x) - (fwPoly3 x) ^ 2 = x ^ 4 * (-x ^ 2 + 4 * x - 20) / 256 := by
  simp only [fwPoly3, fwPoly2]
  ring

/-- 剰余の厳密表示: √(1+x) − P₂(x) = (x³(8−x)/64) / (√(1+x) + P₂(x))。
有理化 (a−b = (a²−b²)/(a+b)) と多項式恒等式から。 -/
theorem sqrt_sub_fwPoly2 {x : ℝ} (hx0 : 0 ≤ x)
    (hd : Real.sqrt (1 + x) + fwPoly2 x ≠ 0) :
    Real.sqrt (1 + x) - fwPoly2 x
      = (x ^ 3 * (8 - x) / 64) / (Real.sqrt (1 + x) + fwPoly2 x) := by
  have hs : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have key : (Real.sqrt (1 + x) - fwPoly2 x) * (Real.sqrt (1 + x) + fwPoly2 x)
      = x ^ 3 * (8 - x) / 64 := by
    calc (Real.sqrt (1 + x) - fwPoly2 x) * (Real.sqrt (1 + x) + fwPoly2 x)
        = (Real.sqrt (1 + x)) ^ 2 - (fwPoly2 x) ^ 2 := by ring
      _ = (1 + x) - (fwPoly2 x) ^ 2 := by rw [hs]
      _ = x ^ 3 * (8 - x) / 64 := sq_sub_fwPoly2 x
  rw [eq_div_iff hd]
  exact key

/-- 剰余の厳密表示 (3 次打ち切り版) -/
theorem sqrt_sub_fwPoly3 {x : ℝ} (hx0 : 0 ≤ x)
    (hd : Real.sqrt (1 + x) + fwPoly3 x ≠ 0) :
    Real.sqrt (1 + x) - fwPoly3 x
      = (x ^ 4 * (-x ^ 2 + 4 * x - 20) / 256) / (Real.sqrt (1 + x) + fwPoly3 x) := by
  have hs : (Real.sqrt (1 + x)) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have key : (Real.sqrt (1 + x) - fwPoly3 x) * (Real.sqrt (1 + x) + fwPoly3 x)
      = x ^ 4 * (-x ^ 2 + 4 * x - 20) / 256 := by
    calc (Real.sqrt (1 + x) - fwPoly3 x) * (Real.sqrt (1 + x) + fwPoly3 x)
        = (Real.sqrt (1 + x)) ^ 2 - (fwPoly3 x) ^ 2 := by ring
      _ = (1 + x) - (fwPoly3 x) ^ 2 := by rw [hs]
      _ = x ^ 4 * (-x ^ 2 + 4 * x - 20) / 256 := sq_sub_fwPoly3 x
  rw [eq_div_iff hd]
  exact key

/-- 0 ≤ x ≤ 1 では P₂(x) ≥ 1 (剰余の分母の評価に使う) -/
theorem fwPoly2_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 ≤ fwPoly2 x := by
  have h : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  simp only [fwPoly2]
  nlinarith [h]

/-- 剰余の次数評価: 0 ≤ x ≤ 1 で |√(1+x) − P₂(x)| ≤ x³/8。
x = (p/(mc))² と置けば、相対論的補正の次が (p/(mc))⁶ の次数であることに対応。 -/
theorem sqrt_fwPoly2_remainder_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.sqrt (1 + x) - fwPoly2 x| ≤ x ^ 3 / 8 := by
  have hP := fwPoly2_ge_one hx0 hx1
  have hs : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
  have hd1 : (1 : ℝ) ≤ Real.sqrt (1 + x) + fwPoly2 x := by linarith
  have hd : Real.sqrt (1 + x) + fwPoly2 x ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (1 + x) + fwPoly2 x := by linarith
    exact ne_of_gt hpos
  rw [sqrt_sub_fwPoly2 hx0 hd]
  have hn0 : 0 ≤ x ^ 3 * (8 - x) / 64 :=
    div_nonneg (mul_nonneg (pow_nonneg hx0 3) (by linarith)) (by norm_num)
  have hnle : x ^ 3 * (8 - x) / 64 ≤ x ^ 3 / 8 := by nlinarith [sq_nonneg (x ^ 2)]
  rw [abs_div, abs_of_nonneg hn0,
    abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 + x) + fwPoly2 x)]
  exact le_trans (div_le_self hn0 hd1) hnle

/-! ### 2. 相対論的エネルギーとその展開 -/

/-- 自由粒子の相対論的エネルギー E = √(p²c² + m²c⁴) (p = |p|) -/
noncomputable def relEnergy (m c p : ℝ) : ℝ := Real.sqrt (p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4)

/-- E² = p²c² + m²c⁴ -/
theorem relEnergy_sq (m c p : ℝ) :
    (relEnergy m c p) ^ 2 = p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 := by
  rw [relEnergy, Real.sq_sqrt]
  positivity

/-- E ≥ 0 -/
theorem relEnergy_nonneg (m c p : ℝ) : 0 ≤ relEnergy m c p :=
  Real.sqrt_nonneg _

/-- 静止エネルギー: p = 0 で E = mc² -/
theorem relEnergy_zero (m c : ℝ) (hm : 0 < m) (hc : 0 < c) :
    relEnergy m c 0 = m * c ^ 2 := by
  rw [relEnergy, show (0 : ℝ) ^ 2 * c ^ 2 + m ^ 2 * c ^ 4 = (m * c ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- E = mc²·√(1 + (p/(mc))²): 静止エネルギーの分離 -/
theorem relEnergy_factor (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    relEnergy m c p = (m * c ^ 2) * Real.sqrt (1 + p ^ 2 / (m ^ 2 * c ^ 2)) := by
  have hmc : (0 : ℝ) ≤ m * c ^ 2 := by positivity
  have harg : p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4
      = (m * c ^ 2) ^ 2 * (1 + p ^ 2 / (m ^ 2 * c ^ 2)) := by
    field_simp
    ring
  rw [relEnergy, harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc]

/-- 展開 (2 次打ち切り): mc²·P₂(p²/(m²c²)) = mc² + p²/(2m) − p⁴/(8m³c²)。
係数は sympy で照合済み。 -/
theorem expansion_trunc2 (m c : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (p : ℝ) :
    (m * c ^ 2) * fwPoly2 (p ^ 2 / (m ^ 2 * c ^ 2))
      = m * c ^ 2 + p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2) := by
  simp only [fwPoly2]
  field_simp
  ring

/-- 展開 (3 次打ち切り): 次の項は + p⁶/(16m⁵c⁴) -/
theorem expansion_trunc3 (m c : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (p : ℝ) :
    (m * c ^ 2) * fwPoly3 (p ^ 2 / (m ^ 2 * c ^ 2))
      = m * c ^ 2 + p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3 * c ^ 2)
        + p ^ 6 / (16 * m ^ 5 * c ^ 4) := by
  simp only [fwPoly3, fwPoly2]
  field_simp
  ring

/-! ### 3. シュレディンガー部分の同定 -/

/-- スピンなしシュレディンガー演算子のシンボル: p²/(2m) + V -/
noncomputable def schrodingerSymbol (m p V : ℝ) : ℝ := p ^ 2 / (2 * m) + V

/-- 展開 = 静止エネルギー + シュレディンガー部分 + 相対論的補正:
mc²·P₂(x) + V = mc² + (p²/(2m) + V) + (−p⁴/(8m³c²)) -/
theorem trunc2_decomp_schrodinger (m c : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (p V : ℝ) :
    (m * c ^ 2) * fwPoly2 (p ^ 2 / (m ^ 2 * c ^ 2)) + V
      = m * c ^ 2 + schrodingerSymbol m p V + (-(p ^ 4 / (8 * m ^ 3 * c ^ 2))) := by
  rw [expansion_trunc2 m c hm hc p]
  simp only [schrodingerSymbol]
  ring

/-- 静止エネルギーの分離: (mc² + H_Sch) − mc² = H_Sch -/
theorem rest_separation (m c p V : ℝ) :
    (m * c ^ 2 + schrodingerSymbol m p V) - m * c ^ 2 = schrodingerSymbol m p V := by
  ring

/-- 運動量表示: p = ħk と置くと p²/(2m) = ħ²k²/(2m)。
すなわち −(ħ²/2m)Δ のシンボル (Δ は e^{ikx} に −k² を掛ける)。 -/
theorem laplacian_symbol (m hb k : ℝ) :
    schrodingerSymbol m (hb * k) 0 = hb ^ 2 * k ^ 2 / (2 * m) := by
  simp only [schrodingerSymbol]
  ring

/-- 相対論的補正の因数分解: p⁴/(8m³c²) = (p²/(2m)) · (p/(mc))²/4。
運動エネルギーに比べて (p/(mc))² の次数で小さい。 -/
theorem correction_factor (m c : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (p : ℝ) :
    p ^ 4 / (8 * m ^ 3 * c ^ 2) = (p ^ 2 / (2 * m)) * (p ^ 2 / (4 * m ^ 2 * c ^ 2)) := by
  field_simp
  ring

/-- 非相対論極限: 固定した p, m に対して相対論的補正は c → ∞ で 0 に行く -/
theorem correction_tendsto_zero (m : ℝ) (hm : m ≠ 0) (p : ℝ) :
    Tendsto (fun c : ℝ => p ^ 4 / (8 * m ^ 3 * c ^ 2)) atTop (𝓝 0) := by
  have hK : Tendsto (fun c : ℝ => (p ^ 4 / (8 * m ^ 3)) * (c⁻¹ * c⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul (p ^ 4 / (8 * m ^ 3))
    simpa using h
  refine Filter.Tendsto.congr' ?_ hK
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  have hc0 : c ≠ 0 := by
    have hpos : (0 : ℝ) < c := by linarith
    exact ne_of_gt hpos
  have h8 : (8 : ℝ) * m ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hm)
  have hden : (8 : ℝ) * m ^ 3 * c ^ 2 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 2 hc0)
  field_simp [h8, hden, hc0]
  first
    | exact Or.inl True.intro
    | exact Or.inl (pow_two c)
    | refine Or.inl ?_ <;> ring

/-! ### 4. FW 係数とスピン項の次数 (足場 fw_order2 の c = 1/(2m) での読み) -/

/-- ダーウィン・スピン軌道項の係数: c²/2 = 1/(8m²) (c = 1/(2m))。次数 1/m² -/
theorem double_comm_coeff (m : ℝ) (hm : m ≠ 0) :
    (1 / (2 * m)) ^ 2 / 2 = 1 / (8 * m ^ 2) := by
  rw [div_pow, one_pow, div_div]
  congr 1
  ring

/-- 奇の部分の O³ 項の係数: (4/3)c² = 1/(3m²) (c = 1/(2m))。次数 1/m² -/
theorem odd_coeff (m : ℝ) (hm : m ≠ 0) :
    (4 / 3) * (1 / (2 * m)) ^ 2 = 1 / (3 * m ^ 2) := by
  rw [div_pow, one_pow, mul_one_div, div_div,
    div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) hm)))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm))]
  ring

/-- 残余の係数: c³ = 1/(8m³) (c = 1/(2m))。2 回目の変換の変化もこの次数から -/
theorem remainder_order_coeff (m : ℝ) (hm : m ≠ 0) :
    (1 / (2 * m)) ^ 3 = 1 / (8 * m ^ 3) := by
  rw [div_pow, one_pow]
  congr 1
  ring

/-- パウリ項の分離: c·(σ·π)² のスピンなし/スピンありへの分解。
`pauli_minimal` の (σ·π)² = π² − eσ·B に c = 1/(2m) を掛けると、
スピンなし部分 π²/(2m) (シュレディンガー運動エネルギー) と
スピン部分 −e(σ·B)/(2m) (パウリ項、次数 1/m) に分かれる。 -/
theorem pauli_split (m p2 e s : ℝ) :
    (1 / (2 * m)) * (p2 - e * s) = p2 / (2 * m) - e * s / (2 * m) := by
  ring

/-! ### 5. 足場の FW 定理の受領 (偶・奇分解と 2 回目の安定性) -/

section FWReceive

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- 【受領】`CFT.FWOrder.fw_order2` の偶・奇・残余への再編成:
Hadamard 和 (3 次まで) = 偶の部分 (1/m² まで確定)
  + 奇の部分 (c の次数) + c³ の残余。
偶の部分の cX²b が運動エネルギー (パウリ経由で p²/(2m))、
−(c²/2)[X,[X,Y]] がダーウィン・スピン軌道項に対応する。 -/
theorem fw_even_odd_split (b X Y : A) (hbb : b * b = 1) (hbX : b * X = -(X * b))
    (hbY : b * Y = Y * b) (c m : ℂ) (hc : 2 * m * c = 1) :
    (m • b + X + Y) + ad (c • (b * X)) (m • b + X + Y)
      + (1 / 2 : ℂ) • ad (c • (b * X)) (ad (c • (b * X)) (m • b + X + Y))
      + (1 / 6 : ℂ) • ad (c • (b * X)) (ad (c • (b * X)) (ad (c • (b * X)) (m • b + X + Y)))
    = (m • b + Y + c • (X * (X * b))
        - (c ^ 2 / 2) • (X * (X * Y) - (X * (Y * X) + X * (Y * X)) + Y * (X * X)))
      + (c • (Y * (X * b) - X * (Y * b)) - (4 / 3 * c ^ 2) • (X * (X * X)))
      + c ^ 3 • (-(4 / 3 : ℂ) • (X * (X * (X * (X * b)))) + (1 / 6 : ℂ) • (X * (X * (X * (Y * b))))
          - (1 / 2 : ℂ) • (X * (X * (Y * (X * b)))) + (1 / 2 : ℂ) • (X * (Y * (X * (X * b))))
          - (1 / 6 : ℂ) • (Y * (X * (X * (X * b))))) := by
  rw [CFT.FWOrder.fw_order2 b X Y hbb hbX hbY c m hc]

/-- 【受領】`CFT.FixFW.second_fw`: 2 回目の変換でも偶の部分は c³ 以上の
次数でしか変わらない。よって 1/m² までの偶の部分 (シュレディンガー +
パウリ + ダーウィン/スピン軌道) は 1 回目の結果で確定する。 -/
theorem fw_second_stable (b O Y : A) (hbb : b * b = 1) (hbO : b * O = -(O * b))
    (hbY : b * Y = Y * b) (c m : ℂ) (hc : 2 * m * c = 1) :
    (m • b + c • O + Y) + ad (c • (b * (c • O))) (m • b + c • O + Y)
      + (1 / 2 : ℂ) • ad (c • (b * (c • O))) (ad (c • (b * (c • O))) (m • b + c • O + Y))
      + (1 / 6 : ℂ) • ad (c • (b * (c • O))) (ad (c • (b * (c • O)))
          (ad (c • (b * (c • O))) (m • b + c • O + Y)))
    = m • b + Y + c ^ 2 • (Y * (O * b) - O * (Y * b))
      + c ^ 3 • (O * (O * b) - (c / 2) • (O * (O * Y) - (O * (Y * O) + O * (Y * O)) + Y * (O * O))
        - (4 / 3 * c ^ 2) • (O * (O * O))
        + c ^ 3 • ((1 / 6 : ℂ) • (O * (O * (O * (Y * b)))) - (1 / 2 : ℂ) • (O * (O * (Y * (O * b))))
          + (1 / 2 : ℂ) • (O * (Y * (O * (O * b)))) - (1 / 6 : ℂ) • (Y * (O * (O * (O * b)))))
        + (-(4 / 3 : ℂ) * c ^ 4) • (O * (O * (O * (O * b))))) :=
  CFT.FixFW.second_fw b O Y hbb hbO hbY c m hc

end FWReceive

/-! ### 6. 静止エネルギーの位相因子による除去 (代数的な中核) -/

/-- 位相因子とその逆: exp(iθ)·exp(−iθ) = 1 -/
theorem phase_exp_inv (θ : ℝ) :
    Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
  rw [← Complex.exp_add]
  simp

/-- 方程式の移行: iψ' = Eψ なら、位相回転した導関数 ψ' − i·a·ψ に対して
i(ψ' − i·a·ψ) = (a + E)ψ。a = mc²/ħ と置けば、静止エネルギーを落とした
シュレディンガー方程式が全エネルギー (mc² + E) の方程式に移ることの
代数的な中核 (指数関数の微分公式そのものは未形式化)。 -/
theorem schrodinger_phase_shift {ψ ψ' E a : ℂ} (h : Complex.I * ψ' = E * ψ) :
    Complex.I * (ψ' - Complex.I * a * ψ) = (a + E) * ψ := by
  linear_combination h - a * ψ * Complex.I_mul_I

end CFT.Q2
