/-
  命題帳 段2（QG15・QG5b・L2・QG17・QG19）：量子化条件の単位合わせと、一様モードの零点

  記号。η は共形時間、H_η は η の並進の生成子（無次元。ħ = 1、長さは S³ の半径 R = a で測る）。
  一様 YM モード A = f·σ の作用から H_η = β[π² + (1 − f²)²]、π = f′、正準運動量 π_can = 2βπ、
  [f, π_can] = i（命題帳 QG5b の  の記録：土台 FND-152〜153。β = 3π²/g²）。
  半周期の位相は e^{−iπc₀} で、c₀ は H_η の固有値（QG5b-1。c₀ = βE は E を Ĥ_YM = H_η/β の固有値と読んだもの）。

  (1) 一様モードの調和零点（QG15 の残り「ミニ超空間の規格化での零点の照合」）
      真空 f = 1 のまわりで f = 1 + δ とすると (1 − f²)² = 4δ² + 4δ³ + δ⁴（`potential_expand`）。
      二次の部分は H_η ≈ π_can²/(4β) + 4βδ²、質量 m = 2β・ばね定数 k = 8β なので ω² = k/m = 4、
      ω = 2、零点 ω/2 = 1（`uniform_mode_omega_sq`・`uniform_zero_point`）。β によらない。
      F3 の横波のモード和では、一様モードは殻 n = 2（ω = 2）の 1 モードで、その零点は ½·2 = 1。
      二つは同じ単位（η の単位）で一致する。数値照合：H_η の最低準位は β = 20, 80, 300 で
      0.9936, 0.9984, 0.9995 → 1（β = 3.5 では 0.9601。命題帳の 0.960 と一致）。
  (2) 単位の訂正（QG5b-2c の仮定 A）
      F4 の零点和 Σ（単位 ħ/R）は η の単位のエネルギーなので、H_η の固有値 c₀ に直接加わる。
      仮定 A の「Σ を Ĥ_YM の E に足して c₀ = β(E + Σ)」は、単位の違う量（H_η/β と H_η）を足しており、
      ずれを β 倍に見積もっている。一様モードで確かめると、仮定 A の読みでは零点が β·1 になり、
      (1) の 1 と合わない。正しくは
          c₀ = ε_η + (Σ − 1)
      ここで ε_η は一様モードの H_η の固有値（非調和のまま厳密）、Σ − 1 は残りのモードの零点
      （二重数えを除く）。Σ − 1 は β によらない（EYM 157/60、全場 217/80：`sigma_eym_minus_one`・
      `sigma_all_minus_one`）。
  (3) L2 の見直し：古典の値 c₀ ≈ β·E_cl（E_cl = 1）に対し、零点のずれは O(1) なので、相対的な補正
      (Σ − 1)/β は β → ∞（弱結合、古典極限）で 0 に行く（`relative_correction_vanishes`）。
      「YM の零点を入れると古典極限と整合しない」は仮定 A の単位の取り違えによるもので、単位を
      合わせると消える。
  (4) QG17 (b)：結合を μ = κ/a(η)、a = ℓ cos η で評価すると（半径 a の S³ では揺らぎの固有値がすべて λ_n/a² で、
      一ループの有効作用は μa だけによる：`CFT.GeoRe.zeta_scaling`。以下 κ = 1 として書き、一般の κ では
      β_ℓ が (11/4) ln κ ずれ、μ* が 2κ/ℓ になる。κ の値は未計算）、
      一ループの走り β(μ) = β(1/ℓ) + (11/4) ln(μℓ)（F7：b₀ = 22/3、3b₀/8 = 11/4）から
      β(η) = β_ℓ − (11/4) ln cos η。跳ね返り（cos η → 0）で β → ∞ だが対数なので積分できて、
      ∫_{−π/2}^{π/2} ln cos η dη = −π ln 2（倍角の式 sin 2x = 2 sin x cos x による証明は
      `CFT.GeoRe.euler_integral_algebra`。数値照合で一致、誤差 2e-5 は端の特異性による）
      から、半周期で平均した β は β_ℓ + (11/4) ln 2 = β(μ = 2/ℓ)（`half_period_average`・`matching_scale`）。
      すなわち断熱近似で c₀ ≈ E·β の位相は、定数の β を μ* = 2/ℓ（a(η) の幾何平均 ℓ/2 の逆数）で
      評価したものと同じ。仮定：一ループの走り、μ = 1/a(η)、断熱的な位相。
  (5) QG19 (a)：二つの β を分ける。鎖の周期を β_c、量子化の β を β_q = 3π²/g² と書く。ℓ² = 4πG/g²
      を使うと境界項の評価は ΔS = π³ℓ²/(4Gβ_c²) = (π²/3)·β_q/β_c²（`deltaS_two_betas`）。
      β_c = β_q なら ΔS = g²/9（`deltaS_if_equal`）。この形は QG14(a) の無効化された境界項評価を
      借りた診断であり、(b)〜(d) は QG18（本物の鞍点）待ち。
-/
import Mathlib

namespace CFT.QZ

open Filter Topology

/-! ### (1) 一様モードの調和零点 -/

/-- 【QG15】(1 − (1 + δ)²)² = 4δ² + 4δ³ + δ⁴ -/
theorem potential_expand (δ : ℝ) : (1 - (1 + δ) ^ 2) ^ 2 = 4 * δ ^ 2 + 4 * δ ^ 3 + δ ^ 4 := by
  ring

/-- 【QG15】運動項：β π² = π_can²/(4β)（π_can = 2βπ） -/
theorem kinetic_normalization (β p : ℝ) (hβ : β ≠ 0) : β * p ^ 2 = (2 * β * p) ^ 2 / (4 * β) := by
  field_simp <;> ring

/-- 【QG15】質量 2β・ばね定数 8β の振動数の二乗は 4（β によらない） -/
theorem uniform_mode_omega_sq (β : ℝ) (hβ : β ≠ 0) : (8 * β) / (2 * β) = 4 := by
  field_simp <;> ring

/-- 【QG15】一様モードの調和零点 ω/2 = 1（ω = √4 = 2）。F3 の殻 n = 2 の 1 モードの零点 ½·2 と同じ -/
theorem uniform_zero_point (β : ℝ) (hβ : β ≠ 0) : Real.sqrt ((8 * β) / (2 * β)) / 2 = 1 := by
  rw [uniform_mode_omega_sq β hβ, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### (2) 単位を合わせた c₀ -/

/-- c₀ = ε_η + (Σ − 1)：一様モードの H_η の固有値と、残りのモードの零点 -/
noncomputable def c0 (εη S : ℝ) : ℝ := εη + (S - 1)

/-- 【QG15】EYM の零点和 Σ = 11/40 + 401/120 から一様モードの 1 を除くと 157/60 -/
theorem sigma_eym_minus_one : ((11 : ℚ) / 40 + 401 / 120) - 1 = 157 / 60 := by norm_num

/-- 【QG15】全場の零点和 Σ = 1/240 + 11/120 + 11/40 + 401/120 から 1 を除くと 217/80 -/
theorem sigma_all_minus_one : ((1 : ℚ) / 240 + 11 / 120 + 11 / 40 + 401 / 120) - 1 = 217 / 80 := by
  norm_num

/-- 【QG5b】仮定 A の読み β(E + Σ) と正しい βE + Σ の差は (β − 1)Σ（β = 1 のときだけ一致） -/
theorem assumptionA_discrepancy (β E S : ℝ) : β * (E + S) - (β * E + S) = (β - 1) * S := by ring

/-! ### (3) L2：古典極限との整合 -/

/-- 【L2】零点のずれ C（β によらない）の相対的な大きさ C/β は β → ∞ で 0 -/
theorem relative_correction_vanishes (C : ℝ) : Tendsto (fun β : ℝ => C / β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-! ### (4) QG17：半周期の平均 -/

/-- 【QG17】ln cos η の半周期の平均が −ln 2 なら、β(η) = β_ℓ − (11/4) ln cos η の平均は β_ℓ + (11/4) ln 2 -/
theorem half_period_average (βl avgLogCos : ℝ) (h : avgLogCos = -Real.log 2) :
    βl - 11 / 4 * avgLogCos = βl + 11 / 4 * Real.log 2 := by
  rw [h]
  ring

/-- 【QG17】β(μ) = β_ℓ + (11/4) ln(μℓ) を μ* = 2/ℓ で評価すると β_ℓ + (11/4) ln 2 -/
theorem matching_scale (βl l : ℝ) (hl : l ≠ 0) :
    βl + 11 / 4 * Real.log ((2 / l) * l) = βl + 11 / 4 * Real.log 2 := by
  rw [div_mul_cancel₀ (2 : ℝ) hl]

/-! ### (5) QG19：二つの β -/

/-- 【QG19】ℓ² = 4πG/g²、β_q = 3π²/g² のもとで π³ℓ²/(4Gβ_c²) = (π²/3)·β_q/β_c² -/
theorem deltaS_two_betas (G g βc : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hβ : βc ≠ 0) :
    Real.pi ^ 3 * (4 * Real.pi * G / g ^ 2) / (4 * G * βc ^ 2)
      = Real.pi ^ 2 / 3 * (3 * Real.pi ^ 2 / g ^ 2) / βc ^ 2 := by
  field_simp <;> ring

/-- 【QG19】β_c = β_q なら ΔS = g²/9（診断） -/
theorem deltaS_if_equal (g : ℝ) (hg : g ≠ 0) :
    Real.pi ^ 2 / 3 * (3 * Real.pi ^ 2 / g ^ 2) / (3 * Real.pi ^ 2 / g ^ 2) ^ 2 = g ^ 2 / 9 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp <;> ring

end CFT.QZ
