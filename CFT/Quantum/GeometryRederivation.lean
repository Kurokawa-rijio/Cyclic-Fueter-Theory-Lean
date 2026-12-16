/-
  段1〜3の外からの入力に関係する代数・解析の断片を、この幾何（四元数 ℍ と複素四元数 H_ℂ = ℍ ⊗ ℂ）の言葉で確かめる

  幾何の出発点：S³ = 単位四元数、左不変な形式 θ = q̄ dq（純虚の四元数に値をとる）、
  モーラー＝カルタンの式 dθ = −θ∧θ（d(q̄q) = 0 から）。ミンコフスキー空間は M₂(ℂ) = H_ℂ の
  エルミートな部分 X = t + x·σ（det X = t² − |x|²）、ローレンツ代数は sl(2, ℂ) = Im H_ℂ が X ↦ AX + XA† で作用。
  接続は A = (c/2)·θ（c = 0 は平坦、c = 1 は S³ のスピン接続、c = 2 は純ゲージ θ）。
  （この段落は背景の説明であり、微分形式・積分・作用素・スペクトルそのものはこのファイルでは形式化しない。
  各項で形式化するのは、入力を置いた後の恒等式・不等式・微分の計算の断片だけである。）

  (A) チャーン＝サイモンズ（段1 L1）：背景として dA = (c/2)dθ = −(c/2)θ∧θ、A∧A = (c/2)²θ∧θ と置くと、t = c/2 として
        tr(A∧dA + (2/3)A∧A∧A) = (−t² + (2/3)t³)·tr(θ∧θ∧θ)。
      規格化を「純ゲージ c = 2（恒等写像 q ↦ q、巻き数 1）で 1」と入力として置けば、形式的には tr θ³ も S³ の体積も割り算で消えて
        CS(c) = (−t² + (2/3)t³)/(−1 + 2/3) = (3c² − c³)/4             （`cs_from_maurer_cartan`）
      tr θ³ ≠ 0 に関係する材料として ijk = −1（`ijk`）を確かめる。Σ ε_abc i_a i_b i_c = 6·ijk = −6
      という跡・積分の計算自体は形式化していない。
      このファイルで確かめるのは、係数と規格化を入れた後の有理式恒等式（公式）だけである。
      微分形式からの導出や、段1の「CS(2) = 1、CS′ ∝ 曲率」という置き方自体は、入力として残る。
  (B) 自己双対への射影（段1 L1）：ローレンツ代数 Im H_ℂ の上で、ホッジ双対 ⋆ が複素スカラー ι の掛け算と
      一致するという同定を入力として置く（数値照合：エルミート行列への作用から作った 4×4 の生成子で
      ⋆L_A = L_{ιA}、⋆⋆ = −1。同定自体は形式化していない）。
      ι は H_ℂ の中心にあるので ι[x, y] = [ιx, y] = [x, ιy]、ι(ιx) = −x（`iota_bracket`）。
      `iota_bracket` が確かめるのは、この同定のもとで必要になる代数関係（括弧との両立と ι² = −1）だけである。
      L1 の射影の定理の仮定との対応付け自体は、このファイルでは形式化していない。
  (C) パリティ × ゲージ（段1 QG3b の一様な場合）：パリティは四元数の共役 q ↦ q̄。A_c(v) = (c/2) q̄ v を
      共役で引き戻し（A_c(q̄)(v̄) = (c/2) q v̄）、h = q でゲージ変換すると
        q̄·((c/2) q v̄)·q + q̄ v = ((2 − c)/2)·q̄ v                        （`parity_gauge`）
      （接ベクトルの条件 v̄q = −q̄v は |q| = 1 の微分）。この恒等式が、c ↦ 2 − c を四元数の共役と
      ゲージ変換の合成と読む際の代数部分である（引き戻しとゲージ変換の定義自体は形式化していない）。
  (D) スカラー曲率（段1 C2）：計量 a(η)²(−dη² + dΩ₃²) について R = 6(a″ + a)/a³ という表示を入力として置くと、
      G_ηη = 3(a′² + a²)/a²（数値照合、誤差 1e-6）。接続 c = 1 + i a′/a で書くと
        c′ − i(c² − 2c) = i a²R/6                                         （`ricci_from_connection`）
      背景の読みでは R は自己双対の流れからのずれに対応し、トレースの式 R = 4Λ は
      a″ + a = (2Λ/3)a³、すなわち段1の □̂Ω = Ω − (2/3)ΛΩ³（Ω = a）に対応する。
      `ricci_from_connection` が確かめるのは、R の表示を入れた後の実数の有理式恒等式だけである。
      計量からの曲率計算、複素接続の微分、トレースの式への移行は、このファイルでは形式化していない。
      YM の応力の跡については、係数と次元を入れた後の算術 F² − ¼·4·F² = 0 だけを確かめる（`ym_traceless`。
      応力テンソルの定義と縮約自体は形式化していない）。Einstein の方程式そのものはこのファイルでは扱わない。
      拘束については二つの表示の同値だけを確かめる。背景の式 G_ηη = 8πG a²ρ + Λa² と
      −(c² − 2c) = 1 + (a′/a)² を入力として置くと
        1 + (a′/a)² = ℓ²/a² + (Λ/3)a² ⟺ a′² + a² = ℓ² + (Λ/3)a⁴           （`hamiltonian_constraint`）
      メロンの項については、ρ = 3/(2g²a⁴) と ℓ² = 4πG/g² を入力として置いた後の
      有理式恒等式 (8πG/3)ρa² = ℓ²/a² だけを確かめる（`meron_term`）。
  (E) 結合を評価するスケール（段2 QG17）：半径 a の S³ のスペクトル（固有値 λ_n/a²）と
      ゼータ関数の関係 ζ_a(s) = a^{2s}ζ₁(s) を入力として置くと
        ζ_a′(0) = ζ₁′(0) + 2 ln a·ζ₁(0)                                  （`zeta_scaling`）
      `zeta_scaling` が確かめるのは exp(2s ln a)·Z(s) の s = 0 での微分だけである。
      一ループ有効作用の形、結合が μa の関数であること、評価スケール μ = κ/a や μ* = 2κ/ℓ という
      結論は、このファイルでは形式化していない（κ の値も計算していない）。
  (F) オイラーの積分（段2）：背景の計算では I = ∫₀^{π/2} ln sin x dx = ∫₀^{π/2} ln cos x dx（x ↦ π/2 − x）。
      2I = ∫₀^{π/2} ln(sin 2x / 2) dx = J − (π/2) ln 2、J = ∫₀^{π/2} ln sin 2x dx = (1/2)∫₀^π ln sin u du = I。
      よって I = −(π/2) ln 2、∫_{−π/2}^{π/2} ln cos = −π ln 2。`euler_integral_algebra` が確かめるのは、
      三つの等式を仮定した後の代数の結論だけである（置換と積分可能性は
      Lean では示していない。数値照合：I = −1.088790 に対し −(π/2) ln 2 = −1.088793）。
  (G) ポテンシャルの比較（段3 QG8）：V = (1 − f²)² について V ≥ 2f² − 3（差は (f² − 2)²）かつ V ≥ 0 という
      点ごとの不等式だけを確かめる（`potential_comparison`）。Ĥ = π² + V という作用素の定義、min-max の原理、
      スペクトルが離散で正であることは、このファイルでは形式化していない。
  (H) 準位の間隔（段3）：Ĥ の固有値の差 (E_{n+1} − E_n)·β は、波束の ⟨f⟩ が振動する角振動数。古典の
      f の運動（f″ = −V′(f)/2、この幾何の一様 YM の方程式）の角振動数 2π/T(E) と一致するので
      ΔE ≈ 2π/(βT(E))。数値で一致を確かめた（段3の表）。厳密な評価は示しておらず、
      この項に対応する定理はこのファイルにはない。
-/
import Mathlib

namespace CFT.GeoRe

open Quaternion Complex

/-! ### (A) チャーン＝サイモンズ -/

/-- 【A】有理式恒等式：(−(c/2)² + (2/3)(c/2)³)/(−1 + 2/3) = (3c² − c³)/4。
微分形式・モーラー＝カルタン式・規格化からの導出は含まない。
種類: 有理式恒等式（公式の確認） ／ 強さ: 係数と分母を入力した後の計算のみ ／ 仮定: なし（c ∈ ℂ は任意。係数と規格化は主張の外） -/
theorem cs_from_maurer_cartan (c : ℂ) :
    (-(c / 2) ^ 2 + 2 / 3 * (c / 2) ^ 3) / (-1 + 2 / 3) = (3 * c ^ 2 - c ^ 3) / 4 := by
  ring

/-- 【A】ijk = −1（tr θ³ ≠ 0 に関係する材料の一つ）。
種類: 四元数の積の計算 ／ 強さ: ijk = −1 のみで、跡・積分の計算は含まない ／ 仮定: なし -/
theorem ijk : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * ⟨0, 0, 0, 1⟩ = -1 := by
  ext <;> simp <;> norm_num

/-! ### (B) ⋆ = ι（H_ℂ の中心の複素スカラー） -/

/-- 【B】ι = I• は括弧と両立し、ι² = −1。
種類: 代数恒等式 ／ 強さ: ι を複素スカラー倍と置いた場合の関係のみで、⋆ = ι の同定は含まない ／ 仮定: なし（x、y ∈ ℍ[ℂ] は任意） -/
theorem iota_bracket (x y : ℍ[ℂ]) :
    I • (x * y - y * x) = (I • x) * y - y * (I • x) ∧
      x * (I • y) - (I • y) * x = (I • x) * y - y * (I • x) ∧
      I • (I • x) = -x := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-! ### (C) パリティ × ゲージ -/

/-- 【C】q̄((c/2) q v̄)q + q̄v = ((2 − c)/2) q̄v。
種類: 代数恒等式 ／ 強さ: 与えた条件の下での等式のみで、引き戻し・ゲージ変換としての解釈は含まない ／ 仮定: star q * q = 1、star v * q = −(star q * v) -/
theorem parity_gauge (q v : ℍ[ℝ]) (c : ℝ) (hq : star q * q = 1)
    (ht : star v * q = -(star q * v)) :
    star q * ((c / 2) • (q * star v)) * q + star q * v = ((2 - c) / 2) • (star q * v) := by
  have e : star q * (q * star v) * q = -(star q * v) := by
    rw [← mul_assoc (star q) q, hq, one_mul, ht]
  simp only [mul_smul_comm, smul_mul_assoc, e]
  module

/-! ### (D) 曲率と拘束 -/

/-- 【D】(app·a − ap²)/a² と −(1 + (ap/a)²) の差は a²·(6(app + a)/a³)/6。
種類: 有理式恒等式 ／ 強さ: R = 6(a″ + a)/a³ という表示を入力した後の書き換えのみで、計量からの曲率計算と複素接続の微分は含まない ／ 仮定: a ≠ 0（a、ap、app は実数として与える） -/
theorem ricci_from_connection (a ap app : ℝ) (h0 : a ≠ 0) :
    (app * a - ap * ap) / a ^ 2 - (-(1 + (ap / a) ^ 2)) = a ^ 2 * (6 * (app + a) / a ^ 3) / 6 := by
  field_simp <;> ring

/-- 【D】1 + (ap/a)² = l²/a² + (Λ/3)a² ⟺ ap² + a² = l² + (Λ/3)a⁴。
種類: 代数的同値 ／ 強さ: 二つの表示の同値のみで、拘束式の導出は含まない ／ 仮定: a ≠ 0 -/
theorem hamiltonian_constraint (a ap l Λ : ℝ) (h0 : a ≠ 0) :
    1 + (ap / a) ^ 2 = l ^ 2 / a ^ 2 + Λ / 3 * a ^ 2 ↔ ap ^ 2 + a ^ 2 = l ^ 2 + Λ / 3 * a ^ 4 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have key : 1 + (ap / a) ^ 2 - (l ^ 2 / a ^ 2 + Λ / 3 * a ^ 2)
      = (ap ^ 2 + a ^ 2 - l ^ 2 - Λ / 3 * a ^ 4) / a ^ 2 := by
    field_simp <;> ring
  constructor
  · intro h
    have h1 : (ap ^ 2 + a ^ 2 - l ^ 2 - Λ / 3 * a ^ 4) / a ^ 2 = 0 := by rw [← key]; linarith
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 ha2
  · intro h
    have h1 : (ap ^ 2 + a ^ 2 - l ^ 2 - Λ / 3 * a ^ 4) / a ^ 2 = 0 := by
      rw [show ap ^ 2 + a ^ 2 - l ^ 2 - Λ / 3 * a ^ 4 = 0 by linarith, zero_div]
    linarith

/-- 【D】メロンの項の計算：(8πG/3)·(3/(2g²a⁴))·a² = (4πG/g²)/a²。
種類: 有理式恒等式 ／ 強さ: ρ の表示と ℓ² = 4πG/g² を入力した後の計算のみ ／ 仮定: g ≠ 0、a ≠ 0 -/
theorem meron_term (G g a : ℝ) (hg : g ≠ 0) (ha : a ≠ 0) :
    8 * Real.pi * G / 3 * (3 / (2 * g ^ 2 * a ^ 4)) * a ^ 2 = (4 * Real.pi * G / g ^ 2) / a ^ 2 := by
  field_simp <;> ring

/-- 【D】実数の算術恒等式 F2 − ¼·4·F2 = 0。応力テンソルの定義と縮約は含まない。
種類: 実数の算術恒等式 ／ 強さ: 係数 ¼ と次元 4 を入力した後の計算のみ ／ 仮定: なし（F2 ∈ ℝ は任意） -/
theorem ym_traceless (F2 : ℝ) : F2 - 1 / 4 * 4 * F2 = 0 := by ring

/-! ### (E) 結合を評価するスケール -/

/-- 【E】e^{2s ln a}·Z(s) の s = 0 での微分は 2 ln a·Z(0) + Z0′。
種類: 微分の計算 ／ 強さ: exp 因子と Z の積の微分のみで、ζ_a = a^{2s}ζ₁ という関係とスペクトルは入力 ／ 仮定: HasDerivAt Z Z0′ 0（a は任意の実数） -/
theorem zeta_scaling (Z : ℝ → ℝ) (Z0' a : ℝ) (hZ : HasDerivAt Z Z0' 0) :
    HasDerivAt (fun s => Real.exp (2 * s * Real.log a) * Z s) (2 * Real.log a * Z 0 + Z0') 0 := by
  have h1 : HasDerivAt (fun s => Real.exp (2 * s * Real.log a))
      (Real.exp (2 * 0 * Real.log a) * (2 * 1 * Real.log a)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (Real.log a)).exp
  convert h1.mul hZ using 1
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, mul_one] <;> ring

/-! ### (F) オイラーの積分（代数の部分） -/

/-- 【F】Ic = Is、2Ic = J − (π/2) ln 2、J = Is から Ic = −(π/2) ln 2、2Ic = −π ln 2。
種類: 等式からの帰結 ／ 強さ: 三つの等式を仮定した後の結論のみで、積分の置換と積分可能性は含まない ／ 仮定: Ic = Is、2Ic = J − (π/2) ln 2、J = Is -/
theorem euler_integral_algebra (Is Ic J : ℝ) (h1 : Ic = Is)
    (h2 : 2 * Ic = J - Real.pi / 2 * Real.log 2) (h3 : J = Is) :
    Ic = -(Real.pi / 2) * Real.log 2 ∧ 2 * Ic = -Real.pi * Real.log 2 := by
  constructor <;> linarith

/-! ### (G) ポテンシャルの比較不等式 -/

/-- 【G】(1 − f²)² ≥ 2f² − 3（差は (f² − 2)²）、かつ ≥ 0。
種類: 点ごとの不等式 ／ 強さ: ポテンシャルの下からの評価のみで、作用素・min-max・スペクトルの離散性は含まない ／ 仮定: なし（f ∈ ℝ は任意） -/
theorem potential_comparison (f : ℝ) : 2 * f ^ 2 - 3 ≤ (1 - f ^ 2) ^ 2 ∧ 0 ≤ (1 - f ^ 2) ^ 2 := by
  refine ⟨?_, sq_nonneg _⟩
  nlinarith [sq_nonneg (f ^ 2 - 2)]

end CFT.GeoRe
