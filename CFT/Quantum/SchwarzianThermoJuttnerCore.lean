/-
  Schwarzian 微分、状態密度 ρ(E) ∝ sinh(2π√(2CE)) の熱力学、
  Jüttner 重みの非相対論極限の初等的な核。

  * Schwarzian 微分は微分データ (f′, f′′, f′′′) の関数
    S = f′′′/f′ − (3/2)(f′′/f′)² として定義し、合成則と
    Möbius 変換による不変性を微分データの代数として証明する。
    tan 型の写像では S = 2a²（a は引数の係数）であり、熱円上の
    f(τ) = tan(πτ/β) では S = 2π²/β²、β·C·S = 2π²C/β となる。
    log Z = S₀ + (3/2)log C − (3/2)log β + 2π²C/β の形そのものと
    C の同定は入力であり、ここではその形から E、S、比熱を出す。
  * 状態密度の形 ρ(E) = A sinh(2π√(2CE))（A > 0）は入力として置き、
    log ρ の微分（比例定数 A は消える）、主要項
    S(E) = S₀ + 2π√(2CE) の微分 β = dS/dE、その逆転 E(β)、
    厳密な逆温度の単調性（比熱の符号）、低エネルギー・高エネルギーでの
    対数密度の評価を証明する。密度の形の導出と Laplace 変換が
    分配関数になることは入力の側に残る。
  * Jüttner 重み e^{−β(E−mc²)}（E = √(m²c⁴ + p²c²)）は c → ∞ で
    Maxwell 型 e^{−βp²/(2m)} に各点収束する。規格化定数の収束は
    仮定として明示した条件付きの形で述べる。不変測度と Bessel 関数に
    よる規格化の同定は入力の側に残る。Q = m/E については
    Q ∈ (0, 1]、Q² + (p/E)² = 1、E = m/Q、|p| についての単調性と
    p → ∞ での極限 0 を証明する。
-/
import CFT.Quantum.LongNeckSchwarzianAssembly
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.MagneticChargeThermo

namespace CFT.SchwarzianThermoJuttnerCore

open Real Filter Topology

/-! ### Schwarzian 微分:定義、合成則、Möbius 不変性 -/

/-- 微分データ (u, v, w) = (f′, f′′, f′′′) に対する Schwarzian 微分
w/u − (3/2)(v/u)²。 -/
noncomputable def schwarzianOfDerivs (u v w : ℝ) : ℝ :=
  w / u - 3 / 2 * (v / u) ^ 2

/-- 関数 f の点 x における Schwarzian 微分。 -/
noncomputable def schwarzianDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  schwarzianOfDerivs (deriv f x) (deriv (deriv f) x)
    (deriv (deriv (deriv f)) x)

/-- アフィン写像の微分データ (a, 0, 0) の Schwarzian 微分は 0。 -/
theorem schwarzian_affine (a : ℝ) (ha : a ≠ 0) :
    schwarzianOfDerivs a 0 0 = 0 := by
  simp [schwarzianOfDerivs]

/-- 指数写像の微分データ (u, u, u)（u ≠ 0）の Schwarzian 微分は −1/2。 -/
theorem schwarzian_exp_data (u : ℝ) (hu : u ≠ 0) :
    schwarzianOfDerivs u u u = -1 / 2 := by
  unfold schwarzianOfDerivs
  rw [div_self hu]
  norm_num

/-- 合成則。g ∘ f の微分データ
(g′f′, g′′f′² + g′f′′, g′′′f′³ + 3g′′f′f′′ + g′f′′′) に対する
Schwarzian 微分は S(g)·f′² + S(f) である。
仮定:f′ ≠ 0、g′ ≠ 0（値は点における微分の値）。 -/
theorem schwarzian_composition (u v w g1 g2 g3 : ℝ)
    (hu : u ≠ 0) (hg : g1 ≠ 0) :
    schwarzianOfDerivs (g1 * u) (g2 * u ^ 2 + g1 * v)
        (g3 * u ^ 3 + 3 * g2 * u * v + g1 * w)
      = schwarzianOfDerivs g1 g2 g3 * u ^ 2 + schwarzianOfDerivs u v w := by
  simp only [schwarzianOfDerivs]
  field_simp [hu, hg] <;> ring

/-- Möbius 不変性。φ = (af + b)/(cf + d)、Δ = ad − bc とするとき、
φ の微分データは
(Δf′/D², Δf′′/D² − 2cΔf′²/D³,
 Δf′′′/D² − 6cΔf′f′′/D³ + 6c²Δf′³/D⁴)（D = cf + d）であり、
その Schwarzian 微分は f のものに等しい。
仮定:f′ ≠ 0、D ≠ 0、Δ ≠ 0。 -/
theorem schwarzian_mobius (a b c d f u v w : ℝ)
    (hu : u ≠ 0) (hD : c * f + d ≠ 0) (hΔ : a * d - b * c ≠ 0) :
    schwarzianOfDerivs
        ((a * d - b * c) * u / (c * f + d) ^ 2)
        ((a * d - b * c) * v / (c * f + d) ^ 2
          - 2 * c * (a * d - b * c) * u ^ 2 / (c * f + d) ^ 3)
        ((a * d - b * c) * w / (c * f + d) ^ 2
          - 6 * c * (a * d - b * c) * u * v / (c * f + d) ^ 3
          + 6 * c ^ 2 * (a * d - b * c) * u ^ 3 / (c * f + d) ^ 4)
      = schwarzianOfDerivs u v w := by
  simp only [schwarzianOfDerivs]
  field_simp [hu, hD, hΔ] <;> ring

/-- tan 型の写像 f(x) = tan(ax) の微分データ
(a(1 + t²), 2a²t(1 + t²), 2a³(1 + t²)(1 + 3t²))（t = tan(ax)）に
対する Schwarzian 微分は定数 2a² である。仮定:a ≠ 0。 -/
theorem schwarzian_tan_data (a t : ℝ) (ha : a ≠ 0) :
    schwarzianOfDerivs (a * (1 + t ^ 2)) (2 * a ^ 2 * t * (1 + t ^ 2))
        (2 * a ^ 3 * (1 + t ^ 2) * (1 + 3 * t ^ 2))
      = 2 * a ^ 2 := by
  have ht : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  simp only [schwarzianOfDerivs]
  field_simp [ha, ht] <;> ring

/-! ### 状態密度とエントロピー -/

/-- 状態密度のエネルギー依存性 sinh(2π√(2CE))。比例定数は含めない。 -/
noncomputable def schwarzianDensity (C E : ℝ) : ℝ :=
  sinh (2 * π * Real.sqrt (2 * C * E))

/-- 厳密な対数密度 log sinh(2π√(2CE))。 -/
noncomputable def entropyExact (C E : ℝ) : ℝ :=
  Real.log (schwarzianDensity C E)

/-- 主要項のエントロピー S₀ + 2π√(2CE)。 -/
noncomputable def entropyLeading (S0 C E : ℝ) : ℝ :=
  S0 + 2 * π * Real.sqrt (2 * C * E)

/-- 主要項の逆温度 β = dS/dE = 2πC/√(2CE)。 -/
noncomputable def betaLeading (C E : ℝ) : ℝ :=
  2 * π * C / Real.sqrt (2 * C * E)

/-- 厳密な逆温度 β = 4π²C coth x/x（x = 2π√(2CE)）。 -/
noncomputable def betaExact (C E : ℝ) : ℝ :=
  4 * π ^ 2 * C
    * ((cosh (2 * π * Real.sqrt (2 * C * E))
        / sinh (2 * π * Real.sqrt (2 * C * E)))
      / (2 * π * Real.sqrt (2 * C * E)))

/-- C > 0、E > 0 では状態密度は正である。 -/
theorem density_pos (C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    0 < schwarzianDensity C E := by
  unfold schwarzianDensity
  apply Real.sinh_pos_iff.2
  have hs : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.2 (by positivity)
  have := pi_pos
  positivity

/-- 状態密度はエネルギーの狭義単調増加関数である（C > 0、0 ≤ E₁ < E₂）。 -/
theorem density_strictMono_pairwise (C E1 E2 : ℝ) (hC : 0 < C)
    (h1 : 0 ≤ E1) (hlt : E1 < E2) :
    schwarzianDensity C E1 < schwarzianDensity C E2 := by
  unfold schwarzianDensity
  apply Real.sinh_strictMono
  have hs : Real.sqrt (2 * C * E1) < Real.sqrt (2 * C * E2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [hC, hlt]
  exact mul_lt_mul_of_pos_left hs (mul_pos two_pos pi_pos)

/-- 主要項のエントロピーの微分は主要項の逆温度である:
d/dE [S₀ + 2π√(2CE)] = 2πC/√(2CE)。仮定:C > 0、E > 0。 -/
theorem entropyLeading_hasDerivAt (S0 C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    HasDerivAt (entropyLeading S0 C) (betaLeading C E) E := by
  have hpos : 0 < 2 * C * E := by positivity
  have h1 : HasDerivAt (fun e => 2 * C * e) (2 * C) E := by
    convert (hasDerivAt_id' E).const_mul (2 * C) using 1; ring
  have h2 := (h1.sqrt hpos.ne').const_mul (2 * π)
  have h3 := h2.const_add S0
  have hs : Real.sqrt (2 * C * E) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  refine h3.congr_deriv ?_
  unfold betaLeading
  field_simp [hs] <;> ring

/-- 厳密な対数密度の微分は厳密な逆温度である:
d/dE log sinh(2π√(2CE)) = 4π²C coth x/x。仮定:C > 0、E > 0。 -/
theorem entropyExact_hasDerivAt (C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    HasDerivAt (entropyExact C) (betaExact C E) E := by
  have h := CFT.FixDyn.micro_exact_deriv C E hC hE
  refine h.congr_deriv ?_
  have hs : Real.sqrt (2 * C * E) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hx : 0 < 2 * π * Real.sqrt (2 * C * E) := by
    have := pi_pos
    positivity
  have hsh : sinh (2 * π * Real.sqrt (2 * C * E)) ≠ 0 :=
    (Real.sinh_pos_iff.2 hx).ne'
  have hπ : π ≠ 0 := pi_ne_zero
  unfold betaExact
  field_simp [hs, hsh, hπ] <;> ring

/-- 主要項の逆温度は正である（C > 0、E > 0）。 -/
theorem betaLeading_pos (C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    0 < betaLeading C E := by
  unfold betaLeading
  have hs : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.2 (by positivity)
  have := pi_pos
  positivity

/-- 厳密な逆温度は正である（C > 0、E > 0）。 -/
theorem betaExact_pos (C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    0 < betaExact C E := by
  unfold betaExact
  have hs : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.2 (by positivity)
  have hx : 0 < 2 * π * Real.sqrt (2 * C * E) := by
    have := pi_pos
    positivity
  have hsh : 0 < sinh (2 * π * Real.sqrt (2 * C * E)) :=
    Real.sinh_pos_iff.2 hx
  have hch : 0 < cosh (2 * π * Real.sqrt (2 * C * E)) := Real.cosh_pos _
  have := pi_pos
  positivity

/-- 厳密な逆温度は主要項以上であり、相対補正は
2/(e^{2x} − 1)（x = 2π√(2CE)）で指数関数的に小さい。
仮定:C > 0、E > 0。 -/
theorem betaExact_ge_leading (C E : ℝ) (hC : 0 < C) (hE : 0 < E) :
    betaLeading C E ≤ betaExact C E ∧
      betaExact C E
        = betaLeading C E
          * (1 + 2 / (Real.exp (2 * (2 * π * Real.sqrt (2 * C * E))) - 1)) := by
  have hs : 0 < Real.sqrt (2 * C * E) := Real.sqrt_pos.2 (by positivity)
  have hx : 0 < 2 * π * Real.sqrt (2 * C * E) := by
    have := pi_pos
    positivity
  have hbound := CFT.FixDyn.micro_exact_bound C
    (2 * π * Real.sqrt (2 * C * E)) hC hx
  have hlead : betaLeading C E
      = 4 * π ^ 2 * C / (2 * π * Real.sqrt (2 * C * E)) := by
    unfold betaLeading
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp [hπ, hs.ne'] <;> ring
  have hexact : betaExact C E
      = 4 * π ^ 2 * C
          * (cosh (2 * π * Real.sqrt (2 * C * E))
            / sinh (2 * π * Real.sqrt (2 * C * E)))
          / (2 * π * Real.sqrt (2 * C * E)) := by
    unfold betaExact
    ring
  rw [hlead, hexact]
  exact ⟨hbound.1, hbound.2⟩

/-- 厳密な逆温度はエネルギーの狭義単調減少関数である。
温度 T = 1/β はエネルギーとともに増え、比熱の符号は正である。
仮定:C > 0、0 < E₁ < E₂。 -/
theorem betaExact_strictAnti_pairwise (C E1 E2 : ℝ) (hC : 0 < C)
    (h1 : 0 < E1) (hlt : E1 < E2) :
    betaExact C E2 < betaExact C E1 ∧
      1 / betaExact C E1 < 1 / betaExact C E2 := by
  have hs1 : 0 < Real.sqrt (2 * C * E1) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < Real.sqrt (2 * C * E2) := Real.sqrt_pos.2 (by nlinarith [hC, h1, hlt])
  have hx1 : 0 < 2 * π * Real.sqrt (2 * C * E1) := by
    have := pi_pos
    positivity
  have hx2 : 0 < 2 * π * Real.sqrt (2 * C * E2) := by
    have := pi_pos
    positivity
  have hxx : 2 * π * Real.sqrt (2 * C * E1)
      < 2 * π * Real.sqrt (2 * C * E2) := by
    have hs : Real.sqrt (2 * C * E1) < Real.sqrt (2 * C * E2) :=
      Real.sqrt_lt_sqrt (by nlinarith [hC, h1]) (by nlinarith [hC, hlt])
    exact mul_lt_mul_of_pos_left hs (mul_pos two_pos pi_pos)
  -- coth x = 1 + 2/(e^{2x} − 1) は x の狭義単調減少関数
  have hcoth : cosh (2 * π * Real.sqrt (2 * C * E2))
        / sinh (2 * π * Real.sqrt (2 * C * E2))
      < cosh (2 * π * Real.sqrt (2 * C * E1))
        / sinh (2 * π * Real.sqrt (2 * C * E1)) := by
    rw [CFT.FixDyn.coth_eq _ hx2, CFT.FixDyn.coth_eq _ hx1]
    have he1 : 0 < Real.exp (2 * (2 * π * Real.sqrt (2 * C * E1))) - 1 := by
      have h : 1 < Real.exp (2 * (2 * π * Real.sqrt (2 * C * E1))) :=
        Real.one_lt_exp_iff.2 (by linarith)
      linarith
    have he2 : 0 < Real.exp (2 * (2 * π * Real.sqrt (2 * C * E2))) - 1 := by
      have h : 1 < Real.exp (2 * (2 * π * Real.sqrt (2 * C * E2))) :=
        Real.one_lt_exp_iff.2 (by linarith)
      linarith
    have hlt' : 2 / (Real.exp (2 * (2 * π * Real.sqrt (2 * C * E2))) - 1)
        < 2 / (Real.exp (2 * (2 * π * Real.sqrt (2 * C * E1))) - 1) := by
      rw [div_lt_div_left two_pos he2 he1]
      have hexp : Real.exp (2 * (2 * π * Real.sqrt (2 * C * E1)))
          < Real.exp (2 * (2 * π * Real.sqrt (2 * C * E2))) :=
        Real.exp_lt_exp.2 (by linarith)
      linarith
    linarith
  have hcoth1pos : 0 < cosh (2 * π * Real.sqrt (2 * C * E1))
      / sinh (2 * π * Real.sqrt (2 * C * E1)) := by
    apply div_pos (Real.cosh_pos _)
    exact Real.sinh_pos_iff.2 hx1
  have hquot : (cosh (2 * π * Real.sqrt (2 * C * E2))
        / sinh (2 * π * Real.sqrt (2 * C * E2)))
        / (2 * π * Real.sqrt (2 * C * E2))
      < (cosh (2 * π * Real.sqrt (2 * C * E1))
        / sinh (2 * π * Real.sqrt (2 * C * E1)))
        / (2 * π * Real.sqrt (2 * C * E1)) := by
    rw [div_lt_div_iff hx2 hx1]
    have step1 : (cosh (2 * π * Real.sqrt (2 * C * E2))
          / sinh (2 * π * Real.sqrt (2 * C * E2)))
          * (2 * π * Real.sqrt (2 * C * E1))
        < (cosh (2 * π * Real.sqrt (2 * C * E1))
          / sinh (2 * π * Real.sqrt (2 * C * E1)))
          * (2 * π * Real.sqrt (2 * C * E1)) :=
      mul_lt_mul_of_pos_right hcoth hx1
    have step2 : (cosh (2 * π * Real.sqrt (2 * C * E1))
          / sinh (2 * π * Real.sqrt (2 * C * E1)))
          * (2 * π * Real.sqrt (2 * C * E1))
        < (cosh (2 * π * Real.sqrt (2 * C * E1))
          / sinh (2 * π * Real.sqrt (2 * C * E1)))
          * (2 * π * Real.sqrt (2 * C * E2)) :=
      mul_lt_mul_of_pos_left hxx hcoth1pos
    exact lt_trans step1 step2
  have hK : 0 < 4 * π ^ 2 * C := by
    have := pi_pos
    positivity
  have hbeta : betaExact C E2 < betaExact C E1 := by
    unfold betaExact
    exact mul_lt_mul_of_pos_left hquot hK
  refine ⟨hbeta, ?_⟩
  exact one_div_lt_one_div_of_lt (betaExact_pos C E2 hC (by linarith)) hbeta

/-- 主要項の逆転:E = 2π²C/β² では主要項のエントロピーは
S₀ + 4π²C/β であり、主要項の逆温度は β に戻る。仮定:C > 0、β > 0。 -/
theorem entropyLeading_at_energy_of_beta (S0 C β : ℝ)
    (hC : 0 < C) (hβ : 0 < β) :
    entropyLeading S0 C (2 * π ^ 2 * C / β ^ 2) = S0 + 4 * π ^ 2 * C / β ∧
      betaLeading C (2 * π ^ 2 * C / β ^ 2) = β := by
  have hsq : 2 * C * (2 * π ^ 2 * C / β ^ 2) = (2 * π * C / β) ^ 2 := by
    field_simp [hβ.ne'] <;> ring
  have hsqrt : Real.sqrt (2 * C * (2 * π ^ 2 * C / β ^ 2))
      = 2 * π * C / β := by
    rw [hsq, Real.sqrt_sq]
    have := pi_pos
    positivity
  constructor
  · unfold entropyLeading
    rw [hsqrt]
    field_simp [hβ.ne'] <;> ring
  · unfold betaLeading
    rw [hsqrt]
    field_simp [pi_ne_zero, hC.ne', hβ.ne']

/-- 主要項のエネルギー E(T) = 2π²CT² の微分（比熱）は 4π²CT > 0。
仮定:C > 0、T > 0。 -/
theorem leading_heat_capacity (C T : ℝ) (hC : 0 < C) (hT : 0 < T) :
    HasDerivAt (fun t => 2 * π ^ 2 * C * t ^ 2) (4 * π ^ 2 * C * T) T ∧
      0 < 4 * π ^ 2 * C * T := by
  constructor
  · have h := (hasDerivAt_pow 2 T).const_mul (2 * π ^ 2 * C)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  · have := pi_pos
    positivity

/-- 対数密度の評価。x > 0 で log x ≤ log sinh x ≤ x − log 2 であり、
さらに e^{−2x} ≤ 1/2 の範囲では x − 2log 2 ≤ log sinh x である。
低エネルギーでは左の評価、高エネルギーでは右の評価が主要項を与える。 -/
theorem log_sinh_bounds (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ Real.log (sinh x) ∧
      Real.log (sinh x) ≤ x - Real.log 2 ∧
      (Real.exp (-2 * x) ≤ 1 / 2 →
        x - 2 * Real.log 2 ≤ Real.log (sinh x)) := by
  have hsh : 0 < sinh x := Real.sinh_pos_iff.2 hx
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.log_le_log_iff hx hsh).2
      (Real.self_le_sinh_iff.2 hx.le)
  · have hle : sinh x ≤ Real.exp x / 2 := by
      rw [Real.sinh_eq]
      have := Real.exp_pos (-x)
      linarith
    have h := (Real.log_le_log_iff hsh (by positivity)).2 hle
    rwa [Real.log_div (Real.exp_ne_zero x) (by norm_num),
      Real.log_exp] at h
  · intro hsmall
    have hge : Real.exp x / 4 ≤ sinh x := by
      rw [Real.sinh_eq]
      have hprod : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add]
        ring_nf
      have hexp := Real.exp_pos x
      nlinarith [hprod, hsmall, hexp,
        mul_le_mul_of_nonneg_left hsmall hexp.le]
    have h := (Real.log_le_log_iff (by positivity) hsh).2 hge
    rw [Real.log_div (Real.exp_ne_zero x) (by norm_num),
      Real.log_exp] at h
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hlog4] at h
    exact h

/-! ### Jüttner 重みと Q 座標 -/

/-- Jüttner 重み e^{−β(E−m)}（E = √(m² + p²)、光速 1 の単位）。 -/
noncomputable def juttnerWeight (β m p : ℝ) : ℝ :=
  Real.exp (-β * (Real.sqrt (m ^ 2 + p ^ 2) - m))

/-- Maxwell 型の重み e^{−βp²/(2m)}。 -/
noncomputable def maxwellWeight (β m p : ℝ) : ℝ :=
  Real.exp (-β * (p ^ 2 / (2 * m)))

/-- Q 座標 Q = m/E（E = √(m² + p²)）。 -/
noncomputable def qCoord (m p : ℝ) : ℝ :=
  m / Real.sqrt (m ^ 2 + p ^ 2)

/-- Jüttner 重みは正であり、β ≥ 0、m > 0 では 1 以下である。 -/
theorem juttnerWeight_pos_le_one (β m p : ℝ) (hβ : 0 ≤ β) (hm : 0 < m) :
    0 < juttnerWeight β m p ∧ juttnerWeight β m p ≤ 1 := by
  unfold juttnerWeight
  refine ⟨Real.exp_pos _, ?_⟩
  have hE : m ≤ Real.sqrt (m ^ 2 + p ^ 2) := by
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ Real.sqrt (m ^ 2 + p ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
  have : -β * (Real.sqrt (m ^ 2 + p ^ 2) - m) ≤ 0 := by
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hE)]
  calc Real.exp (-β * (Real.sqrt (m ^ 2 + p ^ 2) - m))
      ≤ Real.exp 0 := Real.exp_le_exp.2 this
    _ = 1 := Real.exp_zero

/-- Maxwell 型との比較。β ≥ 0、m > 0、p² ≤ 8m² では
e^{−βp²/(2m)} ≤ Jüttner 重み ≤ e^{−β(p²/(2m) − p⁴/(8m³))}。 -/
theorem juttnerWeight_between_maxwell (β m p : ℝ)
    (hβ : 0 ≤ β) (hm : 0 < m) (hp : p ^ 2 ≤ 8 * m ^ 2) :
    maxwellWeight β m p ≤ juttnerWeight β m p ∧
      juttnerWeight β m p
        ≤ Real.exp (-β * (p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3))) := by
  have hbounds := CFT.Thermo.nr_bounds m p hm hp
  unfold juttnerWeight maxwellWeight
  constructor
  · apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hbounds.2)]
  · apply Real.exp_le_exp.2
    have h : p ^ 2 / (2 * m) - p ^ 4 / (8 * m ^ 3)
        ≤ Real.sqrt (m ^ 2 + p ^ 2) - m := by linarith [hbounds.1]
    nlinarith [mul_nonneg hβ (sub_nonneg.2 h)]

/-- c → ∞ の各点極限。E = √(m²c⁴ + p²c²) として
e^{−β(E−mc²)} → e^{−βp²/(2m)}（Maxwell 型）。仮定:m > 0。
規格化定数と測度は含めない。 -/
theorem juttner_c_limit (β m p : ℝ) (hm : 0 < m) :
    Tendsto (fun c : ℝ =>
        Real.exp (-β * (Real.sqrt (m ^ 2 * c ^ 4 + p ^ 2 * c ^ 2)
          - m * c ^ 2)))
      atTop (𝓝 (Real.exp (-β * (p ^ 2 / (2 * m))))) := by
  have hq : (Real.sqrt (p ^ 2 / m)) ^ 2 = p ^ 2 / m :=
    Real.sq_sqrt (by positivity)
  have h := CFT.FixThermo.juttner_to_maxwell β (Real.sqrt (p ^ 2 / m))
  have hM : Tendsto (fun c : ℝ => m * c ^ 2) atTop atTop :=
    (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num)).const_mul_atTop hm
  have hcomp := h.comp hM
  have hval : Real.exp (-β * ((Real.sqrt (p ^ 2 / m)) ^ 2 / 2))
      = Real.exp (-β * (p ^ 2 / (2 * m))) := by
    rw [hq]
    congr 1
    rw [div_div, mul_comm m 2]
  rw [hval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have e : (m * c ^ 2) ^ 2 + m * c ^ 2 * (Real.sqrt (p ^ 2 / m)) ^ 2
      = m ^ 2 * c ^ 4 + p ^ 2 * c ^ 2 := by
    rw [hq]
    have hm' : m ≠ 0 := hm.ne'
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [e]

/-- β → 0 で Jüttner 重みは 1 に近づく（m、p は固定）。 -/
theorem juttnerWeight_tendsto_one (m p : ℝ) :
    Tendsto (fun β : ℝ => juttnerWeight β m p) (𝓝 0) (𝓝 1) := by
  unfold juttnerWeight
  have hcont : Continuous (fun β : ℝ =>
      Real.exp (-β * (Real.sqrt (m ^ 2 + p ^ 2) - m))) :=
    Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
  simpa using hcont.tendsto (0 : ℝ)

/-- Q = m/E は (0, 1] に入り、p ≠ 0 では 1 より小さい。仮定:m > 0。 -/
theorem qCoord_mem (m p : ℝ) (hm : 0 < m) :
    0 < qCoord m p ∧ qCoord m p ≤ 1 ∧ (p ≠ 0 → qCoord m p < 1) := by
  have h := CFT.Thermo.q_coordinate m p hm
  refine ⟨h.1, h.2, ?_⟩
  intro hp
  unfold qCoord
  have hE : 0 < Real.sqrt (m ^ 2 + p ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  rw [div_lt_one hE]
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
    _ < Real.sqrt (m ^ 2 + p ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity)
          (by nlinarith [sq_pos_of_ne_zero hp])

/-- Q² + (p/E)² = 1（E = √(m² + p²)）。仮定:m > 0。 -/
theorem qCoord_sq_add (m p : ℝ) (hm : 0 < m) :
    qCoord m p ^ 2 + (p / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2 = 1 := by
  unfold qCoord
  have hE : Real.sqrt (m ^ 2 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq : Real.sqrt (m ^ 2 + p ^ 2) ^ 2 = m ^ 2 + p ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hE)]
  exact hsq.symm

/-- E = m/Q。仮定:m > 0。 -/
theorem energy_eq_m_div_qCoord (m p : ℝ) (hm : 0 < m) :
    Real.sqrt (m ^ 2 + p ^ 2) = m / qCoord m p := by
  unfold qCoord
  have hE : Real.sqrt (m ^ 2 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hm.ne', hE]

/-- Q は |p| について単調非増加である:
p₁² ≤ p₂² なら Q(m, p₂) ≤ Q(m, p₁)。仮定:m > 0。 -/
theorem qCoord_antitone_of_sq_le (m p1 p2 : ℝ) (hm : 0 < m)
    (h : p1 ^ 2 ≤ p2 ^ 2) :
    qCoord m p2 ≤ qCoord m p1 := by
  unfold qCoord
  have hE1 : 0 < Real.sqrt (m ^ 2 + p1 ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hE2 : 0 < Real.sqrt (m ^ 2 + p2 ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff hE2 hE1]
  have hs : Real.sqrt (m ^ 2 + p1 ^ 2) ≤ Real.sqrt (m ^ 2 + p2 ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hs hm.le]

/-- p → ∞ で Q = m/√(m² + p²) → 0。仮定:m > 0。 -/
theorem qCoord_tendsto_zero (m : ℝ) (hm : 0 < m) :
    Tendsto (fun p : ℝ => qCoord m p) atTop (𝓝 0) := by
  have hupper : Tendsto (fun p : ℝ => m / p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (qCoord_mem m p hm).1.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    unfold qCoord
    have hE : 0 < Real.sqrt (m ^ 2 + p ^ 2) :=
      Real.sqrt_pos.2 (by positivity)
    rw [div_le_div_iff hE hp]
    have hs : p ≤ Real.sqrt (m ^ 2 + p ^ 2) := by
      calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
        _ ≤ Real.sqrt (m ^ 2 + p ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])
    nlinarith [mul_le_mul_of_nonneg_left hs hm.le]

/-! ### 組立て -/

/-- 熱円上の Schwarzian 熱力学の組立て。
f(τ) = tan(πτ/β) の Schwarzian 微分は 2π²/β² であり、
β·C·(2π²/β²) = 2π²C/β は log Z の指数項に一致する。
log Z = S₀ + (3/2)log C − (3/2)log β + 2π²C/β の形を入力として、
E = −∂_β log Z、S = log Z + βE、比熱の正値性が出る。
log Z の形そのもの、C の同定、長い首で Schwarzian の前提が
成り立つことの同定は入力の側に残る。仮定:C > 0、β > 0。 -/
theorem ix14_schwarzian_thermo_assembly (S0 C β t : ℝ)
    (hC : 0 < C) (hβ : 0 < β) :
    schwarzianOfDerivs ((π / β) * (1 + t ^ 2))
        (2 * (π / β) ^ 2 * t * (1 + t ^ 2))
        (2 * (π / β) ^ 3 * (1 + t ^ 2) * (1 + 3 * t ^ 2))
      = 2 * (π / β) ^ 2 ∧
    β * (C * (2 * (π / β) ^ 2)) = 2 * π ^ 2 * C / β ∧
    HasDerivAt (CFT.JT.logZ S0 C)
      (-(3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2)) β ∧
    CFT.JT.logZ S0 C β + β * (3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2)
      = S0 + 4 * π ^ 2 * C * (1 / β) + 3 / 2 * Real.log (1 / β)
        + 3 / 2 * (1 + Real.log C) ∧
    0 < 3 / 2 + 4 * π ^ 2 * C * (1 / β) := by
  have hπβ : π / β ≠ 0 := div_ne_zero pi_ne_zero hβ.ne'
  refine ⟨schwarzian_tan_data (π / β) t hπβ, by field_simp [hβ.ne'] <;> ring,
    CFT.JT.schwarzian_energy S0 C β hβ,
    CFT.JT.schwarzian_entropy S0 C β hβ, ?_⟩
  have h := CFT.JT.schwarzian_heat_capacity C (1 / β) hC
    (one_div_pos.mpr hβ)
  exact h.2

/-- 状態密度の熱力学の組立て。ρ(E) = A sinh(2π√(2CE))（A > 0）を
入力として、log ρ の微分は比例定数によらず厳密な逆温度に等しく、
主要項との比較、逆温度の単調性、Laplace 変換の鞍点指数
(2π√(2C))²/(4β) = 2π²C/β が出る。密度の形そのもの、その Laplace
変換が分配関数になること、C の同定は入力の側に残る。
仮定:A > 0、C > 0、E > 0、β ≠ 0。 -/
theorem ix29_density_thermo_assembly (A C E β : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hE : 0 < E) (hβ : β ≠ 0) :
    HasDerivAt (fun e => Real.log (A * schwarzianDensity C e))
        (betaExact C E) E ∧
    betaLeading C E ≤ betaExact C E ∧
    (∀ E2 : ℝ, E < E2 → betaExact C E2 < betaExact C E) ∧
    (2 * π * Real.sqrt (2 * C)) ^ 2 / (4 * β) = 2 * π ^ 2 * C / β := by
  have hderiv : HasDerivAt (fun e => Real.log (A * schwarzianDensity C e))
      (betaExact C E) E := by
    have hbase := (entropyExact_hasDerivAt C E hC hE).const_add
      (Real.log A)
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hE] with e he
    unfold entropyExact
    rw [Real.log_mul hA.ne' (density_pos C e hC he).ne']
  refine ⟨hderiv, (betaExact_ge_leading C E hC hE).1, ?_,
    CFT.Thermo.laplace_exponent C β hC.le hβ⟩
  intro E2 hE2
  exact (betaExact_strictAnti_pairwise C E E2 hC hE hE2).1

/-- Jüttner 分布の非相対論極限の組立て。c → ∞ の各点極限、
Q 座標の範囲と恒等式、規格化定数 Z(c) → Zlim ≠ 0 を仮定した
規格化された重みの極限を合わせる。Z の収束そのもの、不変測度と
Bessel 関数による規格化の同定は入力の側に残る。仮定:m > 0。 -/
theorem ix27_juttner_assembly (β m p : ℝ) (hm : 0 < m) :
    Tendsto (fun c : ℝ =>
        Real.exp (-β * (Real.sqrt (m ^ 2 * c ^ 4 + p ^ 2 * c ^ 2)
          - m * c ^ 2)))
      atTop (𝓝 (Real.exp (-β * (p ^ 2 / (2 * m))))) ∧
    (0 < qCoord m p ∧ qCoord m p ≤ 1) ∧
    qCoord m p ^ 2 + (p / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2 = 1 ∧
    Real.sqrt (m ^ 2 + p ^ 2) = m / qCoord m p ∧
    (∀ (Z : ℝ → ℝ) (Zlim : ℝ), Zlim ≠ 0 →
      Tendsto Z atTop (𝓝 Zlim) →
      Tendsto (fun c : ℝ =>
          Real.exp (-β * (Real.sqrt (m ^ 2 * c ^ 4 + p ^ 2 * c ^ 2)
            - m * c ^ 2)) / Z c)
        atTop (𝓝 (Real.exp (-β * (p ^ 2 / (2 * m))) / Zlim))) := by
  have hlim := juttner_c_limit β m p hm
  refine ⟨hlim, ⟨(qCoord_mem m p hm).1, (qCoord_mem m p hm).2.1⟩,
    qCoord_sq_add m p hm, energy_eq_m_div_qCoord m p hm, ?_⟩
  intro Z Zlim hZlim hZ
  exact hlim.div hZ hZlim

end CFT.SchwarzianThermoJuttnerCore
