/-
  IX.14 の見出し：長い首（L/ℓ ≫ 1）の Schwarzian の熱力学。

  `ix14_headline`（G₂ = G/(4π)、φ₀ = ℓ²、磁荷は r₊r₋ = ℓ² で固定、W = 0）：
  1. 4 次元の作用を縮約した密度 ΦR₂ + (∇Φ)²/(2Φ) + U(Φ)、U = 2 − 2ℓ²/Φ（IX.10）で Φ = ℓ² + λφ とおくと、
     λ の 0 次は ℓ²R₂、1 次は φ(R₂ + 2/ℓ²)：JT の作用の密度。
  2. 円周の取り直し θ ごとに、長さ β/ε の閉じた境界の曲線の族があり、JT の作用は ε → 0 で
     −I → πℓ²/G + (φ_r/2G)∫₀^β Sch(tan(θ/2)) du。円では πℓ²/G + 2π²C/β、C = φ_r/(2G)。
  3. 4 次元の極限に近いブラックホール（r₊ = ℓ + δ）の S − πℓ²/G と M − ℓ/G の主要項は 4π²CT、2π²CT²、C = ℓ³/G。
     首の極限の円板での境界の値 φ_b ε → 2ℓ³ = φ_r から出る C = φ_r/(2G) と同じ。
  4. 首の半分の長さ L = ∫_{u_c}^{π/2} ℓ du/sin u なら sin u_c = 1/cosh(L/ℓ)。β/(2π sinh(L/ℓ)) → 0⁺（L → ∞）。
     円板の半径 ρ_b = L/ℓ の境界ではこの値が ε になる（`long_neck` の前半）。
  5. Z(β) = e^{S₀}Z_s(C, β)。Z_s は、古典の Schwarzian の H = (p² + e^x)/(2C) を量子化した分配関数（IX.29、`CFT.SchwEigen.Zs`）。
     log Z = S₀ + (3/2)log C − (3/2)log β + 2π²C/β + 定数、E(β) = −∂_β log Z = 3/(2β) + 2π²C/β²、
     S(T) = S₀ + 4π²CT + (3/2)log T + 定数、T S′(T) = 3/2 + 4π²CT > 0。ħ log Z_s(C/ħ, β) → 2π²C/β（ħ → 0⁺）で、2 の円の値から S₀ の項を除いたものと同じ。
  「対称な dilaton = 永遠のブラックホール」は `NeckEternal`（`neck_embed`・`neck_cover`・`regions`）と `rn_neck_limit`。

  範囲と断り：
  * log Z は、Schwarzian の古典論を量子化した理論で定義する。経路積分が 1 ループで厳密なことは使わず、主張もしない。
    e^{S₀} を掛けることは、2 の作用の定数項による定義。Z_s の定数は IX.29 の規格化による。
  * K − 1 の「−1」は発散を消すために足す項。4 次元の境界項（GHY）と縮約の全微分が 2∮ΦK にまとまることは、ここでは示していない。
  * 1 の展開は計量を固定した各点の式。首の極限 λ → 0 を先にとり、そのあと ε → 0 とする（境界の r² の変化が ℓ² より十分小さい範囲）。
  * E は M₀ = ℓ/G から測る。S = 面積/4G と T = f′(r₊)/(4π) は、台帳の IX.13・IX.21 の意味で使う。
  * Schwarzian 以外の揺らぎ（S² の回転、W の不安定な方向、物質）は含まない。(3/2)log T の係数は、この理論の中での値。
  * 境界の条件（各時刻の速さ 1/ε、φ_b = φ_r/ε）は、首の外側が与える条件として置く。首の接合がこの条件をみたすことを導いてはいない。
    接合 u = u_c と円板の境界 ρ_b = L/ℓ の対応は、時間対称な切り口だけのもの。大域座標では対称な dilaton は B cos τ/sin u で、
    u = u_c の線の上では時刻とともに変わる。外側の解との接続は含まない。
  * 2 の円板の中の φ と境界の値 φ_b は独立な引数で、一般の θ は dilaton の方程式を課さない経路。5 の C、S₀ に 2・3 の値を入れるときは
    φ_r > 0 が要る（C > 0）。RN の計量が Einstein–Yang–Mills の解であることと M の式は、ここでは定義として使う。
  * Z_s は IX.29 と同じ意味：Tr e^{−βH} ではなく、熱核にあたる積分を ψ₀² で割った極限。保存量 P > 0 を固定した理論で、固有関数の完全性は
    示していない。これを JT の円板の分配関数と読むことは型の外で、`semiclassical` は指数の主要項が一致することだけを示す。
-/
import CFT.Quantum.NeckEternal
import CFT.Quantum.SchwarzianDensityHeadline
import CFT.Quantum.JTFromReduction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace CFT.LongNeck

open Real Filter Topology CFT.SchwBdy CFT.SchwDisk CFT.SchwClassical CFT.SchwEigen CFT.NeckBH

/-! ### 作用の密度の展開 -/

/-- Φ = ℓ² + λφ での展開。dφ は (∇φ)²、R は R₂ -/
theorem density_expansion {l : ℝ} (hl : l ≠ 0) (φ dφ R : ℝ) :
    (l ^ 2 + 0 * φ) * R + 0 ^ 2 * dφ / (2 * (l ^ 2 + 0 * φ)) + (2 - 2 * l ^ 2 / (l ^ 2 + 0 * φ)) = l ^ 2 * R ∧
    HasDerivAt (fun lam => (l ^ 2 + lam * φ) * R + lam ^ 2 * dφ / (2 * (l ^ 2 + lam * φ)) + (2 - 2 * l ^ 2 / (l ^ 2 + lam * φ)))
      (φ * (R + 2 / l ^ 2)) 0 := by
  have l2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have p : HasDerivAt (fun lam : ℝ => l ^ 2 + lam * φ) φ 0 := (((hasDerivAt_id (0 : ℝ)).mul_const φ).const_add (l ^ 2)).congr_deriv (one_mul φ)
  have n1 : l ^ 2 + 0 * φ ≠ 0 := by simpa using hl
  have n2 : 2 * (l ^ 2 + 0 * φ) ≠ 0 := mul_ne_zero two_ne_zero n1
  constructor
  · simp only [zero_mul, add_zero]
    field_simp
  · have a := p.mul_const R
    have b := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const dφ).div (p.const_mul 2) n2
    have c := ((hasDerivAt_const (0 : ℝ) (2 * l ^ 2)).div p n1).const_sub 2
    refine ((a.add b).add c).congr_deriv ?_
    simp only [zero_mul, add_zero]
    field_simp
    ring

/-! ### 分配関数 -/

/-- 規格化による定数（定義） -/
noncomputable def kZ : ℝ := Real.log 4 + Real.log 2 / 2 - Real.log π / 2

theorem log_Zs {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    Real.log (Zs C β) = 3 / 2 * Real.log C - 3 / 2 * Real.log β + 2 * π ^ 2 * C / β + kZ := by
  have p := Real.pi_pos
  have hs : Real.log (√(2 * C)) = (Real.log 2 + Real.log C) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul two_ne_zero hC.ne']
  have ht : Real.log (√(π / β)) = (Real.log π - Real.log β) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_div p.ne' hβ.ne']
  have n1 : √(2 * C) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have n2 : √(π / β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [(partition hC hβ).2.1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) n2, Real.log_div (by positivity) hβ.ne', Real.log_mul p.ne' n1, Real.log_exp,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hC.ne', Real.log_pow, hs, ht]
  unfold kZ
  push_cast
  ring

theorem Zs_pos {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) : 0 < Zs C β := by
  have p := Real.pi_pos
  rw [(partition hC hβ).2.1]
  have n1 : 0 < √(2 * C) := Real.sqrt_pos.mpr (by positivity)
  have n2 : 0 < √(π / β) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- log(e^{S₀}Z_s) は、既存の `logZ` と定数 kZ だけ違う -/
theorem log_Z {C β : ℝ} (S0 : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    Real.log (rexp S0 * Zs C β) = S0 + 3 / 2 * Real.log C - 3 / 2 * Real.log β + 2 * π ^ 2 * C / β + kZ := by
  rw [Real.log_mul (Real.exp_pos _).ne' (Zs_pos hC hβ).ne', Real.log_exp, log_Zs hC hβ]
  ring

/-- E(β) = −∂_β log Z = 3/(2β) + 2π²C/β² -/
theorem energy_Z {C β : ℝ} (S0 : ℝ) (hC : 0 < C) (hβ : 0 < β) :
    HasDerivAt (fun b => Real.log (rexp S0 * Zs C b)) (-(3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2)) β := by
  have hb := hβ.ne'
  have h := (((((Real.hasDerivAt_log hb).const_mul (3 / 2)).const_sub (S0 + 3 / 2 * Real.log C)).add
    ((hasDerivAt_inv hb).const_mul (2 * π ^ 2 * C))).add_const kZ)
  have e : (fun b => Real.log (rexp S0 * Zs C b)) =ᶠ[𝓝 β] fun b => S0 + 3 / 2 * Real.log C - 3 / 2 * Real.log b + 2 * π ^ 2 * C * b⁻¹ + kZ := by
    filter_upwards [eventually_gt_nhds hβ] with b hb
    rw [log_Z S0 hC hb, div_eq_mul_inv (2 * π ^ 2 * C) b]
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  field_simp
  ring

/-- S(T) = log Z + βE、β = 1/T（定義） -/
noncomputable def Sq (S0 C T : ℝ) : ℝ := Real.log (rexp S0 * Zs C (1 / T)) + 1 / T * (3 / (2 * (1 / T)) + 2 * π ^ 2 * C / (1 / T) ^ 2)

theorem Sq_eq {C T : ℝ} (S0 : ℝ) (hC : 0 < C) (hT : 0 < T) :
    Sq S0 C T = S0 + 4 * π ^ 2 * C * T + 3 / 2 * Real.log T + (3 / 2 * (1 + Real.log C) + kZ) := by
  unfold Sq
  rw [log_Z S0 hC (one_div_pos.mpr hT), one_div, Real.log_inv]
  have := hT.ne'
  field_simp
  ring

/-- T S′(T) = 3/2 + 4π²CT > 0 -/
theorem Sq_deriv {C T : ℝ} (S0 : ℝ) (hC : 0 < C) (hT : 0 < T) :
    HasDerivAt (Sq S0 C) ((3 / 2 + 4 * π ^ 2 * C * T) / T) T ∧ 0 < 3 / 2 + 4 * π ^ 2 * C * T := by
  have p := Real.pi_pos
  refine ⟨?_, by positivity⟩
  have h := ((((hasDerivAt_id T).const_mul (4 * π ^ 2 * C)).const_add S0).add ((Real.hasDerivAt_log hT.ne').const_mul (3 / 2))).add_const
    (3 / 2 * (1 + Real.log C) + kZ)
  have e : Sq S0 C =ᶠ[𝓝 T] fun t => S0 + 4 * π ^ 2 * C * id t + 3 / 2 * Real.log t + (3 / 2 * (1 + Real.log C) + kZ) := by
    filter_upwards [eventually_gt_nhds hT] with t ht using Sq_eq S0 hC ht
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  have := hT.ne'
  field_simp
  ring

/-- ħ log Z_s(C/ħ, β) → 2π²C/β（β は Euclid の時刻の周期） -/
theorem semiclassical {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    Tendsto (fun h => h * Real.log (Zs (C / h) β)) (𝓝[>] 0) (𝓝 (2 * π ^ 2 * C / β)) := by
  have c : Continuous fun h : ℝ => h * (3 / 2 * Real.log C - 3 / 2 * Real.log β + kZ) - 3 / 2 * (h * Real.log h) + 2 * π ^ 2 * C / β :=
    ((continuous_id.mul continuous_const).sub (continuous_const.mul Real.continuous_mul_log)).add continuous_const
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [zero_mul, mul_zero, sub_zero, zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : (0 : ℝ) < h := hh
  rw [log_Zs (div_pos hC h0) hβ, Real.log_div hC.ne' h0.ne']
  have := h0.ne'
  field_simp
  ring

/-! ### 見出し -/

/-- 長い首の Schwarzian の熱力学 -/
theorem ix14_headline {G l : ℝ} (hG : 0 < G) (hl : 0 < l) :
    -- 1. 縮約した 4 次元の作用の密度の展開
    (∀ φ dφ R : ℝ,
      (l ^ 2 + 0 * φ) * R + 0 ^ 2 * dφ / (2 * (l ^ 2 + 0 * φ)) + (2 - 2 * l ^ 2 / (l ^ 2 + 0 * φ)) = l ^ 2 * R ∧
      HasDerivAt (fun lam => (l ^ 2 + lam * φ) * R + lam ^ 2 * dφ / (2 * (l ^ 2 + lam * φ)) + (2 - 2 * l ^ 2 / (l ^ 2 + lam * φ)))
        (φ * (R + 2 / l ^ 2)) 0)
    -- 2. 円周の取り直しと、JT の作用の極限
    ∧ (∀ (β φr : ℝ) (σ σ1 σ2 θ : ℝ → ℝ), 0 < β → (∀ t, HasDerivAt σ (σ1 t) t) → (∀ t, HasDerivAt σ1 (σ2 t) t) → Continuous σ2 →
        (∀ t, HasDerivAt θ (rexp (σ t)) t) → (∀ u, θ (u + β) = θ u + 2 * π) →
        ∃ γ : ℝ → ℝ → Fin 2 → ℝ,
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ u, γ ε (u + β) 0 = γ ε u 0 + 2 * π ∧ γ ε (u + β) 1 = γ ε u 1) ∧
            (∀ u, 0 < vel (γ ε) u 0) ∧ (∀ u, 0 < γ ε u 1) ∧ (∀ u, √(gIp dg (γ ε u) (vel (γ ε) u) (vel (γ ε) u)) = 1 / ε)) ∧
          (∀ u, Tendsto (fun ε => γ ε u 0) (𝓝[>] 0) (𝓝 (θ u))) ∧
          ∀ φ : (Fin 2 → ℝ) → ℝ, Tendsto (fun ε => mI (G / (4 * π)) (l ^ 2) (φr / ε) φ β (γ ε)) (𝓝[>] 0)
            (𝓝 (π * l ^ 2 / G + φr / (2 * G) * ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u)))
    ∧ (∀ β φr : ℝ, 0 < β → ∀ φ : (Fin 2 → ℝ) → ℝ,
        Tendsto (fun ε => mI (G / (4 * π)) (l ^ 2) (φr / ε) φ β (curve (fun t => 2 * π / β * t) (fun _ => arsinh (β / (2 * π * ε))))) (𝓝[>] 0)
          (𝓝 (π * l ^ 2 / G + 2 * π ^ 2 * (φr / (2 * G)) / β)))
    -- 3. 4 次元のブラックホールの熱力学と C = ℓ³/G
    ∧ (Tendsto (fun δ => TRN l (l + δ)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ => (SRN G (l + δ) - π * l ^ 2 / G) / TRN l (l + δ)) (𝓝[>] 0) (𝓝 (4 * π ^ 2 * (l ^ 3 / G))) ∧
        Tendsto (fun δ => (MRN G l (l + δ) - l / G) / TRN l (l + δ) ^ 2) (𝓝[>] 0) (𝓝 (2 * π ^ 2 * (l ^ 3 / G))) ∧
        (∀ x0 : ℝ, 0 < x0 → Tendsto (fun ε => 2 * l * x0 * cosh (arsinh (2 * π * l ^ 2 / x0 / (2 * π * ε))) * ε) (𝓝[>] 0) (𝓝 (2 * l ^ 3))) ∧
        2 * l ^ 3 / (2 * G) = l ^ 3 / G)
    -- 4. 接合の位置と長い首
    ∧ (∀ uc L : ℝ, 0 < uc → uc ≤ π / 2 → L = ∫ u in uc..(π / 2), l / sin u → sin uc = 1 / cosh (L / l))
    ∧ (∀ β : ℝ, 0 < β → Tendsto (fun L => β / (2 * π * sinh (L / l))) atTop (𝓝[>] 0))
    -- 5. 分配関数、エネルギー、エントロピー
    ∧ (∀ C S0 β : ℝ, 0 < C → 0 < β →
        Real.log (rexp S0 * Zs C β) = S0 + 3 / 2 * Real.log C - 3 / 2 * Real.log β + 2 * π ^ 2 * C / β + kZ ∧
        HasDerivAt (fun b => Real.log (rexp S0 * Zs C b)) (-(3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2)) β ∧
        Tendsto (fun h => h * Real.log (Zs (C / h) β)) (𝓝[>] 0) (𝓝 (2 * π ^ 2 * C / β)))
    ∧ (∀ C S0 T : ℝ, 0 < C → 0 < T →
        Sq S0 C T = S0 + 4 * π ^ 2 * C * T + 3 / 2 * Real.log T + (3 / 2 * (1 + Real.log C) + kZ) ∧
        HasDerivAt (Sq S0 C) ((3 / 2 + 4 * π ^ 2 * C * T) / T) T ∧ 0 < 3 / 2 + 4 * π ^ 2 * C * T) := by
  have hG' := hG.ne'
  have g2 : G / (4 * π) ≠ 0 := (div_pos hG (by have := Real.pi_pos; positivity)).ne'
  obtain ⟨t1, t2, t3⟩ := rn_schwarzian hG' hl
  refine ⟨fun φ dφ R => density_expansion hl.ne' φ dφ R, ?_, ?_, ⟨t1, t2, t3, fun x0 h => boundary_coupling hl h, (coupling_value hG' 0).2.2⟩,
    fun uc L h0 h1 hL => (junction_from_length hl.ne' h0 h1 hL).2, fun β hβ => (long_neck hl hβ).2,
    fun C S0 β hC hβ => ⟨log_Z S0 hC hβ, energy_Z S0 hC hβ, semiclassical hC hβ⟩,
    fun C S0 T hC hT => ⟨Sq_eq S0 hC hT, Sq_deriv S0 hC hT⟩⟩
  · intro β φr σ σ1 σ2 θ hβ h0 h1 h2 hθ hw
    obtain ⟨γ, a, b, c⟩ := schwarzian_from_disk hβ g2 (l ^ 2) φr h0 h1 h2 hθ hw
    refine ⟨γ, a.mono fun ε h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, b, fun φ => ?_⟩
    have := c φ
    rwa [(coupling_value hG' φr).1, (coupling_value (l := l) hG' φr).2.1] at this
  · intro β φr hβ φ
    have := (circle_action hβ g2 (l ^ 2) φr).2 φ
    rwa [(coupling_value hG' φr).1, (coupling_value (l := l) hG' φr).2.1] at this

end CFT.LongNeck
