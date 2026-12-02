/-
  G3: 古典理論の極限の鎖 (2026-11-24)

  命題帳 G3:「G2 の作用から極限を取って、ニュートン・特殊相対論・マクスウェル・
  一般相対論が出ることを一本の定理の列として並べる」への草稿。

  足場の棚卸し (実際に読んだモジュールと定理):
  * 特殊相対論: `CFT.SpecialRel` (SpecialRelativityLaws.lean)
    `mass_shell`, `boost_interval`, `velocity_addition`,
    `velocity_addition_gamma`, `em_invariant_dot`, `em_invariant_sq`。
  * 古典力学: `CFT.Mechanics` (ClassicalMechanicsLaws.lean)
    `oscillator_energy`, `kepler_angular_momentum`, `kepler_energy`,
    `kepler_lrl_x/y`, `kepler_orbit`, `rigid_energy`。
  * 線形化重力・Newton 極限: `CFT.LinGrav` (LinearizedGravity.lean)
    `ric_gauge`, `lin_bianchi`, `matter_conservation`, `G_harmonic`,
    `G_lorenz_gauge`, `gw_vacuum`, `newton_G00`, `newton_poisson`,
    `newton_christoffel`。
  * Maxwell (双四元数形): `CFT.FueterBridge` (FueterFamousEquations.lean)
    `maxwell_biquaternion`, `maxwell_single_equation`, `em_square`,
    `mass_shell_biquaternion`, `box_bridge`, `lorenz_gauge_fueter`。
  * Maxwell (作用から): `CFT.Classical` (MaxwellFromAction.lean)
    `first_variation`, `gauss`, `ampere`, `bianchi_div`, `faraday`,
    `charge_conservation`。
  * 非線形 Einstein (作用から): `CFT.CartanEinstein` (CartanEinstein.lean)
    `cartan_einstein`, `first_variation`, `einstein_iff_stationary`,
    `einstein_with_matter`。
  * 有名方程式の点検: `CFT.FAM` (FamousEquationsCheck.lean)
    `fam_schw_T` (T = 1/(8πM)), `fam_extremal_T`, `fam_first_law`,
    `fam_birkhoff_u`, `fam_rn_mass`。

  正直な区別 (この草稿の立場):
  * 「導出済み」: 足場の定理をそのまま適用して得られる段
    (Einstein 線形化 → Poisson、測地線 → Newton、Lorenz ゲージ → 重力波、
    Maxwell 方程式 → 双四元数 1 本の式、作用の停留 → Einstein 方程式)。
  * 「対応の記録」: 極限操作そのもの (c → ∞ の極限、場の再定義) は
    Lean の極限としては形式化されておらず、係数の一致を代数恒等式として
    記録する段 (γ の展開係数、速度合成のガリレイ形、YM の可換極限)。
    解析的な極限 (Filter.Tendsto) への格上げは残件。
  * sympy 照合 (2026-11-24): γ = (1 − v²/c²)^(−1/2) の v² 係数は 1/2、
    (γ − 1)mc² の主係数は m v²/2、速度合成 (v₁+v₂)/(1+v₁v₂/c²) は
    1/c² 補正つきで v₁+v₂ に近づく、8k/2 = 4k (Poisson 係数)、
    可換子 [A_μ, A_ν] = 0 (可換極限)、F′(2M)/4π = 1/(8πM)。
-/
import CFT.Foundations.SpecialRelativityLaws
import CFT.Foundations.ClassicalMechanicsLaws
import CFT.Foundations.LinearizedGravity
import CFT.Foundations.FueterFamousEquations
import CFT.Foundations.CartanEinstein
import CFT.Unification.MaxwellFromAction
import CFT.Unification.FamousEquationsCheck
import Mathlib.Tactic

namespace CFT.G3

/-! ### 第 1 段: 特殊相対論 → Newton 力学 (c → ∞、対応の記録 + 係数一致) -/

section Relativity

variable {S : Type*} [Field S]

/-- γ の恒等式 γ²(1 − v²) = 1 から γ² − 1 = γ²v² (c = 1 単位)。
    v → 0 で相対論的補正 γ² − 1 が消えることの代数的な中身。 -/
theorem gamma_sq_sub_one (γ v : S) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    γ ^ 2 - 1 = γ ^ 2 * v ^ 2 := by
  linear_combination hγ

/-- 静止 (v = 0) では γ² = 1: Lorentz 因子の非相対論的値。 -/
theorem gamma_at_rest (γ v : S) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (hv : v = 0) :
    γ ^ 2 = 1 := by
  rw [hv] at hγ
  simpa using hγ

/-- 静止エネルギー: 質量殻 `mass_shell` で空間運動量 0 と置くと (m u₀)² = m²、
    すなわち E² = m² (E = mc² の二乗の形)。足場定理の適用で導出済み。 -/
theorem rest_energy (m u0 : S) (hu : -u0 ^ 2 = -1) : (m * u0) ^ 2 = m ^ 2 := by
  have h := CFT.SpecialRel.mass_shell m u0 0 0 0 (by simpa using hu)
  simpa using h

/-- 速度合成のガリレイ形 (対応の記録): 補正因子 ε = 1/c² を 0 と置くと
    (v₁ + v₂)/(1 + v₁v₂ε) = v₁ + v₂。 -/
theorem velocity_addition_galilean (v1 v2 ε : S) (hε : ε = 0) :
    (v1 + v2) / (1 + v1 * v2 * ε) = v1 + v2 := by
  rw [hε]
  simp

/-- 速度合成の補正因子の恒等式: (1 + v₁v₂ε) · V = v₁ + v₂
    (V は相対論的な合成速度)。ε = 1/c² のとき sympy の展開
    V = v₁ + v₂ − (v₁²v₂ + v₁v₂²)/c² + … と整合する。 -/
theorem velocity_addition_factor (v1 v2 ε : S) (h : (1 : S) + v1 * v2 * ε ≠ 0) :
    (1 + v1 * v2 * ε) * ((v1 + v2) / (1 + v1 * v2 * ε)) = v1 + v2 := by
  rw [mul_comm]
  exact div_mul_cancel₀ _ h

/-- Lorentz ブーストの時間成分のガリレイ形 (対応の記録):
    ε = 1/c² = 0、γ = 1 では γ(t − v x ε) = t (絶対時間)。 -/
theorem boost_time_galilean (γ v t x ε : S) (hγ : γ = 1) (hε : ε = 0) :
    γ * (t - v * x * ε) = t := by
  rw [hγ, hε]
  simp

end Relativity

/-! ### 第 2 段: Newton 力学そのもの (足場の保存則) -/

section Mechanics

variable {S : Type*} [Field S] [CharZero S]
variable (d : Derivation ℤ S S)

/-- 調和振動子 (Newton の運動方程式 ẍ = −ω²x) のエネルギー保存。
    足場 `CFT.Mechanics.oscillator_energy` の適用。 -/
theorem oscillator_conservation (x v ω : S) (hx : d x = v) (hv : d v = -(ω ^ 2 * x))
    (hω : d ω = 0) : d (v * v + ω * ω * (x * x)) = 0 :=
  CFT.Mechanics.oscillator_energy d x v ω hx hv hω

/-- Kepler 問題の角運動量保存 (Kepler 第 2 法則)。
    足場 `CFT.Mechanics.kepler_angular_momentum` の適用。 -/
theorem kepler_second_law (x y vx vy ri k : S)
    (h : CFT.Mechanics.KeplerMotion d x y vx vy ri k) :
    d (x * vy - y * vx) = 0 :=
  CFT.Mechanics.kepler_angular_momentum d x y vx vy ri k h

end Mechanics

/-! ### 第 3 段: 一般相対論 → 線形化 → Newton 重力・重力波 (導出済み) -/

section Gravity

variable {S : Type*} [Field S] [CharZero S]
variable (D : Fin 4 → Derivation ℤ S S)

/-- 弱場・静的極限: 線形化 Einstein 方程式 G₀₀ = 8kρ から Poisson 方程式
    ΔΦ = 4kρ (k = πG_N)。係数 8/2 = 4 は `newton_G00` の G₀₀ = 2ΔΦ による。
    足場 `CFT.LinGrav.newton_poisson` の適用で導出済み。 -/
theorem einstein_to_poisson (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) (Φ ρ k : S)
    (hst : D 0 Φ = 0) (hE : CFT.LinGrav.Gt D (CFT.LinGrav.hN Φ) 0 0 = 8 * k * ρ) :
    CFT.LinGrav.lap D Φ = 4 * k * ρ :=
  CFT.LinGrav.newton_poisson D hc Φ ρ k hst hE

/-- Poisson 係数の照合: 8kρ の半分は 4kρ (sympy でも 8k/2 = 4k を確認)。 -/
theorem poisson_coefficient (k ρ : S) : (8 * k * ρ) / 2 = 4 * k * ρ := by ring

/-- 測地線 → Newton の運動方程式: 静的な弱い場で Γⁱ₀₀ = ∂ᵢΦ、
    測地線の式 ẍⁱ = −Γⁱ₀₀ が ẍ = −∇Φ になる。
    足場 `CFT.LinGrav.newton_christoffel` の適用で導出済み。 -/
theorem geodesic_to_newton (Φ : S) (i : Fin 4) (hi : i ≠ 0) :
    CFT.LinGrav.Γlin D (CFT.LinGrav.hN Φ) i 0 0 = D i Φ :=
  CFT.LinGrav.newton_christoffel D Φ i hi

/-- 重力波 (順方向): Lorenz ゲージで □h̄ = 0 なら真空 Einstein 方程式 G = 0。
    足場 `CFT.LinGrav.gw_vacuum` の適用で導出済み。 -/
theorem wave_to_vacuum (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (h : Fin 4 → Fin 4 → S) (hL : ∀ ν, CFT.LinGrav.Lg D h ν = 0)
    (hbox : ∀ μ ν, CFT.LinGrav.box D (CFT.LinGrav.hbar h μ ν) = 0) (μ ν : Fin 4) :
    CFT.LinGrav.Gt D h μ ν = 0 :=
  CFT.LinGrav.gw_vacuum D h hc hL hbox μ ν

/-- 重力波 (逆方向): Lorenz ゲージで真空 Einstein 方程式 G = 0 なら □h̄ = 0。
    `G_lorenz_gauge` の G = −½□h̄ から係数 −½ を消して得る。 -/
theorem vacuum_to_wave (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (h : Fin 4 → Fin 4 → S) (hL : ∀ ν, CFT.LinGrav.Lg D h ν = 0)
    (hG : ∀ μ ν, CFT.LinGrav.Gt D h μ ν = 0) (μ ν : Fin 4) :
    CFT.LinGrav.box D (CFT.LinGrav.hbar h μ ν) = 0 := by
  have hg := CFT.LinGrav.G_lorenz_gauge D h hc hL μ ν
  rw [hG μ ν] at hg
  linear_combination (2 : S) * hg

/-- 線形化 Bianchi 恒等式 → 物質の保存則 ∂^μ T_μν = 0。
    足場 `CFT.LinGrav.matter_conservation` の適用で導出済み。 -/
theorem einstein_implies_conservation (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (h : Fin 4 → Fin 4 → S) (hs : ∀ μ ν, h μ ν = h ν μ)
    (T : Fin 4 → Fin 4 → S) (κ : S) (hκ : κ ≠ 0) (hκc : ∀ μ, D μ κ = 0)
    (hE : ∀ μ ν, CFT.LinGrav.Gt D h μ ν = κ * T μ ν) (ν : Fin 4) :
    ∑ μ, CFT.LinGrav.eta μ * D μ (T μ ν) = 0 :=
  CFT.LinGrav.matter_conservation D h hc hs T κ hκ hκc hE ν

end Gravity

/-! ### 第 4 段: Yang–Mills → Maxwell (平坦・可換極限、対応の記録 + 導出) -/

section Maxwell

variable {S : Type*} [Field S] [CharZero S]

/-- 可換極限の係数一致: 可換環では交換子 A_μA_ν − A_νA_μ = 0 なので、
    YM の場の強さ F = ∂A − ∂A + g[A, A] の非線形項は消え、
    Maxwell の F = ∂_μA_ν − ∂_νA_μ に帰着する (方程式レベルの対応の記録)。 -/
theorem ym_abelian_reduction (g dAμν dAνμ Aμ Aν : S) :
    (dAμν - dAνμ) + g * (Aμ * Aν - Aν * Aμ) = dAμν - dAνμ := by ring

/-- Maxwell 方程式 (源あり) ⇒ 双四元数 1 本の式 D F = −(Iρ + j)。
    足場 `CFT.FueterBridge.maxwell_single_equation` の適用で導出済み。
    これが「平坦極限で YM → Maxwell」の先の、Maxwell 方程式そのものの
    幾何学的な姿である。 -/
theorem maxwell_as_single_fueter_equation {R : Type*} [CommRing R]
    (d : Fin 4 → Derivation ℤ R R) (I : R) (hI : I * I = -1) (hdI : ∀ a, d a I = 0)
    (E B j : Fin 4 → R) (ρ : R)
    (gaussE : d 1 (E 1) + d 2 (E 2) + d 3 (E 3) = ρ)
    (gaussB : d 1 (B 1) + d 2 (B 2) + d 3 (B 3) = 0)
    (ampere1 : d 2 (B 3) - d 3 (B 2) - d 0 (E 1) = j 1)
    (ampere2 : d 3 (B 1) - d 1 (B 3) - d 0 (E 2) = j 2)
    (ampere3 : d 1 (B 2) - d 2 (B 1) - d 0 (E 3) = j 3)
    (faraday1 : d 2 (E 3) - d 3 (E 2) + d 0 (B 1) = 0)
    (faraday2 : d 3 (E 1) - d 1 (E 3) + d 0 (B 2) = 0)
    (faraday3 : d 1 (E 2) - d 2 (E 1) + d 0 (B 3) = 0) :
    CFT.Operators.DB d I (CFT.FueterBridge.vecQ (fun a => E a + I * B a))
      = ⟨-(I * ρ), -(j 1), -(j 2), -(j 3)⟩ :=
  CFT.FueterBridge.maxwell_single_equation d I hI hdI E B j ρ
    gaussE gaussB ampere1 ampere2 ampere3 faraday1 faraday2 faraday3

/-- 作用からの Gauss の法則: Maxwell 作用の EL の式の時間成分は
    −∇·E + ρ の形。足場 `CFT.Classical.gauss` の適用。 -/
theorem maxwell_gauss_from_action (D : Fin 4 → Derivation ℤ S S) (δ : Derivation ℤ S S)
    (A J : Fin 4 → S) :
    CFT.Classical.EL D A J 0
      = -(D 1 (CFT.Classical.Ef D A 1) + D 2 (CFT.Classical.Ef D A 2)
          + D 3 (CFT.Classical.Ef D A 3)) + J 0 :=
  CFT.Classical.gauss D A J

/-- 電荷保存: Maxwell 作用の EL の式が成り立てば ∂_νJ^ν = 0。
    足場 `CFT.Classical.charge_conservation` の適用。 -/
theorem maxwell_charge_conservation (D : Fin 4 → Derivation ℤ S S) (δ : Derivation ℤ S S)
    (A J : Fin 4 → S) (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hEL : ∀ ν, CFT.Classical.EL D A J ν = 0) :
    ∑ ν, D ν (J ν) = 0 :=
  CFT.Classical.charge_conservation (D := D) (A := A) (J := J)
    (hc := hc) (hEL := hEL)

end Maxwell

/-! ### 第 5 段: 一般相対論そのもの (作用の停留 ⇔ Einstein 方程式) と BH 熱力学 -/

section Einstein

/-- 真空: Cartan–Palatini 作用の停留点 ⇔ 真空 Einstein 方程式 G = 0。
    足場 `CFT.CartanEinstein.einstein_iff_stationary` の適用で導出済み。
    G3 の鎖の出発点 (G2 の作用) 側の段。 -/
theorem einstein_vacuum_from_action (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR1 : ∀ c d x y, R c d x y = -R d c x y)
    (hR2 : ∀ c d x y, R c d x y = -R c d y x) :
    (∀ k, CFT.CartanEinstein.V R k = 0) ↔ ∀ μ a, CFT.CartanEinstein.Gt R μ a = 0 :=
  CFT.CartanEinstein.einstein_iff_stationary R hR1 hR2

/-- 物質あり: 作用の停留点 ⇔ 8 G_μa = T_μa。
    足場 `CFT.CartanEinstein.einstein_with_matter` の適用で導出済み。 -/
theorem einstein_matter_from_action (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hR1 : ∀ c d x y, R c d x y = -R d c x y)
    (hR2 : ∀ c d x y, R c d x y = -R c d y x) (T : Fin 4 → Fin 4 → ℝ) :
    (∀ k, CFT.CartanEinstein.V R k + ∑ μ, ∑ a, k a μ * T μ a = 0)
      ↔ ∀ μ a, 8 * CFT.CartanEinstein.Gt R μ a = T μ a :=
  CFT.CartanEinstein.einstein_with_matter R hR1 hR2 T

/-- Schwarzschild 温度 T = 1/(8πM): 一般相対論の解の上での帰結。
    足場 `CFT.FAM.fam_schw_T` の適用 (sympy でも照合済み)。 -/
theorem schwarzschild_temperature (M : ℝ) (hM : M ≠ 0) :
    (2 * M - 0) / ((2 * M) * (2 * M)) / (4 * Real.pi) = 1 / (8 * Real.pi * M) :=
  CFT.FAM.fam_schw_T M hM

/-- 極限 (extremal) ブラックホールでは温度 0。足場 `CFT.FAM.fam_extremal_T`。 -/
theorem extremal_temperature_zero (l : ℝ) : (l - l) / (l * l) = 0 :=
  CFT.FAM.fam_extremal_T l

end Einstein

/-! ### 第 6 段: 極限の係数一致 (sympy 照合つき、対応の記録) -/

section Coefficients

variable {S : Type*} [Field S] [CharZero S]

/-- γ の 2 次近似の係数: (1 + x/2)² = 1 + x + x²/4。
    γ² = 1/(1 − x) = 1 + x + … (x = v²/c²) の 1 次係数 1 と整合し、
    γ ≈ 1 + v²/(2c²) の係数 1/2 は sympy の展開と一致する。 -/
theorem gamma_approx_coeff (x : S) : (1 + x / 2) ^ 2 = 1 + x + x ^ 2 / 4 := by ring

/-- 非相対論的運動エネルギーの主係数: 2 次近似 γ ≈ 1 + v²/(2c²) を入れると
    (γ − 1)mc² の近似値は ½ m v² になる (c ≠ 0)。sympy の展開
    (γ − 1)mc² = m v²/2 + 3 m v⁴/(8c²) + … の主項と一致。 -/
theorem kinetic_leading_term (m v c : S) (hc : c ≠ 0) :
    m * c ^ 2 * ((1 + v ^ 2 / (2 * c ^ 2)) - 1) = (1 / 2 : S) * m * v ^ 2 := by
  field_simp
  ring

end Coefficients

/-! ### 組立て: 一本の鎖 -/

section Chain

variable {S : Type*} [Field S] [CharZero S]

/-- G3 の組立て定理: 一本の鎖。
    仮説として各段の入力 (相対論の γ 恒等式、Lorenz ゲージ、静的な弱場での
    線形化 Einstein 方程式) を受け取り、鎖の各段の結論を一つの連言として並べる:
    (i) 相対論的補正 γ² − 1 = γ²v² (v → 0 で消える)、
    (ii) 弱場極限で Poisson 方程式 ΔΦ = 4kρ、
    (iii) Lorenz ゲージでは真空 ⇔ 重力波方程式 □h̄ = 0 のうち順方向
    (□h̄ = 0 なら G = 0)。
    Maxwell の段と非線形 Einstein の段は、型 (導分の台・四元数) が異なるため
    上の各節の定理として並べ、この組立てには含めていない (レポート参照)。 -/
theorem classical_limit_chain (D : Fin 4 → Derivation ℤ S S)
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (γ v : S) (hγ : γ ^ 2 * (1 - v ^ 2) = 1)
    (h : Fin 4 → Fin 4 → S) (hL : ∀ ν, CFT.LinGrav.Lg D h ν = 0)
    (Φ ρ k : S) (hst : D 0 Φ = 0)
    (hE : CFT.LinGrav.Gt D (CFT.LinGrav.hN Φ) 0 0 = 8 * k * ρ) :
    (γ ^ 2 - 1 = γ ^ 2 * v ^ 2)
      ∧ (CFT.LinGrav.lap D Φ = 4 * k * ρ)
      ∧ ((∀ μ ν, CFT.LinGrav.box D (CFT.LinGrav.hbar h μ ν) = 0)
          → ∀ μ ν, CFT.LinGrav.Gt D h μ ν = 0) :=
  ⟨gamma_sq_sub_one γ v hγ,
   einstein_to_poisson D hc Φ ρ k hst hE,
   fun hbox μ ν => wave_to_vacuum D hc h hL hbox μ ν⟩

end Chain

end CFT.G3
