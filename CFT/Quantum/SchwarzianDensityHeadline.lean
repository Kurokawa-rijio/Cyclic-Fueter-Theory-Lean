/-
  鍵 K5（IX.29 の見出し）：Schwarzian の状態密度 ρ(E) ∝ sinh(2π√(2CE)) と熱力学。

  * `SchwarzianClassical`：−C Sch(f) の力学 = 指数関数のポテンシャルの中の粒子 H = (p² + e^x)/(2C)。
  * `SchwarzianEigenfunction`・`SchwarzianAmplitude`：Hψ_s = (s²/2C)ψ_s の解、x → ±∞ のふるまい。
  * `SchwarzianStateDensity`：規格化から決まる密度 μ(s) = 4s sinh(2πs)/π²、熱核の極限としての分配関数。
  ここでは熱力学を加えてまとめる（`ix29_headline`）。
  範囲：
  * 状態密度の意味：μ は、箱の間隔 π/L と規格化の極限から 1/(π·|Γ(2is)|²/2) と定義した。x → +∞ で ψ_s/ψ_0 → 1 と規格化した
    固有関数のスペクトル測度にあたるが、そのこと（完全性）は示していない。ψ_s → g(s)ψ_s とすると μ → μ/g² と
    変わるので、sinh はこの規格化を選んで決まる。箱の中の固有値の個数の密度（主要項 L/π、s によらない）ではない。s と −s は同じ状態なので s > 0。
  * Z(β) は Tr e^{−βH}（体積で発散する）ではなく、熱核にあたる積分を s によらない因子 ψ_0² で割った x → +∞ の極限。
    これを JT の円盤の分配関数と読むことは文献の同定で、型の外。
  * 時刻 t は実時間、ħ = 1。−C∫Sch(f) の変分が Sch(f)′ = 0 を与えることは、ここでは示していない。
  * 首の幾何は現れない。C > 0 は入力。
  * 経路積分の「1 ループで厳密」という定理は使わない。古典の H の p を −i∂_x に置きかえて量子化した。経路積分との同値は主張しない。
  * 保存量 P > 0 は x のずらしで消した（P を固定した部分の量子論）。
  * 固有関数の完全性（スペクトル定理）と、箱の中の s の間隔 π/L の導出は含まない。π/L は μ の定義に使った。
    H の自己共役性、束縛状態がないことも含まない。
  * 密度の全体の定数（e^{S₀} など）は決まらない。C は与えられた正の定数で、首の JT からの C の値は IX.14 の側。
-/
import CFT.Quantum.SchwarzianClassical
import CFT.Quantum.SchwarzianStateDensity
import CFT.Unification.ConvexWzwDensityBridges

namespace CFT.SchwEigen

open MeasureTheory Set Real Filter Topology CFT.SchwClassical

theorem rho_int {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) : IntegrableOn (fun E => rho C E * rexp (-β * E)) (Ioi 0) := by
  refine ((CFT.SchwLaplace.density_laplace hC hβ).1.const_mul (4 * C / π ^ 2)).congr (Eventually.of_forall fun E => ?_)
  show 4 * C / π ^ 2 * (sinh (2 * π * √(2 * C * E)) * rexp (-β * E)) = rho C E * rexp (-β * E)
  unfold rho
  ring

theorem rho_cont (C : ℝ) : Continuous (rho C) := by
  unfold rho
  exact continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))

theorem rho_nonneg {C E : ℝ} (hC : 0 < C) : 0 ≤ rho C E := by
  unfold rho
  have := Real.pi_pos
  exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))

/-- 種類：定理。−Z′(β) = ∫₀^∞ E ρ(E) e^{−βE} dE -/
theorem Z_deriv {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    HasDerivAt (Zs C) (-∫ E in Ioi (0 : ℝ), E * (rho C E * rexp (-β * E))) β := by
  have h2 : 0 < β / 2 := by linarith
  have h4 : 0 < β / 4 := by linarith
  have cF : ∀ b : ℝ, Continuous fun E => rho C E * rexp (-b * E) := fun b =>
    (rho_cont C).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun b E => rho C E * rexp (-b * E)) (F' := fun b E => -(E * (rho C E * rexp (-b * E)))) (x₀ := β)
    (bound := fun E => 4 / β * (rho C E * rexp (-(β / 4) * E))) h2
    (Eventually.of_forall fun b => (cF b).aestronglyMeasurable) (rho_int hC hβ)
    (continuous_id.mul (cF β)).neg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE b hb => by
      have E0 : (0 : ℝ) < E := hE
      have bl : β / 2 < b := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hb : |b - β| < β / 2)).1
        linarith
      have r0 := rho_nonneg (E := E) hC
      have e1 : E ≤ 4 / β * rexp (β / 4 * E) := by
        have := Real.add_one_le_exp (β / 4 * E)
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
        linarith
      have e2 : rexp (-b * E) ≤ rexp (-(β / 2) * E) := Real.exp_le_exp.mpr (by nlinarith)
      have e3 : rexp (β / 4 * E) * rexp (-(β / 2) * E) = rexp (-(β / 4) * E) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg E0.le (mul_nonneg r0 (Real.exp_pos _).le))]
      calc E * (rho C E * rexp (-b * E)) = rho C E * (E * rexp (-b * E)) := by ring
        _ ≤ rho C E * (4 / β * rexp (β / 4 * E) * rexp (-(β / 2) * E)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)) r0
        _ = 4 / β * (rho C E * rexp (-(β / 4) * E)) := by rw [mul_assoc (4 / β), e3]; ring))
    ((rho_int hC h4).const_mul _)
    (Eventually.of_forall fun E b _ => by
      have d : HasDerivAt (fun b : ℝ => rexp (-b * E)) (rexp (-b * E) * (-1 * E)) b := (((hasDerivAt_id b).neg).mul_const E).exp
      refine (d.const_mul (rho C E)).congr_deriv ?_
      ring)).2
  rw [integral_neg] at key
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hβ] with b hb
  exact (partition hC hb).1

theorem sqrt_aux {p b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h : r ^ 2 = p / b) : p * -(b ^ 2)⁻¹ / (2 * r) = -(r / (2 * b)) := by
  have e : p = r ^ 2 * b := by rw [h, div_mul_cancel₀ _ hb.ne']
  subst e
  field_simp
  ring

/-- 種類：定理。正準集団の平均のエネルギー ⟨E⟩ = 3/(2β) + 2π²C/β² -/
theorem mean_energy {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    (∫ E in Ioi (0 : ℝ), E * (rho C E * rexp (-β * E))) / Zs C β = 3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2 := by
  have pp := Real.pi_pos
  have z : ∀ b, 0 < b → Zs C b = 4 * C / π ^ 2 * (π * √(2 * C) / b * √(π / b) * rexp (2 * π ^ 2 * C / b)) :=
    fun b hb => (partition hC hb).2.1
  have sb : 0 < √(π / β) := Real.sqrt_pos.mpr (div_pos pp hβ)
  have s2 : √(π / β) ^ 2 = π / β := Real.sq_sqrt (div_pos pp hβ).le
  have i : HasDerivAt (fun b : ℝ => b⁻¹) (-(β ^ 2)⁻¹) β := hasDerivAt_inv hβ.ne'
  have d1 : HasDerivAt (fun b : ℝ => π * √(2 * C) / b) (π * √(2 * C) * -(β ^ 2)⁻¹) β := i.const_mul _
  have d2 : HasDerivAt (fun b : ℝ => √(π / b)) (π * -(β ^ 2)⁻¹ / (2 * √(π / β))) β :=
    (i.const_mul π).sqrt (div_pos pp hβ).ne'
  have d3 : HasDerivAt (fun b : ℝ => rexp (2 * π ^ 2 * C / b)) (rexp (2 * π ^ 2 * C / β) * (2 * π ^ 2 * C * -(β ^ 2)⁻¹)) β :=
    (i.const_mul _).exp
  have d := (((d1.mul d2).mul d3).const_mul (4 * C / π ^ 2)).congr_of_eventuallyEq
    (show Zs C =ᶠ[𝓝 β] _ by filter_upwards [eventually_gt_nhds hβ] with b hb using z b hb)
  have u := (Z_deriv hC hβ).unique d
  have zp : 0 < Zs C β := by
    rw [z β hβ]
    have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * C)
    positivity
  have w : (∫ E in Ioi (0 : ℝ), E * (rho C E * rexp (-β * E))) = -_ := (neg_eq_iff_eq_neg.mp u)
  rw [div_eq_iff zp.ne', z β hβ, w]
  have q : π * -(β ^ 2)⁻¹ / (2 * √(π / β)) = -(√(π / β) / (2 * β)) := sqrt_aux hβ sb s2
  rw [q]
  field_simp
  ring

/-- 種類：見出し（IX.29）。C > 0。
    (1) 古典：f′ = e^φ のとき −C Sch(f) = (C/2)φ′² − (Cφ′)′。運動方程式 Sch(f)′ = 0 ⇔ Cφ″ = −P e^φ となる定数 P がある。
        このとき H = p²/(2C) + P e^φ（p = Cφ′）= −C Sch(f)。P > 0 なら x = φ + log(2CP) で H = (p² + e^x)/(2C)。
    (2) 量子：ψ_s(x) = ∫₀^∞ e^{−2e^{x/2}cosh t} cos(2st) dt は (−∂_x² + e^x)ψ_s/(2C) = (s²/(2C))ψ_s をみたし、x → +∞ で
        二重指数で小さく、x → −∞ で ψ_s − Re(Γ(2is)e^{−isx}) → 0（s ≠ 0）。
    (3) (1/L)∫_{−L}^∞ ψ_s² → |Γ(2is)|²/2。μ(s) = 1/(π·|Γ(2is)|²/2) = 4s sinh(2πs)/π²。E = s²/(2C) で μ(s)ds = ρ(E)dE、
        ρ(E) = (4C/π²) sinh(2π√(2CE))。固有関数の規格化は x → +∞ で ψ_s/ψ_0 → 1 となるもの。
    (4) 熱核にあたる積分（完全性は含まない）について、x → +∞ で (1/ψ_0²)∫ μ(s) e^{−βs²/(2C)} ψ_s² ds → Z(β) = ∫₀^∞ ρ(E) e^{−βE} dE = (4C/π²)(π√(2C)/β)√(π/β) e^{2π²C/β}。
    (5) 熱力学：小正準集団で d(log ρ)/dE = 4π²C coth(x)/x、x = 2π√(2CE)、主要項 4π²C/x との比は 1 + 2/(e^{2x} − 1)。
        正準集団で ⟨E⟩ = 3/(2β) + 2π²C/β²。β = 1/T では、小正準の主要項 4π²C/x = 1/T の解 E = 2π²CT² との相対差は 3/(4π²CT) -/
theorem ix29_headline (C : ℝ) (hC : 0 < C) :
    (∀ f φ φ1 φ2 φ3 : ℝ → ℝ, (∀ t, HasDerivAt f (rexp (φ t)) t) → (∀ t, HasDerivAt φ (φ1 t) t) → (∀ t, HasDerivAt φ1 (φ2 t) t) →
      (∀ t, HasDerivAt φ2 (φ3 t) t) →
      (∀ t, -C * sch f t = C / 2 * φ1 t ^ 2 - deriv (fun s => C * φ1 s) t) ∧
      ((∀ t, deriv (sch f) t = 0) ↔ ∃ P : ℝ, ∀ t, C * φ2 t = -P * rexp (φ t)) ∧
      ∀ P : ℝ, (∀ t, C * φ2 t = -P * rexp (φ t)) → ∀ t, ham C P (C * φ1 t) (φ t) = -C * sch f t) ∧
    (∀ P p y : ℝ, 0 < P → ham C P p y = (p ^ 2 + rexp (y + Real.log (2 * C * P))) / (2 * C)) ∧
    (∀ s x : ℝ, psi s x = ∫ t in Ioi (0 : ℝ), rexp (-(2 * rexp (x / 2)) * cosh t) * cos (2 * s * t)) ∧
    (∀ s x : ℝ, (-deriv (deriv (psi s)) x + rexp x * psi s x) / (2 * C) = s ^ 2 / (2 * C) * psi s x) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ s x : ℝ, 0 ≤ x → |psi s x| ≤ M * rexp (-(2 * rexp (x / 2)))) ∧
    (∀ s : ℝ, s ≠ 0 →
      Tendsto (fun x => psi s x - (Complex.Gamma ((2 * s : ℝ) * Complex.I) * Complex.exp ((-(s * x) : ℝ) * Complex.I)).re) atBot (𝓝 0) ∧
      Tendsto (fun L : ℝ => (∫ x in Ioi (-L), psi s x ^ 2) / L) atTop
        (𝓝 (Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) / 2)) ∧
      mu s = 1 / (π * (Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) / 2)) ∧
      mu s = 4 * s * sinh (2 * π * s) / π ^ 2) ∧
    (∀ s : ℝ, Tendsto (fun x => psi s x / psi 0 x) atTop (𝓝 1)) ∧
    (∀ s : ℝ, 0 < s → mu s = rho C (s ^ 2 / (2 * C)) * (s / C)) ∧
    (∀ β : ℝ, 0 < β →
      Tendsto (fun x => (∫ s in Ioi (0 : ℝ), mu s * rexp (-β * (s ^ 2 / (2 * C))) * psi s x ^ 2) / psi 0 x ^ 2) atTop (𝓝 (Zs C β)) ∧
      Zs C β = ∫ E in Ioi (0 : ℝ), rho C E * rexp (-β * E) ∧
      Zs C β = 4 * C / π ^ 2 * (π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β)) ∧
      (∫ E in Ioi (0 : ℝ), E * (rho C E * rexp (-β * E))) / Zs C β = 3 / (2 * β) + 2 * π ^ 2 * C / β ^ 2) ∧
    (∀ E : ℝ, 0 < E → ∃ x : ℝ, x = 2 * π * √(2 * C * E) ∧ 0 < x ∧
      HasDerivAt (fun e => Real.log (rho C e)) (4 * π ^ 2 * C * (cosh x / sinh x) / x) E ∧
      4 * π ^ 2 * C * (cosh x / sinh x) / x = 4 * π ^ 2 * C / x * (1 + 2 / (rexp (2 * x) - 1))) ∧
    ∀ T : ℝ, 0 < T →
      (∀ E : ℝ, 0 < E → (4 * π ^ 2 * C / (2 * π * √(2 * C * E)) = 1 / T ↔ E = 2 * π ^ 2 * C * T ^ 2)) ∧
      ((∫ E in Ioi (0 : ℝ), E * (rho C E * rexp (-(1 / T) * E))) / Zs C (1 / T) - 2 * π ^ 2 * C * T ^ 2) / (2 * π ^ 2 * C * T ^ 2)
        = 3 / (4 * π ^ 2 * C * T) := by
  refine ⟨fun f φ φ1 φ2 φ3 hf h0 h1 h2 => ⟨lagrangian C hf h0 h1, eom_iff hC.ne' hf h0 h1 h2, fun P hP => energy hC.ne' hf h0 h1 hP⟩,
    fun P p y hP => shift hC hP p y, fun s x => ?_, psi_eigen C, psi_decay, fun s hs => ⟨psi_asymptotic hs, box_norm hs, rfl, mu_eq hs⟩, ratio_lim,
    fun s hs => mu_rho hC hs, fun β hβ => ⟨heat_limit hC hβ, (partition hC hβ).1, (partition hC hβ).2.1, mean_energy hC hβ⟩, fun E hE => ?_,
    fun T hT => ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show ker 0 (2 * s) (2 * rexp (x / 2)) t = _
    unfold ker
    rw [pow_zero, one_mul]
  · have pp := Real.pi_pos
    have x0 : 0 < 2 * π * √(2 * C * E) := by
      have := Real.sqrt_pos.mpr (by positivity : 0 < 2 * C * E)
      positivity
    obtain ⟨d, -, k, -⟩ := CFT.ConvexWzwDensity.ix29_general_energy_temperature C E hC hE
    refine ⟨_, rfl, x0, ?_, k⟩
    have c0 : 4 * C / π ^ 2 ≠ 0 := by positivity
    refine (d.const_add (Real.log (4 * C / π ^ 2))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hE] with e he
    have s0 : 0 < sinh (2 * π * √(2 * C * e)) := by
      have := Real.sqrt_pos.mpr (by positivity : 0 < 2 * C * e)
      exact Real.sinh_pos_iff.mpr (by positivity)
    unfold rho
    rw [Real.log_mul c0 s0.ne']
  · have pp := Real.pi_pos
    constructor
    · intro E hE
      have q0 : 0 < √(2 * C * E) := Real.sqrt_pos.mpr (by positivity)
      have q2 : √(2 * C * E) ^ 2 = 2 * C * E := Real.sq_sqrt (by positivity)
      have k : 4 * π ^ 2 * C / (2 * π * √(2 * C * E)) = 1 / T ↔ √(2 * C * E) = 2 * π * C * T := by
        rw [div_eq_div_iff (by positivity) hT.ne']
        constructor
        · intro h
          refine mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ?_
          linear_combination -h
        · intro h
          rw [h]
          ring
      rw [k]
      constructor
      · intro h
        rw [h] at q2
        refine mul_left_cancel₀ (by positivity : 2 * C ≠ 0) ?_
        linear_combination -q2
      · intro h
        rw [h, show 2 * C * (2 * π ^ 2 * C * T ^ 2) = (2 * π * C * T) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
    · rw [mean_energy hC (one_div_pos.mpr hT)]
      field_simp
      ring

end CFT.SchwEigen
