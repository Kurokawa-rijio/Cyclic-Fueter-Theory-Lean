/-
  面積半径 r = Ω sin χ の波動方程式とトレースの方程式の同値、および
  η のみの関数 Ω に対するトレースの方程式 Ω″ = −Ω の解の明示。

  点ごとの値では、r_ηη − r_χχ = −sin χ · (トレースの括弧) という
  恒等式から、sin χ ≠ 0 の点で「r が波動方程式をみたす」ことと
  「トレースの括弧が 0」が同値である。η のみの関数については、
  Ω″ = −Ω の解は初期値で決まる cos・sin の組合せに限られ
  （一意性は既存の振動子の結果を使う）、その明示形は微分して
  Ω″ = −Ω を実際にみたす。したがって r は波動方程式をみたし、
  d'Alembert 形 r = F(η + χ) − F(η − χ) をもつ。帽子は
  Ω = ℓ cos η（F = (ℓ/2) sin）、首は Ω = ℓ / sin χ で r = ℓ 定数。

  ここで証明しないこと: トレースの方程式そのものが Einstein 方程式の
  トレースから従う段、および Ω が η のみの関数であることは、
  仮定として型に明示する。明示形 Ω = A cos η + B sin η は
  方程式の解であることを微分で示すもので、定義で選んだことを
  証明とは数えない。
-/
import CFT.Quantum.AreaRadiusWaveEquation
import CFT.Quantum.OmegaQuantumGeometry

open Real

namespace CFT.AreaRadiusTrace

/-- トレースの方程式の解の明示形 Ω(η) = A cos η + B sin η。 -/
noncomputable def omegaOf (A B η : ℝ) : ℝ := A * cos η + B * sin η

/-- 点ごとの同値: sin χ ≠ 0 なら、r_ηη = r_χχ（値の形）と
    トレースの括弧 −Ω_ηη + Ω_χχ + 2 cot χ · Ω_χ − Ω = 0 は同値。
    種類: 定理（既存の恒等式 `oq_radius_wave` からの同値化）／
    強さ: 任意の点の値 ／ 仮定: sin χ ≠ 0 -/
theorem trace_eq_iff_wave (S C Ω0 Ωc Ωcc Ωee : ℝ) (hS : S ≠ 0) :
    (Ωee * S - (Ωcc * S + 2 * Ωc * C - Ω0 * S) = 0)
      ↔ (-Ωee + Ωcc + 2 * (C / S) * Ωc - Ω0 = 0) := by
  rw [CFT.OQ.oq_radius_wave S C Ω0 Ωc Ωcc Ωee hS]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hS)
  · intro h
    rw [h, mul_zero]

/-- 明示形はトレースの方程式を実際にみたす:
    Ω = A cos η + B sin η について Ω′ = −A sin η + B cos η、
    Ω″ = −Ω。仮定ではなく微分の計算で示す。
    種類: 定理（微分の計算）／ 強さ: 任意の A, B, η ／ 仮定: なし -/
theorem omegaOf_trace (A B η : ℝ) :
    HasDerivAt (omegaOf A B) (-A * sin η + B * cos η) η ∧
    HasDerivAt (fun t : ℝ => -A * sin t + B * cos t) (-(omegaOf A B η)) η := by
  constructor
  · have h := ((hasDerivAt_cos η).const_mul A).add ((hasDerivAt_sin η).const_mul B)
    exact h.congr_deriv (by ring)
  · have h := (((hasDerivAt_sin η).neg).const_mul A).add
      ((hasDerivAt_cos η).const_mul B)
    have hfun : (fun t : ℝ => -A * sin t + B * cos t)
        = fun t : ℝ => A * -sin t + B * cos t := funext fun t => by ring
    rw [hfun]
    exact h.congr_deriv (by unfold omegaOf; ring)

/-- 明示形の面積半径は波動方程式をみたし、d'Alembert 形をもつ:
    r = (A cos η + B sin η) sin χ = F(η + χ) − F(η − χ)、
    F(t) = (A/2) sin t − (B/2) cos t。
    種類: 定理（組立て）／ 強さ: 任意の A, B, η, χ ／ 仮定: なし -/
theorem omegaOf_radius_wave (A B η χ : ℝ) :
    HasDerivAt (fun t : ℝ => omegaOf A B t * sin χ)
        ((-A * sin η + B * cos η) * sin χ) η ∧
    HasDerivAt (fun t : ℝ => (-A * sin t + B * cos t) * sin χ)
        ((-(omegaOf A B η)) * sin χ) η ∧
    HasDerivAt (fun s : ℝ => omegaOf A B η * sin s)
        (omegaOf A B η * cos χ) χ ∧
    HasDerivAt (fun s : ℝ => omegaOf A B η * cos s)
        (omegaOf A B η * (-sin χ)) χ ∧
    (-(omegaOf A B η)) * sin χ = omegaOf A B η * (-sin χ) ∧
    omegaOf A B η * sin χ
      = ((A / 2) * sin (η + χ) - (B / 2) * cos (η + χ))
        - ((A / 2) * sin (η - χ) - (B / 2) * cos (η - χ)) := by
  obtain ⟨h1, h2⟩ := omegaOf_trace A B η
  refine ⟨h1.mul_const (sin χ), h2.mul_const (sin χ),
    (hasDerivAt_sin χ).const_mul (omegaOf A B η),
    (hasDerivAt_cos χ).const_mul (omegaOf A B η), by ring, ?_⟩
  simp only [omegaOf, sin_add, sin_sub, cos_add, cos_sub]
  ring

/-- 逆向き: η のみの関数 Ω がトレースの方程式 Ω″ = −Ω を
    （Ω1 をその微分として）みたせば、Ω は初期値で決まる明示形に
    一致し、r = Ω sin χ は波動方程式をみたす。
    種類: 定理（組立て）／ 強さ: すべての点 ／
    仮定: Ω の微分と Ω″ = −Ω（`hΩ1` の形で入力）。
    トレースの方程式自体の導出は含めない -/
theorem trace_solution_radius_wave (Ω Ω1 : ℝ → ℝ)
    (hΩ : ∀ x, HasDerivAt Ω (Ω1 x) x)
    (hΩ1 : ∀ x, HasDerivAt Ω1 (-(Ω x)) x) (η χ : ℝ) :
    Ω η = omegaOf (Ω 0) (Ω1 0) η ∧
    HasDerivAt (fun t : ℝ => Ω t * sin χ) (Ω1 η * sin χ) η ∧
    HasDerivAt (fun t : ℝ => Ω1 t * sin χ) ((-Ω η) * sin χ) η ∧
    HasDerivAt (fun s : ℝ => Ω η * sin s) (Ω η * cos χ) χ ∧
    HasDerivAt (fun s : ℝ => Ω η * cos s) (Ω η * (-sin χ)) χ ∧
    (-Ω η) * sin χ = Ω η * (-sin χ) := by
  have hsol := CFT.OQ.oq_osc_solution hΩ hΩ1 η
  have hwave := CFT.AreaRadius.radius_wave_of_omega Ω Ω1 η χ (hΩ η) (hΩ1 η)
  refine ⟨hsol, hwave.1, hwave.2.1, hwave.2.2.1, hwave.2.2.2.1, hwave.2.2.2.2⟩

/-- 帽子 Ω = ℓ cos η は明示形の A = ℓ, B = 0 の場合で、
    r = ℓ cos η sin χ は波動方程式をみたし F = (ℓ/2) sin の
    d'Alembert 形をもつ。
    種類: 系（帽子への代入）／ 強さ: 任意の ℓ, η, χ ／ 仮定: なし -/
theorem cap_trace_radius (l η χ : ℝ) :
    omegaOf l 0 η = l * cos η ∧
    l * cos η * sin χ = l / 2 * sin (η + χ) - l / 2 * sin (η - χ) ∧
    HasDerivAt (fun t : ℝ => omegaOf l 0 t * sin χ)
        ((-l * sin η + 0 * cos η) * sin χ) η ∧
    HasDerivAt (fun t : ℝ => (-l * sin t + 0 * cos t) * sin χ)
        ((-(omegaOf l 0 η)) * sin χ) η := by
  have h := omegaOf_radius_wave l 0 η χ
  refine ⟨by simp [omegaOf], CFT.OQ.oq_cap_dalembert l η χ, h.1, h.2.1⟩

/-- 首 Ω = ℓ / sin χ では面積半径は r = ℓ 定数であり、
    χ についての微分は 0 である。
    種類: 定理（代入と微分の計算）／ 強さ: sin χ ≠ 0 の点 ／
    仮定: sin χ ≠ 0 -/
theorem neck_radius_const_deriv (l χ : ℝ) (hχ : sin χ ≠ 0) :
    (l / sin χ) * sin χ = l ∧
    HasDerivAt (fun s : ℝ => (l / sin s) * sin s) 0 χ := by
  refine ⟨CFT.AreaRadius.neck_radius_const l χ hχ, ?_⟩
  apply (hasDerivAt_const χ l).congr_of_eventuallyEq
  filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hχ] with s hs
  exact div_mul_cancel₀ l hs

end CFT.AreaRadiusTrace
