/-
  台帳の「完（単一）」の突き合わせ（2026-12-16）で、代表定理の主張が見出しより弱かった
  項目を補強する定理。既存の定理の主張は変えず、新しい定理を足すだけにしている。

  * (1) XV.18 Hagedorn：一点 x = 2 − √3 での恒等式（`CFT.FAM.fam_hagedorn`）を、
        区間 (0, 1) での一意存在と、その前後での大小（z < 1、z > 1）に強める。
        1 粒子の分配関数 z(x) = (6x² − 2x³)/(1 − x)³ の式そのものは入力（このファイルでは導かない）。
  * (2) VII.6 指数：対称な作用素では (range D)ᗮ = ker D（`CFT.Lichnerowicz.index_zero`）を、
        部分空間の等式と、有限次元での指数 dim ker D − dim coker D = 0 に強める。
        「奇数次元のディラック作用素が対称になる」という結びつきは入力のまま。
  * (3) IX.6 応力テンソル：恒等式 ∂T = F·(∂F)（`CFT.Classical.stress_divergence`）から、
        源のない Maxwell の式 ∂^μ F_μα = 0 を仮定して ∂^μ T_μν = 0 を出す。抽象的な微分の上の定理。
  * (4) XIV.3 静的宇宙 + YM：微分の値を手で入れていた `CFT.Smooth.esu_ym` に、実際の関数
        r(s) = a sin(s/a)、W(s) = cos(s/a) の微分を HasDerivAt で確かめた事実を付け、
        sin(s/a) ≠ 0 となる任意の点 s で場の式が成り立つ形にする。
  * (5) III.3 質量の下限：`CFT.Shape.penrose_from_constraints` の 11 個の仮定が同時にみたされる例
        （半径一定の円柱 r = c、首の形）を示し、そこで下限が等号で達成されることを示す。
  * (6) L1 チャーン＝サイモンズ：c = 1 + √3 の一点の確認（`extra_branch`）を、
        4CS(c) = 2 となる実数 c の全体 {1, 1 + √3, 1 − √3} の決定に強める。
  * (7) BF 限界：m²ℓ² = −1 の一点を、任意の μ = m²ℓ² についての
        「実の Δ があるのは μ ≥ −1/4 のときに限る」と、μ < −1/4 での複素の Δ（実部 ½）に強める。
  * (8) 位相的な電荷：n = 1、1/2 などの一点の積分を、任意の電荷 n と任意の半角の球冠に強める。
-/
import CFT.Unification.FamousEquationsCheck
import CFT.Foundations.LichnerowiczIndexZero
import CFT.Unification.MaxwellFromAction
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.DumbbellShapeBasics
import Mathlib.Analysis.InnerProductSpace.Projection

namespace CFT.Reinforce

open Real Set

/-! ## (1) XV.18 Hagedorn：一意存在と前後の大小 -/

theorem sqrt3_gt_one : 1 < Real.sqrt 3 := by
  have h : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using h

theorem sqrt3_lt_two : Real.sqrt 3 < 2 := by
  have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- 因数分解：(1 − x)³ − (6x² − 2x³) = (x + 1)(x − (2 − √3))(x − (2 + √3))。
    種類: 公式 ／ 強さ: 恒等式 ／ 仮定: なし -/
theorem hagedorn_factor (x : ℝ) :
    (1 - x) ^ 3 - (6 * x ^ 2 - 2 * x ^ 3)
      = (x + 1) * ((x - (2 - Real.sqrt 3)) * (x - (2 + Real.sqrt 3))) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (x + 1) * h3

/-- XV.18 の補強：区間 (0, 1) で 6x² − 2x³ = (1 − x)³（すなわち z(x) = 1）となる x は
    2 − √3 ただ一つ。
    種類: 定理（一意存在）／ 強さ: 一点の恒等式から ∃! へ ／
    仮定: 分配関数の式 z(x) = (6x² − 2x³)/(1 − x)³ は入力 -/
theorem hagedorn_unique :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧ 6 * x ^ 2 - 2 * x ^ 3 = (1 - x) ^ 3 := by
  have hs1 := sqrt3_gt_one
  have hs2 := sqrt3_lt_two
  refine ⟨2 - Real.sqrt 3, ⟨by linarith, by linarith, CFT.FAM.fam_hagedorn⟩, ?_⟩
  rintro y ⟨hy0, hy1, hy⟩
  have hq : (y + 1) * ((y - (2 - Real.sqrt 3)) * (y - (2 + Real.sqrt 3))) = 0 := by
    rw [← hagedorn_factor y]; linarith
  rcases mul_eq_zero.mp hq with h | h
  · linarith
  · rcases mul_eq_zero.mp h with h' | h'
    · linarith
    · linarith

/-- XV.18 の補強：0 < x < 2 − √3 では 6x² − 2x³ < (1 − x)³（z(x) < 1）。
    種類: 定理（不等式）／ 強さ: 区間全体 ／ 仮定: なし -/
theorem hagedorn_below (x : ℝ) (hx0 : 0 < x) (hx : x < 2 - Real.sqrt 3) :
    6 * x ^ 2 - 2 * x ^ 3 < (1 - x) ^ 3 := by
  have hs1 := sqrt3_gt_one
  have hpos : 0 < (x + 1) * ((x - (2 - Real.sqrt 3)) * (x - (2 + Real.sqrt 3))) :=
    mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  rw [← hagedorn_factor x] at hpos
  linarith

/-- XV.18 の補強：2 − √3 < x < 1 では 6x² − 2x³ > (1 − x)³（z(x) > 1）。
    種類: 定理（不等式）／ 強さ: 区間全体 ／ 仮定: なし -/
theorem hagedorn_above (x : ℝ) (hx : 2 - Real.sqrt 3 < x) (hx1 : x < 1) :
    (1 - x) ^ 3 < 6 * x ^ 2 - 2 * x ^ 3 := by
  have hs1 := sqrt3_gt_one
  have hs2 := sqrt3_lt_two
  have hneg : (x + 1) * ((x - (2 - Real.sqrt 3)) * (x - (2 + Real.sqrt 3))) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  rw [← hagedorn_factor x] at hneg
  linarith

/-! ## (2) VII.6 指数：部分空間の等式と有限次元の指数 -/

section Index

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- 対称な作用素では (range D)ᗮ = ker D（部分空間として）。
    種類: 系（`index_zero` から）／ 強さ: 部分空間の等式 ／ 仮定: D が対称 -/
theorem range_orthogonal_eq_ker (D : E →ₗ[𝕜] E)
    (hD : ∀ x y, inner (D x) y = (inner x (D y) : 𝕜)) :
    (LinearMap.range D)ᗮ = LinearMap.ker D :=
  Submodule.ext fun y => (CFT.Lichnerowicz.index_zero D hD y).trans LinearMap.mem_ker.symm

/-- VII.6 の補強：有限次元では、対称な作用素の指数
    dim ker D − dim coker D（dim coker D = dim E − dim range D）は 0。
    種類: 定理 ／ 強さ: 指数そのものを型に出す ／
    仮定: D が対称、空間が有限次元。奇数次元のディラック作用素が対称になることは入力 -/
theorem index_eq_zero_finrank [FiniteDimensional 𝕜 E] (D : E →ₗ[𝕜] E)
    (hD : ∀ x y, inner (D x) y = (inner x (D y) : 𝕜)) :
    (Module.finrank 𝕜 (LinearMap.ker D) : ℤ)
      - ((Module.finrank 𝕜 E : ℤ) - Module.finrank 𝕜 (LinearMap.range D)) = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range D)
  rw [range_orthogonal_eq_ker D hD] at h1
  rw [← h1]
  push_cast
  ring

end Index

/-! ## (3) IX.6 応力テンソルの保存 -/

section Stress

variable {S : Type*} [Field S] [CharZero S] (D : Fin 4 → Derivation ℤ S S) (A : Fin 4 → S)

/-- IX.6 の補強：源のない Maxwell の式 Σ_μ η^μ ∂_μ F_μα = 0（すべての α）のもとで
    Σ_μ η^μ ∂_μ T_μν = 0。
    種類: 系（`stress_divergence` から）／ 強さ: 保存則を型に出す ／
    仮定: 微分の可換性、源のない Maxwell の式。抽象的な微分（Derivation）の上の定理 -/
theorem stress_conserved (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hM : ∀ α, ∑ μ, CFT.Classical.eta μ * D μ (CFT.Classical.F D A μ α) = 0) (ν : Fin 4) :
    ∑ μ, CFT.Classical.eta μ * D μ (CFT.Classical.T D A μ ν) = 0 := by
  rw [CFT.Classical.stress_divergence D A hc ν]
  simp [hM]

end Stress

/-! ## (4) XIV.3 静的宇宙 + YM：実際の関数の微分を確かめた形 -/

/-- r(s) = a sin(s/a)、W(s) = cos(s/a) の微分：
    r′ = cos(s/a)、(cos(s/a))′ = −sin(s/a)/a（これが r″ と W′）、(−sin(s/a)/a)′ = −cos(s/a)/a²（W″）。
    種類: 補題（微分の計算）／ 強さ: HasDerivAt ／ 仮定: a ≠ 0 -/
theorem esu_ym_derivatives (a s : ℝ) (ha0 : a ≠ 0) :
    HasDerivAt (fun t => a * sin (t / a)) (cos (s / a)) s ∧
    HasDerivAt (fun t => cos (t / a)) (-(sin (s / a)) / a) s ∧
    HasDerivAt (fun t => -(sin (t / a)) / a) (-(cos (s / a)) / a ^ 2) s := by
  have hl : HasDerivAt (fun t : ℝ => t / a) (1 / a) s := (hasDerivAt_id' s).div_const a
  refine ⟨?_, ?_, ?_⟩
  · refine (hl.sin.const_mul a).congr_deriv ?_
    rw [one_div, ← mul_assoc, mul_comm a, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  · refine hl.cos.congr_deriv ?_
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  · refine (hl.sin.neg.div_const a).congr_deriv ?_
    first | ring1 | (field_simp; done) | (field_simp; ring1)

/-- XIV.3 の補強：a² = 2 のとき、sin(s/a) ≠ 0 となる任意の点 s で、
    実際の関数 r(s) = a sin(s/a)、W(s) = cos(s/a) の微分の値（HasDerivAt で確かめたもの）を入れた
    tt・ss・θθ・YM の式が成り立つ。
    種類: 定理 ／ 強さ: 手で入れていた微分を HasDerivAt で裏づけ、任意の点で ／
    仮定: a² = 2（ℓ = 1、Λ = 3/4）、sin(s/a) ≠ 0 -/
theorem esu_ym_on_functions (a s : ℝ) (ha : a ^ 2 = 2) (hs : sin (s / a) ≠ 0) :
    (HasDerivAt (fun t => a * sin (t / a)) (cos (s / a)) s ∧
      HasDerivAt (fun t => cos (t / a)) (-(sin (s / a)) / a) s ∧
      HasDerivAt (fun t => -(sin (t / a)) / a) (-(cos (s / a)) / a ^ 2) s) ∧
    (2 * (a * sin (s / a)) * (-(sin (s / a)) / a) = 1 - cos (s / a) ^ 2 - (a * sin (s / a)) ^ 2 *
      ((2 * (-(sin (s / a)) / a) ^ 2 / (a * sin (s / a)) ^ 2
        + (1 - cos (s / a) ^ 2) ^ 2 / (a * sin (s / a)) ^ 4) + 3 / 4) ∧
    -((1 - cos (s / a) ^ 2) / (a * sin (s / a)) ^ 2) + 3 / 4
      - (2 * (-(sin (s / a)) / a) ^ 2 / (a * sin (s / a)) ^ 2
        - (1 - cos (s / a) ^ 2) ^ 2 / (a * sin (s / a)) ^ 4) = 0 ∧
    (0 : ℝ) = (1 - cos (s / a) ^ 2) ^ 2 / (a * sin (s / a)) ^ 4 - 3 / 4
      - (-(sin (s / a)) / a) / (a * sin (s / a)) ∧
    -(cos (s / a)) / a ^ 2 + cos (s / a) * (1 - cos (s / a) ^ 2) / (a * sin (s / a)) ^ 2 = 0) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  exact ⟨esu_ym_derivatives a s ha0, CFT.Smooth.esu_ym a (s / a) ha hs⟩

/-! ## (5) III.3 質量の下限：仮定が同時にみたされる例 -/

/-- III.3 の補強：`penrose_from_constraints` の 11 個の仮定は同時にみたされる。
    例は半径一定の円柱 r = c（外曲率 0、エネルギー密度 ρ = 1/c²、首の形）で、
    そこでは下限 r(s₀) ≤ M(s) が等号で達成される。
    種類: 定理（仮定の証人）／ 強さ: 仮定が空でないことの確認 ／ 仮定: c > 0 -/
theorem penrose_hypotheses_satisfiable (c s0 s1 : ℝ) (hc : 0 < c) :
    ∃ r rp rpp a KT KTp ρ J M : ℝ → ℝ,
      (∀ s, M s = r s * (1 - rp s ^ 2 + r s ^ 2 * KT s ^ 2)) ∧
      (∀ s ∈ Icc s0 s1, r s ≠ 0) ∧
      (∀ s ∈ Icc s0 s1, HasDerivAt r (rp s) s) ∧
      (∀ s ∈ Icc s0 s1, HasDerivAt rp (rpp s) s) ∧
      (∀ s ∈ Icc s0 s1, HasDerivAt KT (KTp s) s) ∧
      (∀ s ∈ Icc s0 s1, 2 * (1 - rp s ^ 2 - 2 * r s * rpp s) / r s ^ 2
        + 4 * a s * KT s + 2 * KT s ^ 2 = 2 * ρ s) ∧
      (∀ s ∈ Icc s0 s1, 2 * (rp s / r s) * (a s - KT s) - 2 * KTp s = J s) ∧
      (∀ s ∈ Icc s0 s1, |r s * KT s| ≤ rp s) ∧
      (∀ s ∈ Icc s0 s1, |J s| ≤ ρ s) ∧
      rp s0 ^ 2 = r s0 ^ 2 * KT s0 ^ 2 ∧
      (∀ s ∈ Icc s0 s1, r s0 = M s) := by
  refine ⟨fun _ => c, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 1 / c ^ 2, fun _ => 0, fun _ => c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    simp
  · intro s _
    exact hc.ne'
  · intro s _
    exact hasDerivAt_const s c
  · intro s _
    exact hasDerivAt_const s (0 : ℝ)
  · intro s _
    exact hasDerivAt_const s (0 : ℝ)
  · intro s _
    first | ring | (simp; ring) | simp | (field_simp; ring) | field_simp
  · intro s _
    simp
  · intro s _
    simp
  · intro s _
    first | (simp; positivity) | simp | positivity
  · simp
  · intro s _
    rfl

/-! ## (6) L1 チャーン＝サイモンズ：4CS = 2 の解の全体（一点の確認から解の集合へ） -/

/-- 因数分解：3c² − c³ − 2 = −(c − 1)(c − (1 + √3))(c − (1 − √3))。
    種類: 公式 ／ 強さ: 恒等式 ／ 仮定: なし -/
theorem cs_half_factor (c : ℝ) :
    3 * c ^ 2 - c ^ 3 - 2
      = -((c - 1) * ((c - (1 + Real.sqrt 3)) * (c - (1 - Real.sqrt 3)))) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-(c - 1)) * h3

/-- `extra_branch`（c = 1 + √3 の一点）の補強：実数 c で 4CS(c) = 3c² − c³ = 2（CS = ½）となるのは
    c = 1、1 + √3、1 − √3 のちょうど三つ。鏡映 c ↦ 2 − c で 1 は不動、1 ± √3 は互いに入れ替わる。
    種類: 定理（解の集合の決定）／ 強さ: 一点から全体へ ／ 仮定: なし -/
theorem cs_half_iff (c : ℝ) :
    3 * c ^ 2 - c ^ 3 = 2 ↔ c = 1 ∨ c = 1 + Real.sqrt 3 ∨ c = 1 - Real.sqrt 3 := by
  constructor
  · intro h
    have h0 : (c - 1) * ((c - (1 + Real.sqrt 3)) * (c - (1 - Real.sqrt 3))) = 0 := by
      have := cs_half_factor c
      linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · right; left; linarith
      · right; right; linarith
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rintro (h | h | h)
    · subst h; norm_num
    · rw [h]; linear_combination (-Real.sqrt 3) * h3
    · rw [h]; linear_combination (Real.sqrt 3) * h3

/-! ## (7) BF 限界：一般の質量で（H3・IX.15 の m²ℓ² = −1 の一点から） -/

/-- BF 限界の一般形：Δ(Δ − 1) = μ（μ = m²ℓ²）が実数の解 Δ をもつのは μ ≥ −1/4 のときに限る。
    種類: 定理（同値）／ 強さ: 一点 μ = −1 から任意の μ へ ／ 仮定: なし -/
theorem bf_real_root_iff (μ : ℝ) :
    (∃ Δ : ℝ, Δ ^ 2 - Δ - μ = 0) ↔ -(1 / 4) ≤ μ := by
  constructor
  · rintro ⟨Δ, h⟩
    nlinarith [sq_nonneg (Δ - 1 / 2)]
  · intro hμ
    refine ⟨1 / 2 + Real.sqrt (μ + 1 / 4), ?_⟩
    have hs : Real.sqrt (μ + 1 / 4) ^ 2 = μ + 1 / 4 := Real.sq_sqrt (by linarith)
    linear_combination hs

/-- BF 限界を破る側（μ < −1/4）：Δ = ½ + i√(−¼ − μ) は Δ² − Δ − μ = 0 をみたし、実部はちょうど ½。
    m²ℓ² = −1 のとき Δ = ½ + i√3/2（H3・IX.15・XIV.6 の値）。
    種類: 定理 ／ 強さ: 任意の μ < −1/4 で ／ 仮定: μ < −1/4 -/
theorem bf_complex_root (μ : ℝ) (hμ : μ < -(1 / 4)) :
    let Δ : ℂ := ((1 / 2 : ℝ) : ℂ) + (Real.sqrt (-(1 / 4) - μ) : ℂ) * Complex.I
    Δ ^ 2 - Δ - (μ : ℂ) = 0 ∧ Δ.re = 1 / 2 := by
  intro Δ
  have hs : Real.sqrt (-(1 / 4) - μ) ^ 2 = -(1 / 4) - μ := Real.sq_sqrt (by linarith)
  have hsC : ((Real.sqrt (-(1 / 4) - μ) : ℝ) : ℂ) ^ 2 = -(1 / 4) - (μ : ℂ) := by
    rw [← Complex.ofReal_pow, hs]
    norm_num
  constructor
  · simp only [Δ]
    push_cast
    linear_combination ((Real.sqrt (-(1 / 4) - μ) : ℝ) : ℂ) ^ 2 * Complex.I_sq - hsC
  · simp [Δ]

/-! ## (8) 位相的な電荷：一般の電荷 n で（`hedgehog_degree`・`twist_charge` などの一点から） -/

/-- 角度の積分 ∫₀^π n sin θ dθ = 2n。
    種類: 補題（積分）／ 強さ: 任意の n ／ 仮定: なし -/
theorem sin_integral_mul (n : ℝ) : ∫ θ in (0 : ℝ)..π, n * sin θ = 2 * n := by
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi]
  ring

/-- 球面の上で一様な密度 n sin θ をもつ流れの位相的な電荷：
    (1/4π) ∫₀^{2π} ∫₀^π n sin θ dθ dφ = n。
    `hedgehog_degree`（n = 1）、`twist_charge`（n = 1/2）などの一般形。
    種類: 定理（積分）／ 強さ: 一点から任意の n へ ／ 仮定: なし -/
theorem sphere_charge_general (n : ℝ) :
    1 / (4 * π) * ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, n * sin θ = n := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp only [sin_integral_mul, intervalIntegral.integral_const, smul_eq_mul]
  first | (field_simp; ring) | field_simp | (simp; field_simp; ring) | (simp; field_simp)

/-- 半角 χ₀ の球冠の面積：∫₀^{χ₀} 2π sin χ dχ = 2π(1 − cos χ₀)。
    `hemisphere_area`（χ₀ = π/2）の一般形。
    種類: 定理（積分）／ 強さ: 一点から任意の χ₀ へ ／ 仮定: なし -/
theorem cap_area_general (χ0 : ℝ) :
    ∫ χ in (0 : ℝ)..χ0, 2 * π * sin χ = 2 * π * (1 - cos χ0) := by
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp only [Real.cos_zero]

end CFT.Reinforce
