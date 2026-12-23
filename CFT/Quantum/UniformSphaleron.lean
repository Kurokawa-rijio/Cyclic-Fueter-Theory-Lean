/-
  鍵 K1（X.11-B）の組立て：帽子の一様な YM の方向（スファレロンの方向）。

  `UniformEinsteinYangMills` で、4 次元の全成分 ⇔ f″ = 2f(1 − f²)、Ω″ = −Ω、Ω′² + Ω² = ℓ²(f′² + (1 − f²)²) を示した。
  ここでは、この三つの式から見出しの残りを導く。
  * f′² + (1 − f²)² の保存、Ω′² + Ω² の保存
  * Ω″ = −Ω は f を含まないので、Ω = Ω(0) cos η + Ω′(0) sin η（どの f でも Tolman 宇宙）
  * 帽子 Ω = ℓ cos η、f = 0 は三つの式をみたす（空虚でないこと）
  * f = 0 のまわりの線形化：解の族 f_ε（f₀ = 0）の一次の変化 δf は、δ(f″) = 2δf をみたす
  * 線形化した作用素：f = εδ とおくと、f″ − 2f(1 − f²) の ε についての微分は δ″ − 2δ（`linearized_operator`）。
    `linearized_rate` だけでは F2 が F の 2 階微分であることを仮定していないので、線形化の根拠はこちらを使う
  * δf″ = 2δf の解は A e^{√2η} + B e^{−√2η} の全体。帽子の寿命（−π/2 から π/2）で e^{√2η} は e^{√2π} 倍、
    84 < e^{√2π} < 86
-/
import CFT.Quantum.UniformEinsteinYangMills
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds

namespace CFT.UniformEYM -- 一様な Einstein–Yang–Mills（見出し）

open Real Set Filter Topology

/-- 補題（中）：f″ = 2f(1 − f²) の解では f′² + (1 − f²)² が一定。仮定：f は C² 級 -/
theorem energy_const {f f1 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (2 * f t * (1 - f t ^ 2)) t) (s t : ℝ) :
    f1 s ^ 2 + (1 - f s ^ 2) ^ 2 = f1 t ^ 2 + (1 - f t ^ 2) ^ 2 := by
  have h : ∀ t, HasDerivAt (fun u => f1 u * f1 u + (1 - f u * f u) * (1 - f u * f u)) 0 t := by
    intro t
    have k := ((hf1 t).mul (hf1 t)).add ((((hf t).mul (hf t)).const_sub 1).mul (((hf t).mul (hf t)).const_sub 1))
    refine k.congr_deriv ?_
    ring1
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t
  have e2 : f1 s * f1 s + (1 - f s * f s) * (1 - f s * f s)
      = f1 t * f1 t + (1 - f t * f t) * (1 - f t * f t) := e
  linear_combination e2

/-- 補題（中）：Ω″ = −Ω の解は Ω = Ω(0) cos η + Ω′(0) sin η で、Ω′² + Ω² は一定。f は現れない -/
theorem omega_solution {Om Om1 : ℝ → ℝ} (hO : ∀ t, HasDerivAt Om (Om1 t) t) (hO1 : ∀ t, HasDerivAt Om1 (-Om t) t)
    (t : ℝ) : Om t = Om 0 * cos t + Om1 0 * sin t ∧ Om1 t ^ 2 + Om t ^ 2 = Om1 0 ^ 2 + Om 0 ^ 2 := by
  have ha : ∀ t, HasDerivAt (fun u => Om u * cos u - Om1 u * sin u) 0 t := by
    intro t
    refine (((hO t).mul (Real.hasDerivAt_cos t)).sub ((hO1 t).mul (Real.hasDerivAt_sin t))).congr_deriv ?_
    ring1
  have hb : ∀ t, HasDerivAt (fun u => Om u * sin u + Om1 u * cos u) 0 t := by
    intro t
    refine (((hO t).mul (Real.hasDerivAt_sin t)).add ((hO1 t).mul (Real.hasDerivAt_cos t))).congr_deriv ?_
    ring1
  have a0 : Om t * cos t - Om1 t * sin t = Om 0 * cos 0 - Om1 0 * sin 0 :=
    is_const_of_deriv_eq_zero (fun t => (ha t).differentiableAt) (fun t => (ha t).deriv) t 0
  have b0 : Om t * sin t + Om1 t * cos t = Om 0 * sin 0 + Om1 0 * cos 0 :=
    is_const_of_deriv_eq_zero (fun t => (hb t).differentiableAt) (fun t => (hb t).deriv) t 0
  rw [cos_zero, sin_zero] at a0 b0
  have h1 := sin_sq_add_cos_sq t
  have e1 : Om t = Om 0 * cos t + Om1 0 * sin t := by
    linear_combination cos t * a0 + sin t * b0 - Om t * h1
  have e2 : Om1 t = Om1 0 * cos t - Om 0 * sin t := by
    linear_combination cos t * b0 - sin t * a0 - Om1 t * h1
  refine ⟨e1, ?_⟩
  rw [e1, e2]
  linear_combination (Om1 0 ^ 2 + Om 0 ^ 2) * h1

/-- 補題（軽）：右辺の線形化。F2 が F の η の 2 階微分であることは仮定に入っていない（方程式の線形化は
    `linearized_operator`）。f″ = 2f(1 − f²) の解の族 f_ε で f₀ = 0 のとき、f″ の ε についての微分は 2δf。
    仮定：各点で ε について微分可能 -/
theorem linearized_rate {F F2 : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} (h2 : ∀ ε η, F2 ε η = 2 * F ε η * (1 - F ε η ^ 2))
    (h0 : ∀ η, F 0 η = 0) (hd : ∀ η, HasDerivAt (fun ε => F ε η) (δ η) 0) (η : ℝ) :
    HasDerivAt (fun ε => F2 ε η) (2 * δ η) 0 := by
  have e : (fun ε => F2 ε η) = fun ε => 2 * F ε η * (1 - F ε η * F ε η) := by
    funext ε
    rw [h2 ε η, sq]
  rw [e]
  have k := ((hd η).const_mul 2).mul (((hd η).mul (hd η)).const_sub 1)
  refine k.congr_deriv ?_
  try beta_reduce
  rw [h0 η]
  ring1

/-- 補題（中）：u″ = 2u の解は A e^{√2η} + B e^{−√2η} の全体 -/
theorem linear_solutions (u u1 : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u1 t) t) :
    (∀ t, HasDerivAt u1 (2 * u t) t) ↔
      ∃ A B : ℝ, ∀ t, u t = A * exp (√2 * t) + B * exp (-(√2 * t)) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hi : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => √2 * s) √2 t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul √2
  have hE : ∀ t : ℝ, HasDerivAt (fun s => exp (√2 * s)) (exp (√2 * t) * √2) t := fun t => (hl t).exp
  have hN : ∀ t : ℝ, HasDerivAt (fun s => exp (-(√2 * s))) (exp (-(√2 * t)) * -√2) t := fun t => (hl t).neg.exp
  have hEN : ∀ t : ℝ, exp (√2 * t) * exp (-(√2 * t)) = 1 := fun t => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · intro h
    have ha : ∀ t, HasDerivAt (fun s => (u1 s + √2 * u s) * exp (-(√2 * s))) 0 t := by
      intro t
      refine (((h t).add ((hu t).const_mul √2)).mul (hN t)).congr_deriv ?_
      linear_combination (-(u t) * exp (-(√2 * t))) * h2
    have hb : ∀ t, HasDerivAt (fun s => (u1 s - √2 * u s) * exp (√2 * s)) 0 t := by
      intro t
      refine (((h t).sub ((hu t).const_mul √2)).mul (hE t)).congr_deriv ?_
      linear_combination (-(u t) * exp (√2 * t)) * h2
    refine ⟨(u1 0 + √2 * u 0) * exp (-(√2 * 0)) * (√2)⁻¹ / 2, -((u1 0 - √2 * u 0) * exp (√2 * 0)) * (√2)⁻¹ / 2,
      fun t => ?_⟩
    have a0 : (u1 t + √2 * u t) * exp (-(√2 * t)) = (u1 0 + √2 * u 0) * exp (-(√2 * 0)) :=
      is_const_of_deriv_eq_zero (fun t => (ha t).differentiableAt) (fun t => (ha t).deriv) t 0
    have b0 : (u1 t - √2 * u t) * exp (√2 * t) = (u1 0 - √2 * u 0) * exp (√2 * 0) :=
      is_const_of_deriv_eq_zero (fun t => (hb t).differentiableAt) (fun t => (hb t).deriv) t 0
    rw [← a0, ← b0]
    linear_combination (-(√2 * (√2)⁻¹ * u t)) * hEN t - u t * hi
  · rintro ⟨A, B, h⟩ t
    have hfun : u = fun t => A * exp (√2 * t) + B * exp (-(√2 * t)) := funext h
    have h1 : ∀ t, u1 t = A * (exp (√2 * t) * √2) + B * (exp (-(√2 * t)) * -√2) := by
      intro t
      have k := ((hE t).const_mul A).add ((hN t).const_mul B)
      have k' := hu t
      rw [hfun] at k'
      exact k'.unique k
    have hf1 : u1 = fun t => A * (exp (√2 * t) * √2) + B * (exp (-(√2 * t)) * -√2) := funext h1
    rw [hf1, h t]
    refine ((((hE t).mul_const √2).const_mul A).add (((hN t).mul_const (-√2)).const_mul B)).congr_deriv ?_
    linear_combination (A * exp (√2 * t) + B * exp (-(√2 * t))) * h2

/-- 定理（中）：線形化した作用素。f = 0 のまわりの変化 f = εδ について、作用素 f″ − 2f(1 − f²) の ε についての微分は
    δ″ − 2δ。したがって線形化した方程式は δ″ = 2δ で、解は A e^{√2η} + B e^{−√2η} の全体。
    仮定：δ′ = δ1、δ1′ = δ2（微分はすべて実際の微分） -/
theorem linearized_operator {δ δ1 δ2 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt δ (δ1 t) t) (h2 : ∀ t, HasDerivAt δ1 (δ2 t) t) :
    (∀ η, HasDerivAt (fun ε : ℝ => deriv (deriv fun t => ε * δ t) η - 2 * (ε * δ η) * (1 - (ε * δ η) ^ 2))
      (δ2 η - 2 * δ η) 0) ∧
    ((∀ η, δ2 η - 2 * δ η = 0) ↔ ∃ A B : ℝ, ∀ t, δ t = A * exp (√2 * t) + B * exp (-(√2 * t))) := by
  constructor
  · intro η
    have e : (fun ε : ℝ => deriv (deriv fun t => ε * δ t) η - 2 * (ε * δ η) * (1 - (ε * δ η) ^ 2))
        = fun ε => ε * δ2 η - 2 * (ε * δ η) * (1 - ε * δ η * (ε * δ η)) := by
      funext ε
      have d1 : (deriv fun t => ε * δ t) = fun t => ε * δ1 t := funext fun t => ((h1 t).const_mul ε).deriv
      rw [d1, ((h2 η).const_mul ε).deriv, sq]
    rw [e]
    have k1 : HasDerivAt (fun ε : ℝ => ε * δ η) (1 * δ η) 0 := (hasDerivAt_id' (0 : ℝ)).mul_const (δ η)
    have k2 : HasDerivAt (fun ε : ℝ => ε * δ2 η) (1 * δ2 η) 0 := (hasDerivAt_id' (0 : ℝ)).mul_const (δ2 η)
    refine (k2.sub ((k1.const_mul 2).mul ((k1.mul k1).const_sub 1))).congr_deriv ?_
    try beta_reduce
    ring1
  · rw [← linear_solutions δ δ1 h1]
    constructor
    · intro h t
      have k := h2 t
      rwa [show δ2 t = 2 * δ t by linarith [h t]] at k
    · intro h t
      have k := (h2 t).unique (h t)
      rw [k]
      ring1

/-- 定理（中）：0 でない厳密解の例。f = √2/cosh(√2η)（障壁の頂上から出て頂上に戻る）と Ω = ℓ cos η は、
    Ω ≠ 0 の時刻で 4 次元の全成分をみたす。計量は帽子と同じ -/
theorem bounce_uniform (l η : ℝ) (hη : l * cos η ≠ 0) :
    UniformEYM l (fun t => l * cos t) (fun t => √2 * (cosh (√2 * t))⁻¹) η := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : ∀ t : ℝ, cosh (√2 * t) ≠ 0 := fun t => (Real.cosh_pos _).ne'
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => √2 * s) √2 t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul √2
  have dc : ∀ t : ℝ, HasDerivAt (fun s => cosh (√2 * s)) (sinh (√2 * t) * √2) t := fun t =>
    (Real.hasDerivAt_cosh (√2 * t)).comp t (hl t)
  have ds : ∀ t : ℝ, HasDerivAt (fun s => sinh (√2 * s)) (cosh (√2 * t) * √2) t := fun t =>
    (Real.hasDerivAt_sinh (√2 * t)).comp t (hl t)
  have di : ∀ t : ℝ, HasDerivAt (fun s => (cosh (√2 * s))⁻¹) (-(sinh (√2 * t) * √2) / cosh (√2 * t) ^ 2) t := fun t =>
    (dc t).inv (hc t)
  have hOm : ContDiff ℝ 2 fun t : ℝ => l * cos t := contDiff_const.mul Real.contDiff_cos
  have hf : ContDiff ℝ 2 fun t : ℝ => √2 * (cosh (√2 * t))⁻¹ :=
    contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv hc)
  have e1 : deriv (fun t : ℝ => l * cos t) = fun t => l * -sin t :=
    funext fun t => ((Real.hasDerivAt_cos t).const_mul l).deriv
  have e2 : deriv (fun t : ℝ => l * -sin t) η = l * -cos η := ((Real.hasDerivAt_sin η).neg.const_mul l).deriv
  have f1 : deriv (fun t : ℝ => √2 * (cosh (√2 * t))⁻¹)
      = fun t => -2 * (sinh (√2 * t) * ((cosh (√2 * t))⁻¹ * (cosh (√2 * t))⁻¹)) := by
    funext t
    refine ((di t).const_mul √2).deriv.trans ?_
    linear_combination (-(sinh (√2 * t) * (cosh (√2 * t))⁻¹ ^ 2)) * h2
  have f2 : deriv (fun t : ℝ => -2 * (sinh (√2 * t) * ((cosh (√2 * t))⁻¹ * (cosh (√2 * t))⁻¹))) η
      = -2 * (cosh (√2 * η) * √2 * ((cosh (√2 * η))⁻¹ * (cosh (√2 * η))⁻¹)
        + sinh (√2 * η) * (-(sinh (√2 * η) * √2) / cosh (√2 * η) ^ 2 * (cosh (√2 * η))⁻¹
          + (cosh (√2 * η))⁻¹ * (-(sinh (√2 * η) * √2) / cosh (√2 * η) ^ 2))) :=
    (((ds η).mul ((di η).mul (di η))).const_mul (-2)).deriv
  have hci : cosh (√2 * η) * (cosh (√2 * η))⁻¹ = 1 := mul_inv_cancel₀ (hc η)
  have hcs : cosh (√2 * η) ^ 2 = sinh (√2 * η) ^ 2 + 1 := Real.cosh_sq (√2 * η)
  refine (uniform_eym_iff l hOm hf hη).mpr ?_
  rw [e1, e2, f1, f2]
  try beta_reduce
  refine ⟨?_, by ring1, ?_⟩
  · linear_combination (-4 * (cosh (√2 * η))⁻¹ ^ 3 * √2) * hcs + (4 * cosh (√2 * η) * (cosh (√2 * η))⁻¹ ^ 2 * √2 + 2 * (cosh (√2 * η))⁻¹ * √2) * hci
      + (2 * (cosh (√2 * η))⁻¹ ^ 3 * √2) * h2
  · linear_combination l ^ 2 * sin_sq_add_cos_sq η - l ^ 2 * ((-4 * (cosh (√2 * η))⁻¹ ^ 4) * hcs
      + (4 * cosh (√2 * η) * (cosh (√2 * η))⁻¹ ^ 3 + 4 * (cosh (√2 * η))⁻¹ ^ 2) * hci + ((cosh (√2 * η))⁻¹ ^ 4 * √2 ^ 2 + 2 * (cosh (√2 * η))⁻¹ ^ 4 - 2 * (cosh (√2 * η))⁻¹ ^ 2) * h2)

/-- 補題（中・数値の評価）：84 < e^{√2π} < 86。Lean の中で証明した厳密な上下界 -/
theorem growth_bounds : 84 < exp (√2 * π) ∧ exp (√2 * π) < 86 := by
  have s1 : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have p1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have p2 : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have l1 : (111 / 25 : ℝ) < √2 * π := by nlinarith
  have l2 : √2 * π < (89 / 20 : ℝ) := by nlinarith [Real.pi_pos]
  constructor
  · refine lt_trans ?_ (Real.exp_lt_exp.mpr l1)
    refine lt_of_pow_lt_pow_left₀ 25 (Real.exp_pos _).le ?_
    have e : exp (111 / 25 : ℝ) ^ 25 = exp 1 ^ 111 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [e]
    calc (84 : ℝ) ^ 25 < (2.7182818283 : ℝ) ^ 111 := by norm_num
      _ < exp 1 ^ 111 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  · refine lt_trans (Real.exp_lt_exp.mpr l2) ?_
    refine lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_
    have e : exp (89 / 20 : ℝ) ^ 20 = exp 1 ^ 89 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [e]
    calc exp 1 ^ 89 < (2.7182818286 : ℝ) ^ 89 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < (86 : ℝ) ^ 20 := by norm_num

/-- 補題（中）：帽子 Ω = ℓ cos η、f = 0 は、Ω ≠ 0 の時刻で 4 次元の全成分をみたす（空虚でないこと） -/
theorem cap_uniform (l η : ℝ) (hη : l * cos η ≠ 0) : UniformEYM l (fun t => l * cos t) (fun _ => 0) η := by
  have hOm : ContDiff ℝ 2 fun t : ℝ => l * cos t := contDiff_const.mul Real.contDiff_cos
  have hf : ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ) := contDiff_const
  have e1 : deriv (fun t : ℝ => l * cos t) = fun t => l * -sin t :=
    funext fun t => ((Real.hasDerivAt_cos t).const_mul l).deriv
  have e2 : deriv (fun t : ℝ => l * -sin t) η = l * -cos η := ((Real.hasDerivAt_sin η).neg.const_mul l).deriv
  have z1 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun t => (hasDerivAt_const t (0 : ℝ)).deriv
  refine (uniform_eym_iff l hOm hf hη).mpr ?_
  rw [e1, e2, z1, z1]
  try beta_reduce
  refine ⟨by ring1, by ring1, ?_⟩
  linear_combination l ^ 2 * sin_sq_add_cos_sq η

/-- 補題（軽）：障壁の頂上。V(f) = (1 − f²)² は f = 0 で極大（値 1）、最小値 0 は真空 f = ±1 だけでとる。
    f″ = 2f(1 − f²) は f″ = −V′(f)/2 -/
theorem barrier_top : IsLocalMax (fun f : ℝ => (1 - f ^ 2) ^ 2) 0 ∧
    (∀ f : ℝ, 0 ≤ (1 - f ^ 2) ^ 2) ∧ (∀ f : ℝ, (1 - f ^ 2) ^ 2 = 0 ↔ f = 1 ∨ f = -1) ∧
    ∀ f : ℝ, HasDerivAt (fun y : ℝ => (1 - y * y) * (1 - y * y)) (-(2 * (2 * f * (1 - f ^ 2)))) f := by
  refine ⟨?_, fun f => sq_nonneg _, fun f => ?_, fun f => ?_⟩
  · have h : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [h] with f hf
    show (1 - f ^ 2) ^ 2 ≤ (1 - (0 : ℝ) ^ 2) ^ 2
    have h1 : 0 ≤ 1 - f ^ 2 := by nlinarith [hf.1, hf.2]
    have h2 : 0 ≤ f ^ 2 := sq_nonneg f
    nlinarith
  · constructor
    · intro h
      have h1 : 1 - f ^ 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h
      have h2 : (f - 1) * (f + 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h2 with q | q
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> ring1
  · have k := (((hasDerivAt_id' f).mul (hasDerivAt_id' f)).const_sub 1)
    refine (k.mul k).congr_deriv ?_
    try beta_reduce
    ring1

/-- X.11-B の見出し（組立て・重）。計量 Ω(η)²(−dη² + dΩ₃²)、ゲージ場 A^a = (1 + f(η)) e^a（e^a は S³ の左不変な枠）。
    (1) 4 次元の全成分（Einstein 16、Yang–Mills 12）⇔ f″ = 2f(1 − f²)、Ω″ = −Ω、Ω′² + Ω² = ℓ²(f′² + (1 − f²)²)。
    (2) 帽子 Ω = ℓ cos η、f = 0 は解。
    (3) f の方程式の解では f′² + (1 − f²)² が一定。
    (4) Ω の方程式の解は、f によらず Ω = Ω(0) cos η + Ω′(0) sin η で、Ω′² + Ω² は一定。
    (5) f = 0 のまわりの線形化は δ(f″) = 2δf。その解は A e^{√2η} + B e^{−√2η} の全体。
    (6) 帽子の寿命のあいだに e^{√2η} は e^{√2π} 倍になり、84 < e^{√2π} < 86。
    仮定：(1) は Ω, f が C² 級で Ω(η) ≠ 0 -/
theorem x11b_headline :
    (∀ (l : ℝ) (Om f : ℝ → ℝ), ContDiff ℝ 2 Om → ContDiff ℝ 2 f → ∀ η, Om η ≠ 0 →
      (UniformEYM l Om f η ↔
        (deriv (deriv f) η = 2 * f η * (1 - f η ^ 2) ∧ deriv (deriv Om) η = -Om η ∧
          deriv Om η ^ 2 + Om η ^ 2 = l ^ 2 * (deriv f η ^ 2 + (1 - f η ^ 2) ^ 2)))) ∧
    (∀ l η : ℝ, l * cos η ≠ 0 → UniformEYM l (fun t => l * cos t) (fun _ => 0) η) ∧
    (∀ f f1 : ℝ → ℝ, (∀ t, HasDerivAt f (f1 t) t) → (∀ t, HasDerivAt f1 (2 * f t * (1 - f t ^ 2)) t) →
      ∀ s t, f1 s ^ 2 + (1 - f s ^ 2) ^ 2 = f1 t ^ 2 + (1 - f t ^ 2) ^ 2) ∧
    (∀ Om Om1 : ℝ → ℝ, (∀ t, HasDerivAt Om (Om1 t) t) → (∀ t, HasDerivAt Om1 (-Om t) t) →
      ∀ t, Om t = Om 0 * cos t + Om1 0 * sin t ∧ Om1 t ^ 2 + Om t ^ 2 = Om1 0 ^ 2 + Om 0 ^ 2) ∧
    ((∀ (F F2 : ℝ → ℝ → ℝ) (δ : ℝ → ℝ), (∀ ε η, F2 ε η = 2 * F ε η * (1 - F ε η ^ 2)) → (∀ η, F 0 η = 0) →
        (∀ η, HasDerivAt (fun ε => F ε η) (δ η) 0) → ∀ η, HasDerivAt (fun ε => F2 ε η) (2 * δ η) 0) ∧
      ∀ u u1 : ℝ → ℝ, (∀ t, HasDerivAt u (u1 t) t) → ((∀ t, HasDerivAt u1 (2 * u t) t) ↔
        ∃ A B : ℝ, ∀ t, u t = A * exp (√2 * t) + B * exp (-(√2 * t)))) ∧
    (exp (√2 * (π / 2)) / exp (√2 * (-(π / 2))) = exp (√2 * π) ∧ 84 < exp (√2 * π) ∧ exp (√2 * π) < 86) := by
  refine ⟨fun l Om f hOm hf η hO => uniform_eym_iff l hOm hf hO, cap_uniform,
    fun f f1 h h1 s t => energy_const h h1 s t, fun Om Om1 h h1 t => omega_solution h h1 t,
    ⟨fun F F2 δ h2 h0 hd η => linearized_rate h2 h0 hd η, linear_solutions⟩, ?_, growth_bounds⟩
  rw [← Real.exp_sub]
  congr 1
  ring1

end CFT.UniformEYM
