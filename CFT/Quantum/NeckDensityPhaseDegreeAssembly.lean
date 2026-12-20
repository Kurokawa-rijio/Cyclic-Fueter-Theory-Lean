/-
  首の揺らぎ・状態密度・相の比較・はりねずみの次数の組立て

  * 首の W モード:傾き 1 から無次元質量 m²ℓ² = −1 と読む同定のもとで、
    Δ(Δ − 1) = −1 の複素の根は Δ = ½ ± i√3/2 の二つに限ること
    (存在だけでなく完全な特徴付け)と、BF 限界 −1/4 の下にあること。
  * Jüttner 分布の非相対論極限:p² = mq² の尺度で各点の極限が
    Maxwell 型 e^{−βq²/2} になることに加え、m ≥ 1 で一様な優関数
    e^{−β(√(1+q²) − 1)}(β ≥ 0)と、Q の座標 m/E がこの尺度では
    1/√(1+q²/m) であり、m → ∞ で 1 に近づくこと。
  * Schwarzian の厳密な状態密度 ρ ∝ sinh(2π√(2CE)):S(E) = log sinh x
    (x = 2π√(2CE))の微分を鞍点 E = 2π²CT² で評価すると
    1/T_micro = (1/T)(1 + 2/(e^{8π²CT} − 1)) で、主要項 1/T との差は
    指数関数的に小さい。正準集団の平均エネルギーとの相対的な差
    3/(4π²CT)、Laplace 変換の指数が β = 1/T で 2π²CT になることも
    同じ鞍点でそろう。
  * 磁荷の正準集団での相の比較:同じ温度の二つの枝 r₁ < r₂ では
    小さい枝の自由エネルギーが低く、さらに r₁² < 3Q² < r₂² が
    従うので、小さい枝は比熱が正、大きい枝は比熱が負である。
    W の Landau 関数 (1 − W²)²/2 の大域的な最小は W = ±1 だけ
    (凝縮した相)で、W = 0 は二階微分 −2 の極大である。
  * はりねずみ n̂ = x̂ の次数:Jacobian n·(∂_θn × ∂_φn) = sin θ を
    球面で積分して次数 (1/4π)∫∫n·(∂_θn × ∂_φn) dθ dφ = 1。
-/
import CFT.Quantum.JTFromReduction
import CFT.Quantum.MagneticChargeThermo
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.SecondLawPhaseTransitions

namespace CFT.IXAssembly

open Real Filter Topology

/-! ### 首の W モードのスケーリング次元 -/

/-- 種類:組立て(傾きと BF 限界の部品に、根の完全な特徴付けを接続)。
    強さ:Δ(Δ − 1) = −1 の複素の根が Δ = ½ ± i√3/2 の二つに限る
    ことまで示す。傾き 1 から m²ℓ² = −1 と読む同定
    (□_{AdS₂}W = −W/ℓ² への読み替え)と、1 ループ行列式そのものの
    計算は型には入っていない。負のモードのガウス積分の発散は
    別の部品が与える。
    仮定:なし(傾き・BF 限界・実の根の不存在は部品の結論)。 -/
theorem ix15_neck_mode_dimension_characterization :
    HasDerivAt (fun W : ℝ => W * (1 - W ^ 2)) 1 0 ∧
    (-(1 : ℝ) < -(1 / 4)) ∧
    (∀ Δ : ℂ, Δ * (Δ - 1) = -1 ↔
      Δ = 1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2 ∨
      Δ = 1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) ∧
    ¬ ∃ α : ℝ, α ^ 2 - 1 * α - (-1) = 0 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) ^ 2 = -3 / 4 := by
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq
      + (-1 / 4 : ℂ) * h3
  refine ⟨JT.neck_mode_below_BF.1, JT.neck_mode_below_BF.2.1, ?_,
    JT.neck_mode_below_BF.2.2⟩
  intro Δ
  have hfact : (Δ - (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)) *
        (Δ - (1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2))
      = Δ * (Δ - 1) + 1 := by
    linear_combination (-(((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq
      + (1 / 4 : ℂ) * h3
  constructor
  · intro h
    have h0 : (Δ - (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)) *
          (Δ - (1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)) = 0 := by
      rw [hfact]; linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> linear_combination hs

/-! ### Jüttner 分布の非相対論極限と Q の座標 -/

/-- 種類:組立て(各点の極限・優関数の単調性・Q の座標の接続)。
    強さ:p² = mq² の尺度で、重み e^{−β(E − m)} が m ≥ 1 で
    m によらない優関数 e^{−β(√(1+q²) − 1)} に抑えられ、各点で
    e^{−βq²/2} に収束することと、Q の座標 m/E がこの尺度では
    1/√(1+q²/m) であり、m → ∞ で 1 に近づくことを示す。規格化された
    分布としての収束(不変測度 d³p/E、規格化の Bessel 関数、
    積分の極限)は型には入っていない。
    仮定:β ≥ 0(優関数の向きに使う)。 -/
theorem ix27_juttner_dominated_limit_and_q_coordinate (β q : ℝ) (hβ : 0 ≤ β) :
    (∀ m : ℝ, 1 ≤ m →
      rexp (-β * (Real.sqrt (m ^ 2 + m * q ^ 2) - m))
        ≤ rexp (-β * (Real.sqrt (1 + q ^ 2) - 1))) ∧
    Tendsto (fun m : ℝ => rexp (-β * (Real.sqrt (m ^ 2 + m * q ^ 2) - m)))
      atTop (𝓝 (rexp (-β * (q ^ 2 / 2)))) ∧
    (∀ m : ℝ, 0 < m →
      m / Real.sqrt (m ^ 2 + m * q ^ 2) = 1 / Real.sqrt (1 + q ^ 2 / m)) ∧
    0 < 1 / Real.sqrt (1 + q ^ 2) ∧ 1 / Real.sqrt (1 + q ^ 2) ≤ 1 := by
  refine ⟨?_, FixThermo.juttner_to_maxwell β q, ?_, ?_⟩
  · intro m hm
    have hm0 : (0 : ℝ) < m := by linarith
    have e : Real.sqrt (m ^ 2 + m * q ^ 2) = m * Real.sqrt (1 + q ^ 2 / m) := by
      rw [show m ^ 2 + m * q ^ 2 = m ^ 2 * (1 + q ^ 2 / m) by
        field_simp <;> ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm0.le]
    have hmono := FixThermo.nr_monotone (q ^ 2) m (sq_nonneg q) hm
    have hle : Real.sqrt (1 + q ^ 2) - 1
        ≤ Real.sqrt (m ^ 2 + m * q ^ 2) - m := by
      rw [e]; linarith [hmono]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hle hβ]
  · intro m hm
    have e2 : Real.sqrt (m ^ 2 + m * q ^ 2) = m * Real.sqrt (1 + q ^ 2 / m) := by
      rw [show m ^ 2 + m * q ^ 2 = m ^ 2 * (1 + q ^ 2 / m) by
          field_simp <;> ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]
    have hs : Real.sqrt (1 + q ^ 2 / m) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    have hm' : m ≠ 0 := hm.ne'
    rw [e2]; field_simp <;> ring
  · simpa using Thermo.q_coordinate 1 q one_pos

/-! ### Schwarzian の厳密な状態密度と熱力学 -/

/-- 種類:組立て(厳密な微分・coth の形・主要項との差・正準集団との
    差・Laplace 変換の指数を同じ鞍点 E = 2π²CT² で接続)。
    強さ:S(E) = log sinh(2π√(2CE)) の微分が鞍点で
    (1/T)(1 + 2/(e^{8π²CT} − 1)) になり、主要項 1/T 以上で
    その差が指数関数的に小さい形であることを示す。状態密度
    ρ ∝ sinh(2π√(2CE)) の形そのものと、その Laplace 変換が
    分配関数になることは入力であり、比例定数は微分で消える
    読み方である。正準集団の平均エネルギーの形も入力の側にある。
    仮定:C > 0、T > 0。 -/
theorem ix29_exact_density_thermodynamics_at_saddle (C T : ℝ)
    (hC : 0 < C) (hT : 0 < T) :
    HasDerivAt (fun e => Real.log (sinh (2 * π * Real.sqrt (2 * C * e))))
        ((1 / T) * (1 + 2 / (rexp (8 * π ^ 2 * C * T) - 1)))
        (2 * π ^ 2 * C * T ^ 2) ∧
    1 / T ≤ (1 / T) * (1 + 2 / (rexp (8 * π ^ 2 * C * T) - 1)) ∧
    (3 * T / 2 + 2 * π ^ 2 * C * T ^ 2 - 2 * π ^ 2 * C * T ^ 2)
        / (2 * π ^ 2 * C * T ^ 2) = 3 / (4 * π ^ 2 * C * T) ∧
    (2 * π * Real.sqrt (2 * C)) ^ 2 / (4 * (1 / T)) = 2 * π ^ 2 * C * T ∧
    π * Real.sqrt (2 * C) / Real.sqrt (2 * π ^ 2 * C * T ^ 2) = 1 / T := by
  have hπ := pi_pos
  have hπ' : π ≠ 0 := pi_ne_zero
  have hC' : C ≠ 0 := hC.ne'
  have hT' : T ≠ 0 := hT.ne'
  have hE : 0 < 2 * π ^ 2 * C * T ^ 2 := by positivity
  have hx : 0 < 4 * π ^ 2 * C * T := by positivity
  have hderiv := FixDyn.micro_exact_deriv C (2 * π ^ 2 * C * T ^ 2) hC hE
  have hsqrt : Real.sqrt (2 * C * (2 * π ^ 2 * C * T ^ 2)) = 2 * π * C * T := by
    rw [show 2 * C * (2 * π ^ 2 * C * T ^ 2) = (2 * π * C * T) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt, show 2 * π * (2 * π * C * T) = 4 * π ^ 2 * C * T by ring]
    at hderiv
  have hinv := FixDyn.micro_exact_inv_T C (4 * π ^ 2 * C * T) hx
    (by positivity)
  rw [show (4 * π ^ 2 * C * T) / (2 * π) = 2 * π * C * T by
    field_simp <;> ring] at hinv
  have hbound := FixDyn.micro_exact_bound C (4 * π ^ 2 * C * T) hC hx
  have hb1 := hbound.1
  have hb2 := hbound.2
  rw [show (4 * π ^ 2 * C) / (4 * π ^ 2 * C * T) = 1 / T by
    field_simp <;> ring] at hb1 hb2
  rw [show 2 * (4 * π ^ 2 * C * T) = 8 * π ^ 2 * C * T by ring] at hb2
  rw [hb2] at hb1
  have hval : 2 * π * C * cosh (4 * π ^ 2 * C * T)
        / (sinh (4 * π ^ 2 * C * T) * (2 * π * C * T))
      = (1 / T) * (1 + 2 / (rexp (8 * π ^ 2 * C * T) - 1)) := by
    rw [hinv]; exact hb2
  rw [hval] at hderiv
  have hl := Thermo.laplace_exponent C (1 / T) hC.le (by positivity)
  rw [show 2 * π ^ 2 * C / (1 / T) = 2 * π ^ 2 * C * T by
    field_simp <;> ring] at hl
  exact ⟨hderiv, hb1, FixDyn.canonical_vs_micro C T hC hT, hl,
    Thermo.micro_temperature C T hC hT⟩

/-! ### 磁荷の正準集団での相の比較と W の凝縮 -/

/-- 種類:組立て(同じ温度の条件から枝の安定性まで)。
    強さ:同じ温度の二つの枝 r₁ < r₂ では小さい枝の自由エネルギー
    r/4 + 3Q²/(4r) が低く、温度の等式から r₁² < 3Q² < r₂² が
    従うので、T ∝ 1/r − Q²/r³ の傾きは小さい枝で正、大きい枝で
    負である(比熱の符号)。自由エネルギーが M − TS であることと、
    鞍点の比較が集団の選択を与えることは入力の側にある。
    仮定:0 < r₁ < r₂、Q ≠ 0、二つの枝の温度が等しいこと。 -/
theorem ix33_small_branch_preferred_and_stable (r1 r2 Q : ℝ)
    (h1 : 0 < r1) (hlt : r1 < r2) (hQ : Q ≠ 0)
    (hT : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)
      = (r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2)) :
    r1 / 4 + 3 * Q ^ 2 / (4 * r1) < r2 / 4 + 3 * Q ^ 2 / (4 * r2) ∧
    r1 ^ 2 < 3 * Q ^ 2 ∧ 3 * Q ^ 2 < r2 ^ 2 ∧
    0 < -1 / r1 ^ 2 + 3 * Q ^ 2 / r1 ^ 4 ∧
    -1 / r2 ^ 2 + 3 * Q ^ 2 / r2 ^ 4 < 0 := by
  have h2 : 0 < r2 := lt_trans h1 hlt
  have hr1 : r1 ≠ 0 := h1.ne'
  have hr2 : r2 ≠ 0 := h2.ne'
  have hπ : π ≠ 0 := pi_ne_zero
  have hpi := pi_pos
  have hT' : (r1 ^ 2 - Q ^ 2) * r2 ^ 3 = (r2 ^ 2 - Q ^ 2) * r1 ^ 3 := by
    have e1 : (r1 - Q ^ 2 / r1) / (4 * π * r1 ^ 2)
        = (r1 ^ 2 - Q ^ 2) / (4 * π * r1 ^ 3) := by
      field_simp <;> ring
    have e2 : (r2 - Q ^ 2 / r2) / (4 * π * r2 ^ 2)
        = (r2 ^ 2 - Q ^ 2) / (4 * π * r2 ^ 3) := by
      field_simp <;> ring
    rw [e1, e2, div_eq_div_iff (by positivity) (by positivity)] at hT
    have h4 : (4 * π) ≠ 0 := by positivity
    have h5 : 4 * π * ((r1 ^ 2 - Q ^ 2) * r2 ^ 3)
        = 4 * π * ((r2 ^ 2 - Q ^ 2) * r1 ^ 3) := by
      linear_combination hT
    exact mul_left_cancel₀ h4 h5
  have hsub : r2 - r1 ≠ 0 := sub_ne_zero.2 (Ne.symm hlt.ne)
  have key : r1 ^ 2 * r2 ^ 2 = Q ^ 2 * (r1 ^ 2 + r1 * r2 + r2 ^ 2) := by
    apply mul_left_cancel₀ hsub
    linear_combination hT'
  have hsum : 0 < r1 ^ 2 + r1 * r2 + r2 ^ 2 := by
    nlinarith [mul_pos h1 h2, sq_nonneg r1, sq_nonneg r2]
  have hprod : 0 < (r1 ^ 2 + r1 * r2 + r2 ^ 2) * (3 * Q ^ 2 - r1 ^ 2) := by
    have e : (r1 ^ 2 + r1 * r2 + r2 ^ 2) * (3 * Q ^ 2 - r1 ^ 2)
        = r1 ^ 2 * (2 * r2 + r1) * (r2 - r1) := by
      linear_combination -3 * key
    rw [e]
    exact mul_pos (mul_pos (pow_pos h1 2) (by linarith)) (by linarith)
  have hr1lt : r1 ^ 2 < 3 * Q ^ 2 := by
    have := pos_of_mul_pos_right hprod hsum.le
    linarith
  have hr2gt : 3 * Q ^ 2 < r2 ^ 2 := by
    have hp := FixThermo.same_T_product r1 r2 Q h1 h2 hlt.ne hQ hT
    nlinarith [mul_lt_mul_of_pos_right hlt h2]
  have hsign1 : 0 < -1 / r1 ^ 2 + 3 * Q ^ 2 / r1 ^ 4 :=
    (FixThermo.heat_capacity_sign r1 Q h1).2.mpr hr1lt
  have hsign2 : -1 / r2 ^ 2 + 3 * Q ^ 2 / r2 ^ 4 < 0 := by
    have e : -1 / r2 ^ 2 + 3 * Q ^ 2 / r2 ^ 4
        = (3 * Q ^ 2 - r2 ^ 2) / r2 ^ 4 := by
      field_simp <;> ring
    rw [e]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact ⟨FixThermo.small_branch_preferred r1 r2 Q h1 hlt hQ hT,
    hr1lt, hr2gt, hsign1, hsign2⟩

/-- 種類:組立て(Landau 関数の大域的な最小の特徴付け)。
    強さ:F(W) = (1 − W²)²/2 は至るところ非負で、0 になるのは
    W = ±1 のときだけであり、W = 0 では F = 1/2 > 0、二階微分は
    −2 である。F が首の磁気のエネルギーである同定と、凝縮の
    力学(終点への到達)は型には入っていない。
    仮定:なし。 -/
theorem ix33_landau_global_minima :
    (∀ W : ℝ, 0 ≤ (1 - W ^ 2) ^ 2 / 2 ∧
      ((1 - W ^ 2) ^ 2 / 2 = 0 ↔ W = 1 ∨ W = -1)) ∧
    (fun W : ℝ => (1 - W ^ 2) ^ 2 / 2) 0 = 1 / 2 ∧
    HasDerivAt (fun W : ℝ => -2 * W * (1 - W ^ 2)) (-2) 0 := by
  refine ⟨fun W => ⟨by positivity, ?_⟩, by norm_num, Second.landau.2.1⟩
  constructor
  · intro h
    have h2 : (1 - W ^ 2) * (1 - W ^ 2) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 : (W - 1) * (W + 1) = 0 := by linear_combination -h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · have h4 : (W - 1) * (W + 1) = 0 := by linear_combination -h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-! ### はりねずみの次数 -/

/-- 種類:組立て(Jacobian の各点の値から次数の積分へ)。
    強さ:n = (sin θ cos φ, sin θ sin φ, cos θ) について
    n·(∂_θn × ∂_φn) の成分表示を球面で積分した次数が 1 であり、
    帽子の赤道での磁束 4π sin²(π/2) を 4π で割った値とも一致する。
    π₂(S²) = ℤ という分類と、次数が磁荷である同定は入力の側に
    あり、∂_θn、∂_φn の成分表示自体も型に書き込まれている。
    仮定:なし。 -/
theorem ix34_hedgehog_degree_from_jacobian :
    1 / (4 * π) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        (sin θ * cos φ) * ((cos θ * sin φ) * 0
            - (-sin θ) * (sin θ * cos φ))
          + (sin θ * sin φ) * ((-sin θ) * (-(sin θ * sin φ))
            - (cos θ * cos φ) * 0)
          + cos θ * ((cos θ * cos φ) * (sin θ * cos φ)
            - (cos θ * sin φ) * (-(sin θ * sin φ))) = 1 ∧
    4 * π * sin (π / 2) ^ 2 / (4 * π) = 1 := by
  have hcong : (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        (sin θ * cos φ) * ((cos θ * sin φ) * 0
            - (-sin θ) * (sin θ * cos φ))
          + (sin θ * sin φ) * ((-sin θ) * (-(sin θ * sin φ))
            - (cos θ * cos φ) * 0)
          + cos θ * ((cos θ * cos φ) * (sin θ * cos φ)
            - (cos θ * sin φ) * (-(sin θ * sin φ))))
      = ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, sin θ := by
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ _
    exact FixThermo.hedgehog_jacobian θ φ
  exact ⟨by rw [hcong]; exact FixThermo.hedgehog_degree,
    Second.hedgehog_charge⟩

end CFT.IXAssembly
