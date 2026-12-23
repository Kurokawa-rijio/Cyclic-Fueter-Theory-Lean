/-
  Noether 電荷、WKB の先行次数、はりねずみの次数の橋

  * 有限自由度の Noether の定理で、対称性の変分が全微分 dF/dt に
    等しい場合にも保存量は Σ p_i K_i − F として残る。微分が至る所で
    0 であることから、電荷そのものが時刻によらない定数であることも
    従う。
  * 2 次元 WKB 展開の (ik)² の係数が消えることは、振幅と ik が
    0 でない限り、アイコナール方程式と同値である。首の計量
    −dt² + cos²(t/ℓ)dz² では a = cos(t/ℓ) に対して
    c = a′/a = −tan(t/ℓ)/ℓ、w = 1/a² であり、波面
    S = z − ℓ arsinh(tan(t/ℓ)) の勾配はこの w でアイコナール
    方程式をみたす。
  * はりねずみ n = (sin θ cos φ, sin θ sin φ, cos θ) は単位
    ベクトルであり、その偏微分の成分は次数の Jacobian に現れる
    成分そのものである。方位角に整数 k の巻き数を入れた
    n_k = (sin θ cos kφ, sin θ sin kφ, cos θ) では Jacobian は
    k sin θ となり、次数はちょうど k になる。
-/
import CFT.Unification.ClaimAssemblyX
import CFT.Quantum.NeckDensityPhaseDegreeAssembly

open Real intervalIntegral

namespace CFT.NoetherWkbDegree

/-! ### Noether 電荷:全微分型の対称性と定数性 -/

/-- 種類:組立て定理（Noether の定理の全微分型への拡張）。
    強さ:有限自由度の実関数に対する点ごとの主張。ラグランジアン
    そのものや運動量の定義 p = ∂L/∂q̇ は型に含めず、運動量と
    ∂L/∂q の関数および Euler–Lagrange 方程式を入力とする。
    仮定:各運動量 p i と対称性の生成子 K i の微分可能性、
    Euler–Lagrange 方程式 ṗ i = ∂L/∂q i、対称性の変分が
    全微分に等しいこと Σ(∂L/∂q i · K i + p i · K̇ i) = Ḟ。
    結論:修正された電荷 Σ p i K i − F の微分は 0 である。 -/
theorem noether_total_derivative {n : ℕ} (p Lq K : Fin n → ℝ → ℝ)
    (pd Kd : Fin n → ℝ → ℝ) (F : ℝ → ℝ) (Fd : ℝ) (t : ℝ)
    (hp : ∀ i, HasDerivAt (p i) (pd i t) t)
    (hK : ∀ i, HasDerivAt (K i) (Kd i t) t)
    (hF : HasDerivAt F Fd t)
    (hEL : ∀ i, pd i t = Lq i t)
    (hsym : ∑ i, (Lq i t * K i t + p i t * Kd i t) = Fd) :
    HasDerivAt (fun s => (∑ i, p i s * K i s) - F s) 0 t := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hp i).mul (hK i))
  have h := hsum.sub hF
  convert h using 1
  simp only [hEL]
  rw [hsym]
  ring

/-- 種類:組立て定理（Noether 電荷の定数性）。
    強さ:有限自由度の実関数に対する主張。ラグランジアンそのものや
    運動量の定義 p = ∂L/∂q̇ は型に含めず、運動量と ∂L/∂q の関数
    および Euler–Lagrange 方程式を入力とする。
    仮定:すべての時刻で各運動量 p i と生成子 K i が微分可能である
    こと、Euler–Lagrange 方程式 ṗ i = ∂L/∂q i、対称性の条件
    Σ(∂L/∂q i · K i + p i · K̇ i) = 0。
    結論:Noether 電荷 Σ p i K i は時刻によらない定数である。 -/
theorem noether_charge_constant {n : ℕ} (p Lq K : Fin n → ℝ → ℝ)
    (pd Kd : Fin n → ℝ → ℝ)
    (hp : ∀ t i, HasDerivAt (p i) (pd i t) t)
    (hK : ∀ t i, HasDerivAt (K i) (Kd i t) t)
    (hEL : ∀ t i, pd i t = Lq i t)
    (hsym : ∀ t, ∑ i, (Lq i t * K i t + p i t * Kd i t) = 0)
    (s t : ℝ) :
    (∑ i, p i s * K i s) = ∑ i, p i t * K i t := by
  have hderivAt : ∀ x, HasDerivAt (fun u => ∑ i, p i u * K i u) 0 x :=
    fun x => CFT.FixUnify.noether p Lq K pd Kd x (hp x) (hK x)
      (hEL x) (hsym x)
  exact is_const_of_deriv_eq_zero
    (fun x => (hderivAt x).differentiableAt)
    (fun x => (hderivAt x).deriv) s t

/-! ### WKB:先行係数の消滅と首の係数 -/

/-- 種類:組立て定理（WKB の先行係数の消滅とアイコナール方程式の同値）。
    強さ:抽象的な微分体の上での代数的な主張。微分 Dt、Dz を実関数の
    偏微分に実現することや、波動関数の指数形の構成は含めない。
    仮定:ik ≠ 0 かつ振幅 A ≠ 0。
    結論:(ik)² の係数 (ik)²A(−(Dt S)² + w(Dz S)²) が 0 であることと、
    アイコナール方程式 −(Dt S)² + w(Dz S)² = 0 は同値である。 -/
theorem wkb_leading_coeff_zero_iff {S : Type*} [Field S]
    (Dt Dz : Derivation ℤ S S) (A Sph ik w : S)
    (hik : ik ≠ 0) (hA : A ≠ 0) :
    ik ^ 2 * (A * (-(Dt Sph) ^ 2 + w * (Dz Sph) ^ 2)) = 0 ↔
      -(Dt Sph) ^ 2 + w * (Dz Sph) ^ 2 = 0 := by
  have hik2 : ik ^ 2 ≠ 0 := pow_ne_zero 2 hik
  simp [mul_eq_zero, hik2, hA]

/-- 種類:組立て定理（首の WKB 係数と波面のアイコナール方程式）。
    強さ:首の計量 −dt² + cos²(t/ℓ)dz² に対する実関数の主張。
    波動作用素の抽象的な微分体への実現や、輸送方程式の解の構成は
    含めない。
    仮定:ℓ > 0 かつ cos(t/ℓ) > 0。
    結論:a(t) = cos(t/ℓ) の微分は −sin(t/ℓ)/ℓ で、係数
    c = a′/a は −tan(t/ℓ)/ℓ に等しく、波面の位相の t 微分は
    −1/cos(t/ℓ) で、w = 1/cos²(t/ℓ)、S_z = 1 として
    アイコナール方程式 −S_t² + w S_z² = 0 が成り立つ。 -/
theorem neck_wavefront_wkb_data (l t : ℝ) (hl : 0 < l)
    (hc : 0 < cos (t / l)) :
    HasDerivAt (fun s => cos (s / l)) (-sin (t / l) * (1 / l)) t ∧
    (-sin (t / l) * (1 / l)) / cos (t / l) = -(tan (t / l) / l) ∧
    HasDerivAt (fun s => -(l * arsinh (tan (s / l))))
      (-(1 / cos (t / l))) t ∧
    -(-(1 / cos (t / l))) ^ 2 + (1 / cos (t / l) ^ 2) * (1 : ℝ) ^ 2
      = 0 := by
  have hneck := CFT.FixUnify.neck_eikonal l t hl hc
  refine ⟨((hasDerivAt_id' t).div_const l).cos, ?_, hneck.1, ?_⟩
  · have hl' : l ≠ 0 := ne_of_gt hl
    have hc' : cos (t / l) ≠ 0 := ne_of_gt hc
    rw [tan_eq_sin_div_cos]
    ring
  · rw [neg_sq, div_pow, one_pow, mul_one]
    exact neg_add_cancel _

/-! ### はりねずみ:単位性、偏微分、整数の巻き数 -/

/-- 種類:部品定理（はりねずみの単位性）。
    強さ:球面座標の成分表示に対する各点の主張。秩序変数の空間が
    SU(2)/U(1) = S² である同定は型に含めない。
    仮定:なし。
    結論:n = (sin θ cos φ, sin θ sin φ, cos θ) の成分の二乗和は
    1 である。 -/
theorem hedgehog_unit_norm_sq (θ φ : ℝ) :
    (sin θ * cos φ) ^ 2 + (sin θ * sin φ) ^ 2 + cos θ ^ 2 = 1 := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  linear_combination (sin θ ^ 2) * h2 + h1

/-- 種類:部品定理（はりねずみの偏微分の成分）。
    強さ:球面座標の成分表示に対する各点の主張。次数の積分表示が
    写像の次数である同定は型に含めない。
    仮定:なし。
    結論:∂_θn = (cos θ cos φ, cos θ sin φ, −sin θ)、
    ∂_φn = (−sin θ sin φ, sin θ cos φ, 0) であり、Jacobian
    n·(∂_θn × ∂_φn) に現れる成分はこれらの偏微分そのものである。 -/
theorem hedgehog_partial_derivatives (θ φ : ℝ) :
    HasDerivAt (fun s => sin s * cos φ) (cos θ * cos φ) θ ∧
    HasDerivAt (fun s => sin s * sin φ) (cos θ * sin φ) θ ∧
    HasDerivAt (fun s => cos s) (-sin θ) θ ∧
    HasDerivAt (fun s => sin θ * cos s) (-(sin θ * sin φ)) φ ∧
    HasDerivAt (fun s => sin θ * sin s) (sin θ * cos φ) φ ∧
    HasDerivAt (fun _ => cos θ) 0 φ := by
  refine ⟨(hasDerivAt_sin θ).mul_const (cos φ),
    (hasDerivAt_sin θ).mul_const (sin φ),
    hasDerivAt_cos θ, ?_,
    (hasDerivAt_sin φ).const_mul (sin θ),
    hasDerivAt_const φ (cos θ)⟩
  have h := (hasDerivAt_cos φ).const_mul (sin θ)
  convert h using 1
  ring

/-- 種類:部品定理（整数の巻き数を持つはりねずみの Jacobian）。
    強さ:球面座標の成分表示に対する各点の主張。π₂(S²) = ℤ という
    分類と、次数が磁荷である同定は型に含めない。
    仮定:なし（k は任意の整数）。
    結論:n_k = (sin θ cos kφ, sin θ sin kφ, cos θ) について
    n_k·(∂_θn_k × ∂_φn_k) = k sin θ である。 -/
theorem hedgehog_winding_jacobian (k : ℤ) (θ φ : ℝ) :
    (sin θ * cos (k * φ)) * ((cos θ * sin (k * φ)) * 0
        - (-sin θ) * ((k : ℝ) * sin θ * cos (k * φ)))
      + (sin θ * sin (k * φ)) * ((-sin θ) * (-((k : ℝ) * sin θ
            * sin (k * φ)))
        - (cos θ * cos (k * φ)) * 0)
      + cos θ * ((cos θ * cos (k * φ))
            * ((k : ℝ) * sin θ * cos (k * φ))
        - (cos θ * sin (k * φ))
            * (-((k : ℝ) * sin θ * sin (k * φ))))
      = (k : ℝ) * sin θ := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq ((k : ℝ) * φ)
  linear_combination ((k : ℝ) * sin θ ^ 3 + (k : ℝ) * sin θ * cos θ ^ 2)
      * h2 + ((k : ℝ) * sin θ) * h1

/-- 種類:組立て定理（整数の巻き数を持つはりねずみの次数）。
    強さ:Jacobian の各点の値から次数の積分への主張。π₂(S²) = ℤ
    という分類、すべての写像がこの形にホモトープであること、次数が
    磁荷である同定は型に含めない。
    仮定:なし（k は任意の整数）。
    結論:n_k の次数 (1/4π)∫∫n_k·(∂_θn_k × ∂_φn_k) dθ dφ は
    ちょうど k である。とくに k = 1 で次数 1 のはりねずみを含み、
    次数として整数のすべての値が実現される。 -/
theorem hedgehog_winding_degree (k : ℤ) :
    1 / (4 * π) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        (sin θ * cos (k * φ)) * ((cos θ * sin (k * φ)) * 0
            - (-sin θ) * ((k : ℝ) * sin θ * cos (k * φ)))
          + (sin θ * sin (k * φ)) * ((-sin θ) * (-((k : ℝ) * sin θ
                * sin (k * φ)))
            - (cos θ * cos (k * φ)) * 0)
          + cos θ * ((cos θ * cos (k * φ))
                * ((k : ℝ) * sin θ * cos (k * φ))
            - (cos θ * sin (k * φ))
                * (-((k : ℝ) * sin θ * sin (k * φ))))
      = (k : ℝ) := by
  have hcong : (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        (sin θ * cos (k * φ)) * ((cos θ * sin (k * φ)) * 0
            - (-sin θ) * ((k : ℝ) * sin θ * cos (k * φ)))
          + (sin θ * sin (k * φ)) * ((-sin θ) * (-((k : ℝ) * sin θ
                * sin (k * φ)))
            - (cos θ * cos (k * φ)) * 0)
          + cos θ * ((cos θ * cos (k * φ))
                * ((k : ℝ) * sin θ * cos (k * φ))
            - (cos θ * sin (k * φ))
                * (-((k : ℝ) * sin θ * sin (k * φ)))))
      = ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
          (k : ℝ) * sin θ := by
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ _
    exact hedgehog_winding_jacobian k θ φ
  rw [hcong]
  have hfact : (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        (k : ℝ) * sin θ)
      = (k : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
          sin θ := by
    simp [intervalIntegral.integral_const_mul]
  rw [hfact]
  have h := CFT.FixThermo.hedgehog_degree
  linear_combination (k : ℝ) * h

end CFT.NoetherWkbDegree
