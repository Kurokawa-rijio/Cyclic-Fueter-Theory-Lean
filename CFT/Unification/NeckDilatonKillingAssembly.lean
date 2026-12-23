/-
  首の dilaton が選ぶ Killing ベクトルと、加速度と局所温度の
  分類の組立て。

  首の計量 −dt² + cos²(t/ℓ)dz² の上で、dilaton
  φ = A sin(t/ℓ) + cos(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ)) に対して
  ξ^t = φ_z/cos(t/ℓ)、ξ^z = −φ_t/cos(t/ℓ) とおくと、共変成分は
  ξ_t = −(B sinh(z/ℓ) + C cosh(z/ℓ))/ℓ、
  ξ_z = −cos(t/ℓ)φ_t となり、Killing 方程式
  ∇_(μξ_ν) = 0 をみたす。不変量 I = (A² + B² − C²)/ℓ² の符号で
  三つの類に分かれ、局所温度の式を仮定すれば
  (2πT_loc)² = a² − 1/ℓ² となる。温度と表面重力の関係と
  lapse の同定は仮定として明示し、結論には含めない。
-/
import CFT.Unification.NonemptyYamabeNeckAssembly

open Real

namespace CFT.NeckDilatonKilling

/-- dilaton が選ぶベクトルの共変 t 成分 ξ_t = −φ_z/cos(t/ℓ)。 -/
noncomputable def xiCovT (l B C z : ℝ) : ℝ := -(B * sinh (z / l) + C * cosh (z / l)) / l

/-- dilaton が選ぶベクトルの共変 z 成分 ξ_z = −cos(t/ℓ)φ_t。 -/
noncomputable def xiCovZ (l A B C t z : ℝ) : ℝ :=
  -cos (t / l)
    * ((A * cos (t / l)
        - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l)

/-- 種類：組立て定理（dilaton の明示形の偏微分の合成）。
    強さ：φ = A sin(t/ℓ) + cos(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ))
    についての実関数の主張。dilaton の一般解の分類は型に含めない。
    仮定：ℓ ≠ 0。
    結論：φ_t = (A cos(t/ℓ)
    − sin(t/ℓ)(B cosh(z/ℓ) + C sinh(z/ℓ)))/ℓ、
    φ_z = cos(t/ℓ)(B sinh(z/ℓ) + C cosh(z/ℓ))/ℓ である。 -/
theorem dilaton_partial_derivs (l A B C t z : ℝ) (hl : l ≠ 0) :
    HasDerivAt
        (fun s => A * sin (s / l)
          + cos (s / l) * (B * cosh (z / l) + C * sinh (z / l)))
        ((A * cos (t / l)
          - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l) t ∧
    HasDerivAt
        (fun s => A * sin (t / l)
          + cos (t / l) * (B * cosh (s / l) + C * sinh (s / l)))
        (cos (t / l) * (B * sinh (z / l) + C * cosh (z / l)) / l) z := by
  have hsin : HasDerivAt (fun s : ℝ => sin (s / l)) (cos (t / l) / l) t := by
    have h := (Real.hasDerivAt_sin (t / l)).comp t
      ((hasDerivAt_id' t).div_const l)
    convert h using 1 <;> ring
  have hcos : HasDerivAt (fun s : ℝ => cos (s / l)) (-sin (t / l) / l) t := by
    have h := (Real.hasDerivAt_cos (t / l)).comp t
      ((hasDerivAt_id' t).div_const l)
    convert h using 1 <;> ring
  have hsinh : HasDerivAt (fun s : ℝ => sinh (s / l)) (cosh (z / l) / l) z := by
    have h := (Real.hasDerivAt_sinh (z / l)).comp z
      ((hasDerivAt_id' z).div_const l)
    convert h using 1 <;> ring
  have hcosh : HasDerivAt (fun s : ℝ => cosh (s / l)) (sinh (z / l) / l) z := by
    have h := (Real.hasDerivAt_cosh (z / l)).comp z
      ((hasDerivAt_id' z).div_const l)
    convert h using 1 <;> ring
  constructor
  · have h := (hsin.const_mul A).add
      (hcos.mul_const (B * cosh (z / l) + C * sinh (z / l)))
    convert h using 1 <;> ring
  · have h := (hasDerivAt_const z (A * sin (t / l))).add
      (((hcosh.const_mul B).add (hsinh.const_mul C)).const_mul
        (cos (t / l)))
    convert h using 1 <;> ring

/-- 種類：組立て定理（dilaton の勾配から作るベクトルの成分と
    Killing 方程式の合成）。
    強さ：計量 −dt² + cos²(t/ℓ)dz² の Christoffel 記号
    Γ^t_zz = −cos(t/ℓ)sin(t/ℓ)/ℓ、
    Γ^z_tz = −sin(t/ℓ)/(ℓcos(t/ℓ)) を明示した座標成分の主張。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0。
    結論：ξ_t = −φ_z/cos(t/ℓ)、ξ_z = −cos(t/ℓ)φ_t であり、
    ∂_tξ_t = 0、∂_zξ_z − Γ^t_zzξ_t = 0、
    ∂_tξ_z + ∂_zξ_t − 2Γ^z_tzξ_z = 0 が成り立つ。 -/
theorem dilaton_killing_vector (l A B C t z : ℝ)
    (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) :
    xiCovT l B C z
        = -((cos (t / l) * (B * sinh (z / l) + C * cosh (z / l)) / l)
            / cos (t / l)) ∧
    xiCovZ l A B C t z
        = -cos (t / l)
            * ((A * cos (t / l)
                - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l) ∧
    deriv (fun _ : ℝ => xiCovT l B C z) t = 0 ∧
    deriv (fun s => xiCovZ l A B C t s) z
        - (-(cos (t / l) * sin (t / l) / l)) * xiCovT l B C z = 0 ∧
    deriv (fun s => xiCovZ l A B C s z) t
        + deriv (fun s => xiCovT l B C s) z
        - 2 * (-(sin (t / l) / (l * cos (t / l)))) * xiCovZ l A B C t z
      = 0 := by
  have hsinh : HasDerivAt (fun s : ℝ => sinh (s / l)) (cosh (z / l) / l) z := by
    have h := (Real.hasDerivAt_sinh (z / l)).comp z
      ((hasDerivAt_id' z).div_const l)
    convert h using 1 <;> ring
  have hcosh : HasDerivAt (fun s : ℝ => cosh (s / l)) (sinh (z / l) / l) z := by
    have h := (Real.hasDerivAt_cosh (z / l)).comp z
      ((hasDerivAt_id' z).div_const l)
    convert h using 1 <;> ring
  have hsin : HasDerivAt (fun s : ℝ => sin (s / l)) (cos (t / l) / l) t := by
    have h := (Real.hasDerivAt_sin (t / l)).comp t
      ((hasDerivAt_id' t).div_const l)
    convert h using 1 <;> ring
  have hcos : HasDerivAt (fun s : ℝ => cos (s / l)) (-sin (t / l) / l) t := by
    have h := (Real.hasDerivAt_cos (t / l)).comp t
      ((hasDerivAt_id' t).div_const l)
    convert h using 1 <;> ring
  have hDzT : HasDerivAt (fun s => xiCovT l B C s)
      (-(B * cosh (z / l) + C * sinh (z / l)) / l ^ 2) z := by
    have h := (((hsinh.const_mul B).add (hcosh.const_mul C)).neg).div_const l
    convert h using 1 <;> ring
  have hDzZ : HasDerivAt (fun s => xiCovZ l A B C t s)
      (cos (t / l) * sin (t / l)
        * (B * sinh (z / l) + C * cosh (z / l)) / l ^ 2) z := by
    have hS := (hcosh.const_mul B).add (hsinh.const_mul C)
    have h := (((hS.const_mul (sin (t / l))).const_sub
      (A * cos (t / l))).div_const l).const_mul (-cos (t / l))
    convert h using 1 <;> ring
  have hDtZ : HasDerivAt (fun s => xiCovZ l A B C s z)
      ((2 * A * sin (t / l) * cos (t / l)
        + (cos (t / l) ^ 2 - sin (t / l) ^ 2)
          * (B * cosh (z / l) + C * sinh (z / l))) / l ^ 2) t := by
    have hinner := ((hcos.const_mul A).sub
      (hsin.mul_const (B * cosh (z / l) + C * sinh (z / l)))).div_const l
    have h := hcos.neg.mul hinner
    convert h using 1 <;> ring
  refine ⟨?_, rfl, by simp, ?_, ?_⟩
  · simp only [xiCovT]
    field_simp [hc, hl] <;> ring
  · rw [hDzZ.deriv]
    simp only [xiCovT]
    field_simp [hl] <;> ring
  · rw [hDtZ.deriv, hDzT.deriv]
    simp only [xiCovZ]
    have hsc : sin (t / l) ^ 2 + cos (t / l) ^ 2 = 1 := sin_sq_add_cos_sq _
    have heq : (2 * A * sin (t / l) * cos (t / l)
          + (cos (t / l) ^ 2 - sin (t / l) ^ 2)
            * (B * cosh (z / l) + C * sinh (z / l))) / l ^ 2
        + -(B * cosh (z / l) + C * sinh (z / l)) / l ^ 2
        - 2 * (-(sin (t / l) / (l * cos (t / l))))
          * (-cos (t / l)
            * ((A * cos (t / l)
                - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
              / l))
        = (B * cosh (z / l) + C * sinh (z / l)) / l ^ 2
          * (sin (t / l) ^ 2 + cos (t / l) ^ 2 - 1) := by
      field_simp [hl, hc]
      linear_combination
        (l ^ 2 * cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))) * hsc
    rw [heq, hsc]
    simp

/-- 種類：組立て定理（dilaton の偏微分、Killing ベクトルの構成、
    不変量、三つの類、加速度と局所温度の分類の合成）。
    強さ：明示形の dilaton と、その勾配から作る Killing ベクトル
    についての点ごとの主張。dilaton の一般解の分類、温度と
    表面重力の関係（T = κ/2π と局所温度の式）、lapse の同定は
    型に含めず、最後の二つは仮定として明示する。
    仮定：ℓ ≠ 0、cos(t/ℓ) ≠ 0、N ≠ 0、ξ が時間的であること、
    N² = φ²/ℓ² − I、(2πT_loc)² = (I/ℓ²)/(φ²/ℓ² − I)。
    ここで I = (A² + B² − C²)/ℓ²。
    結論：dilaton の偏微分の式、Killing 方程式、不変量の式、
    (2πT_loc)² = a² − 1/ℓ²、A² + B² − C² の符号による
    a² と 1/ℓ² の大小の三分類、三つの類の代表例がすべて従う。 -/
theorem neck_temperature_killing_classification
    {l A B C t z N Tloc : ℝ}
    (hl : l ≠ 0) (hc : cos (t / l) ≠ 0) (hN : N ≠ 0)
    (htimelike :
      (A * cos (t / l)
          - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
        < (B * sinh (z / l) + C * cosh (z / l)) ^ 2)
    (hN2 : N ^ 2
      = (A * sin (t / l)
          + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
          / l ^ 2
        - (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2)
    (hT : (2 * π * Tloc) ^ 2
      = ((A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2 / l ^ 2)
        / ((A * sin (t / l)
            + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
            / l ^ 2
          - (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2)) :
    (HasDerivAt
        (fun s => A * sin (s / l)
          + cos (s / l) * (B * cosh (z / l) + C * sinh (z / l)))
        ((A * cos (t / l)
          - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l) t ∧
     HasDerivAt
        (fun s => A * sin (t / l)
          + cos (t / l) * (B * cosh (s / l) + C * sinh (s / l)))
        (cos (t / l) * (B * sinh (z / l) + C * cosh (z / l)) / l) z) ∧
    (xiCovT l B C z
        = -((cos (t / l) * (B * sinh (z / l) + C * cosh (z / l)) / l)
            / cos (t / l)) ∧
     deriv (fun _ : ℝ => xiCovT l B C z) t = 0 ∧
     deriv (fun s => xiCovZ l A B C t s) z
        - (-(cos (t / l) * sin (t / l) / l)) * xiCovT l B C z = 0 ∧
     deriv (fun s => xiCovZ l A B C s z) t
        + deriv (fun s => xiCovT l B C s) z
        - 2 * (-(sin (t / l) / (l * cos (t / l)))) * xiCovZ l A B C t z
      = 0) ∧
    (A * sin (t / l)
        + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
      - (-(A * cos (t / l)
            - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
        + (B * sinh (z / l) + C * cosh (z / l)) ^ 2)
      = A ^ 2 + B ^ 2 - C ^ 2 ∧
    (2 * π * Tloc) ^ 2
        = ((A * sin (t / l)
              + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
            / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2 ∧
    (0 < A ^ 2 + B ^ 2 - C ^ 2
        → 1 / l ^ 2
          < ((A * sin (t / l)
                + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
              / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 = 0
        → ((A * sin (t / l)
              + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
            / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 < 0
        → ((A * sin (t / l)
              + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
            / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 < 1 / l ^ 2) ∧
    (B ≠ 0 → C ≠ 0 →
      0 < (0 ^ 2 + B ^ 2 - 0 ^ 2) / l ^ 2
        ∧ (0 ^ 2 + B ^ 2 - B ^ 2) / l ^ 2 = 0
        ∧ (0 ^ 2 + 0 ^ 2 - C ^ 2) / l ^ 2 < 0) := by
  obtain ⟨hk1, -, hk3, hk4, hk5⟩ := dilaton_killing_vector l A B C t z hl hc
  obtain ⟨hT1, hT2, hT3, hT4⟩ :=
    CFT.NonemptyYamabeNeck.neck_temperature_of_dilaton
      hl hc hN htimelike hN2 hT
  exact ⟨dilaton_partial_derivs l A B C t z hl, ⟨hk1, hk3, hk4, hk5⟩,
    CFT.BridgeThermal.dilaton_invariant l A B C t z,
    hT1, hT2, hT3, hT4,
    fun hB hC => CFT.BridgeThermal.three_classes l B C hl hB hC⟩

end CFT.NeckDilatonKilling
