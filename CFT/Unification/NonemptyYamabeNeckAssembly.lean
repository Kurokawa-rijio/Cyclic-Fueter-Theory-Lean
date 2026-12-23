/-
  非空性の証人の値の同定、形の揺らぎの二次係数の整数次数での
  分類と共通係数からの縮退、具体的な dilaton から首の加速度と
  局所温度の分類への接続。

  弱い形の方程式の証人は存在だけではなく係数の値まで決まる。
  二次係数については、次数が自然数である場合の符号と下界、
  および全成分が共通の係数をもつという入力のもとでの縮退を
  述べる。第二変分の公式そのもの、全成分が共通の係数をもつ
  こと、温度と表面重力の関係は仮定として明示し、結論には
  含めない。
-/
import CFT.Unification.ClaimAssemblyX10B13
import CFT.Junction.RealFunctionJunction

open Real Set intervalIntegral

namespace CFT.NonemptyYamabeNeck

/-- 種類：組立て定理（弱い形の方程式の非空性と、係数を決める
    定理の合成）。
    強さ：帽子と首をつないだ時間対称な切り口における実関数の
    弱い形の方程式についての主張。
    仮定：0 < l、s ≠ 0、a < lπ/2 < b。
    結論：弱い形の方程式をみたす係数 j が存在し、その値は
    s/l で、0 ではない。 -/
theorem nonempty_color_explicit_witness {l s a b : ℝ}
    (hl : 0 < l) (hs : s ≠ 0)
    (ha : a < l * π / 2) (hb : l * π / 2 < b) :
    ∃ j : ℝ, j = s / l ∧ j ≠ 0 ∧
      ∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) →
        Continuous φ' → φ a = 0 → φ b = 0 →
        -((∫ x in a..l * π / 2, CFT.RJ.capFlux l s x * φ' x)
            + ∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ' x)
          = (∫ x in a..l * π / 2, CFT.RJ.capFluxD l s x * φ x)
            + (∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ x)
            + j * φ (l * π / 2) := by
  obtain ⟨j, hj⟩ := CFT.RJ.rj_color_nonempty l s a b
  have hval := CFT.RJ.rj_color_dumbbell hl hs ha hb hj
  exact ⟨j, hval.1, hval.2, hj⟩

/-- 種類：組立て定理（弱い形の方程式の非空性と、係数を決める
    定理の合成）。
    強さ：帽子と首をつないだ時間対称な切り口における面積半径
    の二階微分の弱い形の方程式についての主張。面密度との関係
    は係数を決める定理の仮定として、補助的な面密度の値を選ぶ
    ことでみたす。
    仮定：0 < l、a < lπ/2 < b。
    結論：弱い形の方程式をみたす係数 m が存在し、その値は
    0 である。 -/
theorem nonempty_slice_explicit_witness {l a b : ℝ}
    (hl : 0 < l) (ha : a < l * π / 2) (hb : l * π / 2 < b) :
    ∃ m : ℝ, m = 0 ∧
      ∀ φ φ' : ℝ → ℝ, (∀ x, HasDerivAt φ (φ' x) x) →
        Continuous φ' → φ a = 0 → φ b = 0 →
        -((∫ x in a..l * π / 2, CFT.RJ.capR1 l x * φ' x)
            + ∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ' x)
          = (∫ x in a..l * π / 2, CFT.RJ.capR2 l x * φ x)
            + (∫ x in (l * π / 2)..b, (fun _ => (0 : ℝ)) x * φ x)
            + m * φ (l * π / 2) := by
  obtain ⟨m, hm⟩ := CFT.RJ.rj_slice_nonempty l a b
  have hl0 : l ≠ 0 := hl.ne'
  have hπ : π ≠ 0 := pi_ne_zero
  have hσ : 8 * π * (1 : ℝ) * (-m / (4 * π * l)) = -2 / l * m := by
    field_simp <;> ring
  have hval := CFT.RJ.rj_slice_dumbbell (G := 1) (σ := -m / (4 * π * l))
    hl one_ne_zero ha hb hm hσ
  exact ⟨m, hval.1, hm⟩

/-- 種類：組立て定理（二次係数の因数分解と自然数の次数の
    分類の合成）。
    強さ：係数を表す多項式 k(k + n − 1) − n についての実数の
    主張。k が球面調和関数の次数であること、この多項式が
    第二変分の係数であることは型に含めない。
    仮定：0 < n、k は自然数。
    結論：k = 0 では係数は −n、k = 1 では 0、k ≥ 2 では
    n + 2 以上である。 -/
theorem yamabe_nat_degree_classification {n : ℝ} (hn : 0 < n)
    (k : ℕ) :
    (k = 0 → (k : ℝ) * ((k : ℝ) + n - 1) - n = -n)
      ∧ (k = 1 → (k : ℝ) * ((k : ℝ) + n - 1) - n = 0)
      ∧ (2 ≤ k → n + 2 ≤ (k : ℝ) * ((k : ℝ) + n - 1) - n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [hk]
    push_cast
    ring
  · intro hk
    rw [hk]
    push_cast
    ring
  · intro hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [CFT.OS.os_yamabe_factor]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 2 by linarith)
      (show (0 : ℝ) ≤ (k : ℝ) + n + 1 by linarith)]

/-- 種類：組立て定理（共通の係数という入力と、S⁹ の k = 2 の
    係数の値の合成）。
    強さ：54 個の実数 c i についての主張。全成分が共通の係数
    をもつことは仮定として明示する。その理由である対称性は
    型に含めない。
    仮定：すべての i について c i は k = 2、n = 9 の二次係数
    の多項式の値に等しい。
    結論：任意の二成分は等しく、その共通の値は 11 である。 -/
theorem yamabe_common_coefficient_degeneracy {c : Fin 54 → ℝ}
    (h : ∀ i, c i = (2 : ℝ) * (2 + 9 - 1) - 9) :
    ∀ i j, c i = c j ∧ c i = 11 := by
  intro i j
  have h11 : (2 : ℝ) * (2 + 9 - 1) - 9 = 11 := CFT.OS.os_shape_S9.1
  exact ⟨by rw [h i, h j], by rw [h i, h11]⟩

/-- 種類：組立て定理（具体的な dilaton の不変量と、加速度と
    局所温度の分類の合成）。
    強さ：dilaton
    φ = A sin(t/l) + cos(t/l)(B cosh(z/l) + C sinh(z/l)) と、
    その勾配の成分から作る P、Q についての点ごとの主張。
    Killing ベクトルの構成、表面重力と温度の関係は型に
    含めない。最後の関係は (2π Tloc)² の式として仮定する。
    仮定：l ≠ 0、cos(t/l) ≠ 0、N ≠ 0、P² < Q²、
    N² = φ²/l² − I、(2π Tloc)² = (I/l²)/(φ²/l² − I)。
    ここで I = (A² + B² − C²)/l²。
    結論：(2π Tloc)² は固有加速度の二乗から 1/l² を引いた
    ものに等しく、A² + B² − C² の符号が正・零・負に応じて
    固有加速度の二乗は 1/l² より大きい・等しい・小さい。 -/
theorem neck_temperature_of_dilaton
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
    (2 * π * Tloc) ^ 2
        = ((A * sin (t / l)
              + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
            / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2
      ∧ (0 < A ^ 2 + B ^ 2 - C ^ 2
          → 1 / l ^ 2
            < ((A * sin (t / l)
                  + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
                / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2)
      ∧ (A ^ 2 + B ^ 2 - C ^ 2 = 0
          → ((A * sin (t / l)
                + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
              / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2)
      ∧ (A ^ 2 + B ^ 2 - C ^ 2 < 0
          → ((A * sin (t / l)
                + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
              / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 < 1 / l ^ 2) := by
  have hinv := CFT.BridgeThermal.dilaton_invariant l A B C t z
  have hP : A * cos (t / l)
        - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))
      = l * ((A * cos (t / l)
          - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l) := by
    field_simp [hl] <;> ring
  have hQ : B * sinh (z / l) + C * cosh (z / l)
      = l * ((B * sinh (z / l) + C * cosh (z / l)) * cos (t / l) / l)
          / cos (t / l) := by
    field_simp [hl, hc] <;> ring
  have hξ : -(((B * sinh (z / l) + C * cosh (z / l)) * cos (t / l) / l)
        / cos (t / l)) ^ 2
      + cos (t / l) ^ 2
        * (-((A * cos (t / l)
            - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l)
          / cos (t / l)) ^ 2 < 0 := by
    have heq : -(((B * sinh (z / l) + C * cosh (z / l)) * cos (t / l) / l)
          / cos (t / l)) ^ 2
        + cos (t / l) ^ 2
          * (-((A * cos (t / l)
              - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l)
            / cos (t / l)) ^ 2
        = ((A * cos (t / l)
              - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) ^ 2
            - (B * sinh (z / l) + C * cosh (z / l)) ^ 2) / l ^ 2 := by
      field_simp [hl, hc] <;> ring
    rw [heq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr htimelike)
      (sq_pos_of_ne_zero hl)
  have hmain := CFT.ClaimAssemblyX10B13.neck_temperature_acceleration_classification
    (φ := A * sin (t / l)
      + cos (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
    (P := A * cos (t / l)
      - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l)))
    (Q := B * sinh (z / l) + C * cosh (z / l))
    (A := A) (B := B) (C := C) (l := l)
    (φt := (A * cos (t / l)
      - sin (t / l) * (B * cosh (z / l) + C * sinh (z / l))) / l)
    (φz := (B * sinh (z / l) + C * cosh (z / l)) * cos (t / l) / l)
    (c := cos (t / l))
    (I := (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2)
    (N := N) (Tloc := Tloc)
    hl hc hN hinv hP hQ rfl hξ hN2 hT
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end CFT.NonemptyYamabeNeck
