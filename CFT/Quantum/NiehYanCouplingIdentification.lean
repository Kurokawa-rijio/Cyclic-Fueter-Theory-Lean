/-
  Nieh–Yan 型結合の同定：捩れのベクトル部分 v と軸性部分 a の
  二次部門における接続変分と四フェルミオン係数。

  規格化は次の二次形式を採る。スカラー曲率の二次部分は
  -6v² + 6a²、Holst 型の量 H の二次部分は 24va、T∧T の
  二次部分は 48va である。したがって H - (1/2)T∧T の二次部分は
  消える。作用に H/(2γ) を入れると交差項は (12/γ)va になる。

  非最小結合の追加の交差項を 48η·va と書くと、全交差係数は
  c(γ, η) = 12/γ + 48η である。軸性カレントの源を s とし、
  密度を L = -6v² + 6a² + cva + sa とする。このファイルでは
  変分の厳密展開、停留方程式の解の一意性、オンシェル密度、
  c = 0 となる結合の同定、および自己双対 γ = i における
  実結合との両立不可能性を証明する。

  範囲の明示：係数 -6、6、24、48 は上記の規格化として置いた
  二次部門の入力であり、四脚場と接続の連続体変分からこれらの
  係数とテンソル部分の分離を導く段はここでは扱わない。また、
  幾何学の統合作用が最小結合 η = 0、Nieh–Yan 型の置き換え
  c = 0、その他のいずれに当たるかは、ここでは決めない。
  γ = i は自己双対部門の値としてのみ扱い、全面には適用しない。
-/
import Mathlib

namespace CFT.NiehYanCoupling

open intervalIntegral

/-- 全交差係数：Holst 項の寄与 12/γ と非最小結合の寄与 48η の和。 -/
noncomputable def crossCoeff (γ η : ℝ) : ℝ := 12 / γ + 48 * η

/-- 捩れの二次部門の密度。v はベクトル部分、a は軸性部分、
    s は軸性カレントの源、c は全交差係数。 -/
noncomputable def torsionDensity (c s v a : ℝ) : ℝ :=
  -6 * v ^ 2 + 6 * a ^ 2 + c * v * a + s * a

/-- 停留点の軸性部分。 -/
noncomputable def aStar (c s : ℝ) : ℝ := -12 * s / (144 + c ^ 2)

/-- 停留点のベクトル部分。 -/
noncomputable def vStar (c s : ℝ) : ℝ := -c * s / (144 + c ^ 2)

/-- Nieh–Yan 型の組合せ H - (1/2)T∧T の二次部分は消える：
    24va - (48va)/2 = 0。 -/
theorem ny_quadratic_cancels (v a : ℝ) :
    24 * v * a - (48 * v * a) / 2 = 0 := by ring

/-- Holst 項 H/(2γ) の二次部分は交差項 (12/γ)va である。 -/
theorem holst_quadratic_cross {γ : ℝ} (hγ : γ ≠ 0) (v a : ℝ) :
    (24 * v * a) / (2 * γ) = (12 / γ) * v * a := by
  field_simp
  ring

/-- 交差係数が消えるのは η = -1/(4γ) のときに限る。
    Nieh–Yan 型の置き換えはこの結合に対応する。 -/
theorem cross_eq_zero_iff {γ η : ℝ} (hγ : γ ≠ 0) :
    crossCoeff γ η = 0 ↔ η = -1 / (4 * γ) := by
  unfold crossCoeff
  constructor
  · intro h
    have h1 : η = -(12 / γ) / 48 := by linarith
    rw [h1]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- η = -1/(4γ) のとき交差係数は 0 である。 -/
theorem cross_of_ny {γ : ℝ} (hγ : γ ≠ 0) :
    crossCoeff γ (-1 / (4 * γ)) = 0 :=
  (cross_eq_zero_iff hγ).2 rfl

/-- 密度の平方完成：v 方向は負、a 方向は正の二乗項に分かれ、
    残りがオンシェル値 -6s²/(144 + c²) である。 -/
theorem density_square_completion (c s v a : ℝ) :
    torsionDensity c s v a
      = -6 * (v - c * a / 12) ^ 2
        + (144 + c ^ 2) / 24 * (a + 12 * s / (144 + c ^ 2)) ^ 2
        - 6 * s ^ 2 / (144 + c ^ 2) := by
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  unfold torsionDensity
  field_simp
  ring

/-- v 方向の変分の厳密展開。一次項の係数が接続変分の
    v 成分の方程式 -12v + ca = 0 を与える。 -/
theorem variation_v (c s v a h : ℝ) :
    torsionDensity c s (v + h) a
      = torsionDensity c s v a + h * (-12 * v + c * a) - 6 * h ^ 2 := by
  unfold torsionDensity
  ring

/-- a 方向の変分の厳密展開。一次項の係数が接続変分の
    a 成分の方程式 12a + cv + s = 0 を与える。 -/
theorem variation_a (c s v a k : ℝ) :
    torsionDensity c s v (a + k)
      = torsionDensity c s v a + k * (12 * a + c * v + s) + 6 * k ^ 2 := by
  unfold torsionDensity
  ring

/-- 停留点は二つの接続変分方程式を満たす。 -/
theorem stationary_equations (c s : ℝ) :
    -12 * vStar c s + c * aStar c s = 0
      ∧ c * vStar c s + 12 * aStar c s + s = 0 := by
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  unfold vStar aStar
  constructor <;> field_simp <;> ring

/-- 停留点は一意である：実の交差係数 c に対して分母
    144 + c² は消えず、方程式の解は表示された点のみである。 -/
theorem stationary_unique {c s v a : ℝ}
    (hv : -12 * v + c * a = 0)
    (ha : c * v + 12 * a + s = 0) :
    v = vStar c s ∧ a = aStar c s := by
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  have ha' : (144 + c ^ 2) * a = -12 * s := by
    have h1 : c * (-12 * v + c * a) = 0 := by rw [hv]; ring
    nlinarith [h1, ha]
  have hv' : (144 + c ^ 2) * v = -c * s := by
    have h1 : 12 * (-12 * v + c * a) = 0 := by rw [hv]; ring
    have h2 : c * (c * v + 12 * a + s) = 0 := by rw [ha]; ring
    nlinarith [h1, h2]
  unfold vStar aStar
  constructor
  · rw [eq_div_iff h]
    linarith [hv']
  · rw [eq_div_iff h]
    linarith [ha']

/-- オンシェル密度は四フェルミオン係数 -6/(144 + c²) と
    源の二乗 s² の積である。 -/
theorem onshell_density (c s : ℝ) :
    torsionDensity c s (vStar c s) (aStar c s)
      = -6 * s ^ 2 / (144 + c ^ 2) := by
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  unfold torsionDensity vStar aStar
  field_simp
  ring

/-- オンシェル密度は源と停留点の積の半分 s·a*/2 に等しい。 -/
theorem onshell_eq_half_source (c s : ℝ) :
    torsionDensity c s (vStar c s) (aStar c s) = s * aStar c s / 2 := by
  rw [onshell_density]
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  unfold aStar
  field_simp
  ring

/-- 最小結合 η = 0 ではオンシェル密度は
    -(s²/24)·γ²/(1 + γ²) である。γ 依存性はこの因子に残る。 -/
theorem onshell_minimal {γ s : ℝ} (hγ : γ ≠ 0) :
    torsionDensity (crossCoeff γ 0) s
        (vStar (crossCoeff γ 0) s) (aStar (crossCoeff γ 0) s)
      = -(s ^ 2 / 24) * (γ ^ 2 / (1 + γ ^ 2)) := by
  rw [onshell_density]
  have h1 : (144 : ℝ) + (crossCoeff γ 0) ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  unfold crossCoeff
  field_simp
  ring

/-- Nieh–Yan 型の置き換え c = 0 では停留点は a* = -s/12、
    v* = 0 で、オンシェル密度は -s²/24 となり γ に依らない。 -/
theorem onshell_ny (s : ℝ) :
    aStar 0 s = -s / 12 ∧ vStar 0 s = 0
      ∧ torsionDensity 0 s (vStar 0 s) (aStar 0 s) = -s ^ 2 / 24 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold aStar; ring
  · unfold vStar; ring
  · rw [onshell_density]; ring

/-- オンシェル密度が Einstein–Cartan の値 -s²/24 に一致するのは
    （s ≠ 0 のとき）c = 0 のときに限る。 -/
theorem onshell_ec_iff {c s : ℝ} (hs : s ≠ 0) :
    torsionDensity c s (vStar c s) (aStar c s) = -s ^ 2 / 24
      ↔ c = 0 := by
  rw [onshell_density]
  have h : (144 : ℝ) + c ^ 2 ≠ 0 := by positivity
  constructor
  · intro heq
    have h1 : -6 * s ^ 2 * 24 = -s ^ 2 * (144 + c ^ 2) := by
      have := (div_eq_div_iff h (by norm_num : (24 : ℝ) ≠ 0)).1 heq
      linarith [this]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hc : c ^ 2 = 0 := by
      have h2 : s ^ 2 * c ^ 2 = 0 := by nlinarith [h1]
      exact (mul_eq_zero.1 h2).resolve_left hs2
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.1 hc
  · intro hc
    rw [hc]
    ring

/-- 結合の同定の組立て：オンシェル密度が Einstein–Cartan の
    値に一致するのは η = -1/(4γ) のときに限る。 -/
theorem ny_coupling_identification {γ η s : ℝ}
    (hγ : γ ≠ 0) (hs : s ≠ 0) :
    torsionDensity (crossCoeff γ η) s
        (vStar (crossCoeff γ η) s) (aStar (crossCoeff γ η) s)
      = -s ^ 2 / 24
      ↔ η = -1 / (4 * γ) := by
  rw [onshell_ec_iff hs, cross_eq_zero_iff hγ]

/-- 最小結合の γ 依存因子 γ²/(1 + γ²) は 0 以上 1 未満である。 -/
theorem minimal_factor_bounds (γ : ℝ) :
    0 ≤ γ ^ 2 / (1 + γ ^ 2) ∧ γ ^ 2 / (1 + γ ^ 2) < 1 := by
  have h : (0 : ℝ) < 1 + γ ^ 2 := by positivity
  constructor
  · positivity
  · rw [div_lt_one h]
    linarith [sq_nonneg γ]

/-- 最小結合の因子 ρ = γ²/(1 + γ²) から γ² = ρ/(1 - ρ) と
    復元できる。決まるのは γ² であって γ の符号ではない。 -/
theorem gamma_sq_of_factor {γ ρ : ℝ}
    (hρ : ρ = γ ^ 2 / (1 + γ ^ 2)) :
    γ ^ 2 = ρ / (1 - ρ) := by
  have h : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  have hρ1 : (1 : ℝ) - ρ ≠ 0 := by
    rw [hρ]
    have hlt := (minimal_factor_bounds γ).2
    intro hc
    linarith
  rw [hρ]
  field_simp

/-- 最小結合のオンシェル密度は γ の符号に依らない。
    四フェルミオン係数だけでは γ の符号は決まらない。 -/
theorem onshell_minimal_sign {γ s : ℝ} (hγ : γ ≠ 0) :
    torsionDensity (crossCoeff γ 0) s
        (vStar (crossCoeff γ 0) s) (aStar (crossCoeff γ 0) s)
      = torsionDensity (crossCoeff (-γ) 0) s
          (vStar (crossCoeff (-γ) 0) s) (aStar (crossCoeff (-γ) 0) s) := by
  rw [onshell_minimal hγ, onshell_minimal (neg_ne_zero.2 hγ)]
  ring_nf

/-- 交差係数の等値類：(γ, η) と (γ', η') が同じ交差係数を
    与えるのは η - η' = 1/(4γ') - 1/(4γ) のときに限る。
    η が自由なら四フェルミオン係数だけでは γ は決まらない。 -/
theorem cross_eq_iff {γ γ' η η' : ℝ}
    (hγ : γ ≠ 0) (hγ' : γ' ≠ 0) :
    crossCoeff γ η = crossCoeff γ' η'
      ↔ η - η' = 1 / (4 * γ') - 1 / (4 * γ) := by
  unfold crossCoeff
  constructor
  · intro h
    have h1 : η - η' = (12 / γ' - 12 / γ) / 48 := by linarith [h]
    rw [h1]
    field_simp
    ring
  · intro h
    have h1 : 48 * (η - η') = 12 / γ' - 12 / γ := by
      rw [h]; field_simp; ring
    linarith [h1]

/-- 同じ交差係数を与える結合は同じ停留点とオンシェル密度を
    与える。 -/
theorem same_cross_same_onshell {γ γ' η η' s : ℝ}
    (h : crossCoeff γ η = crossCoeff γ' η') :
    aStar (crossCoeff γ η) s = aStar (crossCoeff γ' η') s
      ∧ torsionDensity (crossCoeff γ η) s
          (vStar (crossCoeff γ η) s) (aStar (crossCoeff γ η) s)
        = torsionDensity (crossCoeff γ' η') s
            (vStar (crossCoeff γ' η') s) (aStar (crossCoeff γ' η') s) := by
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 二次形式は不定である：v 方向では負、a 方向では正。
    停留点は極値ではなく、最小化として扱ってはならない。 -/
theorem density_indefinite {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    torsionDensity c 0 t 0 < 0 ∧ 0 < torsionDensity c 0 0 t := by
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  unfold torsionDensity
  constructor <;> nlinarith [ht2]

/-- 有限モード和のオンシェル値：共通の交差係数 c のもとで
    各モードを停留させると、和は係数 -6/(144 + c²) と
    源の二乗和の積になる。 -/
theorem onshell_finite_sum {ι : Type*} (t : Finset ι)
    (c : ℝ) (s : ι → ℝ) :
    ∑ i ∈ t, torsionDensity c (s i) (vStar c (s i)) (aStar c (s i))
      = (-6 / (144 + c ^ 2)) * ∑ i ∈ t, (s i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [onshell_density]
  ring

/-- 連続体の点ごとの停留を積分した形：源 s(x) に対して
    停留密度の積分は係数 -6/(144 + c²) と ∫s(x)²dx の積である。
    これは点ごとの代数の積分であり、接続の関数空間における
    変分の定式化そのものではない。 -/
theorem onshell_integral (c : ℝ) (s : ℝ → ℝ) (x y : ℝ) :
    ∫ u in x..y, torsionDensity c (s u) (vStar c (s u)) (aStar c (s u))
      = (-6 / (144 + c ^ 2)) * ∫ u in x..y, (s u) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  change torsionDensity c (s u) (vStar c (s u)) (aStar c (s u))
    = -6 / (144 + c ^ 2) * (s u) ^ 2
  rw [onshell_density]
  ring

/-- 最小結合の因子と κ(γ) = γ/(1 + γ²) の関係：
    γ²/(1 + γ²) = γ·κ(γ) = 1 - 1/(1 + γ²)。 -/
theorem factor_kappa_relation (γ : ℝ) :
    γ ^ 2 / (1 + γ ^ 2) = γ * (γ / (1 + γ ^ 2))
      ∧ γ ^ 2 / (1 + γ ^ 2) = 1 - 1 / (1 + γ ^ 2) := by
  have h : (1 : ℝ) + γ ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- 自己双対 γ = i の最小結合では交差係数は -12i で、
    停留方程式は源 s = 0 を強制する。s ≠ 0 なら解はない。
    これは自己双対部門に限る主張である。 -/
theorem selfdual_minimal_no_solution {v a s : ℂ}
    (hv : -12 * v + (12 / Complex.I) * a = 0)
    (ha : (12 / Complex.I) * v + 12 * a + s = 0) :
    s = 0 := by
  have hc : (12 : ℂ) / Complex.I = -12 * Complex.I := by
    field_simp
  rw [hc] at hv ha
  have hvv : v = -Complex.I * a := by linear_combination (-1 / 12 : ℂ) * hv
  rw [hvv] at ha
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ha - (12 * a) * hI

/-- 自己双対 γ = i で交差係数を消す結合は η = i/4 であり、
    実数ではない。実の η では交差係数の虚部が -12 に残り、
    消すことはできない。 -/
theorem selfdual_ny_not_real (η : ℝ) :
    12 / Complex.I + 48 * (η : ℂ) ≠ 0
      ∧ 12 / Complex.I + 48 * (Complex.I / 4) = 0
      ∧ (Complex.I / 4).im ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    simp at him
  · have hc : (12 : ℂ) / Complex.I = -12 * Complex.I := by field_simp
    rw [hc]; ring
  · simp

end CFT.NiehYanCoupling
