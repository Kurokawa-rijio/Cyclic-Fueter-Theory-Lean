/-
  II.4：Codazzi の方程式と σ₁・σ₂ 一定からなる 1 段目の一次方程式の一般解と、構造式・両立条件。

  Ricci の固有値 x = λ₀、y = λ₁、z = λ₂ が相異なる点で、未知数 D_ki = e_k λ_i（9 個）と接続の係数 G_ijk = Γ_ijk（i, j について反対称、9 個）についての
  一次方程式：Codazzi の方程式 (∇_k Ric)_ij = (∇_i Ric)_kj、e_k σ₁ = 0、e_k σ₂ = 0 を考える。
  一般解は、四つの自由な数 (α, β, γ, η) で次のように書ける（`codazzi_general_solution`、解の空間はちょうど 4 次元）：
    D₀ = α(x−y)(x−z)·(−(y−z), x−z, −(x−y))、 D₁ = β(x−y)(y−z)·(−(y−z), x−z, −(x−y))、 D₂ = −γ(x−z)(y−z)·(−(y−z), x−z, −(x−y))
    Γ₀₁₀ = β(y−z)²、Γ₀₁₁ = −α(x−z)²、Γ₀₁₂ = η(x−z)(y−z)、Γ₀₂₀ = −γ(y−z)²、Γ₀₂₁ = η(x−y)(y−z)、Γ₀₂₂ = α(x−y)²、
    Γ₁₂₀ = η(x−y)(x−z)、Γ₁₂₁ = γ(x−z)²、Γ₁₂₂ = β(x−y)²
  「一般解」は、点ごとの一次方程式（1 段目）の解の全体の意味。枠そのもの（計量）の存在は、両立条件（2 段目、II.5）の問題で、ここでは扱わない。
-/
import CFT.Geometry.StrongClaimRangeAssembly
import CFT.Cartan.BjVanishesOnC2
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic

namespace CFT.Cartan

set_option maxHeartbeats 2000000

/-- (∇_k Ric)_ij を D と G で書いたもの（定義、`Frame.nablaRic` と同じ式） -/
def nab {K : Type*} [CommRing K] (l : Fin 3 → K) (D : Fin 3 → Fin 3 → K) (G : Fin 3 → Fin 3 → Fin 3 → K) (k i j : Fin 3) : K :=
  (if i = j then D k i else 0) - ∑ x, G x i k * ricD l x j - ∑ x, G x j k * ricD l i x

/-- 1 段目の一次方程式（定義） -/
structure Stage1 {K : Type*} [CommRing K] (l : Fin 3 → K) (D : Fin 3 → Fin 3 → K) (G : Fin 3 → Fin 3 → Fin 3 → K) : Prop where
  skew : ∀ i j k, G i j k = -G j i k
  codazzi : ∀ k i j, nab l D G k i j = nab l D G i k j
  sig1 : ∀ k, D k 0 + D k 1 + D k 2 = 0
  sig2 : ∀ k, D k 0 * (l 1 + l 2) + D k 1 * (l 0 + l 2) + D k 2 * (l 0 + l 1) = 0

/-- 一般解の D（定義）、f = (α, β, γ, η) -/
def genD {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) (k i : Fin 3) : K :=
  ![f 0 * (l 0 - l 1) * (l 0 - l 2), f 1 * (l 0 - l 1) * (l 1 - l 2), -(f 2 * (l 0 - l 2) * (l 1 - l 2))] k
    * ![-(l 1 - l 2), l 0 - l 2, -(l 0 - l 1)] i

/-- 一般解の Γ_01k、Γ_02k、Γ_12k（定義） -/
def gen01 {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) : Fin 3 → K :=
  ![f 1 * (l 1 - l 2) ^ 2, -(f 0 * (l 0 - l 2) ^ 2), f 3 * (l 0 - l 2) * (l 1 - l 2)]
def gen02 {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) : Fin 3 → K :=
  ![-(f 2 * (l 1 - l 2) ^ 2), f 3 * (l 0 - l 1) * (l 1 - l 2), f 0 * (l 0 - l 1) ^ 2]
def gen12 {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) : Fin 3 → K :=
  ![f 3 * (l 0 - l 1) * (l 0 - l 2), f 2 * (l 0 - l 2) ^ 2, f 1 * (l 0 - l 1) ^ 2]

/-- 一般解の Γ（定義） -/
def genG {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) (i j k : Fin 3) : K :=
  ![![0, gen01 l f k, gen02 l f k], ![-gen01 l f k, 0, gen12 l f k], ![-gen02 l f k, -gen12 l f k, 0]] i j

/-- 定理（中）：上の式は解 -/
theorem gen_solves {K : Type*} [CommRing K] (l : Fin 3 → K) (f : Fin 4 → K) : Stage1 l (genD l f) (genG l f) := by
  constructor
  · intro i j k
    fin_cases i <;> fin_cases j <;> simp [genG]
  · intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [nab, genD, genG, gen01, gen02, gen12, ricD, Fin.sum_univ_three] <;> ring
  · intro k
    fin_cases k <;> simp [genD] <;> ring
  · intro k
    fin_cases k <;> simp [genD] <;> ring

/-- 定理（重）：Codazzi の方程式と σ₁・σ₂ 一定（`Stage1`）の一般解。固有値が相異なるとき、解は (α, β, γ, η) とちょうど 1 対 1 に対応する -/
theorem codazzi_general_solution (l : Fin 3 → ℝ) (h01 : l 0 ≠ l 1) (h02 : l 0 ≠ l 2) (h12 : l 1 ≠ l 2)
    (D : Fin 3 → Fin 3 → ℝ) (G : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Stage1 l D G ↔ ∃! f : Fin 4 → ℝ, D = genD l f ∧ G = genG l f := by
  have n01 := sub_ne_zero.2 h01
  have n02 := sub_ne_zero.2 h02
  have n12 := sub_ne_zero.2 h12
  constructor
  · intro H
    have d : ∀ i k, G i i k = 0 := fun i k => by linarith [H.skew i i k]
    have m10 := fun k => H.skew 1 0 k
    have m20 := fun k => H.skew 2 0 k
    have m21 := fun k => H.skew 2 1 k
    have cod : ∀ k i j, (if i = j then D k i else 0) - (G 0 i k * ricD l 0 j + G 1 i k * ricD l 1 j + G 2 i k * ricD l 2 j)
          - (G 0 j k * ricD l i 0 + G 1 j k * ricD l i 1 + G 2 j k * ricD l i 2)
        = (if k = j then D i k else 0) - (G 0 k i * ricD l 0 j + G 1 k i * ricD l 1 j + G 2 k i * ricD l 2 j)
          - (G 0 j i * ricD l k 0 + G 1 j i * ricD l k 1 + G 2 j i * ricD l k 2) := fun k i j => by
      have h := H.codazzi k i j
      simpa only [nab, Fin.sum_univ_three] using h
    have c010 := cod 0 1 0
    have c011 := cod 0 1 1
    have c012 := cod 0 1 2
    have c020 := cod 0 2 0
    have c021 := cod 0 2 1
    have c022 := cod 0 2 2
    have c121 := cod 1 2 1
    have c122 := cod 1 2 2
    simp only [ricD, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero, zero_sub, d, zero_mul, m10, m20, m21]
      at c010 c011 c012 c020 c021 c022 c121 c122
    obtain ⟨a, ha⟩ : ∃ a, G 0 2 2 = a * (l 0 - l 1) ^ 2 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 2 n01)).symm⟩
    obtain ⟨b, hb⟩ : ∃ b, G 1 2 2 = b * (l 0 - l 1) ^ 2 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 2 n01)).symm⟩
    obtain ⟨g, hg⟩ : ∃ g, G 1 2 1 = g * (l 0 - l 2) ^ 2 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 2 n02)).symm⟩
    obtain ⟨e, he⟩ : ∃ e, G 0 1 2 = e * ((l 0 - l 2) * (l 1 - l 2)) := ⟨_, (div_mul_cancel₀ _ (mul_ne_zero n02 n12)).symm⟩
    have s0 := H.sig1 0
    have s1 := H.sig1 1
    have s2 := H.sig1 2
    have q0 := H.sig2 0
    have q1 := H.sig2 1
    have q2 := H.sig2 2
    have D02 : D 0 2 = -a * (l 0 - l 1) ^ 2 * (l 0 - l 2) := by linear_combination c022 - (l 0 - l 2) * ha
    have D01 : D 0 1 = a * (l 0 - l 1) * (l 0 - l 2) ^ 2 :=
      mul_left_cancel₀ n01 (by linear_combination -((l 1 + l 2) * s0 - q0) + (l 2 - l 0) * D02)
    have D00 : D 0 0 = -a * (l 0 - l 1) * (l 0 - l 2) * (l 1 - l 2) := by linear_combination s0 - D01 - D02
    have G011 : G 0 1 1 = -a * (l 0 - l 2) ^ 2 := mul_left_cancel₀ n01 (by linear_combination c011 - D01)
    have D12 : D 1 2 = -b * (l 0 - l 1) ^ 2 * (l 1 - l 2) := by linear_combination c122 - (l 1 - l 2) * hb
    have D10 : D 1 0 = -b * (l 0 - l 1) * (l 1 - l 2) ^ 2 :=
      mul_left_cancel₀ n01 (by linear_combination ((l 0 + l 2) * s1 - q1) + (l 1 - l 2) * D12)
    have D11 : D 1 1 = b * (l 0 - l 1) * (l 0 - l 2) * (l 1 - l 2) := by linear_combination s1 - D10 - D12
    have G010 : G 0 1 0 = b * (l 1 - l 2) ^ 2 := mul_left_cancel₀ n01 (by linear_combination -c010 - D10)
    have D21 : D 2 1 = -g * (l 0 - l 2) ^ 2 * (l 1 - l 2) := by linear_combination -c121 - (l 1 - l 2) * hg
    have D20 : D 2 0 = g * (l 0 - l 2) * (l 1 - l 2) ^ 2 :=
      mul_left_cancel₀ n02 (by linear_combination ((l 0 + l 1) * s2 - q2) - (l 1 - l 2) * D21)
    have D22 : D 2 2 = g * (l 0 - l 1) * (l 0 - l 2) * (l 1 - l 2) := by linear_combination s2 - D20 - D21
    have G020 : G 0 2 0 = -g * (l 1 - l 2) ^ 2 := mul_left_cancel₀ n02 (by linear_combination -c020 - D20)
    have G120 : G 1 2 0 = e * (l 0 - l 1) * (l 0 - l 2) := mul_left_cancel₀ n12 (by linear_combination -c021 + (l 0 - l 1) * he)
    have G021 : G 0 2 1 = e * (l 0 - l 1) * (l 1 - l 2) := mul_left_cancel₀ n02 (by linear_combination c012 + (l 1 - l 2) * G120)
    refine ⟨![a, b, g, e], ⟨?_, ?_⟩, ?_⟩
    · funext k i
      fin_cases k <;> fin_cases i <;> simp [genD, D00, D01, D02, D10, D11, D12, D20, D21, D22] <;> ring
    · funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [genG, gen01, gen02, gen12, d, m10, m20, m21, ha, hb, hg, he, G010, G011, G020, G021, G120] <;> ring
    · rintro f ⟨-, hG⟩
      have f0 := congrFun (congrFun (congrFun hG 0) 2) 2
      have f1 := congrFun (congrFun (congrFun hG 1) 2) 2
      have f2 := congrFun (congrFun (congrFun hG 1) 2) 1
      have f3 : G 0 1 2 = f 3 * (l 0 - l 2) * (l 1 - l 2) := congrFun (congrFun (congrFun hG 0) 1) 2
      rw [ha] at f0
      rw [hb] at f1
      rw [hg] at f2
      rw [he] at f3
      simp [genG, gen01, gen02, gen12] at f0 f1 f2
      funext i
      fin_cases i
      · exact (f0.resolve_right n01).symm
      · exact (f1.resolve_right n01).symm
      · exact (f2.resolve_right n02).symm
      · exact (mul_right_cancel₀ (mul_ne_zero n02 n12)
          (show e * ((l 0 - l 2) * (l 1 - l 2)) = f 3 * ((l 0 - l 2) * (l 1 - l 2)) by linear_combination f3)).symm
  · rintro ⟨f, ⟨rfl, rfl⟩, -⟩
    exact gen_solves l f

/-- 定理（重）：C2 の枠では、固有値の微分と接続の係数が、実際に一般解の形である -/
theorem frame_general {R : Type*} [CommRing R] [Algebra ℚ R] {F : Frame R} {l : Fin 3 → R} (H : C2 F l) :
    (∀ k i, F.e k (l i) = genD l ![alpha F l, beta F l, gamma F l, eta F l] k i) ∧
      ∀ i j k, F.Γ i j k = genG l ![alpha F l, beta F l, gamma F l, eta F l] i j k := by
  constructor
  · intro k i
    fin_cases k <;> fin_cases i
    · refine H.pD00.trans ?_; simp [genD]; ring
    · refine H.pD01.trans ?_; simp [genD]; ring
    · refine H.pD02.trans ?_; simp [genD]; ring
    · refine H.pD10.trans ?_; simp [genD]; ring
    · refine H.pD11.trans ?_; simp [genD]; ring
    · refine H.pD12.trans ?_; simp [genD]; ring
    · refine H.pD20.trans ?_; simp [genD]; ring
    · refine H.pD21.trans ?_; simp [genD]; ring
    · refine H.pD22.trans ?_; simp [genD]; ring
  · have a1 : ∀ k, F.Γ 0 1 k = gen01 l ![alpha F l, beta F l, gamma F l, eta F l] k := by
      intro k
      fin_cases k
      · refine H.pG010.trans ?_; simp [gen01]; ring
      · refine H.pG011.trans ?_; simp [gen01]; ring
      · refine H.pG012.trans ?_; simp [gen01]; ring
    have a2 : ∀ k, F.Γ 0 2 k = gen02 l ![alpha F l, beta F l, gamma F l, eta F l] k := by
      intro k
      fin_cases k
      · refine H.pG020.trans ?_; simp [gen02]; ring
      · refine H.pG021.trans ?_; simp [gen02]; ring
      · refine H.pG022.trans ?_; simp [gen02]; ring
    have a3 : ∀ k, F.Γ 1 2 k = gen12 l ![alpha F l, beta F l, gamma F l, eta F l] k := by
      intro k
      fin_cases k
      · refine H.pG120.trans ?_; simp [gen12]; ring
      · refine H.pG121.trans ?_; simp [gen12]; ring
      · refine H.pG122.trans ?_; simp [gen12]; ring
    intro i j k
    fin_cases i <;> fin_cases j
    · exact F.Γ_diag 0 k
    · exact a1 k
    · exact a2 k
    · exact (F.metric 1 0 k).trans (congrArg Neg.neg (a1 k))
    · exact F.Γ_diag 1 k
    · exact a3 k
    · exact (F.metric 2 0 k).trans (congrArg Neg.neg (a2 k))
    · exact (F.metric 2 1 k).trans (congrArg Neg.neg (a3 k))
    · exact F.Γ_diag 2 k

/-- 見出し II.4（組立て定理・重）。
    (1) Codazzi の方程式（と σ₁, σ₂ 一定）の 1 段目の一般解：相異なる固有値の点で、解は (α, β, γ, η) とちょうど 1 対 1
    (2) C2 の枠では、e_k λ_i と Γ は実際にその形
    (3) 構造式（曲率 = Ricci の固有値から決まる形）、Bochner の両立条件、固有値が一致するとき 1 段目の式だけでは
        Γ₀₂₂ の公式が成り立たない例（λ = 0、Ric = diag λ は課していない）（`ii4_headline_assembly`）
    (4) 第一段階の両立条件（C2 の枠なら成り立つ必要条件。十分性＝枠の存在は述べない）：曲率の構造式の 9 本（S…）、固有値の二階微分の可換性の 9 本（T…）、これらから出る代数の条件 B = 0 -/
theorem ii4_headline :
    (∀ l : Fin 3 → ℝ, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → ∀ D G, Stage1 l D G ↔ ∃! f : Fin 4 → ℝ, D = genD l f ∧ G = genG l f) ∧
    (type_of% @frame_general.{0}) ∧ (type_of% @CFT.StrongClaimRange.ii4_headline_assembly.{0}) ∧
    ((type_of% @C2.S0101.{0}) ∧ (type_of% @C2.S0102.{0}) ∧ (type_of% @C2.S0112.{0}) ∧ (type_of% @C2.S0201.{0}) ∧
      (type_of% @C2.S0202.{0}) ∧ (type_of% @C2.S0212.{0}) ∧ (type_of% @C2.S1201.{0}) ∧ (type_of% @C2.S1202.{0}) ∧
      (type_of% @C2.S1212.{0}) ∧ (type_of% @C2.T001.{0}) ∧ (type_of% @C2.T002.{0}) ∧ (type_of% @C2.T012.{0}) ∧
      (type_of% @C2.T101.{0}) ∧ (type_of% @C2.T102.{0}) ∧ (type_of% @C2.T112.{0}) ∧ (type_of% @C2.T201.{0}) ∧
      (type_of% @C2.T202.{0}) ∧ (type_of% @C2.T212.{0}) ∧ (type_of% @C2.Bj_frame.{0})) :=
  ⟨fun l h1 h2 h3 D G => codazzi_general_solution l h1 h2 h3 D G, @frame_general, @CFT.StrongClaimRange.ii4_headline_assembly,
    @C2.S0101, @C2.S0102, @C2.S0112, @C2.S0201, @C2.S0202, @C2.S0212, @C2.S1201, @C2.S1202, @C2.S1212,
    @C2.T001, @C2.T002, @C2.T012, @C2.T101, @C2.T102, @C2.T112, @C2.T201, @C2.T202, @C2.T212, @C2.Bj_frame⟩

end CFT.Cartan

