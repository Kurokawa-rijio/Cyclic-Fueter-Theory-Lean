/-
  Schur の補題と不変 Hermite 形式の一意性（有限次元）。

  複素有限次元内積空間 `E` 上の作用素族 `U` が既約であるとは、
  `U` の全ての作用素で不変な部分空間が自明なもの（`⊥` と `⊤`）
  しかないことである。このとき次が成り立つ。

  * `U` の全ての作用素と可換な作用素はスカラー倍である
    （Schur の補題。固有空間の不変性による）。
  * さらにその作用素が対称（自己共役）なら、スカラーは実数である。
  * `U` がユニタリ（内積を保つ）で既約なら、`U` で不変な
    Hermite 半双線形形式は、与えられた内積の実スカラー倍である。
    特に正定値な不変形式は内積の正の実スカラー倍であり、
    不変内積は正の定数倍を除いて一意である。

  最後の主張の証明は、Riesz 表現により不変形式を
  `B x y = ⟪T x, y⟫` と表す対称作用素 `T` を作り、不変性から
  `T` が `U` と可換であることを導いて Schur の補題に帰着させる。

  ここでの既約性・ユニタリ性・不変性は全て仮定として明示する。
  無限次元の場合（例えば群のユニタリ表現の分類）は扱わない。
-/
import Mathlib

namespace CFT.InvariantInnerProduct

open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E] {ι : Type*}

/-- 作用素族の既約性: 全ての作用素で不変な部分空間は
自明なものしかない。 -/
def IsIrreducibleFamily (U : ι → E →ₗ[ℂ] E) : Prop :=
  ∀ W : Submodule ℂ E, (∀ i, ∀ x ∈ W, U i x ∈ W) → W = ⊥ ∨ W = ⊤

omit [FiniteDimensional ℂ E] [Nontrivial E] in
/-- 内積による分離: 全てのベクトルとの内積が一致すれば等しい。 -/
theorem eq_of_forall_inner_eq {u v : E}
    (h : ∀ y : E, ⟪u, y⟫ = ⟪v, y⟫) : u = v := by
  have h0 : ⟪u - v, u - v⟫ = 0 := by
    rw [inner_sub_left, h (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Schur の補題（有限次元）: 既約な作用素族の全ての作用素と
可換な作用素はスカラー倍である。証明は固有空間の不変性による:
固有値は代数閉体上の有限次元性から存在し、その固有空間は
可換性により族で不変、非自明であるため全体に一致する。 -/
theorem exists_smul_of_commute_of_irreducible
    (U : ι → E →ₗ[ℂ] E) (hirr : IsIrreducibleFamily U)
    (T : E →ₗ[ℂ] E) (hcomm : ∀ i x, U i (T x) = T (U i x)) :
    ∃ μ : ℂ, ∀ x, T x = μ • x := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  refine ⟨μ, fun x => ?_⟩
  have hinv : ∀ i, ∀ x ∈ Module.End.eigenspace T μ,
      U i x ∈ Module.End.eigenspace T μ := by
    intro i x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← hcomm i x, hx, map_smul]
  have hW : Module.End.eigenspace T μ = ⊤ := by
    rcases hirr (Module.End.eigenspace T μ) hinv with h | h
    · exact absurd h hμ
    · exact h
  have hx : x ∈ Module.End.eigenspace T μ := by
    rw [hW]
    exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hx

/-- 対称作用素に対する Schur の補題: 既約な作用素族と可換な
対称（自己共役）作用素は実スカラー倍である。 -/
theorem exists_real_smul_of_symmetric_commute_of_irreducible
    (U : ι → E →ₗ[ℂ] E) (hirr : IsIrreducibleFamily U)
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hcomm : ∀ i x, U i (T x) = T (U i x)) :
    ∃ c : ℝ, ∀ x, T x = (c : ℂ) • x := by
  obtain ⟨μ, hμ⟩ := exists_smul_of_commute_of_irreducible U hirr T hcomm
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 : ⟪T x, x⟫ = ⟪x, T x⟫ := hT x x
  rw [hμ x, inner_smul_left, inner_smul_right] at h1
  simp only [starRingEnd_apply] at h1
  have hstar : star μ = μ :=
    mul_right_cancel₀ (inner_self_ne_zero.mpr hx) h1
  have him : μ.im = 0 := by
    have h2 := congrArg Complex.im hstar
    simp [Complex.star_def] at h2
    linarith
  refine ⟨μ.re, fun y => ?_⟩
  rw [hμ y]
  congr 1
  exact Complex.ext (by simp) (by simp [him])

omit [Nontrivial E] in
/-- Hermite 半双線形形式の作用素による表現: 第一変数について
共役線形、第二変数について線形な Hermite 形式 `B` に対し、
`B x y = ⟪T x, y⟫` を満たす対称作用素 `T` が存在する
（Riesz 表現による）。 -/
theorem exists_symmetric_operator_of_hermitian_form
    (B : E → E → ℂ)
    (hBadd_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hBsmul_left : ∀ (a : ℂ) x y, B (a • x) y = star a * B x y)
    (hBadd_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hBsmul_right : ∀ (a : ℂ) x y, B x (a • y) = a * B x y)
    (hBherm : ∀ x y, star (B x y) = B y x) :
    ∃ T : E →ₗ[ℂ] E, (∀ x y, B x y = ⟪T x, y⟫) ∧ T.IsSymmetric := by
  -- 第二変数についての線形汎関数
  let φ : E → E →ₗ[ℂ] ℂ := fun x =>
    { toFun := B x
      map_add' := hBadd_right x
      map_smul' := fun a y => by simp [hBsmul_right a x y] }
  -- Riesz 表現による代表ベクトル
  let Tfun : E → E := fun x =>
    (InnerProductSpace.toDual ℂ E).symm (LinearMap.toContinuousLinearMap (φ x))
  have hT : ∀ x y, ⟪Tfun x, y⟫ = B x y := by
    intro x y
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hadd : ∀ x₁ x₂, Tfun (x₁ + x₂) = Tfun x₁ + Tfun x₂ := by
    intro x₁ x₂
    apply eq_of_forall_inner_eq
    intro y
    rw [hT, hBadd_left, ← hT x₁ y, ← hT x₂ y, inner_add_left]
  have hsmul : ∀ (a : ℂ) x, Tfun (a • x) = a • Tfun x := by
    intro a x
    apply eq_of_forall_inner_eq
    intro y
    rw [hT, hBsmul_left, ← hT x y, inner_smul_left, starRingEnd_apply]
  let T : E →ₗ[ℂ] E :=
    { toFun := Tfun, map_add' := hadd, map_smul' := fun a x => hsmul a x }
  refine ⟨T, fun x y => (hT x y).symm, ?_⟩
  intro x y
  show ⟪Tfun x, y⟫ = ⟪x, Tfun y⟫
  rw [hT x y, ← inner_conj_symm, hT y x]
  simp only [starRingEnd_apply]
  exact (hBherm y x).symm

/-- 不変 Hermite 形式の一意性: ユニタリで既約な作用素族で不変な
Hermite 半双線形形式は、内積の実スカラー倍である。 -/
theorem exists_real_smul_inner_of_invariant
    (U : ι → E →ₗ[ℂ] E) (hirr : IsIrreducibleFamily U)
    (hU : ∀ i x y, ⟪U i x, U i y⟫ = ⟪x, y⟫)
    (B : E → E → ℂ)
    (hBadd_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hBsmul_left : ∀ (a : ℂ) x y, B (a • x) y = star a * B x y)
    (hBadd_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hBsmul_right : ∀ (a : ℂ) x y, B x (a • y) = a * B x y)
    (hBherm : ∀ x y, star (B x y) = B y x)
    (hBinv : ∀ i x y, B (U i x) (U i y) = B x y) :
    ∃ c : ℝ, ∀ x y, B x y = (c : ℂ) * ⟪x, y⟫ := by
  obtain ⟨T, hB, hT⟩ := exists_symmetric_operator_of_hermitian_form B
    hBadd_left hBsmul_left hBadd_right hBsmul_right hBherm
  -- ユニタリ作用素は単射、有限次元では全射
  have hUinj : ∀ i, Function.Injective (U i) := by
    intro i a b hab
    have h0 : U i (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hnorm : ⟪a - b, a - b⟫ = 0 := by
      rw [← hU i (a - b) (a - b), h0]
      simp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hUsurj : ∀ i, Function.Surjective (U i) :=
    fun i => LinearMap.surjective_of_injective (hUinj i)
  -- 不変性から `T` は族と可換
  have hcomm : ∀ i x, U i (T x) = T (U i x) := by
    intro i x
    apply eq_of_forall_inner_eq
    intro y
    obtain ⟨z, rfl⟩ := hUsurj i y
    calc ⟪U i (T x), U i z⟫ = ⟪T x, z⟫ := hU i (T x) z
      _ = B x z := (hB x z).symm
      _ = B (U i x) (U i z) := (hBinv i x z).symm
      _ = ⟪T (U i x), U i z⟫ := hB (U i x) (U i z)
  obtain ⟨c, hc⟩ :=
    exists_real_smul_of_symmetric_commute_of_irreducible U hirr T hT hcomm
  refine ⟨c, fun x y => ?_⟩
  rw [hB x y, hc x, inner_smul_left]
  simp

/-- 不変内積の一意性: ユニタリで既約な作用素族で不変な正定値
Hermite 形式は、内積の正の実スカラー倍である。すなわち不変内積は
正の定数倍を除いて一意に決まる。 -/
theorem exists_pos_real_smul_inner_of_invariant
    (U : ι → E →ₗ[ℂ] E) (hirr : IsIrreducibleFamily U)
    (hU : ∀ i x y, ⟪U i x, U i y⟫ = ⟪x, y⟫)
    (B : E → E → ℂ)
    (hBadd_left : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hBsmul_left : ∀ (a : ℂ) x y, B (a • x) y = star a * B x y)
    (hBadd_right : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hBsmul_right : ∀ (a : ℂ) x y, B x (a • y) = a * B x y)
    (hBherm : ∀ x y, star (B x y) = B y x)
    (hBinv : ∀ i x y, B (U i x) (U i y) = B x y)
    (hBpos : ∀ x : E, x ≠ 0 → 0 < (B x x).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, B x y = (c : ℂ) * ⟪x, y⟫ := by
  obtain ⟨c, hc⟩ := exists_real_smul_inner_of_invariant U hirr hU B
    hBadd_left hBsmul_left hBadd_right hBsmul_right hBherm hBinv
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos := hBpos x hx
  rw [hc x x] at hpos
  have hre : ((c : ℂ) * ⟪x, x⟫).re = c * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hre] at hpos
  exact ⟨c, pos_of_mul_pos_left hpos
    (le_of_lt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))), hc⟩

end CFT.InvariantInnerProduct
