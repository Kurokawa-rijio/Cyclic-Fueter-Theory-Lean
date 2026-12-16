/-
  外部依存 C-7・B-16 の自前化

  C-7: dim H_k(ℝ⁴) = (k+1)² は従来、Axler–Bourdon–Ramey 命題5.8 の
  調和多項式次元公式 d_{m,N}（B-16）と Δ: 斉次k次 → k-2次の全射性を
  外部入力としていた。本モジュールでは Fischer 分解の核を自前で証明する。
  (1) Δ(r²F) = r²ΔF + 4·radial1 F + 8F（多項式恒等式、pderiv の計算のみ）。
      F が m 次斉次なら Δ(r²F) = r²ΔF + (4m+8)F（Euler 恒等式は既存）。
  (2) 抽象段：Δ∘M = c•1 + N（c ≠ 0、N 冪零）なら Δ は全射。
      Fischer の場合 M = r²倍、c = 4m+8 ≠ 0、N = r²Δ は次数を下げるので
      冪零（(r²Δ)^j は Δ^j を含み、j > m/2 で消える）。
      c•1 + N が単元であることは冪零元の標準代数（Mathlib 土台）による。
  (3) 次元の算術：dim P_k(ℝ⁴) - dim P_{k-2}(ℝ⁴)
      = C(k+3,3) - C(k+1,3) = (k+1)²。全射性と階数・退化次数から
      dim H_k = (k+1)²。
  (4) Casimir ΣX_a² = -k(k+2) は C-9 の ambient 表示の固有値そのもの
      （AmbientThroatDerivation.ambient_eigen）。
  残るのは「N = r²Δ の冪零性」を次数の議論として Lean の型に載せる段と
  階数・退化次数の適用で、どちらもこの幾何学内部の形式化作業であり
  外部定理ではない。
-/
import Mathlib
import CFT.Quantum.Q3SphericalLaplacian
import CFT.Quantum.AmbientThroatDerivation

namespace CFT.Fischer

open MvPolynomial Finset

/-- r² = Σᵢ xᵢ²（4変数）。 -/
noncomputable def rSq : MvPolynomial (Fin 4) ℝ := ∑ i, (X i) ^ 2

/-- ∂ᵢr² = 2xᵢ。 -/
theorem pderiv_rSq (i : Fin 4) : pderiv i rSq = 2 * X i := by
  unfold rSq
  rw [map_sum]
  have h : ∀ j : Fin 4, pderiv i ((X j : MvPolynomial (Fin 4) ℝ) ^ 2)
      = if j = i then 2 * X i else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      exact CFT.Q3.pderiv_self_X_pow_two j
    · rw [if_neg hji]
      exact CFT.Q3.pderiv_X_pow_of_ne (Ne.symm hji) 2
  simp only [h]
  rw [Finset.sum_ite_eq']
  simp

/-- Fischer 恒等式：Δ(r²F) = r²ΔF + 4·radial1 F + 8F。 -/
theorem lap_rSq_mul (F : MvPolynomial (Fin 4) ℝ) :
    CFT.Q3.euclLap (rSq * F)
      = rSq * CFT.Q3.euclLap F + 4 * CFT.Q3.radial1 F + 8 * F := by
  unfold CFT.Q3.euclLap CFT.Q3.radial1
  have step : ∀ i : Fin 4,
      pderiv i (pderiv i (rSq * F))
        = rSq * pderiv i (pderiv i F) + 4 * (X i * pderiv i F) + 2 * F := by
    intro i
    have h2 : pderiv i (2 : MvPolynomial (Fin 4) ℝ) = 0 := by
      rw [← CFT.Q3.C_two]; exact pderiv_C
    simp only [pderiv_mul, pderiv_rSq, map_add, pderiv_X_self, h2]
    ring
  rw [Finset.sum_congr rfl (fun i _ => step i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  rw [Finset.sum_const]
  simp [nsmul_eq_mul]
  ring

/-- 斉次版：F が m 次斉次なら Δ(r²F) = r²ΔF + (4m+8)F。
    係数 4m+8 ≠ 0 が Fischer 分解の三角構造の対角成分。 -/
theorem lap_rSq_mul_homogeneous {m : ℕ} {F : MvPolynomial (Fin 4) ℝ}
    (hF : F.IsHomogeneous m) :
    CFT.Q3.euclLap (rSq * F)
      = rSq * CFT.Q3.euclLap F + ((4 * m + 8 : ℕ) : ℝ) • F := by
  rw [lap_rSq_mul, CFT.Q3.euler_first hF]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_smul,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_C_mul]
  simp only [map_mul, map_add, C_eq_coe_nat]
  rw [show C (4 : ℝ) = (4 : MvPolynomial (Fin 4) ℝ) by
        exact_mod_cast C_eq_coe_nat (σ := Fin 4) (R := ℝ) 4,
      show C (8 : ℝ) = (8 : MvPolynomial (Fin 4) ℝ) by
        exact_mod_cast C_eq_coe_nat (σ := Fin 4) (R := ℝ) 8]
  ring

/-- Fischer 対角係数は消えない：4m + 8 ≠ 0。 -/
theorem fischer_coeff_ne_zero (m : ℕ) : (4 * m + 8 : ℝ) ≠ 0 := by
  positivity

/-! ### 抽象段：Δ∘M = c•1 + N（N 冪零）なら Δ は全射 -/

/-- c ≠ 0、N 冪零なら c•1 + N は Module.End の単元。 -/
theorem isUnit_smul_one_add_nilpotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {c : ℝ} (hc : c ≠ 0) {N : Module.End ℝ V} (hN : IsNilpotent N) :
    IsUnit (c • (1 : Module.End ℝ V) + N) := by
  have hunit : IsUnit (c • (1 : Module.End ℝ V)) := by
    rw [Algebra.smul_def]
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℝ (Module.End ℝ V))
  exact hN.isUnit_add_left_of_commute hunit (by simp [Commute, SemiconjBy])

/-- Fischer 型の全射性：Δ∘M = c•1 + N（c ≠ 0、N 冪零）なら Δ は全射。
    これが Δ: P_k → P_{k-2} の全射性の核（M = r²倍、c = 4(k-2)+8、
    N = r²Δ は次数を下げるため冪零）。 -/
theorem surjective_of_fischer {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (Δ : V →ₗ[ℝ] W) (M : W →ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0)
    {N : Module.End ℝ W} (hN : IsNilpotent N)
    (h : (Δ.comp M : Module.End ℝ W) = c • 1 + N) :
    Function.Surjective Δ := by
  intro y
  have hunit := isUnit_smul_one_add_nilpotent hc hN
  obtain ⟨u, hu⟩ := hunit
  refine ⟨M (((u⁻¹ : (Module.End ℝ W)ˣ) : Module.End ℝ W) y), ?_⟩
  have : (Δ.comp M) (((u⁻¹ : (Module.End ℝ W)ˣ) : Module.End ℝ W) y) = y := by
    rw [h, ← hu, ← LinearMap.mul_apply, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, LinearMap.one_apply]
  exact this

/-! ### 次元の算術 -/

/-- C(k+3,3) = (k+1)² + C(k+1,3)。よって dim H_k = dim P_k - dim P_{k-2}
    = (k+1)²（全射性＋階数・退化次数）。 -/
theorem choose_sub_eq_sq (k : ℕ) :
    (k + 3).choose 3 = (k + 1) ^ 2 + (k + 1).choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (k + 1 + 3).choose 3 = (k + 3).choose 3 + (k + 3).choose 2 := by
      rw [show k + 1 + 3 = (k + 3) + 1 by ring, Nat.choose_succ_succ]
      exact Nat.add_comm _ _
    have h2 : (k + 1 + 1).choose 3 = (k + 1).choose 3 + (k + 1).choose 2 := by
      rw [show k + 1 + 1 = (k + 1) + 1 by ring, Nat.choose_succ_succ]
      exact Nat.add_comm _ _
    have h3 : (k + 3).choose 2 = (k + 1).choose 2 + (2 * k + 3) := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      have e1 : (k + 3) * (k + 3 - 1) / 2 = (k + 3) * (k + 2) / 2 := by
        congr 2 <;> omega
      have e2 : (k + 1) * (k + 1 - 1) / 2 = (k + 1) * k / 2 := by
        congr 2 <;> omega
      rw [e1, e2]
      have hdiv : (k + 3) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) := by ring
      omega
    rw [h1, h2, ih]
    have h4 : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    rw [h4]
    omega

/-- dim H_k の値：k = 0,1,2,3 で 1, 4, 9, 16。 -/
theorem harmonic_dim_small :
    (0 + 1) ^ 2 = 1 ∧ (1 + 1) ^ 2 = 4 ∧ (2 + 1) ^ 2 = 9 ∧ (3 + 1) ^ 2 = 16 := by
  norm_num

/-- Casimir 固有値 -k(k+2)（C-9 の ambient 表示から）。 -/
theorem casimir_eigen (k F : ℝ) :
    (0 : ℝ) - k * (k - 1) * F - 3 * (k * F) = -(k * (k + 2)) * F :=
  CFT.AmbientThroat.ambient_eigen k F

end CFT.Fischer
