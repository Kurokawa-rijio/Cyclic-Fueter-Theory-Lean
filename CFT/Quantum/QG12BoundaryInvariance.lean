/-
  QG12 負モードの有無・第2段 (a) (2026-11-22): 境界項の不変性

  命題帳 QG12-2: 積分レベルでの境界項の不変性の証明と、無限個の負モードの
  数え上げ。この段では前半の「境界項の不変性」を、動径の境界汎関数
  B(U) = (3π/4G)·U(R)·R³·U'(R) (QG7c-2c-1 の差し引き済み GHY 項の一般形)
  について証明する。QG12-1 (QG12ConformalFactor) では全作用の ε 展開と
  二階微分を「B・Y の ε 不変性を仮定として明示」した形で定理化したが、
  この段で B の不変性が外れる:
  * 摂動 U(ε) = U₀ + εφ について、φ(R) = 0 かつ φ'(R) = 0 なら
    B(U(ε)) = B(U₀) (すべての ε)。
  * φ が半径 R₀ の内側に台をもつ (R₀ ≤ |t| なら φ(t) = 0) なら、
    R₀ < R の球面では φ(R) = 0 かつ deriv φ R = 0 (φ は R の近傍で 0)。
    すなわちコンパクト台の摂動は境界項を変えない。
  * U = U_T の場合、B は QG7c-2c-1 の qg7cGHYSub に一致し、その値は
    -(3πℓ²/8G)(1 + R⁻²)。
  * したがって B(ε) := qg12Boundary G (U₀ + εφ) は ε の定数関数で、
    QG12-1 の qg12_total_second_deriv の仮定 hB が満たされ、全作用の
    二階微分は 2·(-c·|∇φ|²) になる (qg12_total_second_deriv_with_boundary)。
  残り: QG12-2b (無限個の負モードの数え上げ。台が互いに素なバンプの
  無限族と、∫|∇φ|² > 0 の積分レベルの正値性が要る)、輪郭回転後の
  TT モードの負モードの有無 (Gross–Perry–Yaffe 1982 は命題帳の記載のみで
  未確認)、QG7c-3 の振幅 e^{-ΔS} の意味への反映。
  sympy で照合済み (/tmp/qg12_2a_check.py): B(U₀+εφ) − B(U₀) = 0、
  B(U_T) = -(3πℓ²/8G)(1+R⁻²)、2·(-c·π²) = -3π/(4G)。
  定理 9 件、定義 1 件。
-/
import CFT.Quantum.QG12ConformalFactor
import CFT.Quantum.QG7cBoundaryFlux
import Mathlib.Tactic

open Filter
open scoped Topology

namespace CFT.QG12

/-- 一般の動径プロファイル U に対する差し引き済み GHY 境界項
    (3π/4G)·U(R)·R³·U'(R)。QG7c-2c-1 の qg7cGHYSub は U = U_T の場合。
    球面 S_R 上の境界積分 ∫_{S_R} U ∂_n U dS = 2π²R³UU' に (3/8πG) を
    かけたものが (3π/4G)·U·R³·U' になる (QG7c-2c-1 の頭注を参照)。 -/
noncomputable def qg12Boundary (G : ℝ) (U : ℝ → ℝ) (R : ℝ) : ℝ :=
  (3 * Real.pi / (4 * G)) * U R * R ^ 3 * deriv U R

/-- U = U_T の場合、境界汎関数は QG7c-2c-1 の qg7cGHYSub に一致する。 -/
theorem qg12_boundary_eq_ghySub {G l R : ℝ} (hR : R ≠ 0) :
    qg12Boundary G (fun r => CFT.QG7c.qg7cUT l r) R
      = CFT.QG7c.qg7cGHYSub G l R := by
  have hder : deriv (fun r => CFT.QG7c.qg7cUT l r) R
      = CFT.QG7c.qg7cUTDeriv l R :=
    (CFT.QG7c.qg7c_ut_hasDerivAt hR).deriv
  simp only [qg12Boundary, CFT.QG7c.qg7cGHYSub]
  rw [hder]

/-- 摂動したプロファイルの R での値: φ(R) = 0 なら U₀(R) のまま。 -/
theorem qg12_perturbed_val {U₀ φ : ℝ → ℝ} {R ε : ℝ} (hφ : φ R = 0) :
    (fun r => U₀ r + ε * φ r) R = U₀ R := by
  simp [hφ]

/-- 摂動したプロファイルの R での微分: deriv φ R = 0 なら deriv U₀ R のまま。 -/
theorem qg12_perturbed_deriv {U₀ φ : ℝ → ℝ} {R ε : ℝ}
    (hU : DifferentiableAt ℝ U₀ R) (hφ : DifferentiableAt ℝ φ R)
    (hφ' : deriv φ R = 0) :
    deriv (fun r => U₀ r + ε * φ r) R = deriv U₀ R := by
  have h : HasDerivAt (fun r => U₀ r + ε * φ r)
      (deriv U₀ R + ε * deriv φ R) R :=
    hU.hasDerivAt.add (hφ.hasDerivAt.const_mul ε)
  rw [h.deriv, hφ']
  simp

/-- 境界項の不変性: φ(R) = 0 かつ φ'(R) = 0 なら、摂動しても境界項は変わらない。 -/
theorem qg12_boundary_invariant {G : ℝ} {U₀ φ : ℝ → ℝ} {R ε : ℝ}
    (hU : DifferentiableAt ℝ U₀ R) (hφ : DifferentiableAt ℝ φ R)
    (hφ0 : φ R = 0) (hφ' : deriv φ R = 0) :
    qg12Boundary G (fun r => U₀ r + ε * φ r) R = qg12Boundary G U₀ R := by
  show (3 * Real.pi / (4 * G)) * (fun r => U₀ r + ε * φ r) R * R ^ 3
      * deriv (fun r => U₀ r + ε * φ r) R
    = (3 * Real.pi / (4 * G)) * U₀ R * R ^ 3 * deriv U₀ R
  rw [qg12_perturbed_val hφ0, qg12_perturbed_deriv hU hφ hφ']

/-- 台が半径 R₀ の内側にある φ は、R₀ < R の球面上で値も微分も 0。
    φ は R の近傍 (R₀, ∞) で 0 なので、微分は近傍での一致から 0。 -/
theorem qg12_compact_support_vanishes {φ : ℝ → ℝ} {R₀ R : ℝ}
    (hsupp : ∀ t, R₀ ≤ |t| → φ t = 0) (hR : R₀ < R) :
    φ R = 0 ∧ deriv φ R = 0 := by
  have hR0 : R₀ ≤ |R| := le_trans (le_of_lt hR) (le_abs_self R)
  refine ⟨hsupp R hR0, ?_⟩
  have hev : (fun t => φ t) =ᶠ[𝓝 R] (fun _ => (0 : ℝ)) := by
    have hmem : Set.Ioi R₀ ∈ 𝓝 R := Ioi_mem_nhds hR
    filter_upwards [hmem] with t ht
    exact hsupp t (le_trans (le_of_lt ht) (le_abs_self t))
  have hder := Filter.EventuallyEq.deriv_eq hev
  simpa using hder

/-- コンパクト台の摂動は境界項を変えない (QG12-2a の主定理)。 -/
theorem qg12_boundary_invariant_of_compact_support {G : ℝ} {U₀ φ : ℝ → ℝ}
    {R₀ R ε : ℝ}
    (hU : DifferentiableAt ℝ U₀ R) (hφ : DifferentiableAt ℝ φ R)
    (hsupp : ∀ t, R₀ ≤ |t| → φ t = 0) (hR : R₀ < R) :
    qg12Boundary G (fun r => U₀ r + ε * φ r) R = qg12Boundary G U₀ R := by
  obtain ⟨h0, h0'⟩ := qg12_compact_support_vanishes hsupp hR
  exact qg12_boundary_invariant hU hφ h0 h0'

/-- 境界項は ε の関数として定数。QG12-1 の qg12_total_expand /
    qg12_total_second_deriv の仮定 hB (∀ ε, B ε = B 0) を満たす形。 -/
theorem qg12_boundary_const_of_compact_support {G : ℝ} {U₀ φ : ℝ → ℝ}
    {R₀ R : ℝ}
    (hU : DifferentiableAt ℝ U₀ R) (hφ : DifferentiableAt ℝ φ R)
    (hsupp : ∀ t, R₀ ≤ |t| → φ t = 0) (hR : R₀ < R) :
    (fun ε => qg12Boundary G (fun r => U₀ r + ε * φ r) R)
      = fun _ => qg12Boundary G U₀ R := by
  funext ε
  exact qg12_boundary_invariant_of_compact_support hU hφ hsupp hR

/-- U_T のまわりでのコンパクト台の摂動: 境界項は閉形式の値のまま。 -/
theorem qg12_boundary_ut_invariant {G l : ℝ} {φ : ℝ → ℝ} {R₀ R ε : ℝ}
    (hφ : DifferentiableAt ℝ φ R)
    (hsupp : ∀ t, R₀ ≤ |t| → φ t = 0) (hR : R₀ < R)
    (hG : G ≠ 0) (hR0 : R ≠ 0) :
    qg12Boundary G (fun r => CFT.QG7c.qg7cUT l r + ε * φ r) R
      = -(3 * Real.pi * l ^ 2 / (8 * G)) * (1 + R⁻¹ ^ 2) := by
  have hU : DifferentiableAt ℝ (fun r => CFT.QG7c.qg7cUT l r) R :=
    (CFT.QG7c.qg7c_ut_hasDerivAt hR0).differentiableAt
  rw [qg12_boundary_invariant_of_compact_support hU hφ hsupp hR,
    qg12_boundary_eq_ghySub hR0, CFT.QG7c.qg7c_ghy_sub_eq hG hR0]

/-- QG12-1 の仮定 hB の解消: 境界項を動径の qg12Boundary で与えれば、
    全作用の二階微分は 2·(-c·|∇φ|²) になる。Y の ε 不変性は仮定のまま
    (4 次元 YM 作用の共形不変性による)。 -/
theorem qg12_total_second_deriv_with_boundary {c G : ℝ}
    {U₀ φ : (Fin 4 → ℝ) → ℝ} {U₀r φr : ℝ → ℝ} {x : Fin 4 → ℝ} {R₀ R : ℝ}
    (hU : ∀ i, DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : ∀ i, DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0)
    (hUr : DifferentiableAt ℝ U₀r R) (hφr : DifferentiableAt ℝ φr R)
    (hsupp : ∀ t, R₀ ≤ |t| → φr t = 0) (hR : R₀ < R)
    (Y : ℝ → ℝ) (hY : ∀ ε, Y ε = Y 0) :
    deriv (deriv (fun ε => CFT.QG12.qg12Total c (fun y => U₀ y + ε * φ y) x
        (qg12Boundary G (fun r => U₀r r + ε * φr r) R) (Y ε))) 0
      = 2 * (-c * CFT.QG7b.qg7bGradSq φ x) := by
  have hB : ∀ ε, qg12Boundary G (fun r => U₀r r + ε * φr r) R
      = qg12Boundary G (fun r => U₀r r + 0 * φr r) R := by
    intro ε
    rw [qg12_boundary_invariant_of_compact_support hUr hφr hsupp hR,
      qg12_boundary_invariant_of_compact_support hUr hφr hsupp hR (ε := 0)]
  exact CFT.QG12.qg12_total_second_deriv hU hφ
    (fun ε => qg12Boundary G (fun r => U₀r r + ε * φr r) R) Y hB hY

end CFT.QG12
