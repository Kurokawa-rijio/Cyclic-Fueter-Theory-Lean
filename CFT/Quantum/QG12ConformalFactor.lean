/-
  QG12 負モードの有無・第1段 (2026-11-22): 共形因子問題の符号

  命題帳 QG12-1: ユークリッド作用 (EH + GHY + YM) の U_β のまわりでの
  二次変分のうち、共形方向のバルク部分の符号を決める。文献は
  Gibbons–Hawking–Perry, "Path integrals and the indefiniteness of the
  gravitational action", Nucl. Phys. B138 (1978) 141–150
  (DOI: 10.1016/0550-3213(78)90161-X; 検索で要旨を確認済み):
  「ユークリッド作用は正定値ではない。共形変換で作用をいくらでも
  負にできる。収束させるには共形因子の積分路を虚軸に平行に取る」。
  この設定での計算: g = U²δ に対して R√g = -6UΔU (QG7c-1) なので
  S_EH = (3/8πG)∫UΔU = (3/8πG)(-∫|∇U|² + 境界項)。
  共形摂動 U(ε) = U₀ + εφ に対して |∇U(ε)|² の ε² 係数は |∇φ|² ≥ 0
  なので、バルクの二次変分は -c·|∇φ|² (c = 3/(8πG) > 0) で
  非正、φ が非定数なら真に負。すなわち共形方向はすべて負モード
  (バルクのレベルで)。境界 (GHY) 項はコンパクト台の φ では
  ε に依らず、4 次元 YM 作用は共形不変で A 固定のもと ε に依らない
  ため、全作用の二次変分も同じ符号になる (この段では B・Y の
  ε 不変性を仮定として明示し、全作用の展開と二階微分を定理化する。
  積分レベルでの境界項の不変性の証明と、無限個の負モードの数え上げは
  QG12-2 に回す)。
  具体例 (sympy + mpmath 30 桁で照合、/tmp/qg12_check.py):
  ガウス型バンプ φ = exp(-|x|²) では ∫_{ℝ⁴}|∇φ|² d⁴x = π²、
  ∫φΔφ = -π² (部分積分)、よって d²S/dε² = -2cπ² = -3π/(4G) < 0。
  鞍点 U₀ が調和 (qg7bLap U₀ = 0) なら QG7c-1 によりスカラー曲率
  R = 0・バルク密度 R√g = 0 だが、二次変分はそれでも負
  (バルクが鞍点で消えても共形因子問題は消えない)。
  残り: QG12-2 (積分レベル・無限個の数え上げ)、輪郭回転後の
  TT モードの負モードの有無 (Gross–Perry–Yaffe 1982 は命題帳の
  記載のみで未確認)、QG7c-3 の振幅 e^{-ΔS} の意味への反映。
  定理 10 件、定義 2 件。
-/
import CFT.Quantum.QG7cScalarFlat
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG12

/-- バルクの EH 作用密度 (境界項を除いた部分): -c·|∇U|²、c = 3/(8πG) > 0。
    S_EH = c·(-∫|∇U|² + 境界項) なので、被積分関数の符号が問題になる。 -/
noncomputable def qg12BulkDens (c : ℝ) (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -c * CFT.QG7b.qg7bGradSq u x

/-- 全作用 (点ごとの密度レベル): バルク -c·|∇U|² + 境界 (GHY) 寄与 B
    + YM 寄与 Y。B・Y は ε の関数として別に与える。 -/
noncomputable def qg12Total (c : ℝ) (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (B Y : ℝ) : ℝ :=
  -c * CFT.QG7b.qg7bGradSq u x + B + Y

/-- 共形摂動 U₀ + εφ の方向微分は線形に分かれる。 -/
theorem qg12_dirDeriv1_add {U₀ φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {i : Fin 4}
    {ε : ℝ}
    (hU : DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0) :
    CFT.QG7b.qg7bDirDeriv1 (fun y => U₀ y + ε * φ y) x i
      = CFT.QG7b.qg7bDirDeriv1 U₀ x i + ε * CFT.QG7b.qg7bDirDeriv1 φ x i := by
  have h1 : HasDerivAt
      (fun t => U₀ (Function.update x i (x i + t))
        + ε * φ (Function.update x i (x i + t)))
      (deriv (fun t => U₀ (Function.update x i (x i + t))) 0
        + ε * deriv (fun t => φ (Function.update x i (x i + t))) 0) 0 :=
    hU.hasDerivAt.add (hφ.hasDerivAt.const_mul ε)
  unfold CFT.QG7b.qg7bDirDeriv1
  exact h1.deriv

/-- 勾配の 2 乗の ε 展開: |∇(U₀+εφ)|² の ε² 係数は |∇φ|²。 -/
theorem qg12_gradSq_expand {U₀ φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {ε : ℝ}
    (hU : ∀ i, DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : ∀ i, DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0) :
    CFT.QG7b.qg7bGradSq (fun y => U₀ y + ε * φ y) x
      = CFT.QG7b.qg7bGradSq U₀ x
        + ε * (∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + ε ^ 2 * CFT.QG7b.qg7bGradSq φ x := by
  have hsum : (∑ i, (CFT.QG7b.qg7bDirDeriv1 (fun y => U₀ y + ε * φ y) x i) ^ 2)
      = ∑ i, ((CFT.QG7b.qg7bDirDeriv1 U₀ x i) ^ 2
          + ε * (2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
              * CFT.QG7b.qg7bDirDeriv1 φ x i))
          + ε ^ 2 * (CFT.QG7b.qg7bDirDeriv1 φ x i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [qg12_dirDeriv1_add (hU i) (hφ i)]
    ring
  simp only [CFT.QG7b.qg7bGradSq]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- 勾配の 2 乗は非負。 -/
theorem qg12_gradSq_nonneg {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} :
    0 ≤ CFT.QG7b.qg7bGradSq u x := by
  unfold CFT.QG7b.qg7bGradSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- ある方向微分が 0 でなければ勾配の 2 乗は真に正。 -/
theorem qg12_gradSq_pos {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : ∃ i, CFT.QG7b.qg7bDirDeriv1 φ x i ≠ 0) :
    0 < CFT.QG7b.qg7bGradSq φ x := by
  obtain ⟨i, hi⟩ := hφ
  unfold CFT.QG7b.qg7bGradSq
  apply Finset.sum_pos' (fun j _ => sq_nonneg _)
  exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- バルク密度の ε 展開。ε² 係数は -c·|∇φ|²。 -/
theorem qg12_bulk_dens_expand {c : ℝ} {U₀ φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    {ε : ℝ}
    (hU : ∀ i, DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : ∀ i, DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0) :
    qg12BulkDens c (fun y => U₀ y + ε * φ y) x
      = qg12BulkDens c U₀ x
        + ε * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + ε ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x) := by
  unfold qg12BulkDens
  rw [qg12_gradSq_expand hU hφ]
  ring

/-- 二次変分の係数 -c·|∇φ|² は c ≥ 0 なら非正。 -/
theorem qg12_quad_coeff_nonpos {c : ℝ} (hc : 0 ≤ c) {φ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} :
    -c * CFT.QG7b.qg7bGradSq φ x ≤ 0 := by
  have h := qg12_gradSq_nonneg (u := φ) (x := x)
  have h2 : 0 ≤ c * CFT.QG7b.qg7bGradSq φ x := mul_nonneg hc h
  linarith

/-- 二次変分の係数 -c·|∇φ|² は c > 0 かつ φ が非定数なら真に負。 -/
theorem qg12_quad_coeff_neg {c : ℝ} (hc : 0 < c) {φ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ}
    (hφ : ∃ i, CFT.QG7b.qg7bDirDeriv1 φ x i ≠ 0) :
    -c * CFT.QG7b.qg7bGradSq φ x < 0 := by
  have hpos := qg12_gradSq_pos hφ
  have h2 : 0 < c * CFT.QG7b.qg7bGradSq φ x := mul_pos hc hpos
  linarith

/-- 全作用の ε 展開 (境界項 B・YM 項 Y の ε 不変性を仮定として明示)。
    境界項はコンパクト台の φ では ε に依らず、YM 項は 4 次元で共形不変
    (A 固定) なので、この仮定のもとで全作用の二次変分はバルクと同じ。 -/
theorem qg12_total_expand {c : ℝ} {U₀ φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hU : ∀ i, DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : ∀ i, DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0)
    (B Y : ℝ → ℝ) (hB : ∀ ε, B ε = B 0) (hY : ∀ ε, Y ε = Y 0) (ε : ℝ) :
    qg12Total c (fun y => U₀ y + ε * φ y) x (B ε) (Y ε)
      = qg12Total c U₀ x (B 0) (Y 0)
        + ε * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + ε ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x) := by
  unfold qg12Total
  rw [qg12_gradSq_expand hU hφ, hB ε, hY ε]
  ring

/-- 全作用の二階微分 (二次変分) は 2·(-c·|∇φ|²)。 -/
theorem qg12_total_second_deriv {c : ℝ} {U₀ φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hU : ∀ i, DifferentiableAt ℝ (fun t => U₀ (Function.update x i (x i + t))) 0)
    (hφ : ∀ i, DifferentiableAt ℝ (fun t => φ (Function.update x i (x i + t))) 0)
    (B Y : ℝ → ℝ) (hB : ∀ ε, B ε = B 0) (hY : ∀ ε, Y ε = Y 0) :
    deriv (deriv (fun ε => qg12Total c (fun y => U₀ y + ε * φ y) x (B ε) (Y ε))) 0
      = 2 * (-c * CFT.QG7b.qg7bGradSq φ x) := by
  have hexp : (fun ε => qg12Total c (fun y => U₀ y + ε * φ y) x (B ε) (Y ε))
      = fun ε => qg12Total c U₀ x (B 0) (Y 0)
          + ε * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
              * CFT.QG7b.qg7bDirDeriv1 φ x i))
          + ε ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x) := by
    funext ε
    exact qg12_total_expand hU hφ B Y hB hY ε
  have key : ∀ ε : ℝ, HasDerivAt (fun t => qg12Total c U₀ x (B 0) (Y 0)
        + t * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + t ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x))
      ((-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
          * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + 2 * ε * (-c * CFT.QG7b.qg7bGradSq φ x)) ε := by
    intro ε
    have hA : HasDerivAt (fun _ : ℝ => qg12Total c U₀ x (B 0) (Y 0)) 0 ε :=
      hasDerivAt_const ε _
    have hb : HasDerivAt (fun t : ℝ => t * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i)))
        (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i)) ε := by
      have h := (hasDerivAt_id ε).mul_const
        (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
      simpa using h
    have hd : HasDerivAt (fun t : ℝ => t ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x))
        (2 * ε * (-c * CFT.QG7b.qg7bGradSq φ x)) ε := by
      have h := (hasDerivAt_pow 2 ε).mul_const (-c * CFT.QG7b.qg7bGradSq φ x)
      simpa using h
    have htot := (hA.add hb).add hd
    simpa using htot
  have hderiv_fun : deriv (fun t => qg12Total c U₀ x (B 0) (Y 0)
        + t * (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + t ^ 2 * (-c * CFT.QG7b.qg7bGradSq φ x))
      = fun ε => (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + 2 * ε * (-c * CFT.QG7b.qg7bGradSq φ x) := by
    funext ε
    exact (key ε).deriv
  rw [hexp, hderiv_fun]
  have h2 : HasDerivAt (fun ε : ℝ => (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
          * CFT.QG7b.qg7bDirDeriv1 φ x i))
        + 2 * ε * (-c * CFT.QG7b.qg7bGradSq φ x))
      (2 * (-c * CFT.QG7b.qg7bGradSq φ x)) 0 := by
    have hb2 : HasDerivAt (fun _ : ℝ => (-c * ∑ i, 2 * (CFT.QG7b.qg7bDirDeriv1 U₀ x i
            * CFT.QG7b.qg7bDirDeriv1 φ x i))) 0 (0 : ℝ) :=
      hasDerivAt_const 0 _
    have hd2 : HasDerivAt (fun ε : ℝ => 2 * ε * (-c * CFT.QG7b.qg7bGradSq φ x))
        (2 * (-c * CFT.QG7b.qg7bGradSq φ x)) (0 : ℝ) := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
        (-c * CFT.QG7b.qg7bGradSq φ x)
      simpa using h
    simpa using hb2.add hd2
  exact h2.deriv

/-- 鞍点での対比: U₀ が調和ならスカラー曲率は 0 (バルク密度も 0) だが、
    共形方向の二次変分の係数はそれでも真に負。 -/
theorem qg12_saddle_bulk_zero_and_unstable {c : ℝ} {U₀ φ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hu : U₀ x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => U₀ (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => U₀ (Function.update x i (x i + t)))) 0)
    (hLap : CFT.QG7b.qg7bLap U₀ x = 0)
    (hc : 0 < c) (hφ : ∃ i, CFT.QG7b.qg7bDirDeriv1 φ x i ≠ 0) :
    CFT.QG7c.qg7cScalarCurv U₀ x = 0 ∧ -c * CFT.QG7b.qg7bGradSq φ x < 0 :=
  ⟨CFT.QG7c.qg7c_scalar_curv_zero_of_harmonic hu hdiff h2 hLap,
    qg12_quad_coeff_neg hc hφ⟩

end CFT.QG12
