/-
  静的な外場の中の Foldy–Wouthuysen 変換を、実際の微分作用素の行列で書く

  設定（ħ = c = 1、最小結合。`CFT.FWOrder`・`CFT.FixFW` と同じ約束）
  * F は可換な ℂ-代数、∂_k（k = 0, 1, 2）は互いに可換な ℂ-線形の導分。
    実例は ℝ³ の上の ℂ 値 C^∞ 関数の環 `SmC` と偏微分 `pdC`（`pdC_comm`、`pdC_coord`）。
    外場は x ∈ ℝ³ だけの関数、つまり静的である。
  * 作用素の環は Module.End ℂ F、Dirac の作用素は 4×4 行列 Matrix (Fin 4) (Fin 4) (Module.End ℂ F)。
    ℂ⁴ 値の関数への作用 `act` で、行列の積は作用素の合成になる（`act_mul`）。
  * π_k = −i∂_k − e a_k（`piE`）、β = diag(1, 1, −1, −1)（`beta4`）、X = Σ_k α_k π_k（`dirX`、
    α_k は `CFT.AlphaV` の αx、αy、αz）、Y = eΦ（`pot4`）、H = mβ + X + Y（`dirH`）。

  示すこと
  * β² = 1、βX = −Xβ、βY = Yβ（`beta4_sq`、`beta4_dirX`、`beta4_pot4`）。
  * (σ·π)² = π² − eσ·B、B = ∇×a（`pauli_static`）。
  * [σ·π, [σ·π, Φ]] = −∇²Φ − 2σ·(∇Φ×π)（`double_comm_static`）。
  * 1 回目の FW 変換（Hadamard の和の 3 次まで）は、偶の作用素
      K = mβ + β(π² − eσ·B)/(2m) + eΦ + (e/8m²)(∇²Φ + 2σ·(∇Φ×π))
    と、奇の作用素 O₁/(2m) と、明示された (2m)⁻³R₃ の和（`v1_fw_headline`）。
    K = β(m + (σ·π)²/(2m)) + eΦ − (e/8m²)[σ·π, [σ·π, Φ]]（`evenFW_eq`）。
    2 回目の変換は K を変えず、残る奇の部分は (2m)⁻² の次数になる。
  符号：𝐄 = −∇Φ とすると、Darwin 項は (e/8m²)∇²Φ = −(e/8m²)∇·𝐄、スピン軌道項は
  (e/4m²)σ·(∇Φ×π) = −(e/4m²)σ·(𝐄×π)（Bjorken–Drell §4.3 の形）。
  残り R₃ などは m と e の多項式の係数をもつ明示の作用素で、e^T H e^{−T} の級数の 4 次以上の項は
  含まない。
-/
import CFT.Quantum.FoldyWouthuysenExact
import CFT.Quantum.FoldyWouthuysenSecond
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear

namespace CFT.FWStatic

open Matrix CFT.FWOrder

/-! ### (1) 2×2 の作用素から 4×4 の作用素へ -/

section Blocks

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- diag(P, P) -/
noncomputable def diag4 (P : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![P 0 0, P 0 1, 0, 0; P 1 0, P 1 1, 0, 0; 0, 0, P 0 0, P 0 1; 0, 0, P 1 0, P 1 1]

/-- [[0, P], [P, 0]] -/
noncomputable def off4 (P : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, P 0 0, P 0 1; 0, 0, P 1 0, P 1 1; P 0 0, P 0 1, 0, 0; P 1 0, P 1 1, 0, 0]

/-- β = diag(1, 1, −1, −1)（`CFT.AlphaV.β` を作用素の環に移したもの） -/
noncomputable def beta4 (R : Type*) [Ring R] [Algebra ℂ R] : Matrix (Fin 4) (Fin 4) R :=
  CFT.AlphaV.β.map (algebraMap ℂ R)

theorem beta4_eq : beta4 R = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [beta4, CFT.AlphaV.β, Matrix.vecHead, Matrix.vecTail]

theorem off4_mul_off4 (P Q : Matrix (Fin 2) (Fin 2) R) : off4 P * off4 Q = diag4 (P * Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off4, diag4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]

theorem diag4_mul_diag4 (P Q : Matrix (Fin 2) (Fin 2) R) : diag4 P * diag4 Q = diag4 (P * Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]

theorem off4_mul_diag4 (P Q : Matrix (Fin 2) (Fin 2) R) : off4 P * diag4 Q = off4 (P * Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off4, diag4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]

theorem diag4_mul_off4 (P Q : Matrix (Fin 2) (Fin 2) R) : diag4 P * off4 Q = off4 (P * Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off4, diag4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]

theorem diag4_add (P Q : Matrix (Fin 2) (Fin 2) R) : diag4 (P + Q) = diag4 P + diag4 Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag4, Matrix.vecHead, Matrix.vecTail]

theorem diag4_sub (P Q : Matrix (Fin 2) (Fin 2) R) : diag4 (P - Q) = diag4 P - diag4 Q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag4, Matrix.vecHead, Matrix.vecTail]

theorem diag4_neg (P : Matrix (Fin 2) (Fin 2) R) : diag4 (-P) = -diag4 P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag4, Matrix.vecHead, Matrix.vecTail]

theorem diag4_smul (c : ℂ) (P : Matrix (Fin 2) (Fin 2) R) : diag4 (c • P) = c • diag4 P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag4, Matrix.vecHead, Matrix.vecTail]

/-- β² = 1 -/
theorem beta4_sq : beta4 R * beta4 R = 1 := by
  rw [beta4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail]

theorem beta4_off4 (P : Matrix (Fin 2) (Fin 2) R) :
    beta4 R * off4 P = -(off4 P * beta4 R) := by
  rw [beta4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]

theorem beta4_diag4 (P : Matrix (Fin 2) (Fin 2) R) :
    beta4 R * diag4 P = diag4 P * beta4 R := by
  rw [beta4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]

/-- X = Σ_k α_k π_k（α_k は Dirac 表示の行列 `CFT.AlphaV.αx`、`αy`、`αz`） -/
noncomputable def dirX (π : Fin 3 → R) : Matrix (Fin 4) (Fin 4) R :=
  CFT.AlphaV.αx.map (algebraMap ℂ R) * Matrix.diagonal (fun _ => π 0)
    + CFT.AlphaV.αy.map (algebraMap ℂ R) * Matrix.diagonal (fun _ => π 1)
    + CFT.AlphaV.αz.map (algebraMap ℂ R) * Matrix.diagonal (fun _ => π 2)

theorem dirX_entry (π : Fin 3 → R) (i j : Fin 4) :
    dirX π i j = CFT.AlphaV.αx i j • π 0 + CFT.AlphaV.αy i j • π 1 + CFT.AlphaV.αz i j • π 2 := by
  simp only [dirX, Matrix.add_apply, Matrix.mul_diagonal, Matrix.map_apply, Algebra.smul_def]

/-- X = [[0, σ·π], [σ·π, 0]] -/
theorem dirX_eq (π : Fin 3 → R) : dirX π = off4 (sdR π) := by
  ext i j
  rw [dirX_entry]
  fin_cases i <;> fin_cases j <;>
    simp [CFT.AlphaV.αx, CFT.AlphaV.αy, CFT.AlphaV.αz, off4, sdR, Matrix.vecHead,
      Matrix.vecTail] <;>
    module

theorem diagonal_eq (x : R) : Matrix.diagonal (fun _ : Fin 4 => x) = diag4 (dg x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag4, dg, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

theorem beta4_dirX (π : Fin 3 → R) : beta4 R * dirX π = -(dirX π * beta4 R) := by
  rw [dirX_eq]
  exact beta4_off4 _

/-! 2×2 の部品の線形性 -/

theorem dg_smul (c : ℂ) (x : R) : dg (c • x) = c • dg x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]

theorem dg_neg (x : R) : dg (-x) = -dg x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]

theorem sdR_smul (c : ℂ) (v : Fin 3 → R) : sdR (fun l => c • v l) = c • sdR v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sdR, smul_add, smul_sub, smul_comm c Complex.I] <;>
    module

end Blocks

/-! ### (2) 微分作用素 π_k = −i∂_k − e a_k -/

section Operators

variable {F : Type*} [CommRing F] [Algebra ℂ F]

/-- 関数 φ を掛ける作用素 -/
noncomputable def mulOp (φ : F) : Module.End ℂ F := LinearMap.mulLeft ℂ φ

theorem mulOp_apply (φ f : F) : mulOp φ f = φ * f := rfl

theorem mulOp_smul (c : ℂ) (φ : F) : mulOp (c • φ) = c • mulOp φ := by
  apply LinearMap.ext
  intro f
  show c • φ * f = c • (φ * f)
  exact smul_mul_assoc c φ f

theorem mulOp_neg (φ : F) : mulOp (-φ) = -mulOp φ := by
  apply LinearMap.ext
  intro f
  show -φ * f = -(φ * f)
  exact neg_mul φ f

theorem mulOp_add (φ ψ : F) : mulOp (φ + ψ) = mulOp φ + mulOp ψ := by
  apply LinearMap.ext
  intro f
  show (φ + ψ) * f = φ * f + ψ * f
  exact add_mul φ ψ f

theorem mulOp_comm (φ ψ : F) : mulOp φ * mulOp ψ = mulOp ψ * mulOp φ := by
  apply LinearMap.ext
  intro f
  show φ * (ψ * f) = ψ * (φ * f)
  ring

variable (dd : Fin 3 → Derivation ℂ F F) (e : ℂ) (a : Fin 3 → F)

/-- π_k = −i∂_k − e a_k（最小結合） -/
noncomputable def piE (k : Fin 3) : Module.End ℂ F :=
  (-Complex.I) • ((dd k).toLinearMap : Module.End ℂ F) - mulOp (e • a k)

theorem piE_apply (k : Fin 3) (f : F) :
    piE dd e a k f = -(Complex.I • dd k f) - (e • a k) * f := by
  show (-Complex.I) • dd k f - (e • a k) * f = _
  rw [neg_smul]

/-- `piE` は `CFT.FixFW.piOp`（iF = i、a_k ↦ e a_k）と同じ作用素 -/
theorem piE_eq_piOp (k : Fin 3) (f : F) :
    piE dd e a k f = CFT.FixFW.piOp (fun k => (dd k).restrictScalars ℤ)
      (algebraMap ℂ F Complex.I) (fun k => e • a k) k f := by
  rw [piE_apply, Algebra.smul_def Complex.I (dd k f)]
  rfl

/-- π_k φ = φ π_k − i(∂_kφ)（作用素の等式） -/
theorem piE_mul_mulOp (k : Fin 3) (φ : F) :
    piE dd e a k * mulOp φ = mulOp φ * piE dd e a k + (-Complex.I) • mulOp (dd k φ) := by
  apply LinearMap.ext
  intro f
  show piE dd e a k (φ * f) = φ * piE dd e a k f + (-Complex.I) • (dd k φ * f)
  rw [piE_apply, piE_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.smul_def, map_neg]
  ring

/-- [π_k, φ] = −i(∂_kφ) -/
theorem piE_comm (k : Fin 3) (φ : F) :
    piE dd e a k * mulOp φ - mulOp φ * piE dd e a k = (-Complex.I) • mulOp (dd k φ) := by
  rw [piE_mul_mulOp, add_sub_cancel_left]

theorem comm_smul_aux {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) (p x y : R)
    (h : p * x - x * p = c • y) : p * (c • x) - (c • x) * p = (c * c) • y := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_smul]

/-- [π_k, [π_k, φ]] = −∂_k∂_kφ -/
theorem piE_double (k : Fin 3) (φ : F) :
    ff (piE dd e a k) (piE dd e a k) (mulOp φ) = -mulOp (dd k (dd k φ)) := by
  have h := comm_smul_aux (-Complex.I) (piE dd e a k) (mulOp (dd k φ)) (mulOp (dd k (dd k φ)))
    (piE_comm dd e a k (dd k φ))
  have hI : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  rw [darwin_form, piE_comm]
  refine h.trans ?_
  rw [hI]
  exact neg_one_smul ℂ (mulOp (dd k (dd k φ)))

/-- 磁場 B = ∇ × a -/
noncomputable def magB : Fin 3 → F :=
  ![dd 1 (a 2) - dd 2 (a 1), dd 2 (a 0) - dd 0 (a 2), dd 0 (a 1) - dd 1 (a 0)]

/-- [π_j, π_k] = ie(∂_j a_k − ∂_k a_j) -/
theorem piE_piE (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) (j k : Fin 3) :
    piE dd e a j * piE dd e a k - piE dd e a k * piE dd e a j
      = Complex.I • (e • mulOp (dd j (a k) - dd k (a j))) := by
  apply LinearMap.ext
  intro f
  show piE dd e a j (piE dd e a k f) - piE dd e a k (piE dd e a j f)
    = Complex.I • (e • ((dd j (a k) - dd k (a j)) * f))
  simp only [piE_apply, map_sub, map_neg, Derivation.map_smul, Derivation.leibniz, smul_eq_mul]
  rw [hcomm j k f]
  simp only [Algebra.smul_def]
  ring

/-- [[π_j, π_k], φ] = 0 -/
theorem piE_piE_comm (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) (j k : Fin 3) (φ : F) :
    (piE dd e a j * piE dd e a k - piE dd e a k * piE dd e a j) * mulOp φ
      - mulOp φ * (piE dd e a j * piE dd e a k - piE dd e a k * piE dd e a j) = 0 := by
  rw [piE_piE dd e a hcomm j k, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    mulOp_comm, sub_self]

/-- π² = Σ_k π_k² -/
noncomputable def piSq : Module.End ℂ F :=
  piE dd e a 0 * piE dd e a 0 + piE dd e a 1 * piE dd e a 1 + piE dd e a 2 * piE dd e a 2

/-- 【V.1 (i)】(σ·π)² = π² − eσ·B、B = ∇×a -/
theorem pauli_static (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) :
    sdR (piE dd e a) * sdR (piE dd e a)
      = dg (piSq dd e a) - e • sdR (fun l => mulOp (magB dd a l)) := by
  apply pauli_minimal (piE dd e a) (fun l => mulOp (magB dd a l)) e
  funext l
  fin_cases l
  · exact piE_piE dd e a hcomm 1 2
  · exact piE_piE dd e a hcomm 2 0
  · exact piE_piE dd e a hcomm 0 1

/-- ∇²φ -/
noncomputable def lap (φ : F) : F := dd 0 (dd 0 φ) + dd 1 (dd 1 φ) + dd 2 (dd 2 φ)

/-- (∇φ × π)_l = ∂_jφ π_k − ∂_kφ π_j（作用素） -/
noncomputable def gradCross (φ : F) : Fin 3 → Module.End ℂ F :=
  ![mulOp (dd 1 φ) * piE dd e a 2 - mulOp (dd 2 φ) * piE dd e a 1,
    mulOp (dd 2 φ) * piE dd e a 0 - mulOp (dd 0 φ) * piE dd e a 2,
    mulOp (dd 0 φ) * piE dd e a 1 - mulOp (dd 1 φ) * piE dd e a 0]

/-- iL_l = −2(∇φ×π)_l（スピン軌道項の成分） -/
theorem spin_orbit_component (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) (j k : Fin 3)
    (φ : F) :
    Complex.I • (ff (piE dd e a j) (piE dd e a k) (mulOp φ)
        - ff (piE dd e a k) (piE dd e a j) (mulOp φ))
      = (-2 : ℂ) • (mulOp (dd j φ) * piE dd e a k - mulOp (dd k φ) * piE dd e a j) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [so_form, piE_piE_comm dd e a hcomm j k φ, piE_comm, piE_comm, mul_smul_comm, mul_smul_comm,
    piE_mul_mulOp, piE_mul_mulOp, hcomm j k φ, neg_zero, zero_add, two_mul]
  generalize mulOp (dd k φ) * piE dd e a j = x
  generalize mulOp (dd j φ) * piE dd e a k = y
  generalize mulOp (dd k (dd j φ)) = z
  linear_combination (norm := module) ((-2 : ℂ) * hI) • (x - y)

/-- 【V.1 (ii)】[σ·π, [σ·π, φ]] = −∇²φ − 2σ·(∇φ×π)。第一項が Darwin 項、第二項がスピン軌道項。 -/
theorem double_comm_static (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) (φ : F) :
    sdR (piE dd e a) * (sdR (piE dd e a) * dg (mulOp φ) - dg (mulOp φ) * sdR (piE dd e a))
        - (sdR (piE dd e a) * dg (mulOp φ) - dg (mulOp φ) * sdR (piE dd e a)) * sdR (piE dd e a)
      = -dg (mulOp (lap dd φ)) - (2 : ℂ) • sdR (gradCross dd e a φ) := by
  have h1 : ff (piE dd e a 0) (piE dd e a 0) (mulOp φ) + ff (piE dd e a 1) (piE dd e a 1) (mulOp φ)
      + ff (piE dd e a 2) (piE dd e a 2) (mulOp φ) = -mulOp (lap dd φ) := by
    rw [piE_double, piE_double, piE_double, lap, mulOp_add, mulOp_add, neg_add, neg_add]
  have h2 : (fun l => Complex.I •
        (![ff (piE dd e a 1) (piE dd e a 2) (mulOp φ) - ff (piE dd e a 2) (piE dd e a 1) (mulOp φ),
          ff (piE dd e a 2) (piE dd e a 0) (mulOp φ) - ff (piE dd e a 0) (piE dd e a 2) (mulOp φ),
          ff (piE dd e a 0) (piE dd e a 1) (mulOp φ) - ff (piE dd e a 1) (piE dd e a 0) (mulOp φ)]
          : Fin 3 → Module.End ℂ F) l)
      = fun l => (-2 : ℂ) • gradCross dd e a φ l := by
    funext l
    fin_cases l
    · exact spin_orbit_component dd e a hcomm 1 2 φ
    · exact spin_orbit_component dd e a hcomm 2 0 φ
    · exact spin_orbit_component dd e a hcomm 0 1 φ
  rw [double_comm, h1, ← sdR_smul Complex.I, h2, sdR_smul (-2 : ℂ) (gradCross dd e a φ), dg_neg]
  module

end Operators

/-! ### (3) FW 変換の一般の形（残りの項を明示する） -/

section Hadamard

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Hadamard の和 e^T H e^{−T} の 3 次までの部分 -/
noncomputable def had3 (T H : A) : A :=
  H + ad T H + (1 / 2 : ℂ) • ad T (ad T H) + (1 / 6 : ℂ) • ad T (ad T (ad T H))

/-- [X, [X, Y]]（展開した形） -/
noncomputable def dbl (X Y : A) : A := X * (X * Y) - (X * (Y * X) + X * (Y * X)) + Y * (X * X)

/-- 1 回目の変換の c³ の係数（c によらない） -/
noncomputable def rem3 (b X Y : A) : A :=
  -(4 / 3 : ℂ) • (X * (X * (X * (X * b)))) + (1 / 6 : ℂ) • (X * (X * (X * (Y * b))))
    - (1 / 2 : ℂ) • (X * (X * (Y * (X * b)))) + (1 / 2 : ℂ) • (X * (Y * (X * (X * b))))
    - (1 / 6 : ℂ) • (Y * (X * (X * (X * b))))

/-- 2 回目の変換の c³ の係数（c の多項式） -/
noncomputable def rem3' (c : ℂ) (b O Y : A) : A :=
  O * (O * b) - (c / 2) • dbl O Y - (4 / 3 * c ^ 2) • (O * (O * O))
    + c ^ 3 • ((1 / 6 : ℂ) • (O * (O * (O * (Y * b)))) - (1 / 2 : ℂ) • (O * (O * (Y * (O * b))))
      + (1 / 2 : ℂ) • (O * (Y * (O * (O * b)))) - (1 / 6 : ℂ) • (Y * (O * (O * (O * b)))))
    + (-(4 / 3 : ℂ) * c ^ 4) • (O * (O * (O * (O * b))))

/-- 1 回目の後の偶の部分（m b を除く） -/
noncomputable def even1 (c : ℂ) (b X Y : A) : A :=
  Y + c • (X * (X * b)) - (c ^ 2 / 2) • dbl X Y

variable (b X Y : A) (hbb : b * b = 1) (hbX : b * X = -(X * b)) (hbY : b * Y = Y * b)

include hbb hbX hbY in
/-- `fw_order2` を、明示された残り `rem3` で書いたもの -/
theorem had3_first (c m : ℂ) (hc : 2 * m * c = 1) :
    had3 (c • (b * X)) (m • b + X + Y)
      = (m • b + even1 c b X Y) + c • odd1' b X Y c + c ^ 3 • rem3 b X Y := by
  have h := fw_order2 b X Y hbb hbX hbY c m hc
  rw [odd1_factor b X Y c] at h
  have h' : had3 (c • (b * X)) (m • b + X + Y)
      = m • b + Y + c • (X * (X * b)) - (c ^ 2 / 2) • dbl X Y + c • odd1' b X Y c
        + c ^ 3 • rem3 b X Y := h
  rw [h', even1]
  abel

include hbb in
/-- `second_fw` を、明示された残り `rem3'` で書いたもの -/
theorem had3_second (O Z : A) (hbO : b * O = -(O * b)) (hbZ : b * Z = Z * b) (c m : ℂ)
    (hc : 2 * m * c = 1) :
    had3 (c • (b * (c • O))) ((m • b + Z) + c • O)
      = (m • b + Z) + c ^ 2 • (Z * (O * b) - O * (Z * b)) + c ^ 3 • rem3' c b O Z := by
  have h := CFT.FixFW.second_fw b O Z hbb hbO hbZ c m hc
  rw [add_right_comm (m • b) Z (c • O)]
  exact h

/-- 等式の両辺を、定義として等しい式に取り替える -/
theorem eq_transfer {B : Type*} {x y x' y' : B} (h : x' = y') (hx : x = x') (hy : y = y') :
    x = y :=
  hx.trans (h.trans hy.symm)

/-- 2 回目の後の奇の部分（c² の係数） -/
noncomputable def odd2 (c : ℂ) (b X Y : A) : A :=
  even1 c b X Y * (odd1' b X Y c * b) - odd1' b X Y c * (even1 c b X Y * b)

include hbb hbX hbY in
/-- 2 回の変換をまとめたもの。K = m b + (1 回目の後の偶の部分) -/
theorem fw_two_explicit (K : A) (c m : ℂ) (hc : 2 * m * c = 1) (hK : K = m • b + even1 c b X Y) :
    had3 (c • (b * X)) (m • b + X + Y) = K + c • odd1' b X Y c + c ^ 3 • rem3 b X Y
    ∧ had3 (c • (b * (c • odd1' b X Y c))) (K + c • odd1' b X Y c)
        = K + c ^ 2 • odd2 c b X Y + c ^ 3 • rem3' c b (odd1' b X Y c) (even1 c b X Y)
    ∧ b * K = K * b
    ∧ b * odd1' b X Y c = -(odd1' b X Y c * b)
    ∧ b * odd2 c b X Y = -(odd2 c b X Y * b) := by
  have hbO := odd1_odd b X Y hbb hbX hbY c
  have hbZ : b * even1 c b X Y = even1 c b X Y * b := even1_even b X Y hbb hbX hbY c
  have h1 := had3_first b X Y hbb hbX hbY c m hc
  have h2 := had3_second b hbb (odd1' b X Y c) (even1 c b X Y) hbO hbZ c m hc
  rw [hK]
  refine ⟨h1, h2, ?_, hbO, ?_⟩
  · rw [mul_add, add_mul, hbZ, mul_smul_comm, smul_mul_assoc]
  · rw [odd2]
    generalize even1 c b X Y = Z at hbZ ⊢
    generalize odd1' b X Y c = O at hbO ⊢
    calc b * (Z * (O * b) - O * (Z * b)) = b * Z * O * b - b * O * Z * b := by noncomm_ring
      _ = Z * b * O * b - -(O * b) * Z * b := by rw [hbZ, hbO]
      _ = Z * (b * O) * b + O * (b * Z) * b := by noncomm_ring
      _ = Z * -(O * b) * b + O * (Z * b) * b := by rw [hbZ, hbO]
      _ = -((Z * (O * b) - O * (Z * b)) * b) := by noncomm_ring

end Hadamard

/-! ### (4) 静的な外場の Dirac の作用素とその FW 変換 -/

section Dirac

variable {F : Type*} [CommRing F] [Algebra ℂ F]
variable (dd : Fin 3 → Derivation ℂ F F) (e m : ℂ) (a : Fin 3 → F) (Φ : F)

/-- 静電ポテンシャルの項 Y = eΦ（スカラー行列） -/
noncomputable def pot4 : Matrix (Fin 4) (Fin 4) (Module.End ℂ F) := Matrix.diagonal fun _ => mulOp (e • Φ)

theorem pot4_eq : pot4 e Φ = e • diag4 (dg (mulOp Φ)) := by
  rw [pot4, diagonal_eq, mulOp_smul, dg_smul, diag4_smul]

theorem beta4_pot4 : beta4 (Module.End ℂ F) * pot4 e Φ = pot4 e Φ * beta4 (Module.End ℂ F) := by
  rw [pot4, diagonal_eq]
  exact beta4_diag4 _

/-- Dirac の Hamilton 作用素 H = mβ + α·π + eΦ -/
noncomputable def dirH : Matrix (Fin 4) (Fin 4) (Module.End ℂ F) :=
  m • beta4 (Module.End ℂ F) + dirX (piE dd e a) + pot4 e Φ

/-- 1/m² までの偶の作用素
    K = mβ + β(π² − eσ·B)/(2m) + eΦ + (e/8m²)(∇²Φ + 2σ·(∇Φ×π)) -/
noncomputable def evenFW : Matrix (Fin 4) (Fin 4) (Module.End ℂ F) :=
  m • beta4 (Module.End ℂ F)
    + (1 / (2 * m)) • (beta4 (Module.End ℂ F)
        * diag4 (dg (piSq dd e a) - e • sdR (fun l => mulOp (magB dd a l))))
    + pot4 e Φ
    + (e / (8 * m ^ 2)) • diag4 (dg (mulOp (lap dd Φ)) + (2 : ℂ) • sdR (gradCross dd e a Φ))

/-- 1 回目の変換の後の奇の部分（1/(2m) の係数） -/
noncomputable def oddFW : Matrix (Fin 4) (Fin 4) (Module.End ℂ F) :=
  odd1' (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ) (1 / (2 * m))

/-- 2 回目の変換の後の奇の部分（1/(2m)² の係数） -/
noncomputable def oddFW2 : Matrix (Fin 4) (Fin 4) (Module.End ℂ F) :=
  odd2 (1 / (2 * m)) (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ)

/-- ブロック形の二重交換子：[X, [X, eΦ]] = e·diag([S, [S, Φ]], [S, [S, Φ]])、S = σ·π -/
theorem dbl_dirX :
    dbl (dirX (piE dd e a)) (pot4 e Φ)
      = e • diag4 (sdR (piE dd e a)
            * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
          - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
            * sdR (piE dd e a)) := by
  rw [dirX_eq, pot4_eq]
  generalize sdR (piE dd e a) = S
  generalize dg (mulOp Φ) = D
  have k : S * (S * D - D * S) - (S * D - D * S) * S
      = S * (S * D) - (S * (D * S) + S * (D * S)) + D * (S * S) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [k]
  simp only [dbl, mul_smul_comm, smul_mul_assoc, off4_mul_diag4, diag4_mul_off4, off4_mul_off4,
    diag4_mul_diag4, diag4_add, diag4_sub, smul_add, smul_sub]

/-- 偶の部分の抽象の形と、∇²Φ・σ·B・σ·(∇Φ×π) で書いた形の一致 -/
theorem evenFW_eq_even1 (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) :
    evenFW dd e m a Φ = m • beta4 (Module.End ℂ F)
      + even1 (1 / (2 * m)) (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ) := by
  have h1 : dirX (piE dd e a) * (dirX (piE dd e a) * beta4 (Module.End ℂ F))
      = beta4 (Module.End ℂ F)
        * diag4 (dg (piSq dd e a) - e • sdR (fun l => mulOp (magB dd a l))) := by
    rw [← mul_assoc, dirX_eq, off4_mul_off4, pauli_static dd e a hcomm, beta4_diag4]
  have h2 : dbl (dirX (piE dd e a)) (pot4 e Φ)
      = (-e) • diag4 (dg (mulOp (lap dd Φ)) + (2 : ℂ) • sdR (gradCross dd e a Φ)) := by
    rw [dbl_dirX, double_comm_static dd e a hcomm Φ, ← neg_add', diag4_neg]
    module
  have hc : e / (8 * m ^ 2) = (1 / (2 * m)) ^ 2 / 2 * e := by ring
  rw [evenFW, even1, h1, h2, hc]
  module

/-- 【V.1 (iii)】K = β(m + (σ·π)²/(2m)) + eΦ − (e/8m²)[σ·π, [σ·π, Φ]] -/
theorem evenFW_eq (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) :
    evenFW dd e m a Φ
      = beta4 (Module.End ℂ F) * (m • (1 : Matrix (Fin 4) (Fin 4) (Module.End ℂ F))
          + (1 / (2 * m)) • diag4 (sdR (piE dd e a) * sdR (piE dd e a)))
        + pot4 e Φ
        - (e / (8 * m ^ 2)) • diag4 (sdR (piE dd e a)
              * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
            - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
              * sdR (piE dd e a)) := by
  rw [double_comm_static dd e a hcomm Φ, pauli_static dd e a hcomm, ← neg_add', diag4_neg,
    evenFW, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  module

theorem two_m_c (hm : m ≠ 0) : 2 * m * (1 / (2 * m)) = 1 :=
  mul_one_div_cancel (mul_ne_zero two_ne_zero hm)

/-- 【V.1 見出し（静的な外場の FW 変換）】
    種類：組立て定理。強さ：F の上の微分作用素の 4×4 行列の、実際の等式。変換は Hadamard の和の
    3 次まで（`had3`）。c = 1/(2m)。
    仮定：`m ≠ 0` と、∂_k が互いに可換であること。C^∞(ℝ³, ℂ) では後者は定理
    （`v1_fw_headline_smooth`）。
    結論：
    (1) β² = 1、βX = −Xβ、βY = Yβ（X = α·π、Y = eΦ）。
    (2) (σ·π)² = π² − eσ·B。
    (3) [σ·π, [σ·π, Φ]] = −∇²Φ − 2σ·(∇Φ×π)。
    (4) 1 回目の変換：H ↦ K + c O₁ + c³R₃。K は `evenFW`、すなわち
        mβ + β(π² − eσ·B)/(2m) + eΦ + (e/8m²)(∇²Φ + 2σ·(∇Φ×π))、
        O₁ は `oddFW`、R₃ は `rem3`（m によらない明示の作用素）。
    (5) K = β(m + (σ·π)²/(2m)) + eΦ − (e/8m²)[σ·π, [σ·π, Φ]]。
    (6) 2 回目の変換：K + c O₁ ↦ K + c²O₂ + c³R。K は変わらない。
    (7) K は偶（β と可換）、O₁ と O₂ は奇（β と反可換）。 -/
theorem v1_fw_headline (hcomm : ∀ j k f, dd j (dd k f) = dd k (dd j f)) (hm : m ≠ 0) :
    (beta4 (Module.End ℂ F) * beta4 (Module.End ℂ F) = 1
      ∧ beta4 (Module.End ℂ F) * dirX (piE dd e a)
          = -(dirX (piE dd e a) * beta4 (Module.End ℂ F))
      ∧ beta4 (Module.End ℂ F) * pot4 e Φ = pot4 e Φ * beta4 (Module.End ℂ F))
    ∧ sdR (piE dd e a) * sdR (piE dd e a)
        = dg (piSq dd e a) - e • sdR (fun l => mulOp (magB dd a l))
    ∧ sdR (piE dd e a) * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
          - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
            * sdR (piE dd e a)
        = -dg (mulOp (lap dd Φ)) - (2 : ℂ) • sdR (gradCross dd e a Φ)
    ∧ had3 ((1 / (2 * m)) • (beta4 (Module.End ℂ F) * dirX (piE dd e a))) (dirH dd e m a Φ)
        = evenFW dd e m a Φ + (1 / (2 * m)) • oddFW dd e m a Φ
          + (1 / (2 * m)) ^ 3 • rem3 (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ)
    ∧ evenFW dd e m a Φ
        = beta4 (Module.End ℂ F) * (m • (1 : Matrix (Fin 4) (Fin 4) (Module.End ℂ F))
            + (1 / (2 * m)) • diag4 (sdR (piE dd e a) * sdR (piE dd e a)))
          + pot4 e Φ
          - (e / (8 * m ^ 2)) • diag4 (sdR (piE dd e a)
                * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
              - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
                * sdR (piE dd e a))
    ∧ had3 ((1 / (2 * m)) • (beta4 (Module.End ℂ F) * ((1 / (2 * m)) • oddFW dd e m a Φ)))
          (evenFW dd e m a Φ + (1 / (2 * m)) • oddFW dd e m a Φ)
        = evenFW dd e m a Φ + (1 / (2 * m)) ^ 2 • oddFW2 dd e m a Φ
          + (1 / (2 * m)) ^ 3 • rem3' (1 / (2 * m)) (beta4 (Module.End ℂ F)) (oddFW dd e m a Φ)
              (even1 (1 / (2 * m)) (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ))
    ∧ beta4 (Module.End ℂ F) * evenFW dd e m a Φ
        = evenFW dd e m a Φ * beta4 (Module.End ℂ F)
    ∧ beta4 (Module.End ℂ F) * oddFW dd e m a Φ
        = -(oddFW dd e m a Φ * beta4 (Module.End ℂ F))
    ∧ beta4 (Module.End ℂ F) * oddFW2 dd e m a Φ
        = -(oddFW2 dd e m a Φ * beta4 (Module.End ℂ F)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fw_two_explicit (beta4 (Module.End ℂ F)) (dirX (piE dd e a))
    (pot4 e Φ) beta4_sq (beta4_dirX (piE dd e a)) (beta4_pot4 e Φ) (evenFW dd e m a Φ)
    (1 / (2 * m)) m (two_m_c m hm) (evenFW_eq_even1 dd e m a Φ hcomm)
  refine ⟨⟨beta4_sq, beta4_dirX (piE dd e a), beta4_pot4 e Φ⟩, pauli_static dd e a hcomm,
    double_comm_static dd e a hcomm Φ, ?_, evenFW_eq dd e m a Φ hcomm, ?_, ?_, ?_, ?_⟩
  · refine eq_transfer h1 (congrArg₂ had3 ?_ ?_) ?_ <;> rfl
  · refine eq_transfer h2 (congrArg₂ had3 ?_ ?_) ?_ <;> rfl
  · refine eq_transfer h3 ?_ ?_ <;> rfl
  · refine eq_transfer h4 ?_ ?_ <;> rfl
  · refine eq_transfer h5 ?_ ?_ <;> rfl

/-- 見出し `v1_fw_headline` の結論 (1)〜(7) をまとめた命題（C^∞(ℝ³, ℂ) で述べるための名前） -/
def StaticFW : Prop :=
    (beta4 (Module.End ℂ F) * beta4 (Module.End ℂ F) = 1
      ∧ beta4 (Module.End ℂ F) * dirX (piE dd e a)
          = -(dirX (piE dd e a) * beta4 (Module.End ℂ F))
      ∧ beta4 (Module.End ℂ F) * pot4 e Φ = pot4 e Φ * beta4 (Module.End ℂ F))
    ∧ sdR (piE dd e a) * sdR (piE dd e a)
        = dg (piSq dd e a) - e • sdR (fun l => mulOp (magB dd a l))
    ∧ sdR (piE dd e a) * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
          - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
            * sdR (piE dd e a)
        = -dg (mulOp (lap dd Φ)) - (2 : ℂ) • sdR (gradCross dd e a Φ)
    ∧ had3 ((1 / (2 * m)) • (beta4 (Module.End ℂ F) * dirX (piE dd e a))) (dirH dd e m a Φ)
        = evenFW dd e m a Φ + (1 / (2 * m)) • oddFW dd e m a Φ
          + (1 / (2 * m)) ^ 3 • rem3 (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ)
    ∧ evenFW dd e m a Φ
        = beta4 (Module.End ℂ F) * (m • (1 : Matrix (Fin 4) (Fin 4) (Module.End ℂ F))
            + (1 / (2 * m)) • diag4 (sdR (piE dd e a) * sdR (piE dd e a)))
          + pot4 e Φ
          - (e / (8 * m ^ 2)) • diag4 (sdR (piE dd e a)
                * (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
              - (sdR (piE dd e a) * dg (mulOp Φ) - dg (mulOp Φ) * sdR (piE dd e a))
                * sdR (piE dd e a))
    ∧ had3 ((1 / (2 * m)) • (beta4 (Module.End ℂ F) * ((1 / (2 * m)) • oddFW dd e m a Φ)))
          (evenFW dd e m a Φ + (1 / (2 * m)) • oddFW dd e m a Φ)
        = evenFW dd e m a Φ + (1 / (2 * m)) ^ 2 • oddFW2 dd e m a Φ
          + (1 / (2 * m)) ^ 3 • rem3' (1 / (2 * m)) (beta4 (Module.End ℂ F)) (oddFW dd e m a Φ)
              (even1 (1 / (2 * m)) (beta4 (Module.End ℂ F)) (dirX (piE dd e a)) (pot4 e Φ))
    ∧ beta4 (Module.End ℂ F) * evenFW dd e m a Φ
        = evenFW dd e m a Φ * beta4 (Module.End ℂ F)
    ∧ beta4 (Module.End ℂ F) * oddFW dd e m a Φ
        = -(oddFW dd e m a Φ * beta4 (Module.End ℂ F))
    ∧ beta4 (Module.End ℂ F) * oddFW2 dd e m a Φ
        = -(oddFW2 dd e m a Φ * beta4 (Module.End ℂ F))

/-- ℂ⁴ 値の関数 ψ への、作用素の行列の作用 -/
noncomputable def act (T : Matrix (Fin 4) (Fin 4) (Module.End ℂ F)) (ψ : Fin 4 → F) : Fin 4 → F :=
  fun i => ∑ j, T i j (ψ j)

/-- 行列の積は、ψ への作用の合成 -/
theorem act_mul (S T : Matrix (Fin 4) (Fin 4) (Module.End ℂ F)) (ψ : Fin 4 → F) :
    act (S * T) ψ = act S (act T ψ) := by
  funext i
  simp only [act, Matrix.mul_apply, LinearMap.sum_apply, LinearMap.mul_apply, map_sum]
  exact Finset.sum_comm

/-- Dirac の作用素の、ψ への作用：
    (Hψ)_i = Σ_j ( m β_ij ψ_j + Σ_k (α_k)_ij π_kψ_j ) + eΦψ_i -/
theorem act_dirH (ψ : Fin 4 → F) (i : Fin 4) :
    act (dirH dd e m a Φ) ψ i
      = (∑ j, (m • (CFT.AlphaV.β i j • ψ j)
          + (CFT.AlphaV.αx i j • piE dd e a 0 (ψ j) + CFT.AlphaV.αy i j • piE dd e a 1 (ψ j)
            + CFT.AlphaV.αz i j • piE dd e a 2 (ψ j))))
        + (e • Φ) * ψ i := by
  have hb : ∀ j, beta4 (Module.End ℂ F) i j (ψ j) = CFT.AlphaV.β i j • ψ j := by
    intro j
    show (algebraMap ℂ (Module.End ℂ F) (CFT.AlphaV.β i j)) (ψ j) = _
    rw [Module.algebraMap_end_apply]
  have hp : ∑ j, pot4 e Φ i j (ψ j) = (e • Φ) * ψ i := by
    rw [Finset.sum_eq_single i]
    · rw [pot4, Matrix.diagonal_apply_eq, mulOp_apply]
    · intro j _ hj
      rw [pot4, Matrix.diagonal_apply_ne' _ hj, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [← hp, ← Finset.sum_add_distrib]
  show (∑ j, dirH dd e m a Φ i j (ψ j)) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hb j]
  show (m • beta4 (Module.End ℂ F) i j + dirX (piE dd e a) i j + pot4 e Φ i j) (ψ j) = _
  rw [dirX_entry]
  rfl

end Dirac

/-! ### (5) 実例：ℝ³ の上の ℂ 値 C^∞ 関数 -/

/-- ℝ³ の上の、すべての有限階で連続微分可能な ℂ 値関数（C^∞(ℝ³, ℂ)）の ℂ-代数 -/
noncomputable def smoothC : Subalgebra ℂ ((Fin 3 → ℝ) → ℂ) where
  carrier := {f | ∀ k : ℕ, ContDiff ℝ k f}
  mul_mem' := by
    intro f g hf hg
    show ∀ k : ℕ, ContDiff ℝ k (fun x => f x * g x)
    intro k
    exact (hf k).mul (hg k)
  add_mem' := by
    intro f g hf hg
    show ∀ k : ℕ, ContDiff ℝ k (fun x => f x + g x)
    intro k
    exact (hf k).add (hg k)
  one_mem' := by
    show ∀ k : ℕ, ContDiff ℝ k (fun _ : Fin 3 → ℝ => (1 : ℂ))
    intro k
    exact contDiff_const
  zero_mem' := by
    show ∀ k : ℕ, ContDiff ℝ k (fun _ : Fin 3 → ℝ => (0 : ℂ))
    intro k
    exact contDiff_const
  algebraMap_mem' := by
    intro r
    show ∀ k : ℕ, ContDiff ℝ k (fun _ : Fin 3 → ℝ => r)
    intro k
    exact contDiff_const

/-- C^∞(ℝ³, ℂ) -/
abbrev SmC := ↥smoothC

theorem smC_contDiff (f : SmC) (k : ℕ) : ContDiff ℝ k (f : (Fin 3 → ℝ) → ℂ) := f.2 k

theorem smC_diffAt (f : SmC) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (f : (Fin 3 → ℝ) → ℂ) x :=
  ((smC_contDiff f 1).differentiable (by norm_num)) x

theorem pdC_mem (i : Fin 3) (f : SmC) :
    (fun x => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)) ∈ smoothC := by
  show ∀ k : ℕ, ContDiff ℝ k (fun x => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1))
  intro k
  have h1 : ContDiff ℝ k (fderiv ℝ (f : (Fin 3 → ℝ) → ℂ)) :=
    (smC_contDiff f (k + 1)).fderiv_right (m := k) (by norm_num)
  exact h1.clm_apply contDiff_const

/-- 偏微分 ∂/∂xⁱ（C^∞(ℝ³, ℂ) の ℂ-線形の導分） -/
noncomputable def pdC (i : Fin 3) : Derivation ℂ SmC SmC :=
  Derivation.mk'
    { toFun := fun f => ⟨fun x => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1), pdC_mem i f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        show fderiv ℝ (fun y => (f : (Fin 3 → ℝ) → ℂ) y + (g : (Fin 3 → ℝ) → ℂ) y) x
            (Pi.single i 1)
          = fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)
            + fderiv ℝ (g : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)
        rw [fderiv_add (smC_diffAt f x) (smC_diffAt g x)]
        rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        show fderiv ℝ (fun y => c * (f : (Fin 3 → ℝ) → ℂ) y) x (Pi.single i 1)
          = c * fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)
        rw [fderiv_const_mul (smC_diffAt f x) c]
        rfl }
    (by
      intro f g
      apply Subtype.ext
      funext x
      show fderiv ℝ (fun y => (f : (Fin 3 → ℝ) → ℂ) y * (g : (Fin 3 → ℝ) → ℂ) y) x
          (Pi.single i 1)
        = (f : (Fin 3 → ℝ) → ℂ) x * fderiv ℝ (g : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)
          + (g : (Fin 3 → ℝ) → ℂ) x * fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1)
      rw [fderiv_mul (smC_diffAt f x) (smC_diffAt g x)]
      rfl)

/-- 値の表示：(∂ᵢf)(x) = Df(x)(eᵢ) -/
theorem pdC_apply (i : Fin 3) (f : SmC) (x : Fin 3 → ℝ) :
    (pdC i f : (Fin 3 → ℝ) → ℂ) x = fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single i 1) :=
  rfl

theorem smC_diff_fderiv (f : SmC) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fderiv ℝ (f : (Fin 3 → ℝ) → ℂ)) x :=
  (((smC_contDiff f 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x

theorem smC_fderiv_apply_const (f : SmC) (x v w : Fin 3 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) y v) x w
      = fderiv ℝ (fderiv ℝ (f : (Fin 3 → ℝ) → ℂ)) x w v := by
  rw [fderiv_clm_apply (smC_diff_fderiv f x) (differentiableAt_const v)]
  simp

/-- ∂ᵢ∂ⱼf = ∂ⱼ∂ᵢf -/
theorem pdC_comm (i j : Fin 3) (f : SmC) : pdC i (pdC j f) = pdC j (pdC i f) := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) y (Pi.single j 1)) x (Pi.single i 1)
    = fderiv ℝ (fun y => fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) y (Pi.single i 1)) x (Pi.single j 1)
  rw [smC_fderiv_apply_const, smC_fderiv_apply_const]
  exact second_derivative_symmetric (fun y => (smC_diffAt f y).hasFDerivAt)
    (smC_diff_fderiv f x).hasFDerivAt _ _

/-- 座標関数 x_k（ℂ 値） -/
noncomputable def coordC (k : Fin 3) : SmC :=
  ⟨fun x => ((x k : ℝ) : ℂ), fun _ => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ k)⟩

/-- ∂ⱼx_k = δ_jk（偏微分は 0 ではない） -/
theorem pdC_coord (j k : Fin 3) : pdC j (coordC k) = if k = j then 1 else 0 := by
  apply Subtype.ext
  funext x
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => ((y k : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)) x :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).hasFDerivAt
  show fderiv ℝ (fun y : Fin 3 → ℝ => ((y k : ℝ) : ℂ)) x (Pi.single j 1) = _
  rw [h.fderiv]
  show (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k : ℝ) : ℂ) = _
  by_cases hkj : k = j
  · subst hkj
    rw [Pi.single_eq_same, if_pos rfl]
    exact Complex.ofReal_one
  · rw [Pi.single_eq_of_ne hkj, if_neg hkj]
    exact Complex.ofReal_zero

/-- 例：a = (0, x₀, 0) は一様な磁場 B = (0, 0, 1) を与え、Φ = x₀² は ∇²Φ = 2。
    見出しの σ·B の項と Darwin 項は、どちらも 0 でない外場をもつ -/
theorem uniform_field_example :
    magB pdC ![0, coordC 0, 0] = ![0, 0, 1] ∧ lap pdC (coordC 0 * coordC 0) = 2 := by
  have h00 : pdC 0 (coordC 0) = 1 := (pdC_coord 0 0).trans (if_pos rfl)
  have h10 : pdC 1 (coordC 0) = 0 := (pdC_coord 1 0).trans (if_neg (by decide))
  have h20 : pdC 2 (coordC 0) = 0 := (pdC_coord 2 0).trans (if_neg (by decide))
  constructor
  · funext l
    fin_cases l
    · show pdC 1 0 - pdC 2 (coordC 0) = 0
      rw [h20, map_zero, sub_zero]
    · show pdC 2 0 - pdC 0 0 = 0
      rw [map_zero, map_zero, sub_zero]
    · show pdC 0 (coordC 0) - pdC 1 0 = 1
      rw [h00, map_zero, sub_zero]
  · simp only [lap, Derivation.leibniz, h00, h10, h20, smul_eq_mul, mul_zero, mul_one, add_zero,
      map_add, map_zero]
    norm_num

/-- C^∞(ℝ³, ℂ) の上の π_k の値：(π_kf)(x) = −i(∂_kf)(x) − e a_k(x)f(x) -/
theorem piE_smooth_apply (e : ℂ) (a : Fin 3 → SmC) (k : Fin 3) (f : SmC) (x : Fin 3 → ℝ) :
    (piE pdC e a k f : (Fin 3 → ℝ) → ℂ) x
      = -(Complex.I * fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single k 1))
        - e * (a k : (Fin 3 → ℝ) → ℂ) x * (f : (Fin 3 → ℝ) → ℂ) x := by
  rw [piE_apply]
  rfl

/-- 【V.1 見出し、C^∞(ℝ³, ℂ) の上】実際の偏微分での FW 変換。
    仮定は `m ≠ 0` だけ。a_k、Φ は ℝ³ の上の任意の C^∞ 関数（静的な外場）。
    結論：`v1_fw_headline` の (1)〜(7) が、(π_kf)(x) = −i(∂_kf)(x) − e a_k(x)f(x) について
    成り立つ。外場が 0 でない例は `uniform_field_example`。 -/
theorem v1_fw_headline_smooth (e m : ℂ) (hm : m ≠ 0) (a : Fin 3 → SmC) (Φ : SmC) :
    StaticFW pdC e m a Φ
    ∧ ∀ (k : Fin 3) (f : SmC) (x : Fin 3 → ℝ),
      (piE pdC e a k f : (Fin 3 → ℝ) → ℂ) x
        = -(Complex.I * fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single k 1))
          - e * (a k : (Fin 3 → ℝ) → ℂ) x * (f : (Fin 3 → ℝ) → ℂ) x :=
  ⟨v1_fw_headline pdC e m a Φ pdC_comm hm, piE_smooth_apply e a⟩

end CFT.FWStatic
