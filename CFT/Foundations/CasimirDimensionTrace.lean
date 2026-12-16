/-
  外部依存 C-16（一般スピン合成の分解存在・重複度）の次元同定
  前々回 `CasimirProjectorDecomposition` で射影分解の存在、前回
  `CasimirTensorHalfDerivation` で具体 j ⊗ 1/2 上の Casimir 二次式と
  射影 P=(K+(j+1))/(2j+1)、Q=(j-K)/(2j+1) の冪等性・直交性まで閉じた。
  残っていたのは次元・重複度の同定 dim E_a = 2j+2、dim E_b = 2j である。

  本モジュールは一般 CG 理論を引用せず、トレース勘定で閉じる：
    tr(Jᵢσᵢ) = 0
      （σ 側の別の Pauli 行列による共役で符号が反転する。テンソル積の
        トレース公式も引用しない）
    よって tr K = 0、tr P = (j+1)/(2j+1) · dim V、tr Q = j/(2j+1) · dim V
    冪等作用素については tr = 像の次元（Mathlib 土台 IsProj.trace）
    dim V = 2(2j+1)（n := 2j+1 と置けば dim V = 2n）のとき
      dim (range P) = n+1 = 2j+2 = 2(j+1/2)+1
      dim (range Q) = n-1 = 2j   = 2(j-1/2)+1
    すなわち二成分の次元はスピン j±1/2 の既約表現の次元 2J+1 に
    ちょうど一致し、和が全体 2n を尽くすので重複度は各 1 である。
  さらに range P・range Q が Casimir 固有空間そのものであることも示す。
  残り：一般 CG 係数（j₁ ⊗ j₂ の一般形）。
  代数照合：検証記録
  （sympy 厳密、j=1/2,1,3/2,2 の具体行列で tr K=0、tr P=n+1、
    tr Q=n-1、rank P=n+1、rank Q=n-1）。
-/
import Mathlib
import CFT.Foundations.CasimirTensorHalfDerivation

namespace CFT.CasimirDimension

open CFT.CasimirTensorHalf

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ## トレースの消滅（反交換共役） -/

/-- 反交換する対合 U（U²=1、UA = −AU）がある作用素 A のトレースは 0。
    U による共役が A を −A に送り、トレースは共役で不変だからである。 -/
theorem trace_eq_zero_of_anticommute (A U : Module.End ℂ V)
    (hU : U * U = 1) (hanti : U * A = -(A * U)) :
    LinearMap.trace ℂ V A = 0 := by
  have hconj : U * A * U = -A := by
    rw [hanti, neg_mul, mul_assoc, hU, mul_one]
  have htr : LinearMap.trace ℂ V (U * A * U) = LinearMap.trace ℂ V A := by
    rw [LinearMap.trace_mul_comm ℂ (U * A) U, ← mul_assoc, hU, one_mul]
  rw [hconj, map_neg] at htr
  have : (2 : ℂ) * LinearMap.trace ℂ V A = 0 := by linear_combination -htr
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

/-- tr(Jσ) = 0：σ と反交換し J と可換な対合 U（別の Pauli 行列）による
    共役で Jσ の符号が反転する。 -/
theorem trace_J_mul_S_eq_zero (J S U : Module.End ℂ V)
    (hU : U * U = 1) (hUJ : U * J = J * U) (hUS : U * S = -(S * U)) :
    LinearMap.trace ℂ V (J * S) = 0 := by
  apply trace_eq_zero_of_anticommute (J * S) U hU
  calc U * (J * S) = J * (U * S) := by rw [← mul_assoc, hUJ, mul_assoc]
  _ = -(J * S * U) := by rw [hUS]; noncomm_ring

/-- tr K = 0（K = Σᵢ Jᵢσᵢ）。各項は別の Pauli 行列との反交換で消える。 -/
theorem trace_K_eq_zero (J1 J2 J3 S1 S2 S3 : Module.End ℂ V)
    (hS1sq : S1 * S1 = 1) (hS2sq : S2 * S2 = 1) (hS3sq : S3 * S3 = 1)
    (hS2J1 : S2 * J1 = J1 * S2) (hS3J2 : S3 * J2 = J2 * S3)
    (hS1J3 : S1 * J3 = J3 * S1)
    (hS21 : S2 * S1 = -(S1 * S2)) (hS32 : S3 * S2 = -(S2 * S3))
    (hS13 : S1 * S3 = -(S3 * S1)) :
    LinearMap.trace ℂ V (K J1 J2 J3 S1 S2 S3) = 0 := by
  unfold K
  rw [map_add, map_add,
    trace_J_mul_S_eq_zero J1 S1 S2 hS2sq hS2J1 hS21,
    trace_J_mul_S_eq_zero J2 S2 S3 hS3sq hS3J2 hS32,
    trace_J_mul_S_eq_zero J3 S3 S1 hS1sq hS1J3 hS13, add_zero, add_zero]

/-! ## 射影のトレース -/

variable (Kop : Module.End ℂ V) (j : ℂ)

/-- tr P = (tr K + (j+1)·dim V)/(2j+1)。 -/
theorem trace_projPlus :
    LinearMap.trace ℂ V (projPlus j Kop)
      = (2 * j + 1)⁻¹ * (LinearMap.trace ℂ V Kop
          + (j + 1) * (Module.finrank ℂ V : ℂ)) := by
  unfold projPlus
  rw [map_smul, map_add, map_smul, LinearMap.trace_one, smul_eq_mul, smul_eq_mul]

/-- tr Q = (j·dim V − tr K)/(2j+1)。 -/
theorem trace_projMinus :
    LinearMap.trace ℂ V (projMinus j Kop)
      = (2 * j + 1)⁻¹ * (j * (Module.finrank ℂ V : ℂ)
          - LinearMap.trace ℂ V Kop) := by
  unfold projMinus
  rw [map_smul, map_sub, map_smul, LinearMap.trace_one, smul_eq_mul, smul_eq_mul]

/-- Q の冪等性（Q = 1 − P と P の冪等性から）。 -/
theorem projMinus_idempotent (hj : 2 * j + 1 ≠ 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    projMinus j Kop * projMinus j Kop = projMinus j Kop := by
  have hQ : projMinus j Kop = 1 - projPlus j Kop := by
    have h := projPlus_add_projMinus Kop j hj
    rw [← h]; abel
  have hP := projPlus_idempotent Kop j hj hK
  rw [hQ]
  calc (1 - projPlus j Kop) * (1 - projPlus j Kop)
      = 1 - projPlus j Kop - projPlus j Kop
        + projPlus j Kop * projPlus j Kop := by noncomm_ring
  _ = 1 - projPlus j Kop := by rw [hP]; abel

/-! ## 冪等作用素のトレース＝像の次元 -/

/-- 冪等作用素 P について tr P = dim (range P)（複素数として）。 -/
theorem trace_eq_finrank_range_of_idempotent (P : Module.End ℂ V)
    (hP : P * P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hproj : LinearMap.IsProj (LinearMap.range P) P := by
    constructor
    · intro x; exact LinearMap.mem_range_self P x
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      have : P (P y) = P y := by
        have h := congrFun (congrArg DFunLike.coe hP) y
        simpa [LinearMap.mul_apply] using h
      exact this
  exact hproj.trace

/-! ## 次元同定（n = 2j+1、dim V = 2n） -/

/-- dim (range P) = n+1。スピン j+1/2 成分の次元 2(j+1/2)+1。 -/
theorem finrank_range_projPlus (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * j + 1 = (n : ℂ))
    (hdim : Module.finrank ℂ V = 2 * n)
    (htr : LinearMap.trace ℂ V Kop = 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    Module.finrank ℂ (LinearMap.range (projPlus j Kop)) = n + 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hj : 2 * j + 1 ≠ 0 := by rw [hn]; exact hn0
  have htrP : LinearMap.trace ℂ V (projPlus j Kop) = (n : ℂ) + 1 := by
    rw [trace_projPlus, htr, hdim]
    push_cast
    rw [← hn]
    field_simp
    ring
  have h := trace_eq_finrank_range_of_idempotent (projPlus j Kop)
    (projPlus_idempotent Kop j hj hK)
  rw [htrP] at h
  have h' : (Module.finrank ℂ (LinearMap.range (projPlus j Kop)) : ℂ)
      = ((n + 1 : ℕ) : ℂ) := by push_cast; rw [← h]
  exact_mod_cast h'

/-- dim (range Q) = n-1。スピン j-1/2 成分の次元 2(j-1/2)+1。 -/
theorem finrank_range_projMinus (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * j + 1 = (n : ℂ))
    (hdim : Module.finrank ℂ V = 2 * n)
    (htr : LinearMap.trace ℂ V Kop = 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    Module.finrank ℂ (LinearMap.range (projMinus j Kop)) = n - 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hj : 2 * j + 1 ≠ 0 := by rw [hn]; exact hn0
  have htrQ : LinearMap.trace ℂ V (projMinus j Kop) = (n : ℂ) - 1 := by
    rw [trace_projMinus, htr, hdim]
    push_cast
    rw [← hn]
    field_simp
    ring
  have h := trace_eq_finrank_range_of_idempotent (projMinus j Kop)
    (projMinus_idempotent Kop j hj hK)
  rw [htrQ] at h
  have h' : (Module.finrank ℂ (LinearMap.range (projMinus j Kop)) : ℂ)
      = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one, ← h]
  exact_mod_cast h'

/-- 二成分の次元の和は全体 2n を尽くす（重複度は各 1 で、余りはない）。 -/
theorem finrank_range_add (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * j + 1 = (n : ℂ))
    (hdim : Module.finrank ℂ V = 2 * n)
    (htr : LinearMap.trace ℂ V Kop = 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    Module.finrank ℂ (LinearMap.range (projPlus j Kop))
      + Module.finrank ℂ (LinearMap.range (projMinus j Kop)) = 2 * n := by
  rw [finrank_range_projPlus Kop j n hn1 hn hdim htr hK,
    finrank_range_projMinus Kop j n hn1 hn hdim htr hK]
  omega

/-- 次元はスピン j±1/2 の既約表現の次元 2J+1 に一致する。 -/
theorem finrank_range_eq_two_spin_add_one (n : ℕ) (hn1 : 1 ≤ n)
    (hn : 2 * j + 1 = (n : ℂ)) (hdim : Module.finrank ℂ V = 2 * n)
    (htr : LinearMap.trace ℂ V Kop = 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    (Module.finrank ℂ (LinearMap.range (projPlus j Kop)) : ℂ)
        = 2 * (j + 1 / 2) + 1
      ∧ (Module.finrank ℂ (LinearMap.range (projMinus j Kop)) : ℂ)
        = 2 * (j - 1 / 2) + 1 := by
  constructor
  · rw [finrank_range_projPlus Kop j n hn1 hn hdim htr hK]
    push_cast
    linear_combination -hn
  · rw [finrank_range_projMinus Kop j n hn1 hn hdim htr hK, Nat.cast_sub hn1]
    push_cast
    linear_combination -hn

/-! ## 像＝Casimir 固有空間 -/

/-- range P は Casimir 固有値 a=(j+1/2)(j+3/2) の固有空間そのもの。 -/
theorem range_projPlus_eq_ker (hj : 2 * j + 1 ≠ 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    LinearMap.range (projPlus j Kop)
      = LinearMap.ker (casimirOp j Kop
          - ((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply, sub_eq_zero]
    have h := casimir_mul_projPlus Kop j hK
    have hy := congrFun (congrArg DFunLike.coe h) y
    simpa [LinearMap.mul_apply] using hy
  · intro x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply, sub_eq_zero] at hx
    -- C x = a • x から K x = j • x、よって P x = x
    have hKx : Kop x = j • x := by
      have hCx : casimirOp j Kop x
          = (j * (j + 1) + 3 / 4) • x + Kop x := by
        unfold casimirOp
        simp [LinearMap.add_apply, LinearMap.smul_apply]
      rw [hCx] at hx
      have : Kop x = ((j + 1 / 2) * (j + 3 / 2)) • x
          - (j * (j + 1) + 3 / 4) • x := by
        rw [← hx]; abel
      rw [this]
      module
    refine ⟨x, ?_⟩
    unfold projPlus
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.one_apply]
    rw [hKx]
    have h : j • x + (j + 1) • x = (2 * j + 1) • x := by module
    rw [h, smul_smul, inv_mul_cancel₀ hj, one_smul]

/-- range Q は Casimir 固有値 b=(j-1/2)(j+1/2) の固有空間そのもの。 -/
theorem range_projMinus_eq_ker (hj : 2 * j + 1 ≠ 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    LinearMap.range (projMinus j Kop)
      = LinearMap.ker (casimirOp j Kop
          - ((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply, sub_eq_zero]
    have h := casimir_mul_projMinus Kop j hK
    have hy := congrFun (congrArg DFunLike.coe h) y
    simpa [LinearMap.mul_apply] using hy
  · intro x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.one_apply, sub_eq_zero] at hx
    have hKx : Kop x = -(j + 1) • x := by
      have hCx : casimirOp j Kop x
          = (j * (j + 1) + 3 / 4) • x + Kop x := by
        unfold casimirOp
        simp [LinearMap.add_apply, LinearMap.smul_apply]
      rw [hCx] at hx
      have : Kop x = ((j - 1 / 2) * (j + 1 / 2)) • x
          - (j * (j + 1) + 3 / 4) • x := by
        rw [← hx]; abel
      rw [this]
      module
    refine ⟨x, ?_⟩
    unfold projMinus
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.one_apply]
    rw [hKx]
    have h : j • x - (-(j + 1) • x) = (2 * j + 1) • x := by module
    rw [h, smul_smul, inv_mul_cancel₀ hj, one_smul]

/-- 固有空間の次元：dim E_a = n+1、dim E_b = n-1（重複度各 1）。 -/
theorem finrank_eigenspaces (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * j + 1 = (n : ℂ))
    (hdim : Module.finrank ℂ V = 2 * n)
    (htr : LinearMap.trace ℂ V Kop = 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    Module.finrank ℂ (LinearMap.ker (casimirOp j Kop
        - ((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V))) = n + 1
      ∧ Module.finrank ℂ (LinearMap.ker (casimirOp j Kop
        - ((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V))) = n - 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hj : 2 * j + 1 ≠ 0 := by rw [hn]; exact hn0
  constructor
  · rw [← range_projPlus_eq_ker Kop j hj hK]
    exact finrank_range_projPlus Kop j n hn1 hn hdim htr hK
  · rw [← range_projMinus_eq_ker Kop j hj hK]
    exact finrank_range_projMinus Kop j n hn1 hn hdim htr hK

end CFT.CasimirDimension
