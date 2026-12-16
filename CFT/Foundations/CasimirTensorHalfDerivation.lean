/-
  外部依存 C-16（一般スピン合成の分解存在）への段。
  前回 `CasimirProjectorDecomposition` は「Casimir が二次式 (C-a)(C-b)=0 を
  満たせば固有空間直和分解が存在する」ことを射影の明示構成で閉じた。
  残っていたのは、具体的な j ⊗ 1/2 テンソル積上で Casimir が実際に
  その二次式を満たすことの導出である。本モジュールは一般 CG 理論を
  引用せず、角運動量代数そのものから導出する：

    K := Σᵢ Jᵢσᵢ   （J はスピン j 側、σ は Pauli 側、互いに可換）
    K² = J² − K     （対角項は Jᵢ²、非対角対は交換関係で −Jₖσₖ）
    J² = j(j+1) なら (K − j)(K + j + 1) = 0
    全 Casimir C = Σᵢ (Jᵢ + σᵢ/2)² = (j(j+1) + 3/4) + K
    よって (C − a)(C − b) = 0、a=(j+1/2)(j+3/2)、b=(j−1/2)(j+1/2)
    射影 P=(K+(j+1))/(2j+1)、Q=(j−K)/(2j+1) は P+Q=1、P²=P、PQ=0、
    CP=aP、CQ=bQ を満たす（j⊗1/2 の分解の存在、複素係数で直接）。

  残り：重複度・次元の同定（dim E_a = 2j+2、dim E_b = 2j。最高重み
  ベクトルまたはトレース勘定が要る）と一般 CG 係数。
  代数照合：検証記録
  （sympy 厳密、j=1/2,1,3/2,2 の具体行列で全恒等式と tr P=2j+2）。
-/
import Mathlib

namespace CFT.CasimirTensorHalf

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- K = Σᵢ Jᵢσᵢ（テンソル積上の作用素として、J 側と σ 側は可換）。 -/
def K (J1 J2 J3 S1 S2 S3 : Module.End ℂ V) : Module.End ℂ V :=
  J1 * S1 + J2 * S2 + J3 * S3

/-- 全 Casimir の K 表示：C = (j(j+1) + 3/4)·1 + K。 -/
noncomputable def casimirOp (j : ℂ) (Kop : Module.End ℂ V) : Module.End ℂ V :=
  (j * (j + 1) + 3 / 4) • (1 : Module.End ℂ V) + Kop

/-- 対角項：(Jσ)² = J²（σ²=1 と可換性から）。 -/
theorem diag_term (J S : Module.End ℂ V) (hcomm : S * J = J * S)
    (hS : S * S = 1) : (J * S) * (J * S) = J * J := by
  calc (J * S) * (J * S) = J * (S * J) * S := by noncomm_ring
  _ = J * (J * S) * S := by rw [hcomm]
  _ = (J * J) * (S * S) := by noncomm_ring
  _ = J * J := by rw [hS, mul_one]

/-- 非対角対：(J_aσ_a)(J_bσ_b) + (J_bσ_b)(J_aσ_a) = −J_cσ_c。
    σ_aσ_b = iσ_c、σ_bσ_a = −iσ_c と [J_a,J_b] = iJ_c から出る。 -/
theorem pair_term (Ja Jb Jc Sa Sb Sc : Module.End ℂ V)
    (hSaJb : Sa * Jb = Jb * Sa) (hSbJa : Sb * Ja = Ja * Sb)
    (hSab : Sa * Sb = Complex.I • Sc) (hSba : Sb * Sa = -(Complex.I • Sc))
    (hJcomm : Ja * Jb - Jb * Ja = Complex.I • Jc) :
    (Ja * Sa) * (Jb * Sb) + (Jb * Sb) * (Ja * Sa) = -(Jc * Sc) := by
  have e1 : (Ja * Sa) * (Jb * Sb) = (Ja * Jb) * (Sa * Sb) := by
    calc (Ja * Sa) * (Jb * Sb) = Ja * (Sa * Jb) * Sb := by noncomm_ring
    _ = Ja * (Jb * Sa) * Sb := by rw [hSaJb]
    _ = (Ja * Jb) * (Sa * Sb) := by noncomm_ring
  have e2 : (Jb * Sb) * (Ja * Sa) = (Jb * Ja) * (Sb * Sa) := by
    calc (Jb * Sb) * (Ja * Sa) = Jb * (Sb * Ja) * Sa := by noncomm_ring
    _ = Jb * (Ja * Sb) * Sa := by rw [hSbJa]
    _ = (Jb * Ja) * (Sb * Sa) := by noncomm_ring
  rw [e1, e2, hSab, hSba]
  have h1 : (Ja * Jb) * (Complex.I • Sc) = Complex.I • ((Ja * Jb) * Sc) := by
    rw [mul_smul_comm]
  have h2 : (Jb * Ja) * (-(Complex.I • Sc)) = -(Complex.I • ((Jb * Ja) * Sc)) := by
    rw [mul_neg, mul_smul_comm]
  rw [h1, h2, ← sub_eq_add_neg, ← smul_sub]
  have h3 : (Ja * Jb) * Sc - (Jb * Ja) * Sc = (Complex.I • Jc) * Sc := by
    rw [← sub_mul, hJcomm]
  rw [h3, smul_mul_assoc, smul_smul]
  simp

/-- 核恒等式 K² = J² − K。仮定は角運動量代数と Pauli 代数、
    および J 側と σ 側の可換性のみ（CG 理論は使わない）。 -/
theorem k_sq (J1 J2 J3 S1 S2 S3 : Module.End ℂ V)
    (hS1J1 : S1 * J1 = J1 * S1) (hS2J2 : S2 * J2 = J2 * S2)
    (hS3J3 : S3 * J3 = J3 * S3)
    (hS1J2 : S1 * J2 = J2 * S1) (hS2J1 : S2 * J1 = J1 * S2)
    (hS2J3 : S2 * J3 = J3 * S2) (hS3J2 : S3 * J2 = J2 * S3)
    (hS3J1 : S3 * J1 = J1 * S3) (hS1J3 : S1 * J3 = J3 * S1)
    (hS1sq : S1 * S1 = 1) (hS2sq : S2 * S2 = 1) (hS3sq : S3 * S3 = 1)
    (hS12 : S1 * S2 = Complex.I • S3) (hS21 : S2 * S1 = -(Complex.I • S3))
    (hS23 : S2 * S3 = Complex.I • S1) (hS32 : S3 * S2 = -(Complex.I • S1))
    (hS31 : S3 * S1 = Complex.I • S2) (hS13 : S1 * S3 = -(Complex.I • S2))
    (hJ12 : J1 * J2 - J2 * J1 = Complex.I • J3)
    (hJ23 : J2 * J3 - J3 * J2 = Complex.I • J1)
    (hJ31 : J3 * J1 - J1 * J3 = Complex.I • J2) :
    K J1 J2 J3 S1 S2 S3 * K J1 J2 J3 S1 S2 S3
      = (J1 * J1 + J2 * J2 + J3 * J3) - K J1 J2 J3 S1 S2 S3 := by
  have hexp : K J1 J2 J3 S1 S2 S3 * K J1 J2 J3 S1 S2 S3
      = (J1 * S1) * (J1 * S1) + (J2 * S2) * (J2 * S2) + (J3 * S3) * (J3 * S3)
        + ((J1 * S1) * (J2 * S2) + (J2 * S2) * (J1 * S1))
        + ((J2 * S2) * (J3 * S3) + (J3 * S3) * (J2 * S2))
        + ((J3 * S3) * (J1 * S1) + (J1 * S1) * (J3 * S3)) := by
    unfold K
    noncomm_ring
  rw [hexp, diag_term J1 S1 hS1J1 hS1sq, diag_term J2 S2 hS2J2 hS2sq,
    diag_term J3 S3 hS3J3 hS3sq,
    pair_term J1 J2 J3 S1 S2 S3 hS1J2 hS2J1 hS12 hS21 hJ12,
    pair_term J2 J3 J1 S2 S3 S1 hS2J3 hS3J2 hS23 hS32 hJ23,
    pair_term J3 J1 J2 S3 S1 S2 hS3J1 hS1J3 hS31 hS13 hJ31]
  unfold K
  abel

/-- 全角運動量の二乗（1成分）：(J + σ/2)² = J² + Jσ + 1/4。 -/
theorem square_total (J S : Module.End ℂ V) (hcomm : J * S = S * J)
    (hS : S * S = 1) :
    (J + (1 / 2 : ℂ) • S) * (J + (1 / 2 : ℂ) • S)
      = J * J + J * S + (1 / 4 : ℂ) • (1 : Module.End ℂ V) := by
  have e : S * J = J * S := hcomm.symm
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hS, e]
  module

/-- 全 Casimir の同定：Σᵢ (Jᵢ + σᵢ/2)² = (j(j+1) + 3/4) + K
    （J² = j(j+1) のもとで）。 -/
theorem total_casimir_eq (J1 J2 J3 S1 S2 S3 : Module.End ℂ V) (j : ℂ)
    (hJ2 : J1 * J1 + J2 * J2 + J3 * J3 = (j * (j + 1)) • (1 : Module.End ℂ V))
    (hcomm1 : J1 * S1 = S1 * J1) (hcomm2 : J2 * S2 = S2 * J2)
    (hcomm3 : J3 * S3 = S3 * J3)
    (hS1sq : S1 * S1 = 1) (hS2sq : S2 * S2 = 1) (hS3sq : S3 * S3 = 1) :
    (J1 + (1 / 2 : ℂ) • S1) * (J1 + (1 / 2 : ℂ) • S1)
      + (J2 + (1 / 2 : ℂ) • S2) * (J2 + (1 / 2 : ℂ) • S2)
      + (J3 + (1 / 2 : ℂ) • S3) * (J3 + (1 / 2 : ℂ) • S3)
      = casimirOp j (K J1 J2 J3 S1 S2 S3) := by
  rw [square_total J1 S1 hcomm1 hS1sq, square_total J2 S2 hcomm2 hS2sq,
    square_total J3 S3 hcomm3 hS3sq]
  unfold casimirOp K
  have h34 : (1 / 4 : ℂ) • (1 : Module.End ℂ V) + (1 / 4 : ℂ) • (1 : Module.End ℂ V)
      + (1 / 4 : ℂ) • (1 : Module.End ℂ V)
      = (3 / 4 : ℂ) • (1 : Module.End ℂ V) := by
    rw [← add_smul, ← add_smul]
    norm_num
  have hsum : (j * (j + 1)) • (1 : Module.End ℂ V) + (3 / 4 : ℂ) • (1 : Module.End ℂ V)
      = (j * (j + 1) + 3 / 4) • (1 : Module.End ℂ V) := by
    rw [add_smul]
  calc (J1 * J1 + J1 * S1 + (1 / 4 : ℂ) • (1 : Module.End ℂ V))
        + (J2 * J2 + J2 * S2 + (1 / 4 : ℂ) • (1 : Module.End ℂ V))
        + (J3 * J3 + J3 * S3 + (1 / 4 : ℂ) • (1 : Module.End ℂ V))
      = (J1 * J1 + J2 * J2 + J3 * J3) + (J1 * S1 + J2 * S2 + J3 * S3)
        + ((1 / 4 : ℂ) • (1 : Module.End ℂ V) + (1 / 4 : ℂ) • (1 : Module.End ℂ V)
          + (1 / 4 : ℂ) • (1 : Module.End ℂ V)) := by abel
  _ = (j * (j + 1) + 3 / 4) • (1 : Module.End ℂ V)
        + (J1 * S1 + J2 * S2 + J3 * S3) := by rw [hJ2, h34, ← hsum]; abel

/-! ## K の二次式と因子分解 -/

variable (Kop : Module.End ℂ V) (j : ℂ)

/-- J² = j(j+1) のもとで K² = j(j+1) − K。 -/
theorem k_sq_of_j (J1 J2 J3 S1 S2 S3 : Module.End ℂ V)
    (hK : K J1 J2 J3 S1 S2 S3 * K J1 J2 J3 S1 S2 S3
      = (J1 * J1 + J2 * J2 + J3 * J3) - K J1 J2 J3 S1 S2 S3)
    (hJ2 : J1 * J1 + J2 * J2 + J3 * J3 = (j * (j + 1)) • (1 : Module.End ℂ V)) :
    K J1 J2 J3 S1 S2 S3 * K J1 J2 J3 S1 S2 S3
      = (j * (j + 1)) • (1 : Module.End ℂ V) - K J1 J2 J3 S1 S2 S3 := by
  rw [hK, hJ2]

/-- 因子分解 (K − j)(K + j + 1) = 0。固有値は j と −(j+1) のみ。 -/
theorem k_factor (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    (Kop - j • (1 : Module.End ℂ V)) * (Kop + (j + 1) • (1 : Module.End ℂ V)) = 0 := by
  have hexp : (Kop - j • (1 : Module.End ℂ V)) * (Kop + (j + 1) • (1 : Module.End ℂ V))
      = Kop * Kop + Kop - (j * (j + 1)) • (1 : Module.End ℂ V) := by
    simp only [sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc]
    module
  rw [hexp, hK]
  abel

/-- 逆順の因子分解 (K + j + 1)(K − j) = 0（スカラー因子は可換）。 -/
theorem k_factor' (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    (Kop + (j + 1) • (1 : Module.End ℂ V)) * (Kop - j • (1 : Module.End ℂ V)) = 0 := by
  have hexp : (Kop + (j + 1) • (1 : Module.End ℂ V)) * (Kop - j • (1 : Module.End ℂ V))
      = Kop * Kop + Kop - (j * (j + 1)) • (1 : Module.End ℂ V) := by
    simp only [add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc]
    module
  rw [hexp, hK]
  abel

/-- 全 Casimir の二次式：(C − a)(C − b) = 0、
    a = (j+1/2)(j+3/2)、b = (j−1/2)(j+1/2)。
    前回モジュールの射影分解が要求した仮定が、ここで導出された。 -/
theorem casimir_factor (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    (casimirOp j Kop - ((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V))
      * (casimirOp j Kop - ((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V)) = 0 := by
  have e1 : casimirOp j Kop - ((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V)
      = Kop - j • (1 : Module.End ℂ V) := by
    unfold casimirOp
    module
  have e2 : casimirOp j Kop - ((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V)
      = Kop + (j + 1) • (1 : Module.End ℂ V) := by
    unfold casimirOp
    module
  rw [e1, e2]
  exact k_factor Kop j hK

/-! ## 射影 P・Q（分解の存在、複素係数で直接） -/

/-- J = j+1/2 成分への射影 P = (K + (j+1))/(2j+1)。 -/
noncomputable def projPlus (j : ℂ) (Kop : Module.End ℂ V) : Module.End ℂ V :=
  (2 * j + 1)⁻¹ • (Kop + (j + 1) • (1 : Module.End ℂ V))

/-- J = j−1/2 成分への射影 Q = (j − K)/(2j+1)。 -/
noncomputable def projMinus (j : ℂ) (Kop : Module.End ℂ V) : Module.End ℂ V :=
  (2 * j + 1)⁻¹ • (j • (1 : Module.End ℂ V) - Kop)

/-- P + Q = 1（分解が全体を張る）。 -/
theorem projPlus_add_projMinus (hj : 2 * j + 1 ≠ 0) :
    projPlus j Kop + projMinus j Kop = 1 := by
  unfold projPlus projMinus
  rw [← smul_add]
  have h : Kop + (j + 1) • (1 : Module.End ℂ V)
      + (j • (1 : Module.End ℂ V) - Kop) = (2 * j + 1) • (1 : Module.End ℂ V) := by
    module
  rw [h, smul_smul, inv_mul_cancel₀ hj, one_smul]

/-- CP = aP（P の像は Casimir 固有値 a = (j+1/2)(j+3/2) の固有空間）。 -/
theorem casimir_mul_projPlus
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    casimirOp j Kop * projPlus j Kop
      = ((j + 1 / 2) * (j + 3 / 2)) • projPlus j Kop := by
  have hC : casimirOp j Kop
      = ((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V)
        + (Kop - j • (1 : Module.End ℂ V)) := by
    unfold casimirOp
    module
  rw [hC, add_mul]
  have h1 : (((j + 1 / 2) * (j + 3 / 2)) • (1 : Module.End ℂ V)) * projPlus j Kop
      = ((j + 1 / 2) * (j + 3 / 2)) • projPlus j Kop := by
    rw [smul_mul_assoc, one_mul]
  have h2 : (Kop - j • (1 : Module.End ℂ V)) * projPlus j Kop = 0 := by
    unfold projPlus
    rw [mul_smul_comm, k_factor Kop j hK, smul_zero]
  rw [h1, h2, add_zero]

/-- CQ = bQ（Q の像は Casimir 固有値 b = (j−1/2)(j+1/2) の固有空間）。 -/
theorem casimir_mul_projMinus
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    casimirOp j Kop * projMinus j Kop
      = ((j - 1 / 2) * (j + 1 / 2)) • projMinus j Kop := by
  have hC : casimirOp j Kop
      = ((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V)
        + (Kop + (j + 1) • (1 : Module.End ℂ V)) := by
    unfold casimirOp
    module
  rw [hC, add_mul]
  have h1 : (((j - 1 / 2) * (j + 1 / 2)) • (1 : Module.End ℂ V)) * projMinus j Kop
      = ((j - 1 / 2) * (j + 1 / 2)) • projMinus j Kop := by
    rw [smul_mul_assoc, one_mul]
  have h2 : (Kop + (j + 1) • (1 : Module.End ℂ V)) * projMinus j Kop = 0 := by
    unfold projMinus
    rw [mul_smul_comm]
    have hneg : j • (1 : Module.End ℂ V) - Kop
        = -(Kop - j • (1 : Module.End ℂ V)) := by abel
    rw [hneg, mul_neg, k_factor' Kop j hK, neg_zero, smul_zero]
  rw [h1, h2, add_zero]

/-- P² = P（射影の冪等性）。 -/
theorem projPlus_idempotent (hj : 2 * j + 1 ≠ 0)
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    projPlus j Kop * projPlus j Kop = projPlus j Kop := by
  have hsq : (Kop + (j + 1) • (1 : Module.End ℂ V))
        * (Kop + (j + 1) • (1 : Module.End ℂ V))
      = (2 * j + 1) • (Kop + (j + 1) • (1 : Module.End ℂ V)) := by
    have hdecomp : Kop + (j + 1) • (1 : Module.End ℂ V)
        = (Kop - j • (1 : Module.End ℂ V)) + (2 * j + 1) • (1 : Module.End ℂ V) := by
      module
    nth_rewrite 1 [hdecomp]
    rw [add_mul, k_factor Kop j hK]
    simp only [smul_mul_assoc, one_mul, zero_add]
  unfold projPlus
  rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
  congr 1
  field_simp

/-- PQ = 0（二つの成分は直交する射影）。 -/
theorem projPlus_mul_projMinus
    (hK : Kop * Kop = (j * (j + 1)) • (1 : Module.End ℂ V) - Kop) :
    projPlus j Kop * projMinus j Kop = 0 := by
  unfold projPlus projMinus
  rw [smul_mul_assoc, mul_smul_comm]
  have hneg : j • (1 : Module.End ℂ V) - Kop
      = -(Kop - j • (1 : Module.End ℂ V)) := by abel
  rw [hneg, mul_neg, k_factor' Kop j hK, neg_zero, smul_zero, smul_zero]

end CFT.CasimirTensorHalf
