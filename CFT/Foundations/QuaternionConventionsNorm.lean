/-
  四元数の規約とノルムの乗法性。

  単位虚四元数 i, j, k は i² = j² = k² = ijk = −1 をみたし、
  ij = k、jk = i、ki = j（逆順は符号が変わる）。
  ノルム |q| = √(normSq q) は乗法的である：|pq| = |p| |q|。
  とくに単位四元数の積は単位四元数である。
-/
import CFT.Foundations.QuaternionBasics

open Quaternion

namespace CFT.QuaternionConventions

/-- 単位虚四元数 i（定義） -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- 単位虚四元数 j（定義） -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- 単位虚四元数 k（定義） -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- 四元数のノルム |q| = √(normSq q)（定義） -/
noncomputable def qnorm (q : ℍ[ℝ]) : ℝ := Real.sqrt (Quaternion.normSq q)

/-- 補題（計算・軽）：ij = k、jk = i、ki = j。仮定なし -/
theorem ij_jk_ki : qi * qj = qk ∧ qj * qk = qi ∧ qk * qi = qj := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [qi, qj, qk, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]

/-- 補題（計算・軽）：ji = −k、kj = −i、ik = −j（非可換性）。仮定なし -/
theorem ji_kj_ik : qj * qi = -qk ∧ qk * qj = -qi ∧ qi * qk = -qj := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [qi, qj, qk, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK]

/-- 定理（計算・軽）：ノルムの乗法性 |pq| = |p| |q|。
    種類：定理／強さ：すべての実四元数 p, q／仮定：なし。
    normSq の乗法性（`CFT.AlphaI.normSq_mul'`）と平方根の乗法性から従う -/
theorem qnorm_mul (p q : ℍ[ℝ]) : qnorm (p * q) = qnorm p * qnorm q := by
  have hp : 0 ≤ Quaternion.normSq p := by
    rw [Quaternion.normSq_def']
    positivity
  unfold qnorm
  rw [CFT.AlphaI.normSq_mul', Real.sqrt_mul hp]

/-- 系（計算・軽）：単位四元数（normSq = 1）の積は単位四元数である。
    種類：系／強さ：すべての実四元数 p, q／仮定：normSq p = normSq q = 1 -/
theorem unit_mul_unit (p q : ℍ[ℝ]) (hp : Quaternion.normSq p = 1)
    (hq : Quaternion.normSq q = 1) : Quaternion.normSq (p * q) = 1 := by
  rw [CFT.AlphaI.normSq_mul', hp, hq, mul_one]

/-- 組立て定理（計算・軽）：四元数の規約 i² = j² = k² = ijk = −1 と、
    ノルムの乗法性 |pq| = |p| |q|（すべての p, q）。
    種類：組立て定理／強さ：規約は `CFT.AlphaI.i_sq`・`j_sq`・`k_sq`・`ijk`、
    乗法性は `qnorm_mul`／仮定：なし -/
theorem quaternion_conventions_and_norm_mul :
    qi * qi = -1 ∧ qj * qj = -1 ∧ qk * qk = -1 ∧ qi * qj * qk = -1
      ∧ (∀ p q : ℍ[ℝ], qnorm (p * q) = qnorm p * qnorm q)
      ∧ (∀ p q : ℍ[ℝ], Quaternion.normSq (p * q)
          = Quaternion.normSq p * Quaternion.normSq q) :=
  ⟨CFT.AlphaI.i_sq, CFT.AlphaI.j_sq, CFT.AlphaI.k_sq, CFT.AlphaI.ijk,
    qnorm_mul, CFT.AlphaI.normSq_mul'⟩

end CFT.QuaternionConventions
