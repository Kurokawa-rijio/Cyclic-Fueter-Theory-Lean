/-
  EX-H-1（地平線横断存在定理の入力仕様の第1段）：**乗算形の発展方程式の定式化**。

  くさび系の Ω の方程式 `rhsOm` は Ω_u·Ω_v/Ω の項を含み、Ω = 0 で意味を
  持たない。これを Ω 倍した形
    Ω·Ω_uv = Ω_u·Ω_v − 2Ω²·r_uv/r − Ω³(1−W²)²/r⁴
  は Ω による割り算を一切含まず（右辺の分母は r の冪のみ、sympy で検証済み：
  検証記録）、Ω = 0 でも
  ジェット式として正則である。ここではその定式化と、Ω ≠ 0 の点での元の系との
  同値性、および Ω = 0 の点で乗算形が課す**両立条件**を証明する：
    - 発展方程式から：Ω = 0 の点では Ω_u·Ω_v = 0 が必要。
    - 拘束（乗算形）から：Ω = 0 の点では Ω_u·r_u = 0 かつ Ω_v·r_v = 0 が必要。
      すなわち横断性（Ω_v ≠ 0）が成り立つ零点では r_v = 0 でなければならない
      （二重ヌル座標での地平線＝トラッピング地平線の条件と整合する）。

  これは存在定理そのものではない：乗算形は Ω = 0 で微分項の係数が落ちる
  退化した系であり、その Goursat 問題の存在は新しい解析を要する
  （検証記録 の EX-H-2 の監査を参照）。
-/
import CFT.Spherical.WedgeEYMSystem

open Real Set Filter Topology
open CFT.Wedge

namespace CFT.WedgeEvolutionMul

/-- 乗算形の Ω 方程式の右辺：Ω_u·Ω_v − 2Ω²·r_uv/r − Ω³(1−W²)²/r⁴。
    Ω による割り算を含まない。 -/
noncomputable def rhsOmMul (Om Ou Ov ruv r W : ℝ) : ℝ :=
  Ou * Ov - 2 * Om ^ 2 * ruv / r - Om ^ 3 * (1 - W ^ 2) ^ 2 / r ^ 4

/-- 乗算形の発展方程式：r と W の方程式は元のまま、Ω の方程式だけを
    Ω 倍したもの。Ω = 0 でも各項が意味を持つ。 -/
def WedgeEvolutionEqsMul (F : WedgeFields) : Prop :=
  ∀ u v, Duv F.r u v = rhsR (F.Om u v) (F.W u v) (Du F.r u v) (Dv F.r u v) (F.r u v)
    ∧ F.Om u v * Duv F.Om u v
        = rhsOmMul (F.Om u v) (Du F.Om u v) (Dv F.Om u v) (Duv F.r u v)
            (F.r u v) (F.W u v)
    ∧ Duv F.W u v = rhsW (F.Om u v) (F.W u v) (F.r u v)

/-- 乗算形の拘束：C_u・C_v を Ω 倍したもの。 -/
def WedgeConstraintsMul (F : WedgeFields) : Prop :=
  ∀ u v, F.Om u v * Duu F.r u v - Du F.Om u v * Du F.r u v
        + 2 * F.Om u v * (Du F.W u v) ^ 2 / F.r u v = 0
    ∧ F.Om u v * Dvv F.r u v - Dv F.Om u v * Dv F.r u v
        + 2 * F.Om u v * (Dv F.W u v) ^ 2 / F.r u v = 0

/-- 代数核：Ω ≠ 0 のもとで、Ω·rhsOm は乗算形の右辺に等しい。 -/
theorem mul_rhsOm {Om Ou Ov ruv r W : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    Om * rhsOm Om Ou Ov ruv r W = rhsOmMul Om Ou Ov ruv r W := by
  unfold rhsOm rhsOmMul
  field_simp
  ring

/-- 元の発展方程式は、Ω ≠ 0 の範囲では乗算形をみたす。 -/
theorem evolutionEqsMul_of_evolutionEqs {F : WedgeFields}
    (h : WedgeEvolutionEqs F)
    (hOm : ∀ u v, F.Om u v ≠ 0) (hr : ∀ u v, F.r u v ≠ 0) :
    WedgeEvolutionEqsMul F := by
  intro u v
  obtain ⟨h1, h2, h3⟩ := h u v
  refine ⟨h1, ?_, h3⟩
  rw [← mul_rhsOm (hOm u v) (hr u v), ← h2]

/-- 逆：乗算形は、Ω ≠ 0 の範囲では元の発展方程式をみたす。 -/
theorem evolutionEqs_of_evolutionEqsMul {F : WedgeFields}
    (h : WedgeEvolutionEqsMul F)
    (hOm : ∀ u v, F.Om u v ≠ 0) (hr : ∀ u v, F.r u v ≠ 0) :
    WedgeEvolutionEqs F := by
  intro u v
  obtain ⟨h1, h2, h3⟩ := h u v
  refine ⟨h1, ?_, h3⟩
  have key := mul_rhsOm (Om := F.Om u v) (Ou := Du F.Om u v)
    (Ov := Dv F.Om u v) (ruv := Duv F.r u v) (r := F.r u v) (W := F.W u v)
    (hOm u v) (hr u v)
  rw [← key] at h2
  exact (mul_left_cancel₀ (hOm u v) h2)

/-- 元の拘束は、Ω ≠ 0 の範囲では乗算形の拘束をみたす。 -/
theorem constraintsMul_of_constraints {F : WedgeFields}
    (h : WedgeConstraints F) (hOm : ∀ u v, F.Om u v ≠ 0) :
    WedgeConstraintsMul F := by
  intro u v
  obtain ⟨h1, h2⟩ := h u v
  have hO := hOm u v
  constructor
  · have e : F.Om u v * (Duu F.r u v - Du F.Om u v / F.Om u v * Du F.r u v
        + 2 * (Du F.W u v) ^ 2 / F.r u v)
      = F.Om u v * Duu F.r u v - Du F.Om u v * Du F.r u v
        + 2 * F.Om u v * (Du F.W u v) ^ 2 / F.r u v := by
      field_simp
      ring
    rw [h1, mul_zero] at e
    exact e.symm
  · have e : F.Om u v * (Dvv F.r u v - Dv F.Om u v / F.Om u v * Dv F.r u v
        + 2 * (Dv F.W u v) ^ 2 / F.r u v)
      = F.Om u v * Dvv F.r u v - Dv F.Om u v * Dv F.r u v
        + 2 * F.Om u v * (Dv F.W u v) ^ 2 / F.r u v := by
      field_simp
      ring
    rw [h2, mul_zero] at e
    exact e.symm

/-- 両立条件（発展方程式側）：乗算形の解では、Ω = 0 の点で Ω_u·Ω_v = 0
    でなければならない。乗算形の Ω 方程式は Ω = 0 でこの拘束に退化する。 -/
theorem duOm_mul_dvOm_eq_zero_at_zero {F : WedgeFields}
    (h : WedgeEvolutionEqsMul F) {u v : ℝ} (h0 : F.Om u v = 0) :
    Du F.Om u v * Dv F.Om u v = 0 := by
  have h2 := (h u v).2.1
  have key : rhsOmMul (F.Om u v) (Du F.Om u v) (Dv F.Om u v) (Duv F.r u v)
        (F.r u v) (F.W u v)
      = Du F.Om u v * Dv F.Om u v := by
    rw [h0]
    simp [rhsOmMul]
  rw [key, h0, zero_mul] at h2
  exact h2.symm

/-- 両立条件（拘束側）：乗算形の拘束のもとでは、Ω = 0 の点で
    Ω_u·r_u = 0 かつ Ω_v·r_v = 0。横断性 Ω_v ≠ 0 の零点では r_v = 0、
    Ω_u ≠ 0 の零点では r_u = 0 が必要になる。 -/
theorem constraintsMul_at_zero {F : WedgeFields}
    (h : WedgeConstraintsMul F) {u v : ℝ} (h0 : F.Om u v = 0) :
    Du F.Om u v * Du F.r u v = 0 ∧ Dv F.Om u v * Dv F.r u v = 0 := by
  obtain ⟨h1, h2⟩ := h u v
  rw [h0] at h1 h2
  simp only [zero_mul, mul_zero, zero_div, zero_sub, add_zero, neg_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

end CFT.WedgeEvolutionMul
