/-
  外部依存 C-16（一般スピン合成の分解存在）への段。
  j ⊗ 1/2 の分解で実際に使うのは、Casimir 作用素 C が相異なる
  二つの固有値 a ≠ b のみを持ち (C-a)(C-b)=0 を満たすことである。
  ここでは一般 CG 理論を引用せず、射影 P=(C-b)/(a-b) を明示的に
  構成して固有空間への直和分解の存在・一意性・次元加法性を証明する。
  残り：具体的なテンソル積上で Casimir がこの二次式を満たすことの
  導出と、最高重みベクトルからの重複度1の同定。
  代数照合：検証記録（sympy厳密）。
-/
import Mathlib

namespace CFT.CasimirProjector

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (C : Module.End ℝ V) {a b : ℝ}

/-- Casimir 射影 P = (C - b)/(a-b)。 -/
noncomputable def proj (a b : ℝ) (C : Module.End ℝ V) : Module.End ℝ V :=
  (a - b)⁻¹ • (C - b • (1 : Module.End ℝ V))

theorem proj_apply (x : V) :
    proj a b C x = (a - b)⁻¹ • (C x - b • x) := by
  simp [proj]

/-- 二次式 (C-a)(C-b)=0 のベクトル形を仮定する。 -/

theorem casimir_proj (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) (x : V) :
    C (proj a b C x) = a • proj a b C x := by
  rw [proj_apply, map_smul, map_sub, map_smul, hC x]
  have h : (a + b) • C x - (a * b) • x - b • C x = a • (C x - b • x) := by
    module
  rw [h, smul_smul, smul_smul]
  congr 1
  field_simp

theorem proj_idempotent (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) (x : V) :
    proj a b C (proj a b C x) = proj a b C x := by
  rw [proj_apply, casimir_proj C hab hC x]
  have h : a • proj a b C x - b • proj a b C x
      = (a - b) • proj a b C x := by module
  rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]

/-- 補射影 Q x = x - P x は固有値 b の固有ベクトル。 -/
theorem casimir_compl (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) (x : V) :
    C (x - proj a b C x) = b • (x - proj a b C x) := by
  rw [map_sub, casimir_proj C hab hC x]
  have hne : (a - b) ≠ 0 := sub_ne_zero.mpr hab
  apply smul_right_injective V hne
  have h1 : (a - b) • proj a b C x = C x - b • x := by
    rw [proj_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have e : (a - b) • (C x - a • proj a b C x)
      = (a - b) • (b • (x - proj a b C x)) := by
    have h2 : (a - b) • (C x - a • proj a b C x)
        = (a - b) • C x - a • ((a - b) • proj a b C x) := by module
    have h3 : (a - b) • (b • (x - proj a b C x))
        = b • ((a - b) • x - (a - b) • proj a b C x) := by module
    rw [h2, h3, h1]
    module
  exact e

theorem decomp (x : V) : proj a b C x + (x - proj a b C x) = x := by
  abel

/-- 分解の一意性：固有値 a 成分は P x に限る。 -/
theorem decomp_unique (hab : a ≠ b) {x u v : V}
    (hx : u + v = x) (hu : C u = a • u) (hv : C v = b • v) :
    u = proj a b C x ∧ v = x - proj a b C x := by
  have hpx : proj a b C x = u := by
    rw [← hx, map_add, proj_apply, proj_apply, hu, hv]
    have hne : (a - b) ≠ 0 := sub_ne_zero.mpr hab
    have e1 : (a - b)⁻¹ • (a • u - b • u) = u := by
      have : a • u - b • u = (a - b) • u := by module
      rw [this, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have e2 : (a - b)⁻¹ • (b • v - b • v) = 0 := by simp
    rw [e1, e2, add_zero]
  constructor
  · exact hpx.symm
  · rw [hpx, ← hx]; abel

/-- 固有空間同士は自明に交わる。 -/
theorem eigenspaces_disjoint (hab : a ≠ b) :
    Disjoint (LinearMap.ker (C - a • (1 : Module.End ℝ V)))
      (LinearMap.ker (C - b • (1 : Module.End ℝ V))) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  simp only [Submodule.mem_inf, LinearMap.mem_ker] at hx
  obtain ⟨ha, hb⟩ := hx
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.one_apply,
    sub_eq_zero] at ha hb
  have : (a - b) • x = 0 := by
    have : a • x = b • x := by rw [← ha, ← hb]
    have h : a • x - b • x = (a - b) • x := by module
    rw [← h, this, sub_self]
  have hx0 : x = 0 :=
    (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)
  simp [hx0]

/-- 固有空間は全体を張る（射影による明示的分解）。 -/
theorem eigenspaces_codisjoint (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) :
    Codisjoint (LinearMap.ker (C - a • (1 : Module.End ℝ V)))
      (LinearMap.ker (C - b • (1 : Module.End ℝ V))) := by
  rw [codisjoint_iff_le_sup]
  intro x _
  have hmem_a : proj a b C x ∈
      LinearMap.ker (C - a • (1 : Module.End ℝ V)) := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_eq_zero]
    exact casimir_proj C hab hC x
  have hmem_b : x - proj a b C x ∈
      LinearMap.ker (C - b • (1 : Module.End ℝ V)) := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_eq_zero]
    exact casimir_compl C hab hC x
  exact Submodule.mem_sup.mpr ⟨proj a b C x, hmem_a, x - proj a b C x, hmem_b,
    decomp C x⟩

/-- 直和分解の存在：V = E_a ⊕ E_b（IsCompl）。 -/
theorem eigenspaces_isCompl (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) :
    IsCompl (LinearMap.ker (C - a • (1 : Module.End ℝ V)))
      (LinearMap.ker (C - b • (1 : Module.End ℝ V))) :=
  ⟨eigenspaces_disjoint C hab, eigenspaces_codisjoint C hab hC⟩

/-- 有限次元では次元が加法的：dim E_a + dim E_b = dim V。
    j⊗1/2 では dim E_{j+1/2}=2j+2、dim E_{j-1/2}=2j の勘定の土台。 -/
theorem finrank_eigenspaces_add [FiniteDimensional ℝ V] (hab : a ≠ b) (hC : ∀ x : V, C (C x) = (a + b) • C x - (a * b) • x) :
    Module.finrank ℝ (LinearMap.ker (C - a • (1 : Module.End ℝ V)))
      + Module.finrank ℝ (LinearMap.ker (C - b • (1 : Module.End ℝ V)))
      = Module.finrank ℝ V :=
  Submodule.finrank_add_eq_of_isCompl (eigenspaces_isCompl C hab hC)

/-! ## j ⊗ 1/2 への特殊化（Casimir 固有値の算術） -/

/-- J=j+1/2 の Casimir 固有値。 -/
theorem casimir_plus (j : ℝ) :
    (j + 1 / 2) * (j + 3 / 2) = j ^ 2 + 2 * j + 3 / 4 := by ring

/-- J=j-1/2 の Casimir 固有値。 -/
theorem casimir_minus (j : ℝ) :
    (j - 1 / 2) * (j + 1 / 2) = j ^ 2 - 1 / 4 := by ring

/-- 固有値の差は 2j+1（j≥0 で非零、射影の分母）。 -/
theorem casimir_gap (j : ℝ) :
    (j + 1 / 2) * (j + 3 / 2) - (j - 1 / 2) * (j + 1 / 2) = 2 * j + 1 := by
  ring

theorem casimir_gap_ne_zero {j : ℝ} (hj : 0 ≤ j) :
    (j + 1 / 2) * (j + 3 / 2) ≠ (j - 1 / 2) * (j + 1 / 2) := by
  have h := casimir_gap j
  intro heq
  rw [heq, sub_self] at h
  linarith

/-- 成分次元の和 (2j+2)+2j = 2(2j+1)（j⊗1/2 の総次元）。 -/
theorem component_dim_sum (m : ℕ) : (m + 2) + m = 2 * (m + 1) := by ring

end CFT.CasimirProjector
