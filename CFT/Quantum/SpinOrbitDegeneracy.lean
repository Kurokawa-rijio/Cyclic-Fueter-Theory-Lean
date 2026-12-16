/-
F2 第4段：スピン軌道作用素 P = σ·L

 の命題帳の記録では `CFT.Quantum.SpinOrbitDegeneracy`（定理 30 件）が
「Lean 化済み（未ビルド）」とされていたが、点検で当該モジュールは
実在しないことが判明した。
したがって F2-3・F2-4.1・F3-2 の旧記録は根拠を持たず、
本モジュールで F3VectorSpectrum と同じ抽象枠組み（交換関係だけを使う）で再構成する。

■ 設定。L_a = (i/2) X_a（[L_a, L_b] = i ε_abc L_c）を ℂ 上の線形写像とし、
スピノルを対 s = ⟨u, v⟩ とする。P = σ·L は
(P s).u = L3 u + (L1 - i L2) v, (P s).v = (L1 + i L2) u - L3 v.
交換関係だけから P² + P = (Σ L_a²) ⊗ 1（`spinOrbit_sq_add`）。
Casimir がスカラー l(l+1) なら P² + P = l(l+1)（`spinOrbit_quadratic`）。
P の対角ブロックは L3 と -L3 で和は 0（`trace_spinOrbit`：tr P = 0 のブロック版）。
射影 E± = (P + l + 1)/(2l+1), (l - P)/(2l+1) の冪等性・和 1・積 0・固有値。
D = -(2P + 3/2) の固有値：P = l の殻で -(k+3/2)、P = -(l+1) の殻で k+1/2
（k = 2l。命題帳の「k - 1/2」は誤りで「k + 1/2」が正しい——
spin-1/2・spin-1 の具体例で sympy 照合済み。±(n+3/2) の形は n = k-1 への
読み替えで回復する）。

■ 一般形（F3 の `trace_sum_kron_traceless` に対応）：トレース 0 の 2×2 係数行列
A_a に対する一般化作用素のブロック・トレースは 0（`gen_trace`）。
パウリ行列の積の表（`pauli_sq`・`pauli_mul`）も併せて示す。
-/
import Mathlib

namespace CFT.SpinOrbit

variable {M: Type*} [AddCommGroup M] [Module ℂ M] (L1 L2 L3: M →ₗ[ℂ] M)

/-- L_a = (i/2) X_a の交換関係 [L_a, L_b] = i ε_abc L_c -/
structure LRel: Prop where
r12: ∀ v, L1 (L2 v) - L2 (L1 v) = Complex.I • L3 v
r23: ∀ v, L2 (L3 v) - L3 (L2 v) = Complex.I • L1 v
r31: ∀ v, L3 (L1 v) - L1 (L3 v) = Complex.I • L2 v

/-- スピノル（対） -/
@[ext] structure Pair (M: Type*) where
u: M
v: M

/-- P = σ·L：(P s).u = L3 u + (L1 - i L2) v、(P s).v = (L1 + i L2) u - L3 v -/
def spinP (s: Pair M): Pair M:=
⟨L3 s.u + (L1 s.v - Complex.I • L2 s.v),
(L1 s.u + Complex.I • L2 s.u) - L3 s.v⟩

/-- Casimir C = Σ L_a² -/
def cas (h: M): M:= L1 (L1 h) + L2 (L2 h) + L3 (L3 h)

variable {L1 L2 L3}

/-- P² + P = C の第1成分 -/
theorem spinOrbit_sq_add_u (h: LRel L1 L2 L3) (s: Pair M):
(spinP L1 L2 L3 (spinP L1 L2 L3 s)).u + (spinP L1 L2 L3 s).u
= cas L1 L2 L3 s.u:= by
simp only [spinP, cas, map_add, map_sub, map_smul]
rw [show L3 (L1 s.v) = L1 (L3 s.v) + Complex.I • L2 s.v by
rw [← h.r31 s.v]; abel,
show L3 (L2 s.v) = L2 (L3 s.v) - Complex.I • L1 s.v by
rw [← h.r23 s.v]; abel,
show L1 (L2 s.u) = L2 (L1 s.u) + Complex.I • L3 s.u by
rw [← h.r12 s.u]; abel]
simp only [smul_smul, Complex.I_mul_I, smul_add, smul_sub, neg_smul, one_smul]
abel

/-- P² + P = C の第2成分 -/
theorem spinOrbit_sq_add_v (h: LRel L1 L2 L3) (s: Pair M):
(spinP L1 L2 L3 (spinP L1 L2 L3 s)).v + (spinP L1 L2 L3 s).v
= cas L1 L2 L3 s.v:= by
simp only [spinP, cas, map_add, map_sub, map_smul]
rw [show L1 (L3 s.u) = L3 (L1 s.u) - Complex.I • L2 s.u by
rw [← h.r31 s.u]; abel,
show L2 (L3 s.u) = L3 (L2 s.u) + Complex.I • L1 s.u by
rw [← h.r23 s.u]; abel,
show L1 (L2 s.v) = L2 (L1 s.v) + Complex.I • L3 s.v by
rw [← h.r12 s.v]; abel]
simp only [smul_smul, Complex.I_mul_I, smul_add, smul_sub, neg_smul, one_smul]
abel

/-- P² + P = (Σ L_a²) ⊗ 1（両成分） -/
theorem spinOrbit_sq_add (h: LRel L1 L2 L3) (s: Pair M):
(spinP L1 L2 L3 (spinP L1 L2 L3 s)).u + (spinP L1 L2 L3 s).u
= cas L1 L2 L3 s.u
∧ (spinP L1 L2 L3 (spinP L1 L2 L3 s)).v + (spinP L1 L2 L3 s).v
= cas L1 L2 L3 s.v:=
⟨spinOrbit_sq_add_u h s, spinOrbit_sq_add_v h s⟩

/-- Casimir がスカラー l(l+1) なら P² + P = l(l+1)（1成分） -/
theorem spinOrbit_quadratic_u (h: LRel L1 L2 L3) {l: ℂ}
(hC: ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s: Pair M):
(spinP L1 L2 L3 (spinP L1 L2 L3 s)).u + (spinP L1 L2 L3 s).u
= (l * (l + 1)) • s.u:= by
rw [spinOrbit_sq_add_u h s, hC]

/-- Casimir がスカラー l(l+1) なら P² + P = l(l+1)（2成分） -/
theorem spinOrbit_quadratic_v (h: LRel L1 L2 L3) {l: ℂ}
(hC: ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s: Pair M):
(spinP L1 L2 L3 (spinP L1 L2 L3 s)).v + (spinP L1 L2 L3 s).v
= (l * (l + 1)) • s.v:= by
rw [spinOrbit_sq_add_v h s, hC]

variable (L1 L2 L3 : M →ₗ[ℂ] M)

/-- E₊ = (P + l + 1)/(2l+1) -/
noncomputable def projPlus (l : ℂ) (s : Pair M) : Pair M :=
  ⟨(2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).u + (l + 1) • s.u),
   (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).v + (l + 1) • s.v)⟩

/-- E₋ = (l - P)/(2l+1) -/
noncomputable def projMinus (l : ℂ) (s : Pair M) : Pair M :=
  ⟨(2 * l + 1)⁻¹ • (l • s.u - (spinP L1 L2 L3 s).u),
   (2 * l + 1)⁻¹ • (l • s.v - (spinP L1 L2 L3 s).v)⟩

/-- 【F2-4.1】P(E₊s) = l • E₊s（1成分） -/
theorem projPlus_eigen_u (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).u
      = l • (projPlus L1 L2 L3 l s).u := by
  have hP2 : (spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).u
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (spinP L1 L2 L3 s)).u
          + (l + 1) • (spinP L1 L2 L3 s).u) := by
    simp only [projPlus, spinP, map_add, map_sub, map_smul, smul_add, smul_sub]
    module
  have hP2' : (spinP L1 L2 L3 (spinP L1 L2 L3 s)).u
      = cas L1 L2 L3 s.u - (spinP L1 L2 L3 s).u :=
    eq_sub_of_add_eq (spinOrbit_sq_add_u h s)
  rw [hP2, hP2', hC]
  simp only [projPlus]
  module

/-- 【F2-4.1】P(E₊s) = l • E₊s（2成分） -/
theorem projPlus_eigen_v (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).v
      = l • (projPlus L1 L2 L3 l s).v := by
  have hP2 : (spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).v
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (spinP L1 L2 L3 s)).v
          + (l + 1) • (spinP L1 L2 L3 s).v) := by
    simp only [projPlus, spinP, map_add, map_sub, map_smul, smul_add, smul_sub]
    module
  have hP2' : (spinP L1 L2 L3 (spinP L1 L2 L3 s)).v
      = cas L1 L2 L3 s.v - (spinP L1 L2 L3 s).v :=
    eq_sub_of_add_eq (spinOrbit_sq_add_v h s)
  rw [hP2, hP2', hC]
  simp only [projPlus]
  module

/-- 【F2-4.1】P(E₋s) = -(l+1) • E₋s（1成分） -/
theorem projMinus_eigen_u (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).u
      = -(l + 1) • (projMinus L1 L2 L3 l s).u := by
  have hP2 : (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).u
      = (2 * l + 1)⁻¹ • (l • (spinP L1 L2 L3 s).u
          - (spinP L1 L2 L3 (spinP L1 L2 L3 s)).u) := by
    simp only [projMinus, spinP, map_add, map_sub, map_smul, smul_add, smul_sub]
    module
  have hP2' : (spinP L1 L2 L3 (spinP L1 L2 L3 s)).u
      = cas L1 L2 L3 s.u - (spinP L1 L2 L3 s).u :=
    eq_sub_of_add_eq (spinOrbit_sq_add_u h s)
  rw [hP2, hP2', hC]
  simp only [projMinus]
  module

/-- 【F2-4.1】P(E₋s) = -(l+1) • E₋s（2成分） -/
theorem projMinus_eigen_v (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).v
      = -(l + 1) • (projMinus L1 L2 L3 l s).v := by
  have hP2 : (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).v
      = (2 * l + 1)⁻¹ • (l • (spinP L1 L2 L3 s).v
          - (spinP L1 L2 L3 (spinP L1 L2 L3 s)).v) := by
    simp only [projMinus, spinP, map_add, map_sub, map_smul, smul_add, smul_sub]
    module
  have hP2' : (spinP L1 L2 L3 (spinP L1 L2 L3 s)).v
      = cas L1 L2 L3 s.v - (spinP L1 L2 L3 s).v :=
    eq_sub_of_add_eq (spinOrbit_sq_add_v h s)
  rw [hP2, hP2', hC]
  simp only [projMinus]
  module

/-- 【F2-4.1】E₊ の冪等性（1成分） -/
theorem projPlus_idem_u (h : LRel L1 L2 L3) {l : ℂ} (hl : 2 * l + 1 ≠ 0)
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projPlus L1 L2 L3 l (projPlus L1 L2 L3 l s)).u
      = (projPlus L1 L2 L3 l s).u := by
  have h1 : (projPlus L1 L2 L3 l (projPlus L1 L2 L3 l s)).u
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).u
          + (l + 1) • (projPlus L1 L2 L3 l s).u) := rfl
  rw [h1, projPlus_eigen_u (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  have h2 : l • (projPlus L1 L2 L3 l s).u + (l + 1) • (projPlus L1 L2 L3 l s).u
      = (2 * l + 1) • (projPlus L1 L2 L3 l s).u := by module
  rw [h2, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₊ の冪等性（2成分） -/
theorem projPlus_idem_v (h : LRel L1 L2 L3) {l : ℂ} (hl : 2 * l + 1 ≠ 0)
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projPlus L1 L2 L3 l (projPlus L1 L2 L3 l s)).v
      = (projPlus L1 L2 L3 l s).v := by
  have h1 : (projPlus L1 L2 L3 l (projPlus L1 L2 L3 l s)).v
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (projPlus L1 L2 L3 l s)).v
          + (l + 1) • (projPlus L1 L2 L3 l s).v) := rfl
  rw [h1, projPlus_eigen_v (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  have h2 : l • (projPlus L1 L2 L3 l s).v + (l + 1) • (projPlus L1 L2 L3 l s).v
      = (2 * l + 1) • (projPlus L1 L2 L3 l s).v := by module
  rw [h2, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₋ の冪等性（1成分） -/
theorem projMinus_idem_u (h : LRel L1 L2 L3) {l : ℂ} (hl : 2 * l + 1 ≠ 0)
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projMinus L1 L2 L3 l (projMinus L1 L2 L3 l s)).u
      = (projMinus L1 L2 L3 l s).u := by
  have h1 : (projMinus L1 L2 L3 l (projMinus L1 L2 L3 l s)).u
      = (2 * l + 1)⁻¹ • (l • (projMinus L1 L2 L3 l s).u
          - (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).u) := rfl
  rw [h1, projMinus_eigen_u (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  have h2 : l • (projMinus L1 L2 L3 l s).u
        - (-(l + 1) • (projMinus L1 L2 L3 l s).u)
      = (2 * l + 1) • (projMinus L1 L2 L3 l s).u := by module
  rw [h2, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₋ の冪等性（2成分） -/
theorem projMinus_idem_v (h : LRel L1 L2 L3) {l : ℂ} (hl : 2 * l + 1 ≠ 0)
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projMinus L1 L2 L3 l (projMinus L1 L2 L3 l s)).v
      = (projMinus L1 L2 L3 l s).v := by
  have h1 : (projMinus L1 L2 L3 l (projMinus L1 L2 L3 l s)).v
      = (2 * l + 1)⁻¹ • (l • (projMinus L1 L2 L3 l s).v
          - (spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).v) := rfl
  rw [h1, projMinus_eigen_v (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  have h2 : l • (projMinus L1 L2 L3 l s).v
        - (-(l + 1) • (projMinus L1 L2 L3 l s).v)
      = (2 * l + 1) • (projMinus L1 L2 L3 l s).v := by module
  rw [h2, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₊ + E₋ = 1（1成分） -/
theorem projPlus_add_projMinus_u {l : ℂ} (hl : 2 * l + 1 ≠ 0) (s : Pair M) :
    (projPlus L1 L2 L3 l s).u + (projMinus L1 L2 L3 l s).u = s.u := by
  have h1 : (projPlus L1 L2 L3 l s).u + (projMinus L1 L2 L3 l s).u
      = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u) := by
    show (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).u + (l + 1) • s.u)
        + (2 * l + 1)⁻¹ • (l • s.u - (spinP L1 L2 L3 s).u)
        = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u)
    module
  rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₊ + E₋ = 1（2成分） -/
theorem projPlus_add_projMinus_v {l : ℂ} (hl : 2 * l + 1 ≠ 0) (s : Pair M) :
    (projPlus L1 L2 L3 l s).v + (projMinus L1 L2 L3 l s).v = s.v := by
  have h1 : (projPlus L1 L2 L3 l s).v + (projMinus L1 L2 L3 l s).v
      = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.v) := by
    show (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).v + (l + 1) • s.v)
        + (2 * l + 1)⁻¹ • (l • s.v - (spinP L1 L2 L3 s).v)
        = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.v)
    module
  rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】E₊E₋ = 0（1成分） -/
theorem projPlus_mul_projMinus_u (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projPlus L1 L2 L3 l (projMinus L1 L2 L3 l s)).u = 0 := by
  have h1 : (projPlus L1 L2 L3 l (projMinus L1 L2 L3 l s)).u
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).u
          + (l + 1) • (projMinus L1 L2 L3 l s).u) := rfl
  rw [h1, projMinus_eigen_u (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  module

/-- 【F2-4.1】E₊E₋ = 0（2成分） -/
theorem projPlus_mul_projMinus_v (h : LRel L1 L2 L3) {l : ℂ}
    (hC : ∀ v, cas L1 L2 L3 v = (l * (l + 1)) • v) (s : Pair M) :
    (projPlus L1 L2 L3 l (projMinus L1 L2 L3 l s)).v = 0 := by
  have h1 : (projPlus L1 L2 L3 l (projMinus L1 L2 L3 l s)).v
      = (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 (projMinus L1 L2 L3 l s)).v
          + (l + 1) • (projMinus L1 L2 L3 l s).v) := rfl
  rw [h1, projMinus_eigen_v (L1 := L1) (L2 := L2) (L3 := L3) h hC s]
  module

/-- 【F2-4.1】P の固有値 l の殻では E₊ = 1（1成分） -/
theorem projPlus_of_eigen_u {l : ℂ} (hl : 2 * l + 1 ≠ 0) (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = l • s.u) :
    (projPlus L1 L2 L3 l s).u = s.u := by
  have h1 : (projPlus L1 L2 L3 l s).u = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u) := by
    show (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).u + (l + 1) • s.u)
        = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u)
    rw [hu]
    module
  rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- 【F2-4.1】P の固有値 l の殻では E₋ = 0（1成分） -/
theorem projMinus_of_eigen_u {l : ℂ} (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = l • s.u) :
    (projMinus L1 L2 L3 l s).u = 0 := by
  show (2 * l + 1)⁻¹ • (l • s.u - (spinP L1 L2 L3 s).u) = 0
  rw [hu, sub_self, smul_zero]

/-- 【F2-4.1】P の固有値 -(l+1) の殻では E₊ = 0（1成分） -/
theorem projPlus_of_eigenMinus_u {l : ℂ} (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = -(l + 1) • s.u) :
    (projPlus L1 L2 L3 l s).u = 0 := by
  show (2 * l + 1)⁻¹ • ((spinP L1 L2 L3 s).u + (l + 1) • s.u) = 0
  rw [hu]
  module

/-- 【F2-4.1】P の固有値 -(l+1) の殻では E₋ = 1（1成分） -/
theorem projMinus_of_eigenMinus_u {l : ℂ} (hl : 2 * l + 1 ≠ 0) (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = -(l + 1) • s.u) :
    (projMinus L1 L2 L3 l s).u = s.u := by
  have h1 : (projMinus L1 L2 L3 l s).u = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u) := by
    show (2 * l + 1)⁻¹ • (l • s.u - (spinP L1 L2 L3 s).u)
        = (2 * l + 1)⁻¹ • ((2 * l + 1) • s.u)
    rw [hu]
    module
  rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- D = -(2P + 3/2) -/
noncomputable def diracD (s : Pair M) : Pair M :=
  ⟨-((2 : ℂ) • (spinP L1 L2 L3 s).u + (3 / 2 : ℂ) • s.u),
   -((2 : ℂ) • (spinP L1 L2 L3 s).v + (3 / 2 : ℂ) • s.v)⟩

/-- 【F2-5】P = l の殻での D の固有値 -(k+3/2)（k = 2l、第1成分） -/
theorem diracD_of_eigenPlus_u {l : ℂ} (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = l • s.u) :
    (diracD L1 L2 L3 s).u = (-(2 * l + 3 / 2)) • s.u := by
  show -((2 : ℂ) • (spinP L1 L2 L3 s).u + (3 / 2 : ℂ) • s.u)
      = (-(2 * l + 3 / 2)) • s.u
  rw [hu]
  module

/-- 【F2-5】P = -(l+1) の殻での D の固有値 k+1/2（k = 2l、第1成分）。
    命題帳の「k - 1/2」は誤りで「k + 1/2」が正しい（具体例で照合済み）。
    ±(n+3/2) の形は n = k-1 への読み替えで回復する。 -/
theorem diracD_of_eigenMinus_u {l : ℂ} (s : Pair M)
    (hu : (spinP L1 L2 L3 s).u = -(l + 1) • s.u) :
    (diracD L1 L2 L3 s).u = (2 * l + 1 / 2) • s.u := by
  show -((2 : ℂ) • (spinP L1 L2 L3 s).u + (3 / 2 : ℂ) • s.u)
      = (2 * l + 1 / 2) • s.u
  rw [hu]
  module

/-- パウリ行列 -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY, pauliZ]

/-- 【F2-3.1】パウリ行列の二乗は 1 -/
theorem pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

/-- 【F2-3.1】パウリ行列の積の表 -/
theorem pauli_mul_xy : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

theorem pauli_mul_yx : pauli 1 * pauli 0 = -Complex.I • pauli 2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

theorem pauli_mul_yz : pauli 1 * pauli 2 = Complex.I • pauli 0 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

theorem pauli_mul_zy : pauli 2 * pauli 1 = -Complex.I • pauli 0 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

theorem pauli_mul_zx : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

theorem pauli_mul_xz : pauli 0 * pauli 2 = -Complex.I • pauli 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring

/-- パウリ行列のトレースは 0 -/
theorem pauli_trace (a : Fin 3) : Matrix.trace (pauli a) = 0 := by
  fin_cases a <;> simp [pauli, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]

/-- 係数行列 A_a に対する一般化作用素 Σ_a A_a ⊗ L_a -/
def genP (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (s : Pair M) : Pair M :=
  ⟨(A 0 0 0 • L1 s.u + A 0 0 1 • L1 s.v)
      + (A 1 0 0 • L2 s.u + A 1 0 1 • L2 s.v)
      + (A 2 0 0 • L3 s.u + A 2 0 1 • L3 s.v),
   (A 0 1 0 • L1 s.u + A 0 1 1 • L1 s.v)
      + (A 1 1 0 • L2 s.u + A 1 1 1 • L2 s.v)
      + (A 2 1 0 • L3 s.u + A 2 1 1 • L3 s.v)⟩

/-- 【F3-2】トレース 0 の係数行列に対する一般化作用素のブロック・トレースは 0。
    F3 の `trace_sum_kron_traceless`（tr(Σ L_a ⊗ S_a) = 0）の抽象版。 -/
theorem gen_trace (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (htr : ∀ a, Matrix.trace (A a) = 0) (u : M) :
    (genP L1 L2 L3 A ⟨u, 0⟩).u + (genP L1 L2 L3 A ⟨0, u⟩).v = 0 := by
  have h11 : ∀ a, A a 1 1 = -A a 0 0 := by
    intro a
    have h := htr a
    rw [Matrix.trace_fin_two] at h
    exact eq_neg_of_add_eq_zero_right h
  simp only [genP, map_zero, smul_zero, add_zero]
  rw [h11 0, h11 1, h11 2]
  simp only [neg_smul]
  abel

/-- 一般化作用素にパウリ行列を入れると spinP になる -/
theorem genP_pauli (s : Pair M) :
    genP L1 L2 L3 pauli s = spinP L1 L2 L3 s := by
  ext
  · simp [genP, spinP, pauli, pauliX, pauliY, pauliZ] <;> abel
  · simp [genP, spinP, pauli, pauliX, pauliY, pauliZ] <;> abel

/-- 【F2-3.3】tr P = 0（対角ブロック L3 と -L3 の和が 0） -/
theorem trace_spinOrbit (u : M) :
    (spinP L1 L2 L3 ⟨u, 0⟩).u + (spinP L1 L2 L3 ⟨0, u⟩).v = 0 := by
  simpa only [genP_pauli] using gen_trace L1 L2 L3 pauli pauli_trace u

end CFT.SpinOrbit
