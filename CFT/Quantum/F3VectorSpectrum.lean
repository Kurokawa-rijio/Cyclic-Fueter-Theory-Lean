/-
  F3 第2段（2026-11-25、計画の段8）：S³ のベクトル場（マクスウェル場）のスペクトルの導出

  F3 第1段（`F3MaxwellYMQuantization`）は ω_n = n、縮退 2(n² − 1)（n ≥ 2）を入力として置いた。
  この段では、それを S³ = SU(2) の左不変な枠の代数から導く。

  ■ 設定。S³ ⊂ ℍ の右からの掛け算 x ↦ x·e_a（e_a = i, j, k）が与える接ベクトル場
    X_1, X_2, X_3（左不変、正規直交）は
        [X_a, X_b] = 2 ε_abc X_c
    をみたす（ℝ⁴ の多項式の上の微分として具体的に構成し、交換関係・接していること・
    1 次の関数でのカシミール Σ X_a² = −3 を証明：`comm12` ほか）。
    1 形式 A = Σ f_a θ^a を枠の成分 f = (f_1, f_2, f_3) で表すと、
        (*dA)_d = Σ ε_dba X_b f_a − 2 f_d        （curl = P − 2、P f = X × f）
        δA = −(X_1 f_1 + X_2 f_2 + X_3 f_3)      （D f = X·f）
    （−2 は Maurer–Cartan の式 dθ^a = −ε_abc θ^b∧θ^c から。）

  ■ 抽象的な代数（交換関係だけを使う。`SU2Rel`）：
    (1) P(P f) = G(D f) + 2 P f − C f    （C = Σ X_a²、G h = (X_a h)）
    (2) P G = 2 G、 D P = 2 D、 D G = C
    (3) curl ∘ G = 0（勾配の curl は 0）
    (4) 横波（D f = 0）でカシミールが C f = c f のとき
            curl² f + 2 curl f + c f = 0
    (5) c = −k(k+2)（次数 k の調和関数）なら、固有値 λ は
            (λ − k)(λ + k + 2) = 0、 すなわち λ = k または λ = −(k + 2)
        マクスウェル場の振動数 ω = |λ| = n で、n = k（ヘリシティ +）か n = k + 2（ヘリシティ −）。
  ■ 縮退：次数 k の空間 V_k（次元 (k+1)²）の上の成分の空間 V_k³ で、tr P = 0
    （P の対角ブロックは 0）、勾配の部分（次元 (k+1)²、curl = 0）を除いた横波の部分
    （次元 2(k+1)²）の上の tr curl = −6(k+1)² から
        d₊ = k² − 1、 d₋ = (k+1)(k+3)
    （`multiplicities`）。振動数 n では d₊(k = n) + d₋(k = n − 2) = 2(n² − 1)（`degeneracy_total`）。
    数値（スピン l の表現での固有値の数え上げ）でも照合済み。
-/
import Mathlib

namespace CFT.F3Spec

/-! ### 枠の成分（三つ組） -/

/-- 1 形式の枠の成分 (f_1, f_2, f_3) -/
@[ext] structure Tri (M : Type*) where
  a : M
  b : M
  c : M

section Abstract

variable {M : Type*} [AddCommGroup M] (X1 X2 X3 : M →+ M)

/-- su(2) の交換関係 [X_a, X_b] = 2ε_abc X_c（各点で） -/
structure SU2Rel : Prop where
  r12 : ∀ v, X1 (X2 v) - X2 (X1 v) = (2 : ℤ) • X3 v
  r23 : ∀ v, X2 (X3 v) - X3 (X2 v) = (2 : ℤ) • X1 v
  r31 : ∀ v, X3 (X1 v) - X1 (X3 v) = (2 : ℤ) • X2 v

/-- P f = X × f -/
def crossP (f : Tri M) : Tri M :=
  ⟨X2 f.c - X3 f.b, X3 f.a - X1 f.c, X1 f.b - X2 f.a⟩

/-- D f = X·f（−δ） -/
def divD (f : Tri M) : M := X1 f.a + X2 f.b + X3 f.c

/-- G h = (X_1 h, X_2 h, X_3 h)（勾配） -/
def gradG (h : M) : Tri M := ⟨X1 h, X2 h, X3 h⟩

/-- カシミール C = Σ X_a² -/
def cas (h : M) : M := X1 (X1 h) + X2 (X2 h) + X3 (X3 h)

/-- curl = *d = P − 2 -/
def curl (f : Tri M) : Tri M :=
  ⟨(crossP X1 X2 X3 f).a - (2 : ℤ) • f.a, (crossP X1 X2 X3 f).b - (2 : ℤ) • f.b,
    (crossP X1 X2 X3 f).c - (2 : ℤ) • f.c⟩

variable {X1 X2 X3}

/-- 【F3S-1】P(P f) の第1成分 = X_1(D f) + 2(P f)_1 − C f_1 -/
theorem cross_cross_a (h : SU2Rel X1 X2 X3) (f : Tri M) :
    (crossP X1 X2 X3 (crossP X1 X2 X3 f)).a
      = X1 (divD X1 X2 X3 f) + (2 : ℤ) • (crossP X1 X2 X3 f).a - cas X1 X2 X3 f.a := by
  simp only [crossP, divD, cas, map_add, map_sub]
  rw [show X2 (X1 f.b) = X1 (X2 f.b) - (2 : ℤ) • X3 f.b by rw [← h.r12 f.b]; abel,
    show X3 (X1 f.c) = X1 (X3 f.c) + (2 : ℤ) • X2 f.c by rw [← h.r31 f.c]; abel]
  simp only [smul_sub]
  abel

/-- 【F3S-2】P(P f) の第2成分 -/
theorem cross_cross_b (h : SU2Rel X1 X2 X3) (f : Tri M) :
    (crossP X1 X2 X3 (crossP X1 X2 X3 f)).b
      = X2 (divD X1 X2 X3 f) + (2 : ℤ) • (crossP X1 X2 X3 f).b - cas X1 X2 X3 f.b := by
  simp only [crossP, divD, cas, map_add, map_sub]
  rw [show X1 (X2 f.a) = X2 (X1 f.a) + (2 : ℤ) • X3 f.a by rw [← h.r12 f.a]; abel,
    show X3 (X2 f.c) = X2 (X3 f.c) - (2 : ℤ) • X1 f.c by rw [← h.r23 f.c]; abel]
  simp only [smul_sub]
  abel

/-- 【F3S-3】P(P f) の第3成分 -/
theorem cross_cross_c (h : SU2Rel X1 X2 X3) (f : Tri M) :
    (crossP X1 X2 X3 (crossP X1 X2 X3 f)).c
      = X3 (divD X1 X2 X3 f) + (2 : ℤ) • (crossP X1 X2 X3 f).c - cas X1 X2 X3 f.c := by
  simp only [crossP, divD, cas, map_add, map_sub]
  rw [show X1 (X3 f.a) = X3 (X1 f.a) - (2 : ℤ) • X2 f.a by rw [← h.r31 f.a]; abel,
    show X2 (X3 f.b) = X3 (X2 f.b) + (2 : ℤ) • X1 f.b by rw [← h.r23 f.b]; abel]
  simp only [smul_sub]
  abel

/-- 【F3S-4】P G = 2G -/
theorem cross_grad (h : SU2Rel X1 X2 X3) (g : M) :
    crossP X1 X2 X3 (gradG X1 X2 X3 g) = ⟨(2 : ℤ) • X1 g, (2 : ℤ) • X2 g, (2 : ℤ) • X3 g⟩ := by
  ext
  · exact h.r23 g
  · exact h.r31 g
  · exact h.r12 g

/-- 【F3S-5】D P = 2D -/
theorem div_cross (h : SU2Rel X1 X2 X3) (f : Tri M) :
    divD X1 X2 X3 (crossP X1 X2 X3 f) = (2 : ℤ) • divD X1 X2 X3 f := by
  simp only [crossP, divD, map_sub]
  calc X1 (X2 f.c) - X1 (X3 f.b) + (X2 (X3 f.a) - X2 (X1 f.c)) + (X3 (X1 f.b) - X3 (X2 f.a))
      = (X1 (X2 f.c) - X2 (X1 f.c)) + (X2 (X3 f.a) - X3 (X2 f.a))
          + (X3 (X1 f.b) - X1 (X3 f.b)) := by abel
    _ = (2 : ℤ) • X3 f.c + (2 : ℤ) • X1 f.a + (2 : ℤ) • X2 f.b := by
        rw [h.r12, h.r23, h.r31]
    _ = (2 : ℤ) • (X1 f.a + X2 f.b + X3 f.c) := by
        simp only [smul_add]; abel

/-- 【F3S-6】D G = C -/
theorem div_grad (g : M) : divD X1 X2 X3 (gradG X1 X2 X3 g) = cas X1 X2 X3 g := rfl

/-- 【F3S-7】勾配（完全形式）の curl は 0 -/
theorem curl_grad (h : SU2Rel X1 X2 X3) (g : M) :
    curl X1 X2 X3 (gradG X1 X2 X3 g) = ⟨0, 0, 0⟩ := by
  simp only [curl, cross_grad h]
  ext <;> simp [gradG]

/-- P は線形：(P(curl f))_1 = (P P f)_1 − 2(P f)_1 -/
theorem cross_curl_a (f : Tri M) :
    (crossP X1 X2 X3 (curl X1 X2 X3 f)).a
      = (crossP X1 X2 X3 (crossP X1 X2 X3 f)).a - (2 : ℤ) • (crossP X1 X2 X3 f).a := by
  simp only [curl, crossP, map_sub, map_zsmul, smul_sub]
  abel

theorem cross_curl_b (f : Tri M) :
    (crossP X1 X2 X3 (curl X1 X2 X3 f)).b
      = (crossP X1 X2 X3 (crossP X1 X2 X3 f)).b - (2 : ℤ) • (crossP X1 X2 X3 f).b := by
  simp only [curl, crossP, map_sub, map_zsmul, smul_sub]
  abel

theorem cross_curl_c (f : Tri M) :
    (crossP X1 X2 X3 (curl X1 X2 X3 f)).c
      = (crossP X1 X2 X3 (crossP X1 X2 X3 f)).c - (2 : ℤ) • (crossP X1 X2 X3 f).c := by
  simp only [curl, crossP, map_sub, map_zsmul, smul_sub]
  abel

/-- 横波でカシミールが c の三つ組 -/
structure Transverse (c : ℤ) (f : Tri M) : Prop where
  div0 : divD X1 X2 X3 f = 0
  casA : cas X1 X2 X3 f.a = c • f.a
  casB : cas X1 X2 X3 f.b = c • f.b
  casC : cas X1 X2 X3 f.c = c • f.c

/-- 【F3S-8】横波の二次の関係：curl² f + 2 curl f + c f = 0（第1成分） -/
theorem curl_quadratic_a (h : SU2Rel X1 X2 X3) {c : ℤ} {f : Tri M}
    (ht : Transverse (X1 := X1) (X2 := X2) (X3 := X3) c f) :
    (curl X1 X2 X3 (curl X1 X2 X3 f)).a + (2 : ℤ) • (curl X1 X2 X3 f).a + c • f.a = 0 := by
  have key := cross_cross_a h f
  rw [ht.div0, map_zero, ht.casA] at key
  show (crossP X1 X2 X3 (curl X1 X2 X3 f)).a - (2 : ℤ) • (curl X1 X2 X3 f).a
      + (2 : ℤ) • (curl X1 X2 X3 f).a + c • f.a = 0
  rw [cross_curl_a, key]
  abel

/-- 【F3S-9】第2成分 -/
theorem curl_quadratic_b (h : SU2Rel X1 X2 X3) {c : ℤ} {f : Tri M}
    (ht : Transverse (X1 := X1) (X2 := X2) (X3 := X3) c f) :
    (curl X1 X2 X3 (curl X1 X2 X3 f)).b + (2 : ℤ) • (curl X1 X2 X3 f).b + c • f.b = 0 := by
  have key := cross_cross_b h f
  rw [ht.div0, map_zero, ht.casB] at key
  show (crossP X1 X2 X3 (curl X1 X2 X3 f)).b - (2 : ℤ) • (curl X1 X2 X3 f).b
      + (2 : ℤ) • (curl X1 X2 X3 f).b + c • f.b = 0
  rw [cross_curl_b, key]
  abel

/-- 【F3S-10】第3成分 -/
theorem curl_quadratic_c (h : SU2Rel X1 X2 X3) {c : ℤ} {f : Tri M}
    (ht : Transverse (X1 := X1) (X2 := X2) (X3 := X3) c f) :
    (curl X1 X2 X3 (curl X1 X2 X3 f)).c + (2 : ℤ) • (curl X1 X2 X3 f).c + c • f.c = 0 := by
  have key := cross_cross_c h f
  rw [ht.div0, map_zero, ht.casC] at key
  show (crossP X1 X2 X3 (curl X1 X2 X3 f)).c - (2 : ℤ) • (curl X1 X2 X3 f).c
      + (2 : ℤ) • (curl X1 X2 X3 f).c + c • f.c = 0
  rw [cross_curl_c, key]
  abel

/-- 【F3S-11】固有値の方程式：curl f = λf、横波、C = c なら (λ² + 2λ + c)·f_1 = 0 -/
theorem eigen_scalar_a (h : SU2Rel X1 X2 X3) {c lam : ℤ} {f : Tri M}
    (ht : Transverse (X1 := X1) (X2 := X2) (X3 := X3) c f)
    (hea : (curl X1 X2 X3 f).a = lam • f.a) (heb : (curl X1 X2 X3 f).b = lam • f.b)
    (hec : (curl X1 X2 X3 f).c = lam • f.c) :
    (lam * lam + 2 * lam + c) • f.a = 0 := by
  have hq := curl_quadratic_a h ht
  have hcc : curl X1 X2 X3 f = ⟨lam • f.a, lam • f.b, lam • f.c⟩ := by ext <;> assumption
  have hpa : (crossP X1 X2 X3 f).a = lam • f.a + (2 : ℤ) • f.a := by
    rw [← hea]; simp [curl]
  have hcca : (curl X1 X2 X3 (curl X1 X2 X3 f)).a = (lam * lam) • f.a := by
    rw [hcc]
    simp only [curl, crossP, map_zsmul]
    rw [← smul_sub, show X2 f.c - X3 f.b = (crossP X1 X2 X3 f).a from rfl, hpa]
    simp only [smul_add, smul_smul]
    rw [mul_comm lam 2]
    abel
  rw [hcca, hea] at hq
  rw [add_smul, add_smul, mul_smul (2 : ℤ) lam]
  exact hq

end Abstract

/-- 【F3S-12】整数の固有値：λ² + 2λ − k(k+2) = 0 ⇔ λ = k または λ = −(k+2) -/
theorem eigen_values (k lam : ℤ) (hq : lam * lam + 2 * lam + (-(k * (k + 2))) = 0) :
    lam = k ∨ lam = -(k + 2) := by
  have : (lam - k) * (lam + (k + 2)) = 0 := by linear_combination hq
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- 【F3S-13】縮退の決定：d₊ + d₋ = 2(k+1)²、k·d₊ − (k+2)·d₋ = −6(k+1)² なら
    d₊ = k² − 1、d₋ = (k+1)(k+3) -/
theorem multiplicities (k dp dm : ℚ) (hk : 0 ≤ k)
    (h1 : dp + dm = 2 * (k + 1) ^ 2) (h2 : k * dp - (k + 2) * dm = -6 * (k + 1) ^ 2) :
    dp = k ^ 2 - 1 ∧ dm = (k + 1) * (k + 3) := by
  have hne : 2 * k + 2 ≠ 0 := by intro h; linarith
  have e : (2 * k + 2) * (dp - (k ^ 2 - 1)) = 0 := by linear_combination (k + 2) * h1 + h2
  have hdp : dp = k ^ 2 - 1 := by
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h hne
    · linarith
  refine ⟨hdp, ?_⟩
  linear_combination h1 - hdp

/-- 【F3S-14】振動数 n の縮退：ヘリシティ +（k = n）の n² − 1 と
    ヘリシティ −（k = n − 2）の (n − 1)(n + 1) で合計 2(n² − 1) -/
theorem degeneracy_total (n : ℚ) :
    (n ^ 2 - 1) + ((n - 2) + 1) * ((n - 2) + 3) = 2 * (n ^ 2 - 1) := by ring

/-- 【F3S-15】トレースの入力の算術：V_k³ 全体で tr curl = −2·3(k+1)²、勾配の部分で 0 -/
theorem trace_input (k : ℚ) :
    (-2) * (3 * (k + 1) ^ 2) - 0 * (k + 1) ^ 2 = -6 * (k + 1) ^ 2 ∧
    3 * (k + 1) ^ 2 - (k + 1) ^ 2 = 2 * (k + 1) ^ 2 := by
  constructor <;> ring

/-! ### 具体的な模型：ℝ⁴ の多項式の上の左不変な枠 -/

section Concrete

open MvPolynomial

/-- ℝ⁴（の有理数係数）の多項式 -/
abbrev P4 := MvPolynomial (Fin 4) ℚ

/-- x ↦ x·i の成分 (−x₁, x₀, x₃, −x₂) -/
noncomputable def V1 : Fin 4 → P4 := ![-X 1, X 0, X 3, -X 2]
/-- x ↦ x·j の成分 (−x₂, −x₃, x₀, x₁) -/
noncomputable def V2 : Fin 4 → P4 := ![-X 2, -X 3, X 0, X 1]
/-- x ↦ x·k の成分 (−x₃, x₂, −x₁, x₀) -/
noncomputable def V3 : Fin 4 → P4 := ![-X 3, X 2, -X 1, X 0]

/-- 左不変なベクトル場（微分として） -/
noncomputable def D1 : Derivation ℚ P4 P4 := mkDerivation ℚ V1
noncomputable def D2 : Derivation ℚ P4 P4 := mkDerivation ℚ V2
noncomputable def D3 : Derivation ℚ P4 P4 := mkDerivation ℚ V3

/-- 【F3S-16】[X_1, X_2] = 2X_3 -/
theorem comm12 : ⁅D1, D2⁆ = (2 : ℚ) • D3 := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply, Derivation.smul_apply]
  fin_cases i <;> simp [D1, D2, D3, V1, V2, V3, mkDerivation_X, smul_eq_C_mul] <;> simp only [map_ofNat] <;> ring

/-- 【F3S-17】[X_2, X_3] = 2X_1 -/
theorem comm23 : ⁅D2, D3⁆ = (2 : ℚ) • D1 := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply, Derivation.smul_apply]
  fin_cases i <;> simp [D1, D2, D3, V1, V2, V3, mkDerivation_X, smul_eq_C_mul] <;> simp only [map_ofNat] <;> ring

/-- 【F3S-18】[X_3, X_1] = 2X_2 -/
theorem comm31 : ⁅D3, D1⁆ = (2 : ℚ) • D2 := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply, Derivation.smul_apply]
  fin_cases i <;> simp [D1, D2, D3, V1, V2, V3, mkDerivation_X, smul_eq_C_mul] <;> simp only [map_ofNat] <;> ring

/-- 【F3S-19】具体的な模型は抽象的な交換関係 `SU2Rel` をみたす -/
theorem concrete_su2 :
    SU2Rel (D1 : P4 →ₗ[ℚ] P4).toAddMonoidHom (D2 : P4 →ₗ[ℚ] P4).toAddMonoidHom
      (D3 : P4 →ₗ[ℚ] P4).toAddMonoidHom := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have := congrArg (fun D : Derivation ℚ P4 P4 => D v) comm12
    simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe]
    rw [this, two_smul, two_smul]
  · have := congrArg (fun D : Derivation ℚ P4 P4 => D v) comm23
    simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe]
    rw [this, two_smul, two_smul]
  · have := congrArg (fun D : Derivation ℚ P4 P4 => D v) comm31
    simp only [Derivation.commutator_apply, Derivation.smul_apply] at this
    simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe]
    rw [this, two_smul, two_smul]

/-- 半径の二乗 r² = Σ x_i² -/
noncomputable def rsq : P4 := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

/-- 【F3S-20】X_a は球面に接する：X_a(r²) = 0 -/
theorem tangent : D1 rsq = 0 ∧ D2 rsq = 0 ∧ D3 rsq = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [rsq, D1, D2, D3, V1, V2, V3, map_add, Derivation.leibniz_pow, mkDerivation_X,
      nsmul_eq_mul, smul_eq_mul] <;> ring

/-- 【F3S-21】1 次の関数（k = 1）でカシミール Σ X_a² = −3 = −k(k+2) -/
theorem casimir_linear (m : Fin 4) :
    D1 (D1 (X m)) + D2 (D2 (X m)) + D3 (D3 (X m)) = -3 * X m := by
  fin_cases m <;> simp [D1, D2, D3, V1, V2, V3, mkDerivation_X] <;> ring

/-- 【F3S-22】左不変な 1 形式（成分が定数、k = 0）は横波で curl = −2：
    振動数 2、ヘリシティ −（n = k + 2 = 2） -/
theorem left_invariant_forms (c1 c2 c3 : ℚ) :
    let X1 := (D1 : P4 →ₗ[ℚ] P4).toAddMonoidHom
    let X2 := (D2 : P4 →ₗ[ℚ] P4).toAddMonoidHom
    let X3 := (D3 : P4 →ₗ[ℚ] P4).toAddMonoidHom
    let f : Tri P4 := ⟨C c1, C c2, C c3⟩
    divD X1 X2 X3 f = 0 ∧
      curl X1 X2 X3 f = ⟨(-2 : ℤ) • C c1, (-2 : ℤ) • C c2, (-2 : ℤ) • C c3⟩ := by
  intro X1 X2 X3 f
  have hC : ∀ (D : Derivation ℚ P4 P4) (q : ℚ), D (C q) = 0 := by
    intro D q
    rw [← MvPolynomial.algebraMap_eq]
    exact D.map_algebraMap q
  constructor
  · simp [divD, X1, X2, X3, f, hC]
  · ext <;> simp [curl, crossP, X1, X2, X3, f, hC] <;> abel

end Concrete

end CFT.F3Spec
