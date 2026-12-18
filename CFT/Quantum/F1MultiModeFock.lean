/-
  F1 第2段（計画の段3）：多モードの Fock 空間と正準交換関係

  F1 第1段（`F1ScalarQuantization`）は 1 モードの振動子代数（a = d/dX、a† = X 倍）まで。
  この段では、モードの集合 σ（有限でも無限でもよい。S³ のスカラー場なら
  σ = 殻とその縮退の添字）について、多変数多項式 MvPolynomial σ R を
  代数的な Fock 空間として使う。

  * 状態：多項式。単項式 X^s = ∏ X_i^{s_i}（s : σ →₀ ℕ は占有数）が
    占有数の基底 |s⟩ にあたる。s は有限個のモードでしか 0 でないので、
    σ が無限（場の全モード）でも状態は自動的に「有限個の粒子」になる。
  * 消滅 a_i = ∂/∂X_i（`pderiv i`）、生成 a_i† = X_i 倍。
  * 正準交換関係（モード間を含む）：
        [a_i, a_j†] = δ_ij、[a_i, a_j] = 0、[a_i†, a_j†] = 0
    （`ccr_self`、`ccr_ne`、`ann_comm`、`cre_comm`）
  * 数演算子 N_i = a_i† a_i は X^s の上で固有値 s_i（`numOp_monomial`）。
  * ハミルトニアン H = Σ_i ω_i (N_i + ½)（有限個のモード）は X^s の上で
    固有値 Σ_i ω_i (s_i + ½)（`hamOp_monomial`）。真空 s = 0 で Σ ω_i/2。
  * 無限個のモード：零点を除いた（正規順序の）エネルギー Σ_i ω_i s_i は、
    s が 0 でないモードを含む任意の有限集合で計算しても同じ値になる
    （`normal_energy_indep`）。零点 Σ ω_i/2 だけが発散し、それを ζ で
    繰り込むのが F4・`ZetaSpectralValues` の内容である。
  * Bargmann–Fock の内積 ⟨X^s, X^t⟩ = δ_st ∏_j s_j! のもとで a_i† が a_i の
    随伴になることの核：a_i X^{t+e_i} = (t_i + 1) X^t と
    重みの関係 w(t + e_i) = (t_i + 1)·w(t)（`weight_succ`、`adjoint_matrix_element`）。
-/
import Mathlib

namespace CFT.F1Multi

open MvPolynomial

section General

variable {σ : Type*} {R : Type*} [CommRing R]

/-- 消滅演算子 a_i = ∂/∂X_i -/
noncomputable def ann (i : σ) (p : MvPolynomial σ R) : MvPolynomial σ R := pderiv i p

/-- 生成演算子 a_j† = X_j 倍 -/
noncomputable def cre (j : σ) (p : MvPolynomial σ R) : MvPolynomial σ R := X j * p

/-- 数演算子 N_i = a_i† a_i -/
noncomputable def numOp (i : σ) (p : MvPolynomial σ R) : MvPolynomial σ R := cre i (ann i p)

/-- 【F1M-1】交換子の一般形：[a_i, a_j†] p = (∂X_j/∂X_i)·p（積の法則から） -/
theorem ccr_general (i j : σ) (p : MvPolynomial σ R) :
    ann i (cre j p) - cre j (ann i p) = pderiv i (X j) * p := by
  simp only [ann, cre, Derivation.leibniz, smul_eq_mul]
  ring

/-- 【F1M-2】[a_i, a_i†] = 1 -/
theorem ccr_self (i : σ) (p : MvPolynomial σ R) :
    ann i (cre i p) - cre i (ann i p) = p := by
  rw [ccr_general, pderiv_X_self, one_mul]

/-- 【F1M-3】i ≠ j なら [a_i, a_j†] = 0 -/
theorem ccr_ne {i j : σ} (h : i ≠ j) (p : MvPolynomial σ R) :
    ann i (cre j p) - cre j (ann i p) = 0 := by
  rw [ccr_general, pderiv_X_of_ne (Ne.symm h), zero_mul]

/-- 【F1M-4】[a_i†, a_j†] = 0 -/
theorem cre_comm (i j : σ) (p : MvPolynomial σ R) :
    cre i (cre j p) = cre j (cre i p) := by
  simp only [cre]; ring

/-- ∂_i ∂_j X_n = 0（∂_j X_n は定数 0 か 1） -/
theorem pderiv_pderiv_X (i j n : σ) :
    pderiv i (pderiv j (X n : MvPolynomial σ R)) = 0 := by
  by_cases h : n = j
  · subst h; rw [pderiv_X_self, Derivation.map_one_eq_zero]
  · rw [pderiv_X_of_ne h, map_zero]

/-- 【F1M-5】[a_i, a_j] = 0：偏微分は交換する（多項式についての帰納法） -/
theorem ann_comm (i j : σ) (p : MvPolynomial σ R) :
    ann i (ann j p) = ann j (ann i p) := by
  have h : ⁅(pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
    (pderiv j : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro n
    rw [Derivation.commutator_apply]
    simp [pderiv_pderiv_X]
  have h2 := congrArg (fun D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) => D p) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h2
  simp only [ann]
  exact sub_eq_zero.mp h2

/-- 【F1M-6】数演算子は X^s（占有数 s）の上で固有値 s_i をもつ：N_i X^s = s_i X^s -/
theorem numOp_monomial (i : σ) (s : σ →₀ ℕ) :
    numOp i (monomial s (1 : R)) = monomial s ((s i : ℕ) : R) := by
  classical
  simp only [numOp, cre, ann]
  rw [pderiv_monomial, X, monomial_mul, one_mul, one_mul]
  by_cases h : s i = 0
  · simp [h]
  · have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]; omega
    rw [add_tsub_cancel_of_le hle]

/-- 【F1M-7】消滅演算子は占有数を 1 下げる：a_i X^s = s_i X^{s − e_i} -/
theorem ann_monomial (i : σ) (s : σ →₀ ℕ) :
    ann i (monomial s (1 : R)) = monomial (s - Finsupp.single i 1) ((s i : ℕ) : R) := by
  simp only [ann]
  rw [pderiv_monomial, one_mul]

/-- 【F1M-8】生成演算子は占有数を 1 上げる：a_i† X^s = X^{s + e_i} -/
theorem cre_monomial (i : σ) (s : σ →₀ ℕ) :
    cre i (monomial s (1 : R)) = monomial (Finsupp.single i 1 + s) (1 : R) := by
  simp only [cre]
  rw [X, monomial_mul, one_mul]

/-- 【F1M-9】真空 1 = X^0 は全ての消滅演算子で消える：a_i 1 = 0 -/
theorem ann_vacuum (i : σ) : ann i (1 : MvPolynomial σ R) = 0 := by
  simp only [ann, Derivation.map_one_eq_zero]

end General

section Hamiltonian

variable {σ : Type*} [Fintype σ]

/-- 有限個のモードのハミルトニアン H = Σ_i ω_i (N_i + ½) -/
noncomputable def hamOp (ω : σ → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i, ω i • (numOp i p + (1 / 2 : ℝ) • p)

/-- 【F1M-10】H X^s = (Σ_i ω_i (s_i + ½)) X^s -/
theorem hamOp_monomial (ω : σ → ℝ) (s : σ →₀ ℕ) :
    hamOp ω (monomial s (1 : ℝ)) = (∑ i, ω i * ((s i : ℝ) + 1 / 2)) • monomial s (1 : ℝ) := by
  unfold hamOp
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hA : monomial s ((s i : ℕ) : ℝ) = ((s i : ℕ) : ℝ) • monomial s (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [numOp_monomial, hA, mul_smul, add_smul]

/-- 【F1M-11】真空のエネルギー：s = 0 で Σ_i ω_i/2 -/
theorem hamOp_vacuum (ω : σ → ℝ) :
    hamOp ω (monomial 0 (1 : ℝ)) = (∑ i, ω i / 2) • monomial 0 (1 : ℝ) := by
  rw [hamOp_monomial]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.zero_apply, Nat.cast_zero, zero_add]
  ring

/-- 【F1M-12】S³ の共形スカラー：殻 n の振動数 ω = n。占有 s の状態のエネルギーは
    Σ_i n_i (s_i + ½)（モード i の殻を n_i として） -/
theorem hamOp_shells (shell : σ → ℕ) (s : σ →₀ ℕ) :
    hamOp (fun i => (shell i : ℝ)) (monomial s (1 : ℝ))
      = (∑ i, (shell i : ℝ) * ((s i : ℝ) + 1 / 2)) • monomial s (1 : ℝ) :=
  hamOp_monomial _ s

end Hamiltonian

section InfiniteModes

variable {σ : Type*} [DecidableEq σ]

/-- 【F1M-13】無限個のモード：正規順序のエネルギー Σ_i ω_i s_i は、s の台を含む
    任意の有限集合 T で計算しても同じ（台の外では s_i = 0）。
    （解説：これにより正規順序の H を全モードの Fock 空間の上で定義できる。定義そのものはこの定理の外） -/
theorem normal_energy_indep (ω : σ → ℝ) (s : σ →₀ ℕ) (T : Finset σ) (hT : s.support ⊆ T) :
    ∑ i ∈ T, ω i * (s i : ℝ) = ∑ i ∈ s.support, ω i * (s i : ℝ) := by
  symm
  refine Finset.sum_subset hT (fun i _ hi => ?_)
  rw [Finsupp.not_mem_support_iff.mp hi]
  simp

/-- 【F1M-14】零点を含めた和は台の外のモードからも ω_i/2 ずつ寄与し、
    T を広げるほど増える：Σ_{T} ω_i(s_i + ½) = Σ_{supp} ω_i s_i + Σ_{T} ω_i/2 -/
theorem energy_split (ω : σ → ℝ) (s : σ →₀ ℕ) (T : Finset σ) (hT : s.support ⊆ T) :
    ∑ i ∈ T, ω i * ((s i : ℝ) + 1 / 2)
      = ∑ i ∈ s.support, ω i * (s i : ℝ) + ∑ i ∈ T, ω i / 2 := by
  rw [← normal_energy_indep ω s T hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end InfiniteModes

section FockInnerProduct

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Bargmann–Fock の重み w(s) = ∏_j s_j!（⟨X^s, X^s⟩ の値） -/
def weight (s : σ →₀ ℕ) : ℕ := ∏ j, (s j).factorial

/-- 【F1M-15】w(t + e_i) = (t_i + 1)·w(t) -/
theorem weight_succ (t : σ →₀ ℕ) (i : σ) :
    weight (t + Finsupp.single i 1) = (t i + 1) * weight t := by
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (t j).factorial) (Finset.mem_univ i)]
  have h1 : ∀ j ∈ Finset.univ.erase i,
      ((t + Finsupp.single i (1 : ℕ)) j).factorial = (t j).factorial := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Finsupp.add_apply, Finsupp.single_apply, hji.symm]
  rw [Finset.prod_congr rfl h1]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

/-- 【F1M-16】随伴性の行列要素：⟨a_i X^{t+e_i}, X^t⟩ = ⟨X^{t+e_i}, a_i† X^t⟩。
    左は a_i X^{t+e_i} = (t_i + 1) X^t より (t_i + 1)·w(t)、右は w(t + e_i) -/
theorem adjoint_matrix_element (t : σ →₀ ℕ) (i : σ) :
    (t + Finsupp.single i (1 : ℕ)) i * weight t = weight (t + Finsupp.single i (1 : ℕ)) := by
  rw [weight_succ]
  simp

end FockInnerProduct

end CFT.F1Multi
