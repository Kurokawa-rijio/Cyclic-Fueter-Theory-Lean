/-
  QG7b 't Hooft 型の YM 場・第2段 (b) (2026-11-22): 恒等式の二次部と組立て

  命題帳 QG7b-2: 恒等式 F - *F = -η̄·(ΔU/U) の形式化。規約は
  F^a = dA^a - ε^{abc} A^b ∧ A^c (エルミート生成子)、
  A^a_μ = η̄^a_{μν} ∂_ν φ、*F^a_{μν} = (1/2) ε_{μνρσ} F^a_{ρσ}、
  ε_{1234} = +1。sympy で全 48 成分を照合済み。
  抽象形: 勾配 g と対称なヘッセ行列 H について
  F - *F = -η̄·(tr H + |g|²)。第2段 (a) で線形部
  linF - *linF = -η̄·tr H を証明済み。この段では二次部
  quadF - *quadF = -η̄·|g|² を証明し、全体を組み立てる。
  証明の鍵は quadF = -linF(ggᵀ) - η̄·|g|² という表示で、
  積の恒等式 qg7b_product と、η̄ の反対称性から消える対称和
  ∑ η̄_{λκ} g_λ g_κ = 0 を使う。組立ては径方向の勾配・ヘッセ行列の
  形を仮定した上でのもの (多変数の微分計算による裏づけは残る)。
  φ = log u の場合、tr H + |g|² = Δ₄u/u (qg7b_log_radlap4) なので、
  Δ₄u = 0 なら F = *F (自己双対)。
  定理 13 件 (記号の実数版 2 件、対称和 1 件、二次部の表示 1 件、
  双対の補題 3 件、二次部の双対 1 件、二次部 1 件、全体 1 件、
  自己双対の系 1 件、動径版 2 件)。
-/
import CFT.Quantum.QG7bTHooftIdentity
import Mathlib.Tactic

open Finset

namespace CFT.QG7b

/-- 積の恒等式の実数版。 -/
theorem qg7b_product_real (a : Fin 3) (μ ν ρ σ : Fin 4) :
    (∑ b, ∑ c, (qg7bEps3 a b c : ℝ) * (qg7bEtaBar b μ ρ : ℝ) * (qg7bEtaBar c ν σ : ℝ))
      = (if μ = σ then (qg7bEtaBar a ν ρ : ℝ) else 0)
        - (if ν = ρ then (qg7bEtaBar a μ σ : ℝ) else 0)
        + (if μ = ν then (qg7bEtaBar a ρ σ : ℝ) else 0)
        + (if ρ = σ then (qg7bEtaBar a μ ν : ℝ) else 0) := by
  exact_mod_cast qg7b_product a μ ν ρ σ

/-- η̄ の反自己双対性の実数版。 -/
theorem qg7b_etaBar_antiselfdual_real (a : Fin 3) (μ ν : Fin 4) :
    (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ σ : ℝ))
      = -2 * (qg7bEtaBar a μ ν : ℝ) := by
  exact_mod_cast qg7b_etaBar_antiselfdual a μ ν

/-- η̄ の反対称性から、対称な二次形式との縮約は消える。 -/
theorem qg7b_etaBar_sym_sum_zero (g : Fin 4 → ℝ) (a : Fin 3) :
    (∑ lam, ∑ kap, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap) = 0 := by
  have hneg : (∑ lam, ∑ kap, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap)
      = - (∑ lam, ∑ kap, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap) := by
    calc (∑ lam, ∑ kap, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap)
        = ∑ kap, ∑ lam, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap :=
          Finset.sum_comm
      _ = ∑ kap, ∑ lam, -((qg7bEtaBar a kap lam : ℝ) * g kap * g lam) := by
          apply Finset.sum_congr rfl; intro kap _
          apply Finset.sum_congr rfl; intro lam _
          rw [qg7b_etaBar_antisymm_real a lam kap]
          ring
      _ = -∑ kap, ∑ lam, (qg7bEtaBar a kap lam : ℝ) * g kap * g lam := by
          simp only [Finset.sum_neg_distrib]
      _ = -∑ lam, ∑ kap, (qg7bEtaBar a lam kap : ℝ) * g lam * g kap := rfl
  linarith

/-- 二次部分: F^a_{μν} の -ε^{abc} A^b_μ A^c_ν の項 (A^a_μ = η̄^a_{μν} g_ν)。 -/
noncomputable def qg7bQuadF (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  -∑ b, ∑ c, (qg7bEps3 a b c : ℝ)
    * (∑ ρ, (qg7bEtaBar b μ ρ : ℝ) * g ρ)
    * (∑ σ, (qg7bEtaBar c ν σ : ℝ) * g σ)

/-- 二次部の表示: quadF = -linF(ggᵀ) - η̄·|g|²。 -/
theorem qg7b_quad_eq_lin (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bQuadF g a μ ν
      = -qg7bLinF (fun i j => g i * g j) a μ ν
        - (qg7bEtaBar a μ ν : ℝ) * ∑ i, g i * g i := by
  have hswap4 : ∀ F : Fin 3 → Fin 3 → Fin 4 → Fin 4 → ℝ,
      (∑ b, ∑ c, ∑ ρ, ∑ σ, F b c ρ σ) = ∑ ρ, ∑ σ, ∑ b, ∑ c, F b c ρ σ := by
    intro F
    have h3 : ∀ (G : Fin 3 → Fin 4 → Fin 4 → ℝ),
        (∑ c, ∑ ρ, ∑ σ, G c ρ σ) = ∑ ρ, ∑ σ, ∑ c, G c ρ σ := by
      intro G
      have step1 : (∑ c, ∑ ρ, ∑ σ, G c ρ σ) = ∑ ρ, ∑ c, ∑ σ, G c ρ σ :=
        Finset.sum_comm
      have step2 : (∑ ρ, ∑ c, ∑ σ, G c ρ σ) = ∑ ρ, ∑ σ, ∑ c, G c ρ σ := by
        apply Finset.sum_congr rfl; intro ρ _
        exact Finset.sum_comm
      exact step1.trans step2
    have s1 : (∑ b, ∑ c, ∑ ρ, ∑ σ, F b c ρ σ) = ∑ b, ∑ ρ, ∑ σ, ∑ c, F b c ρ σ := by
      apply Finset.sum_congr rfl; intro b _
      exact h3 (fun c ρ σ => F b c ρ σ)
    have s2 : (∑ b, ∑ ρ, ∑ σ, ∑ c, F b c ρ σ) = ∑ ρ, ∑ σ, ∑ b, ∑ c, F b c ρ σ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ρ _
      rw [Finset.sum_comm]
    rw [s1, s2]
  have hAA : ∀ b c : Fin 3, (qg7bEps3 a b c : ℝ) * (∑ ρ, (qg7bEtaBar b μ ρ : ℝ) * g ρ)
        * (∑ σ, (qg7bEtaBar c ν σ : ℝ) * g σ)
        = ∑ ρ, ∑ σ, (qg7bEps3 a b c : ℝ)
            * (((qg7bEtaBar b μ ρ : ℝ) * g ρ) * ((qg7bEtaBar c ν σ : ℝ) * g σ)) := by
    intro b c
    have hAA0 : (∑ ρ, (qg7bEtaBar b μ ρ : ℝ) * g ρ) * (∑ σ, (qg7bEtaBar c ν σ : ℝ) * g σ)
        = ∑ ρ, ∑ σ, ((qg7bEtaBar b μ ρ : ℝ) * g ρ) * ((qg7bEtaBar c ν σ : ℝ) * g σ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ρ _
      rw [Finset.mul_sum]
    rw [show (qg7bEps3 a b c : ℝ) * (∑ ρ, (qg7bEtaBar b μ ρ : ℝ) * g ρ)
          * (∑ σ, (qg7bEtaBar c ν σ : ℝ) * g σ)
        = (qg7bEps3 a b c : ℝ) * ((∑ ρ, (qg7bEtaBar b μ ρ : ℝ) * g ρ)
          * (∑ σ, (qg7bEtaBar c ν σ : ℝ) * g σ)) from mul_assoc _ _ _]
    rw [hAA0, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.mul_sum]
  have hexpand : qg7bQuadF g a μ ν
      = -∑ ρ, ∑ σ, (∑ b, ∑ c, (qg7bEps3 a b c : ℝ) * (qg7bEtaBar b μ ρ : ℝ)
          * (qg7bEtaBar c ν σ : ℝ)) * g ρ * g σ := by
    have step1 : qg7bQuadF g a μ ν
        = -∑ b, ∑ c, ∑ ρ, ∑ σ, (qg7bEps3 a b c : ℝ)
            * (((qg7bEtaBar b μ ρ : ℝ) * g ρ) * ((qg7bEtaBar c ν σ : ℝ) * g σ)) := by
      simp only [qg7bQuadF]
      rw [neg_inj]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      exact hAA b c
    rw [step1, hswap4, neg_inj]
    have hterm : ∀ ρ σ : Fin 4,
        (∑ b, ∑ c, (qg7bEps3 a b c : ℝ)
            * (((qg7bEtaBar b μ ρ : ℝ) * g ρ) * ((qg7bEtaBar c ν σ : ℝ) * g σ)))
          = (∑ b, ∑ c, (qg7bEps3 a b c : ℝ) * (qg7bEtaBar b μ ρ : ℝ)
              * (qg7bEtaBar c ν σ : ℝ)) * g ρ * g σ := by
      intro ρ σ
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      ring
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    exact hterm ρ σ
  rw [hexpand]
  have hprod : ∀ ρ σ : Fin 4,
      (∑ b, ∑ c, (qg7bEps3 a b c : ℝ) * (qg7bEtaBar b μ ρ : ℝ) * (qg7bEtaBar c ν σ : ℝ))
        = (if μ = σ then (qg7bEtaBar a ν ρ : ℝ) else 0)
          - (if ν = ρ then (qg7bEtaBar a μ σ : ℝ) else 0)
          + (if μ = ν then (qg7bEtaBar a ρ σ : ℝ) else 0)
          + (if ρ = σ then (qg7bEtaBar a μ ν : ℝ) else 0) :=
    fun ρ σ => qg7b_product_real a μ ν ρ σ
  simp only [hprod]
  have e1 : (∑ ρ, ∑ σ, (if μ = σ then (qg7bEtaBar a ν ρ : ℝ) else 0) * g ρ * g σ)
      = (∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * g ρ) * g μ := by
    have step : ∀ ρ : Fin 4, (∑ σ, (if μ = σ then (qg7bEtaBar a ν ρ : ℝ) else 0) * g ρ * g σ)
        = (qg7bEtaBar a ν ρ : ℝ) * g ρ * g μ := by
      intro ρ
      have hterm : ∀ σ : Fin 4, (if μ = σ then (qg7bEtaBar a ν ρ : ℝ) else 0) * g ρ * g σ
          = if μ = σ then (qg7bEtaBar a ν ρ : ℝ) * g ρ * g σ else 0 := by
        intro σ; by_cases h : μ = σ <;> simp [h]
      rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl (fun ρ _ => step ρ), Finset.sum_mul]
  have e2 : (∑ ρ, ∑ σ, (if ν = ρ then (qg7bEtaBar a μ σ : ℝ) else 0) * g ρ * g σ)
      = (∑ σ, (qg7bEtaBar a μ σ : ℝ) * g σ) * g ν := by
    rw [Finset.sum_comm]
    have step : ∀ σ : Fin 4, (∑ ρ, (if ν = ρ then (qg7bEtaBar a μ σ : ℝ) else 0) * g ρ * g σ)
        = (qg7bEtaBar a μ σ : ℝ) * g ν * g σ := by
      intro σ
      have hterm : ∀ ρ : Fin 4, (if ν = ρ then (qg7bEtaBar a μ σ : ℝ) else 0) * g ρ * g σ
          = if ν = ρ then (qg7bEtaBar a μ σ : ℝ) * g ρ * g σ else 0 := by
        intro ρ; by_cases h : ν = ρ <;> simp [h]
      rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl (fun σ _ => step σ), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro σ _; ring
  have e3 : (∑ ρ, ∑ σ, (if μ = ν then (qg7bEtaBar a ρ σ : ℝ) else 0) * g ρ * g σ) = 0 := by
    by_cases h : μ = ν
    · simp only [h, eq_self_iff_true, if_true]
      exact qg7b_etaBar_sym_sum_zero g a
    · simp [h]
  have e4 : (∑ ρ, ∑ σ, (if ρ = σ then (qg7bEtaBar a μ ν : ℝ) else 0) * g ρ * g σ)
      = (qg7bEtaBar a μ ν : ℝ) * ∑ i, g i * g i := by
    have step : ∀ ρ : Fin 4, (∑ σ, (if ρ = σ then (qg7bEtaBar a μ ν : ℝ) else 0) * g ρ * g σ)
        = (qg7bEtaBar a μ ν : ℝ) * g ρ * g ρ := by
      intro ρ
      have hterm : ∀ σ : Fin 4, (if ρ = σ then (qg7bEtaBar a μ ν : ℝ) else 0) * g ρ * g σ
          = if ρ = σ then (qg7bEtaBar a μ ν : ℝ) * g ρ * g σ else 0 := by
        intro σ; by_cases h : ρ = σ <;> simp [h]
      rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl (fun ρ _ => step ρ), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ρ _; ring
  simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3, e4]
  have hlin : qg7bLinF (fun i j => g i * g j) a μ ν
      = (∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * g ρ) * g μ
        - (∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * g ρ) * g ν := by
    simp only [qg7bLinF, Finset.sum_sub_distrib]
    have t1 : (∑ lam, (qg7bEtaBar a ν lam : ℝ) * (g μ * g lam))
        = (∑ lam, (qg7bEtaBar a ν lam : ℝ) * g lam) * g μ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro lam _; ring
    have t2 : (∑ lam, (qg7bEtaBar a μ lam : ℝ) * (g ν * g lam))
        = (∑ lam, (qg7bEtaBar a μ lam : ℝ) * g lam) * g ν := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro lam _; ring
    rw [t1, t2]
  rw [hlin]
  ring

/-- η̄ の双対は -η̄ (反自己双対)。 -/
theorem qg7b_dual_etaBar (a : Fin 3) (μ ν : Fin 4) :
    qg7bDual (fun a' μ' ν' => (qg7bEtaBar a' μ' ν' : ℝ)) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) := by
  simp only [qg7bDual]
  rw [qg7b_etaBar_antiselfdual_real a μ ν]
  ring

/-- η̄ に定数を掛けたものの双対。 -/
theorem qg7b_dual_etaBar_mul (S : ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bDual (fun a' μ' ν' => (qg7bEtaBar a' μ' ν' : ℝ) * S) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * S := by
  have step : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ σ : ℝ) * S))
      = (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ σ : ℝ)) * S := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro σ _; ring
  simp only [qg7bDual, step, qg7b_etaBar_antiselfdual_real a μ ν]
  ring

/-- 双対は和について線形。 -/
theorem qg7b_dual_add (X Y : Fin 3 → Fin 4 → Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bDual (fun a' μ' ν' => X a' μ' ν' + Y a' μ' ν') a μ ν
      = qg7bDual X a μ ν + qg7bDual Y a μ ν := by
  simp only [qg7bDual, mul_add, Finset.sum_add_distrib]

/-- 二次部の双対: *quadF = -*(linF(ggᵀ)) + η̄·|g|²。 -/
theorem qg7b_quad_dual (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bDual (qg7bQuadF g) a μ ν
      = -qg7bDual (qg7bLinF (fun i j => g i * g j)) a μ ν
        + (qg7bEtaBar a μ ν : ℝ) * ∑ i, g i * g i := by
  have hpoint : ∀ a' : Fin 3, ∀ μ' ν' : Fin 4, qg7bQuadF g a' μ' ν'
      = -qg7bLinF (fun i j => g i * g j) a' μ' ν'
        - (qg7bEtaBar a' μ' ν' : ℝ) * ∑ i, g i * g i :=
    fun a' μ' ν' => qg7b_quad_eq_lin g a' μ' ν'
  have hsum : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * qg7bQuadF g a ρ σ)
      = -(∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * qg7bLinF (fun i j => g i * g j) a ρ σ)
        - (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ σ : ℝ) * ∑ i, g i * g i)) := by
    have hcong : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * qg7bQuadF g a ρ σ)
        = ∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (-qg7bLinF (fun i j => g i * g j) a ρ σ
            - (qg7bEtaBar a ρ σ : ℝ) * ∑ i, g i * g i) := by
      apply Finset.sum_congr rfl; intro ρ _
      apply Finset.sum_congr rfl; intro σ _
      rw [hpoint a ρ σ]
    rw [hcong]
    simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hS : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ σ : ℝ) * ∑ i, g i * g i))
      = -2 * (qg7bEtaBar a μ ν : ℝ) * ∑ i, g i * g i := by
    have step : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ σ : ℝ) * ∑ i, g i * g i))
        = (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ σ : ℝ)) * ∑ i, g i * g i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ρ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _; ring
    rw [step, qg7b_etaBar_antiselfdual_real a μ ν]
  simp only [qg7bDual]
  rw [hsum, hS]
  ring

/-- 恒等式の二次部: quadF - *quadF = -η̄·|g|²。 -/
theorem qg7b_quad_part (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bQuadF g a μ ν - qg7bDual (qg7bQuadF g) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * ∑ i, g i * g i := by
  rw [qg7b_quad_eq_lin, qg7b_quad_dual]
  have hlin := qg7b_lin_part (fun i j => g i * g j) (fun i j => mul_comm _ _) a μ ν
  have htr : (∑ i, (fun i j => g i * g j) i i) = ∑ i, g i * g i := rfl
  rw [htr] at hlin
  linarith

/-- 曲率の全体 (線形部 + 二次部)。 -/
noncomputable def qg7bFullF (H : Fin 4 → Fin 4 → ℝ) (g : Fin 4 → ℝ)
    (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  qg7bLinF H a μ ν + qg7bQuadF g a μ ν

/-- 恒等式の全体: F - *F = -η̄·(tr H + |g|²)。 -/
theorem qg7b_full_part (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i)
    (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF H g a μ ν - qg7bDual (qg7bFullF H g) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * (∑ i, H i i + ∑ i, g i * g i) := by
  have hadd : qg7bDual (qg7bFullF H g) a μ ν
      = qg7bDual (qg7bLinF H) a μ ν + qg7bDual (qg7bQuadF g) a μ ν := by
    have h := qg7b_dual_add (qg7bLinF H) (qg7bQuadF g) a μ ν
    simpa only [qg7bFullF] using h
  rw [hadd]
  have h1 := qg7b_lin_part H hH a μ ν
  have h2 := qg7b_quad_part g a μ ν
  simp only [qg7bFullF]
  linarith

/-- tr H + |g|² = 0 なら F = *F (自己双対)。 -/
theorem qg7b_selfdual_of_trace_zero (H : Fin 4 → Fin 4 → ℝ)
    (hH : ∀ i j, H i j = H j i) (g : Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4)
    (hzero : ∑ i, H i i + ∑ i, g i * g i = 0) :
    qg7bFullF H g a μ ν = qg7bDual (qg7bFullF H g) a μ ν := by
  have h := qg7b_full_part H hH g a μ ν
  rw [hzero] at h
  simp only [mul_zero, neg_zero] at h
  exact sub_eq_zero.mp h

/-- 動径版の組立て: F - *F = -η̄·(Δ₄u/u) (φ = log u の場合)。 -/
theorem qg7b_full_radial {u u' u'' r : ℝ} (hu : u ≠ 0) (hr : r ≠ 0)
    (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i) (g : Fin 4 → ℝ)
    (hTr : ∑ i, H i i = qg7bRadLap4 ((u'' * u - u' ^ 2) / u ^ 2) (u' / u) r)
    (hg : ∑ i, g i * g i = (u' / u) ^ 2)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF H g a μ ν - qg7bDual (qg7bFullF H g) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * (qg7bRadLap4 u'' u' r / u) := by
  rw [qg7b_full_part H hH g a μ ν, hTr, hg, qg7b_log_radlap4 hu hr]

/-- 動径版: Δ₄u = 0 なら F = *F (自己双対)。径方向の勾配・ヘッセ行列の
    形を仮定した上での組立て。 -/
theorem qg7b_selfdual_radial {u u' u'' r : ℝ} (hu : u ≠ 0) (hr : r ≠ 0)
    (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i) (g : Fin 4 → ℝ)
    (hTr : ∑ i, H i i = qg7bRadLap4 ((u'' * u - u' ^ 2) / u ^ 2) (u' / u) r)
    (hg : ∑ i, g i * g i = (u' / u) ^ 2)
    (hLap : qg7bRadLap4 u'' u' r = 0)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF H g a μ ν = qg7bDual (qg7bFullF H g) a μ ν := by
  apply qg7b_selfdual_of_trace_zero H hH g a μ ν
  rw [hTr, hg]
  have hlog := qg7b_log_radlap4 (u := u) (u' := u') (u'' := u'') (r := r) hu hr
  rw [hlog, hLap]
  simp

end CFT.QG7b
