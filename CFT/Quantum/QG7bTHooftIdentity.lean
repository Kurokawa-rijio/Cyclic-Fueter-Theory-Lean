/-
  QG7b 't Hooft 型の YM 場・第2段 (a) (2026-11-22): 恒等式の線形部

  命題帳 QG7b-2: 恒等式 F - *F = -η̄·(ΔU/U) の形式化。規約は
  F^a = dA^a - ε^{abc} A^b ∧ A^c (エルミート生成子)、
  A^a_μ = η̄^a_{μν} ∂_ν φ、*F^a_{μν} = (1/2) ε_{μνρσ} F^a_{ρσ}、
  ε_{1234} = +1。sympy で全 48 成分を照合済み。
  抽象形: 勾配 g と対称なヘッセ行列 H について
  F - *F = -η̄·(tr H + |g|²)。この段では線形部
  linF - *linF = -η̄·tr H を証明する。二次部と組立ては QG7b-2b へ。
  記号の恒等式はすべて有限の ℤ の等式なので `decide` で証明する。
  直接の成分展開は双対の 16×144 項で heartbeat を超えるため使わない。
  さらに φ = log u の 1 次元 log 恒等式 (φ'' + (φ')² = u''/u) と
  動径ラプラシアン版 (Δ₄φ + (φ')² = Δ₄u/u) を付ける。
  定理 14 件 (記号補題 6 件、実数版 4 件、線形部 1 件、log 恒等式 3 件)。
-/
import CFT.Quantum.QG7bHarmonicProfiles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open Finset

namespace CFT.QG7b

/-- 反自己双対 't Hooft 記号 η̄^a_{μν} (a : Fin 3, μ ν : Fin 4), ℤ 値。
    空間部分は ε_{aij}、η̄^a_{i4} = -δ_{ai}、η̄^a_{4i} = +δ_{ai}。 -/
def qg7bEtaBar : Fin 3 → Fin 4 → Fin 4 → ℤ := ![![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, -1, 0], ![0, 0, 0, -1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]]

/-- 3次元 Levi-Civita 記号 ε_{abc}, ℤ 値。 -/
def qg7bEps3 : Fin 3 → Fin 3 → Fin 3 → ℤ := ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- 4次元 Levi-Civita 記号 ε_{μνρσ}, ℤ 値 (ε_{1234} = +1)。 -/
def qg7bEps4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0]], ![![0, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]]

/-- η̄ は μν について反対称。 -/
theorem qg7b_etaBar_antisymm : ∀ a : Fin 3, ∀ μ ν : Fin 4,
    qg7bEtaBar a μ ν = -qg7bEtaBar a ν μ := by decide

/-- η̄ は反自己双対: ∑_{ρσ} ε_{μνρσ} η̄^a_{ρσ} = -2 η̄^a_{μν}。 -/
theorem qg7b_etaBar_antiselfdual : ∀ a : Fin 3, ∀ μ ν : Fin 4,
    (∑ ρ, ∑ σ, qg7bEps4 μ ν ρ σ * qg7bEtaBar a ρ σ)
      = -2 * qg7bEtaBar a μ ν := by decide

/-- 収縮恒等式: ∑_ρ ε_{μνρσ} η̄^a_{ρλ}
    = -(δ_{μλ}η̄^a_{νσ} + δ_{σλ}η̄^a_{μν} - δ_{νλ}η̄^a_{μσ})。 -/
theorem qg7b_contract : ∀ a : Fin 3, ∀ μ ν σ lam : Fin 4,
    (∑ ρ, qg7bEps4 μ ν ρ σ * qg7bEtaBar a ρ lam)
      = -((if μ = lam then qg7bEtaBar a ν σ else 0)
        + (if σ = lam then qg7bEtaBar a μ ν else 0)
        - (if ν = lam then qg7bEtaBar a μ σ else 0)) := by decide

/-- 積の恒等式: ∑_{b,c} ε^{abc} η̄^b_{μρ} η̄^c_{νσ}
    = δ_{μσ}η̄^a_{νρ} - δ_{νρ}η̄^a_{μσ} + δ_{μν}η̄^a_{ρσ} + δ_{ρσ}η̄^a_{μν}。
    (二次部 QG7b-2b で使う。) -/
theorem qg7b_product : ∀ a : Fin 3, ∀ μ ν ρ σ : Fin 4,
    (∑ b, ∑ c, qg7bEps3 a b c * qg7bEtaBar b μ ρ * qg7bEtaBar c ν σ)
      = (if μ = σ then qg7bEtaBar a ν ρ else 0)
        - (if ν = ρ then qg7bEtaBar a μ σ else 0)
        + (if μ = ν then qg7bEtaBar a ρ σ else 0)
        + (if ρ = σ then qg7bEtaBar a μ ν else 0) := by decide

/-- ε₄ は最後の二つの添字について反対称。 -/
theorem qg7b_eps4_antisymm : ∀ μ ν ρ σ : Fin 4,
    qg7bEps4 μ ν ρ σ = -qg7bEps4 μ ν σ ρ := by decide

/-- 収縮恒等式の第2形: ∑_σ ε_{{μνρσ}} η̄^a_{{σλ}}
    = δ_{{μλ}}η̄^a_{{νρ}} + δ_{{ρλ}}η̄^a_{{μν}} - δ_{{νλ}}η̄^a_{{μρ}}。
    (qg7b_contract に ε₄ の反対称性を適用したもの。) -/
theorem qg7b_contract2 : ∀ a : Fin 3, ∀ μ ν ρ lam : Fin 4,
    (∑ σ, qg7bEps4 μ ν ρ σ * qg7bEtaBar a σ lam)
      = (if μ = lam then qg7bEtaBar a ν ρ else 0)
        + (if ρ = lam then qg7bEtaBar a μ ν else 0)
        - (if ν = lam then qg7bEtaBar a μ ρ else 0) := by decide

/-- 収縮恒等式の実数版。 -/
theorem qg7b_contract_real (a : Fin 3) (μ ν σ lam : Fin 4) :
    (∑ ρ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ lam : ℝ))
      = -((if μ = lam then (qg7bEtaBar a ν σ : ℝ) else 0)
        + (if σ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)
        - (if ν = lam then (qg7bEtaBar a μ σ : ℝ) else 0)) := by
  exact_mod_cast qg7b_contract a μ ν σ lam

/-- 収縮恒等式の第2形の実数版。 -/
theorem qg7b_contract2_real (a : Fin 3) (μ ν ρ lam : Fin 4) :
    (∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a σ lam : ℝ))
      = (if μ = lam then (qg7bEtaBar a ν ρ : ℝ) else 0)
        + (if ρ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)
        - (if ν = lam then (qg7bEtaBar a μ ρ : ℝ) else 0) := by
  exact_mod_cast qg7b_contract2 a μ ν ρ lam

/-- ε₄ の反対称性の実数版。 -/
theorem qg7b_eps4_antisymm_real (μ ν ρ σ : Fin 4) :
    (qg7bEps4 μ ν ρ σ : ℝ) = -(qg7bEps4 μ ν σ ρ : ℝ) := by
  exact_mod_cast qg7b_eps4_antisymm μ ν ρ σ

/-- η̄ の反対称性の実数版。 -/
theorem qg7b_etaBar_antisymm_real (a : Fin 3) (μ ν : Fin 4) :
    (qg7bEtaBar a μ ν : ℝ) = -(qg7bEtaBar a ν μ : ℝ) := by
  exact_mod_cast qg7b_etaBar_antisymm a μ ν

/-- 線形部分: ∂_μ A^a_ν - ∂_ν A^a_μ (H は対称なヘッセ行列)。 -/
noncomputable def qg7bLinF (H : Fin 4 → Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  ∑ lam, ((qg7bEtaBar a ν lam : ℝ) * H μ lam - (qg7bEtaBar a μ lam : ℝ) * H ν lam)

/-- 双対 (1/2) ε_{μνρσ} X^a_{ρσ}。 -/
noncomputable def qg7bDual (X : Fin 3 → Fin 4 → Fin 4 → ℝ) (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  (1 / 2) * ∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * X a ρ σ

/-- 恒等式の線形部: linF - *linF = -η̄·tr H。 -/
theorem qg7b_lin_part (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bLinF H a μ ν - qg7bDual (qg7bLinF H) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * ∑ i, H i i := by
  -- 双対を三重和に書き直す
  have hswap : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∑ ρ, ∑ σ, ∑ lam, F ρ σ lam) = ∑ lam, ∑ ρ, ∑ σ, F ρ σ lam := by
    intro F
    exact (Finset.sum_congr rfl (fun ρ _ => Finset.sum_comm)).trans Finset.sum_comm
  have hD : qg7bDual (qg7bLinF H) a μ ν
      = (1 / 2 : ℝ) * ∑ lam, ∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ)
          * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam - (qg7bEtaBar a ρ lam : ℝ) * H σ lam) := by
    simp only [qg7bDual, qg7bLinF, Finset.mul_sum, mul_sub]
    rw [hswap]
  -- 各 λ での内側の恒等式
  have hlam : ∀ lam : Fin 4,
      (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ)
        * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam - (qg7bEtaBar a ρ lam : ℝ) * H σ lam))
      = 2 * ((if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
        + (qg7bEtaBar a μ ν : ℝ) * H lam lam
        - (if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0)) := by
    intro lam
    have hA : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam))
        = (if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
          + (qg7bEtaBar a μ ν : ℝ) * H lam lam
          - (if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0) := by
      have step1 : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam))
          = ∑ ρ, (∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a σ lam : ℝ)) * H ρ lam := by
        simp only [← mul_assoc, Finset.sum_mul]
      have step2 : (∑ ρ, (∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a σ lam : ℝ)) * H ρ lam)
          = ∑ ρ, ((if μ = lam then (qg7bEtaBar a ν ρ : ℝ) else 0)
              + (if ρ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)
              - (if ν = lam then (qg7bEtaBar a μ ρ : ℝ) else 0)) * H ρ lam := by
        apply Finset.sum_congr rfl; intro ρ _
        rw [qg7b_contract2_real a μ ν ρ lam]
      rw [step1, step2]
      have e1 : (∑ ρ, ((if μ = lam then (qg7bEtaBar a ν ρ : ℝ) else 0)) * H ρ lam)
          = if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0 := by
        by_cases h : μ = lam <;> simp [h]
      have e2 : (∑ ρ, ((if ρ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)) * H ρ lam)
          = (qg7bEtaBar a μ ν : ℝ) * H lam lam := by
        have hterm : ∀ ρ : Fin 4, ((if ρ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)) * H ρ lam
            = if ρ = lam then (qg7bEtaBar a μ ν : ℝ) * H ρ lam else 0 := by
          intro ρ; by_cases h : ρ = lam <;> simp [h]
        rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), Finset.sum_ite_eq']
        simp
      have e3 : (∑ ρ, ((if ν = lam then (qg7bEtaBar a μ ρ : ℝ) else 0)) * H ρ lam)
          = if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0 := by
        by_cases h : ν = lam <;> simp [h]
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [e1, e2, e3]
    have hB : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ lam : ℝ) * H σ lam))
        = -((if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
          + (qg7bEtaBar a μ ν : ℝ) * H lam lam
          - (if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0)) := by
      have step1 : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ lam : ℝ) * H σ lam))
          = ∑ σ, (∑ ρ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ lam : ℝ)) * H σ lam := by
        rw [Finset.sum_comm]
        simp only [← mul_assoc, Finset.sum_mul]
      have step2 : (∑ σ, (∑ ρ, (qg7bEps4 μ ν ρ σ : ℝ) * (qg7bEtaBar a ρ lam : ℝ)) * H σ lam)
          = ∑ σ, (-((if μ = lam then (qg7bEtaBar a ν σ : ℝ) else 0)
              + (if σ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)
              - (if ν = lam then (qg7bEtaBar a μ σ : ℝ) else 0))) * H σ lam := by
        apply Finset.sum_congr rfl; intro σ _
        rw [qg7b_contract_real a μ ν σ lam]
      rw [step1, step2]
      have e1 : (∑ σ, ((if μ = lam then (qg7bEtaBar a ν σ : ℝ) else 0)) * H σ lam)
          = if μ = lam then ∑ σ, (qg7bEtaBar a ν σ : ℝ) * H σ lam else 0 := by
        by_cases h : μ = lam <;> simp [h]
      have e2 : (∑ σ, ((if σ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)) * H σ lam)
          = (qg7bEtaBar a μ ν : ℝ) * H lam lam := by
        have hterm : ∀ σ : Fin 4, ((if σ = lam then (qg7bEtaBar a μ ν : ℝ) else 0)) * H σ lam
            = if σ = lam then (qg7bEtaBar a μ ν : ℝ) * H σ lam else 0 := by
          intro σ; by_cases h : σ = lam <;> simp [h]
        rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_ite_eq']
        simp
      have e3 : (∑ σ, ((if ν = lam then (qg7bEtaBar a μ σ : ℝ) else 0)) * H σ lam)
          = if ν = lam then ∑ σ, (qg7bEtaBar a μ σ : ℝ) * H σ lam else 0 := by
        by_cases h : ν = lam <;> simp [h]
      simp only [neg_mul, add_mul, sub_mul, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [e1, e2, e3]
    have hsplit : (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ)
          * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam - (qg7bEtaBar a ρ lam : ℝ) * H σ lam))
        = (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a σ lam : ℝ) * H ρ lam))
          - (∑ ρ, ∑ σ, (qg7bEps4 μ ν ρ σ : ℝ) * ((qg7bEtaBar a ρ lam : ℝ) * H σ lam)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hA, hB]
    ring
  -- 組立て: 双対に hlam を入れて λ について和を取る
  rw [hD, Finset.sum_congr rfl (fun lam _ => hlam lam)]
  have hhalf : (1 / 2 : ℝ) * ∑ lam, (2 : ℝ) * ((if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
        + (qg7bEtaBar a μ ν : ℝ) * H lam lam
        - (if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0))
      = ∑ lam, ((if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
        + (qg7bEtaBar a μ ν : ℝ) * H lam lam
        - (if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro lam _; ring
  rw [hhalf, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have s1 : (∑ lam, if μ = lam then ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ lam else 0)
      = ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ μ := by
    rw [Finset.sum_ite_eq]; simp
  have s2 : (∑ lam, (qg7bEtaBar a μ ν : ℝ) * H lam lam)
      = (qg7bEtaBar a μ ν : ℝ) * ∑ i, H i i := by
    rw [← Finset.mul_sum]
  have s3 : (∑ lam, if ν = lam then ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ lam else 0)
      = ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ ν := by
    rw [Finset.sum_ite_eq]; simp
  rw [s1, s2, s3]
  have hsym1 : (∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H ρ μ)
      = ∑ ρ, (qg7bEtaBar a ν ρ : ℝ) * H μ ρ := by
    apply Finset.sum_congr rfl; intro ρ _; rw [hH ρ μ]
  have hsym2 : (∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ρ ν)
      = ∑ ρ, (qg7bEtaBar a μ ρ : ℝ) * H ν ρ := by
    apply Finset.sum_congr rfl; intro ρ _; rw [hH ρ ν]
  rw [hsym1, hsym2]
  simp only [qg7bLinF, Finset.sum_sub_distrib]
  ring

/-- φ = log u の一階微分は u'/u (u ≠ 0)。 -/
theorem qg7b_log_deriv {u : ℝ → ℝ} {r u' : ℝ} (h : HasDerivAt u u' r) (hu : u r ≠ 0) :
    HasDerivAt (fun x => Real.log (u x)) (u' / u r) r :=
  h.log hu

/-- log の恒等式: φ = log u なら φ'' + (φ')² = u''/u (値の形)。 -/
theorem qg7b_log_radlap {u u' u'' : ℝ} (hu : u ≠ 0) :
    (u'' * u - u' ^ 2) / u ^ 2 + (u' / u) ^ 2 = u'' / u := by
  field_simp
  ring

/-- log の動径ラプラシアン恒等式: Δ₄(log u) + ((log u)')² = Δ₄u/u (値の形)。
    QG7b-1 の qg7bRadLap4 (Δ₄f = f'' + (3/r)f') を使う。 -/
theorem qg7b_log_radlap4 {u u' u'' r : ℝ} (hu : u ≠ 0) (hr : r ≠ 0) :
    qg7bRadLap4 ((u'' * u - u' ^ 2) / u ^ 2) (u' / u) r + (u' / u) ^ 2
      = qg7bRadLap4 u'' u' r / u := by
  simp only [qg7bRadLap4]
  field_simp
  ring

end CFT.QG7b
