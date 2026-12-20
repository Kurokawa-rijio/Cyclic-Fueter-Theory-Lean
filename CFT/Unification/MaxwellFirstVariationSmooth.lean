/-
  電磁気学の第一変分を、可換環の上と ℝ⁵ 上の C^∞ 関数の上で述べる。

  体の上の抽象版（`CFT.Classical.first_variation`）で体が要るのは係数 1/4 だけである。
  ここでは係数を可換環の元 k として置き、Lagrangian の係数を −k、
  Euler–Lagrange 式の係数を 4k と書くことで、第一変分の恒等式が k についての
  多項式の恒等式になる。k = 1/4（4k = 1）のときに通常の形に戻る。
  実関数版では変分を、場がパラメータと時空の両方に依存する
  A_ν(t, x)（ℝ⁵ 上の C^∞ 関数）のパラメータ方向の偏微分 ∂_t として実現する。
-/
import CFT.Foundations.SmoothFunctionRationalAlgebra
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

namespace CFT.MaxwellCommRing

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S) (A J : Fin 4 → S)

/-- η = diag(−1, 1, 1, 1) の対角成分 -/
def etaC (μ : Fin 4) : S := if μ = 0 then -1 else 1

/-- 場の強さ F_{μν} = ∂_μA_ν − ∂_νA_μ -/
def FC (μ ν : Fin 4) : S := D μ (A ν) - D ν (A μ)

/-- 上付きの場の強さ F^{μν} = η^μη^νF_{μν} -/
def FuC (μ ν : Fin 4) : S := etaC μ * etaC ν * FC D A μ ν

/-- Lagrangian 密度 L = −k F_{μν}F^{μν} + J^νA_ν（k = 1/4 で通常の形） -/
def LagC (k : S) : S :=
  -k * ∑ μ, ∑ ν, FuC D A μ ν * FC D A μ ν + ∑ ν, J ν * A ν

/-- Euler–Lagrange 式の左辺 4k ∂_μF^{μν} + J^ν（k = 1/4 で通常の形） -/
def ELC (k : S) (ν : Fin 4) : S :=
  (4 * k) * ∑ μ, D μ (FuC D A μ ν) + J ν

theorem etaC_const (d : Derivation ℤ S S) (μ : Fin 4) : d (etaC μ : S) = 0 := by
  unfold etaC
  split_ifs
  · rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  · exact Derivation.map_one_eq_zero _

/-- 第一変分（可換環版）：δL = Σ_ν δA_ν(4k ∂_μF^{μν} + J^ν) − 4k ∂_μ(F^{μν}δA_ν)。
    種類: 定理（恒等式）／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 偏微分の可換性、変分 δ と偏微分の可換性、δJ = 0、δk = 0 -/
theorem first_variation_comm (δ : Derivation ℤ S S) (k : S)
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hδ : ∀ μ x, δ (D μ x) = D μ (δ x))
    (hJ : ∀ ν, δ (J ν) = 0) (hδk : δ k = 0) :
    δ (LagC D A J k)
      = ∑ ν, δ (A ν) * ELC D A J k ν
        - (4 * k) * ∑ μ, D μ (∑ ν, FuC D A μ ν * δ (A ν)) := by
  simp only [LagC, ELC, FuC, FC, map_add, map_sub, map_neg, map_sum, map_mul,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Fin.sum_univ_four,
    etaC_const, hδ, hJ, hδk]
  simp only [etaC, Fin.isValue, if_true, show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 0) = False by decide,
    if_false]
  simp only [hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2]
  ring

/-- 4k = 1 のとき Euler–Lagrange 式は通常の形 ∂_μF^{μν} + J^ν になる。
    種類: 補題 ／ 強さ: 係数の同定 ／ 仮定: 4k = 1 -/
theorem ELC_eq_of_four_mul {k : S} (hk : 4 * k = 1) (ν : Fin 4) :
    ELC D A J k ν = ∑ μ, D μ (FuC D A μ ν) + J ν := by
  simp [ELC, hk]

end CFT.MaxwellCommRing

namespace CFT.SmoothBridge

open CFT.MaxwellCommRing

/-- 電磁気学の第一変分を ℝ⁵ 上の C^∞ 関数で：
    A_ν、J^ν はパラメータ t と時空 x の関数で、変分は ∂_t、
    時空の偏微分は ∂_{x^μ}。L = −¼F_{μν}F^{μν} + J^νA_ν について
    ∂_t L = Σ_ν (∂_tA_ν)(∂_μF^{μν} + J^ν) − ∂_μ(F^{μν}∂_tA_ν)。
    種類: 定理（恒等式）／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: J はパラメータに依らない（∂_tJ^ν = 0）。A、J は C^∞ 関数。
    境界条件は仮定していない（境界項を残した恒等式である） -/
theorem first_variation_smooth (A J : Fin 4 → Sm 5)
    (hJ : ∀ ν, pd 5 0 (J ν) = 0) :
    pd 5 0 (LagC (fun μ => pd 5 μ.succ) A J (constSm 5 (1 / 4)))
      = ∑ ν, pd 5 0 (A ν)
          * (∑ μ, pd 5 μ.succ (FuC (fun μ => pd 5 μ.succ) A μ ν) + J ν)
        - ∑ μ, pd 5 μ.succ
            (∑ ν, FuC (fun μ => pd 5 μ.succ) A μ ν * pd 5 0 (A ν)) := by
  have h := first_variation_comm (fun μ => pd 5 μ.succ) A J (pd 5 0)
    (constSm 5 (1 / 4))
    (fun μ ν x => pd_comm 5 μ.succ ν.succ x)
    (fun μ x => pd_comm 5 0 μ.succ x)
    hJ (pd_constSm 5 0 (1 / 4))
  rw [four_mul_constSm_quarter, one_mul] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro ν _
  rw [ELC_eq_of_four_mul _ _ _ (four_mul_constSm_quarter 5) ν]

end CFT.SmoothBridge
