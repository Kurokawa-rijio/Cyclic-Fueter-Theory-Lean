/-
  ラグランジアンから導く Noether の定理

  有限自由度のラグランジアン L(q, q̇) について、運動量と
  q 方向の偏微分を全微分 DL の基底ベクトルへの作用として
  p_i = DL(0, e_i)、∂L/∂q_i = DL(e_i, 0) と定める。
  無限小対称性は、変分方向 (K, K̇) に沿って L が一次で
  変わらないこと、すなわち ε ↦ L(q + εK, q̇ + εK̇) の
  ε = 0 における微分が 0 であることとして与える。連鎖律と
  基底展開によりこれは Σ(∂L/∂q_i K_i + p_i K̇_i) = 0 と
  なり、Euler–Lagrange 方程式 ṗ_i = ∂L/∂q_i と合わせて
  Noether 電荷 Σ p_i K_i の保存が従う。
-/
import CFT.Unification.NoetherWkbNeck
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

namespace CFT

/-- 種類：組立て定理（ラグランジアンの全微分から Noether 保存へ）。
    強さ：無限小対称性を ε 方向の微分の消去として与え、連鎖律と
    基底展開で Σ(∂L/∂q_i K_i + p_i K̇_i) = 0 を導いてから、
    一般の Noether の定理 `CFT.FixUnify.noether` を適用する。
    対称性の Σ 形は仮定に置かない。q̇ の軌道が q の微分である
    ことは、Euler–Lagrange 方程式を p の微分の形で与えるため
    ここでは使わない。
    仮定：L は点 (qvec t, qdvec t) で全微分可能で微分は DL t、
    ε ↦ L(qvec t + εKvec t, qdvec t + εKdvec t) の ε = 0 での
    微分は 0、Kvec の各成分は t で微分可能で微分は Kdvec t の
    成分、運動量 p_i(s) = DL s (0, e_i) は t で微分可能で微分は
    DL t (e_i, 0)（Euler–Lagrange 方程式）。
    結論：Noether 電荷 s ↦ Σ_i p_i(s) K_i(s) の t における
    微分は 0 である。 -/
theorem noether_from_lagrangian {n : ℕ}
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (DL : ℝ → ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    (qvec qdvec Kvec Kdvec : ℝ → (Fin n → ℝ)) (t : ℝ)
    (hL : HasFDerivAt (fun x : (Fin n → ℝ) × (Fin n → ℝ) => L x.1 x.2)
      (DL t) (qvec t, qdvec t))
    (hsym : HasDerivAt
      (fun ε : ℝ => L (qvec t + ε • Kvec t) (qdvec t + ε • Kdvec t)) 0 0)
    (hK : ∀ i, HasDerivAt (fun s => Kvec s i) (Kdvec t i) t)
    (hEL : ∀ i, HasDerivAt (fun s => DL s (0, Pi.single i 1))
      (DL t (Pi.single i 1, 0)) t) :
    HasDerivAt (fun s => ∑ i, DL s (0, Pi.single i 1) * Kvec s i) 0 t := by
  -- 変分直線 ε ↦ (q + εK, q̇ + εK̇) の微分は (K, K̇)
  have hg1 : HasDerivAt (fun ε : ℝ => qvec t + ε • Kvec t) (Kvec t) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Kvec t)).const_add (qvec t)
    simpa using h
  have hg2 : HasDerivAt (fun ε : ℝ => qdvec t + ε • Kdvec t) (Kdvec t) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Kdvec t)).const_add (qdvec t)
    simpa using h
  have hg := HasDerivAt.prod hg1 hg2
  -- 連鎖律:対称性から DL t (K, K̇) = 0
  have hchain := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL hg (by simp)
  have hDL0 : DL t (Kvec t, Kdvec t) = 0 :=
    hchain.unique (by simpa [Function.comp_def] using hsym)
  -- 基底展開:K = Σ K_i e_i、K̇ = Σ K̇_i e_i
  have hKexp : (∑ i, Kvec t i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = Kvec t := by
    have h := (Pi.basisFun ℝ (Fin n)).sum_repr (Kvec t)
    simpa [Pi.basisFun_apply, Pi.basisFun_repr] using h
  have hKdexp : (∑ i, Kdvec t i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = Kdvec t := by
    have h := (Pi.basisFun ℝ (Fin n)).sum_repr (Kdvec t)
    simpa [Pi.basisFun_apply, Pi.basisFun_repr] using h
  -- q 方向成分:DL t (K, 0) = Σ K_i DL t (e_i, 0)
  have hleft : DL t (Kvec t, 0)
      = ∑ i, Kvec t i * DL t (Pi.single i 1, 0) := by
    have h1 : (DL t ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ))
          (Kvec t)
        = ∑ i, Kvec t i * DL t (Pi.single i 1, 0) := by
      conv_lhs => rw [← hKexp]
      simp [map_sum, ContinuousLinearMap.inl_apply, smul_eq_mul]
    simpa [ContinuousLinearMap.inl_apply] using h1
  -- q̇ 方向成分:DL t (0, K̇) = Σ K̇_i DL t (0, e_i)
  have hright : DL t (0, Kdvec t)
      = ∑ i, Kdvec t i * DL t (0, Pi.single i 1) := by
    have h1 : (DL t ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ))
          (Kdvec t)
        = ∑ i, Kdvec t i * DL t (0, Pi.single i 1) := by
      conv_lhs => rw [← hKdexp]
      simp [map_sum, ContinuousLinearMap.inr_apply, smul_eq_mul]
    simpa [ContinuousLinearMap.inr_apply] using h1
  -- 合わせて DL t (K, K̇) = Σ(∂L/∂q_i K_i + p_i K̇_i) = 0
  have hexpand : DL t (Kvec t, Kdvec t)
      = ∑ i, (DL t (Pi.single i 1, 0) * Kvec t i
          + DL t (0, Pi.single i 1) * Kdvec t i) := by
    have hsplit : (Kvec t, Kdvec t)
        = (Kvec t, (0 : Fin n → ℝ)) + ((0 : Fin n → ℝ), Kdvec t) := by
      ext <;> simp
    rw [hsplit, map_add, hleft, hright, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsymsum : (∑ i, (DL t (Pi.single i 1, 0) * Kvec t i
      + DL t (0, Pi.single i 1) * Kdvec t i)) = 0 := by
    rw [← hexpand]
    exact hDL0
  exact CFT.FixUnify.noether
    (fun i s => DL s (0, Pi.single i 1))
    (fun i s => DL s (Pi.single i 1, 0))
    (fun i s => Kvec s i)
    (fun i _ => DL t (Pi.single i 1, 0))
    (fun i _ => Kdvec t i)
    t hEL hK (fun _ => rfl) hsymsum

end CFT
