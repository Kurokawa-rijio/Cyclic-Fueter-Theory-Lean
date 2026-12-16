/-
  命題 2：閉じた宇宙の拘束 ― 物理的な状態は対称性の群の一重項

  幾何：空間は S³ = 単位四元数。等長変換は q ↦ a q b̄（|a| = |b| = 1、`unit_mul_isometry`）で、
  群は SU(2)_L × SU(2)_R（SO(4) の二重被覆）。左不変形式 θ = q̄dq は左の掛け算で不変（`left_invariant`）、
  右の掛け算では b̄θb と回る（`right_conjugates`）。メロン A = ½θ（トールマン宇宙の YM 場）は、右の掛け算 b と
  色のゲージ変換 b を同時に行うと不変（`color_compensates`）。よって背景の対称性の群は
      G = SU(2)_L × SU(2)_D，  D = 右の回転と色の回転の対角。

  拘束から（積分した形）：閉じた S³ では境界がないので発散の積分は 0。運動量の拘束 D_j π^{ij} = (物質の運動量)
  にキリング場 ξ（G の生成子）をかけて積分すると、左辺は −∫(D_jξ_i)π^{ij}。キリング場では D_jξ_i が反対称、
  π^{ij} は対称なので縮約は 0（`antisym_sym_contract`）。よって揺らぎの全運動量・全角運動量（G の 6 つの電荷）は 0。
  ガウスの法則も同じで、全色電荷は 0。量子論では、物理的な状態はこの電荷で消される：G の一重項。
  （仮定：境界のない S³ での発散の定理。二次の拘束の導出そのものは Lean では示していない。）

  数え上げ（指標の積分で数値照合）：1 形式は ⊕_j (j, j)⊗(0, 1)_R（関数は ⊕_j (j, j)、左不変な枠は R の下で
  スピン 1）、対称 2 テンソルは ⊕_j (j, j)⊗(0, 0 ⊕ 2)_R。G の一重項は
  * YM の一粒子：ちょうど 1 個 ＝ 一様モード f（(0, 1)_R ⊗ 色 1 の中の一重項）。
  * 重力（空間の計量）の一粒子：ちょうど 1 個 ＝ スケール因子 a（(0, 0) の跡の成分）。TT・ベクトル型は 0 個。
  したがって一粒子の水準では、物理的な揺らぎはミニ超空間 (a, f) そのもの：「完全対称」は近似ではなく拘束から出る。
  ただし多粒子では一重項が増える：ω = 2 の殻（18 次元、(1,0)⊕(0,1) に色 1）の二粒子 Sym² には一重項が 4 個
  （一様モードの二乗を含む）。物理的な状態空間はミニ超空間より大きく、その差は一重項に組んだ多粒子状態。
-/
import Mathlib

namespace CFT.Singlets

open Quaternion

/-- キリング場の電荷が消える核：反対称 K と対称 S の縮約は 0 -/
theorem antisym_sym_contract {n : Type*} [Fintype n] (K S : n → n → ℝ)
    (hK : ∀ i j, K i j = -K j i) (hS : ∀ i j, S i j = S j i) :
    ∑ i, ∑ j, K i j * S i j = 0 := by
  have h : ∑ i, ∑ j, K i j * S i j = ∑ i, ∑ j, K j i * S j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, K j i * S j i = -∑ i, ∑ j, K i j * S i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hK j i, hS j i]
    ring
  linarith

/-- 単位四元数 a, b で q ↦ a q b は長さを保つ（S³ の等長変換） -/
theorem unit_mul_isometry (a v b : ℍ[ℝ]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a * v * b‖ = ‖v‖ := by
  rw [norm_mul, norm_mul, ha, hb, one_mul, mul_one]

/-- 左不変：θ = q̄ dq は q ↦ a q（dq ↦ a dq）で不変（ā a = 1） -/
theorem left_invariant (a q v : ℍ[ℝ]) (ha : star a * a = 1) : star (a * q) * (a * v) = star q * v := by
  rw [star_mul, mul_assoc, ← mul_assoc (star a), ha, one_mul]

/-- 右の掛け算 q ↦ q b では θ ↦ b̄ θ b -/
theorem right_conjugates (b q v : ℍ[ℝ]) : star (q * b) * (v * b) = star b * (star q * v) * b := by
  rw [star_mul]
  simp only [mul_assoc]

/-- 色のゲージ変換 b がそれを打ち消す：b (b̄ X b) b̄ = X（b b̄ = b̄ b = 1） -/
theorem color_compensates (b X : ℍ[ℝ]) (h1 : b * star b = 1) (h2 : star b * b = 1) :
    b * (star b * X * b) * star b = X := by
  calc b * (star b * X * b) * star b = (b * star b) * X * (b * star b) := by simp only [mul_assoc]
    _ = X := by rw [h1, one_mul, mul_one]

end CFT.Singlets
