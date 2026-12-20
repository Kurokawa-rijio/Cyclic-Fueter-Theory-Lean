/-
  開集合 U ⊆ ℝⁿ 上の C^∞ 関数の環と、その偏微分。

  ℝⁿ 全体の C^∞ 関数の環 `Sm n` では、座標の sin のように零点をもつ関数は
  逆元をもたない。球対称な計量の計算では sin χ、sin θ の逆数が要るので、
  それらが消えない開集合の上で考える。ここでは U 上の関数 f : U → ℝ のうち、
  U の外で 0 と置いた拡張が U 上で C^∞（すべての有限階で C^k）であるものを集め、
  部分環 `SmOn U` を作る。U が開集合のとき偏微分 ∂/∂xⁱ は
  `Derivation ℤ (SmOn U) (SmOn U)` として実現でき、二階の偏微分は可換である。
  逆元は、U 上で消えない関数については 1/f としてこの環の中に存在する。
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.RingTheory.Derivation.Basic

namespace CFT.SmoothBridge

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- U 上の関数を、U の外では 0 と置いて ℝⁿ 全体へ拡張したもの。 -/
noncomputable def extOn (f : U → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => @dite ℝ (x ∈ U) (Classical.propDecidable _) (fun hx => f ⟨x, hx⟩) (fun _ => 0)

theorem extOn_apply_of_mem {f : U → ℝ} {x : Fin n → ℝ} (hx : x ∈ U) :
    extOn f x = f ⟨x, hx⟩ := by
  simp [extOn, hx]

/-- 開集合（とは限らない集合）U 上の C^∞ 関数全体の部分環。
    滑らかさは、0 拡張が U 上で C^∞ であることとして定義する。 -/
def smoothOnSubring : Subring (U → ℝ) where
  carrier := {f | ∀ k : ℕ, ContDiffOn ℝ k (extOn f) U}
  mul_mem' := by
    intro a b ha hb k
    refine ((ha k).mul (hb k)).congr fun x hx => ?_
    simp [extOn, hx, Pi.mul_apply]
  one_mem' := by
    intro k
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun x hx => ?_
    simp [extOn, hx]
  add_mem' := by
    intro a b ha hb k
    refine ((ha k).add (hb k)).congr fun x hx => ?_
    simp [extOn, hx, Pi.add_apply]
  zero_mem' := by
    intro k
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun x hx => ?_
    simp [extOn, hx]
  neg_mem' := by
    intro a ha k
    refine (ha k).neg.congr fun x hx => ?_
    simp [extOn, hx, Pi.neg_apply]

/-- U 上の C^∞ 関数の環。 -/
abbrev SmOn (U : Set (Fin n → ℝ)) := ↥(smoothOnSubring (U := U))

theorem contDiffOn_extOn (f : SmOn U) (k : ℕ) :
    ContDiffOn ℝ k (extOn (f : U → ℝ)) U :=
  f.2 k

theorem differentiableWithinAt_extOn (f : SmOn U) {x : Fin n → ℝ} (hx : x ∈ U) :
    DifferentiableWithinAt ℝ (extOn (f : U → ℝ)) U x :=
  (contDiffOn_extOn f 1).differentiableOn (by norm_num) x hx

/-- 偏微分の値：x ↦ ∂f/∂xⁱ（U の中での微分）。 -/
noncomputable def pdOnFun (i : Fin n) (f : U → ℝ) : U → ℝ :=
  fun x => fderivWithin ℝ (extOn f) U x (Pi.single i 1)

theorem pdOnFun_mem (hU : IsOpen U) (i : Fin n) (f : SmOn U) :
    pdOnFun i (f : U → ℝ) ∈ smoothOnSubring (U := U) := by
  intro k
  have h1 : ContDiffOn ℝ k (fderivWithin ℝ (extOn (f : U → ℝ)) U) U :=
    (contDiffOn_extOn f (k + 1)).fderivWithin hU.uniqueDiffOn (by
      push_cast
      exact le_rfl)
  refine (h1.clm_apply (contDiffOn_const (c := Pi.single i (1 : ℝ)))).congr fun x hx => ?_
  simp [extOn, hx, pdOnFun]

/-- 偏微分 ∂/∂xⁱ を、開集合 U 上の C^∞ 関数の環の上の微分として。
    種類: 定義 ／ 強さ: 抽象的な微分の上の定理を、逆元をもつ実関数に当てるための入力 ／
    仮定: U は開集合 -/
noncomputable def pdOn (hU : IsOpen U) (i : Fin n) :
    Derivation ℤ (SmOn U) (SmOn U) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (AddMonoidHom.mk' (fun f => ⟨pdOnFun i (f : U → ℝ), pdOnFun_mem hU i f⟩) (by
        intro f g
        apply Subtype.ext
        funext x
        have heq : Set.EqOn (extOn ((f + g : SmOn U) : U → ℝ))
            (extOn (f : U → ℝ) + extOn (g : U → ℝ)) U := by
          intro y hy
          simp [extOn, hy, Pi.add_apply]
        show fderivWithin ℝ (extOn ((f + g : SmOn U) : U → ℝ)) U x (Pi.single i 1)
          = fderivWithin ℝ (extOn (f : U → ℝ)) U x (Pi.single i 1)
            + fderivWithin ℝ (extOn (g : U → ℝ)) U x (Pi.single i 1)
        rw [fderivWithin_congr' heq x.2,
          fderivWithin_add' (hU.uniqueDiffWithinAt x.2)
            (differentiableWithinAt_extOn f x.2)
            (differentiableWithinAt_extOn g x.2)]
        rfl)))
    (by
      intro a b
      apply Subtype.ext
      funext x
      have heq : Set.EqOn (extOn ((a * b : SmOn U) : U → ℝ))
          (fun y => extOn (a : U → ℝ) y * extOn (b : U → ℝ) y) U := by
        intro y hy
        simp [extOn, hy, Pi.mul_apply]
      show fderivWithin ℝ (extOn ((a * b : SmOn U) : U → ℝ)) U x (Pi.single i 1)
        = (a : U → ℝ) x
            * fderivWithin ℝ (extOn (b : U → ℝ)) U x (Pi.single i 1)
          + (b : U → ℝ) x
            * fderivWithin ℝ (extOn (a : U → ℝ)) U x (Pi.single i 1)
      rw [fderivWithin_congr' heq x.2,
        fderivWithin_mul (hU.uniqueDiffWithinAt x.2)
          (differentiableWithinAt_extOn a x.2)
          (differentiableWithinAt_extOn b x.2)]
      simp [extOn_apply_of_mem x.2, smul_eq_mul, Subtype.coe_eta])

/-- 偏微分の値の表示。 -/
theorem pdOn_apply (hU : IsOpen U) (i : Fin n) (f : SmOn U) (x : U) :
    (pdOn hU i f : U → ℝ) x
      = fderivWithin ℝ (extOn (f : U → ℝ)) U x (Pi.single i 1) :=
  rfl

/-- 方向 eⱼ の偏微分をさらに eᵢ 方向に微分したものは、二階の微分である。 -/
theorem fderivWithin_pdOnFun (hU : IsOpen U) (f : SmOn U) {x : Fin n → ℝ}
    (hx : x ∈ U) (i j : Fin n) :
    fderivWithin ℝ (fun y => fderivWithin ℝ (extOn (f : U → ℝ)) U y
        (Pi.single j 1)) U x (Pi.single i 1)
      = fderivWithin ℝ (fderivWithin ℝ (extOn (f : U → ℝ)) U) U x
          (Pi.single i 1) (Pi.single j 1) := by
  have hdiff : DifferentiableWithinAt ℝ
      (fderivWithin ℝ (extOn (f : U → ℝ)) U) U x :=
    ((contDiffOn_extOn f 2).fderivWithin (m := 1) hU.uniqueDiffOn (by norm_num)).differentiableOn
      (by norm_num) x hx
  rw [fderivWithin_clm_apply (hU.uniqueDiffWithinAt hx) hdiff
    (differentiableWithinAt_const _)]
  simp [fderivWithin_const_apply]

/-- ∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f（開集合上の C^∞ 関数の二階の偏微分は順序によらない）。
    種類: 定理 ／ 強さ: 各定理の仮定（偏微分の可換性）を実際の関数で供給する ／
    仮定: U は開集合 -/
theorem pdOn_comm (hU : IsOpen U) (i j : Fin n) (f : SmOn U) :
    pdOn hU i (pdOn hU j f) = pdOn hU j (pdOn hU i f) := by
  apply Subtype.ext
  funext x
  have heq : ∀ a b : Fin n,
      (pdOn hU a (pdOn hU b f) : U → ℝ) x
        = fderivWithin ℝ (fderivWithin ℝ (extOn (f : U → ℝ)) U) U x
            (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    rw [pdOn_apply]
    have hEq : Set.EqOn (extOn ((pdOn hU b f : SmOn U) : U → ℝ))
        (fun y => fderivWithin ℝ (extOn (f : U → ℝ)) U y (Pi.single b 1)) U := by
      intro y hy
      rw [extOn_apply_of_mem hy]
      exact pdOn_apply hU b f ⟨y, hy⟩
    rw [fderivWithin_congr' hEq x.2]
    exact fderivWithin_pdOnFun hU f x.2 a b
  rw [heq i j, heq j i]
  have hsymm := ContDiffWithinAt.isSymmSndFDerivWithinAt
    ((contDiffOn_extOn f 2).contDiffWithinAt x.2) (by simp) hU.uniqueDiffOn
    (by
      have hx : (x : Fin n → ℝ) ∈ interior U := by
        rw [hU.interior_eq]
        exact x.2
      exact subset_closure hx)
    x.2
  exact hsymm _ _

/-- 定数関数を U 上の C^∞ 関数の環の元として。 -/
def constOn (c : ℝ) : SmOn U :=
  ⟨fun _ => c, by
    intro k
    refine (contDiffOn_const (c := c)).congr fun x hx => ?_
    simp [extOn, hx]⟩

theorem constOn_apply (c : ℝ) (x : U) : (constOn (U := U) c : U → ℝ) x = c :=
  rfl

/-- 偏微分は定数関数を消す。
    種類: 補題 ／ 強さ: 定数係数の微分が 0 であることの供給 ／ 仮定: U は開集合 -/
theorem pdOn_constOn (hU : IsOpen U) (i : Fin n) (c : ℝ) :
    pdOn hU i (constOn c) = 0 := by
  apply Subtype.ext
  funext x
  rw [pdOn_apply]
  have hEq : Set.EqOn (extOn ((constOn c : SmOn U) : U → ℝ)) (fun _ => c) U := by
    intro y hy
    simp [extOn, hy, constOn]
  rw [fderivWithin_congr' hEq x.2, fderivWithin_const_apply]
  rfl

/-- U 上で消えない C^∞ 関数の逆数も C^∞ 関数である。
    種類: 定義 ／ 強さ: sin χ、sin θ の逆数を環の元として供給する ／
    仮定: f は U の各点で 0 でない -/
noncomputable def invOn (f : SmOn U) (hf : ∀ x : U, (f : U → ℝ) x ≠ 0) : SmOn U :=
  ⟨fun x => ((f : U → ℝ) x)⁻¹, fun k => by
    have h1 : ContDiffOn ℝ k (fun y => (extOn (f : U → ℝ) y)⁻¹) U :=
      (contDiffOn_extOn f k).inv fun y hy => by
        rw [extOn_apply_of_mem hy]
        exact hf ⟨y, hy⟩
    refine h1.congr fun y hy => ?_
    simp [extOn, hy]⟩

theorem mul_invOn (f : SmOn U) (hf : ∀ x : U, (f : U → ℝ) x ≠ 0) :
    f * invOn f hf = 1 := by
  apply Subtype.ext
  funext x
  show (f : U → ℝ) x * ((f : U → ℝ) x)⁻¹ = 1
  exact mul_inv_cancel₀ (hf x)

end CFT.SmoothBridge
