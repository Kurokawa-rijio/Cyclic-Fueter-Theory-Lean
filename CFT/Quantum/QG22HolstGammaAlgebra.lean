/-
  B-12 / QG22(a)（外部定理依存の幾何学内閉鎖）：
  Holst 係数 γ の代数核

  本帳の自己双対射影は P = ½(1 − iS)（S² = −1、ローレンツ符号のホッジ双対、
  `CFT.L1.selfDualProj`）。Holst 族を P_c = ½(1 + cS) と置く
  （本モジュールの規約では c = 1/γ。符号規約を変えれば γ = ±i の対応は入れ替わる）。
  本モジュールで閉じるのは次である：
    (1) P_c² の明示形と、冪等性 P_c² = P_c が c² = −1 と同値であること
        （x と Sx の一次独立性を仮定する点が存在すれば）。
        すなわち自己双対／反自己双対の射影になるのは c = ±i のときだけであり、
        実 c（実 γ）では射影にならない。γ で書けば自己双対は γ = i、
        反自己双対は γ = −i（c = 1/γ の規約）。
    (2) 捩れ・四フェルミオン係数の代数核 κ(γ) = γ/(1 + γ²)：
        実 γ では分母は正で κ は実、κ = 0 ⟺ γ = 0、|κ| ≤ 1/2。
        γ = ±i では分母が消える（自己双対極限の特異性）。
  Perez–Rovelli の四フェルミオン項そのものの導出（接続変分から捩れ方程式を
  解く段）と Nieh–Yan 型非最小結合との関係は残る。ここで閉じたのは
  「γ が射影条件から ±i に固定されるか、実 γ の族が残るか」の判定の代数部分：
  射影であることを要求すれば γ = ±i に固定され、要求しなければ実 γ の族が残り、
  その場合 κ(γ) ≠ 0（γ ≠ 0）を通じて捩れが物理的になる。
-/
import Mathlib
import CFT.Unification.SelfDualFormulasL1

namespace CFT.QG22

open Complex

section ProjectionFamily

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Holst 族 P_c = ½(1 + cS) -/
noncomputable def holstProj (S : V →ₗ[ℂ] V) (c : ℂ) (x : V) : V :=
  (1 / 2 : ℂ) • (x + c • S x)

/-- 【QG22-1】c = −i で本帳の自己双対射影 P = ½(1 − iS) に一致する -/
theorem holstProj_neg_I (S : V →ₗ[ℂ] V) (x : V) :
    holstProj S (-I) x = CFT.L1.selfDualProj S x := by
  simp only [holstProj, CFT.L1.selfDualProj]
  module

/-- 【QG22-2】P_c² の明示形：S² = −1 なら
    P_c(P_c x) = ((1 − c²)/4)·x + (c/2)·Sx -/
theorem holstProj_sq (S : V →ₗ[ℂ] V) (hS : ∀ x, S (S x) = -x) (c : ℂ) (x : V) :
    holstProj S c (holstProj S c x)
      = ((1 - c ^ 2) / 4 : ℂ) • x + (c / 2 : ℂ) • S x := by
  simp only [holstProj, map_smul, map_add, hS]
  module

/-- 【QG22-3】冪等性は c² = −1 と同値（x と Sx が一次独立な点 x があれば）：
    P_c(P_c x) = P_c x ⟺ c² = −1 -/
theorem holstProj_idem_iff (S : V →ₗ[ℂ] V) (hS : ∀ x, S (S x) = -x) (c : ℂ) (x : V)
    (hind : ∀ a b : ℂ, a • x + b • S x = 0 → a = 0 ∧ b = 0) :
    holstProj S c (holstProj S c x) = holstProj S c x ↔ c ^ 2 = -1 := by
  rw [holstProj_sq S hS c x]
  constructor
  · intro h
    have h0 : (((1 - c ^ 2) / 4 : ℂ) - 1 / 2) • x + ((c / 2 : ℂ) - c / 2) • S x = 0 := by
      have hexp : holstProj S c x = (1 / 2 : ℂ) • x + (c / 2 : ℂ) • S x := by
        simp only [holstProj]; module
      rw [hexp] at h
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at h
      convert h using 1 <;> module
    have hcoef := (hind _ _ h0).1
    have hc : (1 - c ^ 2) / 4 = (1 / 2 : ℂ) := by linear_combination hcoef
    linear_combination -4 * hc
  · intro hc
    have hexp : holstProj S c x = (1 / 2 : ℂ) • x + (c / 2 : ℂ) • S x := by
      simp only [holstProj]; module
    rw [hexp]
    have : (1 - c ^ 2) / 4 = (1 / 2 : ℂ) := by rw [hc]; norm_num
    rw [this]

/-- 【QG22-4】c² = −1 ⟺ c = i ∨ c = −i -/
theorem sq_eq_neg_one_iff (c : ℂ) : c ^ 2 = -1 ↔ c = I ∨ c = -I := by
  constructor
  · intro h
    have : (c - I) * (c + I) = 0 := by
      have : c ^ 2 - I ^ 2 = 0 := by rw [h, I_sq]; norm_num
      linear_combination this
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (rfl | rfl) <;> simp [I_sq]

/-- 【QG22-5】実 c では射影にならない：c が実数なら c² ≠ −1 -/
theorem real_not_idem (r : ℝ) : (r : ℂ) ^ 2 ≠ -1 := by
  intro h
  have h2 : r ^ 2 = -1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  nlinarith [sq_nonneg r]

end ProjectionFamily

section Gamma

/-- 【QG22-6】c = 1/γ の規約で、自己双対 c = −i は γ = i、反自己双対 c = i は γ = −i -/
theorem gamma_of_c (γ : ℂ) (hγ : γ ≠ 0) :
    (1 / γ = -I ↔ γ = I) ∧ (1 / γ = I ↔ γ = -I) := by
  constructor <;> constructor
  · intro h
    have h2 := congrArg Inv.inv h
    simp only [one_div, inv_inv] at h2
    rw [h2]; field_simp
  · intro h; rw [h]; field_simp
  · intro h
    have h2 := congrArg Inv.inv h
    simp only [one_div, inv_inv] at h2
    rw [h2]; field_simp
  · intro h; rw [h]; field_simp

/-- 捩れ・四フェルミオン係数の代数核 κ(γ) = γ/(1 + γ²) -/
noncomputable def kappa (γ : ℂ) : ℂ := γ / (1 + γ ^ 2)

/-- 【QG22-7】γ = ±i で分母が消える（自己双対極限の特異性） -/
theorem kappa_denom_selfdual : (1 : ℂ) + I ^ 2 = 0 ∧ (1 : ℂ) + (-I) ^ 2 = 0 := by
  simp [I_sq]

/-- 【QG22-8】実 γ では κ は実数で、κ = 0 ⟺ γ = 0、|κ| ≤ 1/2 -/
theorem kappa_real (r : ℝ) :
    kappa (r : ℂ) = ((r / (1 + r ^ 2) : ℝ) : ℂ)
      ∧ (kappa (r : ℂ) = 0 ↔ r = 0)
      ∧ |r / (1 + r ^ 2)| ≤ 1 / 2 := by
  have hden : (0 : ℝ) < 1 + r ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp [kappa]
  · have hdenC : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0 := by
      intro hc
      have h2 : (1 : ℝ) + r ^ 2 = 0 := by
        apply Complex.ofReal_injective
        push_cast
        exact hc
      nlinarith [sq_nonneg r]
    simp [kappa, div_eq_zero_iff, hdenC]
  · rw [abs_div, abs_of_pos hden]
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (|r| - 1), _root_.sq_abs r, abs_nonneg r]

end Gamma

end CFT.QG22
