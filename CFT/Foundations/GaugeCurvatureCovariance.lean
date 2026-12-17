/-
  I.6 の小命題 (a)：ゲージ変換で曲率は共役に変わる（F′ = gFg⁻¹）。

  非可換な環 R（例：行列値の滑らかな関数の環）と、Leibniz 則を満たし互いに可換な二つの加法的な写像
  d₁, d₂（偏微分）を考える。接続 A = (A₁, A₂) の曲率を F = d₁A₂ − d₂A₁ + [A₁, A₂] とし、
  ゲージ変換を A′ᵢ = gAᵢg⁻¹ + g dᵢ(g⁻¹) とすると、F′ = gFg⁻¹。

  これにより、`CFT.AlphaI_AW.berry_not_gauge_wigner`（各点で F_B = gF_Wg⁻¹ となる可逆な g はない）から
  「Berry 接続と Wigner 接続はゲージ同値でない」へつなぐ段のうち、ゲージ則の部分が入力でなくなる。
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic

namespace CFT.GaugeCov

variable {R : Type*} [Ring R]

/-- 補題（計算・軽）：Leibniz 則を満たす加法的な写像は 1 を 0 に送る。仮定：Leibniz 則 -/
theorem map_one_eq_zero (d : R →+ R) (L : ∀ a b, d (a * b) = d a * b + a * d b) : d 1 = 0 := by
  have h := L 1 1
  simp only [mul_one, one_mul] at h
  have h2 : d 1 + d 1 - d 1 = 0 := by rw [← h]; abel
  simpa using h2

/-- 補題（計算・軽）：逆元の微分 d(g⁻¹) = −g⁻¹ (dg) g⁻¹（e = g⁻¹）。仮定：Leibniz 則、g e = e g = 1 -/
theorem map_inv_eq (d : R →+ R) (L : ∀ a b, d (a * b) = d a * b + a * d b) (g e : R)
    (hge : g * e = 1) (heg : e * g = 1) : d e = -(e * (d g * e)) := by
  have h0 := map_one_eq_zero d L
  have hs : d g * e + g * d e = 0 := by rw [← L, hge, h0]
  have hg : g * d e = -(d g * e) := by
    calc g * d e = (d g * e + g * d e) - d g * e := by abel
      _ = -(d g * e) := by rw [hs]; abel
  calc d e = (e * g) * d e := by rw [heg, one_mul]
    _ = e * (g * d e) := mul_assoc _ _ _
    _ = -(e * (d g * e)) := by rw [hg, mul_neg]

/-- I.6 (a)（定理・中）：ゲージ変換 A′ᵢ = gAᵢe + g dᵢe（e = g⁻¹）のもとで、曲率
    F = d₁A₂ − d₂A₁ + (A₁A₂ − A₂A₁) は F′ = gFe に変わる。
    種類：定理／強さ：一般の非可換環での恒等式／仮定：d₁, d₂ は加法的で Leibniz 則を満たし、
    d₁d₂ = d₂d₁（偏微分の可換性）、g e = e g = 1 -/
theorem curvature_gauge_covariant (d₁ d₂ : R →+ R)
    (L₁ : ∀ a b, d₁ (a * b) = d₁ a * b + a * d₁ b)
    (L₂ : ∀ a b, d₂ (a * b) = d₂ a * b + a * d₂ b)
    (hc : ∀ a, d₁ (d₂ a) = d₂ (d₁ a)) (g e A₁ A₂ : R) (hge : g * e = 1) (heg : e * g = 1) :
    d₁ (g * A₂ * e + g * d₂ e) - d₂ (g * A₁ * e + g * d₁ e)
        + ((g * A₁ * e + g * d₁ e) * (g * A₂ * e + g * d₂ e)
          - (g * A₂ * e + g * d₂ e) * (g * A₁ * e + g * d₁ e))
      = g * (d₁ A₂ - d₂ A₁ + (A₁ * A₂ - A₂ * A₁)) * e := by
  have de₁ := map_inv_eq d₁ L₁ g e hge heg
  have de₂ := map_inv_eq d₂ L₂ g e hge heg
  have hge' : ∀ x, g * (e * x) = x := fun x => by rw [← mul_assoc, hge, one_mul]
  have heg' : ∀ x, e * (g * x) = x := fun x => by rw [← mul_assoc, heg, one_mul]
  simp only [map_add, map_sub, map_neg, L₁, L₂, de₁, de₂, hc, mul_add, add_mul, mul_sub, sub_mul,
    mul_neg, neg_mul, neg_neg, mul_assoc, hge, heg, hge', heg', mul_one, one_mul]
  abel

end CFT.GaugeCov
