/-
  Tolman–Ehrenfest 関係 T·N = 一定を、保存則から導く。

  静的な計量の保存則 ∇_μT^μ_x = 0 の成分形
    p′ + (N′/N)(ρ + p) = 0
  に輻射の状態方程式 ρ = aT⁴、p = aT⁴/3 と p′ の連鎖律
  p′ = (4a/3)T³T′ を代入すると (TN)′ = 0 が従い、区間上では
  TN が一定になる。首 N(x) = cosh(x/ℓ) では T = T₀/cosh(x/ℓ)。

  保存則の成分形そのもの（Christoffel 記号 Γ^t_tx = N′/N を使った
  ∇_μT^μ_x の展開）は仮定として明示する。ここで証明するのは、
  その成分形から T の形までの推論である。
-/
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Spherical.SliceIntervalForms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real Set

namespace CFT.TolmanEhrenfest

/-- 保存則の成分形 p′ + (N′/N)(ρ + p) = 0（ρ = aT⁴、p = aT⁴/3、
    p′ = (4a/3)T³T′）から、開区間上で TN は一定であり
    T(x) = T(x₀)N(x₀)/N(x)。
    種類: 定理（保存則からの導出）／ 強さ: 区間全体 ／
    仮定: 保存則の成分形 `hcons`、p′ の連鎖律 `hpd`、
    a ≠ 0、区間上で T ≠ 0、N ≠ 0、T と N の微分の存在 -/
theorem tolman_temperature_of_conservation
    (a p q : ℝ) (T N Td Nd pd : ℝ → ℝ) (ha : a ≠ 0)
    (hTderiv : ∀ x ∈ Ioo p q, HasDerivAt T (Td x) x)
    (hNderiv : ∀ x ∈ Ioo p q, HasDerivAt N (Nd x) x)
    (hTne : ∀ x ∈ Ioo p q, T x ≠ 0)
    (hNne : ∀ x ∈ Ioo p q, N x ≠ 0)
    (hpd : ∀ x ∈ Ioo p q, pd x = 4 * a / 3 * T x ^ 3 * Td x)
    (hcons : ∀ x ∈ Ioo p q,
      pd x + (Nd x / N x) * (a * T x ^ 4 + a * T x ^ 4 / 3) = 0) :
    ∀ x ∈ Ioo p q, ∀ x0 ∈ Ioo p q,
      T x * N x = T x0 * N x0 ∧ T x = (T x0 * N x0) / N x := by
  have hderiv : ∀ x ∈ Ioo p q, HasDerivAt (fun y => T y * N y) 0 x := by
    intro x hx
    have h1 := hcons x hx
    rw [hpd x hx] at h1
    have h2 : 4 * a / 3 * T x ^ 3 * Td x
        = -(4 * a / 3 * T x ^ 4 * Nd x / N x) := by
      linear_combination h1
    have hzero : Td x * N x + T x * Nd x = 0 :=
      CFT.Thermo.tolman a (T x) (N x) (Td x) (Nd x) ha (hTne x hx) (hNne x hx) h2
    have hmul := (hTderiv x hx).mul (hNderiv x hx)
    rwa [hzero] at hmul
  intro x hx x0 hx0
  have heq : T x * N x = T x0 * N x0 :=
    CFT.SliceInterval.const_on_Ioo p q (fun y => T y * N y) hderiv x hx x0 hx0
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact (mul_div_cancel_right₀ (T x) (hNne x hx)).symm

/-- 首 N(x) = cosh(x/ℓ) の場合：保存則の成分形から
    T(x) = T(x₀)cosh(x₀/ℓ)/cosh(x/ℓ) が従う。x₀ = 0 が区間に
    含まれれば T(x) = T(0)/cosh(x/ℓ)。
    種類: 系（首への代入）／ 強さ: 区間全体 ／
    仮定: 保存則の成分形 `hcons`、p′ の連鎖律 `hpd`、
    a ≠ 0、ℓ ≠ 0、区間上で T ≠ 0、T の微分の存在 -/
theorem neck_tolman_temperature_of_conservation
    (a l p q : ℝ) (T Td pd : ℝ → ℝ) (ha : a ≠ 0) (hl : l ≠ 0)
    (hTderiv : ∀ x ∈ Ioo p q, HasDerivAt T (Td x) x)
    (hTne : ∀ x ∈ Ioo p q, T x ≠ 0)
    (hpd : ∀ x ∈ Ioo p q, pd x = 4 * a / 3 * T x ^ 3 * Td x)
    (hcons : ∀ x ∈ Ioo p q,
      pd x + ((sinh (x / l) * (1 / l)) / cosh (x / l))
        * (a * T x ^ 4 + a * T x ^ 4 / 3) = 0) :
    ∀ x ∈ Ioo p q, ∀ x0 ∈ Ioo p q,
      T x = (T x0 * cosh (x0 / l)) / cosh (x / l) := by
  intro x hx x0 hx0
  have hNderiv : ∀ y ∈ Ioo p q,
      HasDerivAt (fun z : ℝ => cosh (z / l)) (sinh (y / l) * (1 / l)) y := by
    intro y _
    have hu : HasDerivAt (fun z : ℝ => z / l) (1 / l) y :=
      (hasDerivAt_id' y).div_const l
    exact (Real.hasDerivAt_cosh (y / l)).comp y hu
  have h := tolman_temperature_of_conservation a p q T
    (fun z => cosh (z / l)) Td (fun z => sinh (z / l) * (1 / l)) pd ha
    hTderiv hNderiv hTne (fun y _ => (cosh_pos _).ne') hpd hcons x hx x0 hx0
  exact h.2

end CFT.TolmanEhrenfest
