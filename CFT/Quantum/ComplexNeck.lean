/-
  XV.13 の部品（C）：複素の w も動かしたときの、拘束の 0 でない厳密な解（首の状態）。

  球対称な SU(2) の場の w は、もともと複素数の値をとる。w と w̄ を X と ρ と同じ形に表す：
    X = φ₊ + φ₋、 ρ′ は δ/δφ₊ と δ/δφ₋ の差、 w = χ₊ + χ₋、 w̄(y) は δ/δχ₊ と δ/δχ₋ の差を y まで積分したもの（`wb`）。
  すると T±[ξ] は (φ±, χ±) の 1 階の微分（と 1 次の項）になり、余分な項も、W どうしの縮約も出ない（α = 0、ゴーストなし）。U は
    U[ξ] = ∫ξ e^{2ρ}(v₀(X) + v₁(X)·w w̄ + v₂(X)·(w w̄)²)
  で、量子補正のない古典の U のままでよい。ここで X、w、w̄、e^{2ρ} は互いに可換。
  v₀(X₀) = 0 なら、一定の配位 X = X₀、w = 0 での値をとる写像は、すべての汎関数の上で H₊ = T₊ + U、H₋ = T₋ − U を消す
  0 でない状態である（`complex_neck`）。実際の U では X₀ = ℓ²/2、つまり首 r = ℓ（`complex_neck_headline`）。
  範囲：電場と Gauss の拘束は入れていない。w̄ が w の共役であること（実条件）と内積は定めていない。w̄ を w と独立に扱う汎関数の空間の、
  双対の意味の状態で、規格化できる波動関数ではない。拘束の代数が閉じることは、ここでは示していない。
-/
import CFT.Quantum.NeckState

namespace CFT.ComplexNeck

open Filter Topology MeasureTheory Set CFT.ShiftRep

/-- 配位 ((φ₊, φ₋), (χ₊, χ₋)) -/
abbrev Cw := Cf × Cf

/-- T₊[ξ]（定義） -/
noncomputable def Tp (s : ℂ) (ξ ξ2 : ℝ → ℂ) (G : Cw → ℂ) (φ : Cw) : ℂ :=
  deriv (fun e : ℝ => G ((fun x => φ.1.1 x + e * (ξ x * deriv φ.1.1 x), φ.1.2), (fun x => φ.2.1 x + e * (ξ x * deriv φ.2.1 x), φ.2.2))) 0
    - s * (∫ x in (0 : ℝ)..1, ξ2 x * φ.1.1 x) * G φ

/-- T₋[ξ]（定義） -/
noncomputable def Tm (s : ℂ) (ξ ξ2 : ℝ → ℂ) (G : Cw → ℂ) (φ : Cw) : ℂ :=
  deriv (fun e : ℝ => G ((φ.1.1, fun x => φ.1.2 x + e * (ξ x * deriv φ.1.2 x)), (φ.2.1, fun x => φ.2.2 x + e * (ξ x * deriv φ.2.2 x)))) 0
    + s * (∫ x in (0 : ℝ)..1, ξ2 x * φ.1.2 x) * G φ

/-- w̄(y)（定義）：χ₊ を減らし χ₋ を増やす方向の微分 -/
noncomputable def wb (ν : ℂ) (y : ℝ) (G : Cw → ℂ) (φ : Cw) : ℂ := deriv (fun e : ℝ => G (φ.1, Sh (e * ν) y φ.2)) 0

/-- e^{2ρ(y)}（定義） -/
noncomputable def er (κ : ℂ) (y : ℝ) (G : Cw → ℂ) (φ : Cw) : ℂ := G (Sh κ y φ.1, φ.2)

/-- U[ξ]（定義） -/
noncomputable def U (κ ν : ℂ) (v0 v1 v2 : ℂ → ℂ) (ξ : ℝ → ℂ) (G : Cw → ℂ) (φ : Cw) : ℂ :=
  ∫ y in (0 : ℝ)..1, ξ y * (v0 (φ.1.1 y + φ.1.2 y) * er κ y G φ + v1 (φ.1.1 y + φ.1.2 y) * (φ.2.1 y + φ.2.2 y) * wb ν y (er κ y G) φ
    + v2 (φ.1.1 y + φ.1.2 y) * (φ.2.1 y + φ.2.2 y) ^ 2 * wb ν y (wb ν y (er κ y G)) φ)

/-- e^{2ρ(y)} と w̄(y) は、X = φ₊ + φ₋ と w = χ₊ + χ₋ を変えない -/
theorem keep (κ ν : ℂ) (y z : ℝ) (φ : Cw) :
    (Sh κ y φ.1).1 z + (Sh κ y φ.1).2 z = φ.1.1 z + φ.1.2 z ∧ (Sh ν y φ.2).1 z + (Sh ν y φ.2).2 z = φ.2.1 z + φ.2.2 z :=
  ⟨sh_X κ y φ.1 z, sh_X ν y φ.2 z⟩

/-- 首の配位（定義）：X = X₀、w = 0、どれも x によらない -/
def nk (p c X₀ : ℂ) : Cw := (cst p X₀, cst c 0)

theorem sec_zero {ξ ξ1 ξ2 ξ3 : ℝ → ℂ} (h : Tst ξ ξ1 ξ2 ξ3) (p : ℂ) : (∫ x in (0 : ℝ)..1, ξ2 x * p) = 0 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.d1 x) ((ctn h.d2).intervalIntegrable _ _),
    h.a1, h.b1, sub_zero, zero_mul]

/-- XV.13 の部品：首の配位での値をとる写像は、w も動かした拘束を全部みたす 0 でない状態 -/
theorem complex_neck (κ ν s : ℂ) {v0 : ℂ → ℂ} (v1 v2 : ℂ → ℂ) {X₀ : ℂ} (hV : v0 X₀ = 0) (p c : ℂ) :
    (∀ (G : Cw → ℂ) (ξ ξ1 ξ2 ξ3 : ℝ → ℂ), Tst ξ ξ1 ξ2 ξ3 →
      Tp s ξ ξ2 G (nk p c X₀) + U κ ν v0 v1 v2 ξ G (nk p c X₀) = 0 ∧ Tm s ξ ξ2 G (nk p c X₀) - U κ ν v0 v1 v2 ξ G (nk p c X₀) = 0) ∧
    (fun _ : Cw => (1 : ℂ)) (nk p c X₀) ≠ 0 := by
  have u : ∀ (G : Cw → ℂ) (ξ : ℝ → ℂ), U κ ν v0 v1 v2 ξ G (nk p c X₀) = 0 := fun G ξ => by
    unfold U nk cst
    simp [hV]
  refine ⟨fun G ξ ξ1 ξ2 ξ3 h => ?_, one_ne_zero⟩
  rw [u, add_zero, sub_zero]
  constructor
  · unfold Tp nk cst
    simp only [deriv_const', mul_zero, add_zero]
    rw [sec_zero h]
    simp
  · unfold Tm nk cst
    simp only [deriv_const', mul_zero, add_zero]
    rw [sec_zero h]
    simp

/-- 実際のポテンシャル e^{2ρ}(2X)^{−1/2}(−½ + ℓ²(1 − w w̄)²/(4X)) の係数（定義。q は定数の因子） -/
noncomputable def vk (l : ℝ) (q : ℂ) : Fin 3 → ℂ → ℂ :=
  ![V0 l q, fun X => q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (-2 * (l ^ 2 / (4 * X))),
    fun X => q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (l ^ 2 / (4 * X))]

/-- 三つの係数を合わせると (1 − u)² の形になる（u = w w̄） -/
theorem vk_sum (l : ℝ) (q X u : ℂ) : vk l q 0 X + vk l q 1 X * u + vk l q 2 X * u ^ 2
    = q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (-(1 / 2) + l ^ 2 * (1 - u) ^ 2 / (4 * X)) := by
  show V0 l q X + q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (-2 * (l ^ 2 / (4 * X))) * u
    + q * Complex.exp (-(1 / 2) * Complex.log (2 * X)) * (l ^ 2 / (4 * X)) * u ^ 2 = _
  unfold V0
  ring

/-- XV.13 の部品：複素の w も動かした、量子補正のない U で、首 r = ℓ（X = ℓ²/2、w = 0）は厳密な解 -/
theorem complex_neck_headline {l : ℝ} (hl : l ≠ 0) (κ ν s q p c : ℂ) :
    (∀ (G : Cw → ℂ) (ξ ξ1 ξ2 ξ3 : ℝ → ℂ), Tst ξ ξ1 ξ2 ξ3 →
      Tp s ξ ξ2 G (nk p c (l ^ 2 / 2)) + U κ ν (vk l q 0) (vk l q 1) (vk l q 2) ξ G (nk p c (l ^ 2 / 2)) = 0 ∧
        Tm s ξ ξ2 G (nk p c (l ^ 2 / 2)) - U κ ν (vk l q 0) (vk l q 1) (vk l q 2) ξ G (nk p c (l ^ 2 / 2)) = 0) ∧
    (fun _ : Cw => (1 : ℂ)) (nk p c (l ^ 2 / 2)) ≠ 0 := by
  refine complex_neck κ ν s _ _ ?_ p c
  have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  show V0 l q (l ^ 2 / 2) = 0
  unfold V0
  rw [show (-(1 / 2) + (l : ℂ) ^ 2 / (4 * (l ^ 2 / 2))) = 0 by field_simp; ring, mul_zero]

end CFT.ComplexNeck
