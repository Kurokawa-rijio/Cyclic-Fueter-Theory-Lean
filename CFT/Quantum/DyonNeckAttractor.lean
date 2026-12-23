/-
  鍵 K1（XI.5、後半）：dyon の首 AdS₂(L) × S²(h) の場の方程式を全部解く。

  首：N = ρ/L、A = L/ρ、R = h、W = 0、u = Eρ、φ = 一定（ρ > 0）。
  * Einstein の 16 成分・Yang–Mills の 12 成分・ディラトンの方程式がすべて成り立つ
      ⇔ E ≠ 0、e^{2φ} = p/q、h² = 2pq、L = h（p = l、q = l|Q|、Q = e^{−2φ}h²E）。
    有効ポテンシャル p²/x + q²x の最小点 x = p/q と最小値 2pq が、首のディラトンと半径の 2 乗になる。
  * この首では (h²E)² = 1。W のゆらぎの方程式は (ρ²w′)′ = (−1 − y²)w、y = h²E なので、
    有効質量は m²ℓ² = −1 − y² = −2 で、BF 限界 −1/4 を下回る。
    解 ρ^{−1/2}cos(ν log ρ)、ν² = 3/4 + y² は ρ → 0 で零点が集積する。
-/
import CFT.Quantum.DyonYangMills
import CFT.Unification.DyonHiggsQuantizationAssembly
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.DyonNeck

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.YMAnsatz Real Filter Topology Set

/-- 静的な計量 −N²dt² + A²dx² + R²dΩ² の Einstein テンソル（定義）。微分は `deriv` で取る -/
noncomputable def einG (N A R : ℝ → ℝ) (x s c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (diagMetric (sphH (N x) (A x) (R x) s)) (diagInv (sphH (N x) (A x) (R x) s))
    (sphJet (N x) (A x) (R x) s c 0 (deriv N x) 0 (deriv A x) 0 (deriv R x)
      0 0 (deriv (deriv N) x) 0 0 (deriv (deriv A) x) 0 0 (deriv (deriv R) x)).chr2
    (sphJet (N x) (A x) (R x) s c 0 (deriv N x) 0 (deriv A x) 0 (deriv R x)
      0 0 (deriv (deriv N) x) 0 0 (deriv (deriv A) x) 0 0 (deriv (deriv R) x)).dchr2

/-- ディラトンの応力 2∂_iφ∂_jφ − g_ij(∂φ)²（定義）。v = φ′ の値 -/
noncomputable def dilT (gm gi : Fin 4 → Fin 4 → ℝ) (v : ℝ) (i j : Fin 4) : ℝ :=
  2 * ((if i = 1 then v else 0) * (if j = 1 then v else 0)) - gm i j * (gi 1 1 * v ^ 2)

/-- 点 x での EYM–ディラトンの場の方程式の全部（定義）：Yang–Mills 12 成分、ディラトン、
    Einstein 16 成分 G_ij = 2l²e^{−2φ}T_ij + 2∂_iφ∂_jφ − g_ij(∂φ)²。l² = 4πG/g² -/
def FieldEqs (l : ℝ) (N A R W u f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ θ, sin θ ≠ 0 → ∀ a j, ymRes N A R W u f x θ a j = 0) ∧ DilEq l N A R W u f x ∧
  ∀ θ, sin θ ≠ 0 → ∀ i j, einG N A R x (sin θ) (cos θ) i j
    = 2 * l ^ 2 * exp (-(2 * f x))
        * ymT (diagMetric (sphH (N x) (A x) (R x) (sin θ))) (diagInv (sphH (N x) (A x) (R x) (sin θ)))
            (dyF (W x) (deriv W x) (u x) (deriv u x) (sin θ) (cos θ)) i j
      + dilT (diagMetric (sphH (N x) (A x) (R x) (sin θ))) (diagInv (sphH (N x) (A x) (R x) (sin θ)))
          (deriv f x) i j

/-- dyon の首がすべての ρ > 0 で場の方程式をみたすこと（定義）。
    N = ρ/L、A = L/ρ、R = h、W = 0、u = Eρ、φ = 一定 -/
def NeckSolves (l L h E φ : ℝ) : Prop :=
  ∀ ρ, 0 < ρ → FieldEqs l (fun y => y / L) (fun y => L / y) (fun _ => h) (fun _ => 0)
    (fun y => E * y) (fun _ => φ) ρ

/-! ### 首の計量 -/

/-- 補題（軽）：N = ρ/L の微分 -/
theorem deriv_lapse (L : ℝ) : deriv (fun y : ℝ => y / L) = fun _ => 1 / L := by
  funext y
  exact ((hasDerivAt_id' y).div_const L).deriv

/-- 補題（軽）：A = L/ρ の微分 -/
theorem deriv_radial (L : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (fun y : ℝ => L / y) ρ = -(L / ρ ^ 2) := by
  have h := (hasDerivAt_inv hρ).const_mul L
  have hf : (fun y : ℝ => L / y) = fun y => L * y⁻¹ := by funext y; exact div_eq_mul_inv _ _
  rw [hf, h.deriv, div_eq_mul_inv]
  ring1

/-- 補題（中）：R が一定のときの `einSph` の表 -/
theorem einSph_const (N A R s c N1 A1 N2 A2 : ℝ) :
    einSph N A R s c 0 N1 0 A1 0 0 0 0 N2 0 0 A2 0 0 0
      = ![![A ^ 3 * N ^ 2 / (A ^ 3 * R ^ 2), 0, 0, 0],
          ![0, -(A ^ 2 * N ^ 3) / (N ^ 3 * R ^ 2), 0, 0],
          ![0, 0, R ^ 2 * (A * N ^ 2 * N2 - A1 * N ^ 2 * N1) / (A ^ 3 * N ^ 3), 0],
          ![0, 0, 0, s ^ 2 * (R ^ 2 * (A * N ^ 2 * N2 - A1 * N ^ 2 * N1) / (A ^ 3 * N ^ 3))]] := by
  have h00 : (A ^ 3 * N ^ 2 + A ^ 3 * 0 ^ 2 + 2 * A ^ 2 * 0 * R * 0 - 2 * A * N ^ 2 * R * 0
      - A * N ^ 2 * 0 ^ 2 + 2 * A1 * N ^ 2 * R * 0) / (A ^ 3 * R ^ 2)
      = A ^ 3 * N ^ 2 / (A ^ 3 * R ^ 2) := by ring1
  have h01 : -2 * (A * N * 0 - A * N1 * 0 - 0 * N * 0) / (A * N * R) = 0 := by ring1
  have h11 : -(A ^ 2 * N ^ 3 + 2 * A ^ 2 * N * R * 0 + A ^ 2 * N * 0 ^ 2
      - 2 * A ^ 2 * 0 * R * 0 - N ^ 3 * 0 ^ 2 - 2 * N ^ 2 * N1 * R * 0) / (N ^ 3 * R ^ 2)
      = -(A ^ 2 * N ^ 3) / (N ^ 3 * R ^ 2) := by ring1
  have h22 : -R * (A ^ 3 * N * 0 - A ^ 3 * 0 * 0 + A ^ 2 * 0 * N * 0 - A ^ 2 * 0 * 0 * R
      + A ^ 2 * 0 * N * R - A * N ^ 3 * 0 - A * N ^ 2 * N1 * 0 - A * N ^ 2 * N2 * R
      + A1 * N ^ 3 * 0 + A1 * N ^ 2 * N1 * R) / (A ^ 3 * N ^ 3)
      = R ^ 2 * (A * N ^ 2 * N2 - A1 * N ^ 2 * N1) / (A ^ 3 * N ^ 3) := by ring1
  have h33 := congrArg (fun z => s ^ 2 * z) h22
  have hz : (0 : ℝ) = 0 := rfl
  funext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, hz, hz, h01, h11, hz, hz, hz, hz, h22, hz, hz, hz, hz, h33]

/-- 計算（中）：首 AdS₂(L) × S²(h) の Einstein テンソルは diag(N²/h², −A²/h², h²/L², h² sin²θ/L²)。
    仮定：L, h, ρ, sin θ ≠ 0 -/
theorem einG_neck {L h ρ s : ℝ} (c : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) (hρ : ρ ≠ 0) (hs : s ≠ 0) :
    einG (fun y => y / L) (fun y => L / y) (fun _ => h) ρ s c
      = ![![(ρ / L) ^ 2 / h ^ 2, 0, 0, 0], ![0, -(L / ρ) ^ 2 / h ^ 2, 0, 0],
          ![0, 0, h ^ 2 / L ^ 2, 0], ![0, 0, 0, h ^ 2 * s ^ 2 / L ^ 2]] := by
  have hN : ρ / L ≠ 0 := div_ne_zero hρ hL
  have hA : L / ρ ≠ 0 := div_ne_zero hL hρ
  have hR1 : deriv (fun _ : ℝ => h) = fun _ => 0 := by funext y; exact deriv_const y h
  have hR2 : deriv (deriv (fun _ : ℝ => h)) ρ = 0 := by rw [hR1]; exact deriv_const ρ 0
  have hN2 : deriv (deriv (fun y : ℝ => y / L)) ρ = 0 := by rw [deriv_lapse]; exact deriv_const ρ _
  have hR1' : deriv (fun _ : ℝ => h) ρ = 0 := deriv_const ρ h
  have hN1 : deriv (fun y : ℝ => y / L) ρ = 1 / L := by rw [deriv_lapse]
  unfold einG
  rw [hR2, hN2, hR1', hN1, deriv_radial L hρ]
  rw [einsteinOf_sphJet (hN := hN) (hA := hA) (hR := hh) (hs := hs), einSph_const]
  have k0 : (L / ρ) ^ 3 * (ρ / L) ^ 2 / ((L / ρ) ^ 3 * h ^ 2) = (ρ / L) ^ 2 / h ^ 2 :=
    mul_div_mul_left _ _ (pow_ne_zero 3 hA)
  have k1 : -((L / ρ) ^ 2 * (ρ / L) ^ 3) / ((ρ / L) ^ 3 * h ^ 2) = -(L / ρ) ^ 2 / h ^ 2 := by
    rw [mul_comm ((L / ρ) ^ 2), ← mul_neg, mul_div_mul_left _ _ (pow_ne_zero 3 hN)]
  have k2 : h ^ 2 * (L / ρ * (ρ / L) ^ 2 * 0 - -(L / ρ ^ 2) * (ρ / L) ^ 2 * (1 / L))
      / ((L / ρ) ^ 3 * (ρ / L) ^ 3) = h ^ 2 / L ^ 2 := by
    have e : (L / ρ) ^ 3 * (ρ / L) ^ 3 = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm ρ L, div_self (mul_ne_zero hL hρ), one_pow]
    rw [e, div_one]
    field_simp
    ring1
  have k3 : s ^ 2 * (h ^ 2 * (L / ρ * (ρ / L) ^ 2 * 0 - -(L / ρ ^ 2) * (ρ / L) ^ 2 * (1 / L))
      / ((L / ρ) ^ 3 * (ρ / L) ^ 3)) = h ^ 2 * s ^ 2 / L ^ 2 := by
    rw [k2]; ring1
  have hz : (0 : ℝ) = 0 := rfl
  funext i j
  fin_cases i <;> fin_cases j
  exacts [k0, hz, hz, hz, hz, k1, hz, hz, hz, hz, k2, hz, hz, hz, hz, k3]

/-! ### 首の方程式 -/

/-- 補題（軽）：首では電荷の密度 `pU` は ρ によらず Q = e^{−2φ}h²E。仮定：L, ρ ≠ 0 -/
theorem pU_neck (L h E φ : ℝ) (hL : L ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) :
    pU (fun y => y / L) (fun y => L / y) (fun _ => h) (fun y => E * y) (fun _ => φ) ρ
      = exp (-(2 * φ)) * h ^ 2 * E := by
  have hu : deriv (fun y : ℝ => E * y) ρ = E := by
    rw [((hasDerivAt_id' ρ).const_mul E).deriv, mul_one]
  have e : ρ / L * (L / ρ) = 1 := by
    rw [div_mul_div_comm, mul_comm ρ L, div_self (mul_ne_zero hL hρ)]
  show exp (-(2 * φ)) * h ^ 2 * deriv (fun y : ℝ => E * y) ρ / (ρ / L * (L / ρ)) = _
  rw [hu, e, div_one]

/-- 補題（中）：首（W = 0、u = Eρ）では Yang–Mills の 12 成分はいつも成り立つ。仮定：L, h ≠ 0、ρ > 0 -/
theorem ym_neck (L h E φ : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ θ, sin θ ≠ 0 → ∀ a j, ymRes (fun y => y / L) (fun y => L / y) (fun _ => h) (fun _ => 0)
      (fun y => E * y) (fun _ => φ) ρ θ a j = 0 := by
  refine (ym_iff isOpen_Ioi (S := Ioi 0) (fun _ => 0) (fun y => E * y) (fun _ => φ)
    (fun y hy => div_ne_zero (ne_of_gt hy) hL) (fun y hy => div_ne_zero hL (ne_of_gt hy))
    (fun y _ => hh) hρ).2 ⟨?_, ?_⟩
  · have hp : pW (fun y => y / L) (fun y => L / y) (fun _ => 0) (fun _ => φ) = fun _ => 0 := by
      funext y
      have : deriv (fun _ : ℝ => (0 : ℝ)) y = 0 := deriv_const y 0
      simp only [pW, this, mul_zero, zero_div]
    have hd : deriv (fun _ : ℝ => (0 : ℝ)) ρ = 0 := deriv_const ρ 0
    unfold resW
    rw [hp, hd]
    ring1
  · have hev : pU (fun y => y / L) (fun y => L / y) (fun _ => h) (fun y => E * y) (fun _ => φ)
        =ᶠ[𝓝 ρ] fun _ => exp (-(2 * φ)) * h ^ 2 * E := by
      filter_upwards [Ioi_mem_nhds hρ] with y hy
      exact pU_neck L h E φ hL (ne_of_gt hy)
    unfold resU
    rw [hev.deriv_eq, deriv_const]
    ring1

/-- 計算（中）：首でのディラトンの方程式 ⇔ (lQ)²x = l²/x（V の停留点）。仮定：L, h ≠ 0、ρ > 0 -/
theorem dil_neck (l L h E φ : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    DilEq l (fun y => y / L) (fun y => L / y) (fun _ => h) (fun _ => 0) (fun y => E * y) (fun _ => φ) ρ
      ↔ (l * (exp (-(2 * φ)) * h ^ 2 * E)) ^ 2 * exp (2 * φ) - l ^ 2 / exp (2 * φ) = 0 := by
  have hρ' := hρ.ne'
  refine (dilaton_effective_potential l (exp (-(2 * φ)) * h ^ 2 * E) (N := fun y => y / L)
    (A := fun y => L / y) (R := fun _ => h) (W := fun _ => 0) (u := fun y => E * y) (f := fun _ => φ)
    (x := ρ) (div_ne_zero hρ' hL) (div_ne_zero hL hρ') hh rfl
    (deriv_const ρ 0) (pU_neck L h E φ hL hρ')).trans ?_
  show (deriv (fun y : ℝ => y / L * h ^ 2 / (L / y) * deriv (fun _ : ℝ => φ) y) ρ
    = ρ / L * (L / ρ) / (2 * h ^ 2)
      * deriv (Veff l (l * (exp (-(2 * φ)) * h ^ 2 * E))) φ) ↔ _
  have h0 : (fun y : ℝ => y / L * h ^ 2 / (L / y) * deriv (fun _ : ℝ => φ) y) = fun _ => 0 := by
    funext y
    rw [deriv_const, mul_zero]
  have e : ρ / L * (L / ρ) = 1 := by
    rw [div_mul_div_comm, mul_comm ρ L, div_self (mul_ne_zero hL hρ')]
  rw [h0, deriv_const]
  rw [e, (Veff_deriv _ _ _).deriv]
  have hc : 1 / (2 * h ^ 2) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh))
  constructor
  · intro h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hc)).resolve_left two_ne_zero
  · intro h1
    rw [h1, mul_zero, mul_zero]

/-- 計算（重）：首での Einstein の 16 成分 ⇔ h² = V、L² = h²（V は有効ポテンシャルの値）。
    仮定：L, h ≠ 0、ρ > 0 -/
theorem ein_neck (l L h E φ : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ θ, sin θ ≠ 0 → ∀ i j, einG (fun y => y / L) (fun y => L / y) (fun _ => h) ρ (sin θ) (cos θ) i j
      = 2 * l ^ 2 * exp (-(2 * φ))
          * ymT (diagMetric (sphH (ρ / L) (L / ρ) h (sin θ))) (diagInv (sphH (ρ / L) (L / ρ) h (sin θ)))
              (dyF 0 (deriv (fun _ : ℝ => (0 : ℝ)) ρ) (E * ρ) (deriv (fun y : ℝ => E * y) ρ)
                (sin θ) (cos θ)) i j
        + dilT (diagMetric (sphH (ρ / L) (L / ρ) h (sin θ))) (diagInv (sphH (ρ / L) (L / ρ) h (sin θ)))
            (deriv (fun _ : ℝ => φ) ρ) i j)
      ↔ h ^ 2 = Veff l (l * (exp (-(2 * φ)) * h ^ 2 * E)) φ ∧ L ^ 2 = h ^ 2 := by
  have hρ' := hρ.ne'
  have hN : ρ / L ≠ 0 := div_ne_zero hρ' hL
  have hA : L / ρ ≠ 0 := div_ne_zero hL hρ'
  have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) ρ = 0 := deriv_const ρ 0
  have hdφ : deriv (fun _ : ℝ => φ) ρ = 0 := deriv_const ρ φ
  have hT0 : ∀ gm gi : Fin 4 → Fin 4 → ℝ, ∀ i j, dilT gm gi 0 i j = 0 := by
    intro gm gi i j
    unfold dilT
    rw [ite_self, ite_self]
    ring1
  have hQ := pU_neck L h E φ hL hρ'
  have hQ' : exp (-(2 * φ)) * h ^ 2 * deriv (fun y : ℝ => E * y) ρ / (ρ / L * (L / ρ))
      = exp (-(2 * φ)) * h ^ 2 * E := hQ
  rw [hd0, hdφ]
  have hV : ∀ θ, sin θ ≠ 0 → ∀ i j, 2 * l ^ 2 * exp (-(2 * φ))
      * ymT (diagMetric (sphH (ρ / L) (L / ρ) h (sin θ))) (diagInv (sphH (ρ / L) (L / ρ) h (sin θ)))
          (dyF 0 0 (E * ρ) (deriv (fun y : ℝ => E * y) ρ) (sin θ) (cos θ)) i j
      = Veff l (l * (exp (-(2 * φ)) * h ^ 2 * E)) φ / h ^ 4
        * (![![(ρ / L) ^ 2, 0, 0, 0], ![0, -(L / ρ) ^ 2, 0, 0], ![0, 0, h ^ 2, 0],
            ![0, 0, 0, h ^ 2 * sin θ ^ 2]] : Fin 4 → Fin 4 → ℝ) i j := fun θ hθ i j =>
    source_effective_potential l _ (ρ / L) (L / ρ) h φ (E * ρ) _ (sin θ) (cos θ) hN hA hh hθ hQ' i j
  generalize Veff l (l * (exp (-(2 * φ)) * h ^ 2 * E)) φ = V at hV ⊢
  have red : ∀ θ, sin θ ≠ 0 → ∀ i j,
      (einG (fun y => y / L) (fun y => L / y) (fun _ => h) ρ (sin θ) (cos θ) i j
        = 2 * l ^ 2 * exp (-(2 * φ))
            * ymT (diagMetric (sphH (ρ / L) (L / ρ) h (sin θ))) (diagInv (sphH (ρ / L) (L / ρ) h (sin θ)))
                (dyF 0 0 (E * ρ) (deriv (fun y : ℝ => E * y) ρ) (sin θ) (cos θ)) i j
          + dilT (diagMetric (sphH (ρ / L) (L / ρ) h (sin θ))) (diagInv (sphH (ρ / L) (L / ρ) h (sin θ)))
              0 i j) ↔
      (![![(ρ / L) ^ 2 / h ^ 2, 0, 0, 0], ![0, -(L / ρ) ^ 2 / h ^ 2, 0, 0],
          ![0, 0, h ^ 2 / L ^ 2, 0], ![0, 0, 0, h ^ 2 * sin θ ^ 2 / L ^ 2]] : Fin 4 → Fin 4 → ℝ) i j
        = V / h ^ 4 * (![![(ρ / L) ^ 2, 0, 0, 0], ![0, -(L / ρ) ^ 2, 0, 0], ![0, 0, h ^ 2, 0],
            ![0, 0, 0, h ^ 2 * sin θ ^ 2]] : Fin 4 → Fin 4 → ℝ) i j := by
    intro θ hθ i j
    rw [einG_neck (cos θ) hL hh hρ' hθ, hV θ hθ i j, hT0, add_zero]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  constructor
  · intro H
    have h2 : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
    have a0 : (ρ / L) ^ 2 / h ^ 2 = V / h ^ 4 * (ρ / L) ^ 2 := (red _ h2 0 0).1 (H _ h2 0 0)
    have a2 : h ^ 2 / L ^ 2 = V / h ^ 4 * h ^ 2 := (red _ h2 2 2).1 (H _ h2 2 2)
    rw [div_mul_eq_mul_div, div_eq_div_iff hh2 hh4] at a0
    rw [div_mul_eq_mul_div, div_eq_div_iff hL2 hh4] at a2
    have e1 : h ^ 2 = V := by
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hN) hh2) ?_
      linear_combination a0
    refine ⟨e1, mul_left_cancel₀ hh4 ?_⟩
    linear_combination -a2 + h ^ 2 * L ^ 2 * e1
  · rintro ⟨e1, e2⟩ θ hθ i j
    refine (red θ hθ i j).2 ?_
    rw [← e1, e2]
    have c : h ^ 2 / h ^ 4 = 1 / h ^ 2 := by
      rw [div_eq_div_iff hh4 hh2]; ring1
    rw [c]
    have z : (0 : ℝ) = 1 / h ^ 2 * 0 := (mul_zero _).symm
    have k : ∀ g : ℝ, g / h ^ 2 = 1 / h ^ 2 * g := fun g => by ring1
    fin_cases i <;> fin_cases j
    exacts [k _, z, z, z, z, k _, z, z, z, z, k _, z, z, z, z, k _]

/-- 補題（中）：V の停留の式 ⇔ |Q|x = 1。仮定：l, x > 0 -/
theorem stationary_iff (l X Q : ℝ) (hl : 0 < l) (hX : 0 < X) :
    (l * Q) ^ 2 * X - l ^ 2 / X = 0 ↔ |Q| * X = 1 := by
  have hq : |Q| ^ 2 = Q ^ 2 := sq_abs Q
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have hpos : 0 < |Q| * X + 1 := by positivity
  have e : ((l * Q) ^ 2 * X - l ^ 2 / X) * X = l ^ 2 * ((|Q| * X - 1) * (|Q| * X + 1)) := by
    have : l ^ 2 / X * X = l ^ 2 := div_mul_cancel₀ _ hX.ne'
    linear_combination -this - l ^ 2 * X ^ 2 * hq
  constructor
  · intro h
    rw [h, zero_mul] at e
    have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hl2)).resolve_right hpos.ne'
    linarith
  · intro h
    rw [h, sub_self, zero_mul, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right hX.ne'

/-- 補題（軽）：|Q|x = 1 なら V = 2l·(l|Q|)。仮定：x > 0 -/
theorem Veff_at_stationary (l φ Q : ℝ) (h : |Q| * exp (2 * φ) = 1) :
    Veff l (l * Q) φ = 2 * l * (l * |Q|) := by
  have hX := exp_pos (2 * φ)
  have hq : |Q| ^ 2 = Q ^ 2 := sq_abs Q
  have e : l ^ 2 / exp (2 * φ) = l ^ 2 * |Q| := by
    rw [div_eq_iff hX.ne']; linear_combination -(l ^ 2) * h
  unfold Veff
  rw [e]
  linear_combination -(l ^ 2 * exp (2 * φ)) * hq + l ^ 2 * |Q| * h

/-- 首の分類（定理・重）：dyon の首が場の方程式を全部みたす ⇔ E ≠ 0、x = e^{2φ} = p/q、h² = 2pq、L = h。
    p = l、q = l|Q|、Q = e^{−2φ}h²E。有効ポテンシャルの最小点と最小値が、首のディラトンと半径の 2 乗。
    仮定：l, L, h > 0 -/
theorem neck_iff (l L h E φ : ℝ) (hl : 0 < l) (hL : 0 < L) (hh : 0 < h) :
    NeckSolves l L h E φ ↔
      E ≠ 0 ∧ exp (2 * φ) = l / (l * |exp (-(2 * φ)) * h ^ 2 * E|) ∧
        h ^ 2 = 2 * l * (l * |exp (-(2 * φ)) * h ^ 2 * E|) ∧ L = h := by
  have hX := exp_pos (2 * φ)
  have hfull : NeckSolves l L h E φ ↔
      |exp (-(2 * φ)) * h ^ 2 * E| * exp (2 * φ) = 1 ∧
        h ^ 2 = Veff l (l * (exp (-(2 * φ)) * h ^ 2 * E)) φ ∧ L ^ 2 = h ^ 2 := by
    constructor
    · intro H
      obtain ⟨_, hd, he⟩ := H 1 one_pos
      exact ⟨(stationary_iff l _ _ hl hX).1 ((dil_neck l L h E φ hL.ne' hh.ne' one_pos).1 hd),
        (ein_neck l L h E φ hL.ne' hh.ne' one_pos).1 he⟩
    · rintro ⟨h1, h2⟩ ρ hρ
      exact ⟨ym_neck L h E φ hL.ne' hh.ne' hρ,
        (dil_neck l L h E φ hL.ne' hh.ne' hρ).2 ((stationary_iff l _ _ hl hX).2 h1),
        (ein_neck l L h E φ hL.ne' hh.ne' hρ).2 h2⟩
  rw [hfull]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hQ : exp (-(2 * φ)) * h ^ 2 * E ≠ 0 := by
      intro h0
      rw [h0, abs_zero, zero_mul] at h1
      exact zero_ne_one h1
    have hq : 0 < l * |exp (-(2 * φ)) * h ^ 2 * E| := mul_pos hl (abs_pos.2 hQ)
    refine ⟨right_ne_zero_of_mul hQ, ?_, ?_, ?_⟩
    · rw [eq_div_iff hq.ne']; linear_combination l * h1
    · exact h2.trans (Veff_at_stationary l φ _ h1)
    · have e : (L - h) * (L + h) = 0 := by linear_combination h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (add_pos hL hh).ne')
  · rintro ⟨h0, h1, h2, h3⟩
    have hQ : exp (-(2 * φ)) * h ^ 2 * E ≠ 0 :=
      mul_ne_zero (mul_ne_zero (exp_pos _).ne' (pow_ne_zero 2 hh.ne')) h0
    have hq : 0 < l * |exp (-(2 * φ)) * h ^ 2 * E| := mul_pos hl (abs_pos.2 hQ)
    have h4 : |exp (-(2 * φ)) * h ^ 2 * E| * exp (2 * φ) = 1 := by
      rw [eq_div_iff hq.ne'] at h1
      refine mul_left_cancel₀ hl.ne' ?_
      linear_combination h1
    exact ⟨h4, by rw [Veff_at_stationary l φ _ h4]; exact h2, by rw [h3]⟩

/-- 首の電場（定理・中）：場の方程式をみたす dyon の首では (h²E)² = 1。仮定：l, L, h > 0 -/
theorem neck_field_unit (l L h E φ : ℝ) (hl : 0 < l) (hL : 0 < L) (hh : 0 < h)
    (H : NeckSolves l L h E φ) : (h ^ 2 * E) ^ 2 = 1 := by
  obtain ⟨_, hd, _⟩ := H 1 one_pos
  have h1 := (stationary_iff l _ _ hl (exp_pos _)).1 ((dil_neck l L h E φ hL.ne' hh.ne' one_pos).1 hd)
  have e : exp (-(2 * φ)) * exp (2 * φ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hq : |exp (-(2 * φ)) * h ^ 2 * E| ^ 2 = (exp (-(2 * φ)) * h ^ 2 * E) ^ 2 := sq_abs _
  have h2 : |exp (-(2 * φ)) * h ^ 2 * E| ^ 2 * exp (2 * φ) ^ 2 = 1 := by
    rw [← mul_pow, h1, one_pow]
  rw [hq] at h2
  have e2 : (h ^ 2 * E) ^ 2 = (exp (-(2 * φ)) * h ^ 2 * E) ^ 2 * exp (2 * φ) ^ 2 := by
    have : (exp (-(2 * φ)) * exp (2 * φ)) ^ 2 = 1 := by rw [e, one_pow]
    linear_combination -((h ^ 2 * E) ^ 2) * this
  rw [e2, h2]

/-! ### W のゆらぎ -/

/-- W の方程式の線形化（定理・中）：首の上で W = εw と置くと、W の方程式の左辺はちょうど
    (e^{−2φ}/h²)(ε[(ρ²w′)′ + (1 + y²)w] − ε³w³)、y = h²E。1 次の部分が (ρ²w′)′ = (−1 − y²)w。
    仮定：h ≠ 0、ρ > 0 -/
theorem W_linearized (h E φ ε : ℝ) (hh : h ≠ 0) (w : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    resW (fun y => y / h) (fun y => h / y) (fun _ => h) (fun y => ε * w y) (fun y => E * y)
        (fun _ => φ) ρ
      = exp (-(2 * φ)) / h ^ 2
        * (ε * (deriv (fun y => y ^ 2 * deriv w y) ρ + (1 + (h ^ 2 * E) ^ 2) * w ρ)
            - ε ^ 3 * w ρ ^ 3) := by
  have hρ' := hρ.ne'
  have hev : pW (fun y => y / h) (fun y => h / y) (fun y => ε * w y) (fun _ => φ)
      =ᶠ[𝓝 ρ] fun y => exp (-(2 * φ)) / h ^ 2 * ε * (y ^ 2 * deriv w y) := by
    filter_upwards [Ioi_mem_nhds hρ] with y hy
    have hy' : y ≠ 0 := ne_of_gt hy
    show exp (-(2 * φ)) * (y / h) * deriv (fun z => ε * w z) y / (h / y) = _
    rw [deriv_const_mul_field]
    field_simp
    ring1
  unfold resW
  rw [hev.deriv_eq, deriv_const_mul_field]
  beta_reduce
  generalize deriv (fun y => y ^ 2 * deriv w y) ρ = D
  generalize w ρ = v
  field_simp
  ring1

/-- 振動する解（定義）：ρ^{−1/2}cos(ν log ρ) -/
noncomputable def osc (ν ρ : ℝ) : ℝ := (√ρ)⁻¹ * cos (ν * log ρ)

/-- 計算（中）：ρ > 0 で osc′ = −(½cos + ν sin)/(ρ√ρ) を ρ² 倍した形 -/
theorem osc_deriv (ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 * deriv (osc ν) ρ
      = √ρ * (-(1 / 2) * cos (ν * log ρ) + -ν * sin (ν * log ρ)) := by
  have hs : 0 < √ρ := sqrt_pos.2 hρ
  have hsq : √ρ ^ 2 = ρ := sq_sqrt hρ.le
  have hl : HasDerivAt (fun y => ν * log y) (ν * ρ⁻¹) ρ := (hasDerivAt_log hρ.ne').const_mul ν
  have h1 := ((hasDerivAt_sqrt hρ.ne').inv hs.ne').mul hl.cos
  have h2 : deriv (osc ν) ρ = -(1 / (2 * √ρ)) / √ρ ^ 2 * cos (ν * log ρ)
      + (√ρ)⁻¹ * (-sin (ν * log ρ) * (ν * ρ⁻¹)) := h1.deriv
  rw [h2]
  generalize cos (ν * log ρ) = C
  generalize sin (ν * log ρ) = S
  generalize √ρ = r at hs hsq
  subst hsq
  have := hs.ne'
  field_simp
  ring1

/-- 計算（中）：(ρ²osc′)′ = −(¼ + ν²)osc。仮定：ρ > 0 -/
theorem osc_solves (ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (fun y => y ^ 2 * deriv (osc ν) y) ρ = -(1 / 4 + ν ^ 2) * osc ν ρ := by
  have hs : 0 < √ρ := sqrt_pos.2 hρ
  have hsq : √ρ ^ 2 = ρ := sq_sqrt hρ.le
  have hev : (fun y => y ^ 2 * deriv (osc ν) y) =ᶠ[𝓝 ρ]
      fun y => √y * (-(1 / 2) * cos (ν * log y) + -ν * sin (ν * log y)) := by
    filter_upwards [Ioi_mem_nhds hρ] with y hy
    exact osc_deriv ν hy
  have hl : HasDerivAt (fun y => ν * log y) (ν * ρ⁻¹) ρ := (hasDerivAt_log hρ.ne').const_mul ν
  have h1 := (hasDerivAt_sqrt hρ.ne').mul
    ((hl.cos.const_mul (-(1 / 2))).add (hl.sin.const_mul (-ν)))
  have h2 : deriv (fun y => √y * (-(1 / 2) * cos (ν * log y) + -ν * sin (ν * log y))) ρ
      = 1 / (2 * √ρ) * (-(1 / 2) * cos (ν * log ρ) + -ν * sin (ν * log ρ))
        + √ρ * (-(1 / 2) * (-sin (ν * log ρ) * (ν * ρ⁻¹)) + -ν * (cos (ν * log ρ) * (ν * ρ⁻¹))) :=
    h1.deriv
  rw [hev.deriv_eq, h2]
  unfold osc
  generalize cos (ν * log ρ) = C
  generalize sin (ν * log ρ) = S
  generalize √ρ = r at hs hsq
  subst hsq
  have := hs.ne'
  field_simp
  ring1

/-- 補題（中）：ν > 0 なら osc の零点は ρ → 0 に集積する -/
theorem osc_zeros (ν : ℝ) (hν : 0 < ν) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ, 0 < ρ ∧ ρ < δ ∧ osc ν ρ = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-(log δ) * ν / π)
  have hπ := pi_pos
  have h1 : -(log δ) * ν < n * π := by rwa [div_lt_iff₀ hπ] at hn
  refine ⟨exp (-((2 * n + 1) * π / 2) / ν), exp_pos _, ?_, ?_⟩
  · rw [← lt_log_iff_exp_lt hδ, div_lt_iff₀ hν]
    linarith
  · unfold osc
    have e : ν * (-((2 * (n : ℝ) + 1) * π / 2) / ν) = -((2 * n + 1) * π / 2) :=
      mul_div_cancel₀ _ hν.ne'
    rw [log_exp, e, cos_neg]
    have hc : cos ((2 * (n : ℝ) + 1) * π / 2) = 0 := by
      rw [cos_eq_zero_iff]
      exact ⟨n, by push_cast; ring1⟩
    rw [hc, mul_zero]

/-- BF 限界の破れ（定理・中）：y が何であっても m² = −1 − y² は −1/4 より小さい。
    べき ρ^s の指数の式 s(s + 1) = m² は実数解をもたず、ν = √(3/4 + y²) の振動する解があり、
    その零点は ρ → 0 に集積する -/
theorem bf_violated (y : ℝ) :
    -1 - y ^ 2 < -1 / 4 ∧ (∀ s : ℝ, s * (s + 1) ≠ -1 - y ^ 2) ∧
    (∀ ρ, 0 < ρ → deriv (fun z => z ^ 2 * deriv (osc √(3 / 4 + y ^ 2)) z) ρ
      = (-1 - y ^ 2) * osc √(3 / 4 + y ^ 2) ρ) ∧
    ∀ δ, 0 < δ → ∃ ρ, 0 < ρ ∧ ρ < δ ∧ osc √(3 / 4 + y ^ 2) ρ = 0 := by
  have hp : 0 < 3 / 4 + y ^ 2 := by positivity
  refine ⟨CFT.RR.rr_dyon_bf y, fun s hs => ?_, fun ρ hρ => ?_, osc_zeros _ (sqrt_pos.2 hp)⟩
  · have h1 := sq_nonneg (s + 1 / 2)
    have h2 := sq_nonneg y
    have e : (s + 1 / 2) ^ 2 = s * (s + 1) + 1 / 4 := by ring1
    linarith
  · rw [osc_solves _ hρ, sq_sqrt hp.le]
    ring1

/-- XI.5 の組立て（定理・重）：p, q > 0（p = l）に対して
    (1) V = p²/x + q²x は x > 0 で 2pq 以上、等号は x = p/q だけ。
    (2) dyon の首 AdS₂(L) × S²(h) が場の方程式を全部みたす ⇔ x = p/q、h² = 2pq、L = h（電荷は l|Q|）。
    (3) そのような首が実際にある：E = 1/h²。電荷は q、(h²E)² = 1。
    (4) その首の W のゆらぎは (ρ²w′)′ = (−1 − y²)w、y = h²E。m²ℓ² = −1 − y² = −2 < −1/4 で、
        BF 限界の破れは残る（増大するモードは示していない。`bf_violated`：実の指数がなく、振動する解の零点が集積する）。
    (5) l²E·B = x·pq/h⁴ = 1/(4q²) ≠ 0。
    V がディラトンの方程式と応力から出ることは `dilaton_effective_potential`・`source_effective_potential`、
    Yang–Mills の 12 成分の計算は `ym_iff`。仮定：l, q > 0 -/
theorem xi5_headline (l q : ℝ) (hl : 0 < l) (hq : 0 < q) :
    (∀ X, 0 < X → 2 * l * q ≤ l ^ 2 / X + q ^ 2 * X ∧
      (l ^ 2 / X + q ^ 2 * X = 2 * l * q ↔ X = l / q)) ∧
    (∀ L h E φ, 0 < L → 0 < h → (NeckSolves l L h E φ ↔
      E ≠ 0 ∧ exp (2 * φ) = l / (l * |exp (-(2 * φ)) * h ^ 2 * E|) ∧
        h ^ 2 = 2 * l * (l * |exp (-(2 * φ)) * h ^ 2 * E|) ∧ L = h)) ∧
    (∀ L h E φ, 0 < L → 0 < h → NeckSolves l L h E φ → -1 - (h ^ 2 * E) ^ 2 = -2) ∧
    ∃ h E φ, 0 < h ∧ NeckSolves l h h E φ ∧ l * (exp (-(2 * φ)) * h ^ 2 * E) = q ∧
      exp (2 * φ) = l / q ∧ h ^ 2 = 2 * l * q ∧
      -1 - (h ^ 2 * E) ^ 2 = -2 ∧ (-2 : ℝ) < -1 / 4 ∧
      (∀ (w : ℝ → ℝ) (ε ρ : ℝ), 0 < ρ →
        resW (fun y => y / h) (fun y => h / y) (fun _ => h) (fun y => ε * w y) (fun y => E * y)
            (fun _ => φ) ρ
          = exp (-(2 * φ)) / h ^ 2
            * (ε * (deriv (fun y => y ^ 2 * deriv w y) ρ - (-1 - (h ^ 2 * E) ^ 2) * w ρ)
                - ε ^ 3 * w ρ ^ 3)) ∧
      (∀ ρ θ, 0 < ρ → sin θ ≠ 0 →
        l ^ 2 * (pontryagin (dyF 0 0 (E * ρ) E (sin θ) (cos θ))
            / (ρ / h * (h / ρ) * h ^ 2 * sin θ)) = exp (2 * φ) * (l * q / h ^ 4) ∧
        exp (2 * φ) * (l * q / h ^ 4) = 1 / (4 * q ^ 2) ∧ 1 / (4 * q ^ 2) ≠ 0) := by
  have hun : ∀ L h E φ, 0 < L → 0 < h → NeckSolves l L h E φ → -1 - (h ^ 2 * E) ^ 2 = -2 := by
    intro L h E φ hL hh H
    rw [neck_field_unit l L h E φ hl hL hh H]; norm_num
  refine ⟨fun X hX => CFT.OC.oc_attractor l q X hq hX,
    fun L h E φ hL hh => neck_iff l L h E φ hl hL hh, hun, ?_⟩
  have hlq : 0 < 2 * l * q := by positivity
  have hh : 0 < √(2 * l * q) := sqrt_pos.2 hlq
  have hh2 : √(2 * l * q) ^ 2 = 2 * l * q := sq_sqrt hlq.le
  have hdiv : 0 < l / q := div_pos hl hq
  have hX : exp (2 * (log (l / q) / 2)) = l / q := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log hdiv]
  have hXi : exp (-(2 * (log (l / q) / 2))) = q / l := by rw [exp_neg, hX, inv_div]
  have hl' := hl.ne'
  have hq' := hq.ne'
  generalize √(2 * l * q) = h at hh hh2
  generalize log (l / q) / 2 = φ at hX hXi
  have hh' := hh.ne'
  have hQ : exp (-(2 * φ)) * h ^ 2 * (1 / h ^ 2) = q / l := by
    rw [hXi, mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hh'), mul_one]
  have hQa : l * |exp (-(2 * φ)) * h ^ 2 * (1 / h ^ 2)| = q := by
    rw [hQ, abs_of_pos (div_pos hq hl), mul_div_cancel₀ _ hl']
  have hS : NeckSolves l h h (1 / h ^ 2) φ := by
    rw [neck_iff l h h (1 / h ^ 2) φ hl hh hh, hQa]
    exact ⟨one_div_ne_zero (pow_ne_zero 2 hh'), hX, hh2, rfl⟩
  refine ⟨h, 1 / h ^ 2, φ, hh, hS, ?_, hX, hh2, hun h h _ φ hh hh hS, by norm_num, ?_, ?_⟩
  · rw [hQ, mul_div_cancel₀ _ hl']
  · intro w ε ρ hρ
    rw [W_linearized h (1 / h ^ 2) φ ε hh' w hρ]
    ring1
  · intro ρ θ hρ hθ
    have hρ' := hρ.ne'
    have hcharge : exp (-(2 * φ)) * h ^ 2 * (1 / h ^ 2) / (ρ / h * (h / ρ)) = q / l := by
      have e : ρ / h * (h / ρ) = 1 := by
        rw [div_mul_div_comm, mul_comm ρ h, div_self (mul_ne_zero hh' hρ')]
      rw [e, div_one, hQ]
    refine ⟨?_, ?_, one_div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 hq'))⟩
    · rw [dyon_EB l (q / l) (ρ / h) (h / ρ) h φ _ _ (sin θ) (cos θ) (div_ne_zero hρ' hh')
        (div_ne_zero hh' hρ') hh' hθ hcharge, mul_div_cancel₀ _ hl']
    · have h4 : h ^ 4 = (2 * l * q) ^ 2 := by rw [← hh2]; ring1
      rw [hX, h4]
      field_simp
      ring1

end CFT.DyonNeck
