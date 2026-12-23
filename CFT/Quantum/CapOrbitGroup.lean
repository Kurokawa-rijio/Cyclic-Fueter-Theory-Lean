/-
  鍵 K1（XV.7）：有限の流れによる帽子の軌道と、XV.7 の組立て。

  ξ₀, ξ₁, ξ₂ の有限の流れは、埋め込み座標の ℝ^(2,1) の上の 1 径数の変換
    rot s：(v₀, v₁) の回転、bst1 s：(v₀, v₂) のブースト、bst2 s：(v₁, v₂) のブースト
  になる。配位 (m, n) を同時に動かすと、Ω と W の s 微分が、その点での生成子の作用
  δΩ = ξ(Ω) + φΩ、δW = ξ(W)（右辺は実際の偏微分）に等しい（`flow_xi0`・`flow_xi1`・`flow_xi2`）。
  帽子 (e₀, e₂) から三つの流れで届く配位の全体は
    { (m, n) | m·m = −1、n·n = 1、m·n = 0、n₂ > 0 }
  にちょうど一致する（`capOrbit_iff`）。十分性は、n を回転と bst1 で e₂ に戻し、残った m を回転で e₀ に戻す。
  帽子を止める生成子の組み合わせは 0 だけなので、軌道は 3 次元である（`cap_stabilizer_trivial`）。

  最後の `xv7_headline` は XV.7 の見出しの節をまとめる。
  入力：不変性と生成子の作用の表示（`CFT.NeckInvariant` の定義）、応力の成分の形、W の方程式の形。
-/
import CFT.Quantum.CapOrbitSolutions
import CFT.Quantum.NeckFieldSelection
import CFT.Quantum.SuperpositionNoGo
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace CFT.NeckIsometry -- 首 AdS₂ の等長変換

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.NeckInvariant

/-! ### 有限の流れ -/

/-- ξ₀ の流れ（定義）：(v₀, v₁) の回転 -/
noncomputable def rot (s : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * cos s + v 1 * sin s, -(v 0 * sin s) + v 1 * cos s, v 2]

/-- ξ₁ の流れ（定義）：(v₀, v₂) のブースト -/
noncomputable def bst1 (s : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * cosh s - v 2 * sinh s, v 1, -(v 0 * sinh s) + v 2 * cosh s]

/-- ξ₂ の流れ（定義）：(v₁, v₂) のブースト -/
noncomputable def bst2 (s : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, v 1 * cosh s + v 2 * sinh s, v 1 * sinh s + v 2 * cosh s]

theorem rot_0 (s : ℝ) (v : Fin 3 → ℝ) : rot s v 0 = v 0 * cos s + v 1 * sin s := rfl
theorem rot_1 (s : ℝ) (v : Fin 3 → ℝ) : rot s v 1 = -(v 0 * sin s) + v 1 * cos s := rfl
theorem rot_2 (s : ℝ) (v : Fin 3 → ℝ) : rot s v 2 = v 2 := rfl
theorem bst1_0 (s : ℝ) (v : Fin 3 → ℝ) : bst1 s v 0 = v 0 * cosh s - v 2 * sinh s := rfl
theorem bst1_1 (s : ℝ) (v : Fin 3 → ℝ) : bst1 s v 1 = v 1 := rfl
theorem bst1_2 (s : ℝ) (v : Fin 3 → ℝ) : bst1 s v 2 = -(v 0 * sinh s) + v 2 * cosh s := rfl
theorem bst2_0 (s : ℝ) (v : Fin 3 → ℝ) : bst2 s v 0 = v 0 := rfl
theorem bst2_1 (s : ℝ) (v : Fin 3 → ℝ) : bst2 s v 1 = v 1 * cosh s + v 2 * sinh s := rfl
theorem bst2_2 (s : ℝ) (v : Fin 3 → ℝ) : bst2 s v 2 = v 1 * sinh s + v 2 * cosh s := rfl

/-- 計算（中）：Ω の作用の式。i = 1/E -/
theorem alg_flowO (l A B φ P Pe Pc Ps Q Qe Qc Qs S C E i : ℝ) (hi : E * i = 1) (hE : E = S * S + Q * Q)
    (hB : B * C = φ * S) (hP : A * Pe + B * Pc = Ps + φ * P) (hQ : A * Qe + B * Qc = Qs + φ * Q) :
    l * (Ps * E - P * (2 * (Q * Qs))) * i ^ 2
      = A * (l * (Pe * E - P * (2 * (Q * Qe))) * i ^ 2)
        + B * (l * (Pc * E - P * (2 * (S * C) + 2 * (Q * Qc))) * i ^ 2) + φ * (l * P * i) := by
  linear_combination (-(l * i ^ 2 * E)) * hP + (2 * l * i ^ 2 * P * Q) * hQ + (2 * l * i ^ 2 * P * S) * hB
    + (-2 * P * i ^ 2 * l * φ) * hE + (P * i * l * φ) * hi

/-- 計算（中）：W の作用の式。i = 1/E、k = 1/√E -/
theorem alg_flowW (A B φ Q Qe Qc Qs S C E i k : ℝ) (hE : E = S * S + Q * Q)
    (hB : B * C = φ * S) (hQ : A * Qe + B * Qc = Qs + φ * Q) :
    (Qs * E - Q * (2 * (Q * Qs)) / 2) * i * k
      = A * ((Qe * E - Q * (2 * (Q * Qe)) / 2) * i * k)
        + B * ((Qc * E - Q * (2 * (S * C) + 2 * (Q * Qc)) / 2) * i * k) := by
  linear_combination (-(i * k * E) + i * k * Q * Q) * hQ + (i * k * Q * S) * hB + (-(Q * i * k * φ)) * hE

/-- 定理（重）：(m, n) を動かしたときの Ω, W の微分が、生成子 A∂_η + B∂_χ（共形因子 φ）の作用に等しい条件 -/
theorem flow_general (l A B φ s η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) (m n : ℝ → Fin 3 → ℝ) (Ps Qs : ℝ)
    (dP : HasDerivAt (fun t => lin (m t) η χ) Ps s) (dQ : HasDerivAt (fun t => lin (n t) η χ) Qs s)
    (hB : B * cos χ = φ * sin χ)
    (hP : A * al1 (m s) η + B * -(m s 2 * sin χ) = Ps + φ * lin (m s) η χ)
    (hQ : A * al1 (n s) η + B * -(n s 2 * sin χ) = Qs + φ * lin (n s) η χ) :
    HasDerivAt (fun t => orbO l (m t) (n t) (η, χ))
      (deltaOmega A B φ (pE (orbO l (m s) (n s)) (η, χ)) (pC (orbO l (m s) (n s)) (η, χ))
        (orbO l (m s) (n s) (η, χ))) s ∧
    HasDerivAt (fun t => orbW (n t) (η, χ))
      (deltaW A B (pE (orbW (n s)) (η, χ)) (pC (orbW (n s)) (η, χ))) s := by
  have hEp := Ef_pos (n s) η χ h0 h1
  have hi : Ef (n s) η χ * (Ef (n s) η χ)⁻¹ = 1 := mul_inv_cancel₀ hEp.ne'
  have dE : HasDerivAt (fun t => Ef (n t) η χ) (2 * (lin (n s) η χ * Qs)) s := by
    have h : HasDerivAt (fun t : ℝ => sin χ * sin χ + lin (n t) η χ * lin (n t) η χ)
        (Qs * lin (n s) η χ + lin (n s) η χ * Qs) s := (dQ.mul dQ).const_add (sin χ * sin χ)
    exact h.congr_deriv (by ring1)
  have hR0 : √(Ef (n s) η χ) ≠ 0 := (Real.sqrt_pos.mpr hEp).ne'
  constructor
  · have k : HasDerivAt (fun t => orbO l (m t) (n t) (η, χ))
        (l * q1 (lin (m s) η χ) Ps (Ef (n s) η χ) (2 * (lin (n s) η χ * Qs))
          / (Ef (n s) η χ * Ef (n s) η χ)) s := quot1 l dP dE hEp.ne'
    refine k.congr_deriv ?_
    obtain ⟨oE, oC, -, -, -⟩ := orbO_partials l (m s) (n s) η χ h0 h1
    have hO : orbO l (m s) (n s) (η, χ) = l * lin (m s) η χ / Ef (n s) η χ := rfl
    rw [oE, oC, hO]
    unfold deltaOmega q1 EfE EfC
    linear_combination alg_flowO l A B φ (lin (m s) η χ) (al1 (m s) η) (-(m s 2 * sin χ)) Ps (lin (n s) η χ)
      (al1 (n s) η) (-(n s 2 * sin χ)) Qs (sin χ) (cos χ) (Ef (n s) η χ) (Ef (n s) η χ)⁻¹ hi rfl hB hP hQ
  · have k : HasDerivAt (fun t => orbW (n t) (η, χ))
        (w1 (lin (n s) η χ) Qs (Ef (n s) η χ) (2 * (lin (n s) η χ * Qs))
          / (Ef (n s) η χ * √(Ef (n s) η χ))) s :=
      wquot1 dQ (dE.sqrt hEp.ne') (Real.mul_self_sqrt hEp.le).symm
        (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hR0)).symm hR0
    refine k.congr_deriv ?_
    obtain ⟨wE, wC, -, -, -⟩ := orbW_partials (n s) η χ h0 h1
    rw [wE, wC]
    unfold deltaW w1 EfE EfC
    linear_combination alg_flowW A B φ (lin (n s) η χ) (al1 (n s) η) (-(n s 2 * sin χ)) Qs (sin χ) (cos χ)
      (Ef (n s) η χ) (Ef (n s) η χ)⁻¹ (√(Ef (n s) η χ))⁻¹ rfl hB hQ

/-- 補題（中）：rot による `lin` の微分 -/
theorem d_rot (v : Fin 3 → ℝ) (s η χ : ℝ) :
    HasDerivAt (fun t => lin (rot t v) η χ) (rot s v 1 * cos η - rot s v 0 * sin η) s := by
  have h : HasDerivAt (fun t : ℝ => (v 0 * cos t + v 1 * sin t) * cos η
      + (-(v 0 * sin t) + v 1 * cos t) * sin η + v 2 * cos χ)
      ((v 0 * -(sin s) + v 1 * cos s) * cos η + (-(v 0 * cos s) + v 1 * -(sin s)) * sin η) s :=
    (((((Real.hasDerivAt_cos s).const_mul (v 0)).add ((Real.hasDerivAt_sin s).const_mul (v 1))).mul_const
      (cos η)).add ((((Real.hasDerivAt_sin s).const_mul (v 0)).neg.add
        ((Real.hasDerivAt_cos s).const_mul (v 1))).mul_const (sin η))).add_const (v 2 * cos χ)
  exact h.congr_deriv (by rw [rot_0, rot_1]; ring1)

/-- 補題（中）：bst1 による `lin` の微分 -/
theorem d_bst1 (v : Fin 3 → ℝ) (s η χ : ℝ) :
    HasDerivAt (fun t => lin (bst1 t v) η χ) (-(bst1 s v 2 * cos η) - bst1 s v 0 * cos χ) s := by
  have h : HasDerivAt (fun t : ℝ => (v 0 * cosh t - v 2 * sinh t) * cos η + v 1 * sin η
      + (-(v 0 * sinh t) + v 2 * cosh t) * cos χ)
      ((v 0 * sinh s - v 2 * cosh s) * cos η + (-(v 0 * cosh s) + v 2 * sinh s) * cos χ) s :=
    (((((Real.hasDerivAt_cosh s).const_mul (v 0)).sub ((Real.hasDerivAt_sinh s).const_mul (v 2))).mul_const
      (cos η)).add_const (v 1 * sin η)).add ((((Real.hasDerivAt_sinh s).const_mul (v 0)).neg.add
        ((Real.hasDerivAt_cosh s).const_mul (v 2))).mul_const (cos χ))
  exact h.congr_deriv (by rw [bst1_0, bst1_2]; ring1)

/-- 補題（中）：bst2 による `lin` の微分 -/
theorem d_bst2 (v : Fin 3 → ℝ) (s η χ : ℝ) :
    HasDerivAt (fun t => lin (bst2 t v) η χ) (bst2 s v 2 * sin η + bst2 s v 1 * cos χ) s := by
  have h : HasDerivAt (fun t : ℝ => v 0 * cos η + (v 1 * cosh t + v 2 * sinh t) * sin η
      + (v 1 * sinh t + v 2 * cosh t) * cos χ)
      ((v 1 * sinh s + v 2 * cosh s) * sin η + (v 1 * cosh s + v 2 * sinh s) * cos χ) s :=
    ((((Real.hasDerivAt_cosh s).const_mul (v 1)).add ((Real.hasDerivAt_sinh s).const_mul (v 2))).mul_const
      (sin η) |>.const_add (v 0 * cos η)).add ((((Real.hasDerivAt_sinh s).const_mul (v 1)).add
        ((Real.hasDerivAt_cosh s).const_mul (v 2))).mul_const (cos χ))
  exact h.congr_deriv (by rw [bst2_1, bst2_2])

/-- 配位の族が生成子 (A, B, φ) の流れの方程式 ∂_sΩ = ξ(Ω) + φΩ、∂_sW = ξ(W) をみたすこと（定義）。
    右辺は時刻 s の配位の実際の偏微分 -/
def IsFlow (A B φ : ℝ → ℝ → ℝ) (Ω W : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ s η χ : ℝ, 0 < χ → χ < π →
    HasDerivAt (fun t => Ω t (η, χ))
      (deltaOmega (A η χ) (B η χ) (φ η χ) (pE (Ω s) (η, χ)) (pC (Ω s) (η, χ)) (Ω s (η, χ))) s ∧
    HasDerivAt (fun t => W t (η, χ)) (deltaW (A η χ) (B η χ) (pE (W s) (η, χ)) (pC (W s) (η, χ))) s

/-- 定理（中）：rot は ξ₀ = ∂_η の流れ -/
theorem flow_xi0 (l : ℝ) (m n : Fin 3 → ℝ) :
    IsFlow (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
      (fun s => orbO l (rot s m) (rot s n)) (fun s => orbW (rot s n)) := by
  intro s η χ h0 h1
  have key : ∀ v : Fin 3 → ℝ, 1 * al1 (rot s v) η + 0 * -(rot s v 2 * sin χ)
      = (rot s v 1 * cos η - rot s v 0 * sin η) + 0 * lin (rot s v) η χ := by
    intro v
    unfold al1
    ring1
  exact flow_general l 1 0 0 s η χ h0 h1 (fun t => rot t m) (fun t => rot t n) _ _ (d_rot m s η χ)
    (d_rot n s η χ) (by ring1) (key m) (key n)

/-- 定理（中）：bst1 は ξ₁ = sin η cos χ ∂_η + cos η sin χ ∂_χ の流れ -/
theorem flow_xi1 (l : ℝ) (m n : Fin 3 → ℝ) :
    IsFlow (fun η χ => sin η * cos χ) (fun η χ => cos η * sin χ) (fun η χ => cos η * cos χ)
      (fun s => orbO l (bst1 s m) (bst1 s n)) (fun s => orbW (bst1 s n)) := by
  intro s η χ h0 h1
  have key : ∀ v : Fin 3 → ℝ, sin η * cos χ * al1 (bst1 s v) η + cos η * sin χ * -(bst1 s v 2 * sin χ)
      = (-(bst1 s v 2 * cos η) - bst1 s v 0 * cos χ) + cos η * cos χ * lin (bst1 s v) η χ := by
    intro v
    unfold lin al al1
    linear_combination (-(bst1 s v 0 * cos χ)) * sin_sq_add_cos_sq η
      - (bst1 s v 2 * cos η) * sin_sq_add_cos_sq χ
  exact flow_general l (sin η * cos χ) (cos η * sin χ) (cos η * cos χ) s η χ h0 h1 (fun t => bst1 t m)
    (fun t => bst1 t n) _ _ (d_bst1 m s η χ) (d_bst1 n s η χ) (by ring1) (key m) (key n)

/-- 定理（中）：bst2 は ξ₂ = cos η cos χ ∂_η − sin η sin χ ∂_χ の流れ -/
theorem flow_xi2 (l : ℝ) (m n : Fin 3 → ℝ) :
    IsFlow (fun η χ => cos η * cos χ) (fun η χ => -(sin η * sin χ)) (fun η χ => -(sin η * cos χ))
      (fun s => orbO l (bst2 s m) (bst2 s n)) (fun s => orbW (bst2 s n)) := by
  intro s η χ h0 h1
  have key : ∀ v : Fin 3 → ℝ, cos η * cos χ * al1 (bst2 s v) η + -(sin η * sin χ) * -(bst2 s v 2 * sin χ)
      = (bst2 s v 2 * sin η + bst2 s v 1 * cos χ) + -(sin η * cos χ) * lin (bst2 s v) η χ := by
    intro v
    unfold lin al al1
    linear_combination (bst2 s v 1 * cos χ) * sin_sq_add_cos_sq η
      + (bst2 s v 2 * sin η) * sin_sq_add_cos_sq χ
  exact flow_general l (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ)) s η χ h0 h1 (fun t => bst2 t m)
    (fun t => bst2 t n) _ _ (d_bst2 m s η χ) (d_bst2 n s η χ) (by ring1) (key m) (key n)

/-! ### 軌道の決定 -/

/-- 帽子の組の m = (1, 0, 0)（定義） -/
def e0 : Fin 3 → ℝ := ![1, 0, 0]

/-- 帽子の組の n = (0, 0, 1)（定義） -/
def e2 : Fin 3 → ℝ := ![0, 0, 1]

/-- 帽子から三つの流れで届く組 (m, n)（定義） -/
inductive CapOrbit : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop
  | cap : CapOrbit e0 e2
  | rot (s : ℝ) {m n : Fin 3 → ℝ} : CapOrbit m n → CapOrbit (rot s m) (rot s n)
  | bst1 (s : ℝ) {m n : Fin 3 → ℝ} : CapOrbit m n → CapOrbit (bst1 s m) (bst1 s n)
  | bst2 (s : ℝ) {m n : Fin 3 → ℝ} : CapOrbit m n → CapOrbit (bst2 s m) (bst2 s n)

/-- 定理（軽）：(e₀, e₂) の配位は帽子 Ω = ℓ cos η、W = cos χ -/
theorem cap_eq (l η χ : ℝ) : orbO l e0 e2 (η, χ) = l * cos η ∧ orbW e2 (η, χ) = cos χ := by
  have h1 : lin e0 η χ = cos η := by
    show (1 : ℝ) * cos η + 0 * sin η + 0 * cos χ = cos η
    ring1
  have h2 : lin e2 η χ = cos χ := by
    show (0 : ℝ) * cos η + 0 * sin η + 1 * cos χ = cos χ
    ring1
  have h3 : Ef e2 η χ = 1 := by
    unfold Ef
    rw [h2]
    linear_combination sin_sq_add_cos_sq χ
  constructor
  · show l * lin e0 η χ / Ef e2 η χ = l * cos η
    rw [h1, h3, div_one]
  · show lin e2 η χ / √(Ef e2 η χ) = cos χ
    rw [h2, h3, Real.sqrt_one, div_one]

theorem ortho_cap : Ortho e0 e2 := by
  refine ⟨?_, ?_, ?_⟩
  · show -(1 : ℝ) ^ 2 - 0 ^ 2 + 0 ^ 2 = -1
    norm_num
  · show -(0 : ℝ) ^ 2 - 0 ^ 2 + 1 ^ 2 = 1
    norm_num
  · show -((1 : ℝ) * 0) - 0 * 0 + 0 * 1 = 0
    norm_num

theorem ortho_rot (s : ℝ) {m n : Fin 3 → ℝ} (h : Ortho m n) : Ortho (rot s m) (rot s n) := by
  obtain ⟨h1, h2, h3⟩ := h
  have t := sin_sq_add_cos_sq s
  unfold Ortho
  rw [rot_0, rot_1, rot_2, rot_0, rot_1, rot_2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1 - (m 0 ^ 2 + m 1 ^ 2) * t
  · linear_combination h2 - (n 0 ^ 2 + n 1 ^ 2) * t
  · linear_combination h3 - (m 0 * n 0 + m 1 * n 1) * t

theorem ortho_bst1 (s : ℝ) {m n : Fin 3 → ℝ} (h : Ortho m n) : Ortho (bst1 s m) (bst1 s n) := by
  obtain ⟨h1, h2, h3⟩ := h
  have t := Real.cosh_sq s
  unfold Ortho
  rw [bst1_0, bst1_1, bst1_2, bst1_0, bst1_1, bst1_2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1 + (m 2 ^ 2 - m 0 ^ 2) * t
  · linear_combination h2 + (n 2 ^ 2 - n 0 ^ 2) * t
  · linear_combination h3 + (m 2 * n 2 - m 0 * n 0) * t

theorem ortho_bst2 (s : ℝ) {m n : Fin 3 → ℝ} (h : Ortho m n) : Ortho (bst2 s m) (bst2 s n) := by
  obtain ⟨h1, h2, h3⟩ := h
  have t := Real.cosh_sq s
  unfold Ortho
  rw [bst2_0, bst2_1, bst2_2, bst2_0, bst2_1, bst2_2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1 + (m 2 ^ 2 - m 1 ^ 2) * t
  · linear_combination h2 + (n 2 ^ 2 - n 1 ^ 2) * t
  · linear_combination h3 + (m 2 * n 2 - m 1 * n 1) * t

/-- 補題（中）：z² = 1 + x² + y²、z > 0 なら z cosh s + x sinh s > 0 -/
theorem boost_pos (x y z s : ℝ) (hz : 0 < z) (h : z ^ 2 = 1 + x ^ 2 + y ^ 2) :
    0 < z * cosh s + x * sinh s := by
  by_contra hn
  have hc : 0 < z * cosh s := mul_pos hz (Real.cosh_pos s)
  have h1 : z * cosh s ≤ -(x * sinh s) := by linarith [not_lt.mp hn]
  have h2 : (z * cosh s) * (z * cosh s) ≤ -(x * sinh s) * -(x * sinh s) := mul_self_le_mul_self hc.le h1
  have h3 : (z * cosh s) ^ 2 - (-(x * sinh s)) ^ 2 = z ^ 2 + sinh s ^ 2 * (1 + y ^ 2) := by
    linear_combination z ^ 2 * Real.cosh_sq s + sinh s ^ 2 * h
  have h4 : 0 < z ^ 2 + sinh s ^ 2 * (1 + y ^ 2) :=
    add_pos_of_pos_of_nonneg (pow_pos hz 2) (mul_nonneg (sq_nonneg _) (by positivity))
  linarith

/-- 補題（軽）：平面の極座標 -/
theorem polar (x y : ℝ) : ∃ ρ a : ℝ, 0 ≤ ρ ∧ ρ * cos a = x ∧ ρ * sin a = y ∧ ρ ^ 2 = x ^ 2 + y ^ 2 := by
  have h1 : Complex.abs ⟨x, y⟩ * cos (Complex.arg ⟨x, y⟩) = x := Complex.abs_mul_cos_arg ⟨x, y⟩
  have h2 : Complex.abs ⟨x, y⟩ * sin (Complex.arg ⟨x, y⟩) = y := Complex.abs_mul_sin_arg ⟨x, y⟩
  refine ⟨Complex.abs ⟨x, y⟩, Complex.arg ⟨x, y⟩, Complex.abs.nonneg _, h1, h2, ?_⟩
  have h3 : x ^ 2 + y ^ 2 = (Complex.abs ⟨x, y⟩ * cos (Complex.arg ⟨x, y⟩)) ^ 2
      + (Complex.abs ⟨x, y⟩ * sin (Complex.arg ⟨x, y⟩)) ^ 2 := by rw [h1, h2]
  rw [h3]
  linear_combination (-(Complex.abs ⟨x, y⟩ ^ 2)) * sin_sq_add_cos_sq (Complex.arg ⟨x, y⟩)

/-- 補題（軽）：3 成分のベクトルの等号 -/
theorem vec_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem rot_inv (s : ℝ) (v : Fin 3 → ℝ) : rot s (rot (-s) v) = v := by
  have t := sin_sq_add_cos_sq s
  refine vec_ext ?_ ?_ ?_
  · rw [rot_0, rot_0, rot_1, Real.cos_neg, Real.sin_neg]
    linear_combination v 0 * t
  · rw [rot_1, rot_0, rot_1, Real.cos_neg, Real.sin_neg]
    linear_combination v 1 * t
  · rw [rot_2, rot_2]

theorem bst1_inv (s : ℝ) (v : Fin 3 → ℝ) : bst1 s (bst1 (-s) v) = v := by
  have t := Real.cosh_sq s
  refine vec_ext ?_ ?_ ?_
  · rw [bst1_0, bst1_0, bst1_2, Real.cosh_neg, Real.sinh_neg]
    linear_combination v 0 * t
  · rw [bst1_1, bst1_1]
  · rw [bst1_2, bst1_0, bst1_2, Real.cosh_neg, Real.sinh_neg]
    linear_combination v 2 * t

/-- 定理（重）：帽子の軌道 = 直交する組 (m, n) で n₂ > 0 のものの全体 -/
theorem capOrbit_iff (m n : Fin 3 → ℝ) : CapOrbit m n ↔ Ortho m n ∧ 0 < n 2 := by
  constructor
  · intro h
    induction h with
    | cap => exact ⟨ortho_cap, (one_pos : (0 : ℝ) < 1)⟩
    | rot s _ ih => exact ⟨ortho_rot s ih.1, by rw [rot_2]; exact ih.2⟩
    | @bst1 s m n _ ih =>
      refine ⟨ortho_bst1 s ih.1, ?_⟩
      have h2 := ih.1.2.1
      have k := boost_pos (-(n 0)) (n 1) (n 2) s ih.2 (by linear_combination h2)
      rw [bst1_2]
      linarith
    | @bst2 s m n _ ih =>
      refine ⟨ortho_bst2 s ih.1, ?_⟩
      have h2 := ih.1.2.1
      have k := boost_pos (n 1) (n 0) (n 2) s ih.2 (by linear_combination h2)
      rw [bst2_2]
      linarith
  · rintro ⟨h, hpos⟩
    obtain ⟨ρ, a, -, hx, hy, hr⟩ := polar (-(n 0)) (n 1)
    have hc : cosh (arsinh ρ) = n 2 := by
      have k1 : (cosh (arsinh ρ) - n 2) * (cosh (arsinh ρ) + n 2) = 0 := by
        have k2 := Real.cosh_sq (arsinh ρ)
        rw [Real.sinh_arsinh] at k2
        linear_combination k2 + hr - h.2.1
      rcases mul_eq_zero.mp k1 with k | k
      · linarith
      · have := Real.cosh_pos (arsinh ρ)
        linarith
    have hn : rot a (bst1 (arsinh ρ) e2) = n := by
      have z0 : e2 0 = 0 := rfl
      have z1 : e2 1 = 0 := rfl
      have z2 : e2 2 = 1 := rfl
      refine vec_ext ?_ ?_ ?_
      · rw [rot_0, bst1_0, bst1_1, z0, z1, z2, Real.sinh_arsinh]
        linear_combination -hx
      · rw [rot_1, bst1_0, bst1_1, z0, z1, z2, Real.sinh_arsinh]
        linear_combination hy
      · rw [rot_2, bst1_2, z0, z2, hc]
        ring1
    -- m を戻す
    have hback : bst1 (-(arsinh ρ)) (rot (-a) n) = e2 := by
      have r1 := rot_inv (-a) (bst1 (arsinh ρ) e2)
      have r2 := bst1_inv (-(arsinh ρ)) e2
      rw [neg_neg] at r1 r2
      rw [← hn, r1, r2]
    have ho := ortho_bst1 (-(arsinh ρ)) (ortho_rot (-a) h)
    rw [hback] at ho
    obtain ⟨u, hu⟩ : ∃ u, u = bst1 (-(arsinh ρ)) (rot (-a) m) := ⟨_, rfl⟩
    have hm : rot a (bst1 (arsinh ρ) u) = m := by rw [hu, bst1_inv, rot_inv]
    rw [← hu] at ho
    have u2 : u 2 = 0 := by
      have k : -(u 0 * 0) - u 1 * 0 + u 2 * 1 = 0 := ho.2.2
      linarith
    have u01 : u 0 ^ 2 + (-(u 1)) ^ 2 = 1 := by
      have k := ho.1
      rw [u2] at k
      linear_combination -k
    obtain ⟨σ, c, hσ, hcx, hcy, hσ2⟩ := polar (u 0) (-(u 1))
    have hσ1 : σ = 1 := by
      have k : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ2 + u01
      rcases mul_eq_zero.mp k with k | k <;> linarith
    rw [hσ1, one_mul] at hcx hcy
    have hu' : rot c e0 = u := by
      have z0 : e0 0 = 1 := rfl
      have z1 : e0 1 = 0 := rfl
      have z2 : e0 2 = 0 := rfl
      refine vec_ext ?_ ?_ ?_
      · rw [rot_0, z0, z1]
        linear_combination hcx
      · rw [rot_1, z0, z1]
        linear_combination -hcy
      · rw [rot_2, z2, u2]
    have he : rot c e2 = e2 := by
      have z0 : e2 0 = 0 := rfl
      have z1 : e2 1 = 0 := rfl
      refine vec_ext ?_ ?_ ?_
      · rw [rot_0, z0, z1]
        ring1
      · rw [rot_1, z0, z1]
        ring1
      · rw [rot_2]
    have k := CapOrbit.rot a (CapOrbit.bst1 (arsinh ρ) (CapOrbit.rot c CapOrbit.cap))
    rw [hu', he, hm, hn] at k
    exact k

/-- 補題（軽）：帽子の偏微分 Ω_η = −ℓ sin η、Ω_χ = 0、W_η = 0、W_χ = −sin χ -/
theorem cap_partials (l η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    pE (orbO l e0 e2) (η, χ) = -(l * sin η) ∧ pC (orbO l e0 e2) (η, χ) = 0 ∧
    pE (orbW e2) (η, χ) = 0 ∧ pC (orbW e2) (η, χ) = -(sin χ) := by
  have hp : ((η, χ) : ℝ × ℝ) ∈ strip := mem_strip h0 h1
  have a1 : HasDerivAt (fun t : ℝ => orbO l e0 e2 (t, χ)) (pE (orbO l e0 e2) (η, χ)) η :=
    curve_deriv (orbO_C2 l e0 e2) (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) hp
  have a2 : HasDerivAt (fun t : ℝ => orbO l e0 e2 (η, t)) (pC (orbO l e0 e2) (η, χ)) χ :=
    curve_deriv (orbO_C2 l e0 e2) (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) hp
  have a3 : HasDerivAt (fun t : ℝ => orbW e2 (t, χ)) (pE (orbW e2) (η, χ)) η :=
    curve_deriv (orbW_C2 e2) (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η (line_E χ η) hp
  have a4 : HasDerivAt (fun t : ℝ => orbW e2 (η, t)) (pC (orbW e2) (η, χ)) χ :=
    curve_deriv (orbW_C2 e2) (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ (line_C η χ) hp
  have f1 : (fun t : ℝ => orbO l e0 e2 (t, χ)) = fun t => l * cos t := funext fun t => (cap_eq l t χ).1
  have f2 : (fun t : ℝ => orbO l e0 e2 (η, t)) = fun _ => l * cos η := funext fun t => (cap_eq l η t).1
  have f3 : (fun t : ℝ => orbW e2 (t, χ)) = fun _ => cos χ := funext fun t => (cap_eq l t χ).2
  have f4 : (fun t : ℝ => orbW e2 (η, t)) = fun t => cos t := funext fun t => (cap_eq l η t).2
  rw [f1] at a1
  rw [f2] at a2
  rw [f3] at a3
  rw [f4] at a4
  have b1 : HasDerivAt (fun t : ℝ => l * cos t) (l * -(sin η)) η := (Real.hasDerivAt_cos η).const_mul l
  refine ⟨?_, a2.unique (hasDerivAt_const χ _), a3.unique (hasDerivAt_const η _),
    a4.unique (Real.hasDerivAt_cos χ)⟩
  rw [a1.unique b1]
  ring1

/-- 定理（中）：帽子を（無限小で）止める aξ₀ + bξ₁ + cξ₂ は 0 だけ。帽子は不変でなく、軌道は 3 次元。
    仮定：ℓ ≠ 0 -/
theorem cap_stabilizer_trivial (l a b c : ℝ) (hl : l ≠ 0)
    (hΩ : ∀ η χ : ℝ, 0 < χ → χ < π → deltaOmega (spanA a b c η χ) (spanB b c η χ)
      (b * (cos η * cos χ) + c * -(sin η * cos χ))
      (pE (orbO l e0 e2) (η, χ)) (pC (orbO l e0 e2) (η, χ)) (orbO l e0 e2 (η, χ)) = 0)
    (hW : ∀ η χ : ℝ, 0 < χ → χ < π → deltaW (spanA a b c η χ) (spanB b c η χ)
      (pE (orbW e2) (η, χ)) (pC (orbW e2) (η, χ)) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hpi := pi_pos
  have p0 : 0 < π / 2 := by linarith
  have p1 : π / 2 < π := by linarith
  have w1 := hW 0 (π / 2) p0 p1
  have w2 := hW (π / 2) (π / 2) p0 p1
  have o1 := hΩ (π / 2) (π / 2) p0 p1
  obtain ⟨-, -, d3, d4⟩ := cap_partials l 0 (π / 2) p0 p1
  obtain ⟨g1, g2, g3, g4⟩ := cap_partials l (π / 2) (π / 2) p0 p1
  rw [d3, d4] at w1
  rw [g3, g4] at w2
  rw [g1, g2, (cap_eq l (π / 2) (π / 2)).1] at o1
  unfold deltaW spanA spanB at w1 w2
  unfold deltaOmega spanA spanB at o1
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero] at w1
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at w2 o1
  have hb : b = 0 := by linear_combination -w1
  have hc : c = 0 := by linear_combination w2
  have ha : a * l = 0 := by linear_combination -o1
  exact ⟨(mul_eq_zero.mp ha).resolve_right hl, hb, hc⟩

/-- 首の倍率 Ω = ℓ/sin χ（定義） -/
noncomputable def neckO (l : ℝ) (p : ℝ × ℝ) : ℝ := l / sin p.2

/-- 定理（中）：首 Ω = ℓ/sin χ、W = 0 は Einstein の 16 成分と W の方程式をみたす。
    仮定：ℓ ≠ 0、sin θ ≠ 0 -/
theorem neck_eym (l : ℝ) (hl : l ≠ 0) (η χ : ℝ) (h0 : 0 < χ) (h1 : χ < π) :
    (∀ θ : ℝ, sin θ ≠ 0 → EymFull l (neckO l) (fun _ => 0) (η, χ) θ) ∧
    pEE (fun _ => (0 : ℝ)) (η, χ) - pCC (fun _ => (0 : ℝ)) (η, χ) = 0 * (1 - 0 ^ 2) / sin χ ^ 2 := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hfun : neckO l = CFT.Superposition.supO 0 l := by
    funext p
    show l / sin p.2 = 0 * cos p.1 + l / sin p.2
    ring1
  constructor
  · intro θ hθ
    have hne : neckO l (η, χ) ≠ 0 := div_ne_zero hl hs
    have hC2 : ContDiffOn ℝ 2 (neckO l) strip := by
      rw [hfun]
      exact CFT.Superposition.supO_C2 0 l
    refine (eymFull_iff_eymAt l (neckO l) (fun _ => 0) hC2 η χ θ h0 h1 hθ hne).mpr
      ((eym_strip_iff l (neckO l) (fun _ => 0) hC2 η χ θ h0 h1 hθ hne).mpr ?_)
    obtain ⟨dE, dC, dEE, dEC, dCC⟩ := CFT.Superposition.supO_partials 0 l η χ h0 h1
    rw [← hfun] at dE dC dEE dEC dCC
    have hO : neckO l (η, χ) = l / sin χ := rfl
    have ht := sin_sq_add_cos_sq χ
    have hj : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
    try beta_reduce
    rw [dE, dC, dEE, dEC, dCC, hO, pE_const, pC_const]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-((sin χ)⁻¹ * l * (sin χ * (sin χ)⁻¹ + 1))) * hj
    · linear_combination (2 * l ^ 2 * (sin χ)⁻¹ ^ 4) * ht
        + (-4 * l ^ 2 * (sin χ)⁻¹ ^ 2 * (sin χ * (sin χ)⁻¹ + 1)) * hj
    · linear_combination (-2 * (sin χ)⁻¹ ^ 2 * l ^ 2 * (sin χ * (sin χ)⁻¹ + 1)) * hj
    · linear_combination (-2 * (sin χ)⁻¹ ^ 2 * l ^ 2 * (sin χ * (sin χ)⁻¹ + 1)) * hj
  · have z1 : pEE (fun _ : ℝ × ℝ => (0 : ℝ)) (η, χ) = 0 := by
      unfold pEE
      rw [fderiv_const]
      show fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ →L[ℝ] ℝ)) (η, χ) (1, 0) (1, 0) = 0
      rw [fderiv_const_apply]
      first | rfl | simp
    have z2 : pCC (fun _ : ℝ × ℝ => (0 : ℝ)) (η, χ) = 0 := by
      unfold pCC
      rw [fderiv_const]
      show fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ →L[ℝ] ℝ)) (η, χ) (0, 1) (0, 1) = 0
      rw [fderiv_const_apply]
      first | rfl | simp
    rw [z1, z2]
    ring1

/-- XV.7 の見出し（組立て・重）。首の一意性（`neck_unique_iff`、NeckUniqueOnStrip.lean）と
    あわせて XV.7 の全節になる（`xv7_headline_strip`）。
    (1) 首は三つの生成子で不変で（ここでは δΩ = 0。δW = 0 は `invariant_iff`）、Einstein–Yang–Mills の方程式をみたす。
    (2) 帽子のゲージの対称性（静的宇宙の共形 Killing 場）= 首 AdS₂ の Killing 場 = ξ₀, ξ₁, ξ₂ の線形結合の全体。
    (3) 帽子は (e₀, e₂) の配位で、帽子を止める生成子は 0 だけ。
    (4) 三つの生成子の有限の流れは rot, bst1, bst2 で、帽子の軌道は直交する組 (m, n)、n₂ > 0 の全体。
    (5) 軌道の上のすべての配位が Einstein–Yang–Mills の方程式をみたす。
    仮定：ℓ ≠ 0、ベクトル場は帯で C² 級 -/
theorem xv7_headline (l : ℝ) (hl : l ≠ 0) :
    (∀ η χ : ℝ, 0 < χ → χ < π →
      (deltaOmega 1 0 0 0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0 ∧
       deltaOmega (sin η * cos χ) (cos η * sin χ) (cos η * cos χ) 0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0 ∧
       deltaOmega (cos η * cos χ) (-(sin η * sin χ)) (-(sin η * cos χ)) 0 (-(l * cos χ) / sin χ ^ 2)
         (l / sin χ) = 0) ∧
      pE (neckO l) (η, χ) = 0 ∧ pC (neckO l) (η, χ) = -(l * cos χ) / sin χ ^ 2 ∧
      (∀ θ : ℝ, sin θ ≠ 0 → EymFull l (neckO l) (fun _ => 0) (η, χ) θ)) ∧
    (∀ A B : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 A strip → ContDiffOn ℝ 2 B strip →
      (IsStaticConformalKilling A B ↔ IsNeckKilling l A B) ∧
      (IsNeckKilling l A B ↔ ∃ a b c : ℝ, ∀ η χ : ℝ, 0 < χ → χ < π →
        A (η, χ) = spanA a b c η χ ∧ B (η, χ) = spanB b c η χ)) ∧
    ((∀ η χ : ℝ, orbO l e0 e2 (η, χ) = l * cos η ∧ orbW e2 (η, χ) = cos χ) ∧
      ∀ a b c : ℝ,
        (∀ η χ : ℝ, 0 < χ → χ < π → deltaOmega (spanA a b c η χ) (spanB b c η χ)
          (b * (cos η * cos χ) + c * -(sin η * cos χ))
          (pE (orbO l e0 e2) (η, χ)) (pC (orbO l e0 e2) (η, χ)) (orbO l e0 e2 (η, χ)) = 0) →
        (∀ η χ : ℝ, 0 < χ → χ < π → deltaW (spanA a b c η χ) (spanB b c η χ)
          (pE (orbW e2) (η, χ)) (pC (orbW e2) (η, χ)) = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
    ((∀ m n : Fin 3 → ℝ,
      IsFlow (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
        (fun s => orbO l (rot s m) (rot s n)) (fun s => orbW (rot s n)) ∧
      IsFlow (fun η χ => sin η * cos χ) (fun η χ => cos η * sin χ) (fun η χ => cos η * cos χ)
        (fun s => orbO l (bst1 s m) (bst1 s n)) (fun s => orbW (bst1 s n)) ∧
      IsFlow (fun η χ => cos η * cos χ) (fun η χ => -(sin η * sin χ)) (fun η χ => -(sin η * cos χ))
        (fun s => orbO l (bst2 s m) (bst2 s n)) (fun s => orbW (bst2 s n))) ∧
      ∀ m n : Fin 3 → ℝ, CapOrbit m n ↔ Ortho m n ∧ 0 < n 2) ∧
    (∀ m n : Fin 3 → ℝ, CapOrbit m n → ∀ η χ : ℝ, 0 < χ → χ < π →
      (∀ θ : ℝ, sin θ ≠ 0 → orbO l m n (η, χ) ≠ 0 → EymFull l (orbO l m n) (orbW n) (η, χ) θ) ∧
      pEE (orbW n) (η, χ) - pCC (orbW n) (η, χ)
        = orbW n (η, χ) * (1 - orbW n (η, χ) ^ 2) / sin χ ^ 2) := by
  refine ⟨?_, fun A B hA hB => killing_iff_span l hl A B hA hB,
    ⟨fun η χ => cap_eq l η χ, fun a b c h1 h2 => cap_stabilizer_trivial l a b c hl h1 h2⟩,
    ⟨fun m n => ⟨flow_xi0 l m n, flow_xi1 l m n, flow_xi2 l m n⟩, capOrbit_iff⟩,
    fun m n h η χ h0 h1 => orbit_eym l m n ((capOrbit_iff m n).mp h).1 η χ h0 h1⟩
  intro η χ h0 h1
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have hj : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hd : HasDerivAt (fun t : ℝ => l / sin t) (-(l * cos χ) / sin χ ^ 2) χ :=
    ((hasDerivAt_const χ l).div (Real.hasDerivAt_sin χ) hs).congr_deriv (by ring1)
  have hp := partials_of_snd (fun t => l / sin t) (-(l * cos χ) / sin χ ^ 2) η χ hd
  refine ⟨⟨?_, ?_, ?_⟩, hp.1, hp.2, (neck_eym l hl η χ h0 h1).1⟩
  · unfold deltaOmega
    ring1
  · unfold deltaOmega
    linear_combination (-(cos η * cos χ * l * (sin χ)⁻¹)) * hj
  · unfold deltaOmega
    linear_combination (sin η * cos χ * l * (sin χ)⁻¹) * hj

end CFT.NeckIsometry
