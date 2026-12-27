/-
  VIII.2 の 5 段目:Euclid 化した帽子と首の計量で、スピン接続が Yang–Mills 方程式をみたすこと

  ℝ⁴ の開集合の上の実数値 C^∞ 関数の環(SmoothOnOpenSet.lean の SmOn)と、実際の偏微分を使う。
    帽子:g = U² δ、U = (ℓ/2)(1 + 1/r²)、r² = x₀² + x₁² + x₂² + x₃²、定義域は r ≠ 0
    首  :g = U² δ、U = ℓ/ρ、ρ² = x₁² + x₂² + x₃²、定義域は ρ ≠ 0
  計量は「枠 e_a = U⁻¹∂_a を正規直交とみなす」という形で入っている。球座標の形
    帽子:ℓ²cosh²σ(dσ² + dΩ₃²)(r = e^σ)、首:(ℓ²/ρ²)(dx₀² + dρ²) + ℓ²dΩ₂²(H² × S²)
  との一致は DumbbellMetric.lean で示す。

  定理:
    * cap_yangMills, neck_yangMills:スピン接続の曲率 F は Σ_a ∇_aF(a,b)_kd = 0 をみたす
    * cap_ricci_ne, neck_ricci_ne:Ricci テンソルは関数として 0 でない(ある点で 0 でない)

  断り:
    * Ricci テンソルが 0 でないので、曲率も 0 でなく、H = 0、φ = 一定 の低次の計量の方程式 R_bd = 0 は
      みたされない(この推論は言葉で述べたもの)。ここで示すのは、スピン接続のゲージ場の方程式だけである
    * 定義域は r ≠ 0、ρ ≠ 0 の全体で、ダンベルで実際に使う範囲より広い
    * 帽子と首の接合面は扱わない(それぞれの領域の中だけ)
-/
import CFT.Unification.ConformalFlatYangMills
import CFT.Foundations.SmoothOnOpenSet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

namespace CFT.BdR

/-! ### 代数の部分:座標 X_a をもつ平らな環 -/

section algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] (P : Flat (Fin 4) R) (X : Fin 4 → R)
  (hX : ∀ a b, P.D a (X b) = dl R a b)

theorem lap_const_mul {c : R} (hc : ∀ a, P.D a c = 0) (f : R) : P.lap (c * f) = c * P.lap f := by
  simp only [Flat.lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : P.D a (c * f) = c * P.D a f := by
    rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  rw [h, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

include hX

/-- r² の微分 -/
theorem D_rsq (a : Fin 4) :
    P.D a (X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3) = 2 * X a := by
  simp only [map_add, Derivation.leibniz, hX, smul_eq_mul]
  fin_cases a <;> simp [dl] <;> ring

/-- ℝ⁴ で 1/r² は調和 -/
theorem lap_inv_rsq {W : R} (hW : (X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3) * W = 1) :
    P.lap W = 0 := by
  have h1 : ∀ a, P.D a W = -2 * (W * W * X a) := by
    intro a
    have h := congrArg (P.D a) hW
    rw [Derivation.leibniz, D_rsq P X hX, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination W * h - P.D a W * hW
  have h2 : ∀ a, P.D a (P.D a W) = 8 * (W * W * W) * (X a * X a) - 2 * (W * W) := by
    intro a
    have e : P.D a (-2 * (W * W * X a)) = -2 * P.D a (W * W * X a) := by
      rw [neg_mul, two_mul, map_neg, map_add]; ring
    rw [h1 a, e]
    simp only [Derivation.leibniz, hX, smul_eq_mul, h1 a, dl_self]; ring
  simp only [Flat.lap, h2, Fin.sum_univ_four]
  linear_combination 8 * (W * W) * hW

/-- ρ² の微分 -/
theorem D_rhosq (a : Fin 4) :
    P.D a (X 1 * X 1 + X 2 * X 2 + X 3 * X 3) = 2 * (![0, X 1, X 2, X 3] a) := by
  simp only [map_add, Derivation.leibniz, hX, smul_eq_mul]
  fin_cases a <;> simp [dl] <;> ring

/-- ρ の微分(S = ρ、Y = 1/ρ) -/
theorem D_rho {S Y : R} (hS : S * S = X 1 * X 1 + X 2 * X 2 + X 3 * X 3) (hSY : S * Y = 1)
    (a : Fin 4) : P.D a S = Y * (![0, X 1, X 2, X 3] a) := by
  have h := congrArg (P.D a) hS
  rw [Derivation.leibniz, D_rhosq P X hX, smul_eq_mul] at h
  have h2 : 2 * (P.D a S - Y * (![0, X 1, X 2, X 3] a)) = 0 := by
    linear_combination Y * h - 2 * P.D a S * hSY
  exact sub_eq_zero.mp (eq_zero_of_two_mul h2)

/-- ℝ³ で 1/ρ は調和(x₀ によらない関数として ℝ⁴ でも) -/
theorem lap_inv_rho {S Y : R} (hS : S * S = X 1 * X 1 + X 2 * X 2 + X 3 * X 3) (hSY : S * Y = 1) :
    P.lap Y = 0 := by
  have h1 : ∀ a, P.D a Y = -(Y * Y * Y * (![0, X 1, X 2, X 3] a)) := by
    intro a
    have h := congrArg (P.D a) hSY
    rw [Derivation.leibniz, D_rho P X hX hS hSY, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul] at h
    linear_combination Y * h - P.D a Y * hSY
  have h2 : ∀ a, P.D a (P.D a Y)
      = 3 * (Y * Y * Y * Y * Y) * (![0, X 1, X 2, X 3] a * ![0, X 1, X 2, X 3] a)
        - Y * Y * Y * P.D a (![0, X 1, X 2, X 3] a) := by
    intro a
    rw [h1 a, map_neg]
    simp only [Derivation.leibniz, smul_eq_mul, h1 a]; ring
  have h3 : Y * Y * (X 1 * X 1 + X 2 * X 2 + X 3 * X 3) = 1 := by
    rw [← hS]; linear_combination (S * Y + 1) * hSY
  simp only [Flat.lap, h2, Fin.sum_univ_four]
  simp [hX, dl]
  linear_combination 3 * (Y * Y * Y) * h3

/-- 帽子の Ricci テンソルの非対角成分。V = c r²/(1 + r²)、T = 1/(1 + r²) -/
theorem cap_ricci_offdiag {U c T : R} (hc : ∀ a, P.D a c = 0)
    (hT : (1 + (X 0 * X 0 + X 1 * X 1 + X 2 * X 2 + X 3 * X 3)) * T = 1)
    (hUV : U * (c * (1 - T)) = 1) (hU : P.lap U = 0) {b d : Fin 4} (hbd : b ≠ d) :
    (P.cfFrame U (c * (1 - T)) hUV).ricT (P.cfFrame U (c * (1 - T)) hUV).Γ b d
      = -16 * (c * (1 - T) * c * (T * T * T) * (X b * X d)) := by
  have h1 : ∀ a, P.D a T = -2 * (T * T * X a) := by
    intro a
    have h := congrArg (P.D a) hT
    rw [Derivation.leibniz, map_add, D_rsq P X hX, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul] at h
    linear_combination T * h - P.D a T * hT
  have h2 : P.D d (c * (1 - T)) = 2 * (c * (T * T * X d)) := by
    rw [Derivation.leibniz, hc, map_sub, Derivation.map_one_eq_zero, h1]
    simp only [smul_eq_mul]; ring
  have h3 : P.D b (P.D d (c * (1 - T))) = -8 * (c * (T * T * T) * (X b * X d)) := by
    have e : P.D b (2 * (c * (T * T * X d))) = 2 * P.D b (c * (T * T * X d)) := by
      rw [two_mul, map_add, two_mul]
    rw [h2, e]
    simp only [Derivation.leibniz, hc, hX, h1, smul_eq_mul, dl, if_neg hbd]; ring
  rw [P.cf_ricci hUV (by simp), P.harm_inv hUV hU, h3]
  simp only [dl, if_neg hbd]; ring

/-- 首の Ricci テンソルの (1,2) 成分。V = c ρ -/
theorem neck_ricci_offdiag {U c S Y : R} (hc : ∀ a, P.D a c = 0)
    (hS : S * S = X 1 * X 1 + X 2 * X 2 + X 3 * X 3) (hSY : S * Y = 1)
    (hUV : U * (c * S) = 1) (hU : P.lap U = 0) :
    (P.cfFrame U (c * S) hUV).ricT (P.cfFrame U (c * S) hUV).Γ 1 2
      = -2 * (c * c * (Y * Y) * (X 1 * X 2)) := by
  have h1 : P.D 2 (c * S) = c * (Y * X 2) := by
    rw [Derivation.leibniz, hc, D_rho P X hX hS hSY]
    simp [smul_eq_mul]
  have h2 : P.D 1 Y = -(Y * Y * Y * X 1) := by
    have h := congrArg (P.D 1) hSY
    rw [Derivation.leibniz, D_rho P X hX hS hSY, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul] at h
    simp only [Matrix.cons_val_one, Matrix.head_cons] at h
    linear_combination Y * h - P.D 1 Y * hSY
  have h3 : P.D 1 (P.D 2 (c * S)) = -(c * (Y * Y * Y) * (X 1 * X 2)) := by
    rw [h1]
    simp only [Derivation.leibniz, hc, hX, h2, smul_eq_mul]
    simp [dl]; ring
  rw [P.cf_ricci hUV (by simp), P.harm_inv hUV hU, h3]
  simp only [dl, if_neg (show (1 : Fin 4) ≠ 2 by decide)]
  linear_combination -2 * (c * c * (Y * Y) * (X 1 * X 2)) * hSY

end algebra

/-! ### 実際の関数の環 -/

section smooth

open CFT.SmoothBridge

variable {n : ℕ} {Ω : Set (Fin n → ℝ)}

/-- 有理数を定数関数として入れる環準同型 -/
noncomputable def ratHomOn (Ω : Set (Fin n → ℝ)) : ℚ →+* SmOn Ω where
  toFun q := constOn (q : ℝ)
  map_one' := by apply Subtype.ext; funext x; simp [constOn]
  map_mul' q r := by apply Subtype.ext; funext x; simp [constOn]
  map_zero' := by apply Subtype.ext; funext x; simp [constOn]
  map_add' q r := by apply Subtype.ext; funext x; simp [constOn]

/-- 開集合の上の C^∞ 関数の環への有理数の作用(定数関数) -/
noncomputable instance ratAlgebraOn (Ω : Set (Fin n → ℝ)) : Algebra ℚ (SmOn Ω) :=
  (ratHomOn Ω).toAlgebra

/-- 偏微分を ℚ 上の導分と見たもの -/
noncomputable def pdQ (hΩ : IsOpen Ω) (i : Fin n) : Derivation ℚ (SmOn Ω) (SmOn Ω) :=
  Derivation.mk'
    { toFun := fun f => pdOn hΩ i f
      map_add' := fun f g => map_add _ f g
      map_smul' := fun q f => by
        show pdOn hΩ i (constOn (q : ℝ) * f) = constOn (q : ℝ) * pdOn hΩ i f
        rw [Derivation.leibniz, pdOn_constOn, smul_zero, add_zero, smul_eq_mul] }
    (fun f g => (pdOn hΩ i).leibniz f g)

theorem pdQ_apply (hΩ : IsOpen Ω) (i : Fin n) (f : SmOn Ω) : pdQ hΩ i f = pdOn hΩ i f := rfl

/-- 座標関数 x_i -/
noncomputable def coordOn (Ω : Set (Fin n → ℝ)) (i : Fin n) : SmOn Ω :=
  ⟨fun x => x.1 i, fun _ =>
    (contDiff_apply ℝ ℝ i).contDiffOn.congr fun x hx => extOn_apply_of_mem hx⟩

/-- ∂_a x_b = δ_ab -/
theorem pdQ_coord (hΩ : IsOpen Ω) (a b : Fin n) :
    pdQ hΩ a (coordOn Ω b) = dl (SmOn Ω) a b := by
  apply Subtype.ext
  funext x
  rw [pdQ_apply, pdOn_apply]
  have h1 : fderivWithin ℝ (extOn (coordOn Ω b : Ω → ℝ)) Ω x
      = fderivWithin ℝ (fun y : Fin n → ℝ => y b) Ω x :=
    fderivWithin_congr (fun y hy => extOn_apply_of_mem hy) (extOn_apply_of_mem x.2)
  have h2 : fderiv ℝ (fun y : Fin n → ℝ => y b) x.1
      = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).hasFDerivAt.fderiv
  rw [h1, fderivWithin_of_isOpen hΩ x.2, h2]
  by_cases h : a = b
  · subst h; simp [dl]
  · simp [dl, h, Pi.single_apply, Ne.symm h]

/-- 開集合の上の実際の偏微分は、Flat の条件をみたす -/
noncomputable def flatOn (hΩ : IsOpen Ω) : Flat (Fin n) (SmOn Ω) where
  D := pdQ hΩ
  comm a b f := pdOn_comm hΩ a b f
  indep a h x := by
    have h1 := h (coordOn Ω x)
    simp only [pdQ_coord] at h1
    simpa [dl] using h1

/-- 正の値をとる C^∞ 関数の平方根 -/
noncomputable def sqrtOn (f : SmOn Ω) (hf : ∀ x : Ω, 0 < (f : Ω → ℝ) x) : SmOn Ω :=
  ⟨fun x => Real.sqrt ((f : Ω → ℝ) x), fun k => by
    refine ((contDiffOn_extOn f k).sqrt fun x hx => ?_).congr fun x hx => ?_
    · rw [extOn_apply_of_mem hx]; exact (hf ⟨x, hx⟩).ne'
    · rw [extOn_apply_of_mem hx, extOn_apply_of_mem hx]⟩

theorem sqrtOn_mul_self (f : SmOn Ω) (hf : ∀ x : Ω, 0 < (f : Ω → ℝ) x) :
    sqrtOn f hf * sqrtOn f hf = f := by
  apply Subtype.ext
  funext x
  exact Real.mul_self_sqrt (hf x).le

theorem constOn_mul (a b : ℝ) : (constOn a * constOn b : SmOn Ω) = constOn (a * b) := rfl

theorem constOn_inv_mul {a : ℝ} (ha : a ≠ 0) : (constOn a⁻¹ * constOn a : SmOn Ω) = 1 := by
  rw [constOn_mul, inv_mul_cancel₀ ha]; rfl

/-! ### 帽子 -/

/-- 帽子の定義域 r ≠ 0 -/
def capDom : Set (Fin 4 → ℝ) := {x | 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3}

theorem capDom_open : IsOpen capDom := isOpen_lt continuous_const (by fun_prop)

/-- r² -/
noncomputable def rsq : SmOn capDom :=
  coordOn capDom 0 * coordOn capDom 0 + coordOn capDom 1 * coordOn capDom 1
    + coordOn capDom 2 * coordOn capDom 2 + coordOn capDom 3 * coordOn capDom 3

theorem rsq_pos (x : capDom) : 0 < (rsq : capDom → ℝ) x := x.2

theorem one_add_rsq_ne (x : capDom) : ((1 + rsq : SmOn capDom) : capDom → ℝ) x ≠ 0 := by
  have h := rsq_pos x
  have e : ((1 + rsq : SmOn capDom) : capDom → ℝ) x = 1 + (rsq : capDom → ℝ) x := rfl
  rw [e]; positivity

/-- 帽子の共形因子 U = (ℓ/2)(1 + 1/r²) -/
noncomputable def capU (l : ℝ) : SmOn capDom :=
  constOn (l / 2) * (1 + invOn rsq fun x => (rsq_pos x).ne')

/-- V = 1/U = (2/ℓ)(1 − 1/(1 + r²)) -/
noncomputable def capV (l : ℝ) : SmOn capDom :=
  constOn (l / 2)⁻¹ * (1 - invOn (1 + rsq) one_add_rsq_ne)

theorem capU_mul_capV {l : ℝ} (hl : l ≠ 0) : capU l * capV l = 1 := by
  have h1 := constOn_inv_mul (Ω := capDom) (a := l / 2) (by simpa using hl)
  have h2 := mul_invOn rsq fun x => (rsq_pos x).ne'
  have h3 := mul_invOn (1 + rsq) one_add_rsq_ne
  simp only [capU, capV]
  generalize invOn rsq _ = W at h2 ⊢
  generalize invOn (1 + rsq) _ = T at h3 ⊢
  linear_combination (1 + W) * (1 - T) * h1 + T * h2 - W * h3

theorem capU_harmonic (l : ℝ) : (flatOn capDom_open).lap (capU l) = 0 := by
  have hW : (flatOn capDom_open).lap (invOn rsq fun x => (rsq_pos x).ne') = 0 :=
    lap_inv_rsq (flatOn capDom_open) (coordOn capDom) (pdQ_coord capDom_open)
      (mul_invOn rsq fun x => (rsq_pos x).ne')
  have h1 : (flatOn capDom_open).lap (1 + invOn rsq fun x => (rsq_pos x).ne') = 0 := by
    rw [← hW]
    simp only [Flat.lap, map_add, Derivation.map_one_eq_zero, zero_add]
  rw [capU, lap_const_mul _ (fun a => pdOn_constOn capDom_open a _), h1, mul_zero]

/-- 帽子の計量 U² δ の正規直交枠とスピン接続 -/
noncomputable def capFrame {l : ℝ} (hl : l ≠ 0) : OFrame (Fin 4) (SmOn capDom) :=
  (flatOn capDom_open).cfFrame (capU l) (capV l) (capU_mul_capV hl)

/-- **Euclid 化した帽子のスピン接続は Yang–Mills 方程式をみたす** -/
theorem cap_yangMills {l : ℝ} (hl : l ≠ 0) (b k d : Fin 4) :
    (capFrame hl).divG (capFrame hl).Γ ((capFrame hl).curv (capFrame hl).Γ) b k d = 0 :=
  (flatOn capDom_open).cf_yangMills (by simp) (capU_mul_capV hl) (capU_harmonic l) b k d

/-- 帽子の Ricci テンソルは 0 でない -/
theorem cap_ricci_ne {l : ℝ} (hl : l ≠ 0) : (capFrame hl).ricT (capFrame hl).Γ 0 1 ≠ 0 := by
  intro h
  have h1 := cap_ricci_offdiag (flatOn capDom_open) (coordOn capDom) (pdQ_coord capDom_open)
    (c := constOn (l / 2)⁻¹) (fun a => pdOn_constOn capDom_open a _)
    (mul_invOn (1 + rsq) one_add_rsq_ne) (capU_mul_capV hl) (capU_harmonic l)
    (show (0 : Fin 4) ≠ 1 by decide)
  have h2 := eq_zero_of_two_mul (eq_zero_of_two_mul (eq_zero_of_two_mul (eq_zero_of_two_mul
    (show 2 * (2 * (2 * (2 * (constOn (l / 2)⁻¹ * (1 - invOn (1 + rsq) one_add_rsq_ne)
      * constOn (l / 2)⁻¹ * (invOn (1 + rsq) one_add_rsq_ne * invOn (1 + rsq) one_add_rsq_ne
        * invOn (1 + rsq) one_add_rsq_ne) * (coordOn capDom 0 * coordOn capDom 1))))) = 0 by linear_combination -(h1.symm.trans h)))))
  have hp : (fun i : Fin 4 => if i = 0 ∨ i = 1 then (1 : ℝ) else 0) ∈ capDom := by
    simp [capDom]
  have h3 := congrFun (congrArg Subtype.val h2) ⟨_, hp⟩
  have hc : (l / 2)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hl)
  have h4 : ((l / 2)⁻¹ * (1 - (1 + (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 : ℝ))⁻¹) * (l / 2)⁻¹
      * ((1 + (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 : ℝ))⁻¹ * (1 + (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 : ℝ))⁻¹
        * (1 + (1 * 1 + 1 * 1 + 0 * 0 + 0 * 0 : ℝ))⁻¹) * (1 * 1)) = 0 := by
    simpa [rsq, invOn, constOn, coordOn] using h3
  have h5 : (l / 2)⁻¹ * (l / 2)⁻¹ = 0 := by
    norm_num at h4 ⊢
    exact h4
  exact hc (mul_self_eq_zero.mp h5)

/-! ### 首 -/

/-- 首の定義域 ρ ≠ 0 -/
def neckDom : Set (Fin 4 → ℝ) := {x | 0 < x 1 * x 1 + x 2 * x 2 + x 3 * x 3}

theorem neckDom_open : IsOpen neckDom := isOpen_lt continuous_const (by fun_prop)

/-- ρ² -/
noncomputable def rhosq : SmOn neckDom :=
  coordOn neckDom 1 * coordOn neckDom 1 + coordOn neckDom 2 * coordOn neckDom 2
    + coordOn neckDom 3 * coordOn neckDom 3

theorem rhosq_pos (x : neckDom) : 0 < (rhosq : neckDom → ℝ) x := x.2

/-- ρ -/
noncomputable def rho : SmOn neckDom := sqrtOn rhosq rhosq_pos

theorem rho_ne (x : neckDom) : (rho : neckDom → ℝ) x ≠ 0 := (Real.sqrt_pos.mpr (rhosq_pos x)).ne'

/-- 首の共形因子 U = ℓ/ρ -/
noncomputable def neckU (l : ℝ) : SmOn neckDom := constOn l * invOn rho rho_ne

/-- V = 1/U = ρ/ℓ -/
noncomputable def neckV (l : ℝ) : SmOn neckDom := constOn l⁻¹ * rho

theorem neckU_mul_neckV {l : ℝ} (hl : l ≠ 0) : neckU l * neckV l = 1 := by
  have h1 := constOn_inv_mul (Ω := neckDom) hl
  have h2 := mul_invOn rho rho_ne
  simp only [neckU, neckV]
  linear_combination rho * invOn rho rho_ne * h1 + h2

theorem neckU_harmonic (l : ℝ) : (flatOn neckDom_open).lap (neckU l) = 0 := by
  have hY : (flatOn neckDom_open).lap (invOn rho rho_ne) = 0 :=
    lap_inv_rho (flatOn neckDom_open) (coordOn neckDom) (pdQ_coord neckDom_open)
      (sqrtOn_mul_self rhosq rhosq_pos) (mul_invOn rho rho_ne)
  rw [neckU, lap_const_mul _ (fun a => pdOn_constOn neckDom_open a _), hY, mul_zero]

/-- 首の計量 U² δ の正規直交枠とスピン接続 -/
noncomputable def neckFrame {l : ℝ} (hl : l ≠ 0) : OFrame (Fin 4) (SmOn neckDom) :=
  (flatOn neckDom_open).cfFrame (neckU l) (neckV l) (neckU_mul_neckV hl)

/-- **Euclid 化した首のスピン接続は Yang–Mills 方程式をみたす** -/
theorem neck_yangMills {l : ℝ} (hl : l ≠ 0) (b k d : Fin 4) :
    (neckFrame hl).divG (neckFrame hl).Γ ((neckFrame hl).curv (neckFrame hl).Γ) b k d = 0 :=
  (flatOn neckDom_open).cf_yangMills (by simp) (neckU_mul_neckV hl) (neckU_harmonic l) b k d

/-- 首の Ricci テンソルは 0 でない -/
theorem neck_ricci_ne {l : ℝ} (hl : l ≠ 0) : (neckFrame hl).ricT (neckFrame hl).Γ 1 2 ≠ 0 := by
  intro h
  have h1 := neck_ricci_offdiag (flatOn neckDom_open) (coordOn neckDom) (pdQ_coord neckDom_open)
    (c := constOn l⁻¹) (fun a => pdOn_constOn neckDom_open a _)
    (sqrtOn_mul_self rhosq rhosq_pos) (mul_invOn rho rho_ne) (neckU_mul_neckV hl) (neckU_harmonic l)
  have h2 := h1.symm.trans h
  -- 両辺に −ℓ²ρ² をかけて 2x₁x₂ = 0 を出す
  have k1 := constOn_inv_mul (Ω := neckDom) hl
  have k2 := mul_invOn rho rho_ne
  have h3 : 2 * (coordOn neckDom 1 * coordOn neckDom 2) = 0 := by
    generalize invOn rho rho_ne = Y at h2 k2
    generalize (constOn l⁻¹ : SmOn neckDom) = c at h2 k1
    generalize (constOn l : SmOn neckDom) = L at k1
    have k3 : c * L * (c * L) * (rho * Y * (rho * Y)) = 1 := by rw [k1, k2]; ring
    linear_combination -(L * L * rho * rho) * h2
      - 2 * (coordOn neckDom 1 * coordOn neckDom 2) * k3
  have h4 := eq_zero_of_two_mul h3
  have hp : (fun i : Fin 4 => if i = 1 ∨ i = 2 then (1 : ℝ) else 0) ∈ neckDom := by
    simp [neckDom]
  have h5 := congrFun (congrArg Subtype.val h4) ⟨_, hp⟩
  simp [coordOn] at h5

end smooth

end CFT.BdR
