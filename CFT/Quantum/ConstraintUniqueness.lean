/-
  鍵 K3（XV.6）：拘束と Yang–Mills の方程式が、W を Ω から符号を除いて決めること。中心拡大の分裂。

  帯 0 < χ < π の中の開集合 U の上の配位 (Ω, W) を考える（U の上で Ω ≠ 0。帽子は |η| < π/2、首は帯の全体）。Einstein 方程式は、Ω の線形の式と拘束 M、N₊、N₋ に分かれる（XV.1）。
  * 同じ Ω に二つの W₁, W₂ があるとき、M から (1 − W₁²)² = (1 − W₂²)²、つまり
      (W₂² − W₁²)(2 − W₁² − W₂²) = 0。N_± から (∂_±W₁)² = (∂_±W₂)²。
    W₁² ≠ W₂² の開集合では W₁² + W₂² = 2 で、微分すると ∂_±W₁ = ∂_±W₂ = 0。すると Yang–Mills の方程式から
    W₁ = W₂ = 0 となり矛盾する。したがって W₁² = W₂²（`w_sq_unique`）。
  * W₁ ≠ 0 の連結な集合の上では、W₂ = W₁ か W₂ = −W₁（`w_unique_up_to_sign`）。
  * Einstein 方程式だけでは W² は決まらない：定数 W = w と Ω = ℓk/sin χ（k = |1 − w²| > 0）はすべて解で、
    w₁² + w₂² = 2 の二つは同じ Ω をもつ（`constraints_not_enough`）。
  * sl(2,ℝ)（跡が 0 の 2 × 2 行列）の中心拡大は分裂する（`sl2_central_extension_splits`）。三本の交換関係だけを使う。
-/
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.CapLinearizedEquations
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Field

set_option maxHeartbeats 1000000

namespace CFT.Residual

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.ReducedAction CFT.NeckIsometry
  CFT.CapLinear CFT.TraceKey

/-! ### 中心拡大 -/

/-- 種類：定理。pr : E → 𝔤 が Lie 環の全射で核が中心に入るとき、𝔤 の三つの元が
    [x₀, x₁] = x₂、[x₀, x₂] = −x₁、[x₁, x₂] = −x₀ をみたせば、同じ関係をみたす持ち上げがある。
    半単純性の一般定理は使わない -/
theorem central_extension_lift {E G : Type*} [LieRing E] [LieAlgebra ℝ E] [LieRing G] [LieAlgebra ℝ G]
    (pr : E →ₗ⁅ℝ⁆ G) (hs : Function.Surjective pr) (hk : ∀ c : E, pr c = 0 → ∀ y : E, ⁅c, y⁆ = 0) {x0 x1 x2 : G}
    (h01 : ⁅x0, x1⁆ = x2) (h02 : ⁅x0, x2⁆ = -x1) (h12 : ⁅x1, x2⁆ = -x0) :
    ∃ y0 y1 y2 : E, pr y0 = x0 ∧ pr y1 = x1 ∧ pr y2 = x2 ∧
      ⁅y0, y1⁆ = y2 ∧ ⁅y0, y2⁆ = -y1 ∧ ⁅y1, y2⁆ = -y0 := by
  obtain ⟨X0, e0⟩ := hs x0
  obtain ⟨X1, e1⟩ := hs x1
  obtain ⟨X2, e2⟩ := hs x2
  have c1 : pr (⁅X0, X1⁆ - X2) = 0 := by rw [LieHom.map_sub, LieHom.map_lie, e0, e1, e2, h01, sub_self]
  have c2 : pr (⁅X0, X2⁆ + X1) = 0 := by rw [LieHom.map_add, LieHom.map_lie, e0, e1, e2, h02, neg_add_cancel]
  have c3 : pr (⁅X1, X2⁆ + X0) = 0 := by rw [LieHom.map_add, LieHom.map_lie, e0, e1, e2, h12, neg_add_cancel]
  have hk' : ∀ c : E, pr c = 0 → ∀ y : E, ⁅y, c⁆ = 0 := fun c hc y => by
    rw [← lie_skew, hk c hc y, neg_zero]
  generalize hC1 : ⁅X0, X1⁆ - X2 = C1 at c1
  generalize hC2 : ⁅X0, X2⁆ + X1 = C2 at c2
  generalize hC3 : ⁅X1, X2⁆ + X0 = C3 at c3
  refine ⟨X0 - C3, X1 - C2, X2 + C1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LieHom.map_sub, c3, sub_zero, e0]
  · rw [LieHom.map_sub, c2, sub_zero, e1]
  · rw [LieHom.map_add, c1, add_zero, e2]
  · rw [lie_sub, sub_lie, sub_lie, hk C3 c3, hk C3 c3, hk' C2 c2, ← hC1]
    abel
  · rw [lie_add, sub_lie, sub_lie, hk C3 c3, hk C3 c3, hk' C1 c1, ← hC2]
    abel
  · rw [lie_add, sub_lie, sub_lie, hk C2 c2, hk C2 c2, hk' C1 c1, ← hC3]
    abel

/-- 種類：定理。𝔤 の基底 x₀, x₁, x₂ が上の三本の関係をみたすとき、中心拡大は分裂する：
    Lie 環の準同型 σ : 𝔤 → E で pr ∘ σ = id となるものがある -/
theorem central_extension_splits {E G : Type*} [LieRing E] [LieAlgebra ℝ E] [LieRing G] [LieAlgebra ℝ G]
    (pr : E →ₗ⁅ℝ⁆ G) (hs : Function.Surjective pr) (hk : ∀ c : E, pr c = 0 → ∀ y : E, ⁅c, y⁆ = 0)
    (b : Basis (Fin 3) ℝ G) (h01 : ⁅b 0, b 1⁆ = b 2) (h02 : ⁅b 0, b 2⁆ = -b 1) (h12 : ⁅b 1, b 2⁆ = -b 0) :
    ∃ σ : G →ₗ⁅ℝ⁆ E, ∀ g, pr (σ g) = g := by
  obtain ⟨y0, y1, y2, p0, p1, p2, r01, r02, r12⟩ := central_extension_lift pr hs hk h01 h02 h12
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
  have h20 : ⁅b 2, b 0⁆ = b 1 := by rw [← lie_skew, h02, neg_neg]
  have h21 : ⁅b 2, b 1⁆ = b 0 := by rw [← lie_skew, h12, neg_neg]
  have r10 : ⁅y1, y0⁆ = -y2 := by rw [← lie_skew, r01]
  have r20 : ⁅y2, y0⁆ = y1 := by rw [← lie_skew, r02, neg_neg]
  have r21 : ⁅y2, y1⁆ = y0 := by rw [← lie_skew, r12, neg_neg]
  let f : G →ₗ[ℝ] E := b.constr ℝ ![y0, y1, y2]
  have f0 : f (b 0) = y0 := b.constr_basis ℝ _ 0
  have f1 : f (b 1) = y1 := b.constr_basis ℝ _ 1
  have f2 : f (b 2) = y2 := b.constr_basis ℝ _ 2
  have ex : ∀ g : G, ∃ u v w : ℝ, g = u • b 0 + v • b 1 + w • b 2 := fun g =>
    ⟨b.repr g 0, b.repr g 1, b.repr g 2, by
      have h := (b.sum_repr g).symm
      rwa [Fin.sum_univ_three] at h⟩
  have hf : ∀ g h : G, f ⁅g, h⁆ = ⁅f g, f h⁆ := by
    intro g h
    obtain ⟨u, v, w, rfl⟩ := ex g
    obtain ⟨u', v', w', rfl⟩ := ex h
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, h01, h02, h12, h10, h20, h21, map_add, map_smul,
      map_neg, map_zero, f0, f1, f2, r01, r02, r12, r10, r20, r21]
  refine ⟨{ f with map_lie' := fun {x y} => hf x y }, fun g => ?_⟩
  obtain ⟨u, v, w, rfl⟩ := ex g
  show pr (f (u • b 0 + v • b 1 + w • b 2)) = _
  rw [map_add, map_add, map_smul, map_smul, map_smul, f0, f1, f2, LieHom.map_add, LieHom.map_add, LieHom.map_smul,
    LieHom.map_smul, LieHom.map_smul, p0, p1, p2]

/-- sl(2,ℝ) の三つの行列（定義）：K₀ = ½(0 1; −1 0)、K₁ = ½(1 0; 0 −1)、K₂ = −½(0 1; 1 0) -/
noncomputable def kM : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0, 1 / 2; -(1 / 2), 0], !![1 / 2, 0; 0, -(1 / 2)], !![0, -(1 / 2); -(1 / 2), 0]]

/-- sl(2,ℝ)：跡が 0 の 2 × 2 行列の Lie 環 -/
abbrev Sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

theorem mem_sl2 (A : Matrix (Fin 2) (Fin 2) ℝ) : A ∈ Sl2 ↔ A 0 0 + A 1 1 = 0 := by
  have h : A ∈ Sl2 ↔ Matrix.trace A = 0 := Iff.rfl
  rw [h, Matrix.trace_fin_two]

theorem kM_mem (i : Fin 3) : kM i ∈ Sl2 := by
  rw [mem_sl2]
  fin_cases i
  · show (0 : ℝ) + 0 = 0; norm_num
  · show (1 / 2 : ℝ) + -(1 / 2) = 0; norm_num
  · show (0 : ℝ) + 0 = 0; norm_num

/-- 跡が 0 の行列の座標（定義） -/
noncomputable def slCoord : Sl2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A.1 0 1 - A.1 1 0, A.1 0 0 - A.1 1 1, -(A.1 0 1 + A.1 1 0)]
  map_add' A B := by
    funext i
    fin_cases i
    · show (A.1 0 1 + B.1 0 1) - (A.1 1 0 + B.1 1 0) = (A.1 0 1 - A.1 1 0) + (B.1 0 1 - B.1 1 0); ring
    · show (A.1 0 0 + B.1 0 0) - (A.1 1 1 + B.1 1 1) = (A.1 0 0 - A.1 1 1) + (B.1 0 0 - B.1 1 1); ring
    · show -((A.1 0 1 + B.1 0 1) + (A.1 1 0 + B.1 1 0)) = -(A.1 0 1 + A.1 1 0) + -(B.1 0 1 + B.1 1 0); ring
  map_smul' c A := by
    funext i
    fin_cases i
    · show c * A.1 0 1 - c * A.1 1 0 = c * (A.1 0 1 - A.1 1 0); ring
    · show c * A.1 0 0 - c * A.1 1 1 = c * (A.1 0 0 - A.1 1 1); ring
    · show -(c * A.1 0 1 + c * A.1 1 0) = c * -(A.1 0 1 + A.1 1 0); ring
  invFun v := ⟨!![v 1 / 2, (v 0 - v 2) / 2; -(v 0 + v 2) / 2, -(v 1) / 2], by
    rw [mem_sl2]
    show v 1 / 2 + -(v 1) / 2 = 0
    ring⟩
  left_inv A := by
    have h := (mem_sl2 A.1).mp A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · show (A.1 0 0 - A.1 1 1) / 2 = A.1 0 0; linarith
    · show ((A.1 0 1 - A.1 1 0) - -(A.1 0 1 + A.1 1 0)) / 2 = A.1 0 1; ring
    · show -((A.1 0 1 - A.1 1 0) + -(A.1 0 1 + A.1 1 0)) / 2 = A.1 1 0; ring
    · show -(A.1 0 0 - A.1 1 1) / 2 = A.1 1 1; linarith
  right_inv v := by
    funext i
    fin_cases i
    · show (v 0 - v 2) / 2 - -(v 0 + v 2) / 2 = v 0; ring
    · show v 1 / 2 - -(v 1) / 2 = v 1; ring
    · show -((v 0 - v 2) / 2 + -(v 0 + v 2) / 2) = v 2; ring

/-- sl(2,ℝ) の基底 K₀, K₁, K₂（定義） -/
noncomputable def slBasis : Basis (Fin 3) ℝ Sl2 := Basis.ofEquivFun slCoord

theorem slBasis_val (i : Fin 3) : (slBasis i).1 = kM i := by
  have h : slBasis i = slCoord.symm (Pi.single i 1) := by
    rw [slBasis, Basis.coe_ofEquivFun]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Function.update_apply]
  rw [h]
  ext a c
  fin_cases i <;> fin_cases a <;> fin_cases c
  · show (0 : ℝ) / 2 = 0; norm_num
  · show ((1 : ℝ) - 0) / 2 = 1 / 2; norm_num
  · show -((1 : ℝ) + 0) / 2 = -(1 / 2); norm_num
  · show -(0 : ℝ) / 2 = 0; norm_num
  · show (1 : ℝ) / 2 = 1 / 2; norm_num
  · show ((0 : ℝ) - 0) / 2 = 0; norm_num
  · show -((0 : ℝ) + 0) / 2 = 0; norm_num
  · show -(1 : ℝ) / 2 = -(1 / 2); norm_num
  · show (0 : ℝ) / 2 = 0; norm_num
  · show ((0 : ℝ) - 1) / 2 = -(1 / 2); norm_num
  · show -((0 : ℝ) + 1) / 2 = -(1 / 2); norm_num
  · show -(0 : ℝ) / 2 = 0; norm_num

/-- 種類：定理。sl(2,ℝ) の基底は、三つの共形 Killing ベクトルと同じ関係をみたす -/
theorem slBasis_brackets : ⁅slBasis 0, slBasis 1⁆ = slBasis 2 ∧ ⁅slBasis 0, slBasis 2⁆ = -slBasis 1 ∧
    ⁅slBasis 1, slBasis 2⁆ = -slBasis 0 := by
  have e : ∀ A B : Sl2, (⁅A, B⁆ : Sl2).1 = A.1 * B.1 - B.1 * A.1 := fun _ _ => rfl
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [e, slBasis_val, slBasis_val, slBasis_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [e, slBasis_val, slBasis_val]
    show _ = -(slBasis 1).1
    rw [slBasis_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [e, slBasis_val, slBasis_val]
    show _ = -(slBasis 0).1
    rw [slBasis_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- 種類：定理。sl(2,ℝ) のどの中心拡大も分裂する。半単純性の一般定理（外部）は使わない -/
theorem sl2_central_extension_splits {E : Type*} [LieRing E] [LieAlgebra ℝ E] (pr : E →ₗ⁅ℝ⁆ Sl2)
    (hs : Function.Surjective pr) (hk : ∀ c : E, pr c = 0 → ∀ y : E, ⁅c, y⁆ = 0) :
    ∃ σ : Sl2 →ₗ⁅ℝ⁆ E, ∀ g, pr (σ g) = g :=
  central_extension_splits pr hs hk slBasis slBasis_brackets.1 slBasis_brackets.2.1 slBasis_brackets.2.2

/-! ### 同じ Ω をもつ二つの W -/

/-- 集合 U の上の Einstein–Yang–Mills の解（定義）：Einstein 方程式の 16 成分と、W の Yang–Mills の方程式 -/
def SolvesEym (U : Set (ℝ × ℝ)) (l : ℝ) (Ω W : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ U, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W p θ) ∧ ∀ p ∈ U, wRes W p = 0

theorem isOpen_strip' : IsOpen strip :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

variable {U : Set (ℝ × ℝ)}

/-- 補題（中）：同じ Ω の Einstein 方程式から、(1 − W²)² と (∂_±W)² が等しい。
    仮定：U は帯の中の開集合、ℓ ≠ 0、U の上で Ω は C² 級で 0 にならない -/
theorem same_sources (hU : IsOpen U) (hUs : U ⊆ strip) {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω U) (hne : ∀ p ∈ U, Ω p ≠ 0) (h1 : ∀ p ∈ U, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W1 p θ)
    (h2 : ∀ p ∈ U, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W2 p θ) {p : ℝ × ℝ} (hp : p ∈ U) :
    (1 - W1 p ^ 2) ^ 2 = (1 - W2 p ^ 2) ^ 2 ∧ (pE W1 p + pC W1 p) ^ 2 = (pE W2 p + pC W2 p) ^ 2 ∧
      (pE W1 p - pC W1 p) ^ 2 = (pE W2 p - pC W2 p) ^ 2 := by
  obtain ⟨η, χ⟩ := p
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hUs hp).1 (hUs hp).2).ne'
  have ht : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have hO : (Ω (η, χ))⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hne _ hp))
  have key : ∀ W : ℝ × ℝ → ℝ, (∀ p ∈ U, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω W p θ) →
      num00 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ))
        (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) = 0 ∧
      num01 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ))
        (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) = 0 ∧
      num11 l (sin χ) (cos χ) (Ω (η, χ)) (pE Ω (η, χ)) (pC Ω (η, χ)) (pE (pE Ω) (η, χ))
        (pE (pC Ω) (η, χ)) (pC (pC Ω) (η, χ)) (W (η, χ)) (pE W (η, χ)) (pC W (η, χ)) = 0 := by
    intro W h
    have z := (eymRes_zero_iff l Ω W (η, χ) (π / 2)).mpr (h _ hp _ ht)
    have a := (eymRes_eq hU l (W := W) hΩ hp hs ht (hne _ hp) 0 0).symm.trans (z 0 0)
    have b := (eymRes_eq hU l (W := W) hΩ hp hs ht (hne _ hp) 0 1).symm.trans (z 0 1)
    have c := (eymRes_eq hU l (W := W) hΩ hp hs ht (hne _ hp) 1 1).symm.trans (z 1 1)
    exact ⟨(mul_eq_zero.mp a).resolve_right hO, (mul_eq_zero.mp b).resolve_right hO,
      (mul_eq_zero.mp c).resolve_right hO⟩
  obtain ⟨a1, b1, c1⟩ := key W1 h1
  obtain ⟨a2, b2, c2⟩ := key W2 h2
  have hg : (sin χ)⁻¹ ≠ 0 := inv_ne_zero hs
  unfold num00 at a1 a2
  unfold num01 at b1 b2
  unfold num11 at c1 c2
  generalize (sin χ)⁻¹ = g at *
  have n2 : l * l * (g * g) ≠ 0 := mul_ne_zero (mul_ne_zero hl hl) (mul_ne_zero hg hg)
  have n4 : l * l * (g * g) * (g * g) ≠ 0 := mul_ne_zero n2 (mul_ne_zero hg hg)
  refine ⟨mul_left_cancel₀ n4 ?_, mul_left_cancel₀ n2 ?_, mul_left_cancel₀ n2 ?_⟩
  · linear_combination (-1 / 2 : ℝ) * (a1 - c1) + (1 / 2 : ℝ) * (a2 - c2)
  · linear_combination (-1 / 4 : ℝ) * (a1 + c1 + 2 * b1) + (1 / 4 : ℝ) * (a2 + c2 + 2 * b2)
  · linear_combination (-1 / 4 : ℝ) * (a1 + c1 - 2 * b1) + (1 / 4 : ℝ) * (a2 + c2 - 2 * b2)

/-- 補題（軽）：近くで W₁² + W₂² = 2 なら W₁∂W₁ + W₂∂W₂ = 0 -/
theorem sum_sq_deriv {W1 W2 : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (d1 : DifferentiableAt ℝ W1 p) (d2 : DifferentiableAt ℝ W2 p)
    (h : ∀ᶠ q in 𝓝 p, W1 q ^ 2 + W2 q ^ 2 = 2) :
    W1 p * pE W1 p + W2 p * pE W2 p = 0 ∧ W1 p * pC W1 p + W2 p * pC W2 p = 0 := by
  obtain ⟨η, χ⟩ := p
  have hE : Tendsto (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (𝓝 η) (𝓝 (η, χ)) :=
    (continuous_id.prod_mk continuous_const).continuousAt
  have hC : Tendsto (fun s : ℝ => ((η, s) : ℝ × ℝ)) (𝓝 χ) (𝓝 (η, χ)) :=
    (continuous_const.prod_mk continuous_id).continuousAt
  constructor
  · have a := ((line_pE d1).mul (line_pE d1)).add ((line_pE d2).mul (line_pE d2))
    have b : HasDerivAt (fun s : ℝ => W1 (s, χ) * W1 (s, χ) + W2 (s, χ) * W2 (s, χ)) 0 η :=
      (hasDerivAt_const η (2 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hE.eventually h] with s hs
        linear_combination hs)
    have c := a.unique b
    linear_combination (1 / 2 : ℝ) * c
  · have a := ((line_pC d1).mul (line_pC d1)).add ((line_pC d2).mul (line_pC d2))
    have b : HasDerivAt (fun s : ℝ => W1 (η, s) * W1 (η, s) + W2 (η, s) * W2 (η, s)) 0 χ :=
      (hasDerivAt_const χ (2 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hC.eventually h] with s hs
        linear_combination hs)
    have c := a.unique b
    linear_combination (1 / 2 : ℝ) * c

/-- 補題（軽）：x a + y b = 0、a² = b²、x² ≠ y² なら a = 0 -/
theorem factor_zero {x y a b : ℝ} (h : x * a + y * b = 0) (hab : a ^ 2 = b ^ 2) (hxy : x ^ 2 ≠ y ^ 2) : a = 0 := by
  have e : (x ^ 2 - y ^ 2) * a ^ 2 = 0 := by
    linear_combination (x * a - y * b) * h - y ^ 2 * hab
  exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hxy))

/-- 補題（中）：近くで ∂W = 0 で、点で Yang–Mills の方程式をみたすなら W(1 − W²) = 0 -/
theorem const_field_zero {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) (hE : ∀ᶠ q in 𝓝 p, pE W q = 0)
    (hC : ∀ᶠ q in 𝓝 p, pC W q = 0) (h : wRes W p = 0) : W p * (1 - W p * W p) = 0 := by
  have a : pE (pE W) p = 0 := (pE_congr (h := fun _ => 0) hE).trans (pE_const 0 p)
  have b : pC (pC W) p = 0 := (pC_congr (h := fun _ => 0) hC).trans (pC_const 0 p)
  unfold wRes at h
  rw [a, b] at h
  have hs : (sin p.2)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne')
  have e : W p * (1 - W p * W p) * (sin p.2)⁻¹ ^ 2 = 0 := by linear_combination -h
  exact (mul_eq_zero.mp e).resolve_right hs

/-- 種類：定理（重）。Einstein–Yang–Mills の解では、Ω が W² を決める。
    仮定：U は帯の中の開集合、ℓ ≠ 0、U の上で Ω は C² 級で 0 にならず、W₁, W₂ は C² 級。
    帽子は U = capDom、首は U = 帯 で入る（`cap_solves`、`neck_solves`） -/
theorem w_sq_unique (hU : IsOpen U) (hUs : U ⊆ strip) {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω U) (hne : ∀ p ∈ U, Ω p ≠ 0) (c1 : ContDiffOn ℝ 2 W1 U) (c2 : ContDiffOn ℝ 2 W2 U)
    (h1 : SolvesEym U l Ω W1) (h2 : SolvesEym U l Ω W2) : ∀ p ∈ U, W1 p ^ 2 = W2 p ^ 2 := by
  intro p hp
  by_contra hcon
  have hO := hU
  have src := fun q (hq : q ∈ U) => same_sources hU hUs hl hΩ hne h1.1 h2.1 hq
  -- 近くで W₁² ≠ W₂²、したがって W₁² + W₂² = 2
  have ev : ∀ᶠ q in 𝓝 p, q ∈ U ∧ W1 q ^ 2 ≠ W2 q ^ 2 := by
    have a1 : ContinuousAt W1 p := (diff_of_C2 hO c1 hp).continuousAt
    have a2 : ContinuousAt W2 p := (diff_of_C2 hO c2 hp).continuousAt
    have b1 : ∀ᶠ q in 𝓝 p, q ∈ U := hO.mem_nhds hp
    have b2 : ContinuousAt (fun q => W1 q ^ 2 - W2 q ^ 2) p := (a1.pow 2).sub (a2.pow 2)
    have b3 : ∀ᶠ q in 𝓝 p, W1 q ^ 2 - W2 q ^ 2 ≠ 0 := b2.eventually_ne (sub_ne_zero.mpr hcon)
    filter_upwards [b1, b3] with q h1 h2
    exact ⟨h1, sub_ne_zero.mp h2⟩
  have sum2 : ∀ q ∈ U, W1 q ^ 2 ≠ W2 q ^ 2 → W1 q ^ 2 + W2 q ^ 2 = 2 := by
    intro q hq hn
    have e : (W2 q ^ 2 - W1 q ^ 2) * (2 - W1 q ^ 2 - W2 q ^ 2) = 0 := by linear_combination (src q hq).1
    have := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
    linarith
  -- その開集合の上で微分は 0
  have grad : ∀ᶠ q in 𝓝 p, (pE W1 q = 0 ∧ pC W1 q = 0) ∧ (pE W2 q = 0 ∧ pC W2 q = 0) := by
    filter_upwards [ev.eventually_nhds] with q hq
    obtain ⟨hqs, hqn⟩ := hq.self_of_nhds
    obtain ⟨g1, g2⟩ := sum_sq_deriv (diff_of_C2 hO c1 hqs) (diff_of_C2 hO c2 hqs)
      (hq.mono fun r hr => sum2 r hr.1 hr.2)
    obtain ⟨-, s1, s2⟩ := src q hqs
    have u1 := factor_zero (x := W1 q) (y := W2 q) (by linear_combination g1 + g2) s1 hqn
    have u2 := factor_zero (x := W1 q) (y := W2 q) (by linear_combination g1 - g2) s2 hqn
    have v1 := factor_zero (x := W2 q) (y := W1 q) (by linear_combination g1 + g2) s1.symm (Ne.symm hqn)
    have v2 := factor_zero (x := W2 q) (y := W1 q) (by linear_combination g1 - g2) s2.symm (Ne.symm hqn)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have f1 := const_field_zero (hUs hp) (grad.mono fun q h => h.1.1) (grad.mono fun q h => h.1.2) (h1.2 p hp)
  have f2 := const_field_zero (hUs hp) (grad.mono fun q h => h.2.1) (grad.mono fun q h => h.2.2) (h2.2 p hp)
  have s := sum2 p hp hcon
  rcases mul_eq_zero.mp f1 with a | a
  · rcases mul_eq_zero.mp f2 with b | b
    · rw [a, b] at s; norm_num at s
    · rw [a] at s
      nlinarith
  · exact hcon (by nlinarith)

/-- 種類：定理。W₁ ≠ 0 の連結な集合の上では、W₂ = W₁ か W₂ = −W₁（符号を除いて決まる） -/
theorem w_unique_up_to_sign (hU : IsOpen U) (hUs : U ⊆ strip) {l : ℝ} (hl : l ≠ 0) {Ω W1 W2 : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω U) (hne : ∀ p ∈ U, Ω p ≠ 0) (c1 : ContDiffOn ℝ 2 W1 U) (c2 : ContDiffOn ℝ 2 W2 U)
    (h1 : SolvesEym U l Ω W1) (h2 : SolvesEym U l Ω W2) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hSs : S ⊆ U)
    (h0 : ∀ p ∈ S, W1 p ≠ 0) : (∀ p ∈ S, W2 p = W1 p) ∨ ∀ p ∈ S, W2 p = -W1 p := by
  have hsq : EqOn (W2 ^ 2) (W1 ^ 2) S := fun p hp => (w_sq_unique hU hUs hl hΩ hne c1 c2 h1 h2 p (hSs hp)).symm
  rcases hS.eq_or_eq_neg_of_sq_eq (c2.continuousOn.mono hSs) (c1.continuousOn.mono hSs) hsq
    (fun hp => h0 _ hp) with h | h
  · exact Or.inl fun p hp => h hp
  · exact Or.inr fun p hp => h hp

/-- 種類：定理。W → −W は解を解に移す（符号は区別できない） -/
theorem solves_neg (hU : IsOpen U) (hUs : U ⊆ strip) {l : ℝ} {Ω W : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω U)
    (hne : ∀ p ∈ U, Ω p ≠ 0) (h : SolvesEym U l Ω W) : SolvesEym U l Ω (fun q => -W q) := by
  have nE : ∀ (f : ℝ × ℝ → ℝ), pE (fun q => -f q) = fun q => -pE f q := fun f => funext fun q => pE_neg f q
  have nC : ∀ (f : ℝ × ℝ → ℝ), pC (fun q => -f q) = fun q => -pC f q := fun f => funext fun q => pC_neg f q
  constructor
  · rintro ⟨η, χ⟩ hp θ hθ
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi (hUs hp).1 (hUs hp).2).ne'
    have z := (eymRes_zero_iff l Ω W (η, χ) θ).mpr (h.1 _ hp θ hθ)
    refine (eymRes_zero_iff l Ω _ (η, χ) θ).mp fun i j => ?_
    rw [← z i j, eymRes_eq hU l hΩ hp hs hθ (hne _ hp), eymRes_eq hU l hΩ hp hs hθ (hne _ hp), nE, nC]
    unfold resT num00 num01 num11 num22
    simp only [neg_mul_neg]
  · intro p hp
    have a := h.2 p hp
    unfold wRes at a ⊢
    rw [nE, nC, nE, nC]
    beta_reduce
    linear_combination -a

/-- 種類：例。首 Ω = ℓ/sin χ、W = 0 は、帯の全体で解 -/
theorem neck_solves {l : ℝ} (hl : l ≠ 0) : SolvesEym strip l (neckO l) (fun _ => 0) := by
  refine ⟨fun p hp θ hθ => (neck_eym l hl p.1 p.2 hp.1 hp.2).1 θ hθ, fun p _ => ?_⟩
  have e1 : pE (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pE_const 0 q
  have e2 : pC (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pC_const 0 q
  unfold wRes
  rw [e1, e2, pE_const, pC_const]
  ring

theorem capDom_sub : capDom ⊆ strip := fun _ hp => hp.2

/-- 種類：例。帽子 Ω = ℓ cos η、W = cos χ は、範囲 |η| < π/2、0 < χ < π で解で、Ω ≠ 0 -/
theorem cap_solves {l : ℝ} (hl : l ≠ 0) : SolvesEym capDom l (fun q => l * cos q.1) (fun q => cos q.2) ∧
    ∀ p ∈ capDom, (fun q : ℝ × ℝ => l * cos q.1) p ≠ 0 := by
  have hc : ∀ p ∈ capDom, (fun q : ℝ × ℝ => l * cos q.1) p ≠ 0 := fun p hp =>
    mul_ne_zero hl (cos_pos_of_mem_Ioo ⟨hp.1.1, hp.1.2⟩).ne'
  have eO : orbO l e0 e2 = fun q => l * cos q.1 := funext fun q => (cap_eq l q.1 q.2).1
  have eW : orbW e2 = fun q => cos q.2 := funext fun q => (cap_eq l q.1 q.2).2
  refine ⟨⟨fun p hp θ hθ => ?_, ?_⟩, hc⟩
  · have h := (orbit_eym l e0 e2 ortho_cap p.1 p.2 hp.2.1 hp.2.2).1 θ hθ (by rw [eO]; exact hc p hp)
    rw [eO, eW] at h
    exact h
  · rintro ⟨η, χ⟩ hp
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
    obtain ⟨-, -, -, k1, k2⟩ := CFT.CapLinear.cap_partials l η χ
    unfold wRes
    rw [k1, k2]
    show 0 - -cos χ - cos χ * (1 - cos χ * cos χ) * (sin χ)⁻¹ ^ 2 = 0
    have hx := sin_sq_add_cos_sq χ
    have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
    linear_combination (cos χ * (sin χ)⁻¹ ^ 2) * hx - (cos χ * (sin χ * (sin χ)⁻¹ + 1)) * hi

/-- 種類：反例。Einstein 方程式（拘束 M、N_±）だけでは W² は決まらない。
    定数 W = w は、k = |1 − w²| ≠ 0 なら Ω = ℓk/sin χ で Einstein 方程式の 16 成分をみたす。
    w₁ = 1/2 と w₂ = √7/2 は同じ k = 3/4 をもつ。w = 0, ±1 以外は Yang–Mills の方程式をみたさない -/
theorem constraints_not_enough {l : ℝ} (hl : l ≠ 0) :
    (∀ w k : ℝ, k ≠ 0 → (1 - w ^ 2) ^ 2 = k ^ 2 → ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 →
      EymFull l (neckO (l * k)) (fun _ => w) p θ) ∧
    (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = (3 / 4 : ℝ) ^ 2 ∧ (1 - (√7 / 2) ^ 2) ^ 2 = (3 / 4 : ℝ) ^ 2 ∧
    (1 / 2 : ℝ) ^ 2 ≠ (√7 / 2) ^ 2 ∧
    ∀ w : ℝ, w * (1 - w * w) ≠ 0 → ∀ p ∈ strip, wRes (fun _ => w) p ≠ 0 := by
  have h7 : √7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · rintro w k hk hw ⟨η, χ⟩ hp θ hθ
    have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    have hlk : l * k ≠ 0 := mul_ne_zero hl hk
    have hne : neckO (l * k) (η, χ) ≠ 0 := div_ne_zero hlk hs
    have hC2 : ContDiffOn ℝ 2 (neckO (l * k)) strip :=
      contDiffOn_const.div (Real.contDiff_sin.comp contDiff_snd).contDiffOn
        fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
    rw [eymFull_iff_eymAt l _ _ hC2 η χ θ hp.1 hp.2 hθ hne]
    have a := (eymFull_iff_eymAt (l * k) _ _ hC2 η χ θ hp.1 hp.2 hθ hne).mp
      ((neck_eym (l * k) hlk η χ hp.1 hp.2).1 θ hθ)
    unfold EymAt at a ⊢
    rw [pE_const, pC_const] at a ⊢
    obtain ⟨a0, a1, a2, a3⟩ := a
    refine ⟨a0.trans ?_, a1.trans ?_, a2.trans ?_, a3.trans ?_⟩
    · beta_reduce; rw [hw]; ring
    · ring
    · beta_reduce; rw [hw]; ring
    · beta_reduce; rw [hw]; ring
  · rw [div_pow, h7]; norm_num
  · rw [div_pow (√7), h7]; norm_num
  · intro w hw p hp h
    exact hw (const_field_zero hp (Eventually.of_forall fun q => pE_const w q)
      (Eventually.of_forall fun q => pC_const w q) h)

end CFT.Residual
