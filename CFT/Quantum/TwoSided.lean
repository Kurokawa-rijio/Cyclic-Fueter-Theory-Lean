/-
  XV.13 の部品（B）：左右両方の向きをもつ具体的な作用素。

  空間は ℤ →₀ (ℂ[x] ⊗ ℂ[x])。一つめが左、二つめが右の振動子で、番号 0 の作用素は左右で共通。
  U_{s,t} は左右の頂点作用素の積である。任意の電荷 A, B, D で次をみたす（`two_sided_model`）。
  * 左右の j, k, w はどちらも `Grav` をみたし、互いに交換する。
  * U_{s,t} は、左右それぞれについて `GVert` をみたし、[T_0 − T'_0, U_{s,t}] = (t − s)U_{s,t}（平行移動での正しい変わり方）をみたす。
  したがって `VertexWeight` の `cross_eq` の仮定は、すべてこの具体例でみたされる（`two_sided_closure`）。
-/
import CFT.Quantum.VertexModel
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.Derivation

set_option maxHeartbeats 1000000

namespace CFT.TwoS -- 再

open CFT.Vir CFT.GravC CFT.VertW CFT.VertM Finset
open scoped TensorProduct

/-! ### 次数の作用素 -/

/-- 次数 N：x_{i,n} ↦ n x_{i,n} となる微分（定義） -/
noncomputable def Nd : Derivation ℂ R R := MvPolynomial.mkDerivation ℂ fun i : Fin 3 × ℕ => (i.2 : ℂ) • MvPolynomial.X i

theorem Nd_X (i : Fin 3 × ℕ) : Nd (MvPolynomial.X i) = (i.2 : ℂ) • MvPolynomial.X i := MvPolynomial.mkDerivation_X _ _ _

theorem Nd_C (r : ℂ) : Nd (MvPolynomial.C r) = 0 := MvPolynomial.derivation_C _ _

theorem Nd_yy (c : Fin 3 → ℂ) (n : ℕ) : Nd (yy c n) = (n : ℂ) • yy c n := by
  unfold yy
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, Nd_X, smul_comm]

theorem Nd_E (c : Fin 3 → ℂ) : ∀ d : ℤ, Nd (E (yy c) d) = (d : ℂ) • E (yy c) d := by
  have main : ∀ N : ℕ, ∀ d : ℤ, d ≤ N → Nd (E (yy c) d) = (d : ℂ) • E (yy c) d := by
    intro N
    induction N with
    | zero =>
      intro d hd
      rcases (show d ≤ 0 by exact_mod_cast hd).lt_or_eq with h | rfl
      · rw [E_neg _ h, map_zero, smul_zero]
      · have : E (yy c) 0 = 1 := by unfold E; rw [if_neg (by omega)]; simp [e]
        rw [this, Derivation.map_one_eq_zero]
        simp
    | succ N ih =>
      intro d hd
      by_cases hdN : d ≤ N
      · exact ih d hdN
      have hd1 : (d : ℂ) ≠ 0 := by
        have : d ≠ 0 := by omega
        exact_mod_cast this
      have h0 := E_rec (yy c) d (N + 1) (by exact_mod_cast hd)
      have h1 := congrArg Nd h0
      rw [Derivation.map_smul, map_sum] at h1
      have t : ∀ k ∈ range (N + 1), Nd (yy c (k + 1) * E (yy c) (d - (k + 1)))
          = (d : ℂ) • (yy c (k + 1) * E (yy c) (d - (k + 1))) := fun k _ => by
        rw [Derivation.leibniz, ih (d - (k + 1)) (by push_cast at hd; omega), Nd_yy, smul_eq_mul, smul_eq_mul,
          mul_smul_comm, mul_smul_comm, mul_comm (E (yy c) _) (yy c (k + 1)), ← add_smul]
        congr 1
        push_cast
        ring
      rw [sum_congr rfl t, ← smul_sum, ← h0] at h1
      exact smul_right_injective _ hd1 h1
  intro d
  exact main d.toNat d (by omega)

/-- u の次数もあわせた次数（定義） -/
noncomputable def mN : Polynomial R →ₗ[ℂ] Polynomial R :=
  Polynomial.lsum fun d => ((Polynomial.monomial d).restrictScalars ℂ).comp (Nd.toLinearMap + (d : ℂ) • LinearMap.id)

theorem mN_mono (d : ℕ) (r : R) : mN (Polynomial.monomial d r) = Polynomial.monomial d (Nd r + (d : ℂ) • r) := by
  unfold mN
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

theorem mN_mul (n : ℕ) (r : R) (g : Polynomial R) : mN (g * Polynomial.monomial n r)
    = mN g * Polynomial.monomial n r + g * Polynomial.monomial n (Nd r + (n : ℂ) • r) := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq => rw [add_mul, mN.map_add, mN.map_add, hp, hq]; ring
  | h_monomial d x =>
    rw [Polynomial.monomial_mul_monomial, mN_mono, mN_mono, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial, ← map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1
    simp only [MvPolynomial.smul_eq_C_mul]
    push_cast
    rw [map_add]
    ring

theorem sg_Nd (c : Fin 3 → ℂ) (f : R) : sg c (Nd f) = mN (sg c f) := by
  induction f using MvPolynomial.induction_on with
  | h_C a =>
    have : sg c (MvPolynomial.C a) = Polynomial.monomial 0 (MvPolynomial.C a) := by
      unfold sg
      rw [MvPolynomial.aeval_C]
      rfl
    rw [this, mN_mono, Nd_C, map_zero]
    simp
  | h_add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | h_X p l hp =>
    have hX : sg c (MvPolynomial.X l) = Polynomial.monomial 0 (MvPolynomial.X l)
        - Polynomial.monomial l.2 (MvPolynomial.C (c l.1)) := by
      unfold sg
      rw [MvPolynomial.aeval_X]
      rfl
    have h0 : ((0 : ℕ) : ℂ) • (MvPolynomial.X l : R) = 0 := by simp
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hp, Nd_X, map_smul, hX, mul_sub,
      map_sub, mN_mul, mN_mul, Nd_C, zero_add, Nd_X, h0, add_zero]
    have h1 : ∀ (d : ℕ) (r : R), Polynomial.monomial d ((l.2 : ℂ) • r) = (l.2 : ℂ) • Polynomial.monomial d r :=
      fun d r => (Polynomial.smul_monomial _ _ _).symm
    rw [h1, h1]
    simp only [Algebra.smul_def]
    ring

theorem La_Nd (c : Fin 3 → ℂ) (s : ℤ) (g : Polynomial R) :
    Nd (La (yy c) s g) = La (yy c) s (mN g) - (s : ℂ) • La (yy c) s g := by
  induction g using Polynomial.induction_on' with
  | h_add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, smul_add]; abel
  | h_monomial d x =>
    rw [mN_mono, La_mono, La_mono, Derivation.leibniz, Nd_E, smul_eq_mul, smul_eq_mul, mul_add, mul_smul_comm,
      mul_smul_comm, mul_comm x]
    push_cast
    module

theorem vo_Nd (c' c : Fin 3 → ℂ) (s : ℤ) (f : R) : Nd (vo c' c s f) = vo c' c s (Nd f) - (s : ℂ) • vo c' c s f := by
  rw [vo_apply, vo_apply, La_Nd, sg_Nd]

/-! ### 左右の作用素 -/

/-- 左右のテンソル積（定義） -/
def T2 : Type := R ⊗[ℂ] R

noncomputable instance : AddCommGroup T2 := inferInstanceAs (AddCommGroup (R ⊗[ℂ] R))
noncomputable instance : Module ℂ T2 := inferInstanceAs (Module ℂ (R ⊗[ℂ] R))

/-- 純テンソル（定義） -/
noncomputable def tp (f g : R) : T2 := f ⊗ₜ[ℂ] g

@[inherit_doc] local infixl:100 " ⊠ " => tp

/-- 作用素のテンソル積（定義） -/
noncomputable def tm (F G : Module.End ℂ R) : Module.End ℂ T2 := TensorProduct.map F G

theorem tm_tp (F G : Module.End ℂ R) (f g : R) : tm F G (f ⊠ g) = F f ⊠ G g := TensorProduct.map_tmul F G f g
theorem tp_addl (f f' g : R) : (f + f') ⊠ g = f ⊠ g + f' ⊠ g := TensorProduct.add_tmul f f' g
theorem tp_addr (f g g' : R) : f ⊠ (g + g') = f ⊠ g + f ⊠ g' := TensorProduct.tmul_add f g g'
theorem tp_smull (r : ℂ) (f g : R) : (r • f) ⊠ g = r • (f ⊠ g) := (TensorProduct.smul_tmul' r f g).symm
theorem tp_smulr (r : ℂ) (f g : R) : f ⊠ (r • g) = r • (f ⊠ g) := TensorProduct.tmul_smul r f g
theorem tp_zerol (g : R) : (0 : R) ⊠ g = 0 := TensorProduct.zero_tmul R g
theorem tp_zeror (f : R) : f ⊠ (0 : R) = 0 := TensorProduct.tmul_zero R f
theorem tp_subl (f f' g : R) : (f - f') ⊠ g = f ⊠ g - f' ⊠ g := TensorProduct.sub_tmul f f' g
theorem tp_subr (f g g' : R) : f ⊠ (g - g') = f ⊠ g - f ⊠ g' := TensorProduct.tmul_sub f g g'
theorem tp_negr (f g : R) : f ⊠ (-g) = -(f ⊠ g) := TensorProduct.tmul_neg f g

theorem tp_ind {C : T2 → Prop} (x : T2) (h0 : C 0) (h1 : ∀ f g, C (f ⊠ g)) (h2 : ∀ x y, C x → C y → C (x + y)) : C x :=
  TensorProduct.induction_on (motive := C) x h0 h1 h2

/-- 空間（略記） -/
abbrev S2 := ℤ →₀ T2

/-- t ごとの作用素を並べ、t を δ だけずらす（定義） -/
noncomputable def bl (δ : ℤ) (F : ℤ → Module.End ℂ T2) : Module.End ℂ S2 :=
  Finsupp.lsum ℂ fun t : ℤ => (Finsupp.lsingle (t + δ)).comp (F t)

theorem bl_single (δ : ℤ) (F : ℤ → Module.End ℂ T2) (t : ℤ) (x : T2) :
    bl δ F (Finsupp.single t x) = Finsupp.single (t + δ) (F t x) := by
  unfold bl
  rw [Finsupp.lsum_single]
  rfl

theorem bl0_single (F : ℤ → Module.End ℂ T2) (t : ℤ) (x : T2) :
    bl 0 F (Finsupp.single t x) = Finsupp.single t (F t x) := by rw [bl_single, add_zero]

/-- 純テンソルで等しければ等しい -/
theorem ext2 {F G : Module.End ℂ S2} (h : ∀ t f g, F (Finsupp.single t (f ⊠ g)) = G (Finsupp.single t (f ⊠ g))) :
    F = G := by
  refine Finsupp.lhom_ext fun t x => ?_
  refine tp_ind (C := fun x => F (Finsupp.single t x) = G (Finsupp.single t x)) x ?_ (h t) fun x y hx hy => ?_
  · beta_reduce; rw [Finsupp.single_zero, map_zero, map_zero]
  · beta_reduce at hx hy ⊢; rw [Finsupp.single_add, map_add, map_add, hx, hy]

theorem fin2 (F : ℤ → Module.End ℂ S2)
    (hF : ∀ t f g, ∃ N : ℤ, ∀ l, N ≤ l → F l (Finsupp.single t (f ⊠ g)) = 0) (v : S2) :
    ∃ N : ℤ, ∀ l, N ≤ l → F l v = 0 := by
  have add : ∀ x y : S2, (∃ N : ℤ, ∀ l, N ≤ l → F l x = 0) → (∃ N : ℤ, ∀ l, N ≤ l → F l y = 0) →
      ∃ N : ℤ, ∀ l, N ≤ l → F l (x + y) = 0 := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun l hl => by
      rw [map_add, hN l (le_trans (le_max_left _ _) hl), hM l (le_trans (le_max_right _ _) hl), add_zero]⟩
  induction v using Finsupp.induction_linear with
  | h0 => exact ⟨0, fun l _ => map_zero _⟩
  | hadd f g hf hg => exact add _ _ hf hg
  | hsingle t x =>
    refine tp_ind (C := fun x => ∃ N : ℤ, ∀ l, N ≤ l → F l (Finsupp.single t x) = 0) x ⟨0, fun l _ => by rw [Finsupp.single_zero, map_zero]⟩ (hF t) fun x y hx hy => ?_
    beta_reduce at hx hy ⊢
    rw [Finsupp.single_add]
    exact add _ _ hx hy

/-- 左右の振動子（定義） -/
noncomputable def JL (a b : Fin 3) (q : ℂ) (m : ℤ) : Module.End ℂ S2 := bl 0 fun t => tm (mo a b (t * q) m) 1
noncomputable def JRt (a b : Fin 3) (q : ℂ) (m : ℤ) : Module.End ℂ S2 := bl 0 fun t => tm 1 (mo a b (t * q) m)

theorem JL_s (a b : Fin 3) (q : ℂ) (m t : ℤ) (f g : R) :
    JL a b q m (Finsupp.single t (f ⊠ g)) = Finsupp.single t (mo a b (t * q) m f ⊠ g) := by
  unfold JL
  rw [bl0_single, tm_tp]
  rfl

theorem JRt_s (a b : Fin 3) (q : ℂ) (m t : ℤ) (f g : R) :
    JRt a b q m (Finsupp.single t (f ⊠ g)) = Finsupp.single t (f ⊠ mo a b (t * q) m g) := by
  unfold JRt
  rw [bl0_single, tm_tp]
  rfl

theorem JL_comm (a b c d : Fin 3) (q q' : ℂ) (m n : ℤ) : JL a b q m * JL c d q' n = JL c d q' n * JL a b q m
    + (if m + n = 0 ∧ ((0 < m ∧ b = c) ∨ (m < 0 ∧ a = d)) then (m : ℂ) else 0) • 1 := by
  refine ext2 fun t f g => ?_
  have := LinearMap.congr_fun (mo_comm a b c d (t * q) (t * q') m n) f
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply] at this ⊢
  rw [JL_s, JL_s, JL_s, JL_s, this, tp_addl, tp_smull, Finsupp.single_add,
    Finsupp.smul_single]

theorem JRt_comm (a b c d : Fin 3) (q q' : ℂ) (m n : ℤ) : JRt a b q m * JRt c d q' n = JRt c d q' n * JRt a b q m
    + (if m + n = 0 ∧ ((0 < m ∧ b = c) ∨ (m < 0 ∧ a = d)) then (m : ℂ) else 0) • 1 := by
  refine ext2 fun t f g => ?_
  have := LinearMap.congr_fun (mo_comm a b c d (t * q) (t * q') m n) g
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply] at this ⊢
  rw [JRt_s, JRt_s, JRt_s, JRt_s, this, tp_addr, tp_smulr, Finsupp.single_add,
    Finsupp.smul_single]

theorem JL_JR (a b c d : Fin 3) (q q' : ℂ) (m n : ℤ) : JL a b q m * JRt c d q' n = JRt c d q' n * JL a b q m := by
  refine ext2 fun t f g => ?_
  simp only [LinearMap.mul_apply]
  rw [JL_s, JRt_s, JL_s, JRt_s]

theorem mo_fin (a b : Fin 3) (z : ℂ) (f : R) : ∃ N : ℤ, ∀ l, N ≤ l → mo a b z l f = 0 := by
  obtain ⟨N, hN⟩ := op_fin a b f
  exact ⟨max N 1, fun l hl => by unfold mo; rw [if_neg (by omega), hN l (by omega)]⟩

theorem JL_fin (a b : Fin 3) (q : ℂ) (v : S2) : ∃ N : ℤ, ∀ l, N ≤ l → JL a b q l v = 0 :=
  fin2 _ (fun t f g => by
    obtain ⟨N, hN⟩ := mo_fin a b (t * q) f
    exact ⟨N, fun l hl => by rw [JL_s, hN l hl, tp_zerol, Finsupp.single_zero]⟩) v

theorem JRt_fin (a b : Fin 3) (q : ℂ) (v : S2) : ∃ N : ℤ, ∀ l, N ≤ l → JRt a b q l v = 0 :=
  fin2 _ (fun t f g => by
    obtain ⟨N, hN⟩ := mo_fin a b (t * q) g
    exact ⟨N, fun l hl => by rw [JRt_s, hN l hl, tp_zeror, Finsupp.single_zero]⟩) v

theorem delta (m n : ℤ) : (if m + n = 0 ∧ ((0 < m ∧ True) ∨ (m < 0 ∧ True)) then (m : ℂ) else 0)
    = if m + n = 0 then (m : ℂ) else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact if_congr ⟨fun h => h.1, fun h => ⟨h, (lt_or_gt_of_ne hm).elim (fun h => Or.inr ⟨h, trivial⟩)
      (fun h => Or.inl ⟨h, trivial⟩)⟩⟩ rfl rfl

theorem gravL (A B D : ℂ) : Grav (JL 0 1 A) (JL 1 0 B) (JL 2 2 D) := by
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, JL_fin 0 1 A, JL_fin 1 0 B,
    ⟨fun m n => ?_, JL_fin 2 2 D⟩⟩
  · rw [JL_comm]; simp
  · rw [JL_comm]; simp
  · rw [JL_comm, ← delta]; simp
  · rw [JL_comm]; simp
  · rw [JL_comm]; simp
  · rw [JL_comm, ← delta]; simp

theorem gravR (A B D : ℂ) : Grav (JRt 0 1 A) (JRt 1 0 B) (JRt 2 2 D) := by
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_, JRt_fin 0 1 A, JRt_fin 1 0 B,
    ⟨fun m n => ?_, JRt_fin 2 2 D⟩⟩
  · rw [JRt_comm]; simp
  · rw [JRt_comm]; simp
  · rw [JRt_comm, ← delta]; simp
  · rw [JRt_comm]; simp
  · rw [JRt_comm]; simp
  · rw [JRt_comm, ← delta]; simp

/-- U_{s,t}（定義） -/
noncomputable def W2 (c' c : Fin 3 → ℂ) (s r : ℤ) : Module.End ℂ S2 := bl 1 fun _ => tm (vo c' c s) (vo c' c r)

theorem W2_s (c' c : Fin 3 → ℂ) (s r t : ℤ) (f g : R) :
    W2 c' c s r (Finsupp.single t (f ⊠ g)) = Finsupp.single (t + 1) (vo c' c s f ⊠ vo c' c r g) := by
  unfold W2
  rw [bl_single, tm_tp]

theorem mo_vo (c' c : Fin 3 → ℂ) (a b : Fin 3) (hab : c' a = c b) (n s t : ℤ) (f : R) :
    mo a b (((t + 1 : ℤ) : ℂ) * c b) n (vo c' c s f) = vo c' c s (mo a b (t * c b) n f) + c b • vo c' c (s + n) f := by
  unfold mo
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, if_pos rfl, add_zero]
    simp only [LinearMap.smul_apply, LinearMap.one_apply, map_smul]
    push_cast
    module
  · rw [if_neg hn, if_neg hn, vo_op c' c a b hab n s hn]

theorem JL_W (c' c : Fin 3 → ℂ) (a b : Fin 3) (hab : c' a = c b) (n s r : ℤ) :
    JL a b (c b) n * W2 c' c s r = W2 c' c s r * JL a b (c b) n + c b • W2 c' c (s + n) r := by
  refine ext2 fun t f g => ?_
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [W2_s, JL_s, JL_s, W2_s, W2_s, mo_vo c' c a b hab, tp_addl, tp_smull,
    Finsupp.single_add, Finsupp.smul_single]

theorem JR_W (c' c : Fin 3 → ℂ) (a b : Fin 3) (hab : c' a = c b) (n s r : ℤ) :
    JRt a b (c b) n * W2 c' c s r = W2 c' c s r * JRt a b (c b) n + c b • W2 c' c s (r + n) := by
  refine ext2 fun t f g => ?_
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [W2_s, JRt_s, JRt_s, W2_s, W2_s, mo_vo c' c a b hab, tp_addr, tp_smulr,
    Finsupp.single_add, Finsupp.smul_single]

theorem vertL (A B D : ℂ) (r : ℤ) :
    GVert (JL 0 1 A) (JL 1 0 B) (JL 2 2 D) (fun s => W2 ![A, B, D] ![B, A, D] s r) A B D := by
  refine ⟨fun n s => JL_W ![A, B, D] ![B, A, D] 0 1 rfl n s r, fun n s => JL_W ![A, B, D] ![B, A, D] 1 0 rfl n s r,
    fun n s => JL_W ![A, B, D] ![B, A, D] 2 2 rfl n s r, fun v => fin2 _ (fun t f g => ?_) v⟩
  obtain ⟨N, hN⟩ := vo_fin ![A, B, D] ![B, A, D] f
  exact ⟨N, fun s hs => by rw [W2_s, hN s hs, tp_zerol, Finsupp.single_zero]⟩

theorem vertR (A B D : ℂ) (s : ℤ) :
    GVert (JRt 0 1 A) (JRt 1 0 B) (JRt 2 2 D) (fun r => W2 ![A, B, D] ![B, A, D] s r) A B D := by
  refine ⟨fun n r => JR_W ![A, B, D] ![B, A, D] 0 1 rfl n s r, fun n r => JR_W ![A, B, D] ![B, A, D] 1 0 rfl n s r,
    fun n r => JR_W ![A, B, D] ![B, A, D] 2 2 rfl n s r, fun v => fin2 _ (fun t f g => ?_) v⟩
  obtain ⟨N, hN⟩ := vo_fin ![A, B, D] ![B, A, D] g
  exact ⟨N, fun r hr => by rw [W2_s, hN r hr, tp_zeror, Finsupp.single_zero]⟩

/-! ### T_0 -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {j k w : ℤ → Module.End ℂ V}

/-- [L_0, a_m] = −m a_m を、b と交換する分とあわせて使う形 -/
theorem L0_a {a : ℤ → Module.End ℂ V} (h : Osc a) (m : ℤ) : L h 0 * a m = a m * L h 0 - (m : ℂ) • a m := by
  have := L_a h 0 m
  rwa [zero_add] at this

theorem T0_eq (h : Grav j k w) (p q c : ℂ) :
    T h p q c 0 = L (osc_bp h) 0 + L (osc_bm h) 0 + L h.ww 0 + c • (1 : Module.End ℂ V) := by
  unfold T
  rw [Int.cast_zero, zero_smul, add_zero, if_pos rfl]

theorem T0_bp (h : Grav j k w) (p q c : ℂ) (m : ℤ) :
    T h p q c 0 * bp j k m = bp j k m * T h p q c 0 - (m : ℂ) • bp j k m := by
  have e2 := L_commute (osc_bm h) (bp j k m) (fun l => bp_bm h m l) 0
  have e3 := L_commute h.ww (bp j k m) (fun l => bp_w h m l) 0
  rw [T0_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [L0_a, ← e2, ← e3]
  abel

theorem T0_bm (h : Grav j k w) (p q c : ℂ) (m : ℤ) :
    T h p q c 0 * bm j k m = bm j k m * T h p q c 0 - (m : ℂ) • bm j k m := by
  have e2 := L_commute (osc_bp h) (bm j k m) (fun l => (bp_bm h l m).symm) 0
  have e3 := L_commute h.ww (bm j k m) (fun l => bm_w h m l) 0
  rw [T0_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [L0_a, ← e2, ← e3]
  abel

theorem T0_w (h : Grav j k w) (p q c : ℂ) (m : ℤ) : T h p q c 0 * w m = w m * T h p q c 0 - (m : ℂ) • w m := by
  have e2 := L_commute (osc_bp h) (w m) (fun l => (bp_w h l m).symm) 0
  have e3 := L_commute (osc_bm h) (w m) (fun l => (bm_w h l m).symm) 0
  rw [T0_eq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [L0_a, ← e2, ← e3]
  abel

theorem j_eq (j k : ℤ → Module.End ℂ V) (m : ℤ) : j m = h2 • bp j k m - (Complex.I * h2) • bm j k m := by
  unfold bp bm
  rw [smul_smul, smul_smul, h2_sq, ih_sq]
  module

theorem k_eq (j k : ℤ → Module.End ℂ V) (m : ℤ) : k m = h2 • bp j k m + (Complex.I * h2) • bm j k m := by
  unfold bp bm
  rw [smul_smul, smul_smul, h2_sq, ih_sq]
  module

theorem T0_j (h : Grav j k w) (p q c : ℂ) (m : ℤ) : T h p q c 0 * j m = j m * T h p q c 0 - (m : ℂ) • j m := by
  rw [j_eq j k m]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
  rw [T0_bp, T0_bm]
  module

theorem T0_k (h : Grav j k w) (p q c : ℂ) (m : ℤ) : T h p q c 0 * k m = k m * T h p q c 0 - (m : ℂ) • k m := by
  rw [k_eq j k m]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  rw [T0_bp, T0_bm]
  module

theorem T0_jn (h : Grav j k w) (p q c : ℂ) (n : ℕ) :
    T h p q c 0 * j (-(n : ℤ)) = j (-(n : ℤ)) * T h p q c 0 + (n : ℂ) • j (-(n : ℤ)) := by
  rw [T0_j]; push_cast; module

theorem T0_kn (h : Grav j k w) (p q c : ℂ) (n : ℕ) :
    T h p q c 0 * k (-(n : ℤ)) = k (-(n : ℤ)) * T h p q c 0 + (n : ℂ) • k (-(n : ℤ)) := by
  rw [T0_k]; push_cast; module

theorem T0_wn (h : Grav j k w) (p q c : ℂ) (n : ℕ) :
    T h p q c 0 * w (-(n : ℤ)) = w (-(n : ℤ)) * T h p q c 0 + (n : ℂ) • w (-(n : ℤ)) := by
  rw [T0_w]; push_cast; module

/-- 真空の上の L_0 -/
theorem L0_vac {a : ℤ → Module.End ℂ V} (h : Osc a) (v : V) (z : ℂ) (h0 : a 0 v = z • v) (hp : ∀ l, 0 < l → a l v = 0) :
    L h 0 v = (z ^ 2 / 2) • v := by
  rw [L_apply, finsum_eq_single _ 0 (fun l hl => by
    unfold No
    rcases lt_or_gt_of_ne hl with h1 | h1
    · rw [if_neg (by omega), LinearMap.mul_apply, hp (0 - l) (by omega), map_zero]
    · rw [if_pos (by omega), LinearMap.mul_apply, hp l h1, map_zero])]
  unfold No
  rw [sub_zero, if_pos le_rfl, LinearMap.mul_apply, h0, map_smul, h0, smul_smul, smul_smul]
  congr 1
  ring

theorem T0_vac (h : Grav j k w) (p q c : ℂ) (v : V) (x y z : ℂ) (hj : j 0 v = x • v) (hk : k 0 v = y • v)
    (hw : w 0 v = z • v) (pj : ∀ l, 0 < l → j l v = 0) (pk : ∀ l, 0 < l → k l v = 0) (pw : ∀ l, 0 < l → w l v = 0) :
    T h p q c 0 v = (x * y + z ^ 2 / 2 + c) • v := by
  have e1 := L0_vac (osc_bp h) v (h2 * (x + y)) (by
    unfold bp; rw [LinearMap.smul_apply, LinearMap.add_apply, hj, hk]; module) (fun l hl => by
    unfold bp; rw [LinearMap.smul_apply, LinearMap.add_apply, pj l hl, pk l hl, add_zero, smul_zero])
  have e2 := L0_vac (osc_bm h) v (Complex.I * h2 * (x - y)) (by
    unfold bm; rw [LinearMap.smul_apply, LinearMap.sub_apply, hj, hk]; module) (fun l hl => by
    unfold bm; rw [LinearMap.smul_apply, LinearMap.sub_apply, pj l hl, pk l hl, sub_zero, smul_zero])
  have e3 := L0_vac h.ww v z hw pw
  rw [T0_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply]
  rw [e1, e2, e3, ← add_smul, ← add_smul, ← add_smul]
  congr 1
  linear_combination ((x + y) ^ 2 / 2) * h2_sq + ((x - y) ^ 2 / 2) * ih_sq

/-! ### T_0 − T'_0 は次数の差 -/

/-- 次数の差（定義） -/
noncomputable def G2 : Module.End ℂ S2 := bl 0 fun _ => tm Nd.toLinearMap 1 - tm 1 Nd.toLinearMap

theorem G2_s (t : ℤ) (f g : R) : G2 (Finsupp.single t (f ⊠ g)) = Finsupp.single t (Nd f ⊠ g - f ⊠ Nd g) := by
  unfold G2
  rw [bl0_single, LinearMap.sub_apply, tm_tp, tm_tp]
  rfl

theorem G2_W (c' c : Fin 3 → ℂ) (s r : ℤ) : G2 * W2 c' c s r - W2 c' c s r * G2 = ((r : ℂ) - s) • W2 c' c s r := by
  refine ext2 fun t f g => ?_
  simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply]
  rw [W2_s, G2_s, G2_s, Finsupp.single_sub (a := t), map_sub, W2_s, W2_s, vo_Nd, vo_Nd]
  simp only [tp_subl, tp_subr, tp_smull, tp_smulr, Finsupp.single_sub, ← Finsupp.smul_single]
  module

/-- 左の x_i をかける（定義）、右の x_i をかける（定義） -/
noncomputable def XL (i : Fin 3 × ℕ) : Module.End ℂ S2 := bl 0 fun _ => tm (LinearMap.mulLeft ℂ (MvPolynomial.X i)) 1
noncomputable def XR (i : Fin 3 × ℕ) : Module.End ℂ S2 := bl 0 fun _ => tm 1 (LinearMap.mulLeft ℂ (MvPolynomial.X i))

theorem XL_s (i : Fin 3 × ℕ) (t : ℤ) (f g : R) :
    XL i (Finsupp.single t (f ⊠ g)) = Finsupp.single t ((MvPolynomial.X i * f) ⊠ g) := by
  unfold XL
  rw [bl0_single, tm_tp]
  rfl

theorem XR_s (i : Fin 3 × ℕ) (t : ℤ) (f g : R) :
    XR i (Finsupp.single t (f ⊠ g)) = Finsupp.single t (f ⊠ (MvPolynomial.X i * g)) := by
  unfold XR
  rw [bl0_single, tm_tp]
  rfl

theorem mo_neg (a b : Fin 3) (z : ℂ) {n : ℕ} (hn : 0 < n) (f : R) : mo a b z (-(n : ℤ)) f = MvPolynomial.X (a, n) * f := by
  unfold mo op
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (- -(n : ℤ)).toNat = n by omega]
  rfl

theorem XL_eq (a b : Fin 3) (q : ℂ) {n : ℕ} (hn : 0 < n) : XL (a, n) = JL a b q (-(n : ℤ)) :=
  ext2 fun t f g => by rw [XL_s, JL_s, mo_neg a b _ hn]

theorem XR_eq (a b : Fin 3) (q : ℂ) {n : ℕ} (hn : 0 < n) : XR (a, n) = JRt a b q (-(n : ℤ)) :=
  ext2 fun t f g => by rw [XR_s, JRt_s, mo_neg a b _ hn]

/-- 使われない変数 x_{a,0} は、振動子と交換する -/
theorem mo_X0 (a b i : Fin 3) (z : ℂ) (m : ℤ) (f : R) :
    mo a b z m (MvPolynomial.X (i, 0) * f) = MvPolynomial.X (i, 0) * mo a b z m f := by
  unfold mo op
  split_ifs with h1 h2 h3
  · simp only [LinearMap.smul_apply, LinearMap.one_apply, mul_smul_comm]
  · have : ((i, 0) : Fin 3 × ℕ) ≠ (b, m.toNat) := fun h => by
      have := (Prod.ext_iff.mp h).2
      simp only at this
      omega
    simp only [LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne this, smul_eq_mul, mul_zero, add_zero, mul_smul_comm]
  · simp only [LinearMap.mulLeft_apply]; ring
  · simp

theorem XL0_JL (i a b : Fin 3) (q : ℂ) (m : ℤ) : XL (i, 0) * JL a b q m = JL a b q m * XL (i, 0) := ext2 fun t f g => by
  simp only [LinearMap.mul_apply]
  rw [JL_s, XL_s, XL_s, JL_s, mo_X0]

theorem XR0_JR (i a b : Fin 3) (q : ℂ) (m : ℤ) : XR (i, 0) * JRt a b q m = JRt a b q m * XR (i, 0) := ext2 fun t f g => by
  simp only [LinearMap.mul_apply]
  rw [JRt_s, XR_s, XR_s, JRt_s, mo_X0]

theorem XL_JR (i : Fin 3 × ℕ) (a b : Fin 3) (q : ℂ) (m : ℤ) : XL i * JRt a b q m = JRt a b q m * XL i :=
  ext2 fun t f g => by
    simp only [LinearMap.mul_apply]
    rw [JRt_s, XL_s, XL_s, JRt_s]

theorem XR_JL (i : Fin 3 × ℕ) (a b : Fin 3) (q : ℂ) (m : ℤ) : XR i * JL a b q m = JL a b q m * XR i :=
  ext2 fun t f g => by
    simp only [LinearMap.mul_apply]
    rw [JL_s, XR_s, XR_s, JL_s]

theorem TL_XL (A B D p q c : ℂ) (i : Fin 3 × ℕ) :
    T (gravL A B D) p q c 0 * XL i = XL i * T (gravL A B D) p q c 0 + (i.2 : ℂ) • XL i := by
  obtain ⟨a, n⟩ := i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [T_commute (gravL A B D) p q c (XL (a, 0)) (XL0_JL a 0 1 A) (XL0_JL a 1 0 B) (XL0_JL a 2 2 D) 0]
    simp
  · fin_cases a
    · have := T0_jn (gravL A B D) p q c n
      rw [← XL_eq 0 1 A hn] at this
      exact this
    · have := T0_kn (gravL A B D) p q c n
      rw [← XL_eq 1 0 B hn] at this
      exact this
    · have := T0_wn (gravL A B D) p q c n
      rw [← XL_eq 2 2 D hn] at this
      exact this

theorem TR_XR (A B D p q c : ℂ) (i : Fin 3 × ℕ) :
    T (gravR A B D) p q c 0 * XR i = XR i * T (gravR A B D) p q c 0 + (i.2 : ℂ) • XR i := by
  obtain ⟨a, n⟩ := i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [T_commute (gravR A B D) p q c (XR (a, 0)) (XR0_JR a 0 1 A) (XR0_JR a 1 0 B) (XR0_JR a 2 2 D) 0]
    simp
  · fin_cases a
    · have := T0_jn (gravR A B D) p q c n
      rw [← XR_eq 0 1 A hn] at this
      exact this
    · have := T0_kn (gravR A B D) p q c n
      rw [← XR_eq 1 0 B hn] at this
      exact this
    · have := T0_wn (gravR A B D) p q c n
      rw [← XR_eq 2 2 D hn] at this
      exact this

theorem mo_one (a b : Fin 3) (z : ℂ) {l : ℤ} (hl : 0 < l) : mo a b z l (1 : R) = 0 := by
  unfold mo op
  rw [if_neg (by omega), if_pos hl]
  simp only [LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero, smul_zero]

theorem mo_zero (a b : Fin 3) (z : ℂ) (f : R) : mo a b z 0 f = z • f := by unfold mo; rw [if_pos rfl]; rfl

theorem T0_diff (A B D p q c : ℂ) : T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0 = G2 := by
  have cL : ∀ i, XL i * T (gravR A B D) p q c 0 = T (gravR A B D) p q c 0 * XL i := fun i =>
    T_commute (gravR A B D) p q c (XL i) (XL_JR i 0 1 A) (XL_JR i 1 0 B) (XL_JR i 2 2 D) 0
  have cR : ∀ i, XR i * T (gravL A B D) p q c 0 = T (gravL A B D) p q c 0 * XR i := fun i =>
    T_commute (gravL A B D) p q c (XR i) (XR_JL i 0 1 A) (XR_JL i 1 0 B) (XR_JL i 2 2 D) 0
  have hL : ∀ i v, (T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) (XL i v)
      = XL i ((T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) v) + (i.2 : ℂ) • XL i v := fun i v => by
    have e1 := LinearMap.congr_fun (TL_XL A B D p q c i) v
    have e2 := LinearMap.congr_fun (cL i) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e1 e2
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, e1, ← e2]
    abel
  have hR : ∀ i v, (T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) (XR i v)
      = XR i ((T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) v) - (i.2 : ℂ) • XR i v := fun i v => by
    have e1 := LinearMap.congr_fun (TR_XR A B D p q c i) v
    have e2 := LinearMap.congr_fun (cR i) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e1 e2
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, e1, ← e2]
    abel
  have h1 : ∀ t : ℤ, (T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) (Finsupp.single t ((1 : R) ⊠ (1 : R))) = 0 := by
    intro t
    have zL : ∀ a b x, JL a b x 0 (Finsupp.single t ((1 : R) ⊠ (1 : R))) = ((t : ℂ) * x) • Finsupp.single t ((1 : R) ⊠ (1 : R)) :=
      fun a b x => by rw [JL_s, mo_zero, tp_smull, Finsupp.smul_single]
    have zR : ∀ a b x, JRt a b x 0 (Finsupp.single t ((1 : R) ⊠ (1 : R))) = ((t : ℂ) * x) • Finsupp.single t ((1 : R) ⊠ (1 : R)) :=
      fun a b x => by rw [JRt_s, mo_zero, tp_smulr, Finsupp.smul_single]
    have pL : ∀ a b x, ∀ l : ℤ, 0 < l → JL a b x l (Finsupp.single t ((1 : R) ⊠ (1 : R))) = 0 :=
      fun a b x l hl => by rw [JL_s, mo_one a b _ hl, tp_zerol, Finsupp.single_zero]
    have pR : ∀ a b x, ∀ l : ℤ, 0 < l → JRt a b x l (Finsupp.single t ((1 : R) ⊠ (1 : R))) = 0 :=
      fun a b x l hl => by rw [JRt_s, mo_one a b _ hl, tp_zeror, Finsupp.single_zero]
    rw [LinearMap.sub_apply, T0_vac (gravL A B D) p q c _ _ _ _ (zL 0 1 A) (zL 1 0 B) (zL 2 2 D) (pL 0 1 A) (pL 1 0 B) (pL 2 2 D),
      T0_vac (gravR A B D) p q c _ _ _ _ (zR 0 1 A) (zR 1 0 B) (zR 2 2 D) (pR 0 1 A) (pR 1 0 B) (pR 2 2 D), sub_self]
  have h2 : ∀ (t : ℤ) (g : R), (T (gravL A B D) p q c 0 - T (gravR A B D) p q c 0) (Finsupp.single t ((1 : R) ⊠ g))
      = Finsupp.single t (-((1 : R) ⊠ Nd g)) := by
    intro t g
    induction g using MvPolynomial.induction_on with
    | h_C r =>
      have : (MvPolynomial.C r : R) = r • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [Nd_C, this, tp_smulr, ← Finsupp.smul_single, map_smul, h1, smul_zero, tp_zeror,
        neg_zero, Finsupp.single_zero]
    | h_add x y hx hy =>
      rw [tp_addr, Finsupp.single_add, map_add, hx, hy, map_add, tp_addr, neg_add,
        Finsupp.single_add]
    | h_X x i hx =>
      rw [mul_comm x, ← XR_s, hR, hx, XR_s, Derivation.leibniz, Nd_X, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        mul_smul_comm, tp_addr, tp_smulr, mul_comm x, ← tp_negr]
      rw [XR_s, ← Finsupp.single_sub, mul_neg, tp_negr]
      congr 1
  refine ext2 fun t f g => ?_
  rw [G2_s]
  induction f using MvPolynomial.induction_on with
  | h_C r =>
    have : (MvPolynomial.C r : R) = r • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
    rw [Nd_C, this, tp_smull, ← Finsupp.smul_single, map_smul, h2, tp_zerol, zero_sub,
      tp_smull, Finsupp.smul_single, smul_neg]
  | h_add x y hx hy =>
    rw [tp_addl, Finsupp.single_add, map_add, hx, hy, map_add, tp_addl,
      tp_addl, ← Finsupp.single_add]
    congr 1
    abel
  | h_X x i hx =>
    rw [mul_comm x, ← XL_s, hL, hx, Finsupp.single_sub, map_sub, XL_s, XL_s, XL_s, Derivation.leibniz, Nd_X,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_smul_comm, tp_addl,
      tp_smull, mul_comm x, ← Finsupp.single_sub, ← Finsupp.single_add]
    congr 1
    abel

theorem W2_ne (c' c : Fin 3 → ℂ) : W2 c' c 0 0 ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (Finsupp.single 0 ((1 : R) ⊠ (1 : R)))
  have h2 : vo c' c 0 1 = 1 := by
    rw [vo_apply, map_one, show (1 : Polynomial R) = Polynomial.monomial 0 1 from rfl, La_mono]
    simp [E, e]
  rw [W2_s, h2, LinearMap.zero_apply] at h1
  have h3 := Finsupp.single_eq_zero.mp h1
  have h4 : TensorProduct.lift (LinearMap.mul ℂ R) ((1 : R) ⊗ₜ[ℂ] (1 : R)) = TensorProduct.lift (LinearMap.mul ℂ R) 0 :=
    congrArg (TensorProduct.lift (LinearMap.mul ℂ R)) h3
  rw [TensorProduct.lift.tmul, map_zero, LinearMap.mul_apply', one_mul] at h4
  exact one_ne_zero h4

/-- 左右両方の向きをもつ具体例。`cross_eq` の仮定をすべてみたす -/
theorem two_sided_model (A B D : ℂ) : ∃ (j k w j' k' w' : ℤ → Module.End ℂ S2) (W : ℤ → ℤ → Module.End ℂ S2)
    (h : Grav j k w) (h' : Grav j' k' w'),
    (∀ p q c p' q' c' : ℂ, ∀ m n, T h p q c m * T h' p' q' c' n = T h' p' q' c' n * T h p q c m) ∧
    (∀ r, GVert j k w (fun s => W s r) A B D) ∧ (∀ s, GVert j' k' w' (fun r => W s r) A B D) ∧
    (∀ p q c : ℂ, ∀ s r, (T h p q c 0 - T h' p q c 0) * W s r - W s r * (T h p q c 0 - T h' p q c 0)
      = ((r : ℂ) - s) • W s r) ∧ W 0 0 ≠ 0 := by
  refine ⟨_, _, _, _, _, _, W2 ![A, B, D] ![B, A, D], gravL A B D, gravR A B D, fun p q c p' q' c' m n => ?_, vertL A B D,
    vertR A B D, fun p q c s r => ?_, W2_ne _ _⟩
  · refine left_right (gravL A B D) (gravR A B D) ?_ p q c p' q' c' m n
    intro x hx y hy m n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact JL_JR _ _ _ _ _ _ _ _
  · rw [T0_diff]
    exact G2_W _ _ s r

/-- 具体例では、重みが 1 なら、左右の拘束の間の 1 次の条件が成り立つ -/
theorem two_sided_closure (A B D p q c : ℂ) (hw : wt p q A B D = 1) (a m n : ℤ) :
    T (gravL A B D) p q c m * W2 ![A, B, D] ![B, A, D] a (a + n) - W2 ![A, B, D] ![B, A, D] a (a + n) * T (gravL A B D) p q c m
      = T (gravR A B D) p q c n * W2 ![A, B, D] ![B, A, D] (a + m) a
        - W2 ![A, B, D] ![B, A, D] (a + m) a * T (gravR A B D) p q c n := by
  have := cross_eq (W := W2 ![A, B, D] ![B, A, D]) (gravL A B D) (gravR A B D) (vertL A B D) (vertR A B D) p q c
    (fun s t => by rw [T0_diff]; exact G2_W _ _ s t) a m n
  rw [hw, sub_self, mul_zero, zero_smul] at this
  exact sub_eq_zero.mp this

end CFT.TwoS
