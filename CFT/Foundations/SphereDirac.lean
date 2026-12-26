/-
  球面の上の Dirac 作用素の代数と、多項式の上のスペクトル（VII.4 の道具）。

  G_j = γ(e_j)、ν = Σ U_kG_k（法線を掛ける）、P = Σ G_jD_j、Γ = −νP。
    Pν = (N − 1) − νP、P² = νP + ΣD_j²、Γ² + (N − 2)Γ = −ΣD_j²（`Gam_sq`）
    2Γ = −Σ_{kj} G_kG_jL_kj（L_kj は回転の生成子、`two_Gam`）
  K = Γ + (N − 1)/2 が、単位球面の Dirac 作用素（に −ν を掛けたもの）。
  多項式の空間 P_m の上で、Γ の固有値は k か −(k + N − 2)。固有値 K = ±(N − 1)/2 の固有関数は co s と ν co s だけで、
  ほかの固有値は |K| ≥ (N + 1)/2（`eigen_gap`）。
-/
import CFT.Foundations.SphereOperators
import CFT.Quantum.EllipsoidCliffordAlgebra

namespace CFT.SphereCalc

open Finset Metric CFT.EllipsoidDirac

namespace SV

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S}

/-- G_j = γ(e_j)（定義） -/
noncomputable def G (γ : Eu N →L[ℝ] S →L[ℝ] S) (j : Fin N) : SV N S →ₗ[ℝ] SV N S := A (γ (eb j))

/-- 法線の Clifford 積 ν = Σ U_kG_k（定義） -/
noncomputable def cu (γ : Eu N →L[ℝ] S →L[ℝ] S) : SV N S →ₗ[ℝ] SV N S := ∑ k, U k ∘ₗ G γ k

/-- P = Σ G_jD_j（定義） -/
noncomputable def Pd (γ : Eu N →L[ℝ] S →L[ℝ] S) : SV N S →ₗ[ℝ] SV N S := ∑ j, G γ j ∘ₗ D j

/-- Γ = −νP（定義） -/
noncomputable def Gam (γ : Eu N →L[ℝ] S →L[ℝ] S) : SV N S →ₗ[ℝ] SV N S := -(cu γ ∘ₗ Pd γ)

theorem cu_apply (f : SV N S) : cu γ f = ∑ k, U k (G γ k f) := by simp [cu]
theorem Pd_apply (f : SV N S) : Pd γ f = ∑ j, G γ j (D j f) := by simp [Pd]
theorem Gam_apply (f : SV N S) : Gam γ f = -cu γ (Pd γ f) := rfl

theorem inner_eb_eb (j k : Fin N) : @inner ℝ _ _ (eb j : Eu N) (eb k) = if j = k then 1 else 0 := by
  rw [inner_eb, coord_eb]
  simp only [eq_comm]

theorem G_G (hγ : IsCliff γ) (j k : Fin N) (f : SV N S) :
    G γ j (G γ k f) = (if j = k then (2 : ℝ) • f else 0) - G γ k (G γ j f) := by
  refine ext' fun w => ?_
  have h := hγ.rel (eb j) (eb k) (f.at' w)
  rw [inner_eb_eb] at h
  unfold G
  rw [sub_at, A_at, A_at, A_at, A_at, eq_sub_iff_add_eq, h]
  split_ifs <;> simp

theorem G_sq (hγ : IsCliff γ) (j : Fin N) (f : SV N S) : G γ j (G γ j f) = f := by
  have h := G_G hγ j j f
  rw [if_pos rfl, eq_sub_iff_add_eq, ← two_smul ℝ] at h
  exact smul_right_injective _ (two_ne_zero' ℝ) h

theorem D_G (j k : Fin N) (f : SV N S) : D j (G γ k f) = G γ k (D j f) := D_A j _ f
theorem U_G (j k : Fin N) (f : SV N S) : U j (G γ k f) = G γ k (U j f) := U_A j _ f

/-- ν は法線 w の Clifford 積 -/
theorem cu_at (f : SV N S) (w : sphere (0 : Eu N) 1) : (cu γ f).at' w = γ w (f.at' w) := by
  rw [cu_apply, sum_at]
  conv_rhs => rw [eq_sum_eb (w : Eu N), map_sum, ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  unfold G
  rw [U_at, A_at, _root_.map_smul, ContinuousLinearMap.smul_apply]
  congr 1
  unfold u
  rw [sph_norm, inv_one, one_mul]

theorem cu_cu (hγ : IsCliff γ) (f : SV N S) : cu γ (cu γ f) = f := ext' fun w => by
  rw [cu_at, cu_at, cliff_sq hγ, sph_norm, one_pow, one_smul]

theorem ip_cu (hγ : IsCliff γ) (f g : SV N S) : ip (cu γ f) g = ip f (cu γ g) := by
  unfold ip
  simp only [cu_at, hγ.symm]

/-- 定理（中）：Pν = (N − 1) − νP -/
theorem Pd_cu (hγ : IsCliff γ) (f : SV N S) : Pd γ (cu γ f) = ((N : ℝ) - 1) • f - cu γ (Pd γ f) := by
  have h1 : ∀ j : Fin N, G γ j (D j (cu γ f)) = (∑ k, U k (G γ j (G γ k (D j f)))) + f - U j (G γ j (cu γ f)) := fun j => by
    have e : D j (cu γ f) = (∑ k, U k (G γ k (D j f))) + G γ j f - U j (cu γ f) := by
      rw [cu_apply, map_sum, map_sum]
      simp only [D_U, D_G, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [e, map_sub, map_add, map_sum, G_sq hγ, U_G]
    simp only [U_G]
  have h2 : ∑ j : Fin N, ∑ k, U k (G γ j (G γ k (D j f))) = -cu γ (Pd γ f) := by
    have e : ∀ j k : Fin N, U k (G γ j (G γ k (D j f))) = (if j = k then (2 : ℝ) • U j (D j f) else 0) - U k (G γ k (G γ j (D j f))) :=
      fun j k => by
        rw [G_G hγ, map_sub]
        split_ifs with h
        · rw [h, map_smul]
        · rw [map_zero]
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [← smul_sum, sum_U_D, smul_zero, zero_sub, sum_comm, cu_apply, Pd_apply]
    simp only [map_sum]
  rw [Pd_apply]
  simp only [h1, sum_sub_distrib, sum_add_distrib, h2]
  rw [← cu_apply, cu_cu hγ, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- 補題（中）：Σ G_jG_kU_kD_j = −νP -/
theorem sum_swap (hγ : IsCliff γ) (f : SV N S) : ∑ j, ∑ k, G γ j (G γ k (U k (D j f))) = -cu γ (Pd γ f) := by
  have e : ∀ j k : Fin N, G γ j (G γ k (U k (D j f))) = (if j = k then (2 : ℝ) • U j (D j f) else 0) - U k (G γ k (G γ j (D j f))) :=
    fun j k => by
      rw [G_G hγ, U_G, U_G]
      split_ifs with h
      · rw [h]
      · rfl
  simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← smul_sum, sum_U_D, smul_zero, zero_sub, sum_comm, cu_apply, Pd_apply]
  simp only [map_sum]

theorem sum_straight (f : SV N S) : ∑ j, ∑ k, G γ j (G γ k (U j (D k f))) = cu γ (Pd γ f) := by
  rw [cu_apply, Pd_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, map_sum]
  exact sum_congr rfl fun k _ => by rw [U_G, U_G]

/-- 定理（中）：P² = νP + ΣD_j² -/
theorem Pd_Pd (hγ : IsCliff γ) (f : SV N S) : Pd γ (Pd γ f) = cu γ (Pd γ f) + ∑ j, D j (D j f) := by
  have h0 : Pd γ (Pd γ f) = ∑ j, ∑ k, G γ j (G γ k (D j (D k f))) := by
    rw [Pd_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Pd_apply, map_sum, map_sum]
    exact sum_congr rfl fun k _ => by rw [D_G]
  have h1 : Pd γ (Pd γ f) = ∑ j, ∑ k, G γ k (G γ j (D k (D j f))) := by rw [h0, sum_comm]
  have h2 : (∑ j, ∑ k, G γ j (G γ k (D j (D k f)))) + ∑ j, ∑ k, G γ k (G γ j (D k (D j f)))
      = ((∑ j, ∑ k, G γ j (G γ k (U j (D k f)))) - ∑ j, ∑ k, G γ j (G γ k (U k (D j f)))) + ∑ j, (2 : ℝ) • D j (D j f) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, ← sum_add_distrib]
    have e : ∀ k : Fin N, G γ j (G γ k (D j (D k f))) + G γ k (G γ j (D k (D j f)))
        = (G γ j (G γ k (U j (D k f))) - G γ j (G γ k (U k (D j f)))) + (if j = k then (2 : ℝ) • D j (D j f) else 0) := fun k => by
      have c : G γ j (G γ k (D j (D k f))) = G γ j (G γ k (D k (D j f))) + (G γ j (G γ k (U j (D k f))) - G γ j (G γ k (U k (D j f)))) := by
        rw [← map_sub, ← map_sub, ← D_D, ← map_add, ← map_add]
        congr 2
        abel
      rw [c, G_G hγ k j]
      split_ifs with h1 h2 h2
      · rw [h1]; abel
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · abel
    simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← h0, ← h1, sum_straight, sum_swap hγ, ← two_smul ℝ (Pd γ (Pd γ f)), ← smul_sum] at h2
  refine smul_right_injective _ (two_ne_zero' ℝ) (h2.trans ?_)
  show _ = (2 : ℝ) • _
  module

/-- 定理（中・主）：Γ² + (N − 2)Γ = −ΣD_j² -/
theorem Gam_sq (hγ : IsCliff γ) (f : SV N S) : Gam γ (Gam γ f) + ((N : ℝ) - 2) • Gam γ f = -∑ j, D j (D j f) := by
  rw [Gam_apply (Gam γ f), Gam_apply f, map_neg, map_neg, neg_neg, Pd_cu hγ, map_sub, map_smul, cu_cu hγ, Pd_Pd hγ]
  module

/-- 定理（中・主）：2Γ = −Σ G_kG_jL_kj。Γ は回転の生成子だけで書ける -/
theorem two_Gam (hγ : IsCliff γ) (f : SV N S) : (2 : ℝ) • Gam γ f = -∑ k, ∑ j, G γ k (G γ j (Rot k j f)) := by
  simp only [Rot_apply, map_sub, sum_sub_distrib]
  rw [sum_straight, sum_swap hγ, Gam_apply]
  module

theorem Gam_co (s : S) : Gam γ (co s : SV N S) = 0 := by
  rw [Gam_apply, Pd_apply]
  simp only [D_co, map_zero, sum_const_zero, neg_zero]

theorem Gam_cu_co (hγ : IsCliff γ) (s : S) : Gam γ (cu γ (co s : SV N S)) = -((N : ℝ) - 1) • cu γ (co s) := by
  have h : Pd γ (co s : SV N S) = 0 := by rw [Pd_apply]; simp only [D_co, map_zero, sum_const_zero]
  rw [Gam_apply, Pd_cu hγ, h, map_zero, sub_zero, map_smul]
  module

/-! ### 多項式の空間 -/

/-- u_j の m 次以下の多項式（値は S）の空間（定義） -/
noncomputable def Pm : ℕ → Submodule ℝ (SV N S)
  | 0 => LinearMap.range co
  | m + 1 => Pm m ⊔ ⨆ j, (Pm m).map (U j)

theorem Pm_le (m : ℕ) : (Pm m : Submodule ℝ (SV N S)) ≤ Pm (m + 1) := le_sup_left

theorem U_Pm {m : ℕ} {f : SV N S} (hf : f ∈ Pm m) (j : Fin N) : U j f ∈ (Pm (m + 1) : Submodule ℝ (SV N S)) :=
  (le_sup_right : _ ≤ Pm (m + 1)) ((le_iSup (fun j => (Pm m).map (U j)) j) (Submodule.mem_map_of_mem hf))

theorem Pm_ind {m : ℕ} {X : Submodule ℝ (SV N S)} (h0 : Pm m ≤ X) (h1 : ∀ j, ∀ f ∈ Pm m, U j f ∈ X) : Pm (m + 1) ≤ X :=
  sup_le h0 (iSup_le fun j => Submodule.map_le_iff_le_comap.mpr fun f hf => h1 j f hf)

theorem A_Pm (L : S →L[ℝ] S) (m : ℕ) : ∀ f ∈ (Pm m : Submodule ℝ (SV N S)), A L f ∈ (Pm m : Submodule ℝ (SV N S)) := by
  induction m with
  | zero => rintro _ ⟨s, rfl⟩; exact ⟨L s, (A_co L s).symm⟩
  | succ m ih =>
    refine Pm_ind (X := (Pm (m + 1)).comap (A L)) (fun f hf => Pm_le m (ih f hf)) fun j f hf => ?_
    show A L (U j f) ∈ (Pm (m + 1) : Submodule ℝ (SV N S))
    rw [← U_A]
    exact U_Pm (ih f hf) j

theorem ite_mem {X : Submodule ℝ (SV N S)} {f : SV N S} (hf : f ∈ X) (p : Prop) [Decidable p] : (if p then f else 0) ∈ X := by
  split_ifs
  exacts [hf, X.zero_mem]

/-- 補題（中）：f ∈ P_m なら D_jf + mU_jf ∈ P_m -/
theorem D_Pm (j : Fin N) (m : ℕ) : ∀ f ∈ (Pm m : Submodule ℝ (SV N S)), D j f + (m : ℝ) • U j f ∈ (Pm m : Submodule ℝ (SV N S)) := by
  induction m with
  | zero => rintro _ ⟨s, rfl⟩; rw [D_co, Nat.cast_zero, zero_smul, add_zero]; exact Submodule.zero_mem _
  | succ m ih =>
    refine Pm_ind (X := (Pm (m + 1)).comap (D j + ((m + 1 : ℕ) : ℝ) • U j : SV N S →ₗ[ℝ] SV N S)) (fun f hf => ?_) fun k f hf => ?_
    · show D j f + ((m + 1 : ℕ) : ℝ) • U j f ∈ (Pm (m + 1) : Submodule ℝ (SV N S))
      have : D j f + ((m + 1 : ℕ) : ℝ) • U j f = (D j f + (m : ℝ) • U j f) + U j f := by push_cast; module
      rw [this]
      exact Submodule.add_mem _ (Pm_le m (ih f hf)) (U_Pm hf j)
    · show D j (U k f) + ((m + 1 : ℕ) : ℝ) • U j (U k f) ∈ (Pm (m + 1) : Submodule ℝ (SV N S))
      have : D j (U k f) + ((m + 1 : ℕ) : ℝ) • U j (U k f) = U k (D j f + (m : ℝ) • U j f) + if k = j then f else 0 := by
        rw [D_U, map_add, map_smul, U_U k j]
        push_cast
        module
      rw [this]
      exact Submodule.add_mem _ (U_Pm (ih f hf) k) (ite_mem (Pm_le m hf) _)

/-- 補題（中）：ΣD_k²(U_jf) = U_jΣD_k²f + 2D_jf − (N − 1)U_jf -/
theorem lap_U (j : Fin N) (f : SV N S) :
    ∑ k, D k (D k (U j f)) = U j (∑ k, D k (D k f)) + (2 : ℝ) • D j f - ((N : ℝ) - 1) • U j f := by
  have e : ∀ k : Fin N, D k (D k (U j f)) = U j (D k (D k f)) + (if j = k then (2 : ℝ) • D k f else 0) - (U k (U j (D k f)) + (U k (D k (U j f)) + U j f - U k (U k (U j f)))) := fun k => by
    have h1 : D k (U j f) = U j (D k f) + (if j = k then f else 0) - U k (U j f) := D_U k j f
    have h2 : D k (U k (U j f)) = U k (D k (U j f)) + U j f - U k (U k (U j f)) := by rw [D_U, if_pos rfl]
    conv_lhs => rw [h1, map_sub, map_add, h2, D_U k j]
    split_ifs
    · module
    · rw [map_zero]; module
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  have h3 : ∑ k, U k (U j (D k f)) = 0 := by simp only [U_U _ j, ← map_sum, sum_U_D, map_zero]
  rw [h3, sum_U_D, sum_U_U, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, map_sum]
  module

/-- 定理（中）：最高次の部分の上で −ΣD² = (m + 1)(m + N − 1)（P_{m+1} の元で、P_m を除いて） -/
theorem lap_Pm (m : ℕ) : ∀ f ∈ (Pm (m + 1) : Submodule ℝ (SV N S)),
    ∑ k, D k (D k f) + (((m : ℝ) + 1) * (m + N - 1)) • f ∈ (Pm m : Submodule ℝ (SV N S)) := by
  have gen : ∀ (m : ℕ) (c : ℝ), (∀ f ∈ (Pm m : Submodule ℝ (SV N S)), ∑ k, D k (D k f) ∈ (Pm m : Submodule ℝ (SV N S))) →
      (∀ j, ∀ f ∈ (Pm m : Submodule ℝ (SV N S)), ∑ k, D k (D k (U j f)) + c • U j f ∈ (Pm m : Submodule ℝ (SV N S))) →
      ∀ f ∈ (Pm (m + 1) : Submodule ℝ (SV N S)), ∑ k, D k (D k f) + c • f ∈ (Pm m : Submodule ℝ (SV N S)) := fun m c h1 h2 => by
    have hl : ∀ f : SV N S, (∑ k, D k ∘ₗ D k + c • LinearMap.id : SV N S →ₗ[ℝ] SV N S) f = ∑ k, D k (D k f) + c • f := fun f => by simp
    have := Pm_ind (X := (Pm m).comap (∑ k, D k ∘ₗ D k + c • LinearMap.id : SV N S →ₗ[ℝ] SV N S)) (m := m)
      (fun f hf => by
        rw [Submodule.mem_comap, hl]
        exact Submodule.add_mem _ (h1 f hf) (Submodule.smul_mem _ _ hf))
      (fun j f hf => by
        rw [Submodule.mem_comap, hl]
        exact h2 j f hf)
    exact fun f hf => by
      have := this hf
      rwa [Submodule.mem_comap, hl] at this
  induction m with
  | zero =>
    have z : ∀ f ∈ (Pm 0 : Submodule ℝ (SV N S)), ∀ k, D k f = 0 := by rintro _ ⟨s, rfl⟩ k; exact D_co k s
    refine gen 0 _ (fun f hf => ?_) fun j f hf => ?_
    · simp only [z f hf, map_zero, sum_const_zero]
      exact Submodule.zero_mem _
    · rw [lap_U]
      simp only [z f hf, map_zero, sum_const_zero, smul_zero, add_zero, zero_sub]
      have : -(((N : ℝ) - 1) • U j f) + ((((0 : ℕ) : ℝ) + 1) * ((0 : ℕ) + N - 1)) • U j f = 0 := by push_cast; module
      rw [this]
      exact Submodule.zero_mem _
  | succ m ih =>
    refine gen (m + 1) _ (fun f hf => ?_) fun j f hf => ?_
    · have := Submodule.sub_mem _ (Pm_le m (ih f hf)) (Submodule.smul_mem _ (((m : ℝ) + 1) * (m + N - 1)) hf)
      rwa [add_sub_cancel_right] at this
    · rw [lap_U]
      have : U j (∑ k, D k (D k f)) + (2 : ℝ) • D j f - ((N : ℝ) - 1) • U j f + (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + N - 1)) • U j f
          = U j (∑ k, D k (D k f) + (((m : ℝ) + 1) * (m + N - 1)) • f) + (2 : ℝ) • (D j f + ((m + 1 : ℕ) : ℝ) • U j f) := by
        rw [map_add, map_smul]
        push_cast
        module
      rw [this]
      exact Submodule.add_mem _ (U_Pm (ih f hf) j) (Submodule.smul_mem _ _ (D_Pm j (m + 1) f hf))

/-- 補題（中）：回転の生成子は P_m を保つ -/
theorem Rot_Pm (k j : Fin N) (m : ℕ) : ∀ f ∈ (Pm m : Submodule ℝ (SV N S)), Rot k j f ∈ (Pm m : Submodule ℝ (SV N S)) := by
  induction m with
  | zero => rintro _ ⟨s, rfl⟩; rw [Rot_apply, D_co, D_co, map_zero, map_zero, sub_zero]; exact Submodule.zero_mem _
  | succ m ih =>
    refine Pm_ind (X := (Pm (m + 1)).comap (Rot k j)) (fun f hf => Pm_le m (ih f hf)) fun i f hf => ?_
    have : Rot k j (U i f) = U i (Rot k j f) + (if i = j then U k f else 0) - if i = k then U j f else 0 := by
      rw [Rot_apply, Rot_apply, D_U, D_U]
      simp only [map_sub, map_add]
      rw [U_U k i (D j f), U_U j i (D k f), U_U k j (U i f)]
      split_ifs <;> (try simp only [map_zero]) <;> abel
    show Rot k j (U i f) ∈ (Pm (m + 1) : Submodule ℝ (SV N S))
    rw [this]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (U_Pm (ih f hf) i) (ite_mem (U_Pm hf k) _)) (ite_mem (U_Pm hf j) _)

/-- 定理（中）：Γ は P_m を保つ -/
theorem Gam_Pm (hγ : IsCliff γ) (m : ℕ) (f : SV N S) (hf : f ∈ (Pm m : Submodule ℝ (SV N S))) :
    Gam γ f ∈ (Pm m : Submodule ℝ (SV N S)) := by
  have h : Gam γ f = (1 / 2 : ℝ) • ((2 : ℝ) • Gam γ f) := by module
  rw [h, two_Gam hγ]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ =>
    A_Pm _ m _ (A_Pm _ m _ (Rot_Pm k j m f hf))))

/-- 補題（中）：P_1 の元は co c + ΣU_j co(c_j) -/
theorem Pm_one : ∀ f ∈ (Pm 1 : Submodule ℝ (SV N S)), ∃ (c : S) (c' : Fin N → S), f = co c + ∑ j, U j (co (c' j)) := by
  let L : S × (Fin N → S) →ₗ[ℝ] SV N S := co ∘ₗ LinearMap.fst ℝ _ _ + ∑ j, U j ∘ₗ co ∘ₗ LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _
  have hL : ∀ p, L p = co p.1 + ∑ j, U j (co (p.2 j)) := fun p => by simp [L]
  have : (Pm 1 : Submodule ℝ (SV N S)) ≤ LinearMap.range L := by
    refine Pm_ind (m := 0) ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨(s, 0), by rw [hL]; simp⟩
    · rintro j _ ⟨s, rfl⟩
      refine ⟨(0, Pi.single j s), ?_⟩
      rw [hL, sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
  intro f hf
  obtain ⟨p, hp⟩ := this hf
  exact ⟨p.1, p.2, by rw [← hp, hL]⟩

/-- 定理（中）：Γ = −(N − 1) の固有関数で 1 次以下のものは ν co s だけ -/
theorem eigen_one (hγ : IsCliff γ) (hN : 2 ≤ N) {f : SV N S} (hf : f ∈ (Pm 1 : Submodule ℝ (SV N S)))
    (h : Gam γ f = -((N : ℝ) - 1) • f) : ∃ s : S, f = cu γ (co s) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c, c', rfl⟩ := Pm_one f hf
  set s : S := ∑ j, γ (eb j) (c' j)
  have e : ∀ j, Gam γ (U j (co (c' j)) : SV N S) = U j (co (c' j)) - cu γ (co (γ (eb j) (c' j))) := fun j => by
    have : Pd γ (U j (co (c' j)) : SV N S) = co (γ (eb j) (c' j)) - cu γ (U j (co (c' j))) := by
      rw [Pd_apply, cu_apply]
      simp only [D_U, D_co, map_zero, zero_add, map_sub, sum_sub_distrib, U_G]
      congr 1
      rw [sum_eq_single j (fun k _ hk => by rw [if_neg (Ne.symm hk), map_zero]) (by simp), if_pos rfl]
      exact A_co _ _
    rw [Gam_apply, this, map_sub, cu_cu hγ]
    abel
  have h1 : Gam γ (co c + ∑ j, U j (co (c' j)) : SV N S) = (co c + ∑ j, U j (co (c' j))) - co c - cu γ (co s) := by
    rw [map_add, Gam_co, map_sum]
    simp only [e, sum_sub_distrib]
    rw [← map_sum, ← map_sum]
    abel
  set f : SV N S := co c + ∑ j, U j (co (c' j))
  have h2 : (N : ℝ) • f = co c + cu γ (co s) := by
    have := h1.symm.trans h
    have h3 : (N : ℝ) • f = f - -((N : ℝ) - 1) • f := by module
    rw [h3, ← this]
    abel
  have h3 : (N : ℝ) • Gam γ f = -((N : ℝ) - 1) • cu γ (co s) := by
    rw [← map_smul, h2, map_add, Gam_co, zero_add, Gam_cu_co hγ]
  have h4 : ((N : ℝ) - 1) • (co c : SV N S) = 0 := by
    have h5 : (N : ℝ) • Gam γ f = -((N : ℝ) - 1) • (co c + cu γ (co s)) := by rw [h, ← h2]; module
    have h6 := h3.symm.trans h5
    have h7 : ((N : ℝ) - 1) • (co c : SV N S) = -((N : ℝ) - 1) • cu γ (co s) - -((N : ℝ) - 1) • (co c + cu γ (co s)) := by module
    rw [h7, h6, sub_self]
  have h5 : (co c : SV N S) = 0 := (smul_eq_zero.mp h4).resolve_left (by linarith)
  refine ⟨(N : ℝ)⁻¹ • s, ?_⟩
  rw [map_smul, map_smul, ← zero_add (cu γ (co s)), ← h5, ← h2, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- 定理（中・主）：多項式の上のスペクトルの隙間。Γf = μf、f ≠ 0 なら、f は co s か ν co s の形か、|μ + (N − 1)/2| ≥ (N + 1)/2 -/
theorem eigen_gap (hγ : IsCliff γ) (hN : 2 ≤ N) {f : SV N S} {μ : ℝ} (h : Gam γ f = μ • f) (hf0 : f ≠ 0) (m : ℕ)
    (hf : f ∈ (Pm m : Submodule ℝ (SV N S))) :
    (∃ s, f = co s) ∨ (∃ s, f = cu γ (co s)) ∨ (((N : ℝ) + 1) / 2) ^ 2 ≤ (μ + ((N : ℝ) - 1) / 2) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  induction m with
  | zero => obtain ⟨s, hs⟩ := hf; exact Or.inl ⟨s, hs.symm⟩
  | succ m ih =>
    by_cases hc : (μ - (m + 1)) * (μ + (m + N - 1)) = 0
    · rcases mul_eq_zero.mp hc with h1 | h1
      · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        refine Or.inr (Or.inr ?_)
        rw [show μ = m + 1 by linarith]
        exact pow_le_pow_left (by linarith) (by linarith) 2
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · refine Or.inr (Or.inl (eigen_one hγ hN hf ?_))
          rw [h, show μ = -((N : ℝ) - 1) by push_cast at h1; linarith]
        · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
          refine Or.inr (Or.inr ?_)
          rw [show μ = -(m + N - 1) by linarith, ← neg_sq (-((m : ℝ) + N - 1) + (N - 1) / 2)]
          exact pow_le_pow_left (by linarith) (by linarith) 2
    · refine ih ?_
      have h1 := lap_Pm m f hf
      have h2 := Gam_sq hγ f
      rw [h, map_smul, h] at h2
      have h3 : ∑ j, D j (D j f) + (((m : ℝ) + 1) * (m + N - 1)) • f = (-((μ - (m + 1)) * (μ + (m + N - 1)))) • f := by
        rw [← neg_neg (∑ j, D j (D j f)), ← h2]
        module
      rw [h3] at h1
      exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr hc)).mp h1

end SV

end CFT.SphereCalc
