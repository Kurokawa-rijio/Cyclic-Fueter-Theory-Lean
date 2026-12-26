/-
  楕円体の上の L² の内積と Dirac 作用素（VII.4 の道具）。

  B(f, g) = ∫w⟨f, g⟩dσ（楕円体の面積の L² の内積、`Bt`）、K = w⁻¹KE（`Kt`）。K は B で対称で、B(Kf, g) = ⟨KE f, g⟩。
  K は楕円体の Dirac 作用素 D に −γ(ν) を掛けたもの：(Kf)(x) = −γ(ν)Dψ(y)（`Kt_dirac`）。大きさは |Kf| = |Dψ|。
-/
import CFT.Quantum.EllipsoidCross
import CFT.Foundations.QuasiModeBound

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ} {m : Fin N → ℝ}

theorem wi_sm (hm : ∀ j, 0 < m j) : Sm (fun x : Eu N => (wF m x)⁻¹) := Sm.inv (wF_sm hm) fun _ hx => (wF_pos hm hx).ne'

/-- B(f, g) = ∫w⟨f, g⟩dσ（定義） -/
noncomputable def Bt (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : SV N S →ₗ[ℝ] SV N S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ⟪mulF (wF m) (wF_sm hm) f, g⟫) (fun f f' g => by dsimp only; rw [map_add, inner_add_left])
    (fun c f g => by dsimp only; rw [map_smul, real_inner_smul_left, smul_eq_mul]) (fun f g g' => inner_add_right _ _ _)
    (fun c f g => by dsimp only; rw [real_inner_smul_right, smul_eq_mul])

theorem Bt_apply (hm : ∀ j, 0 < m j) (f g : SV N S) : Bt m hm f g = ⟪mulF (wF m) (wF_sm hm) f, g⟫ := rfl

/-- K = w⁻¹KE（定義） -/
noncomputable def Kt (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : SV N S →ₗ[ℝ] SV N S :=
  mulF (fun x => (wF m x)⁻¹) (wi_sm hm) ∘ₗ KE γ m hm

theorem Kt_apply (hm : ∀ j, 0 < m j) (f : SV N S) : Kt γ m hm f = mulF (fun x => (wF m x)⁻¹) (wi_sm hm) (KE γ m hm f) := rfl

theorem w_wi (hm : ∀ j, 0 < m j) (f : SV N S) : mulF (wF m) (wF_sm hm) (mulF (fun x => (wF m x)⁻¹) (wi_sm hm) f) = f := ext' fun w => by
  rw [mulF_at, mulF_at, smul_smul, mul_inv_cancel₀ (wF_pos hm (sph_ne w)).ne', one_smul]

theorem wi_w (hm : ∀ j, 0 < m j) (f : SV N S) : mulF (fun x => (wF m x)⁻¹) (wi_sm hm) (mulF (wF m) (wF_sm hm) f) = f := ext' fun w => by
  rw [mulF_at, mulF_at, smul_smul, inv_mul_cancel₀ (wF_pos hm (sph_ne w)).ne', one_smul]

theorem Bt_K (hm : ∀ j, 0 < m j) (f g : SV N S) : Bt m hm (Kt γ m hm f) g = ⟪KE γ m hm f, g⟫ := by rw [Bt_apply, Kt_apply, w_wi hm]

theorem Bt_comm (hm : ∀ j, 0 < m j) (f g : SV N S) : Bt m hm f g = Bt m hm g f := by
  rw [Bt_apply, Bt_apply, inner_mulF, real_inner_comm]

theorem Kt_symm (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) (f g : SV N S) : Bt m hm (Kt γ m hm f) g = Bt m hm f (Kt γ m hm g) := by
  rw [Bt_comm hm f, Bt_K hm, Bt_K hm, KE_symm hγ hm, real_inner_comm]

theorem Bt_nonneg (hm : ∀ j, 0 < m j) (f : SV N S) : 0 ≤ Bt m hm f f := by
  refine MeasureTheory.integral_nonneg fun w => ?_
  show 0 ≤ ⟪(mulF (wF m) (wF_sm hm) f).at' w, f.at' w⟫
  rw [mulF_at, real_inner_smul_left]
  exact mul_nonneg (wF_pos hm (sph_ne w)).le real_inner_self_nonneg

/-- 定理（中・主）：(Kf)(x) = −γ(ν)Dψ(y)。y = M⁻¹x は楕円体の点、ψ(y) = f(My) -/
theorem Kt_dirac (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) {c : ℝ} (hA : IsEll (diagA fun j => m j ^ 2) c) (f : SV N S) (w : sphere (0 : Eu N) 1) :
    (Kt γ m hm f).at' w = -γ (nu (diagA fun j => m j ^ 2) (yp m w)) (dirac (diagA fun j => m j ^ 2) γ (lift m f) (yp m w)) := by
  rw [Kt_apply, mulF_at, dirac_link hγ hm hA, smul_neg, smul_smul, inv_mul_cancel₀ (wF_pos hm (sph_ne w)).ne', one_smul]

theorem Kt_norm (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) {c : ℝ} (hA : IsEll (diagA fun j => m j ^ 2) c) (f : SV N S) (w : sphere (0 : Eu N) 1) :
    ‖(Kt γ m hm f).at' w‖ = ‖dirac (diagA fun j => m j ^ 2) γ (lift m f) (yp m w)‖ := by
  rw [Kt_dirac hγ hm hA, norm_neg, norm_cliff hγ, norm_nu (A_yp_ne hm w), one_mul]

/-- 補題（中）：B についての、有限次元の部分空間（線形写像の像）への分解 -/
theorem decomp {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (hm : ∀ j, 0 < m j) (T : V →ₗ[ℝ] SV N S) (φ : SV N S) :
    ∃ z : V, ∀ z', Bt m hm (φ - T z) (T z') = 0 := by
  have hr : Sm (fun x : Eu N => √(wF m x)) := Sm.sqrt (wF_sm hm) fun _ hx => (wF_pos hm hx).ne'
  let R : SV N S →ₗ[ℝ] SV N S := mulF _ hr
  have hR : ∀ f, R (R f) = mulF (wF m) (wF_sm hm) f := fun f => ext' fun w => by
    rw [mulF_at, mulF_at, mulF_at, smul_smul, Real.mul_self_sqrt (wF_pos hm (sph_ne w)).le]
  let P : Submodule ℝ (SV N S) := LinearMap.range (R ∘ₗ T)
  haveI : FiniteDimensional ℝ P := inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (R ∘ₗ T)))
  obtain ⟨z, hz⟩ := (orthogonalProjection P (R φ)).2
  refine ⟨z, fun z' => ?_⟩
  have h := orthogonalProjection_inner_eq_zero (R φ) (R (T z')) (show R (T z') ∈ P from ⟨z', rfl⟩)
  have h1 : R (T z) = orthogonalProjection P (R φ) := hz
  rw [← h1, ← map_sub] at h
  rw [Bt_apply, ← hR]
  exact (inner_mulF _ hr (R (φ - T z)) (T z')).trans h

end CFT.EllipsoidSphere
