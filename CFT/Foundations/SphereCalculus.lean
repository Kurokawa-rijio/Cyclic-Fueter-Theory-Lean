/-
  球面 S^n ⊂ ℝ^{n+1} の上の微分と積分（VII.4 の道具）。

  球面の上の関数を、E∖{0} で滑らかな 0 次同次の関数 F(rx) = F(x) として扱う（`Sm`）。
    u_j = x_j/|x|、d_j = |x|∂_j（どちらも 0 次同次を保つ。d_j は球面の接方向の微分）
    Σ u_j d_j = 0、d_j u_k = δ_jk − u_j u_k、[d_j, d_k] = u_j d_k − u_k d_j
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace CFT.SphereCalc

open Finset

variable {N : ℕ} {S T W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- ℝ^N -/
abbrev Eu (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- 標準基底 -/
noncomputable def eb (j : Fin N) : Eu N := EuclideanSpace.single j 1

/-- 球面の上の滑らかな関数：E∖{0} で滑らかな 0 次同次の関数（定義） -/
structure Sm (F : Eu N → S) : Prop where
  smooth : ∀ x, x ≠ 0 → ∀ n : ℕ, ContDiffAt ℝ n F x
  homog : ∀ (r : ℝ), 0 < r → ∀ x, F (r • x) = F x

/-- u_j = x_j/|x|（定義） -/
noncomputable def u (j : Fin N) (x : Eu N) : ℝ := ‖x‖⁻¹ * x j

/-- d_j = |x|∂_j（定義） -/
noncomputable def d (j : Fin N) (F : Eu N → S) (x : Eu N) : S := ‖x‖ • fderiv ℝ F x (eb j)

theorem Sm.diff {F : Eu N → S} (h : Sm F) {x : Eu N} (hx : x ≠ 0) : DifferentiableAt ℝ F x :=
  (h.smooth x hx 1).differentiableAt le_rfl

theorem Sm.const (c : S) : Sm (fun _ : Eu N => c) := ⟨fun _ _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

theorem Sm.add {F G : Eu N → S} (hF : Sm F) (hG : Sm G) : Sm (fun x => F x + G x) :=
  ⟨fun x hx n => (hF.smooth x hx n).add (hG.smooth x hx n), fun r hr x => by rw [hF.homog r hr, hG.homog r hr]⟩

theorem Sm.clm {F : Eu N → S} (hF : Sm F) (L : S →L[ℝ] T) : Sm (fun x => L (F x)) :=
  ⟨fun x hx n => L.contDiff.contDiffAt.comp x (hF.smooth x hx n), fun r hr x => by rw [hF.homog r hr]⟩

theorem Sm.bil {F : Eu N → S} {G : Eu N → T} (B : S →L[ℝ] T →L[ℝ] W) (hF : Sm F) (hG : Sm G) :
    Sm (fun x => B (F x) (G x)) :=
  ⟨fun x hx n => B.isBoundedBilinearMap.contDiff.contDiffAt.comp x ((hF.smooth x hx n).prod (hG.smooth x hx n)),
    fun r hr x => by rw [hF.homog r hr, hG.homog r hr]⟩

theorem Sm.smul {f : Eu N → ℝ} {F : Eu N → S} (hf : Sm f) (hF : Sm F) : Sm (fun x => f x • F x) :=
  ⟨fun x hx n => (hf.smooth x hx n).smul (hF.smooth x hx n), fun r hr x => by rw [hf.homog r hr, hF.homog r hr]⟩

theorem Sm.mul {f g : Eu N → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun x => f x * g x) := hf.smul hg

theorem Sm.sum {ι : Type*} (s : Finset ι) {F : ι → Eu N → S} (h : ∀ i ∈ s, Sm (F i)) : Sm (fun x => ∑ i ∈ s, F i x) :=
  ⟨fun x hx n => ContDiffAt.sum fun i hi => (h i hi).smooth x hx n,
    fun r hr x => sum_congr rfl fun i hi => (h i hi).homog r hr x⟩

theorem norm_smooth {x : Eu N} (hx : x ≠ 0) (n : ℕ) : ContDiffAt ℝ n (fun y : Eu N => ‖y‖) x := contDiffAt_norm ℝ hx

theorem coord_smooth (j : Fin N) (x : Eu N) (n : ℕ) : ContDiffAt ℝ n (fun y : Eu N => y j) x :=
  (EuclideanSpace.proj j : Eu N →L[ℝ] ℝ).contDiff.contDiffAt

theorem Sm.u (j : Fin N) : Sm (u j : Eu N → ℝ) := by
  refine ⟨fun x hx n => ((norm_smooth hx n).inv (norm_ne_zero_iff.mpr hx)).mul (coord_smooth j x n), fun r hr x => ?_⟩
  unfold SphereCalc.u
  rw [norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply, smul_eq_mul, mul_inv]
  have := hr.ne'
  rw [show r⁻¹ * ‖x‖⁻¹ * (r * x j) = (r⁻¹ * r) * (‖x‖⁻¹ * x j) by ring, inv_mul_cancel₀ this, one_mul]

/-- 補題（軽）：0 次同次の関数の微分は −1 次同次 -/
theorem Sm.fderiv_homog {F : Eu N → S} (h : Sm F) {r : ℝ} (hr : 0 < r) {x : Eu N} (hx : x ≠ 0) (v : Eu N) :
    r • fderiv ℝ F (r • x) v = fderiv ℝ F x v := by
  have h1 : HasFDerivAt (fun y : Eu N => F (r • y)) ((fderiv ℝ F (r • x)).comp (r • ContinuousLinearMap.id ℝ (Eu N))) x :=
    HasFDerivAt.comp x (h.diff (smul_ne_zero hr.ne' hx)).hasFDerivAt ((hasFDerivAt_id x).const_smul r)
  have h2 : (fun y : Eu N => F (r • y)) = F := funext fun y => h.homog r hr y
  rw [h2] at h1
  rw [h1.fderiv]
  simp

theorem Sm.d {F : Eu N → S} (h : Sm F) (j : Fin N) : Sm (d j F) := by
  refine ⟨fun x hx n => (norm_smooth hx n).smul ?_, fun r hr x => ?_⟩
  · have h1 : ContDiffAt ℝ n (fderiv ℝ F) x := (h.smooth x hx (n + 1)).fderiv_right (by exact_mod_cast le_rfl)
    exact h1.clm_apply contDiffAt_const
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [smul_zero]
    · unfold SphereCalc.d
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm, mul_smul, h.fderiv_homog hr hx]

/-! ### 微分の規則（x ≠ 0） -/

variable {x : Eu N}

theorem d_const (j : Fin N) (c : S) (x : Eu N) : d j (fun _ => c) x = 0 := by
  unfold d
  rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, smul_zero]

theorem d_add (j : Fin N) {F G : Eu N → S} (hF : Sm F) (hG : Sm G) (hx : x ≠ 0) :
    d j (fun x => F x + G x) x = d j F x + d j G x := by
  unfold d
  rw [fderiv_add (hF.diff hx) (hG.diff hx), ContinuousLinearMap.add_apply, smul_add]

theorem d_clm (j : Fin N) {F : Eu N → S} (hF : Sm F) (L : S →L[ℝ] T) (hx : x ≠ 0) :
    d j (fun x => L (F x)) x = L (d j F x) := by
  unfold d
  have h : HasFDerivAt (fun x => L (F x)) (L.comp (fderiv ℝ F x)) x := L.hasFDerivAt.comp x (hF.diff hx).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, map_smul]

theorem d_bil (j : Fin N) {F : Eu N → S} {G : Eu N → T} (B : S →L[ℝ] T →L[ℝ] W) (hF : Sm F) (hG : Sm G) (hx : x ≠ 0) :
    d j (fun x => B (F x) (G x)) x = B (d j F x) (G x) + B (F x) (d j G x) := by
  unfold d
  have h0 : HasFDerivAt (fun x => B (F x)) (B.comp (fderiv ℝ F x)) x := B.hasFDerivAt.comp x (hF.diff hx).hasFDerivAt
  rw [(h0.clm_apply (hG.diff hx).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_smul,
    ContinuousLinearMap.smul_apply, smul_add]
  exact add_comm _ _

theorem d_smul (j : Fin N) {f : Eu N → ℝ} {F : Eu N → S} (hf : Sm f) (hF : Sm F) (hx : x ≠ 0) :
    d j (fun x => f x • F x) x = d j f x • F x + f x • d j F x := d_bil j (ContinuousLinearMap.lsmul ℝ ℝ) hf hF hx

theorem d_mul (j : Fin N) {f g : Eu N → ℝ} (hf : Sm f) (hg : Sm g) (hx : x ≠ 0) :
    d j (fun x => f x * g x) x = d j f x * g x + f x * d j g x := d_smul j hf hg hx

theorem d_sum (j : Fin N) {ι : Type*} (s : Finset ι) {F : ι → Eu N → S} (h : ∀ i ∈ s, Sm (F i)) (hx : x ≠ 0) :
    d j (fun x => ∑ i ∈ s, F i x) x = ∑ i ∈ s, d j (F i) x := by
  unfold d
  rw [fderiv_sum fun i hi => (h i hi).diff hx, ContinuousLinearMap.sum_apply, smul_sum]

theorem coord_eb (j k : Fin N) : (eb j : Eu N) k = if k = j then 1 else 0 := EuclideanSpace.single_apply j 1 k

theorem eq_sum_eb (x : Eu N) : x = ∑ j, x j • (eb j : Eu N) := by
  ext k
  have h : (∑ j, x j • (eb j : Eu N)) k = ∑ j, (x j • (eb j : Eu N)) k :=
    map_sum (EuclideanSpace.proj k : Eu N →L[ℝ] ℝ) (fun j => x j • (eb j : Eu N)) univ
  rw [h]
  simp [coord_eb]

theorem inner_eb (x : Eu N) (j : Fin N) : @inner ℝ _ _ x (eb j) = x j := by
  unfold eb
  rw [EuclideanSpace.inner_single_right]
  simp

theorem norm_fderiv (hx : x ≠ 0) (v : Eu N) : fderiv ℝ (fun y : Eu N => ‖y‖) x v = ‖x‖⁻¹ * @inner ℝ _ _ x v := by
  have h1 : HasFDerivAt (fun y : Eu N => ‖y‖ ^ 2) (innerSL ℝ x + innerSL ℝ x) x := by
    rw [← two_nsmul]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h0 := ((norm_smooth hx 1).differentiableAt le_rfl).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Eu N => ‖y‖ ^ 2) (‖x‖ • fderiv ℝ (fun y : Eu N => ‖y‖) x + ‖x‖ • fderiv ℝ (fun y : Eu N => ‖y‖) x) x :=
    (h0.mul h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq ‖y‖)
  have h3 := congrArg (fun L => L v) (h2.unique h1)
  have hn := norm_ne_zero_iff.mpr hx
  have h4 : ‖x‖ * fderiv ℝ (fun y : Eu N => ‖y‖) x v + ‖x‖ * fderiv ℝ (fun y : Eu N => ‖y‖) x v
      = @inner ℝ _ _ x v + @inner ℝ _ _ x v := h3
  rw [eq_inv_mul_iff_mul_eq₀ hn]
  linarith

/-- 定理（軽）：d_j u_k = δ_jk − u_j u_k -/
theorem d_u (j k : Fin N) (hx : x ≠ 0) : d j (u k) x = (if k = j then 1 else 0) - u j x * u k x := by
  have hn := norm_ne_zero_iff.mpr hx
  have h1 := ((norm_smooth hx 1).differentiableAt le_rfl).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Eu N => ‖y‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun y : Eu N => ‖y‖) x) x := (_root_.hasDerivAt_inv hn).comp_hasFDerivAt x h1
  have h3 : HasFDerivAt (fun y : Eu N => y k) (EuclideanSpace.proj k : Eu N →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : Eu N →L[ℝ] ℝ).hasFDerivAt
  have h4 : fderiv ℝ (u k) x = _ := (h2.mul h3).fderiv
  unfold d
  rw [h4]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_fderiv hx, inner_eb]
  have h5 : (EuclideanSpace.proj k : Eu N →L[ℝ] ℝ) (eb j) = if k = j then 1 else 0 := coord_eb j k
  rw [h5]
  unfold u
  split_ifs <;> field_simp <;> ring

/-- 定理（軽）：Σ u_j² = 1 -/
theorem sum_u_sq (hx : x ≠ 0) : ∑ j, u j x * u j x = 1 := by
  have hn := norm_ne_zero_iff.mpr hx
  have h := EuclideanSpace.norm_eq x
  have h2 : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
    rw [h, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h3 : ∑ j, u j x * u j x = (‖x‖ ^ 2)⁻¹ * ∑ j, x j ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold u; field_simp; ring
  rw [h3, ← h2, inv_mul_cancel₀ (pow_ne_zero 2 hn)]

/-- 定理（軽）：Σ u_j d_j F = 0（Euler の恒等式） -/
theorem sum_u_d {F : Eu N → S} (hF : Sm F) (hx : x ≠ 0) : ∑ j, u j x • d j F x = 0 := by
  have hn := norm_ne_zero_iff.mpr hx
  have h1 : ∑ j, u j x • d j F x = fderiv ℝ F x x := by
    conv_rhs => rw [eq_sum_eb x, map_sum]
    rw [← eq_sum_eb x]
    refine sum_congr rfl fun j _ => ?_
    unfold u d
    rw [smul_smul, map_smul]
    congr 1
    field_simp
  have h2 : HasDerivAt (fun r : ℝ => F (r • x)) (fderiv ℝ F ((1 : ℝ) • x) ((1 : ℝ) • x)) 1 :=
    HasFDerivAt.comp_hasDerivAt (1 : ℝ) (hF.diff (by rwa [one_smul])).hasFDerivAt ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have h3 : (fun r : ℝ => F (r • x)) =ᶠ[nhds 1] fun _ => F x :=
    (eventually_gt_nhds one_pos).mono fun r hr => hF.homog r hr x
  have h4 := h2.unique ((hasDerivAt_const (1 : ℝ) (F x)).congr_of_eventuallyEq h3)
  rw [one_smul] at h4
  rw [h1, h4]

/-- 補題（中）：d_j d_k F = u_j d_k F + |x|² ∂_j∂_k F -/
theorem d_d {F : Eu N → S} (hF : Sm F) (hx : x ≠ 0) (j k : Fin N) :
    d j (d k F) x = u j x • d k F x + ‖x‖ ^ 2 • fderiv ℝ (fderiv ℝ F) x (eb j) (eb k) := by
  have hn := norm_ne_zero_iff.mpr hx
  have h1 := ((norm_smooth hx 1).differentiableAt le_rfl).hasFDerivAt
  have h0 : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ F) x := (hF.smooth x hx (1 + 1)).fderiv_right (by exact_mod_cast le_rfl)
  have h2 : HasFDerivAt (fun y => fderiv ℝ F y (eb k)) ((fderiv ℝ (fderiv ℝ F) x).flip (eb k)) x := by
    have := (h0.differentiableAt le_rfl).hasFDerivAt.clm_apply (hasFDerivAt_const (eb k : Eu N) x)
    refine this.congr_fderiv ?_
    ext v
    simp
  have h3 : fderiv ℝ (d k F) x = _ := (h1.smul h2).fderiv
  have h4 : d j (d k F) x = ‖x‖ • (fderiv ℝ (d k F) x) (eb j) := rfl
  rw [h4, h3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, norm_fderiv hx, inner_eb]
  unfold u d
  rw [smul_add, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2
  · field_simp
  · ring

/-- 定理（中）：[d_j, d_k] = u_j d_k − u_k d_j -/
theorem d_comm {F : Eu N → S} (hF : Sm F) (hx : x ≠ 0) (j k : Fin N) :
    d j (d k F) x - d k (d j F) x = u j x • d k F x - u k x • d j F x := by
  have h : fderiv ℝ (fderiv ℝ F) x (eb j) (eb k) = fderiv ℝ (fderiv ℝ F) x (eb k) (eb j) :=
    (hF.smooth x hx 2).isSymmSndFDerivAt (by simp) (eb j) (eb k)
  rw [d_d hF hx, d_d hF hx, h]
  abel

end CFT.SphereCalc
