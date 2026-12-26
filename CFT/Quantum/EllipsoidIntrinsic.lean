/-
  最低固有値 μ を、楕円体の Dirac 作用素 `dirac` だけで書く（VII.4 の道具）。

  ψ：楕円体 M = {Σm_j²y_j² = 1} の各点の近くで滑らかなスピノル。面積要素は dA = (Πm_j)⁻¹w dσ（y = M⁻¹x、x ∈ S^{N−1}）。
  定理（`mu_eq`）：μ = √inf_ψ ∫|Dψ|²dA/∫|ψ|²dA。球面の上の作用素 KE は、証明の中だけで使う。
-/
import CFT.Quantum.EllipsoidUpper

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} [Nontrivial (Eu N)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m : Fin N → ℝ}

/-- 楕円体の各点の近くで滑らかなスピノル（定義） -/
def SmoothOn (m : Fin N → ℝ) (ψ : Eu N → S) : Prop := ∀ y ∈ ell (diagA fun j => m j ^ 2), ∀ n : ℕ, ContDiffAt ℝ n ψ y

/-- 楕円体の上の L² のノルムの 2 乗 ∫|ψ|²dA（(Πm_j)⁻¹ は比で消えるので省く、定義） -/
noncomputable def nsq (m : Fin N → ℝ) (ψ : Eu N → S) : ℝ := ∫ w, wF m (w : Eu N) * ‖ψ (yp m w)‖ ^ 2 ∂sg N

/-- 補題（中）：楕円体の上のスピノルは、球面の上の滑らかな関数から来る -/
theorem exists_lift (hm : ∀ j, 0 < m j) {ψ : Eu N → S} (hψ : SmoothOn m ψ) :
    ∃ f : SV N S, ∀ y ∈ ell (diagA fun j => m j ^ 2), ψ y = lift m f y := by
  have hin : ∀ x : Eu N, x ≠ 0 → yp m (‖x‖⁻¹ • x) ∈ ell (diagA fun j => m j ^ 2) := fun x hx =>
    yp_mem hm ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
  have hF : Sm (fun x : Eu N => ψ (yp m (‖x‖⁻¹ • x))) := by
    refine ⟨fun x hx n => ?_, fun r hr x => ?_⟩
    · have h1 : ContDiffAt ℝ n (fun x : Eu N => ‖x‖⁻¹ • x) x := ((norm_smooth hx n).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      have h2 : ContDiffAt ℝ n (fun x : Eu N => yp m (‖x‖⁻¹ • x)) x := (diagA fun j => (m j)⁻¹).contDiff.contDiffAt.comp x h1
      exact ContDiffAt.comp x (hψ _ (hin x hx) n) h2
    · have : ‖r • x‖⁻¹ • r • x = ‖x‖⁻¹ • x := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv]
        congr 1
        rw [mul_assoc, mul_comm ‖x‖⁻¹ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rw [this]
  refine ⟨mk _ hF, fun y hy => ?_⟩
  have h1 : ‖diagA m y‖ = 1 := by
    have h : ‖diagA m y‖ ^ 2 = 1 ^ 2 := by
      have hy' : ⟪diagA (fun j => m j ^ 2) y, y⟫ = 1 := hy
      rw [diag_quad] at hy'
      rw [← real_inner_self_eq_norm_sq, inner_coord, one_pow, ← hy']
      exact sum_congr rfl fun j _ => by rw [diagA_apply]; ring
    exact (sq_eq_sq (norm_nonneg _) zero_le_one).mp h
  have hx : diagA m y ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have h2 : yp m (diagA m y) = y := by
    ext j
    rw [yp_apply, diagA_apply, inv_mul_cancel_left₀ (hm j).ne']
  unfold lift
  rw [ex_mk _ hF _ hx, h1, inv_one, one_smul, h2]

theorem lift_smooth (hm : ∀ j, 0 < m j) (f : SV N S) : SmoothOn m (lift m f) := fun y hy n => by
  have hx : diagA m y ≠ 0 := fun h => ell_ne hy (by
    ext j
    have h1 : (diagA m y) j = 0 := by rw [h]; rfl
    rw [diagA_apply] at h1
    rw [diagA_apply, (mul_eq_zero.mp h1).resolve_left (hm j).ne', mul_zero]
    rfl)
  exact ContDiffAt.comp y (f.sm.smooth _ hx n) (diagA m).contDiff.contDiffAt

/-- 補題（中）：B(f, f) = ∫|ψ|²dA、B(Kf, Kf) = ∫|Dψ|²dA -/
theorem nsq_lift (hm : ∀ j, 0 < m j) (f : SV N S) : nsq m (lift m f) = Bt m hm f f := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show wF m (w : Eu N) * ‖lift m f (yp m w)‖ ^ 2 = ⟪(mulF (wF m) (wF_sm hm) f).at' w, f.at' w⟫
  rw [mulF_at, real_inner_smul_left, real_inner_self_eq_norm_sq, lift_yp hm]

theorem nsq_dirac (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) {c : ℝ} (hA : IsEll (diagA fun j => m j ^ 2) c) (f : SV N S) :
    nsq m (dirac (diagA fun j => m j ^ 2) γ (lift m f)) = Bt m hm (Kt γ m hm f) (Kt γ m hm f) := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show wF m (w : Eu N) * ‖dirac (diagA fun j => m j ^ 2) γ (lift m f) (yp m w)‖ ^ 2 = ⟪(mulF (wF m) (wF_sm hm) (Kt γ m hm f)).at' w, (Kt γ m hm f).at' w⟫
  rw [mulF_at, real_inner_smul_left, real_inner_self_eq_norm_sq, Kt_norm hγ hm hA]

/-- 定理（重・主）：最低固有値 μ を、楕円体の Dirac 作用素だけで書いた形 -/
theorem mu_eq (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) : mu (S := S) γ m hm
    = √(sInf {r | ∃ ψ : Eu N → S, SmoothOn m ψ ∧ (∃ y ∈ ell (diagA fun j => m j ^ 2), ψ y ≠ 0) ∧
        r = nsq m (dirac (diagA fun j => m j ^ 2) γ ψ) / nsq m ψ}) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    subst h
    exact not_subsingleton (Eu 0) inferInstance
  obtain ⟨c, hA⟩ := isEll_diag (fun j => m j ^ 2) fun j => pow_pos (hm j) 2
  unfold mu
  congr 2
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨lift m f, lift_smooth hm f, ?_, by rw [nsq_dirac hγ hm hA, nsq_lift hm]⟩
    by_contra h
    push_neg at h
    exact hf (ext' fun w => by rw [← lift_yp hm, h _ (yp_mem hm w), zero_at])
  · rintro ⟨ψ, hψ, ⟨y, hy, h0⟩, rfl⟩
    obtain ⟨f, hf⟩ := exists_lift hm hψ
    refine ⟨f, fun h => h0 ?_, ?_⟩
    · rw [hf y hy, h]
      unfold lift ex
      split_ifs <;> rfl
    · rw [← nsq_dirac hγ hm hA, ← nsq_lift hm]
      congr 1
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        show wF m (w : Eu (n + 1)) * ‖dirac _ γ ψ (yp m w)‖ ^ 2 = wF m (w : Eu (n + 1)) * ‖dirac _ γ (lift m f) (yp m w)‖ ^ 2
        rw [dirac_congr hA (yp_mem hm w) ((hψ _ (yp_mem hm w) 1).differentiableAt le_rfl) ((lift_smooth hm f _ (yp_mem hm w) 1).differentiableAt le_rfl) hf]
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        show wF m (w : Eu (n + 1)) * ‖ψ (yp m w)‖ ^ 2 = wF m (w : Eu (n + 1)) * ‖lift m f (yp m w)‖ ^ 2
        rw [hf _ (yp_mem hm w)]

end CFT.EllipsoidSphere
