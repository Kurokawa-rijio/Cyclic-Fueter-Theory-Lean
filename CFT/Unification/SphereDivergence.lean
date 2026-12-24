/-
  単位球面の上の積分と部分積分（X.10-B）。

  Mathlib の球面の測度 `volume.toSphere`（s の錐の体積 × N）について
  * 回転不変：∫ F(Rω) dσ = ∫ F dσ（`sint_rot`）
  * 積分記号の下での微分（コンパクトな空間、`hasDerivAt_param`）
  * 回転に沿う微分の積分は 0（`sint_rotDeriv`）
  * 球面の発散定理 ∫ Σ_b(∂_b g_b − (N−1)x_b g_b − x_b Dg_b(x)x) dσ = 0（`sint_div`）
  * Green の公式 ∫ (⟨∇_S h, ∇_S f⟩ + h Δ_S f) dσ = 0（`sint_green`）
  外部の定理は入力に使わない。
-/
import CFT.Unification.SphereBasics
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace CFT.SphereVar -- 球面の上の積分（X.10-B）。

open Finset MeasureTheory Metric
open scoped Pointwise

/-- 単位球面（定義） -/
abbrev Sph (N : ℕ) := sphere (0 : V N) 1

/-- 球面の測度（定義、Mathlib の `toSphere`） -/
noncomputable abbrev sig (N : ℕ) : Measure (Sph N) := (volume : Measure (V N)).toSphere

/-- 球面の上の積分 ∫_S F dσ（定義） -/
noncomputable def sint {N : ℕ} (F : V N → ℝ) : ℝ := ∫ ω : Sph N, F ω ∂(sig N)

/-- 球面の上で連続（定義） -/
def CS {N : ℕ} (F : V N → ℝ) : Prop := Continuous fun ω : Sph N => F ω

section integral

variable {N : ℕ}

/-- 補題（軽）：球面の点の長さは 1 -/
theorem norm_sph (ω : Sph N) : ‖(ω : V N)‖ = 1 := by simpa using ω.2

/-- 補題（軽）：全体で連続なら球面の上で連続 -/
theorem CS.of {F : V N → ℝ} (h : Continuous F) : CS F := h.comp continuous_subtype_val

/-- 補題（軽）：連続なら可積分 -/
theorem CS.int {F : V N → ℝ} (h : CS F) : Integrable (fun ω : Sph N => F ω) (sig N) :=
  Continuous.integrable_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _)

/-- 補題（軽）：和 -/
theorem sint_add {F G : V N → ℝ} (hF : CS F) (hG : CS G) : sint (fun x => F x + G x) = sint F + sint G :=
  integral_add hF.int hG.int

/-- 補題（軽）：差 -/
theorem sint_sub {F G : V N → ℝ} (hF : CS F) (hG : CS G) : sint (fun x => F x - G x) = sint F - sint G :=
  integral_sub hF.int hG.int

/-- 補題（軽）：定数倍 -/
theorem sint_cmul (c : ℝ) (F : V N → ℝ) : sint (fun x => c * F x) = c * sint F := integral_mul_left c _

/-- 補題（軽）：有限和 -/
theorem sint_sum {ι : Type*} (s : Finset ι) {F : ι → V N → ℝ} (h : ∀ i ∈ s, CS (F i)) :
    sint (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, sint (F i) :=
  integral_finset_sum s fun i hi => (h i hi).int

/-- 補題（軽）：球面の上で等しければ積分は等しい -/
theorem sint_congr {F G : V N → ℝ} (h : ∀ x : V N, ‖x‖ = 1 → F x = G x) : sint F = sint G :=
  integral_congr_ae (Filter.Eventually.of_forall fun ω => h ω (norm_sph ω))

/-- 回転が球面に引き起こす写像（定義） -/
noncomputable def sphMap (R : V N ≃ₗᵢ[ℝ] V N) (ω : Sph N) : Sph N :=
  ⟨R ω, by rw [mem_sphere_zero_iff_norm, R.norm_map]; exact norm_sph ω⟩

/-- 補題（軽）：その写像は連続 -/
theorem continuous_sphMap (R : V N ≃ₗᵢ[ℝ] V N) : Continuous (sphMap R) :=
  Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _

/-- 定理（重）：球面の測度は回転で不変 -/
theorem map_sphMap (R : V N ≃ₗᵢ[ℝ] V N) : (sig N).map (sphMap R) = sig N := by
  have hT := (continuous_sphMap R).measurable
  ext s hs
  rw [Measure.map_apply hT hs, Measure.toSphere_apply' _ (hT hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h : (Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphMap R ⁻¹' s) : Set (V N)))
      = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set (V N))) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sphMap R ω, hω, rfl⟩, (R.map_smul r (ω : V N)).symm⟩
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, h⟩
      have hn : R.symm (ω : V N) ∈ sphere (0 : V N) 1 := by
        rw [mem_sphere_zero_iff_norm, R.symm.norm_map]
        exact norm_sph ω
      have ht : sphMap R ⟨R.symm (ω : V N), hn⟩ = ω := Subtype.ext (R.apply_symm_apply _)
      refine ⟨r, hr, _, ⟨⟨R.symm (ω : V N), hn⟩, ?_, rfl⟩, ?_⟩
      · show sphMap R ⟨R.symm (ω : V N), hn⟩ ∈ s
        rw [ht]
        exact hω
      · apply R.injective
        show R (r • R.symm (ω : V N)) = R x
        rw [R.map_smul, R.apply_symm_apply]
        exact h
  rw [h]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- 補題（中）：その写像は可測な埋め込み（逆写像は R⁻¹ の写像） -/
theorem measurableEmbedding_sphMap (R : V N ≃ₗᵢ[ℝ] V N) : MeasurableEmbedding (sphMap R) := by
  let h : Sph N ≃ₜ Sph N :=
    { toFun := sphMap R
      invFun := sphMap R.symm
      left_inv := fun ω => Subtype.ext (R.symm_apply_apply _)
      right_inv := fun ω => Subtype.ext (R.apply_symm_apply _)
      continuous_toFun := continuous_sphMap R
      continuous_invFun := continuous_sphMap R.symm }
  exact h.measurableEmbedding

/-- 定理（中）：積分の回転不変性 -/
theorem sint_rot (R : V N ≃ₗᵢ[ℝ] V N) (F : V N → ℝ) : sint (fun x => F (R x)) = sint F := by
  unfold sint
  conv_rhs => rw [← map_sphMap R]
  rw [(measurableEmbedding_sphMap R).integral_map]
  rfl

/-- 定理（重）：コンパクトな空間の上の積分は、積分記号の下で微分できる -/
theorem hasDerivAt_param {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F F' : ℝ → X → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ t ∈ ball t₀ δ, Continuous (F t))
    (hF' : ContinuousOn (fun p : ℝ × X => F' p.1 p.2) (closedBall t₀ (δ / 2) ×ˢ Set.univ))
    (hd : ∀ t ∈ ball t₀ δ, ∀ x, HasDerivAt (fun s => F s x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, F' t₀ x ∂μ) t₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn hF'
  have h2 : 0 < δ / 2 := by linarith
  have hb : ball t₀ (δ / 2) ⊆ ball t₀ δ := ball_subset_ball (by linarith)
  have hi : ∀ g : X → ℝ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hc : Continuous (F' t₀) := by
    have := hF'.comp_continuous (f := fun x : X => (t₀, x)) (continuous_const.prod_mk continuous_id)
      (fun x => ⟨mem_closedBall_self h2.le, Set.mem_univ _⟩)
    exact this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (F := F) (F' := F') (x₀ := t₀)
    (ε := δ / 2) (bound := fun _ => C) h2 ?_ (hi _ (hF t₀ (mem_ball_self hδ))) (hi _ hc).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [ball_mem_nhds t₀ hδ] with t ht
    exact (hi _ (hF t ht)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x t ht => hC (t, x) ⟨ball_subset_closedBall ht, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun x t ht => hd t (hb ht) x

/-- 正規直交する u, v の平面での回転（定義） -/
noncomputable def rotF (u v : V N) (t : ℝ) (x : V N) : V N :=
  x + ((Real.cos t - 1) * ip u x - Real.sin t * ip v x) • u
    + (Real.sin t * ip u x + (Real.cos t - 1) * ip v x) • v

/-- 補題（中）：回転は長さを保つ -/
theorem norm_rotF {u v : V N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ip u v = 0) (t : ℝ) (x : V N) :
    ‖rotF u v t x‖ = ‖x‖ := by
  have huv' : @inner ℝ (V N) _ u v = 0 := huv
  have e1 : @inner ℝ (V N) _ x u = ip u x := real_inner_comm _ _
  have e2 : @inner ℝ (V N) _ x v = ip v x := real_inner_comm _ _
  have k : ∀ A B : ℝ, ‖x + A • u + B • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * A * ip u x + A ^ 2 + 2 * B * ip v x + B ^ 2 := by
    intro A B
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, huv', e1, e2, norm_smul, hu, hv, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h : ‖rotF u v t x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold rotF
    rw [k]
    linear_combination (ip u x ^ 2 + ip v x ^ 2) * Real.sin_sq_add_cos_sq t
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- 補題（軽）：内積の線形性 -/
theorem ip_add_right (u x y : V N) : ip u (x + y) = ip u x + ip u y := inner_add_right _ _ _

/-- 補題（軽）：内積の線形性 -/
theorem ip_smul_right (u x : V N) (c : ℝ) : ip u (c • x) = c * ip u x := real_inner_smul_right _ _ _

/-- 平面の回転（等長な線形同値、定義） -/
noncomputable def rotE {u v : V N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ip u v = 0) (t : ℝ) : V N ≃ₗᵢ[ℝ] V N :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := rotF u v t
      map_add' := by
        intro x y
        show rotF u v t (x + y) = rotF u v t x + rotF u v t y
        unfold rotF
        rw [ip_add_right, ip_add_right]
        module
      map_smul' := by
        intro c x
        show rotF u v t (c • x) = c • rotF u v t x
        unfold rotF
        rw [ip_smul_right, ip_smul_right]
        module
      norm_map' := norm_rotF hu hv huv t } rfl

/-- 補題（軽）：回転の値 -/
theorem rotE_apply {u v : V N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ip u v = 0) (t : ℝ) (x : V N) :
    rotE hu hv huv t x = rotF u v t x := rfl

/-- 回転の速度（定義） -/
noncomputable def rotV (u v : V N) (t : ℝ) (x : V N) : V N :=
  (-Real.sin t * ip u x - Real.cos t * ip v x) • u + (Real.cos t * ip u x + -Real.sin t * ip v x) • v

/-- 補題（中）：回転の t についての微分 -/
theorem hasDerivAt_rotF (u v : V N) (t : ℝ) (x : V N) :
    HasDerivAt (fun s => rotF u v s x) (rotV u v t x) t := by
  have hc := (Real.hasDerivAt_cos t).sub_const 1
  have hs := Real.hasDerivAt_sin t
  have h1 := ((hc.mul_const (ip u x)).sub (hs.mul_const (ip v x))).smul_const u
  have h2 := ((hs.mul_const (ip u x)).add (hc.mul_const (ip v x))).smul_const v
  exact (h1.const_add x).add h2

/-- 補題（軽）：内積は連続 -/
theorem continuous_ip {X : Type*} [TopologicalSpace X] (u : V N) {y : X → V N} (hy : Continuous y) :
    Continuous fun q => ip u (y q) := continuous_const.inner hy

/-- 補題（中）：回転は (t, x) について連続 -/
theorem continuous_rotF {X : Type*} [TopologicalSpace X] (u v : V N) {t : X → ℝ} {y : X → V N}
    (ht : Continuous t) (hy : Continuous y) : Continuous fun q => rotF u v (t q) (y q) := by
  have c : Continuous fun q => Real.cos (t q) := Real.continuous_cos.comp ht
  have s : Continuous fun q => Real.sin (t q) := Real.continuous_sin.comp ht
  have iu := continuous_ip u hy
  have iv := continuous_ip v hy
  unfold rotF
  exact (hy.add ((((c.sub continuous_const).mul iu).sub (s.mul iv)).smul continuous_const)).add
    (((s.mul iu).add ((c.sub continuous_const).mul iv)).smul continuous_const)

/-- 補題（中）：回転の速度は (t, x) について連続 -/
theorem continuous_rotV {X : Type*} [TopologicalSpace X] (u v : V N) {t : X → ℝ} {y : X → V N}
    (ht : Continuous t) (hy : Continuous y) : Continuous fun q => rotV u v (t q) (y q) := by
  have c : Continuous fun q => Real.cos (t q) := Real.continuous_cos.comp ht
  have s : Continuous fun q => Real.sin (t q) := Real.continuous_sin.comp ht
  have iu := continuous_ip u hy
  have iv := continuous_ip v hy
  unfold rotV
  exact (((s.neg.mul iu).sub (c.mul iv)).smul continuous_const).add
    (((c.mul iu).add (s.neg.mul iv)).smul continuous_const)

/-- 定理（重）：回転に沿う微分の積分は 0 -/
theorem sint_rotDeriv {u v : V N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ip u v = 0) {G : V N → ℝ}
    (hG : ContDiff ℝ 1 G) : sint (fun x => fderiv ℝ G x (ip u x • v - ip v x • u)) = 0 := by
  have k0 : Continuous fun p : ℝ × Sph N => (p.2 : V N) := continuous_subtype_val.comp continuous_snd
  have k1 : Continuous fun p : ℝ × Sph N => rotF u v p.1 p.2 := continuous_rotF u v continuous_fst k0
  have k2 : Continuous fun p : ℝ × Sph N => rotV u v p.1 p.2 := continuous_rotV u v continuous_fst k0
  have k3 : Continuous (fderiv ℝ G) := hG.continuous_fderiv le_rfl
  have k4 : Continuous fun p : ℝ × Sph N => fderiv ℝ G (rotF u v p.1 p.2) := k3.comp k1
  have hF' : Continuous fun p : ℝ × Sph N => fderiv ℝ G (rotF u v p.1 p.2) (rotV u v p.1 p.2) := k4.clm_apply k2
  have hF : ∀ t : ℝ, Continuous fun ω : Sph N => G (rotF u v t ω) := by
    intro t
    have k5 : Continuous fun ω : Sph N => rotF u v t ω := continuous_rotF u v continuous_const continuous_subtype_val
    exact hG.continuous.comp k5
  have hdG : ∀ (t : ℝ) (x : V N), HasDerivAt (fun s => G (rotF u v s x)) (fderiv ℝ G (rotF u v t x) (rotV u v t x)) t :=
    fun t x => ((hG.differentiable le_rfl) (rotF u v t x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rotF u v t x)
  have h : HasDerivAt (fun t : ℝ => ∫ ω : Sph N, G (rotF u v t ω) ∂(sig N))
      (∫ ω : Sph N, fderiv ℝ G (rotF u v 0 ω) (rotV u v 0 ω) ∂(sig N)) 0 := hasDerivAt_param (sig N) (F := fun t (ω : Sph N) => G (rotF u v t ω))
    (F' := fun t (ω : Sph N) => fderiv ℝ G (rotF u v t ω) (rotV u v t ω)) (t₀ := 0) one_pos
    (fun t _ => hF t) hF'.continuousOn
    (fun t _ ω => hdG t ω)
  have hconst : (fun t : ℝ => ∫ ω : Sph N, G (rotF u v t ω) ∂(sig N)) = fun _ => sint G := by
    funext t
    exact sint_rot (rotE hu hv huv t) G
  rw [hconst] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) (sint G))
  refine Eq.trans ?_ h0
  unfold sint
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have e1 : rotF u v 0 (ω : V N) = ω := by simp [rotF]
  have e2 : rotV u v 0 (ω : V N) = ip u ω • v - ip v ω • u := by
    simp only [rotV, Real.sin_zero, Real.cos_zero]
    module
  show fderiv ℝ G ω (ip u ω • v - ip v ω • u) = fderiv ℝ G (rotF u v 0 ω) (rotV u v 0 ω)
  rw [e1, e2]

/-- 補題（軽）：基底の長さ -/
theorem norm_e (i : Fin N) : ‖(e i : V N)‖ = 1 := by
  unfold e
  rw [EuclideanSpace.norm_single, norm_one]

/-- 補題（中）：座標の回転に沿う微分の積分は 0（a = b でも） -/
theorem sint_rotCoord (a b : Fin N) {G : V N → ℝ} (hG : ContDiff ℝ 1 G) :
    sint (fun x => fderiv ℝ G x (x a • e b - x b • e a)) = 0 := by
  by_cases hab : a = b
  · subst hab
    have : (fun x : V N => fderiv ℝ G x (x a • e a - x a • e a)) = fun _ => (0 : ℝ) := by
      funext x
      rw [sub_self, map_zero]
    rw [this]
    exact integral_zero _ _
  · have huv : ip (e a : V N) (e b) = 0 := by rw [ip_e, e_apply, if_neg hab]
    have h := sint_rotDeriv (norm_e a) (norm_e b) huv hG
    simp only [ip_e] at h
    exact h

/-- 定理（重）：球面の発散定理 -/
theorem sint_div {g : Fin N → V N → ℝ} (hg : ∀ b, ContDiff ℝ 1 (g b)) :
    sint (fun x => ∑ b, (fderiv ℝ (g b) x (e b) - ((N : ℝ) - 1) * (x b * g b x) - x b * fderiv ℝ (g b) x x)) = 0 := by
  have hG : ∀ a b, ContDiff ℝ 1 fun y : V N => y a * g b y := fun a b => (smooth_coord a).mul (hg b)
  have hcs : ∀ a b, CS fun x : V N => fderiv ℝ (fun y : V N => y a * g b y) x (x a • e b - x b • e a) := by
    intro a b
    exact CS.of (((hG a b).continuous_fderiv le_rfl).clm_apply
      (((cont_coord a).smul continuous_const).sub ((cont_coord b).smul continuous_const)))
  have h0 : sint (fun x => ∑ b, ∑ a, fderiv ℝ (fun y : V N => y a * g b y) x (x a • e b - x b • e a)) = 0 := by
    have hcs2 : ∀ b, CS fun x : V N => ∑ a, fderiv ℝ (fun y : V N => y a * g b y) x (x a • e b - x b • e a) :=
      fun b => continuous_finset_sum _ fun a _ => hcs a b
    rw [sint_sum univ fun b _ => hcs2 b]
    refine sum_eq_zero fun b _ => ?_
    rw [sint_sum univ fun a _ => hcs a b]
    exact sum_eq_zero fun a _ => sint_rotCoord a b (hG a b)
  refine Eq.trans ?_ h0
  refine sint_congr fun x hx => sum_congr rfl fun b _ => ?_
  have hD : ∀ a, fderiv ℝ (fun y : V N => y a * g b y) x (x a • e b - x b • e a)
      = (x a * x a) * fderiv ℝ (g b) x (e b) - x b * (x a * fderiv ℝ (g b) x (e a))
        + ((if a = b then x a * g b x else 0) - x b * g b x) := by
    intro a
    have h := (hasFDerivAt_coord a x).mul (((hg b).differentiable le_rfl) x).hasFDerivAt
    rw [h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, _root_.map_smul, PiLp.sub_apply, PiLp.smul_apply,
      proj_val, e_apply, eq_self_iff_true, if_true]
    split_ifs <;> ring
  have hs : ∑ a, x a * x a = 1 := by rw [sum_sq, hx, one_pow]
  simp only [hD]
  have t1 : ∑ a, x a * x a * fderiv ℝ (g b) x (e b) = fderiv ℝ (g b) x (e b) := by rw [← sum_mul, hs, one_mul]
  have t2 : ∑ a, x b * (x a * fderiv ℝ (g b) x (e a)) = x b * fderiv ℝ (g b) x x := by rw [← mul_sum, clm_sum]
  have t3 : ∑ a, (if a = b then x a * g b x else 0) = x b * g b x := by
    rw [sum_ite_eq' univ b, if_pos (mem_univ b)]
  have t4 : ∑ _a : Fin N, x b * g b x = (N : ℝ) * (x b * g b x) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, t1, t2, t3, t4]
  ring

/-- 接方向の勾配の内積 ⟨∇_S h, ∇_S f⟩（定義） -/
noncomputable def gradIp (h f : V N → ℝ) (x : V N) : ℝ :=
  ∑ i, fderiv ℝ h x (e i) * fderiv ℝ f x (e i) - fderiv ℝ h x x * fderiv ℝ f x x

/-- 補題（軽）：h = f のときは勾配の二乗 -/
theorem gradIp_self (f : V N → ℝ) (x : V N) : gradIp f f x = gradSq f x := by
  unfold gradIp gradSq
  simp only [pow_two]

/-- 定理（重）：Green の公式 ∫ (⟨∇_S h, ∇_S f⟩ + h Δ_S f) dσ = 0 -/
theorem sint_green {h f : V N → ℝ} (hh : ContDiff ℝ 1 h) (hf : ContDiff ℝ 2 f) :
    sint (fun x => gradIp h f x + h x * sphLap f x) = 0 := by
  have hd := sint_div (g := fun b y => h y * fderiv ℝ f y (e b)) fun b => hh.mul (contDiff_partial hf (e b))
  refine Eq.trans ?_ hd
  refine sint_congr fun x _ => ?_
  have hD : ∀ b w, fderiv ℝ (fun y => h y * fderiv ℝ f y (e b)) x w
      = h x * D2 f x w (e b) + fderiv ℝ f x (e b) * fderiv ℝ h x w := by
    intro b w
    have k := ((hh.differentiable le_rfl) x).hasFDerivAt.mul
      (((contDiff_partial hf (e b)).differentiable le_rfl) x).hasFDerivAt
    rw [k.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      fderiv_partial hf, smul_eq_mul, smul_eq_mul]
  have s1 : ∑ b, x b * fderiv ℝ f x (e b) = fderiv ℝ f x x := clm_sum _ x
  have s2 : ∑ b, x b * D2 f x x (e b) = D2 f x x x := clm_sum (fderiv ℝ (fderiv ℝ f) x x) x
  have hR : ∀ b, fderiv ℝ (fun y => h y * fderiv ℝ f y (e b)) x (e b)
        - ((N : ℝ) - 1) * (x b * (h x * fderiv ℝ f x (e b)))
        - x b * fderiv ℝ (fun y => h y * fderiv ℝ f y (e b)) x x
      = h x * D2 f x (e b) (e b) + fderiv ℝ h x (e b) * fderiv ℝ f x (e b)
        - ((N : ℝ) - 1) * h x * (x b * fderiv ℝ f x (e b))
        - (h x * (x b * D2 f x x (e b)) + fderiv ℝ h x x * (x b * fderiv ℝ f x (e b))) := by
    intro b
    rw [hD, hD]
    ring
  rw [sum_congr rfl fun b _ => hR b, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, s1, s2]
  unfold gradIp sphLap lapE
  ring

/-- 補題（軽）：勾配の二乗は連続 -/
theorem continuous_gradSq {f : V N → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (gradSq f) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  exact (continuous_finset_sum _ fun i _ => (h1.clm_apply continuous_const).pow 2).sub
    ((h1.clm_apply continuous_id).pow 2)

/-- 補題（中）：ラプラシアンは連続 -/
theorem continuous_sphLap {f : V N → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (sphLap f) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
  exact ((continuous_finset_sum _ fun i _ => (h2.clm_apply continuous_const).clm_apply continuous_const).sub
    ((h2.clm_apply continuous_id).clm_apply continuous_id)).sub (continuous_const.mul (h1.clm_apply continuous_id))

/-- 定理（中）：∫ Δ_S f dσ = 0 -/
theorem sint_sphLap {f : V N → ℝ} (hf : ContDiff ℝ 2 f) : sint (sphLap f) = 0 := by
  have h := sint_green (h := fun _ => (1 : ℝ)) contDiff_const hf
  refine Eq.trans ?_ h
  refine sint_congr fun x _ => ?_
  have : fderiv ℝ (fun _ : V N => (1 : ℝ)) x = 0 := (hasFDerivAt_const (1 : ℝ) x).fderiv
  unfold gradIp
  rw [this]
  simp

/-- 定理（中）：部分積分 ∫ |∇_S f|² dσ = −∫ f Δ_S f dσ -/
theorem sint_ibp {f : V N → ℝ} (hf : ContDiff ℝ 2 f) : sint (gradSq f) = -sint (fun x => f x * sphLap f x) := by
  have h := sint_green (hf.of_le (by norm_num)) hf
  simp only [gradIp_self] at h
  rw [sint_add (CS.of (continuous_gradSq hf)) (CS.of (hf.continuous.mul (continuous_sphLap hf)))] at h
  linarith

end integral

end CFT.SphereVar
