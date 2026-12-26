/-
  球面の上の滑らかな関数の空間と、その上の作用素（VII.4 の道具）。

  SV N S：S^{N−1} の上の、値が S の滑らかな関数の空間。内積は ∫⟨f, g⟩dσ。
  作用素：U j（u_j を掛ける）、D j（接方向の微分）、A L（値に線形写像 L を施す）、co s（定数の関数）。
  交換関係と内積についての性質を、線形作用素の等式として述べる。
  回転の生成子 Rot k j = U k D j − U j D k は反対称。
-/
import CFT.Foundations.SphereIntegral

namespace CFT.SphereCalc

open Finset MeasureTheory Metric Set

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

open Classical in
/-- 球面の上の関数を 0 次同次に延ばしたもの（定義） -/
noncomputable def ex (f : sphere (0 : Eu N) 1 → S) (x : Eu N) : S :=
  if h : x = 0 then 0 else f ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem Sm.congr {F G : Eu N → S} (hF : Sm F) (h : ∀ x, x ≠ 0 → G x = F x) : Sm G := by
  refine ⟨fun x hx n => (hF.smooth x hx n).congr_of_eventuallyEq ?_, fun r hr x => ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds hx] with y hy using h y hy
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [smul_zero]
    · rw [h _ (smul_ne_zero hr.ne' hx), h x hx, hF.homog r hr]

theorem d_congr {F G : Eu N → S} (h : ∀ x, x ≠ 0 → G x = F x) (j : Fin N) {x : Eu N} (hx : x ≠ 0) : d j G x = d j F x := by
  have : G =ᶠ[nhds x] F := by filter_upwards [isOpen_ne.mem_nhds hx] with y hy using h y hy
  unfold d
  rw [this.fderiv_eq]

theorem ex_apply (f : sphere (0 : Eu N) 1 → S) (w : sphere (0 : Eu N) 1) : ex f w = f w := by
  unfold ex
  rw [dif_neg (sph_ne w)]
  congr 1
  ext1
  show ‖(w : Eu N)‖⁻¹ • (w : Eu N) = w
  rw [sph_norm, inv_one, one_smul]

theorem ex_of {F : Eu N → S} (hF : Sm F) {x : Eu N} (hx : x ≠ 0) : ex (fun w => F w) x = F x := by
  unfold ex
  rw [dif_neg hx]
  exact hF.homog _ (inv_pos.mpr (norm_pos_iff.mpr hx)) x

/-- 滑らかな関数の空間（部分加群として） -/
def smSub (N : ℕ) (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] : Submodule ℝ (sphere (0 : Eu N) 1 → S) where
  carrier := {f | Sm (ex f)}
  add_mem' := fun {f g} hf hg => (Sm.add hf hg).congr fun x hx => by simp only [ex, dif_neg hx, Pi.add_apply]
  zero_mem' := (Sm.const (0 : S)).congr fun x hx => by simp only [ex, dif_neg hx, Pi.zero_apply]
  smul_mem' := fun c f hf => ((Sm.const c).smul hf).congr fun x hx => by simp only [ex, dif_neg hx, Pi.smul_apply]

/-- 球面の上の滑らかな関数の空間（定義） -/
def SV (N : ℕ) (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] : Type _ := smSub N S

noncomputable instance : AddCommGroup (SV N S) := inferInstanceAs (AddCommGroup (smSub N S))
noncomputable instance : Module ℝ (SV N S) := inferInstanceAs (Module ℝ (smSub N S))

namespace SV

/-- 値 -/
def at' (f : SV N S) : sphere (0 : Eu N) 1 → S := f.1

theorem sm (f : SV N S) : Sm (ex f.at') := f.2

theorem ext' {f g : SV N S} (h : ∀ w, f.at' w = g.at' w) : f = g := Subtype.ext (funext h)

@[simp] theorem add_at (f g : SV N S) (w : sphere (0 : Eu N) 1) : (f + g).at' w = f.at' w + g.at' w := rfl
@[simp] theorem smul_at (c : ℝ) (f : SV N S) (w : sphere (0 : Eu N) 1) : (c • f).at' w = c • f.at' w := rfl
@[simp] theorem sub_at (f g : SV N S) (w : sphere (0 : Eu N) 1) : (f - g).at' w = f.at' w - g.at' w := rfl
@[simp] theorem neg_at (f : SV N S) (w : sphere (0 : Eu N) 1) : (-f).at' w = -f.at' w := rfl
@[simp] theorem zero_at (w : sphere (0 : Eu N) 1) : (0 : SV N S).at' w = 0 := rfl

@[simp] theorem sum_at {ι : Type*} (s : Finset ι) (f : ι → SV N S) (w : sphere (0 : Eu N) 1) :
    (∑ i ∈ s, f i).at' w = ∑ i ∈ s, (f i).at' w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert h ih => rw [sum_insert h, sum_insert h, add_at, ih]

/-- 0 次同次の滑らかな関数から作る -/
def mk (F : Eu N → S) (hF : Sm F) : SV N S := ⟨fun w => F w, hF.congr fun _ hx => ex_of hF hx⟩

@[simp] theorem mk_at (F : Eu N → S) (hF : Sm F) (w : sphere (0 : Eu N) 1) : (mk F hF).at' w = F w := rfl

theorem ex_mk (F : Eu N → S) (hF : Sm F) (x : Eu N) (hx : x ≠ 0) : ex (mk F hF).at' x = F x := ex_of hF hx

/-- 微分 D_j（定義） -/
noncomputable def D (j : Fin N) : SV N S →ₗ[ℝ] SV N S where
  toFun f := mk (d j (ex f.at')) (f.sm.d j)
  map_add' f g := ext' fun w => by
    rw [mk_at, add_at, mk_at, mk_at, ← d_add j f.sm g.sm (sph_ne w)]
    exact d_congr (fun x hx => by simp only [ex, dif_neg hx, add_at]) j (sph_ne w)
  map_smul' c f := ext' fun w => by
    rw [mk_at, RingHom.id_apply, smul_at, mk_at]
    have h := d_smul j (Sm.const c) f.sm (sph_ne w)
    rw [d_const, zero_smul, zero_add] at h
    rw [← h]
    exact d_congr (fun x hx => by simp only [ex, dif_neg hx, smul_at]) j (sph_ne w)

/-- 関数 a を掛ける（定義） -/
noncomputable def mulF (a : Eu N → ℝ) (ha : Sm a) : SV N S →ₗ[ℝ] SV N S where
  toFun f := mk (fun x => a x • ex f.at' x) (ha.smul f.sm)
  map_add' f g := ext' fun w => by simp only [mk_at, ex_apply, add_at, smul_add]
  map_smul' c f := ext' fun w => by simp only [mk_at, ex_apply, smul_at, RingHom.id_apply]; exact smul_comm _ _ _

theorem mulF_at (a : Eu N → ℝ) (ha : Sm a) (f : SV N S) (w : sphere (0 : Eu N) 1) :
    (mulF a ha f).at' w = a w • f.at' w := by
  show a w • ex f.at' w = _
  rw [ex_apply]

/-- u_j を掛ける（定義） -/
noncomputable def U (j : Fin N) : SV N S →ₗ[ℝ] SV N S := mulF (u j) (Sm.u j)

theorem U_at (j : Fin N) (f : SV N S) (w : sphere (0 : Eu N) 1) : (U j f).at' w = u j w • f.at' w := mulF_at _ _ f w

/-- 値に線形写像を施す（定義） -/
noncomputable def A (L : S →L[ℝ] S) : SV N S →ₗ[ℝ] SV N S where
  toFun f := mk (fun x => L (ex f.at' x)) (f.sm.clm L)
  map_add' f g := ext' fun w => by simp only [mk_at, ex_apply, add_at, map_add]
  map_smul' c f := ext' fun w => by simp only [mk_at, ex_apply, smul_at, _root_.map_smul, RingHom.id_apply]

theorem A_at (L : S →L[ℝ] S) (f : SV N S) (w : sphere (0 : Eu N) 1) : (A L f).at' w = L (f.at' w) := by
  show L (ex f.at' w) = _
  rw [ex_apply]

/-- 定数の関数（定義） -/
noncomputable def co : S →ₗ[ℝ] SV N S where
  toFun s := mk (fun _ => s) (Sm.const s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem co_at (s : S) (w : sphere (0 : Eu N) 1) : (co s : SV N S).at' w = s := rfl

theorem D_at (j : Fin N) (f : SV N S) (w : sphere (0 : Eu N) 1) : (D j f).at' w = d j (ex f.at') w := rfl

theorem D_mk (j : Fin N) (F : Eu N → S) (hF : Sm F) (w : sphere (0 : Eu N) 1) : (D j (mk F hF)).at' w = d j F w :=
  d_congr (ex_mk F hF) j (sph_ne w)

/-! ### 交換関係 -/

theorem D_co (j : Fin N) (s : S) : D j (co s : SV N S) = 0 := ext' fun w => by
  rw [zero_at]
  exact (D_mk j _ (Sm.const s) w).trans (d_const j s _)

/-- D_j(af) = (d_ja)f + aD_jf -/
theorem D_mulF (j : Fin N) (a : Eu N → ℝ) (ha : Sm a) (f : SV N S) :
    D j (mulF a ha f) = mulF (d j a) (ha.d j) f + mulF a ha (D j f) := ext' fun w => by
  rw [add_at, mulF_at, mulF_at, D_at j f]
  refine (D_mk j _ (ha.smul f.sm) w).trans ?_
  rw [d_smul j ha f.sm (sph_ne w), ex_apply]

theorem D_U (j k : Fin N) (f : SV N S) : D j (U k f) = U k (D j f) + (if k = j then f else 0) - U j (U k f) := by
  unfold U
  rw [D_mulF]
  refine ext' fun w => ?_
  simp only [add_at, sub_at, mulF_at, d_u j k (sph_ne w)]
  split_ifs
  · module
  · rw [zero_at]
    module

theorem D_A (j : Fin N) (L : S →L[ℝ] S) (f : SV N S) : D j (A L f) = A L (D j f) := ext' fun w => by
  rw [A_at, D_at j f]
  exact (D_mk j _ (f.sm.clm L) w).trans (d_clm j f.sm L (sph_ne w))

theorem U_A (j : Fin N) (L : S →L[ℝ] S) (f : SV N S) : U j (A L f) = A L (U j f) := ext' fun w => by
  rw [U_at, A_at, A_at, U_at, _root_.map_smul]

theorem U_U (j k : Fin N) (f : SV N S) : U j (U k f) = U k (U j f) := ext' fun w => by
  simp only [U_at]
  exact smul_comm _ _ _

theorem A_A (L M : S →L[ℝ] S) (f : SV N S) : A L (A M f) = A (L.comp M) f := ext' fun w => by
  simp only [A_at, ContinuousLinearMap.comp_apply]

theorem A_co (L : S →L[ℝ] S) (s : S) : A L (co s : SV N S) = co (L s) := ext' fun w => by rw [A_at, co_at, co_at]

theorem sum_U_U (f : SV N S) : ∑ j, U j (U j f) = f := ext' fun w => by
  simp only [sum_at, U_at, smul_smul]
  rw [← sum_smul, sum_u_sq (sph_ne w), one_smul]

theorem sum_U_D (f : SV N S) : ∑ j, U j (D j f) = 0 := ext' fun w => by
  simp only [sum_at, U_at, D_at, zero_at]
  exact sum_u_d f.sm (sph_ne w)

theorem D_D (j k : Fin N) (f : SV N S) : D j (D k f) - D k (D j f) = U j (D k f) - U k (D j f) := ext' fun w => by
  simp only [sub_at, U_at]
  have h1 := D_mk j _ (f.sm.d k) w
  have h2 := D_mk k _ (f.sm.d j) w
  have h3 := d_comm f.sm (sph_ne w) j k
  exact (congrArg₂ (· - ·) h1 h2).trans h3

/-! ### 内積 -/

/-- 内積 ∫⟨f, g⟩dσ（定義） -/
noncomputable def ip (f g : SV N S) : ℝ := ∫ w, @inner ℝ _ _ (f.at' w) (g.at' w) ∂sg N

theorem ip_sm (f g : SV N S) : Sm (fun x => @inner ℝ _ _ (ex f.at' x) (ex g.at' x)) := Sm.bil (innerSL ℝ) f.sm g.sm

theorem ip_int (f g : SV N S) : Integrable (fun w => @inner ℝ _ _ (f.at' w) (g.at' w)) (sg N) := by
  have := (ip_sm f g).int
  simpa only [ex_apply] using this

theorem ip_comm (f g : SV N S) : ip f g = ip g f := by
  unfold ip
  simp only [real_inner_comm]

theorem ip_add (f g h : SV N S) : ip (f + g) h = ip f h + ip g h := by
  unfold ip
  rw [← integral_add (ip_int f h) (ip_int g h)]
  simp only [add_at, inner_add_left]

theorem ip_smul (c : ℝ) (f g : SV N S) : ip (c • f) g = c * ip f g := by
  unfold ip
  rw [← integral_mul_left]
  simp only [smul_at, real_inner_smul_left]

theorem ip_nonneg (f : SV N S) : 0 ≤ ip f f := integral_nonneg fun _ => real_inner_self_nonneg

theorem ip_mulF (a : Eu N → ℝ) (ha : Sm a) (f g : SV N S) : ip (mulF a ha f) g = ip f (mulF a ha g) := by
  unfold ip
  simp only [mulF_at, real_inner_smul_left, real_inner_smul_right]

theorem ip_U (j : Fin N) (f g : SV N S) : ip (U j f) g = ip f (U j g) := ip_mulF _ _ f g

theorem ip_A {L M : S →L[ℝ] S} (h : ∀ s t, @inner ℝ _ _ (L s) t = @inner ℝ _ _ s (M t)) (f g : SV N S) :
    ip (A L f) g = ip f (A M g) := by
  unfold ip
  simp only [A_at, h]

/-- 定理（中）：部分積分 ∫⟨D_jf, g⟩ + ∫⟨f, D_jg⟩ = (N − 1)∫u_j⟨f, g⟩ -/
theorem ip_D [Nontrivial (Eu N)] (j : Fin N) (f g : SV N S) :
    ip (D j f) g + ip f (D j g) = ((N : ℝ) - 1) * ip (U j f) g := by
  have h := int_d (ip_sm f g) j
  have e1 : ∫ w, d j (fun x => @inner ℝ _ _ (ex f.at' x) (ex g.at' x)) w ∂sg N = ip (D j f) g + ip f (D j g) := by
    unfold ip
    rw [← integral_add (ip_int _ _) (ip_int _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have := d_bil j (innerSL ℝ) f.sm g.sm (sph_ne w)
    simp only [innerSL_apply, ex_apply] at this
    exact this
  rw [← e1, h]
  congr 1
  unfold ip
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [U_at, real_inner_smul_left, ex_apply]

/-- 回転の生成子 L_kj = U_kD_j − U_jD_k（定義） -/
noncomputable def Rot (k j : Fin N) : SV N S →ₗ[ℝ] SV N S := U k ∘ₗ D j - U j ∘ₗ D k

theorem Rot_apply (k j : Fin N) (f : SV N S) : Rot k j f = U k (D j f) - U j (D k f) := rfl

theorem ip_sub (f g h : SV N S) : ip (f - g) h = ip f h - ip g h := by
  have : f - g = f + (-1 : ℝ) • g := by module
  rw [this, ip_add, ip_smul]
  ring

theorem ip_sub_right (f g h : SV N S) : ip f (g - h) = ip f g - ip f h := by
  rw [ip_comm, ip_sub, ip_comm g, ip_comm h]

/-- 定理（中）：回転の生成子は反対称 -/
theorem ip_Rot [Nontrivial (Eu N)] (k j : Fin N) (f g : SV N S) : ip (Rot k j f) g = -ip f (Rot k j g) := by
  have h1 := ip_D j f (U k g)
  have h2 := ip_D k f (U j g)
  rw [D_U, ip_sub_right] at h1 h2
  have h3 : ip f (U k (D j g) + if k = j then g else 0) = ip f (U k (D j g)) + ip f (if k = j then g else 0) := by
    rw [ip_comm, ip_add, ip_comm, ip_comm (if k = j then g else 0)]
  have h4 : ip f (U j (D k g) + if j = k then g else 0) = ip f (U j (D k g)) + ip f (if k = j then g else 0) := by
    rw [ip_comm, ip_add, ip_comm]
    congr 1
    rw [ip_comm]
    simp only [eq_comm]
  have h5 : ip (U j f) (U k g) = ip (U k f) (U j g) := by rw [ip_U, ip_U, U_U]
  rw [h3] at h1
  rw [h4] at h2
  have h6 : ip f (U j (U k g)) = ip f (U k (U j g)) := by rw [U_U]
  rw [Rot_apply, Rot_apply, ip_sub, ip_sub_right, ip_U, ip_U]
  rw [h5, h6] at h1
  linarith

end SV

end CFT.SphereCalc
