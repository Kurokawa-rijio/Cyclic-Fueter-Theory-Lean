/-
  スカラー曲率が枠の選び方によらないこと（X.10-B）。

  単位ベクトル ω に直交する正規直交系 b について
  * どの ω にも枠があり、枠の全体の空間 `Fr n` はコンパクト（`exists_frame`・`compactSpace_Fr`）
  * 双線形形式のトレース Σ_i β(b_i, b_i) は枠によらない（`trace_frame`）
  * `jet K ω b` から作るスカラー曲率と行列式は枠によらない（`Fdens_frame`）
-/
import CFT.Unification.SphereStereoChart
import CFT.Unification.SphereDivergence

namespace CFT.SphereVar -- 枠の選び方によらないこと（X.10-B、曲率）。監査ずみの組。

open Finset

section frames

variable {n : ℕ}

/-- 補題（軽）：直交補空間の次元 -/
theorem finrank_perp {ω : V (n + 1)} (hω : ‖ω‖ = 1) : Module.finrank ℝ ↥(ℝ ∙ ω)ᗮ = n := by
  haveI : Fact (Module.finrank ℝ (V (n + 1)) = n + 1) := ⟨by simp⟩
  exact finrank_orthogonal_span_singleton (𝕜 := ℝ) (v := ω) (by
    intro h
    rw [h, norm_zero] at hω
    exact zero_ne_one hω)

/-- 定理（中）：枠は直交補空間の正規直交基底である -/
theorem IsFr.exists_basis {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    ∃ B : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ, ∀ i, (B i : V (n + 1)) = b i := by
  let v : Fin n → ↥(ℝ ∙ ω)ᗮ := fun i =>
    ⟨b i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hb.orth i)⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact hb.ortho i j
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_perp hb.unit])).ge
  refine ⟨OrthonormalBasis.mk hv hs, fun i => ?_⟩
  rw [OrthonormalBasis.coe_mk]

/-- 補題（中）：直交補空間の正規直交基底は枠である -/
theorem isFr_of_basis {ω : V (n + 1)} (hω : ‖ω‖ = 1) (B : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ) :
    IsFr ω fun i => (B i : V (n + 1)) where
  unit := hω
  orth i := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).2
  ortho i j := by
    have h := orthonormal_iff_ite.mp B.orthonormal i j
    exact h

/-- 定理（中）：どの単位ベクトルにも枠がある -/
theorem exists_frame {ω : V (n + 1)} (hω : ‖ω‖ = 1) : ∃ b : Fin n → V (n + 1), IsFr ω b := by
  have B := (stdOrthonormalBasis ℝ ↥(ℝ ∙ ω)ᗮ).reindex (finCongr (finrank_perp hω))
  exact ⟨_, isFr_of_basis hω B⟩

/-- 枠の全体の空間（定義） -/
def Fr (n : ℕ) : Type := {p : V (n + 1) × (Fin n → V (n + 1)) // IsFr p.1 p.2}

noncomputable instance (n : ℕ) : TopologicalSpace (Fr n) :=
  inferInstanceAs (TopologicalSpace {p : V (n + 1) × (Fin n → V (n + 1)) // IsFr p.1 p.2})

/-- 補題（中）：枠の全体の空間はコンパクト -/
instance compactSpace_Fr (n : ℕ) : CompactSpace (Fr n) := by
  have hc : IsClosed {p : V (n + 1) × (Fin n → V (n + 1)) | IsFr p.1 p.2} := by
    have h1 : {p : V (n + 1) × (Fin n → V (n + 1)) | IsFr p.1 p.2}
        = {p | ‖p.1‖ = 1} ∩ ((⋂ i, {p | ip p.1 (p.2 i) = 0})
          ∩ ⋂ i, ⋂ j, {p | ip (p.2 i) (p.2 j) = if i = j then 1 else 0}) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.unit, h.orth, h.ortho⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    have c2 : ∀ i, Continuous fun p : V (n + 1) × (Fin n → V (n + 1)) => p.2 i := fun i =>
      (continuous_apply i).comp continuous_snd
    rw [h1]
    refine (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_eq (continuous_fst.inner (c2 i)) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ((c2 i).inner (c2 j)) continuous_const))
  have hb : Bornology.IsBounded {p : V (n + 1) × (Fin n → V (n + 1)) | IsFr p.1 p.2} := by
    refine (Metric.isBounded_closedBall (x := (0 : V (n + 1) × (Fin n → V (n + 1)))) (r := 1)).subset ?_
    intro p hp
    have hp' : IsFr p.1 p.2 := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le hp'.unit.le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    have h2 : ‖p.2 i‖ ^ 2 = 1 := by rw [← ip_self, hp'.ortho, if_pos rfl]
    nlinarith [norm_nonneg (p.2 i)]
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hc hb)

/-- 枠の中心の点（定義） -/
noncomputable def frPi (n : ℕ) (φ : Fr n) : Sph (n + 1) :=
  ⟨φ.1.1, by rw [mem_sphere_zero_iff_norm]; exact φ.2.unit⟩

/-- 補題（軽）：連続 -/
theorem continuous_frPi (n : ℕ) : Continuous (frPi n) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

/-- 補題（軽）：全射 -/
theorem surjective_frPi (n : ℕ) : Function.Surjective (frPi n) := by
  intro ω
  obtain ⟨b, hb⟩ := exists_frame (norm_sph ω)
  exact ⟨⟨(ω, b), hb⟩, rfl⟩

end frames

section linear

variable {N : ℕ}

/-- 線形な関数（定義） -/
def Lin (φ : V N → ℝ) : Prop := (∀ u v, φ (u + v) = φ u + φ v) ∧ ∀ (c : ℝ) (u : V N), φ (c • u) = c * φ u

/-- 補題（軽）：和 -/
theorem Lin.add {φ ψ : V N → ℝ} (h : Lin φ) (k : Lin ψ) : Lin fun u => φ u + ψ u :=
  ⟨fun u v => by beta_reduce; rw [h.1, k.1]; ring, fun c u => by beta_reduce; rw [h.2, k.2]; ring⟩

/-- 補題（軽）：差 -/
theorem Lin.sub {φ ψ : V N → ℝ} (h : Lin φ) (k : Lin ψ) : Lin fun u => φ u - ψ u :=
  ⟨fun u v => by beta_reduce; rw [h.1, k.1]; ring, fun c u => by beta_reduce; rw [h.2, k.2]; ring⟩

/-- 補題（軽）：符号 -/
theorem Lin.neg {φ : V N → ℝ} (h : Lin φ) : Lin fun u => -φ u :=
  ⟨fun u v => by beta_reduce; rw [h.1]; ring, fun c u => by beta_reduce; rw [h.2]; ring⟩

/-- 補題（軽）：右からの定数倍 -/
theorem Lin.mul_const {φ : V N → ℝ} (h : Lin φ) (c : ℝ) : Lin fun u => φ u * c :=
  ⟨fun u v => by beta_reduce; rw [h.1]; ring, fun d u => by beta_reduce; rw [h.2]; ring⟩

/-- 補題（軽）：左からの定数倍 -/
theorem Lin.const_mul {φ : V N → ℝ} (c : ℝ) (h : Lin φ) : Lin fun u => c * φ u :=
  ⟨fun u v => by beta_reduce; rw [h.1]; ring, fun d u => by beta_reduce; rw [h.2]; ring⟩

/-- 補題（軽）：定数で割る -/
theorem Lin.div_const {φ : V N → ℝ} (h : Lin φ) (c : ℝ) : Lin fun u => φ u / c :=
  ⟨fun u v => by beta_reduce; rw [h.1]; ring, fun d u => by beta_reduce; rw [h.2]; ring⟩

/-- 補題（軽）：有限和 -/
theorem Lin.sum {ι : Type*} (s : Finset ι) {φ : ι → V N → ℝ} (h : ∀ i, Lin (φ i)) : Lin fun u => ∑ i ∈ s, φ i u :=
  ⟨fun u v => by beta_reduce; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (h i).1 u v,
    fun c u => by beta_reduce; rw [mul_sum]; exact sum_congr rfl fun i _ => (h i).2 c u⟩

/-- 補題（軽）：連続な線形写像 -/
theorem lin_clm (L : V N →L[ℝ] ℝ) : Lin fun u => L u :=
  ⟨fun u v => map_add L u v, fun c u => by beta_reduce; rw [map_smul, smul_eq_mul]⟩

/-- 補題（軽）：線形な関数と線形写像の合成 -/
theorem Lin.comp {φ : V N → ℝ} (h : Lin φ) {A : V N → V N} (h1 : ∀ u v, A (u + v) = A u + A v)
    (h2 : ∀ (c : ℝ) (u : V N), A (c • u) = c • A u) : Lin fun u => φ (A u) :=
  ⟨fun u v => by beta_reduce; rw [h1, h.1], fun c u => by beta_reduce; rw [h2, h.2]⟩

/-- 補題（軽）：内積は線形 -/
theorem lin_ip_left (v : V N) : Lin fun u => ip u v := ⟨fun a b => ip_add_left a b v, fun c a => ip_smul_left a v c⟩

/-- 補題（軽）：内積は線形 -/
theorem lin_ip_right (v : V N) : Lin fun u => ip v u := ⟨fun a b => ip_add_r v a b, fun c a => ip_smul_r v a c⟩

/-- 補題（中）：線形な関数の値は基底の値の和 -/
theorem Lin.expand {φ : V N → ℝ} (h : Lin φ) (x : V N) : φ x = ∑ i, x i * φ (e i) := by
  have h0 : φ 0 = 0 := by
    have := h.2 0 0
    rwa [zero_smul, zero_mul] at this
  have h1 : ∀ s : Finset (Fin N), φ (∑ i ∈ s, x i • (e i : V N)) = ∑ i ∈ s, x i * φ (e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty, h0]
    | insert ha ih => rw [sum_insert ha, sum_insert ha, h.1, h.2, ih]
  rw [← h1 univ, vec_sum]

/-- 補題（中）：双線形な関数は行列の双線形形式 -/
theorem bil_of_lin {β : V N → V N → ℝ} (h1 : ∀ v, Lin fun u => β u v) (h2 : ∀ u, Lin (β u)) (u v : V N) :
    bil (fun i j => β (e i) (e j)) u v = β u v := by
  rw [bil_apply, (h1 v).expand u]
  refine sum_congr rfl fun i _ => ?_
  rw [(h2 (e i)).expand v, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- 定理（中）：Σ_k β(e_k,e_k) = β(ω,ω) + Σ_i β(b_i,b_i) -/
theorem trace_split {n : ℕ} {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b)
    {β : V (n + 1) → V (n + 1) → ℝ} (h1 : ∀ v, Lin fun u => β u v) (h2 : ∀ u, Lin (β u)) :
    ∑ k, β (e k) (e k) = β ω ω + ∑ i, β (b i) (b i) := by
  obtain ⟨B, hB⟩ := hb.exists_basis
  have h := trace_decomp hb.unit B (bil fun i j => β (e i) (e j))
  simp only [bil_of_lin h1 h2, hB] at h
  exact h

/-- 定理（中）：トレースは枠によらない -/
theorem trace_frame {n : ℕ} {ω : V (n + 1)} {b b' : Fin n → V (n + 1)} (hb : IsFr ω b) (hb' : IsFr ω b')
    {β : V (n + 1) → V (n + 1) → ℝ} (h1 : ∀ v, Lin fun u => β u v) (h2 : ∀ u, Lin (β u)) :
    ∑ i, β (b i) (b i) = ∑ i, β (b' i) (b' i) := by
  have h := trace_split hb h1 h2
  have h' := trace_split hb' h1 h2
  linarith

/-- 補題（中）：枠のベクトルを別の枠で展開する -/
theorem frame_expand {n : ℕ} {ω : V (n + 1)} {b b' : Fin n → V (n + 1)} (hb : IsFr ω b) (hb' : IsFr ω b')
    {φ : V (n + 1) → ℝ} (h : Lin φ) (a : Fin n) : φ (b' a) = ∑ c, ip (b c) (b' a) * φ (b c) := by
  have h1 := trace_split hb (β := fun u v => ip u (b' a) * φ v) (fun v => (lin_ip_left _).mul_const _)
    (fun u => h.const_mul _)
  beta_reduce at h1
  rw [hb'.orth, zero_mul, zero_add] at h1
  rw [← h1, h.expand]
  exact sum_congr rfl fun k _ => by rw [ip_e]

end linear

section invariance

variable {n : ℕ} {ω : V (n + 1)} {b b' : Fin n → V (n + 1)}

/-- 行列 M を枠 b で双線形形式とみたもの（定義） -/
noncomputable def amb (b : Fin n → V (n + 1)) (M : Fin n → Fin n → ℝ) (u v : V (n + 1)) : ℝ :=
  ∑ c, ∑ d, ip u (b c) * M c d * ip v (b d)

/-- 補題（軽）：線形 -/
theorem amb_lin_left (M : Fin n → Fin n → ℝ) (v : V (n + 1)) : Lin fun u => amb b M u v :=
  Lin.sum _ fun c => Lin.sum _ fun d => ((lin_ip_left _).mul_const _).mul_const _

/-- 補題（軽）：線形 -/
theorem amb_lin_right (M : Fin n → Fin n → ℝ) (u : V (n + 1)) : Lin (amb b M u) :=
  Lin.sum _ fun c => Lin.sum _ fun d => (lin_ip_left _).const_mul _

/-- 補題（軽）：枠の上の値は行列の成分 -/
theorem amb_frame (hb : IsFr ω b) (M : Fin n → Fin n → ℝ) (i j : Fin n) : amb b M (b i) (b j) = M i j := by
  unfold amb
  simp only [hb.ortho, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

/-- 定理（重）：双線形形式の行列式と逆行列は枠の取り替えで合う -/
theorem frame_matrix (hb : IsFr ω b) (hb' : IsFr ω b') {κ : V (n + 1) → V (n + 1) → ℝ}
    (h1 : ∀ v, Lin fun u => κ u v) (h2 : ∀ u, Lin (κ u)) :
    mDet (fun i j => κ (b' i) (b' j)) = mDet (fun i j => κ (b i) (b j)) ∧
    ∀ i j, mInv (fun i j => κ (b' i) (b' j)) i j = amb b (mInv fun i j => κ (b i) (b j)) (b' i) (b' j) := by
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c => ip (b' a) (b c)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => κ (b i) (b j)
  have hR : R * R.transpose = 1 := by
    ext a d
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := frame_expand hb hb' (lin_ip_left (b' d)) a
    beta_reduce at h
    rw [hb'.ortho] at h
    rw [h]
    refine sum_congr rfl fun c _ => ?_
    show ip (b' a) (b c) * ip (b' d) (b c) = _
    rw [ip_comm (b' a) (b c), ip_comm (b' d) (b c)]
  have hR' : R.transpose * R = 1 := Matrix.mul_eq_one_comm.mp hR
  have hM : (Matrix.of fun i j => κ (b' i) (b' j)) = R * M * R.transpose := by
    ext a d
    rw [Matrix.mul_apply]
    show κ (b' a) (b' d) = _
    rw [frame_expand hb hb' (h2 (b' a)) d]
    refine sum_congr rfl fun c _ => ?_
    rw [frame_expand hb hb' (h1 (b c)) a, Matrix.mul_apply, sum_mul, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    show ip (b c) (b' d) * (ip (b f) (b' a) * κ (b f) (b c)) = ip (b' a) (b f) * κ (b f) (b c) * ip (b' d) (b c)
    rw [ip_comm (b c) (b' d), ip_comm (b f) (b' a)]
    ring
  have hdet : R.det * R.det = 1 := by
    have h := congrArg Matrix.det hR
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  constructor
  · unfold mDet
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    show R.det * M.det * R.det = M.det
    linear_combination M.det * hdet
  · intro i j
    have hi : (Matrix.of fun i j => κ (b' i) (b' j))⁻¹ = R * M⁻¹ * R.transpose := by
      rw [hM, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hR, Matrix.inv_eq_left_inv hR',
        Matrix.mul_assoc]
    unfold mInv
    rw [hi, Matrix.mul_apply]
    unfold amb
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    rfl

/-- 微分の値が 1 つの多重線形な関数から来ること（定義、枠の取り替えに使う） -/
structure MLin (δ1 : V (n + 1) → V (n + 1) → V (n + 1) → ℝ)
    (δ2 : V (n + 1) → V (n + 1) → V (n + 1) → V (n + 1) → ℝ) : Prop where
  a1 : ∀ u v, Lin fun w => δ1 w u v
  a2 : ∀ w v, Lin fun u => δ1 w u v
  a3 : ∀ w u, Lin fun v => δ1 w u v
  b1 : ∀ w u v, Lin fun x => δ2 x w u v
  b2 : ∀ x u v, Lin fun w => δ2 x w u v
  b3 : ∀ x w v, Lin fun u => δ2 x w u v
  b4 : ∀ x w u, Lin fun v => δ2 x w u v

/-- 定理（重）：多重線形な微分の値から作るスカラー曲率は枠によらない -/
theorem jScal_frame (hb : IsFr ω b) (hb' : IsFr ω b') {ι : V (n + 1) → V (n + 1) → ℝ}
    (i1 : ∀ v, Lin fun u => ι u v) (i2 : ∀ u, Lin (ι u)) {δ1 : V (n + 1) → V (n + 1) → V (n + 1) → ℝ}
    {δ2 : V (n + 1) → V (n + 1) → V (n + 1) → V (n + 1) → ℝ} (h : MLin δ1 δ2) :
    jScal (fun i j => ι (b' i) (b' j)) (fun c i j => δ1 (b' c) (b' i) (b' j))
        (fun x c i j => δ2 (b' x) (b' c) (b' i) (b' j))
      = jScal (fun i j => ι (b i) (b j)) (fun c i j => δ1 (b c) (b i) (b j))
        (fun x c i j => δ2 (b x) (b c) (b i) (b j)) := by
  -- 枠によらない関数で書く
  let C1 : V (n + 1) → V (n + 1) → V (n + 1) → ℝ := fun a u v => (δ1 u a v + δ1 v a u - δ1 a u v) / 2
  let C1' : V (n + 1) → V (n + 1) → V (n + 1) → V (n + 1) → ℝ := fun x a u v =>
    (δ2 x u a v + δ2 x v a u - δ2 x a u v) / 2
  have C1a : ∀ u v, Lin fun a => C1 a u v := fun u v =>
    (((h.a2 u v).add (h.a2 v u)).sub (h.a1 u v)).div_const 2
  have C1b : ∀ a v, Lin fun u => C1 a u v := fun a v => (((h.a1 a v).add (h.a3 v a)).sub (h.a2 a v)).div_const 2
  have C1c : ∀ a u, Lin fun v => C1 a u v := fun a u => (((h.a3 u a).add (h.a1 a u)).sub (h.a3 a u)).div_const 2
  have C1'x : ∀ a u v, Lin fun x => C1' x a u v := fun a u v =>
    (((h.b1 u a v).add (h.b1 v a u)).sub (h.b1 a u v)).div_const 2
  have C1'a : ∀ x u v, Lin fun a => C1' x a u v := fun x u v =>
    (((h.b3 x u v).add (h.b3 x v u)).sub (h.b2 x u v)).div_const 2
  have C1'b : ∀ x a v, Lin fun u => C1' x a u v := fun x a v =>
    (((h.b2 x a v).add (h.b4 x v a)).sub (h.b3 x a v)).div_const 2
  have C1'c : ∀ x a u, Lin fun v => C1' x a u v := fun x a u =>
    (((h.b4 x u a).add (h.b2 x a u)).sub (h.b4 x a u)).div_const 2
  let G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ := fun a u v => ∑ d, ι a (b d) * C1 (b d) u v
  have Ga : ∀ u v, Lin fun a => G a u v := fun u v => Lin.sum _ fun d => (i1 _).mul_const _
  have Gb : ∀ a v, Lin fun u => G a u v := fun a v => Lin.sum _ fun d => (C1b _ v).const_mul _
  have Gc : ∀ a u, Lin fun v => G a u v := fun a u => Lin.sum _ fun d => (C1c _ u).const_mul _
  have G' : ∀ a u v, G a u v = ∑ d, ι a (b' d) * C1 (b' d) u v := fun a u v =>
    trace_frame hb hb' (β := fun p q => ι a p * C1 q u v) (fun q => (i2 a).mul_const _) fun p => (C1a u v).const_mul _
  let dI : V (n + 1) → V (n + 1) → V (n + 1) → ℝ := fun c u v => -∑ p, ∑ q, ι u (b p) * δ1 c (b p) (b q) * ι (b q) v
  have dIc : ∀ u v, Lin fun c => dI c u v := fun u v =>
    (Lin.sum _ fun p => Lin.sum _ fun q => ((h.a1 _ _).const_mul _).mul_const _).neg
  have dIu : ∀ c v, Lin fun u => dI c u v := fun c v =>
    (Lin.sum _ fun p => Lin.sum _ fun q => ((i1 _).mul_const _).mul_const _).neg
  have dIv : ∀ c u, Lin fun v => dI c u v := fun c u =>
    (Lin.sum _ fun p => Lin.sum _ fun q => (i2 _).const_mul _).neg
  have dI' : ∀ c u v, dI c u v = -∑ p, ∑ q, ι u (b' p) * δ1 c (b' p) (b' q) * ι (b' q) v := by
    intro c u v
    show -_ = -_
    congr 1
    rw [trace_frame hb hb' (β := fun p r => ∑ q, ι u p * δ1 c r (b q) * ι (b q) v)
      (fun r => Lin.sum _ fun q => ((i2 u).mul_const _).mul_const _)
      (fun p => Lin.sum _ fun q => ((h.a2 c (b q)).const_mul _).mul_const _)]
    refine sum_congr rfl fun p _ => ?_
    exact trace_frame hb hb' (β := fun q r => ι u (b' p) * δ1 c (b' p) q * ι r v)
      (fun r => ((h.a3 c (b' p)).const_mul _).mul_const _) (fun q => (i1 v).const_mul _)
  let dG : V (n + 1) → V (n + 1) → V (n + 1) → V (n + 1) → ℝ := fun c a u v =>
    ∑ f, (dI c a (b f) * C1 (b f) u v + ι a (b f) * C1' c (b f) u v)
  have dGc : ∀ a u v, Lin fun c => dG c a u v := fun a u v =>
    Lin.sum _ fun f => ((dIc _ _).mul_const _).add ((C1'x _ _ _).const_mul _)
  have dGa : ∀ c u v, Lin fun a => dG c a u v := fun c u v =>
    Lin.sum _ fun f => ((dIu _ _).mul_const _).add ((i1 _).mul_const _)
  have dGu : ∀ c a v, Lin fun u => dG c a u v := fun c a v =>
    Lin.sum _ fun f => ((C1b _ _).const_mul _).add ((C1'b _ _ _).const_mul _)
  have dGv : ∀ c a u, Lin fun v => dG c a u v := fun c a u =>
    Lin.sum _ fun f => ((C1c _ _).const_mul _).add ((C1'c _ _ _).const_mul _)
  have dG' : ∀ c a u v, dG c a u v = ∑ f, (dI c a (b' f) * C1 (b' f) u v + ι a (b' f) * C1' c (b' f) u v) :=
    fun c a u v => trace_frame hb hb' (β := fun p q => dI c a p * C1 q u v + ι a p * C1' c q u v)
      (fun q => ((dIv _ _).mul_const _).add ((i2 _).mul_const _))
      (fun p => ((C1a _ _).const_mul _).add ((C1'a _ _ _).const_mul _))
  let Rc : V (n + 1) → V (n + 1) → ℝ := fun u v =>
    ∑ a, (dG (b a) (b a) u v - dG v (b a) u (b a)
      + ∑ f, (G (b a) (b a) (b f) * G (b f) u v - G (b a) v (b f) * G (b f) u (b a)))
  have Rcu : ∀ v, Lin fun u => Rc u v := fun v => Lin.sum _ fun a =>
    ((dGu _ _ _).sub (dGu _ _ _)).add (Lin.sum _ fun f => ((Gb _ _).const_mul _).sub ((Gb _ _).const_mul _))
  have Rcv : ∀ u, Lin (Rc u) := fun u => Lin.sum _ fun a =>
    ((dGv _ _ _).sub (dGc _ _ _)).add (Lin.sum _ fun f => ((Gc _ _).const_mul _).sub ((Gb _ _).mul_const _))
  have Rc' : ∀ u v, Rc u v = ∑ a, (dG (b' a) (b' a) u v - dG v (b' a) u (b' a)
      + ∑ f, (G (b' a) (b' a) (b' f) * G (b' f) u v - G (b' a) v (b' f) * G (b' f) u (b' a))) := by
    intro u v
    show ∑ a, (dG (b a) (b a) u v - dG v (b a) u (b a)
      + ∑ f, (G (b a) (b a) (b f) * G (b f) u v - G (b a) v (b f) * G (b f) u (b a))) = _
    have t1 := trace_frame hb hb' (β := fun p q => dG p q u v) (fun q => dGc _ _ _) (fun p => dGa _ _ _)
    have t2 := trace_frame hb hb' (β := fun p q => dG v p u q) (fun q => dGa _ _ _) (fun p => dGv _ _ _)
    have t3 := trace_frame hb hb' (β := fun p q => ∑ f, G p q (b f) * G (b f) u v)
      (fun q => Lin.sum _ fun f => (Ga _ _).mul_const _) (fun p => Lin.sum _ fun f => (Gb _ _).mul_const _)
    have t3' : ∀ a, ∑ f, G (b' a) (b' a) (b f) * G (b f) u v = ∑ f, G (b' a) (b' a) (b' f) * G (b' f) u v := fun a =>
      trace_frame hb hb' (β := fun p q => G (b' a) (b' a) p * G q u v) (fun q => (Gc _ _).mul_const _)
        (fun p => (Ga _ _).const_mul _)
    have t4 := trace_frame hb hb' (β := fun p q => ∑ f, G p v (b f) * G (b f) u q)
      (fun q => Lin.sum _ fun f => (Ga _ _).mul_const _) (fun p => Lin.sum _ fun f => (Gc _ _).const_mul _)
    have t4' : ∀ a, ∑ f, G (b' a) v (b f) * G (b f) u (b' a) = ∑ f, G (b' a) v (b' f) * G (b' f) u (b' a) := fun a =>
      trace_frame hb hb' (β := fun p q => G (b' a) v p * G q u (b' a)) (fun q => (Gc _ _).mul_const _)
        (fun p => (Ga _ _).const_mul _)
    beta_reduce at t1 t2 t3 t4
    rw [sum_congr rfl fun a _ => t3' a] at t3
    rw [sum_congr rfl fun a _ => t4' a] at t4
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [t1, t2, t3, t4]
  -- 両辺をこの関数で書く
  have lhs : jScal (fun i j => ι (b' i) (b' j)) (fun c i j => δ1 (b' c) (b' i) (b' j))
      (fun x c i j => δ2 (b' x) (b' c) (b' i) (b' j)) = ∑ i, ∑ j, ι (b' i) (b' j) * Rc (b' i) (b' j) := by
    have g1 : ∀ a c d, jG (fun i j => ι (b' i) (b' j)) (fun c i j => δ1 (b' c) (b' i) (b' j)) a c d
        = G (b' a) (b' c) (b' d) := fun a c d => (G' _ _ _).symm
    have g2 : ∀ x a c d, jdG (fun i j => ι (b' i) (b' j)) (fun c i j => δ1 (b' c) (b' i) (b' j))
        (fun x c i j => δ2 (b' x) (b' c) (b' i) (b' j)) x a c d = dG (b' x) (b' a) (b' c) (b' d) := by
      intro x a c d
      rw [dG']
      unfold jdG
      refine sum_congr rfl fun f _ => ?_
      rw [dI']
      rfl
    unfold jScal
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    rw [Rc']
    unfold jRic
    simp only [g1, g2]
  have rhs : jScal (fun i j => ι (b i) (b j)) (fun c i j => δ1 (b c) (b i) (b j))
      (fun x c i j => δ2 (b x) (b c) (b i) (b j)) = ∑ i, ∑ j, ι (b i) (b j) * Rc (b i) (b j) := rfl
  rw [lhs, rhs]
  rw [← trace_frame hb hb' (β := fun p q => ∑ j, ι p (b' j) * Rc q (b' j))
    (fun q => Lin.sum _ fun j => (i1 _).mul_const _) (fun p => Lin.sum _ fun j => (Rcu _).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  exact (trace_frame hb hb' (β := fun p q => ι (b i) p * Rc (b i) q) (fun q => (i2 _).mul_const _)
    (fun p => (Rcv _).const_mul _)).symm

/-- 補題（軽）：q2 は線形 -/
theorem q2_add_left (ω u u' v : V (n + 1)) : q2 ω (u + u') v = q2 ω u v + q2 ω u' v := by
  unfold q2
  rw [ip_add_left]
  module

/-- 補題（軽）：q2 は線形 -/
theorem q2_smul_left (ω u v : V (n + 1)) (c : ℝ) : q2 ω (c • u) v = c • q2 ω u v := by
  unfold q2
  rw [ip_smul_left]
  module

/-- 補題（軽）：q2 は対称 -/
theorem q2_comm (ω u v : V (n + 1)) : q2 ω u v = q2 ω v u := by
  unfold q2
  rw [ip_comm]

/-- 補題（軽）：q2 は線形 -/
theorem q2_add_right (ω u v v' : V (n + 1)) : q2 ω u (v + v') = q2 ω u v + q2 ω u v' := by
  rw [q2_comm, q2_add_left, q2_comm ω v, q2_comm ω v']

/-- 補題（軽）：q2 は線形 -/
theorem q2_smul_right (ω u v : V (n + 1)) (c : ℝ) : q2 ω u (c • v) = c • q2 ω u v := by
  rw [q2_comm, q2_smul_left, q2_comm]

/-- 補題（軽）：q3 は線形 -/
theorem q3_add1 (u u' v w : V (n + 1)) : q3 (u + u') v w = q3 u v w + q3 u' v w := by
  unfold q3
  rw [ip_add_left, ip_add_left]
  module

/-- 補題（軽）：q3 は線形 -/
theorem q3_smul1 (u v w : V (n + 1)) (c : ℝ) : q3 (c • u) v w = c • q3 u v w := by
  unfold q3
  rw [ip_smul_left, ip_smul_left]
  module

/-- 補題（軽）：q3 は対称 -/
theorem q3_swap12 (u v w : V (n + 1)) : q3 u v w = q3 v u w := by
  unfold q3
  rw [ip_comm u v]
  module

/-- 補題（軽）：q3 は対称 -/
theorem q3_swap13 (u v w : V (n + 1)) : q3 u v w = q3 w v u := by
  unfold q3
  rw [ip_comm u w, ip_comm v w, ip_comm u v]
  module

/-- 補題（中）：`tau1`・`tau2` は多重線形 -/
theorem mlin_tau (K : V (n + 1) → BF (n + 1)) (ω : V (n + 1)) : MLin (tau1 K ω) (tau2 K ω) := by
  constructor
  · intro u v
    constructor
    · intro a b
      simp only [tau1, q2_add_left, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau1, q2_smul_left, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro w v
    constructor
    · intro a b
      simp only [tau1, q2_add_right, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau1, q2_smul_right, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro w u
    constructor
    · intro a b
      simp only [tau1, q2_add_right, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau1, q2_smul_right, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro w u v
    constructor
    · intro a b
      simp only [tau2, q2_add_left, q3_add1, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau2, q2_smul_left, q3_smul1, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro x u v
    have h1 : ∀ a b z : V (n + 1), q3 x (a + b) z = q3 x a z + q3 x b z := fun a b z => by
      rw [q3_swap12, q3_add1, q3_swap12 a, q3_swap12 b]
    have h2 : ∀ (c : ℝ) (a z : V (n + 1)), q3 x (c • a) z = c • q3 x a z := fun c a z => by
      rw [q3_swap12, q3_smul1, q3_swap12 a]
    constructor
    · intro a b
      simp only [tau2, q2_add_left, q2_add_right, h1, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau2, q2_smul_left, q2_smul_right, h2, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro x w v
    have h1 : ∀ a b : V (n + 1), q3 x w (a + b) = q3 x w a + q3 x w b := fun a b => by
      rw [q3_swap13, q3_add1, q3_swap13 a, q3_swap13 b]
    have h2 : ∀ (c : ℝ) (a : V (n + 1)), q3 x w (c • a) = c • q3 x w a := fun c a => by
      rw [q3_swap13, q3_smul1, q3_swap13 a]
    constructor
    · intro a b
      simp only [tau2, q2_add_right, h1, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau2, q2_smul_right, h2, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  · intro x w u
    have h1 : ∀ a b : V (n + 1), q3 x w (a + b) = q3 x w a + q3 x w b := fun a b => by
      rw [q3_swap13, q3_add1, q3_swap13 a, q3_swap13 b]
    have h2 : ∀ (c : ℝ) (a : V (n + 1)), q3 x w (c • a) = c • q3 x w a := fun c a => by
      rw [q3_swap13, q3_smul1, q3_swap13 a]
    constructor
    · intro a b
      simp only [tau2, q2_add_right, h1, map_add, ContinuousLinearMap.add_apply]
      ring
    · intro c a
      simp only [tau2, q2_smul_right, h2, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring

/-- 定理（重）：`jet K ω b` の行列式とスカラー曲率は枠 b によらない -/
theorem jet_frame (hb : IsFr ω b) (hb' : IsFr ω b') (K : V (n + 1) → BF (n + 1)) :
    mDet (jet K ω b').1 = mDet (jet K ω b).1 ∧
    jScal (mInv (jet K ω b').1) (jet K ω b').2.1 (jet K ω b').2.2
      = jScal (mInv (jet K ω b).1) (jet K ω b).2.1 (jet K ω b).2.2 := by
  have k1 : ∀ v, Lin fun u => K ω u v := fun v => lin_clm ((K ω).flip v)
  have k2 : ∀ u, Lin fun v => K ω u v := fun u => lin_clm (K ω u)
  obtain ⟨h1, h2⟩ := frame_matrix hb hb' (κ := fun u v => K ω u v) k1 k2
  refine ⟨h1, ?_⟩
  have h3 := jScal_frame hb hb' (ι := amb b (mInv fun i j => K ω (b i) (b j))) (amb_lin_left _) (amb_lin_right _)
    (mlin_tau K ω)
  have h4 : (fun i j => amb b (mInv fun i j => K ω (b i) (b j)) (b' i) (b' j)) = mInv (jet K ω b').1 :=
    funext fun i => funext fun j => (h2 i j).symm
  have h5 : (fun i j => amb b (mInv fun i j => K ω (b i) (b j)) (b i) (b j)) = mInv (jet K ω b).1 :=
    funext fun i => funext fun j => amb_frame hb _ i j
  rw [h4, h5] at h3
  exact h3

/-- 定理（中）：(R − c)√det g は枠によらない -/
theorem Fdens_frame (hb : IsFr ω b) (hb' : IsFr ω b') (K : V (n + 1) → BF (n + 1)) (c : ℝ) :
    Fdens c (jet K ω b') = Fdens c (jet K ω b) := by
  obtain ⟨h1, h2⟩ := jet_frame hb hb' K
  unfold Fdens
  rw [h1, h2]

end invariance

end CFT.SphereVar
