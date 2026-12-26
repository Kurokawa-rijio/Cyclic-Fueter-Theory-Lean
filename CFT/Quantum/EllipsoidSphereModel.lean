/-
  楕円体の Dirac 作用素を、単位球面の上の作用素として書く（VII.4 の道具）。

  楕円体 Σ m_j²y_j² = 1 を y_j = x_j/m_j（x ∈ S^{N−1}）で球面と同一視する。
    a = Σ m_j²u_j²、w = √a（面積の密度。Σ log m_j = 0 のとき面積要素は w dσ）、h = Σm_j² − (Σm_j⁴u_j²)/a = w × 平均曲率
  定理（因数分解、`dirac_link`）：−w·γ(ν)D = ½h − ½Σ_{kj} m_km_jG_kG_jL_kj
  一般の超曲面の式 D = Σσ_ij n_i∂_j + ½div n（Trautman, hep-th/9810018, §7.1 式 (35)）の、楕円体での具体形。
  楕円体の Dirac 作用素が、回転の生成子 L_kj と定数の係数 m_km_jG_kG_j だけで書ける。対称性はここから直ちに出る。
-/
import CFT.Foundations.SphereRelative
import CFT.Quantum.EllipsoidMasslessModes

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m : Fin N → ℝ}

/-! ### 滑らかさの補題 -/

theorem Sm.inv {F : Eu N → ℝ} (h : Sm F) (h0 : ∀ x, x ≠ 0 → F x ≠ 0) : Sm (fun x => (F x)⁻¹) :=
  ⟨fun x hx n => (h.smooth x hx n).inv (h0 x hx), fun r hr x => by rw [h.homog r hr]⟩

theorem Sm.sqrt {F : Eu N → ℝ} (h : Sm F) (h0 : ∀ x, x ≠ 0 → F x ≠ 0) : Sm (fun x => √(F x)) :=
  ⟨fun x hx n => (h.smooth x hx n).sqrt (h0 x hx), fun r hr x => by rw [h.homog r hr]⟩

theorem u_sp (j : Fin N) (w : sphere (0 : Eu N) 1) : u j w = (w : Eu N) j := by
  unfold u
  rw [sph_norm, inv_one, one_mul]

/-! ### 係数 -/

/-- a = Σ m_j²u_j²（定義） -/
noncomputable def aF (m : Fin N → ℝ) (x : Eu N) : ℝ := ∑ j, m j ^ 2 * (u j x * u j x)

/-- Σ m_j⁴u_j²（定義） -/
noncomputable def cF (m : Fin N → ℝ) (x : Eu N) : ℝ := ∑ j, m j ^ 4 * (u j x * u j x)

theorem aF_sm (m : Fin N → ℝ) : Sm (aF m) := Sm.sum _ fun j _ => (Sm.const _).mul ((Sm.u j).mul (Sm.u j))
theorem cF_sm (m : Fin N → ℝ) : Sm (cF m) := Sm.sum _ fun j _ => (Sm.const _).mul ((Sm.u j).mul (Sm.u j))

theorem aF_nonneg (m : Fin N → ℝ) (x : Eu N) : 0 ≤ aF m x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

theorem aF_pos (hm : ∀ j, 0 < m j) {x : Eu N} (hx : x ≠ 0) : 0 < aF m x := by
  refine (aF_nonneg m x).lt_of_ne fun h => ?_
  have h1 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (sq_nonneg (m j)) (mul_self_nonneg (u j x))).mp h.symm
  have h2 : ∑ j, u j x * u j x = 0 := sum_eq_zero fun j hj =>
    (mul_eq_zero.mp (h1 j hj)).resolve_left (pow_ne_zero 2 (hm j).ne')
  rw [sum_u_sq hx] at h2
  exact one_ne_zero h2

/-- 面積の密度 w = √a（定義） -/
noncomputable def wF (m : Fin N → ℝ) (x : Eu N) : ℝ := √(aF m x)

theorem wF_sm (hm : ∀ j, 0 < m j) : Sm (wF m) := Sm.sqrt (aF_sm m) fun _ hx => (aF_pos hm hx).ne'

theorem wF_pos (hm : ∀ j, 0 < m j) {x : Eu N} (hx : x ≠ 0) : 0 < wF m x := Real.sqrt_pos.mpr (aF_pos hm hx)

theorem wF_sq (m : Fin N → ℝ) (x : Eu N) : wF m x ^ 2 = aF m x := Real.sq_sqrt (aF_nonneg m x)

/-- h = Σm_j² − (Σm_j⁴u_j²)/a（定義） -/
noncomputable def hF (m : Fin N → ℝ) (x : Eu N) : ℝ := ∑ j, m j ^ 2 + -(cF m x * (aF m x)⁻¹)

theorem hF_sm (hm : ∀ j, 0 < m j) : Sm (hF m) := by
  refine (Sm.const _).add ⟨fun x hx n => (((cF_sm m).mul (Sm.inv (aF_sm m) fun _ hx => (aF_pos hm hx).ne')).smooth x hx n).neg, fun r hr x => ?_⟩
  rw [(cF_sm m).homog r hr, (aF_sm m).homog r hr]

/-- 楕円体の Dirac 作用素（−wγ(ν)D）の球面での形（定義） -/
noncomputable def KE (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) [Nontrivial (Eu N)] : SV N S →ₗ[ℝ] SV N S :=
  KW γ (hF m) (hF_sm hm) fun k j => m k * m j / 2

/-! ### 一点での計算 -/

/-- 補題（中）：Σ_kj (m_km_j/2)G_kG_jL_kj を一点で書く。v_j = m_ju_j、z_j = m_jD_jf -/
theorem rs_at [Nontrivial (Eu N)] (hγ : IsCliff γ) (m : Fin N → ℝ) (f : SV N S) (w : sphere (0 : Eu N) 1) :
    (rs γ (fun k j => m k * m j / 2) f).at' w
      = -(∑ k, ∑ j, (m k * u k w) • γ (eb k) (γ (eb j) (m j • (D j f).at' w))) + ∑ k, (m k * u k w) • (m k • (D k f).at' w) := by
  set z : Fin N → S := fun j => m j • (D j f).at' w
  set v : Fin N → ℝ := fun k => m k * u k w
  have e1 : (rs γ (fun k j => m k * m j / 2) f).at' w
      = -((1 / 2 : ℝ) • (∑ k, ∑ j, v k • γ (eb k) (γ (eb j) (z j)) - ∑ k, ∑ j, v j • γ (eb k) (γ (eb j) (z k)))) := by
    rw [rs_apply, neg_at, sum_at, ← sum_sub_distrib, smul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_at, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold G
    rw [smul_at, A_at, A_at, Rot_apply, sub_at, U_at, U_at]
    simp only [z, v, map_sub, _root_.map_smul, smul_sub, smul_smul]
    congr 1 <;> · congr 1; ring
  have e2 : ∑ k, ∑ j, v j • γ (eb k) (γ (eb j) (z k)) = (2 : ℝ) • ∑ k, v k • z k - ∑ k, ∑ j, v k • γ (eb k) (γ (eb j) (z j)) := by
    have e3 : ∀ k j : Fin N, v j • γ (eb k) (γ (eb j) (z k)) = (if k = j then (2 : ℝ) • v k • z k else 0) - v j • γ (eb j) (γ (eb k) (z k)) :=
      fun k j => by
        have h := hγ.rel (eb k) (eb j) (z k)
        rw [inner_eb_eb] at h
        rw [eq_sub_of_add_eq h, smul_sub]
        split_ifs with hk
        · rw [hk]; module
        · simp
    simp only [e3, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [← smul_sum, sum_comm]
  rw [e1, e2]
  module

theorem frame_zero_std : IsTFrame (0 : Eu N) (stdOrthonormalBasis ℝ (Eu N)) :=
  ⟨fun _ => inner_zero_left _, fun v => by
    rw [inner_zero_left, zero_smul, sub_zero]
    exact (stdOrthonormalBasis ℝ (Eu N)).sum_repr' v⟩

theorem frame_zero_eb : IsTFrame (0 : Eu N) (eb : Fin N → Eu N) :=
  ⟨fun _ => inner_zero_left _, fun v => by
    rw [inner_zero_left, zero_smul, sub_zero]
    conv_rhs => rw [eq_sum_eb v]
    exact sum_congr rfl fun j _ => by rw [real_inner_comm, inner_eb]⟩

/-- 楕円体の上の点 y_j = x_j/m_j（定義） -/
noncomputable def yp (m : Fin N → ℝ) (w : Eu N) : Eu N := diagA (fun j => (m j)⁻¹) w

theorem yp_apply (m : Fin N → ℝ) (w : Eu N) (j : Fin N) : yp m w j = (m j)⁻¹ * w j := rfl

theorem yp_inv (hm : ∀ j, 0 < m j) (w : Eu N) : diagA m (yp m w) = w := by
  ext j
  rw [diagA_apply, yp_apply, mul_inv_cancel_left₀ (hm j).ne']

/-- (Ay)_j = m_jx_j -/
theorem A_yp (hm : ∀ j, 0 < m j) (w : Eu N) (j : Fin N) : diagA (fun j => m j ^ 2) (yp m w) j = m j * w j := by
  rw [diagA_apply, yp_apply]
  have := (hm j).ne'
  field_simp
  ring

theorem yp_mem (hm : ∀ j, 0 < m j) (w : sphere (0 : Eu N) 1) : yp m w ∈ ell (diagA fun j => m j ^ 2) := by
  show ⟪diagA (fun j => m j ^ 2) (yp m w), yp m w⟫ = 1
  rw [diag_quad]
  refine Eq.trans ?_ (sum_u_sq (sph_ne w))
  refine sum_congr rfl fun j _ => ?_
  rw [yp_apply, u_sp]
  have := (hm j).ne'
  field_simp
  ring

theorem norm_A_yp (hm : ∀ j, 0 < m j) (w : sphere (0 : Eu N) 1) : ‖diagA (fun j => m j ^ 2) (yp m w)‖ = wF m w := by
  have h : ‖diagA (fun j => m j ^ 2) (yp m w)‖ ^ 2 = wF m w ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord, wF_sq]
    refine sum_congr rfl fun j _ => ?_
    rw [A_yp hm, u_sp]
    ring
  exact (sq_eq_sq (norm_nonneg _) (Real.sqrt_nonneg _)).mp h

theorem A_yp_ne (hm : ∀ j, 0 < m j) (w : sphere (0 : Eu N) 1) : diagA (fun j => m j ^ 2) (yp m w) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_A_yp hm]; exact (wF_pos hm (sph_ne w)).ne')

/-- 補題（中）：平均曲率 H = h/w -/
theorem mc_eq (hm : ∀ j, 0 < m j) (w : sphere (0 : Eu N) 1) : mc (diagA fun j => m j ^ 2) (yp m w) = (wF m w)⁻¹ * hF m w := by
  set A : Eu N →L[ℝ] Eu N := diagA fun j => m j ^ 2
  have h := A_yp_ne hm w
  have hw := wF_pos hm (sph_ne w)
  have hsym : ∀ v v' : Eu N, ⟪A v, v'⟫ = ⟪v, A v'⟫ := fun v v' => by
    rw [inner_coord, inner_coord]
    exact sum_congr rfl fun j _ => by simp only [A, diagA_apply]; ring
  let b := stdOrthonormalBasis ℝ (Eu N)
  set n := nu A (yp m w)
  have e1 : ∀ i, ⟪sh A (yp m w) (tf A (yp m w) i), tf A (yp m w) i⟫
      = (wF m w)⁻¹ * (⟪A (b i), b i⟫ - 2 * (⟪A n, b i⟫ * ⟪b i, n⟫) + ⟪n, b i⟫ * ⟪b i, n⟫ * ⟪A n, n⟫) := fun i => by
    rw [sh_quad h (nu_tf h i), norm_A_yp hm]
    congr 1
    show ⟪A (pr A (yp m w) (b i)), pr A (yp m w) (b i)⟫ = _
    rw [pr_apply, map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hsym (b i) n, real_inner_comm (b i) n, real_inner_comm (A n) (b i)]
    ring
  have tr : ∑ i, ⟪A (b i), b i⟫ = ∑ j, m j ^ 2 := by
    have k := frame_trace (F := ℝ) frame_zero_std frame_zero_eb (fun v => innerSL ℝ (A v)) (fun v' => (innerSL ℝ (A v')))
      (fun v v' => by simp only [innerSL_apply]; rw [hsym, real_inner_comm])
    have k1 : ∑ i, ⟪A (b i), b i⟫ = ∑ j, ⟪A (eb j), (eb j : Eu N)⟫ := by
      first
        | exact k
        | exact k.symm
    rw [k1]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_eb]
    simp only [A, diagA_apply, coord_eb, if_true, mul_one]
  have hnn : ⟪n, n⟫ = 1 := nu_self h
  have q : ⟪A n, n⟫ = cF m w * (aF m w)⁻¹ := by
    have e : ∀ j, n j = (wF m w)⁻¹ * (m j * u j w) := fun j => by
      show (‖A (yp m w)‖⁻¹ • A (yp m w)) j = _
      rw [PiLp.smul_apply, norm_A_yp hm, smul_eq_mul, A_yp hm, u_sp]
    rw [diag_quad, ← wF_sq]
    unfold cF
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [e]
    ring
  unfold mc
  rw [sum_congr rfl fun i _ => e1 i, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, b.sum_inner_mul_inner,
    b.sum_inner_mul_inner, tr, hnn, q]
  unfold hF
  ring

/-- 球面の上の関数 f に対応する、楕円体の近くのスピノル ψ(y) = f(My) -/
noncomputable def lift (m : Fin N → ℝ) (f : SV N S) (y : Eu N) : S := ex f.at' (diagA m y)

theorem lift_hasFDerivAt (hm : ∀ j, 0 < m j) (f : SV N S) (w : sphere (0 : Eu N) 1) :
    HasFDerivAt (lift m f) ((fderiv ℝ (ex f.at') w).comp (diagA m)) (yp m w) := by
  have h : HasFDerivAt (ex f.at') (fderiv ℝ (ex f.at') (w : Eu N)) (diagA m (yp m w)) := by
    rw [yp_inv hm]
    exact (f.sm.diff (sph_ne w)).hasFDerivAt
  exact h.comp (yp m w) (diagA m).hasFDerivAt

theorem lift_fderiv (hm : ∀ j, 0 < m j) (f : SV N S) (w : sphere (0 : Eu N) 1) (j : Fin N) :
    fderiv ℝ (lift m f) (yp m w) (eb j) = m j • (D j f).at' w := by
  rw [(lift_hasFDerivAt hm f w).fderiv, ContinuousLinearMap.comp_apply]
  have e : diagA m (eb j : Eu N) = m j • eb j := by
    ext k
    rw [diagA_apply, PiLp.smul_apply, coord_eb, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  rw [e, _root_.map_smul, D_at]
  unfold d
  rw [sph_norm, one_smul]

theorem lift_yp (hm : ∀ j, 0 < m j) (f : SV N S) (w : sphere (0 : Eu N) 1) : lift m f (yp m w) = f.at' w := by
  unfold lift
  rw [yp_inv hm, ex_apply]

/-- 定理（重・主）：楕円体の Dirac 作用素の因数分解。−w·γ(ν)Dψ(y) = (½h − ½Σ m_km_jG_kG_jL_kj)f(x)、y = M⁻¹x -/
theorem dirac_link [Nontrivial (Eu N)] (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) {c : ℝ} (hA : IsEll (diagA fun j => m j ^ 2) c)
    (f : SV N S) (w : sphere (0 : Eu N) 1) :
    (KE γ m hm f).at' w = -(wF m w • γ (nu (diagA fun j => m j ^ 2) (yp m w)) (dirac (diagA fun j => m j ^ 2) γ (lift m f) (yp m w))) := by
  set A : Eu N →L[ℝ] Eu N := diagA fun j => m j ^ 2
  have h := A_yp_ne hm w
  have hw := wF_pos hm (sph_ne w)
  set n := nu A (yp m w)
  set L := fderiv ℝ (lift m f) (yp m w)
  have hn : ∀ j, n j = (wF m w)⁻¹ * (m j * u j w) := fun j => by
    show (‖A (yp m w)‖⁻¹ • A (yp m w)) j = _
    rw [PiLp.smul_apply, norm_A_yp hm, smul_eq_mul, A_yp hm, u_sp]
  have hns : n = ∑ j, n j • (eb j : Eu N) := eq_sum_eb n
  have tr : ∑ i, γ (stdOrthonormalBasis ℝ (Eu N) i) (L (stdOrthonormalBasis ℝ (Eu N) i)) = ∑ j, γ (eb j) (L (eb j)) := by
    have k := frame_trace (F := S) frame_zero_std frame_zero_eb (fun v => (γ v).comp L) (fun v' => γ.flip (L v')) (fun v v' => rfl)
    first
      | exact k
      | exact k.symm
  have Ln : L n = ∑ j, n j • (m j • (D j f).at' w) := by
    conv_lhs => rw [hns, map_sum]
    exact sum_congr rfl fun j _ => by rw [_root_.map_smul, lift_fderiv hm]
  have gn : ∀ s : S, γ n s = ∑ k, n k • γ (eb k) s := fun s => by
    conv_lhs => rw [hns, map_sum, ContinuousLinearMap.sum_apply]
    exact sum_congr rfl fun j _ => by rw [_root_.map_smul, ContinuousLinearMap.smul_apply]
  have k1 : γ n (dirac A γ (lift m f) (yp m w))
      = ∑ k, ∑ j, n k • γ (eb k) (γ (eb j) (m j • (D j f).at' w)) - ∑ j, n j • (m j • (D j f).at' w) - (mc A (yp m w) / 2) • f.at' w := by
    rw [dirac_eq hA hγ h, amb_trace h, tr, map_sub, map_sub, _root_.map_smul, cliff_sq hγ, cliff_sq hγ, norm_nu h, one_pow, one_smul,
      one_smul, lift_yp hm, Ln, gn]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, smul_sum]
    exact sum_congr rfl fun j _ => by rw [lift_fderiv hm]
  rw [k1, mc_eq hm]
  have k2 : (KE γ m hm f).at' w = (1 / 2 : ℝ) • (hF m w • f.at' w) + (rs γ (fun k j => m k * m j / 2) f).at' w := by
    show (KW γ (hF m) (hF_sm hm) (fun k j => m k * m j / 2) f).at' w = _
    rw [KW_apply, add_at, smul_at, mulF_at]
  rw [k2, rs_at hγ, smul_sub, smul_sub, smul_sum, smul_sum]
  have k3 : ∀ k, wF m w • ∑ j, n k • γ (eb k) (γ (eb j) (m j • (D j f).at' w)) = ∑ j, (m k * u k w) • γ (eb k) (γ (eb j) (m j • (D j f).at' w)) :=
    fun k => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, hn, mul_inv_cancel_left₀ hw.ne']
  have k4 : ∀ j, wF m w • (n j • (m j • (D j f).at' w)) = (m j * u j w) • (m j • (D j f).at' w) := fun j => by
    rw [smul_smul, hn, mul_inv_cancel_left₀ hw.ne']
  have k5 : wF m w • (((wF m w)⁻¹ * hF m w / 2) • f.at' w) = (1 / 2 : ℝ) • (hF m w • f.at' w) := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  simp only [k3, k4, k5]
  abel

/-- 定理（中）：楕円体の Dirac 作用素は、面積の密度 w の内積で対称 -/
theorem KE_symm [Nontrivial (Eu N)] (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) (f g : SV N S) : ⟪KE γ m hm f, g⟫ = ⟪f, KE γ m hm g⟫ :=
  KW_symm hγ _ _ (fun k j => by ring) f g

end CFT.EllipsoidSphere
