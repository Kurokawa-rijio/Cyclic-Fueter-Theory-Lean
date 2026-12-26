/-
  楕円体の法線の Clifford 積と、球面の上の偶奇（VII.4 の道具）。

  ν_t = γ(法線)。ν_t² = 1、対称、KE ν_t = −ν_t KE（`KE_nuE`、`dirac_nu` から）。固有値 λ と −λ の対応。
  奇関数の積分は 0（`int_odd`）。
-/
import CFT.Quantum.EllipsoidQuasiMode

namespace CFT.EllipsoidSphere

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {m : Fin N → ℝ}

/-! ### 偶奇 -/

/-- 定理（中）：奇関数の球面での積分は 0 -/
theorem int_odd [Nontrivial (Eu N)] {F : Eu N → ℝ} (hF : Sm F) (h : ∀ x, F (-x) = -F x) : ∫ w, F (w : Eu N) ∂sg N = 0 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have z : ∀ r : ℝ, r < 1 / 2 ∨ 2 < r → b r = 0 := fun r hr => b.zero_of_le_dist (by
    show (1 / 2 : ℝ) ≤ dist r 1
    rw [Real.dist_eq]
    rcases hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)
  have q := radial_cut (N := N) (fun r _ => b.continuous.continuousAt) z (Sm.const (1 : ℝ))
  have e1 := polar (N := N) b (Sm.const (1 : ℝ))
  have e := polar (N := N) b hF
  set C := ∫ r : Set.Ioi (0 : ℝ), b r ∂MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (Eu N) - 1)
  have hC : C ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e1
    obtain ⟨v, hv⟩ := exists_ne (0 : Eu N)
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hpos : 0 < ∫ x : Eu N, b ‖x‖ * 1 := by
      refine q.1.integral_pos_of_hasCompactSupport_nonneg_nonzero q.2 (fun x => mul_nonneg b.nonneg zero_le_one) (x := ‖v‖⁻¹ • v) ?_
      show b ‖‖v‖⁻¹ • v‖ * 1 ≠ 0
      rw [hn, mul_one]
      exact (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne'
    exact hpos.ne' e1
  have e2 : ∫ x : Eu N, b ‖x‖ * F x = 0 := by
    have k := MeasureTheory.integral_neg_eq_self (fun x : Eu N => b ‖x‖ * F x) MeasureTheory.volume
    have k2 : ∫ x : Eu N, b ‖-x‖ * F (-x) = -∫ x : Eu N, b ‖x‖ * F x := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show b ‖-x‖ * F (-x) = -(b ‖x‖ * F x)
      rw [norm_neg, h]
      ring
    linarith
  rw [e2] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hC

theorem u_neg (j : Fin N) (x : Eu N) : u j (-x) = -u j x := by
  unfold u
  rw [norm_neg, PiLp.neg_apply, mul_neg]

/-! ### 法線 -/

/-- 法線 n(x) = w⁻¹Σm_ju_je_j（定義） -/
noncomputable def nd (m : Fin N → ℝ) (x : Eu N) : Eu N := (wF m x)⁻¹ • ∑ j, (m j * u j x) • eb j

theorem nd_sm (hm : ∀ j, 0 < m j) : Sm (nd m) :=
  (Sm.inv (wF_sm hm) fun _ hx => (wF_pos hm hx).ne').smul
    (Sm.sum _ fun j _ => ((Sm.const (m j)).mul (Sm.u j)).smul (Sm.const (eb j : Eu N)))

theorem aF_neg (m : Fin N → ℝ) (x : Eu N) : aF m (-x) = aF m x := by
  unfold aF
  simp only [u_neg, neg_mul_neg]

theorem wF_neg (m : Fin N → ℝ) (x : Eu N) : wF m (-x) = wF m x := by
  unfold wF
  rw [aF_neg]

theorem nd_neg (m : Fin N → ℝ) (x : Eu N) : nd m (-x) = -nd m x := by
  unfold nd
  simp only [wF_neg, u_neg, mul_neg, neg_smul, sum_neg_distrib, smul_neg]

theorem nd_coord (m : Fin N → ℝ) (x : Eu N) (j : Fin N) : nd m x j = (wF m x)⁻¹ * (m j * u j x) := by
  have h : (∑ k, (m k * u k x) • (eb k : Eu N)) j = ∑ k, ((m k * u k x) • (eb k : Eu N)) j :=
    map_sum (EuclideanSpace.proj j : Eu N →L[ℝ] ℝ) (fun k => (m k * u k x) • (eb k : Eu N)) univ
  unfold nd
  rw [PiLp.smul_apply, smul_eq_mul, h]
  simp [coord_eb]

theorem nd_norm (hm : ∀ j, 0 < m j) {x : Eu N} (hx : x ≠ 0) : ‖nd m x‖ = 1 := by
  have h : ‖nd m x‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coord, one_pow]
    have hw := wF_pos hm hx
    calc ∑ j, nd m x j * nd m x j = (wF m x ^ 2)⁻¹ * aF m x := by
          unfold aF
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [nd_coord]
          field_simp
          ring
      _ = 1 := by rw [← wF_sq, inv_mul_cancel₀ (pow_ne_zero 2 hw.ne')]
  exact (sq_eq_sq (norm_nonneg _) zero_le_one).mp h

/-- 補題（中）：法線は ν(y) = n(My) -/
theorem nu_eq (hm : ∀ j, 0 < m j) {y : Eu N} (hy : y ≠ 0) : nu (diagA fun j => m j ^ 2) y = nd m (diagA m y) := by
  have hx : diagA m y ≠ 0 := fun h => hy (by
    ext j
    have h1 : (diagA m y) j = 0 := by rw [h]; rfl
    rw [diagA_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hm j).ne')
  have hxn := norm_pos_iff.mpr hx
  have hw := wF_pos hm hx
  have hn : ‖diagA (fun j => m j ^ 2) y‖ = wF m (diagA m y) * ‖diagA m y‖ := by
    have h : ‖diagA (fun j => m j ^ 2) y‖ ^ 2 = (wF m (diagA m y) * ‖diagA m y‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_coord, mul_pow, wF_sq]
      unfold aF
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      unfold u
      rw [diagA_apply, diagA_apply]
      field_simp
      ring
    exact (sq_eq_sq (norm_nonneg _) (by positivity)).mp h
  ext j
  show (‖diagA (fun j => m j ^ 2) y‖⁻¹ • diagA (fun j => m j ^ 2) y) j = _
  rw [PiLp.smul_apply, smul_eq_mul, nd_coord, hn, diagA_apply]
  unfold u
  rw [diagA_apply]
  field_simp
  ring

/-- ν_t：法線の Clifford 積（定義） -/
noncomputable def nuE (γ : Eu N →L[ℝ] S →L[ℝ] S) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) : SV N S →ₗ[ℝ] SV N S where
  toFun f := mk (fun x => γ (nd m x) (ex f.at' x)) (Sm.bil γ (nd_sm hm) f.sm)
  map_add' f g := ext' fun w => by simp only [mk_at, ex_apply, add_at, map_add]
  map_smul' c f := ext' fun w => by simp only [mk_at, ex_apply, smul_at, _root_.map_smul, RingHom.id_apply]

theorem nuE_at (hm : ∀ j, 0 < m j) (f : SV N S) (w : sphere (0 : Eu N) 1) : (nuE γ m hm f).at' w = γ (nd m w) (f.at' w) := by
  show γ (nd m w) (ex f.at' w) = _
  rw [ex_apply]

theorem nuE_nuE (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) (f : SV N S) : nuE γ m hm (nuE γ m hm f) = f := ext' fun w => by
  rw [nuE_at, nuE_at, cliff_sq hγ, nd_norm hm (sph_ne w), one_pow, one_smul]

theorem nuE_mulF (hm : ∀ j, 0 < m j) (a : Eu N → ℝ) (ha : Sm a) (f : SV N S) :
    nuE γ m hm (mulF a ha f) = mulF a ha (nuE γ m hm f) := ext' fun w => by
  rw [nuE_at, mulF_at, mulF_at, nuE_at, _root_.map_smul]

variable [Nontrivial (Eu N)]

theorem inner_nuE (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) (f g : SV N S) : ⟪nuE γ m hm f, g⟫ = ⟪f, nuE γ m hm g⟫ := by
  show ip _ _ = ip _ _
  unfold ip
  simp only [nuE_at, hγ.symm]

theorem dirac_evEq {A : Eu N →L[ℝ] Eu N} {ψ χ : Eu N → S} {y : Eu N} (h : ψ =ᶠ[nhds y] χ) : dirac A γ ψ y = dirac A γ χ y := by
  unfold dirac snabla
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- 定理（中・主）：KE ν_t = −ν_t KE -/
theorem KE_nuE (hγ : IsCliff γ) (hm : ∀ j, 0 < m j) (f : SV N S) : KE γ m hm (nuE γ m hm f) = -nuE γ m hm (KE γ m hm f) := by
  have hN : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    subst h
    exact not_subsingleton (Eu 0) inferInstance
  obtain ⟨n, rfl⟩ := hN
  obtain ⟨c, hA⟩ := isEll_diag (fun j => m j ^ 2) fun j => pow_pos (hm j) 2
  refine ext' fun w => ?_
  have hy : yp m (w : Eu (n + 1)) ≠ 0 := fun h => A_yp_ne hm w (by rw [h, map_zero])
  have e1 : lift m (nuE γ m hm f) =ᶠ[nhds (yp m w)] fun y => γ (nu (diagA fun j => m j ^ 2) y) (lift m f y) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with y hy'
    have hx : diagA m y ≠ 0 := fun h => hy' (by
      ext j
      have h1 : (diagA m y) j = 0 := by rw [h]; rfl
      rw [diagA_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hm j).ne')
    unfold lift
    rw [nu_eq hm hy']
    exact ex_mk _ (Sm.bil γ (nd_sm hm) f.sm) _ hx
  have hn : nd m w = nu (diagA fun j => m j ^ 2) (yp m w) := by rw [nu_eq hm hy, yp_inv hm]
  rw [neg_at, nuE_at, dirac_link hγ hm hA, dirac_link hγ hm hA, dirac_evEq e1,
    dirac_nu hγ (A_yp_ne hm w) (lift_hasFDerivAt hm f w).differentiableAt, hn]
  simp only [map_neg, smul_neg, neg_neg, _root_.map_smul]

end CFT.EllipsoidSphere

