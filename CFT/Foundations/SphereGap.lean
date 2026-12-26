/-
  単位球面の Dirac 作用素の隙間（VII.4 の道具）。

  滑らかなスピノルの空間 SV に、内積 ∫⟨f, g⟩dσ を入れる。
  * 回転の生成子でつくった作用素 −Σ c_kj G_kG_jL_kj（c は対称）は対称（`rs_symm`）。Γ はその一つ（`Gam_symm`）
  * 多項式は稠密（Stone–Weierstrass、`dense`）
  * 定理：χ が co s と ν co s（s ∈ S）のすべてに直交するなら ‖Kχ‖ ≥ ((N + 1)/2)‖χ‖、K = Γ + (N − 1)/2（`gap`）
  固有関数の完全性は使わない。有限次元の空間 P_m への射影と、多項式の稠密性だけを使う。
-/
import CFT.Foundations.SphereDirac
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace CFT.SphereCalc

open Finset Metric CFT.EllipsoidDirac

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- 補題（中）：球面の上で連続な 0 以上の関数の積分が 0 なら、その関数は 0 -/
theorem zero_of_int [Nontrivial (Eu N)] {F : Eu N → ℝ} (hF : Sm F) (h0 : ∀ x, 0 ≤ F x)
    (hi : ∫ w, F (w : Eu N) ∂sg N = 0) (w : sphere (0 : Eu N) 1) : F w = 0 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have z : ∀ r : ℝ, r < 1 / 2 ∨ 2 < r → b r = 0 := fun r hr => b.zero_of_le_dist (by
    show (1 / 2 : ℝ) ≤ dist r 1
    rw [Real.dist_eq]
    rcases hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)
  have q := radial_cut (N := N) (fun r _ => b.continuous.continuousAt) z hF
  have e := polar (N := N) b hF
  rw [hi, mul_zero] at e
  by_contra h
  have hpos : 0 < ∫ x : Eu N, b ‖x‖ * F x := by
    refine q.1.integral_pos_of_hasCompactSupport_nonneg_nonzero q.2 (fun x => mul_nonneg b.nonneg (h0 x)) (x := (w : Eu N)) ?_
    show b ‖(w : Eu N)‖ * F w ≠ 0
    rw [sph_norm]
    exact mul_ne_zero (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne' h
  exact hpos.ne' e

namespace SV

/-- 内積の構造 -/
noncomputable def core (N : ℕ) (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Nontrivial (Eu N)] :
    InnerProductSpace.Core ℝ (SV N S) where
  inner := ip
  conj_symm f g := by rw [conj_trivial]; exact ip_comm g f
  nonneg_re f := ip_nonneg f
  add_left := ip_add
  smul_left f g r := by rw [conj_trivial]; exact ip_smul r f g
  definite f h := ext' fun w => by
    have h1 : ∫ w, (fun x => @inner ℝ _ _ (ex f.at' x) (ex f.at' x)) (w : Eu N) ∂sg N = 0 := by
      simp only [ex_apply]
      exact h
    have := zero_of_int (ip_sm f f) (fun x => real_inner_self_nonneg) h1 w
    rw [ex_apply] at this
    exact inner_self_eq_zero.mp this

variable [Nontrivial (Eu N)]

noncomputable instance : NormedAddCommGroup (SV N S) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SV N S) _ _ _ (core N S)
noncomputable instance : InnerProductSpace ℝ (SV N S) := InnerProductSpace.ofCore (core N S)

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem inner_def (f g : SV N S) : ⟪f, g⟫ = ip f g := rfl

theorem norm_sq (f : SV N S) : ‖f‖ ^ 2 = ip f f := (real_inner_self_eq_norm_sq f).symm

variable {γ : Eu N →L[ℝ] S →L[ℝ] S}

/-! ### 対称性 -/

/-- −Σ c_kj G_kG_jL_kj（定義） -/
noncomputable def rs (γ : Eu N →L[ℝ] S →L[ℝ] S) (c : Fin N → Fin N → ℝ) : SV N S →ₗ[ℝ] SV N S :=
  -∑ k, ∑ j, c k j • (G γ k ∘ₗ G γ j ∘ₗ Rot k j)

theorem rs_apply (c : Fin N → Fin N → ℝ) (f : SV N S) : rs γ c f = -∑ k, ∑ j, c k j • G γ k (G γ j (Rot k j f)) := by
  simp [rs]

theorem inner_G (hγ : IsCliff γ) (j : Fin N) (f g : SV N S) : ⟪G γ j f, g⟫ = ⟪f, G γ j g⟫ := ip_A (hγ.symm (eb j)) f g

theorem Rot_G (k j i : Fin N) (f : SV N S) : Rot k j (G γ i f) = G γ i (Rot k j f) := by
  rw [Rot_apply, Rot_apply, D_G, D_G, U_G, U_G, map_sub]

theorem Rot_swap (k j : Fin N) (f : SV N S) : Rot k j f = -Rot j k f := by
  rw [Rot_apply, Rot_apply]
  abel

/-- 定理（中・主）：c が対称なら、−Σ c_kj G_kG_jL_kj は対称 -/
theorem rs_symm (hγ : IsCliff γ) {c : Fin N → Fin N → ℝ} (hc : ∀ k j, c k j = c j k) (f g : SV N S) :
    ⟪rs γ c f, g⟫ = ⟪f, rs γ c g⟫ := by
  rw [rs_apply, rs_apply, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  simp only [sum_inner, inner_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hc k j, inner_G hγ, inner_G hγ]
  congr 1
  have h1 : ⟪Rot k j f, G γ j (G γ k g)⟫ = -⟪f, Rot k j (G γ j (G γ k g))⟫ := ip_Rot k j f _
  rw [h1, Rot_G, Rot_G, Rot_swap k j g, map_neg, map_neg, inner_neg_right, neg_neg]

theorem Gam_rs (hγ : IsCliff γ) (f : SV N S) : Gam γ f = rs γ (fun _ _ => 1 / 2) f := by
  have h : Gam γ f = (1 / 2 : ℝ) • ((2 : ℝ) • Gam γ f) := by module
  rw [h, two_Gam hγ, rs_apply, smul_neg, smul_sum]
  simp only [smul_sum]

theorem Gam_symm (hγ : IsCliff γ) (f g : SV N S) : ⟪Gam γ f, g⟫ = ⟪f, Gam γ g⟫ := by
  rw [Gam_rs hγ, Gam_rs hγ, rs_symm hγ fun _ _ => rfl]

/-- K = Γ + (N − 1)/2（定義） -/
noncomputable def Kr (γ : Eu N →L[ℝ] S →L[ℝ] S) : SV N S →ₗ[ℝ] SV N S := Gam γ + (((N : ℝ) - 1) / 2) • LinearMap.id

theorem Kr_apply (f : SV N S) : Kr γ f = Gam γ f + (((N : ℝ) - 1) / 2) • f := rfl

theorem Kr_symm (hγ : IsCliff γ) (f g : SV N S) : ⟪Kr γ f, g⟫ = ⟪f, Kr γ g⟫ := by
  rw [Kr_apply, Kr_apply, inner_add_left, inner_add_right, Gam_symm hγ, real_inner_smul_left, real_inner_smul_right]

theorem Kr_Pm (hγ : IsCliff γ) (m : ℕ) (f : SV N S) (hf : f ∈ (Pm m : Submodule ℝ (SV N S))) :
    Kr γ f ∈ (Pm m : Submodule ℝ (SV N S)) :=
  Submodule.add_mem _ (Gam_Pm hγ m f hf) (Submodule.smul_mem _ _ hf)

/-! ### 多項式の稠密性 -/

theorem Pm_mono : Monotone (Pm : ℕ → Submodule ℝ (SV N S)) := monotone_nat_of_le_succ Pm_le

/-- 多項式の全体 -/
noncomputable def Pinf : Submodule ℝ (SV N S) := ⨆ m, Pm m

theorem mem_Pinf {f : SV N S} : f ∈ (Pinf : Submodule ℝ (SV N S)) ↔ ∃ m, f ∈ (Pm m : Submodule ℝ (SV N S)) :=
  Submodule.mem_iSup_of_directed _ Pm_mono.directed_le

theorem U_Pinf {f : SV N S} (hf : f ∈ (Pinf : Submodule ℝ (SV N S))) (j : Fin N) : U j f ∈ (Pinf : Submodule ℝ (SV N S)) := by
  obtain ⟨m, hm⟩ := mem_Pinf.mp hf
  exact mem_Pinf.mpr ⟨m + 1, U_Pm hm j⟩

/-- 座標の関数 -/
def cf (j : Fin N) : C(sphere (0 : Eu N) 1, ℝ) :=
  ⟨fun w => (w : Eu N) j, (EuclideanSpace.proj j : Eu N →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩

theorem u_sph (j : Fin N) (w : sphere (0 : Eu N) 1) : u j w = (w : Eu N) j := by
  unfold u
  rw [sph_norm, inv_one, one_mul]

/-- 補題（中）：座標の多項式を掛けても多項式 -/
theorem mul_Pinf {a : C(sphere (0 : Eu N) 1, ℝ)} (ha : a ∈ Algebra.adjoin ℝ (Set.range (cf (N := N)))) :
    ∀ f ∈ (Pinf : Submodule ℝ (SV N S)), ∃ g ∈ (Pinf : Submodule ℝ (SV N S)), ∀ w, g.at' w = a w • f.at' w := by
  refine Algebra.adjoin_induction (p := fun a _ => ∀ f ∈ (Pinf : Submodule ℝ (SV N S)), ∃ g ∈ (Pinf : Submodule ℝ (SV N S)),
    ∀ w, g.at' w = a w • f.at' w) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩ f hf
    exact ⟨U j f, U_Pinf hf j, fun w => by rw [U_at, u_sph]; rfl⟩
  · intro r f hf
    exact ⟨r • f, Submodule.smul_mem _ _ hf, fun w => rfl⟩
  · intro x y _ _ hx hy f hf
    obtain ⟨g1, h1, e1⟩ := hx f hf
    obtain ⟨g2, h2, e2⟩ := hy f hf
    exact ⟨g1 + g2, Submodule.add_mem _ h1 h2, fun w => by rw [add_at, e1, e2, ContinuousMap.add_apply, add_smul]⟩
  · intro x y _ _ hx hy f hf
    obtain ⟨g2, h2, e2⟩ := hy f hf
    obtain ⟨g1, h1, e1⟩ := hx g2 h2
    exact ⟨g1, h1, fun w => by rw [e1, e2, ContinuousMap.mul_apply, mul_smul]⟩

theorem sep : (Algebra.adjoin ℝ (Set.range (cf (N := N)))).SeparatesPoints := fun x y hxy => by
  have : ∃ j, (x : Eu N) j ≠ (y : Eu N) j := by
    by_contra h
    push_neg at h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨j, hj⟩ := this
  exact ⟨cf j, ⟨cf j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, hj⟩

/-- 定理（中・主）：多項式は、内積の決めるノルムで稠密 -/
theorem dense [FiniteDimensional ℝ S] (f : SV N S) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∃ q ∈ (Pm m : Submodule ℝ (SV N S)), ‖f - q‖ ^ 2 ≤ ε := by
  let b := stdOrthonormalBasis ℝ S
  set n : ℝ := (Module.finrank ℝ S : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hv := vol0_pos (N := N)
  set δ := √(ε / (n * vol0 N + 1))
  have hd : 0 < ε / (n * vol0 N + 1) := by positivity
  have hδ : 0 < δ := Real.sqrt_pos.mpr hd
  have hfc : Continuous f.at' := by
    have := f.sm.contOn
    simpa only [ex_apply] using this
  have h1 : ∀ i, ∃ g ∈ (Pinf : Submodule ℝ (SV N S)), ∃ a : sphere (0 : Eu N) 1 → ℝ, (∀ w, g.at' w = a w • b i) ∧
      ∀ w, ‖a w - ⟪b i, f.at' w⟫‖ < δ := fun i => by
    obtain ⟨a, ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ (sep (N := N))
      (fun w => ⟪b i, f.at' w⟫) (continuous_const.inner hfc) δ hδ
    obtain ⟨g, hg, e⟩ := mul_Pinf (S := S) a.2 (co (b i)) (mem_Pinf.mpr ⟨0, b i, rfl⟩)
    exact ⟨g, hg, fun w => (a : C(sphere (0 : Eu N) 1, ℝ)) w, e, ha⟩
  choose g hg a ha hb using h1
  obtain ⟨m, hm⟩ := mem_Pinf.mp (Submodule.sum_mem _ fun i (_ : i ∈ univ) => hg i)
  refine ⟨m, ∑ i, g i, hm, ?_⟩
  have pt : ∀ w, ⟪(f - ∑ i, g i).at' w, (f - ∑ i, g i).at' w⟫ ≤ n * δ ^ 2 := fun w => by
    have e : (f - ∑ i, g i).at' w = ∑ i, (⟪b i, f.at' w⟫ - a i w) • b i := by
      rw [sub_at, sum_at]
      simp only [ha, sub_smul, sum_sub_distrib]
      have h := b.sum_repr (f.at' w)
      simp only [b.repr_apply_apply] at h
      rw [h]
    rw [e, b.orthonormal.inner_sum]
    calc ∑ i, (starRingEnd ℝ) (⟪b i, f.at' w⟫ - a i w) * (⟪b i, f.at' w⟫ - a i w) ≤ ∑ _i : Fin (Module.finrank ℝ S), δ ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [conj_trivial, ← sq, ← sq_abs, abs_sub_comm]
          exact pow_le_pow_left (abs_nonneg _) (hb i w).le 2
      _ = n * δ ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [norm_sq]
  calc ip (f - ∑ i, g i) (f - ∑ i, g i) ≤ ∫ _w, n * δ ^ 2 ∂sg N :=
        MeasureTheory.integral_mono (ip_int _ _) (MeasureTheory.integrable_const _) pt
    _ = n * δ ^ 2 * vol0 N := by
        unfold vol0
        rw [← MeasureTheory.integral_mul_left]
        simp only [mul_one]
    _ ≤ ε := by
        rw [Real.sq_sqrt hd.le]
        have : n * (ε / (n * vol0 N + 1)) * vol0 N = ε * (n * vol0 N / (n * vol0 N + 1)) := by ring
        rw [this]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

/-! ### 隙間 -/

instance fdPm [FiniteDimensional ℝ S] (m : ℕ) : FiniteDimensional ℝ (Pm m : Submodule ℝ (SV N S)) := by
  induction m with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ (LinearMap.range co))
  | succ m ih => exact inferInstanceAs (FiniteDimensional ℝ (Pm m ⊔ ⨆ j, (Pm m).map (U j) : Submodule ℝ (SV N S)))

/-- 補題（中）：多項式についての隙間 -/
theorem gap_Pm [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m) {p : SV N S}
    (hp : p ∈ (Pm m : Submodule ℝ (SV N S))) (h1 : ∀ s, ⟪p, co s⟫ = 0) (h2 : ∀ s, ⟪p, cu γ (co s)⟫ = 0) :
    (((N : ℝ) + 1) / 2) ^ 2 * ‖p‖ ^ 2 ≤ ‖Kr γ p‖ ^ 2 := by
  let W : Submodule ℝ (SV N S) := Pm m
  let T : W →ₗ[ℝ] W := (Kr γ).restrict (Kr_Pm hγ m)
  have hT : T.IsSymmetric := fun x y => Kr_symm hγ x y
  let b := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = l i • b i := fun i => hT.apply_eigenvectorBasis rfl i
  let q : W := ⟨p, hp⟩
  have key : ∀ i, (((N : ℝ) + 1) / 2) ^ 2 * (⟪q, b i⟫ * ⟪b i, q⟫) ≤ ⟪T q, b i⟫ * ⟪b i, T q⟫ := fun i => by
    have e1 : ⟪T q, b i⟫ = l i * ⟪q, b i⟫ := by rw [hT, hb, real_inner_smul_right]
    have e2 : ⟪b i, T q⟫ = l i * ⟪b i, q⟫ := by rw [← hT, hb, real_inner_smul_left]
    rw [e1, e2, real_inner_comm q (b i)]
    have hbi : Kr γ (b i : SV N S) = l i • (b i : SV N S) := congrArg Subtype.val (hb i)
    have hG : Gam γ (b i : SV N S) = (l i - ((N : ℝ) - 1) / 2) • (b i : SV N S) := by
      rw [Kr_apply] at hbi
      rw [sub_smul, ← hbi, add_sub_cancel_right]
    have h0 : (b i : SV N S) ≠ 0 := fun h => b.orthonormal.ne_zero i (Subtype.ext h)
    have hin : ⟪q, b i⟫ = ⟪p, (b i : SV N S)⟫ := rfl
    rcases eigen_gap hγ hN hG h0 m (b i).2 with ⟨s, hs⟩ | ⟨s, hs⟩ | h
    · rw [hin, hs, h1]; simp
    · rw [hin, hs, h2]; simp
    · rw [sub_add_cancel] at h
      calc (((N : ℝ) + 1) / 2) ^ 2 * (⟪q, b i⟫ * ⟪q, b i⟫) ≤ l i ^ 2 * (⟪q, b i⟫ * ⟪q, b i⟫) :=
            mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
        _ = l i * ⟪q, b i⟫ * (l i * ⟪q, b i⟫) := by ring
  have s1 := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [← mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at s1
  exact s1

/-- 定理（中・主）：単位球面の Dirac 作用素の隙間。χ が co s と ν co s のすべてに直交するなら ‖Kχ‖ ≥ ((N + 1)/2)‖χ‖ -/
theorem gap [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) {χ : SV N S}
    (h1 : ∀ s, ⟪χ, co s⟫ = 0) (h2 : ∀ s, ⟪χ, cu γ (co s)⟫ = 0) : ((N : ℝ) + 1) / 2 * ‖χ‖ ≤ ‖Kr γ χ‖ := by
  have hg : 0 < ((N : ℝ) + 1) / 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (((N : ℝ) + 1) / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨m0, q, hq, hd⟩ := dense χ (show 0 < δ ^ 2 by positivity)
  let m := m0 + 1
  have hq' : q ∈ (Pm m : Submodule ℝ (SV N S)) := Pm_le m0 hq
  let p : SV N S := orthogonalProjection (Pm m) χ
  have hp : p ∈ (Pm m : Submodule ℝ (SV N S)) := (orthogonalProjection (Pm m) χ).2
  have orth : ∀ v ∈ (Pm m : Submodule ℝ (SV N S)), ⟪χ - p, v⟫ = 0 := fun v hv => orthogonalProjection_inner_eq_zero χ v hv
  have c1 : ∀ s, co s ∈ (Pm m : Submodule ℝ (SV N S)) := fun s => Pm_mono (Nat.zero_le m) ⟨s, rfl⟩
  have c2 : ∀ s, cu γ (co s) ∈ (Pm m : Submodule ℝ (SV N S)) := fun s => by
    rw [cu_apply]
    exact Submodule.sum_mem _ fun k _ => Pm_mono (show 1 ≤ m by omega) (U_Pm (m := 0) ⟨γ (eb k) s, (A_co _ s).symm⟩ k)
  have p1 : ∀ s, ⟪p, co s⟫ = 0 := fun s => by
    have := orth _ (c1 s)
    rw [inner_sub_left, h1] at this
    linarith
  have p2 : ∀ s, ⟪p, cu γ (co s)⟫ = 0 := fun s => by
    have := orth _ (c2 s)
    rw [inner_sub_left, h2] at this
    linarith
  have g1 : ((N : ℝ) + 1) / 2 * ‖p‖ ≤ ‖Kr γ p‖ := by
    have := gap_Pm hγ hN (show 1 ≤ m by omega) hp p1 p2
    rw [← mul_pow] at this
    exact (abs_le_of_sq_le_sq' this (norm_nonneg _)).2
  have g2 : ‖Kr γ p‖ ≤ ‖Kr γ χ‖ := by
    have o : ⟪Kr γ (χ - p), Kr γ p⟫ = 0 := by
      rw [Kr_symm hγ]
      exact orth _ (Kr_Pm hγ m _ (Kr_Pm hγ m _ hp))
    have e : Kr γ χ = Kr γ (χ - p) + Kr γ p := by rw [← map_add, sub_add_cancel]
    have : ‖Kr γ χ‖ ^ 2 = ‖Kr γ (χ - p)‖ ^ 2 + ‖Kr γ p‖ ^ 2 := by
      rw [e, @norm_add_sq_real, o]
      ring
    exact (abs_le_of_sq_le_sq' (by rw [this]; linarith [sq_nonneg ‖Kr γ (χ - p)‖]) (norm_nonneg _)).2
  have g3 : ‖χ - p‖ ≤ δ := by
    have o : ⟪χ - p, p - q⟫ = 0 := orth _ (Submodule.sub_mem _ hp hq')
    have : ‖χ - q‖ ^ 2 = ‖χ - p‖ ^ 2 + ‖p - q‖ ^ 2 := by
      rw [show χ - q = (χ - p) + (p - q) by abel, @norm_add_sq_real, o]
      ring
    exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖p - q‖]) hδ.le).2
  have g4 : ‖χ‖ ≤ ‖p‖ + δ := by
    have := norm_add_le p (χ - p)
    rw [add_sub_cancel] at this
    linarith
  calc ((N : ℝ) + 1) / 2 * ‖χ‖ ≤ ((N : ℝ) + 1) / 2 * (‖p‖ + δ) := mul_le_mul_of_nonneg_left g4 hg.le
    _ = ((N : ℝ) + 1) / 2 * ‖p‖ + ε := by rw [mul_add]; congr 1; exact mul_div_cancel₀ _ hg.ne'
    _ ≤ ‖Kr γ χ‖ + ε := by linarith

end SV

end CFT.SphereCalc
