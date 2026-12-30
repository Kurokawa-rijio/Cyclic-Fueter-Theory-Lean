/-
  XI.7-B の補い、3 段目の B:直交座標の方程式の係数は、中心 ρ = 0 も含めて 0

  U、H、M、S が [0, ∞) で C^∞ で、W = 1 − r²U(r²)、h = rH(r²)、m = r³M(r²)、σ = S(r²) が動径の方程式の解のとき、
  CartesianScalarAlgebra の五つの係数 cY、cH、cA、cB、c0 は、すべての s ≥ 0 で 0 になる。
    s > 0:動径の方程式を s = r² の形に直し(rad_of)、点ごとの代数(all_zero)を使う
    s = 0:五つの係数は s について [0, ∞) で連続なので、極限で 0

  断り:s = 0 での微分は片側の微分。動径の方程式の解であることは仮定に置き、解の存在は、ここでは使わない。
-/
import CFT.Quantum.CartesianScalarAlgebra
import CFT.Quantum.MonopoleSmooth

namespace CFT.MonopoleCartesian

open Set Filter Topology
open CFT.PsMonopole (RadialEYMH)
open CFT.MonopoleCentre (SmoothCentre)

/-- f の 1 階と 2 階の微分([0, ∞) の上、0 では片側) -/
structure D2 (f f1 f2 : ℝ → ℝ) : Prop where
  d0 : ∀ s, 0 ≤ s → HasDerivWithinAt f (f1 s) (Ici 0) s
  d1 : ∀ s, 0 ≤ s → HasDerivWithinAt f1 (f2 s) (Ici 0) s
  c2 : ContinuousOn f2 (Ici 0)

theorem D2.of {f : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0)) : ∃ f1 f2, D2 f f1 f2 := by
  have u := uniqueDiffOn_Ici (0 : ℝ)
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin f (Ici 0)) (Ici 0) := hf.derivWithin u (by exact_mod_cast le_top)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin (derivWithin f (Ici 0)) (Ici 0)) (Ici 0) :=
    h1.derivWithin u (by exact_mod_cast le_top)
  exact ⟨_, _, fun s hs => ((hf.differentiableOn (by simp)) s hs).hasDerivWithinAt,
    fun s hs => ((h1.differentiableOn (by simp)) s hs).hasDerivWithinAt, h2.continuousOn⟩

variable {f f1 f2 : ℝ → ℝ}

theorem D2.c0 (h : D2 f f1 f2) : ContinuousOn f (Ici 0) := fun s hs => (h.d0 s hs).continuousWithinAt
theorem D2.c1 (h : D2 f f1 f2) : ContinuousOn f1 (Ici 0) := fun s hs => (h.d1 s hs).continuousWithinAt

/-- f(t²) の微分 -/
theorem D2.sq (h : D2 f f1 f2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => f (t ^ 2)) (f1 (r ^ 2) * (2 * r)) r := by
  have h1 := (h.d0 (r ^ 2) (sq_nonneg r)).hasDerivAt (Ici_mem_nhds (pow_pos hr 2))
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  exact HasDerivAt.comp (h₂ := f) r h1 h2

/-- 関数の値を並べたもの -/
def jt (U U1 U2 H H1 H2 M M1 M2 S S1 S2 : ℝ → ℝ) (s : ℝ) : Jet :=
  ⟨U s, U1 s, U2 s, H s, H1 s, H2 s, M s, M1 s, M2 s, S s, S1 s, S2 s⟩

section
variable {U U1 U2 H H1 H2 M M1 M2 S S1 S2 : ℝ → ℝ}

local notation "J" => jt U U1 U2 H H1 H2 M M1 M2 S S1 S2

variable {s : ℝ}

theorem d_id (s : ℝ) : HasDerivWithinAt (fun t : ℝ => t) 1 (Ici 0) s :=
  (hasDerivAt_id' s).hasDerivWithinAt

theorem d_n (dM : D2 M M1 M2) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => (J t).n t) ((J s).n1 s) (Ici 0) s :=
  ((((d_id s).const_mul 2).mul (dM.d0 s hs)).const_sub 1).congr_deriv (by simp only [Jet.n1, jt]; ring)

theorem d_n1 (dM : D2 M M1 M2) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => (J t).n1 t) ((J s).n2 s) (Ici 0) s :=
  (((dM.d0 s hs).const_mul (-2)).sub (((d_id s).const_mul 2).mul (dM.d1 s hs))).congr_deriv
    (by simp only [Jet.n2, jt]; ring)

theorem d_p (dU : D2 U U1 U2) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => (J t).p t) ((J s).p1 s) (Ici 0) s :=
  ((((dU.d0 s hs).add ((d_id s).mul (dU.d1 s hs))).const_mul 2).neg).congr_deriv
    (by simp only [Jet.p1, jt]; ring)

theorem d_g (dH : D2 H H1 H2) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => (J t).g t) ((J s).g1 s) (Ici 0) s :=
  ((dH.d0 s hs).add (((d_id s).const_mul 2).mul (dH.d1 s hs))).congr_deriv (by simp only [Jet.g1, jt]; ring)

theorem d_w (dU : D2 U U1 U2) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => (J t).w t) ((J s).w1 s) (Ici 0) s :=
  (((d_id s).mul (dU.d0 s hs)).const_sub 1).congr_deriv (by simp only [Jet.w1, jt]; ring)

/-- u = Snp -/
theorem d_u (dU : D2 U U1 U2) (dM : D2 M M1 M2) (dS : D2 S S1 S2) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => S t * (J t).n t * (J t).p t) ((J s).u1 s) (Ici 0) s :=
  (((dS.d0 s hs).mul (d_n (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) (S := S) (S1 := S1)
    (S2 := S2) dM hs)).mul (d_p dU hs)).congr_deriv (by simp only [Jet.u1, jt]; ring)

/-- Snγ -/
theorem d_sg (dH : D2 H H1 H2) (dM : D2 M M1 M2) (dS : D2 S S1 S2) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => S t * (J t).n t * (J t).g t)
      (S1 s * (J s).n s * (J s).g s + S s * (J s).n1 s * (J s).g s + S s * (J s).n s * (J s).g1 s) (Ici 0) s :=
  (((dS.d0 s hs).mul (d_n (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) (S := S) (S1 := S1)
    (S2 := S2) dM hs)).mul (d_g dH hs)).congr_deriv (by ring)

theorem d_E (dU : D2 U U1 U2) (dH : D2 H H1 H2) (dM : D2 M M1 M2) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => (J t).E t) ((J s).E1 s) (Ici 0) s := by
  have n := d_n (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) (S := S) (S1 := S1) (S2 := S2) dM hs
  have p := d_p (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dU hs
  have g := d_g (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dH hs
  have w := d_w (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dU hs
  have e := (dU.d0 s hs).mul (((d_id s).mul (dU.d0 s hs)).const_sub 2)
  refine ((((n.mul (p.pow 2)).add ((e.pow 2).div_const 2)).add ((n.mul (g.pow 2)).div_const 2)).add
    ((w.pow 2).mul ((dH.d0 s hs).pow 2))).congr_deriv ?_
  simp only [Jet.E1]
  generalize (J s).n s = n0
  generalize (J s).n1 s = n1
  generalize (J s).p s = p0
  generalize (J s).p1 s = p1
  generalize (J s).g s = g0
  generalize (J s).g1 s = g1
  simp only [Jet.w, Jet.w1, jt, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-! ### 動径の方程式を s = r² の形に -/

variable {W W' h h' m σ : ℝ → ℝ} {al : ℝ}

section rad
variable (C : SmoothCentre W h m σ U H M S) (R : RadialEYMH al W W' h h' m σ)
  (dU : D2 U U1 U2) (dH : D2 H H1 H2) (dM : D2 M M1 M2) (dS : D2 S S1 S2)
include C R dU dH dM dS

omit dH dM dS in
theorem W1_eq {r : ℝ} (hr : 0 < r) : W' r = r * (J (r ^ 2)).p (r ^ 2) := by
  have a : HasDerivAt (fun t => 1 - t ^ 2 * U (t ^ 2)) (-(2 * r * U (r ^ 2) + r ^ 2 * (U1 (r ^ 2) * (2 * r)))) r := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact (h2.mul (dU.sq hr)).const_sub 1
  have b := (R.dW r hr).congr_of_eventuallyEq (f₁ := fun t => 1 - t ^ 2 * U (t ^ 2)) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (C.W_eq t ht).symm)
  rw [b.unique a]; simp only [Jet.p, jt]; ring

omit dU dM dS in
theorem h1_eq {r : ℝ} (hr : 0 < r) : h' r = (J (r ^ 2)).g (r ^ 2) := by
  have a : HasDerivAt (fun t => t * H (t ^ 2)) (1 * H (r ^ 2) + r * (H1 (r ^ 2) * (2 * r))) r :=
    (hasDerivAt_id' r).mul (dH.sq hr)
  have b := (R.dh r hr).congr_of_eventuallyEq (f₁ := fun t => t * H (t ^ 2)) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (C.h_eq t ht).symm)
  rw [b.unique a]; simp only [Jet.g, jt]; ring

omit C R dU dH dM dS in
theorem sqr {F F1 : ℝ → ℝ} (hF : ∀ s, 0 ≤ s → HasDerivWithinAt F (F1 s) (Ici 0) s) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => F (t ^ 2)) (F1 (r ^ 2) * (2 * r)) r := by
  have h1 := (hF (r ^ 2) (sq_nonneg r)).hasDerivAt (Ici_mem_nhds (pow_pos hr 2))
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  exact HasDerivAt.comp (h₂ := F) r h1 h2

theorem base {r : ℝ} (hr : 0 < r) :
    3 * M (r ^ 2) + 2 * r ^ 2 * M1 (r ^ 2) = al * (J (r ^ 2)).E (r ^ 2) := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  have a := h2.mul (dM.sq hr)
  have b := (R.mass r hr).congr_of_eventuallyEq (f₁ := fun t => t ^ 3 * M (t ^ 2)) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (C.m_eq t ht).symm)
  have e := b.unique a
  rw [W1_eq (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dU hr,
    h1_eq (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dH hr,
    C.W_eq r hr, C.h_eq r hr, C.m_eq r hr] at e
  have en : 1 - 2 * (r ^ 3 * M (r ^ 2)) / r = (J (r ^ 2)).n (r ^ 2) := by
    simp only [Jet.n, jt]; field_simp; ring
  rw [en] at e
  simp only [Jet.E]
  generalize (J (r ^ 2)).n (r ^ 2) = n0 at e ⊢
  generalize (J (r ^ 2)).p (r ^ 2) = p0 at e ⊢
  generalize (J (r ^ 2)).g (r ^ 2) = g0 at e ⊢
  simp only [Jet.w, jt]
  have hr' := hr.ne'
  have x : (1 - (1 - r ^ 2 * U (r ^ 2)) ^ 2) ^ 2 / (2 * r ^ 2)
      = r ^ 2 * (U (r ^ 2) * (2 - r ^ 2 * U (r ^ 2))) ^ 2 / 2 := by field_simp; ring
  rw [x] at e
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr'
  refine mul_left_cancel₀ hr2 ?_
  linear_combination -e

theorem base_S {r : ℝ} (hr : 0 < r) :
    2 * S1 (r ^ 2) = al * (S (r ^ 2) * (2 * (J (r ^ 2)).p (r ^ 2) ^ 2 + (J (r ^ 2)).g (r ^ 2) ^ 2)) := by
  have b := (R.lapse r hr).congr_of_eventuallyEq (f₁ := fun t => S (t ^ 2)) (by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (C.σ_eq t ht).symm)
  have e := b.unique (dS.sq hr)
  rw [W1_eq (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dU hr,
    h1_eq (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dH hr,
    C.σ_eq r hr] at e
  generalize (J (r ^ 2)).p (r ^ 2) = p0 at e ⊢
  generalize (J (r ^ 2)).g (r ^ 2) = g0 at e ⊢
  have hr' := hr.ne'
  have x : 2 * (r * p0) ^ 2 / r = 2 * r * p0 ^ 2 := by field_simp; ring
  rw [x] at e
  refine mul_left_cancel₀ hr' ?_
  linear_combination -e

theorem base_Y {r : ℝ} (hr : 0 < r) :
    S (r ^ 2) * (J (r ^ 2)).n (r ^ 2) * (J (r ^ 2)).p (r ^ 2) + 2 * r ^ 2 * (J (r ^ 2)).u1 (r ^ 2)
      = S (r ^ 2) * (-((1 - r ^ 2 * U (r ^ 2)) * U (r ^ 2) * (2 - r ^ 2 * U (r ^ 2)))
        + r ^ 2 * (1 - r ^ 2 * U (r ^ 2)) * H (r ^ 2) ^ 2) := by
  have a := (hasDerivAt_id' r).mul (sqr (fun s hs => d_u (H := H) (H1 := H1) (H2 := H2) dU dM dS hs) hr)
  have b := (R.ym r hr).congr_of_eventuallyEq
    (f₁ := fun t => t * (S (t ^ 2) * (J (t ^ 2)).n (t ^ 2) * (J (t ^ 2)).p (t ^ 2))) (by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
      rw [W1_eq (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dU ht,
        C.σ_eq t ht, C.m_eq t ht]
      have en : 1 - 2 * (t ^ 3 * M (t ^ 2)) / t = (J (t ^ 2)).n (t ^ 2) := by
        simp only [Jet.n, jt]; field_simp; ring
      rw [en]; ring)
  have e := b.unique a
  rw [C.W_eq r hr, C.h_eq r hr, C.σ_eq r hr] at e
  have hr' := hr.ne'
  have x : (1 - r ^ 2 * U (r ^ 2)) * ((1 - r ^ 2 * U (r ^ 2)) ^ 2 - 1) / r ^ 2
      = -((1 - r ^ 2 * U (r ^ 2)) * U (r ^ 2) * (2 - r ^ 2 * U (r ^ 2))) := by field_simp; ring
  rw [x] at e
  linear_combination -e

theorem base_H {r : ℝ} (hr : 0 < r) :
    S (r ^ 2) * (J (r ^ 2)).n (r ^ 2) * (J (r ^ 2)).g (r ^ 2)
      + r ^ 2 * (S1 (r ^ 2) * (J (r ^ 2)).n (r ^ 2) * (J (r ^ 2)).g (r ^ 2)
        + S (r ^ 2) * (J (r ^ 2)).n1 (r ^ 2) * (J (r ^ 2)).g (r ^ 2)
        + S (r ^ 2) * (J (r ^ 2)).n (r ^ 2) * (J (r ^ 2)).g1 (r ^ 2))
      = S (r ^ 2) * (1 - r ^ 2 * U (r ^ 2)) ^ 2 * H (r ^ 2) := by
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have a := h2.mul (sqr (fun s hs => d_sg (U := U) (U1 := U1) (U2 := U2) dH dM dS hs) hr)
  have b := (R.higgs r hr).congr_of_eventuallyEq
    (f₁ := fun t => t ^ 2 * (S (t ^ 2) * (J (t ^ 2)).n (t ^ 2) * (J (t ^ 2)).g (t ^ 2))) (by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
      rw [h1_eq (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) C R dH ht,
        C.σ_eq t ht, C.m_eq t ht]
      have en : 1 - 2 * (t ^ 3 * M (t ^ 2)) / t = (J (t ^ 2)).n (t ^ 2) := by
        simp only [Jet.n, jt]; field_simp; ring
      rw [en]; ring)
  have e := b.unique a
  rw [C.W_eq r hr, C.h_eq r hr, C.σ_eq r hr] at e
  have h2r : 2 * r ≠ 0 := by positivity
  refine mul_left_cancel₀ h2r ?_
  linear_combination -e

/-- s > 0 では、動径の方程式とその微分がすべて成り立つ -/
theorem rad_of (hs : 0 < s) : (J s).Rad al s := by
  have key : ∀ {P : ℝ → Prop}, (∀ r, 0 < r → P (r ^ 2)) → ∀ t, 0 < t → P t := by
    intro P hP t ht
    have := hP (√t) (Real.sqrt_pos.mpr ht)
    rwa [Real.sq_sqrt ht.le] at this
  have e1 := key (P := fun t => 3 * M t + 2 * t * M1 t = al * (J t).E t) fun r hr => base C R dU dH dM dS hr
  have e2 := key (P := fun t => 2 * S1 t = al * (S t * (2 * (J t).p t ^ 2 + (J t).g t ^ 2)))
    fun r hr => base_S C R dU dH dM dS hr
  have e3 := key (P := fun t => S t * (J t).n t * (J t).p t + 2 * t * (J t).u1 t
    = S t * (-((1 - t * U t) * U t * (2 - t * U t)) + t * (1 - t * U t) * H t ^ 2))
    fun r hr => base_Y C R dU dH dM dS hr
  have e4 := key (P := fun t => S t * (J t).n t * (J t).g t
      + t * (S1 t * (J t).n t * (J t).g t + S t * (J t).n1 t * (J t).g t + S t * (J t).n t * (J t).g1 t)
      = S t * (1 - t * U t) ^ 2 * H t) fun r hr => base_H C R dU dH dM dS hr
  have hs0 := hs.le
  have nb : Ici (0 : ℝ) ∈ 𝓝 s := Ici_mem_nhds hs
  refine ⟨e1 s hs, ?_, e2 s hs, ?_, e3 s hs, e4 s hs⟩
  · have a := (((dM.d0 s hs0).const_mul 3).add (((d_id s).const_mul 2).mul (dM.d1 s hs0))).hasDerivAt nb
    have b := ((d_E (S := S) (S1 := S1) (S2 := S2) dU dH dM hs0).const_mul al).hasDerivAt nb
    have c := b.congr_of_eventuallyEq (f₁ := fun t => 3 * M t + 2 * t * M1 t) (by
      filter_upwards [Ioi_mem_nhds hs] with t ht using e1 t ht)
    have e := a.unique c
    rw [← e]; simp only [jt]; ring
  · have p := d_p (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dU hs0
    have g := d_g (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dH hs0
    have a := ((dS.d1 s hs0).const_mul 2).hasDerivAt nb
    have b := (((dS.d0 s hs0).mul (((p.pow 2).const_mul 2).add (g.pow 2))).const_mul al).hasDerivAt nb
    have c := b.congr_of_eventuallyEq (f₁ := fun t => 2 * S1 t) (by
      filter_upwards [Ioi_mem_nhds hs] with t ht using e2 t ht)
    have e := a.unique c
    show 2 * S2 s = al * (S1 s * (2 * (J s).p s ^ 2 + (J s).g s ^ 2)
      + S s * (4 * (J s).p s * (J s).p1 s + 2 * (J s).g s * (J s).g1 s))
    rw [e]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

end rad

/-! ### 中心まで延ばす -/

/-- [0, ∞) で連続で、s > 0 で 0 なら、s = 0 でも 0 -/
theorem ext0 {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (h : ∀ s, 0 < s → F s = 0) : ∀ s, 0 ≤ s → F s = 0 := by
  intro s hs
  rcases eq_or_lt_of_le hs with e | e
  · subst e
    have a : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hF 0 left_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have b : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).symm
    exact tendsto_nhds_unique a b
  · exact h s e

set_option maxHeartbeats 4000000

/-- 五つの係数は、すべての s ≥ 0 で 0(中心も含む) -/
theorem coef_zero (C : SmoothCentre W h m σ U H M S) (R : RadialEYMH al W W' h h' m σ)
    (dU : D2 U U1 U2) (dH : D2 H H1 H2) (dM : D2 M M1 M2) (dS : D2 S S1 S2) (hs : 0 ≤ s) :
    (J s).cY s = 0 ∧ (J s).cH s = 0 ∧ (J s).cA al s ((J s).n s)⁻¹ (S s)⁻¹ = 0
      ∧ (J s).cB al s ((J s).n s)⁻¹ (S s)⁻¹ = 0 ∧ (J s).c0 al s ((J s).n s)⁻¹ (S s)⁻¹ = 0 := by
  have np : ∀ t, 0 ≤ t → (J t).n t ≠ 0 := fun t ht => (C.np t ht).ne'
  have Sp : ∀ t, 0 ≤ t → S t ≠ 0 := fun t ht => (C.S0 t ht).ne'
  have Z := fun t (ht : 0 < t) => Jet.all_zero ht (np t ht.le) (Sp t ht.le) (rad_of C R dU dH dM dS ht)
  have u0 := dU.c0
  have u1 := dU.c1
  have u2 := dU.c2
  have h0 := dH.c0
  have h1 := dH.c1
  have h2 := dH.c2
  have m0 := dM.c0
  have m1 := dM.c1
  have m2 := dM.c2
  have s0 := dS.c0
  have s1 := dS.c1
  have s2 := dS.c2
  have i : ContinuousOn (fun t : ℝ => t) (Ici 0) := continuousOn_id
  have cn : ContinuousOn (fun t => (J t).n t) (Ici 0) := by
    simp only [Jet.n, jt]; exact continuousOn_const.sub ((continuousOn_const.mul i).mul m0)
  obtain ⟨K, eK⟩ : ∃ K, K = fun t => ((J t).n t)⁻¹ := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ K, K = fun t => (S t)⁻¹ := ⟨_, rfl⟩
  have cK : ContinuousOn K (Ici 0) := by rw [eK]; exact cn.inv₀ np
  have cL : ContinuousOn L (Ici 0) := by rw [eL]; exact s0.inv₀ Sp
  refine ⟨ext0 (F := fun t => (J t).cY t) ?_ (fun t ht => (Z t ht).1) s hs,
    ext0 (F := fun t => (J t).cH t) ?_ (fun t ht => (Z t ht).2.1) s hs,
    ext0 (F := fun t => (J t).cA al t ((J t).n t)⁻¹ (S t)⁻¹) ?_ (fun t ht => (Z t ht).2.2.1) s hs,
    ext0 (F := fun t => (J t).cB al t ((J t).n t)⁻¹ (S t)⁻¹) ?_ (fun t ht => (Z t ht).2.2.2.1) s hs,
    ext0 (F := fun t => (J t).c0 al t ((J t).n t)⁻¹ (S t)⁻¹) ?_ (fun t ht => (Z t ht).2.2.2.2) s hs⟩
  · simp only [Jet.cY, Jet.u1, Jet.v, Jet.q, Jet.A, Jet.n, Jet.n1, Jet.p, Jet.p1, jt]
    fun_prop
  · simp only [Jet.cH, Jet.ah1, Jet.bh, Jet.bh1, Jet.A, Jet.B, Jet.w1, Jet.g, Jet.g1, jt]
    fun_prop
  · have e : (fun t => (J t).cA al t ((J t).n t)⁻¹ (S t)⁻¹) = fun t => (J t).cA al t (K t) (L t) := by rw [eK, eL]
    rw [e]
    simp only [Jet.cA, Jet.a, Jet.c, Jet.fa, Jet.fb, Jet.ft, Jet.q, Jet.A, Jet.n, Jet.n1, Jet.p, jt]
    fun_prop
  · have e : (fun t => (J t).cB al t ((J t).n t)⁻¹ (S t)⁻¹) = fun t => (J t).cB al t (K t) (L t) := by rw [eK, eL]
    rw [e]
    simp only [Jet.cB, Jet.a, Jet.a1, Jet.c, Jet.fa, Jet.fb, Jet.ft, Jet.q, Jet.A, Jet.B, Jet.n, Jet.n1, Jet.n2, Jet.p, jt]
    fun_prop
  · have e : (fun t => (J t).c0 al t ((J t).n t)⁻¹ (S t)⁻¹) = fun t => (J t).c0 al t (K t) (L t) := by rw [eK, eL]
    rw [e]
    simp only [Jet.c0, Jet.a, Jet.b, Jet.b1, Jet.c, Jet.T, Jet.T1, Jet.T2, Jet.fa, Jet.fb, Jet.ft, Jet.q, Jet.n, Jet.n1,
      Jet.n2, Jet.p, jt]
    fun_prop

end

end CFT.MonopoleCartesian
