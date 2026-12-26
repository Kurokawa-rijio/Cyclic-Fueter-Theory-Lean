/-
  球面の Dirac 作用素の、係数を少し変えたときの隙間（VII.4 の道具）。

  Σ‖D_jf‖² = ‖Γf‖² + (N − 2)⟨f, Γf⟩（`sum_D_sq`）から、回転の生成子の大きさは ‖Kf‖ と ‖f‖ で押さえられる。
  定理：作用素 ½h + rs c が K = (N − 1)/2 + rs(½) に近く、χ が co s・ν co s にほぼ直交するなら、
  ‖(½h + rs c)χ‖ ≥ g‖χ‖（g は (N + 1)/2 より小さい任意の数、`gap_near`）。
-/
import CFT.Foundations.SphereGap

namespace CFT.SphereCalc

open Finset Metric CFT.EllipsoidDirac

namespace SV

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Nontrivial (Eu N)]
  {γ : Eu N →L[ℝ] S →L[ℝ] S}

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem inner_mulF (a : Eu N → ℝ) (ha : Sm a) (f g : SV N S) : ⟪mulF a ha f, g⟫ = ⟪f, mulF a ha g⟫ := ip_mulF a ha f g

theorem inner_U (j : Fin N) (f g : SV N S) : ⟪U j f, g⟫ = ⟪f, U j g⟫ := ip_U j f g

/-- 補題（軽）：|a| ≤ c なら ‖af‖ ≤ c‖f‖ -/
theorem norm_mulF {a : Eu N → ℝ} (ha : Sm a) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w : sphere (0 : Eu N) 1, |a w| ≤ c) (f : SV N S) :
    ‖mulF a ha f‖ ≤ c * ‖f‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, norm_sq, norm_sq]
  unfold ip
  rw [← MeasureTheory.integral_mul_left]
  refine MeasureTheory.integral_mono (ip_int _ _) ((ip_int f f).const_mul _) fun w => ?_
  simp only [mulF_at, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ real_inner_self_nonneg
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left (abs_nonneg _) (h w) 2

theorem abs_u (j : Fin N) (w : sphere (0 : Eu N) 1) : |u j w| ≤ 1 := by
  have h := sum_u_sq (sph_ne w)
  have h1 : u j (w : Eu N) * u j (w : Eu N) ≤ 1 := by
    refine le_trans ?_ h.le
    exact single_le_sum (f := fun j => u j (w : Eu N) * u j (w : Eu N)) (fun i _ => mul_self_nonneg _) (mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.mpr h1

theorem norm_U (j : Fin N) (f : SV N S) : ‖U j f‖ ≤ ‖f‖ := by
  have := norm_mulF (Sm.u j) zero_le_one (abs_u j) f
  rwa [one_mul] at this

theorem norm_G (hγ : IsCliff γ) (j : Fin N) (f : SV N S) : ‖G γ j f‖ = ‖f‖ := by
  have h : ‖G γ j f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_G hγ, G_sq hγ]
  exact (sq_eq_sq (norm_nonneg _) (norm_nonneg _)).mp h

/-- 定理（中）：Σ‖D_jf‖² = ‖Γf‖² + (N − 2)⟨f, Γf⟩ -/
theorem sum_D_sq (hγ : IsCliff γ) (f : SV N S) : ∑ j, ‖D j f‖ ^ 2 = ‖Gam γ f‖ ^ 2 + ((N : ℝ) - 2) * ⟪f, Gam γ f⟫ := by
  have h1 : ∀ j : Fin N, ‖D j f‖ ^ 2 = ((N : ℝ) - 1) * ⟪f, U j (D j f)⟫ - ⟪f, D j (D j f)⟫ := fun j => by
    have := ip_D j f (D j f)
    rw [norm_sq, inner_def, inner_def, ← ip_U]
    linarith
  simp only [h1, sum_sub_distrib]
  rw [← mul_sum, ← inner_sum, ← inner_sum, sum_U_D, inner_zero_right, mul_zero, zero_sub, ← inner_neg_right, ← Gam_sq hγ,
    inner_add_right, real_inner_smul_right, ← Gam_symm hγ, real_inner_self_eq_norm_sq]

/-- 定理（中）：回転の生成子の大きさは ‖Kf‖ と ‖f‖ で押さえられる -/
theorem norm_Rot (hγ : IsCliff γ) (hN : 2 ≤ N) (k j : Fin N) (f : SV N S) :
    ‖Rot k j f‖ ≤ 2 * ‖Kr γ f‖ + 4 * N * ‖f‖ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : ∀ i : Fin N, ‖D i f‖ ≤ ‖Gam γ f‖ + N * ‖f‖ := fun i => by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h1 : ‖D i f‖ ^ 2 ≤ ∑ j, ‖D j f‖ ^ 2 := single_le_sum (f := fun j => ‖D j f‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [sum_D_sq hγ] at h1
    have h2 : ((N : ℝ) - 2) * ⟪f, Gam γ f⟫ ≤ ((N : ℝ) - 2) * (‖f‖ * ‖Gam γ f‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by linarith)
    have h3 : 0 ≤ ‖f‖ * ‖Gam γ f‖ := by positivity
    nlinarith [sq_nonneg (N * ‖f‖), mul_nonneg (show (0 : ℝ) ≤ N by linarith) h3]
  have hG : ‖Gam γ f‖ ≤ ‖Kr γ f‖ + N * ‖f‖ := by
    have e : Gam γ f = Kr γ f - (((N : ℝ) - 1) / 2) • f := by rw [Kr_apply, add_sub_cancel_right]
    have := norm_sub_le (Kr γ f) ((((N : ℝ) - 1) / 2) • f)
    rw [← e, norm_smul, Real.norm_of_nonneg (by linarith)] at this
    have h1 : ((N : ℝ) - 1) / 2 * ‖f‖ ≤ N * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)
    linarith
  have h1 := (norm_U k (D j f)).trans (hD j)
  have h2 := (norm_U j (D k f)).trans (hD k)
  have h3 := norm_sub_le (U k (D j f)) (U j (D k f))
  rw [Rot_apply]
  linarith

theorem rs_sub (c c' : Fin N → Fin N → ℝ) (f : SV N S) : rs γ c f - rs γ c' f = rs γ (fun k j => c k j - c' k j) f := by
  rw [rs_apply, rs_apply, rs_apply]
  simp only [sub_smul, sum_sub_distrib]
  abel

/-- 補題（中）：係数が小さい rs の評価 -/
theorem norm_rs (hγ : IsCliff γ) {c : Fin N → Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hc : ∀ k j, |c k j| ≤ δ) {f : SV N S} {R : ℝ}
    (hR : ∀ k j, ‖Rot k j f‖ ≤ R) : ‖rs γ c f‖ ≤ N * (N * (δ * R)) := by
  rw [rs_apply, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin N, ‖∑ j, c k j • G γ k (G γ j (Rot k j f))‖ ≤ ∑ _k : Fin N, (N * (δ * R)) := by
        refine sum_le_sum fun k _ => (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin N, ‖c k j • G γ k (G γ j (Rot k j f))‖ ≤ ∑ _j : Fin N, δ * R := by
              refine sum_le_sum fun j _ => ?_
              rw [norm_smul, norm_G hγ, norm_G hγ, Real.norm_eq_abs]
              exact mul_le_mul (hc k j) (hR k j) (norm_nonneg _) hδ
          _ = N * (δ * R) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = N * (N * (δ * R)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 固有値 ±(N − 1)/2 の空間 E = {co s + ν co s'}（定義） -/
noncomputable def E0 (γ : Eu N →L[ℝ] S →L[ℝ] S) : Submodule ℝ (SV N S) :=
  LinearMap.range (co ∘ₗ LinearMap.fst ℝ S S + cu γ ∘ₗ co ∘ₗ LinearMap.snd ℝ S S)

theorem mem_E0 {f : SV N S} : f ∈ E0 γ ↔ ∃ s s' : S, co s + cu γ (co s') = f :=
  ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨s, s', h⟩ => ⟨(s, s'), h⟩⟩

theorem Kr_E0 (hγ : IsCliff γ) {f : SV N S} (hf : f ∈ E0 γ) : Kr γ f ∈ E0 γ := by
  obtain ⟨s, s', rfl⟩ := mem_E0.mp hf
  refine mem_E0.mpr ⟨(((N : ℝ) - 1) / 2) • s, -(((N : ℝ) - 1) / 2) • s', ?_⟩
  rw [Kr_apply, map_add, Gam_co, Gam_cu_co hγ]
  simp only [_root_.map_smul]
  module

instance [FiniteDimensional ℝ S] : FiniteDimensional ℝ (E0 (N := N) γ) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range _))

/-- 補題（中）：E にほぼ直交する χ についての隙間 -/
theorem gap_almost [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) {χ : SV N S} {δ : ℝ}
    (h : ∀ e ∈ E0 γ, |⟪χ, e⟫| ≤ δ * ‖χ‖ * ‖e‖) (hδ : 0 ≤ δ) : ((N : ℝ) + 1) / 2 * ((1 - δ) * ‖χ‖) ≤ ‖Kr γ χ‖ := by
  let p : SV N S := orthogonalProjection (E0 γ) χ
  have hp : p ∈ E0 γ := (orthogonalProjection (E0 γ) χ).2
  have orth : ∀ v ∈ E0 γ, ⟪χ - p, v⟫ = 0 := fun v hv => orthogonalProjection_inner_eq_zero χ v hv
  have c1 : ∀ s, co s ∈ E0 (N := N) γ := fun s => mem_E0.mpr ⟨s, 0, by simp⟩
  have c2 : ∀ s, cu γ (co s) ∈ E0 (N := N) γ := fun s => mem_E0.mpr ⟨0, s, by simp⟩
  have g1 := gap hγ hN (χ := χ - p) (fun s => orth _ (c1 s)) fun s => orth _ (c2 s)
  have np : ‖p‖ ≤ δ * ‖χ‖ := by
    have e : ‖p‖ ^ 2 = ⟪χ, p⟫ := by
      have := orth p hp
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at this
      linarith
    have h1 := (le_abs_self _).trans (h p hp)
    rw [← e] at h1
    rcases (norm_nonneg p).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  have g2 : ‖Kr γ (χ - p)‖ ≤ ‖Kr γ χ‖ := by
    have o : ⟪Kr γ (χ - p), Kr γ p⟫ = 0 := by
      rw [Kr_symm hγ]
      exact orth _ (Kr_E0 hγ (Kr_E0 hγ hp))
    have e : Kr γ χ = Kr γ (χ - p) + Kr γ p := by rw [← map_add, sub_add_cancel]
    have : ‖Kr γ χ‖ ^ 2 = ‖Kr γ (χ - p)‖ ^ 2 + ‖Kr γ p‖ ^ 2 := by
      rw [e, @norm_add_sq_real, o]
      ring
    exact (abs_le_of_sq_le_sq' (by rw [this]; linarith [sq_nonneg ‖Kr γ p‖]) (norm_nonneg _)).2
  have g3 : (1 - δ) * ‖χ‖ ≤ ‖χ - p‖ := by
    have := norm_sub_norm_le χ p
    linarith
  calc ((N : ℝ) + 1) / 2 * ((1 - δ) * ‖χ‖) ≤ ((N : ℝ) + 1) / 2 * ‖χ - p‖ := mul_le_mul_of_nonneg_left g3 (by positivity)
    _ ≤ ‖Kr γ χ‖ := g1.trans g2

/-- ½h + rs c（定義） -/
noncomputable def KW (γ : Eu N →L[ℝ] S →L[ℝ] S) (h : Eu N → ℝ) (hh : Sm h) (c : Fin N → Fin N → ℝ) : SV N S →ₗ[ℝ] SV N S :=
  (1 / 2 : ℝ) • mulF h hh + rs γ c

theorem KW_apply (h : Eu N → ℝ) (hh : Sm h) (c : Fin N → Fin N → ℝ) (f : SV N S) :
    KW γ h hh c f = (1 / 2 : ℝ) • mulF h hh f + rs γ c f := rfl

theorem KW_symm (hγ : IsCliff γ) (h : Eu N → ℝ) (hh : Sm h) {c : Fin N → Fin N → ℝ} (hc : ∀ k j, c k j = c j k) (f g : SV N S) :
    ⟪KW γ h hh c f, g⟫ = ⟪f, KW γ h hh c g⟫ := by
  rw [KW_apply, KW_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_mulF, rs_symm hγ hc]

/-- 補題（中）：½h + rs c と K の差 -/
theorem KW_sub (hγ : IsCliff γ) (hN : 2 ≤ N) {h : Eu N → ℝ} (hh : Sm h) {c : Fin N → Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ w : sphere (0 : Eu N) 1, |h w - ((N : ℝ) - 1)| ≤ δ) (h2 : ∀ k j, |c k j - 1 / 2| ≤ δ) (f : SV N S) :
    ‖KW γ h hh c f - Kr γ f‖ ≤ δ * (2 * N ^ 2 * ‖Kr γ f‖ + (1 + 4 * N ^ 3) * ‖f‖) := by
  have e : KW γ h hh c f - Kr γ f = (1 / 2 : ℝ) • mulF (fun x => h x + -((N : ℝ) - 1)) (hh.add (Sm.const _)) f
      + rs γ (fun k j => c k j - 1 / 2) f := by
    have e1 : mulF (fun x => h x + -((N : ℝ) - 1)) (hh.add (Sm.const _)) f = mulF h hh f - ((N : ℝ) - 1) • f := ext' fun w => by
      rw [mulF_at, sub_at, mulF_at, smul_at]
      module
    rw [← rs_sub, ← Gam_rs hγ, KW_apply, Kr_apply, e1]
    module
  have b1 : ‖(1 / 2 : ℝ) • mulF (fun x => h x + -((N : ℝ) - 1)) (hh.add (Sm.const _)) f‖ ≤ δ * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_mulF (hh.add (Sm.const (-((N : ℝ) - 1)))) hδ (fun w => by rw [← sub_eq_add_neg]; exact h1 w) f
    have h0 := norm_nonneg (mulF (fun x => h x + -((N : ℝ) - 1)) (hh.add (Sm.const _)) f)
    linarith
  have b2 := norm_rs hγ hδ h2 fun k j => norm_Rot hγ hN k j f
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- 定理（中・主）：係数が球に近いときの隙間。g < (N + 1)/2 なら、δ > 0 があって、δ 以内の h・c と、δ 以内で E に直交する χ について
    ‖(½h + rs c)χ‖ ≥ g‖χ‖ -/
theorem gap_near [FiniteDimensional ℝ S] (hγ : IsCliff γ) (hN : 2 ≤ N) {g : ℝ} (hg : g < ((N : ℝ) + 1) / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (h : Eu N → ℝ) (hh : Sm h) (c : Fin N → Fin N → ℝ) (χ : SV N S),
      (∀ w : sphere (0 : Eu N) 1, |h w - ((N : ℝ) - 1)| ≤ δ) → (∀ k j, |c k j - 1 / 2| ≤ δ) →
      (∀ e ∈ E0 γ, |⟪χ, e⟫| ≤ δ * ‖χ‖ * ‖e‖) → g * ‖χ‖ ≤ ‖KW γ h hh c χ‖ := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set g0 : ℝ := ((N : ℝ) + 1) / 2
  have hg0 : 0 < g0 := by positivity
  set M : ℝ := g0 * (2 * N ^ 2 + 1) + (1 + 4 * N ^ 3)
  have hM : 0 < M := by positivity
  have hgg : 0 < g0 - g := by linarith
  refine ⟨min ((g0 - g) / M) (1 / (2 * N ^ 2)), by positivity, fun h hh c χ h1 h2 h3 => ?_⟩
  set δ := min ((g0 - g) / M) (1 / (2 * (N : ℝ) ^ 2))
  have hδ : 0 ≤ δ := by positivity
  have d1 : δ * M ≤ g0 - g := (le_div_iff₀ hM).mp (min_le_left _ _)
  have d2 : δ * (2 * N ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have k1 := KW_sub hγ hN hh hδ h1 h2 χ
  have k2 := gap_almost hγ hN h3 hδ
  have k3 := norm_sub_norm_le (Kr γ χ) (KW γ h hh c χ)
  rw [norm_sub_rev] at k3
  have k4 : (1 - δ * (2 * N ^ 2)) * (g0 * ((1 - δ) * ‖χ‖)) ≤ (1 - δ * (2 * N ^ 2)) * ‖Kr γ χ‖ :=
    mul_le_mul_of_nonneg_left k2 (by linarith)
  have k5 : g * ‖χ‖ ≤ (g0 - δ * M) * ‖χ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have k6 : (1 - δ * (2 * N ^ 2)) * (g0 * ((1 - δ) * ‖χ‖)) - δ * ((1 + 4 * N ^ 3) * ‖χ‖)
      = (g0 - δ * M) * ‖χ‖ + δ * (2 * N ^ 2) * δ * g0 * ‖χ‖ := by
    simp only [M]
    ring
  have k7 : 0 ≤ δ * (2 * N ^ 2) * δ * g0 * ‖χ‖ := by positivity
  linarith

end SV

end CFT.SphereCalc
