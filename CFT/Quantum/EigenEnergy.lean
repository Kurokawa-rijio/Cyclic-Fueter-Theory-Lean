/-
  固有関数の展開の部分和は、エネルギーでも収束する（VI.8-B の道具）。

  g は C² 級で、g・g′・g″ が Ce^{−|f|} 以下。v = g − Σ_{i∈s}c_iχ_i として
  Q(v) = ∫(ε²v′² + Vv²) = ∫v·h_fg ≤ ‖v‖‖h_fg‖ → 0（`energy_tail`）。
-/
import CFT.Quantum.EigenSystem

namespace CFT.ModEnergy

open MeasureTheory Set Filter Topology CFT.LinearOde

/-- C² 級で、微分も含めて Ce^{−|f|} 以下の関数（定義） -/
structure Nice (C : ℝ) (g g1 g2 : ℝ → ℝ) : Prop where
  C0 : 0 ≤ C
  d0 : ∀ f, HasDerivAt g (g1 f) f
  d1 : ∀ f, HasDerivAt g1 (g2 f) f
  c2 : Continuous g2
  b0 : ∀ f, |g f| ≤ C * Real.exp (-|f|)
  b1 : ∀ f, |g1 f| ≤ C * Real.exp (-|f|)
  b2 : ∀ f, |g2 f| ≤ C * Real.exp (-|f|)

/-- 時間によらない関数の類 -/
def De (j : ℕ) (F : ℝ → ℝ) : Prop := Dm univ j fun _ f => F f

theorem De.of {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ f, |F f| ≤ C * Real.exp (-|f|)) : De 1 F := Dm.wave hC fun _ => h

/-- 連続で類 2 なら可積分、無限遠で 0 -/
theorem De.int {F : ℝ → ℝ} (h : De 2 F) (hc : Continuous F) : Integrable F := by
  obtain ⟨K, -, hK⟩ := h.two
  exact int_of_bound hc.aestronglyMeasurable (hK 0 (mem_univ _))

theorem De.lim {F : ℝ → ℝ} (h : De 2 F) : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := h.two
  exact ⟨squeeze_zero_norm (hK 0 (mem_univ _)) (by simpa using exp_abs_top.const_mul K),
    squeeze_zero_norm (hK 0 (mem_univ _)) (by simpa using exp_abs_bot.const_mul K)⟩

theorem De.mul11 {F G : ℝ → ℝ} (h : De 1 F) (h' : De 1 G) : De 2 fun f => F f * G f := h.mul h'
theorem De.V2 {F : ℝ → ℝ} (h : De 2 F) : De 2 fun f => V f * F f := Dm.V.cmul h

theorem V_cont : Continuous V := by unfold V; fun_prop

variable {ε C : ℝ} {ι : Type} {g g1 g2 : ℝ → ℝ}

/-- 部分和 Σ c_iχ_i（定義） -/
noncomputable def Eig.ps (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) (f : ℝ) : ℝ := ∑ i ∈ s, c i * B.χ i f
noncomputable def Eig.ps1 (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) (f : ℝ) : ℝ := ∑ i ∈ s, c i * B.χ1 i f

theorem Eig.ps_deriv (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) (f : ℝ) : HasDerivAt (B.ps c s) (B.ps1 c s f) f :=
  HasDerivAt.sum fun i _ => (B.d0 i f).const_mul (c i)

theorem Eig.ps1_deriv (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) (f : ℝ) :
    HasDerivAt (B.ps1 c s) ((V f * B.ps c s f - B.ps (fun i => B.E i * c i) s f) / ε ^ 2) f := by
  refine (HasDerivAt.sum fun i _ => (B.d1 i f).const_mul (c i)).congr_deriv ?_
  unfold Eig.ps
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Eig.ps_bound (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) (f : ℝ) :
    |B.ps c s f| ≤ (∑ i ∈ s, |c i| * B.D i) * Real.exp (-|f|) ∧ |B.ps1 c s f| ≤ (∑ i ∈ s, |c i| * B.D i) * Real.exp (-|f|) := by
  unfold Eig.ps Eig.ps1
  constructor
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.b0 i f) (abs_nonneg _)
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.b1 i f) (abs_nonneg _)

theorem Eig.ps_cont (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) : Continuous (B.ps c s) ∧ Continuous (B.ps1 c s) :=
  ⟨continuous_iff_continuousAt.2 fun f => (B.ps_deriv c s f).continuousAt, continuous_iff_continuousAt.2 fun f => (B.ps1_deriv c s f).continuousAt⟩

theorem Eig.sum0 (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) : 0 ≤ ∑ i ∈ s, |c i| * B.D i := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (B.D0 i)

theorem Eig.ps_de (B : Eig ε ι) (c : ι → ℝ) (s : Finset ι) : De 1 (B.ps c s) ∧ De 1 (B.ps1 c s) :=
  ⟨De.of (B.sum0 c s) fun f => (B.ps_bound c s f).1, De.of (B.sum0 c s) fun f => (B.ps_bound c s f).2⟩

/-- 正規直交性（関数の積分の形） -/
theorem Eig.orth_int (B : Eig ε ι) [DecidableEq ι] (i j : ι) : ∫ f, B.χ i f * B.χ j f = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 B.orth i j
  rw [← h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [B.ae i, B.ae j] with f h1 h2
  rw [rin, h1, h2]

/-- 補題（中）：残り v = g − Σ_{i∈s}c_iχ_i は、s の中の χ_j と直交する -/
theorem Eig.res_orth (B : Eig ε ι) (hg : Nice C g g1 g2) (s : Finset ι) {j : ι} (hj : j ∈ s) :
    ∫ f, B.χ j f * (g f - B.ps (B.co g) s f) = 0 := by
  classical
  have dχ : ∀ i, De 1 (B.χ i) := fun i => De.of (B.D0 i) (B.b0 i)
  have cg : Continuous g := continuous_iff_continuousAt.2 fun f => (hg.d0 f).continuousAt
  have i1 : Integrable fun f => B.χ j f * g f := ((dχ j).mul11 (De.of hg.C0 hg.b0)).int ((B.cont j).mul cg)
  have i2 : ∀ i, Integrable fun f => B.co g i * (B.χ j f * B.χ i f) := fun i => (((dχ j).mul11 (dχ i)).int ((B.cont j).mul (B.cont i))).const_mul _
  have e : ∀ f, B.χ j f * (g f - B.ps (B.co g) s f) = B.χ j f * g f - ∑ i ∈ s, B.co g i * (B.χ j f * B.χ i f) := fun f => by
    unfold Eig.ps
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub i1 (integrable_finset_sum _ fun i _ => i2 i), integral_finset_sum _ fun i _ => i2 i]
  simp only [integral_mul_left, B.orth_int, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hj, if_true]
  exact sub_self _

end CFT.ModEnergy
