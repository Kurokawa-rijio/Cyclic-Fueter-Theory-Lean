/-
  波束の族 ψ_η と、作用素をかけた族 T_bψ_η（VI.8-B の道具）。

  どちらも、η によらない A·e^{−|x|−|f|} で押さえられる（`psi_fam`・`op_fam`）。
  T_b と η の積分は交換できる（`op_sup`）：T_b(∫ψ_ηdη) = ∫T_bψ_ηdη。
-/
import CFT.Quantum.PacketOverlap

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε R : ℝ} {ι : Type}

/-- 共通の評価 e^{−|x|−|f|}（定義） -/
noncomputable def ee (q : ℝ × ℝ) : ℝ := Real.exp (-|q.1|) * Real.exp (-|q.2|)

theorem ee_pos (q : ℝ × ℝ) : 0 < ee q := by unfold ee; positivity
theorem ee_cont : Continuous ee := by unfold ee; fun_prop
theorem ee_le (q : ℝ × ℝ) : ee q ≤ 1 := by
  unfold ee
  rw [← Real.exp_add]
  exact Real.exp_le_one_iff.2 (by linarith [abs_nonneg q.1, abs_nonneg q.2])
theorem ee_int : Integrable ee := CFT.ModEnergy.exp_abs_int.prod_mul CFT.ModEnergy.exp_abs_int
theorem ee_sq (A : ℝ) : Integrable fun q => (A * ee q) ^ 2 := by
  refine Integrable.mono' (ee_int.const_mul (A ^ 2)) ((continuous_const.mul ee_cont).pow 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [ee_pos q, ee_le q]) (sq_nonneg A)

/-- 補題（中）：平行移動 -/
theorem ee_shift (q : ℝ × ℝ) (a b : ℝ) : ee (q.1 + a, q.2 + b) ≤ Real.exp (|a| + |b|) * ee q := by
  unfold ee
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_sub_abs_le_abs_sub q.1 (-a)
  have h2 := abs_sub_abs_le_abs_sub q.2 (-b)
  rw [abs_neg, sub_neg_eq_add] at h1 h2
  simp only
  linarith

/-- 連続で一様に押さえられた族（定義） -/
structure CF (A : ℝ) (ψ : ℝ → ℝ × ℝ → ℂ) : Prop where
  A0 : 0 ≤ A
  c : Continuous (uncurry ψ)
  b : ∀ η q, ‖ψ η q‖ ≤ A * ee q

variable {A : ℝ} {ψ : ℝ → ℝ × ℝ → ℂ}

theorem CF.fam (h : CF A ψ) : Fam volume (fun q => A * ee q) ψ := ⟨h.c.stronglyMeasurable, h.b, ee_sq A⟩
theorem CF.nn (h : CF A ψ) (q : ℝ × ℝ) : 0 ≤ A * ee q := mul_nonneg h.A0 (ee_pos q).le

section cont
attribute [local irreducible] ck zc cexp

theorem Xw_cont2 (ε R : ℝ) : Continuous fun p : ℝ × ℝ => Xw ε R p.2 p.1 := by
  show Continuous fun p : ℝ × ℝ => (Nx ε R : ℂ) * ck ε (zc (R / 2) p.2) p.1
  exact continuous_const.mul (hk_cont ε (R / 2))

theorem gm_cont (S : Eig ε ι) (α β : ι → ℝ) (i : ι) : Continuous (gm S α β i) := by
  show Continuous fun η : ℝ => ((α i : ℂ) + β i * I) * cexp ((nu ε S.E i * η : ℝ) * I)
  exact continuous_const.mul (Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))

theorem uw_cont2 (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : Continuous fun p : ℝ × ℝ => uw S s α β p.2 p.1 := by
  simp only [uw_eq]
  exact continuous_finset_sum _ fun i _ => ((gm_cont S α β i).comp continuous_snd).mul (continuous_ofReal.comp ((S.cont i).comp continuous_fst))

end cont

section cf
attribute [local irreducible] Xw uw

theorem psi_cont (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : Continuous (uncurry (psi R S s α β)) := by
  show Continuous fun p : ℝ × (ℝ × ℝ) => Xw ε R p.1 p.2.1 * uw S s α β p.1 p.2.2
  have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => Xw ε R p.1 p.2.1 := (Xw_cont2 ε R).comp ((continuous_fst.comp continuous_snd).prod_mk continuous_fst)
  have h2 : Continuous fun p : ℝ × (ℝ × ℝ) => uw S s α β p.1 p.2.2 := (uw_cont2 S s α β).comp ((continuous_snd.comp continuous_snd).prod_mk continuous_fst)
  exact h1.mul h2

end cf

/-- 定理（中）：積の波束は連続で一様に押さえられている -/
theorem psi_cf (hε : 0 < ε) (hR : 0 ≤ R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) : ∃ A, CF A (psi R S s α β) := by
  have hs := finite_small s S.E α β S.χ S.χ1 (ε := ε) S.D0 (fun i _ => S.b0 i) (fun i _ => S.b1 i)
  set C := ∑ i ∈ s, (1 + |S.E i|) * (|α i| + |β i|) * S.D i
  have C0 : 0 ≤ C := hs.C0
  have G0 := (gN_pos hε).le
  refine ⟨2 * (gN ε * Real.exp (2 * ε + 2 * R)) * (2 * C), by positivity, psi_cont S s α β, fun η q => ?_⟩
  · unfold psi ee
    rw [norm_mul]
    have b1 := Xw_le hε hR η q.1
    have b2 : ‖uw S s α β η q.2‖ ≤ 2 * C * Real.exp (-|q.2|) := by
      have := cx_le (hs.a η q.2) (hs.b η q.2)
      unfold uw
      linarith
    have := mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    linarith

variable {M L Y : ℝ} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

/-- 補題（中）：作用素の中の被積分関数の評価 -/
theorem op_in (hb : Sym M L b) (h : CF A ψ) (hε : 0 < ε) {y : ℝ × ℝ} (hy : y ∈ Box Y) (η : ℝ) (q : ℝ × ℝ) :
    ‖b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * ψ η (q.1 + ε * y.1, q.2 + ε * y.2)‖ ≤ M * (A * (Real.exp (ε * (2 * Y)) * ee q)) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
  obtain ⟨y1, y2⟩ := Box_abs hy
  rw [norm_mul]
  refine mul_le_mul (hb.bd _) ((h.b η _).trans (mul_le_mul_of_nonneg_left ((ee_shift q _ _).trans ?_) h.A0)) (norm_nonneg _) M0
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ee_pos q).le
  rw [abs_mul, abs_mul, _root_.abs_of_pos hε, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

theorem in_cont (hb : Sym M L b) (h : CF A ψ) (ε : ℝ) :
    Continuous fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => b ((p.1.2.1 + ε / 2 * p.2.1, p.1.2.2 + ε / 2 * p.2.2), p.2) * ψ p.1.1 (p.1.2.1 + ε * p.2.1, p.1.2.2 + ε * p.2.2) := by
  have h1 := hb.c
  have h2 : Continuous fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => ψ p.1.1 (p.1.2.1 + ε * p.2.1, p.1.2.2 + ε * p.2.2) :=
    h.c.comp (by fun_prop : Continuous fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => (p.1.1, (p.1.2.1 + ε * p.2.1, p.1.2.2 + ε * p.2.2)))
  exact (h1.comp (by fun_prop)).mul h2

/-- 定理（中）：作用素をかけた族 -/
theorem op_fam (hb : Sym M L b) (h : CF A ψ) (hε : 0 < ε) :
    Fam volume (fun q => mB Y * M * A * Real.exp (ε * (2 * Y)) * ee q) fun η => opT ε Y b (ψ η) := by
  refine ⟨?_, fun η q => ?_, ee_sq _⟩
  · have := (in_cont hb h ε).stronglyMeasurable
    exact this.integral_prod_right (ν := volume.restrict (Box Y)) (f := fun (p : ℝ × (ℝ × ℝ)) (y : ℝ × ℝ) => b ((p.2.1 + ε / 2 * y.1, p.2.2 + ε / 2 * y.2), y) * ψ p.1 (p.2.1 + ε * y.1, p.2.2 + ε * y.2))
  · have := norm_integral_le_of_norm_le_const (μ := volume.restrict (Box Y)) (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => op_in hb h hε hy η q)
    refine this.trans (le_of_eq ?_)
    show _ * mB Y = _
    ring

/-- 定理（中・主）：作用素と重ね合わせの交換 -/
theorem op_sup {ν : Measure ℝ} [IsFiniteMeasure ν] (hb : Sym M L b) (h : CF A ψ) (hε : 0 < ε) (q : ℝ × ℝ) :
    opT ε Y b (sup ν ψ) q = sup ν (fun η => opT ε Y b (ψ η)) q := by
  have hi : Integrable (uncurry fun (y : ℝ × ℝ) (η : ℝ) => b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * ψ η (q.1 + ε * y.1, q.2 + ε * y.2))
      ((volume.restrict (Box Y)).prod ν) := by
    have hc : Continuous (uncurry fun (y : ℝ × ℝ) (η : ℝ) => b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * ψ η (q.1 + ε * y.1, q.2 + ε * y.2)) :=
      (in_cont hb h ε).comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => ((z.2, q), z.1))
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
    have i1 : Integrable (fun y : ℝ × ℝ => M * (A * Real.exp (|ε * y.1| + |ε * y.2|) * ee q)) (volume.restrict (Box Y)) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
    refine Integrable.mono' (i1.prod_mul (integrable_const (1 : ℝ) (μ := ν))) hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    obtain ⟨y, η⟩ := z
    simp only [uncurry_apply_pair, mul_one, norm_mul]
    refine mul_le_mul (hb.bd _) ((h.b η _).trans ?_) (norm_nonneg _) M0
    have := mul_le_mul_of_nonneg_left (ee_shift q (ε * y.1) (ε * y.2)) h.A0
    linarith
  have sw := integral_integral_swap hi
  unfold opT sup
  rw [← sw]
  exact integral_congr_ae (Eventually.of_forall fun y => (integral_mul_left _ _).symm)

end CFT.WavePacket
