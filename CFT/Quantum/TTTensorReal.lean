/-
  鍵 K3（XV.9 の土台）：実数値の TT テンソルの固有空間の次元。

  `finrank_eigL` は複素数値のテンソルの複素次元 2(n² − 4)。∇² は複素共役と可換なので、固有空間は実部と虚部に分かれ、
  実数値の TT テンソルで ∇²q = −(n² − 3)q をみたすもの（`eigR`）の実次元も 2(n² − 4)（`finrank_eigR`）。
  `modeBasis` は、L² の内積 ∫ Σ_ab r_ab s_ab（S³ の不変な測度）について正規直交なその基底で、実の重力波のモードの添字になる。
-/
import CFT.Quantum.TTTensorMultiplicity
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxHeartbeats 1000000

namespace CFT.TTS3

open Quaternion CFT.S3Dirac CFT.S3Op Module

attribute [local instance] CFT.S3Op.instMeasS3 CFT.S3Op.instBorelS3 CFT.S3Op.instDivS3 CFT.S3Op.instInvS3

/-- 実形の次元（線形代数）：複素線形空間 V が実線形空間 W の二つの写しと、実の係数で線形に同型なら dim_ℂ V = dim_ℝ W -/
theorem finrank_of_real_form {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℝ W]
    (f : V → W × W) (g : W × W → V) (hfg : ∀ w, f (g w) = w) (hgf : ∀ v, g (f v) = v) (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ (r : ℝ) (v : V), f ((r : ℂ) • v) = r • f v) : Module.Finite ℝ W ∧ finrank ℝ W = finrank ℂ V := by
  let e : V ≃ₗ[ℝ] W × W :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_add' := ha
      map_smul' := fun r v => by
        rw [← Complex.coe_smul]
        exact hs r v }
  haveI : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  haveI fw : Module.Finite ℝ W := Module.Finite.of_surjective ((LinearMap.fst ℝ W W).comp e.toLinearMap)
    (fun w => ⟨g (w, 0), by show (f (g (w, 0))).1 = w; rw [hfg]⟩)
  refine ⟨fw, ?_⟩
  have k := e.finrank_eq
  rw [finrank_real_of_complex, Module.finrank_prod] at k
  omega

/-- テンソルの複素共役（定義） -/
noncomputable def barT (q : T3) : T3 := fun a b => bar (q a b)

theorem bar_lap {f : S3 → ℂ} (h : Sm f) (p : S3) : lap (bar f) p = (starRingEnd ℂ) (lap f p) := by
  have k : ∀ a, Xd a (Xd a (bar f)) p = (starRingEnd ℂ) (Xd a (Xd a f) p) := fun a => by
    rw [Xd_bar h, Xd_bar (h.xd a)]
    rfl
  unfold lap
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => k a

theorem dT_bar {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) : dT (barT q) a b p = (starRingEnd ℂ) (dT q a b p) := by
  have k : ∀ c a b, Xd c (barT q a b) p = (starRingEnd ℂ) (Xd c (q a b) p) := fun c a b => congrFun (Xd_bar (h.sm a b) c) p
  rcases fin3 a with rfl | rfl | rfl
  · rw [dT0, dT0, k, k, map_sub]
  · rw [dT1, dT1, k, k, map_sub]
  · rw [dT2, dT2, k, k, map_sub]

theorem barT_tt {q : T3} (h : IsTT q) : IsTT (barT q) where
  sm a b := bar_sm (h.sm a b)
  symm a b := by
    show bar (q a b) = bar (q b a)
    rw [h.symm a b]
  tr p := by
    show (starRingEnd ℂ) (q 0 0 p) + (starRingEnd ℂ) (q 1 1 p) + (starRingEnd ℂ) (q 2 2 p) = 0
    rw [← map_add, ← map_add, h.tr p, map_zero]
  div b p := by
    have k : ∀ c a, Xd c (barT q a b) p = (starRingEnd ℂ) (Xd c (q a b) p) := fun c a => congrFun (Xd_bar (h.sm a b) c) p
    rw [k, k, k, ← map_add, ← map_add, h.div b p, map_zero]

theorem lapT_bar {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) : lapT (barT q) a b p = (starRingEnd ℂ) (lapT q a b p) := by
  rw [lapT_frame (barT_tt h), lapT_frame h, dT_bar h]
  show lap (bar (q a b)) p - _ - 6 * (starRingEnd ℂ) (q a b p) = _
  rw [bar_lap (h.sm a b)]
  simp only [map_sub, map_mul, map_ofNat]

/-- 固有空間（固有値は実数）は複素共役で閉じる -/
theorem barT_mem {κ : ℝ} {q : T3} (h : q ∈ eigL (κ : ℂ)) : barT q ∈ eigL (κ : ℂ) := by
  refine ⟨barT_tt h.1, fun a b p => ?_⟩
  rw [lapT_bar h.1, h.2 a b p, map_mul, map_neg, Complex.conj_ofReal]
  rfl

/-- 実数値のテンソルを複素数値とみる（定義） -/
def ofR (r : Fin 3 → Fin 3 → S3 → ℝ) : T3 := fun a b p => ((r a b p : ℝ) : ℂ)

/-- 実数値の TT テンソルで ∇²q = −κq をみたすものの全体（定義、実線形空間） -/
noncomputable def eigR (κ : ℝ) : Submodule ℝ (Fin 3 → Fin 3 → S3 → ℝ) where
  carrier := {r | ofR r ∈ eigL (κ : ℂ)}
  zero_mem' := by
    show ofR 0 ∈ eigL (κ : ℂ)
    have : ofR 0 = 0 := funext fun a => funext fun b => funext fun p => Complex.ofReal_zero
    rw [this]
    exact (eigL (κ : ℂ)).zero_mem
  add_mem' := by
    intro r s hr hs
    show ofR (r + s) ∈ eigL (κ : ℂ)
    have : ofR (r + s) = ofR r + ofR s := funext fun a => funext fun b => funext fun p => Complex.ofReal_add _ _
    rw [this]
    exact (eigL (κ : ℂ)).add_mem hr hs
  smul_mem' := by
    intro c r hr
    show ofR (c • r) ∈ eigL (κ : ℂ)
    have : ofR (c • r) = (c : ℂ) • ofR r := funext fun a => funext fun b => funext fun p => Complex.ofReal_mul _ _
    rw [this]
    exact (eigL (κ : ℂ)).smul_mem _ hr

theorem re_mem {κ : ℝ} {q : T3} (h : q ∈ eigL (κ : ℂ)) : (fun a b p => (q a b p).re) ∈ eigR κ := by
  show ofR _ ∈ eigL (κ : ℂ)
  have e : ofR (fun a b p => (q a b p).re) = (1 / 2 : ℂ) • (q + barT q) := by
    funext a b p
    show (((q a b p).re : ℝ) : ℂ) = 1 / 2 * (q a b p + (starRingEnd ℂ) (q a b p))
    rw [Complex.add_conj]
    push_cast
    ring
  rw [e]
  exact (eigL (κ : ℂ)).smul_mem _ ((eigL (κ : ℂ)).add_mem h (barT_mem h))

theorem im_mem {κ : ℝ} {q : T3} (h : q ∈ eigL (κ : ℂ)) : (fun a b p => (q a b p).im) ∈ eigR κ := by
  have k := re_mem ((eigL (κ : ℂ)).smul_mem (-Complex.I) h)
  have e : (fun a b p => (((-Complex.I) • q) a b p).re) = fun a b p => (q a b p).im := by
    funext a b p
    show (-Complex.I * q a b p).re = _
    simp
  rwa [e] at k

/-- 種類：定理。固有空間が有限次元のとき、実数値の固有空間の実次元は複素次元に等しい -/
theorem finrank_eigR_eq (κ : ℝ) [FiniteDimensional ℂ (eigL (κ : ℂ))] :
    Module.Finite ℝ (eigR κ) ∧ finrank ℝ (eigR κ) = finrank ℂ (eigL (κ : ℂ)) := by
  refine finrank_of_real_form (V := eigL (κ : ℂ)) (W := eigR κ)
    (fun v => (⟨_, re_mem v.2⟩, ⟨_, im_mem v.2⟩))
    (fun w => ⟨ofR w.1.1 + Complex.I • ofR w.2.1, (eigL (κ : ℂ)).add_mem w.1.2 ((eigL (κ : ℂ)).smul_mem _ w.2.2)⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext a b p
      show (((r a b p : ℝ) : ℂ) + Complex.I * ((s a b p : ℝ) : ℂ)).re = r a b p
      simp
    · funext a b p
      show (((r a b p : ℝ) : ℂ) + Complex.I * ((s a b p : ℝ) : ℂ)).im = s a b p
      simp
  · rintro ⟨q, hq⟩
    refine Subtype.ext ?_
    funext a b p
    show (((q a b p).re : ℝ) : ℂ) + Complex.I * (((q a b p).im : ℝ) : ℂ) = q a b p
    rw [mul_comm]
    exact Complex.re_add_im _
  · rintro u v
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  · rintro r v
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext a b p
      show (((r : ℝ) : ℂ) * v.1 a b p).re = r * (v.1 a b p).re
      exact Complex.re_ofReal_mul _ _
    · funext a b p
      show (((r : ℝ) : ℂ) * v.1 a b p).im = r * (v.1 a b p).im
      exact Complex.im_ofReal_mul _ _

/-- 種類：定理（縮退度、実数値）。n ≥ 3 のとき、S³ の上のなめらかな実数値の TT テンソルで
    ∇²q = −(n² − 3)q をみたすものの全体は有限次元で、実次元は 2(n² − 4) -/
theorem finrank_eigR {n : ℕ} (hn : 3 ≤ n) :
    Module.Finite ℝ (eigR ((n : ℝ) ^ 2 - 3)) ∧ finrank ℝ (eigR ((n : ℝ) ^ 2 - 3)) = 2 * (n ^ 2 - 4) := by
  have e : (((n : ℝ) ^ 2 - 3 : ℝ) : ℂ) = (n : ℂ) ^ 2 - 3 := by push_cast; ring
  haveI : FiniteDimensional ℂ (eigL (((n : ℝ) ^ 2 - 3 : ℝ) : ℂ)) := by
    rw [e]
    exact eigL_finite hn
  obtain ⟨h1, h2⟩ := finrank_eigR_eq ((n : ℝ) ^ 2 - 3)
  refine ⟨h1, ?_⟩
  rw [h2, e, finrank_eigL hn]

/-! ### 正規直交な基底 -/

/-- 実数値の関数の平均は実数 -/
theorem mean_real (f : S3 → ℝ) : ∃ r : ℝ, mean (fun p => (f p : ℂ)) = (r : ℂ) :=
  ⟨∫ g, f g⁻¹ ∂hm, integral_ofReal (𝕜 := ℂ) (μ := hm) (f := fun g : S3 => f g⁻¹)⟩

theorem ofR_mul_bar (r s : Fin 3 → Fin 3 → S3 → ℝ) (a b : Fin 3) (p : S3) :
    ofR r a b p * bar (ofR s a b) p = ((r a b p * s a b p : ℝ) : ℂ) := by
  show ((r a b p : ℝ) : ℂ) * (starRingEnd ℂ) ((s a b p : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal, Complex.ofReal_mul]

/-- 実数値のテンソルの内積は実数で対称 -/
theorem pr_ofR (r s : Fin 3 → Fin 3 → S3 → ℝ) : (∃ x : ℝ, pr (ofR r) (ofR s) = (x : ℂ)) ∧ pr (ofR r) (ofR s) = pr (ofR s) (ofR r) := by
  have e : ∀ r s : Fin 3 → Fin 3 → S3 → ℝ,
      pr (ofR r) (ofR s) = ∑ a, ∑ b, mean (fun p => ((r a b p * s a b p : ℝ) : ℂ)) := fun r s => by
    unfold pr
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    funext p
    exact ofR_mul_bar r s a b p
  constructor
  · choose x hx using fun a b => mean_real fun p => r a b p * s a b p
    refine ⟨∑ a, ∑ b, x a b, ?_⟩
    rw [e]
    simp only [hx, Complex.ofReal_sum]
  · rw [e, e]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    funext p
    rw [mul_comm]

theorem pr_self_nonneg (v : T3) : ∃ r : ℝ, 0 ≤ r ∧ pr v v = (r : ℂ) := by
  have ex : ∀ a b, ∃ r : ℝ, 0 ≤ r ∧ mean (fun p => v a b p * bar (v a b) p) = (r : ℂ) := fun a b => by
    obtain ⟨r, hr, e⟩ := mean_nonneg (f := fun p => Complex.normSq (v a b p)) fun p => Complex.normSq_nonneg _
    exact ⟨r, hr, by rw [← e]; congr 1; funext p; exact bar_mul _ p⟩
  choose r hr er using ex
  refine ⟨∑ a, ∑ b, r a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hr a b, ?_⟩
  unfold pr
  simp only [er, Complex.ofReal_sum]

/-- 実の固有空間の内積（定義）：∫ Σ_ab r_ab s_ab（S³ の不変な測度） -/
noncomputable def ipCore (κ : ℝ) : InnerProductSpace.Core ℝ (eigR κ) where
  inner r s := (pr (ofR r.1) (ofR s.1)).re
  conj_symm r s := by
    show (pr (ofR s.1) (ofR r.1)).re = (pr (ofR r.1) (ofR s.1)).re
    rw [(pr_ofR s.1 r.1).2]
  nonneg_re r := by
    show 0 ≤ (pr (ofR r.1) (ofR r.1)).re
    obtain ⟨x, hx, e⟩ := pr_self_nonneg (ofR r.1)
    rw [e, Complex.ofReal_re]
    exact hx
  add_left r s t := by
    have e : ofR (r + s).1 = ofR r.1 + ofR s.1 := funext fun a => funext fun b => funext fun p => Complex.ofReal_add _ _
    show (pr (ofR (r + s).1) (ofR t.1)).re = (pr (ofR r.1) (ofR t.1)).re + (pr (ofR s.1) (ofR t.1)).re
    rw [e, pr_add_left r.2.1 s.2.1 t.2.1, Complex.add_re]
  smul_left r s c := by
    have e : ofR (c • r).1 = (c : ℂ) • ofR r.1 := funext fun a => funext fun b => funext fun p => Complex.ofReal_mul _ _
    show (pr (ofR (c • r).1) (ofR s.1)).re = c * (pr (ofR r.1) (ofR s.1)).re
    rw [e, pr_smul_left, Complex.re_ofReal_mul]
  definite r h := by
    have h' : (pr (ofR r.1) (ofR r.1)).re = 0 := h
    obtain ⟨x, _, e⟩ := pr_self_nonneg (ofR r.1)
    rw [e, Complex.ofReal_re] at h'
    rw [h', Complex.ofReal_zero] at e
    refine Subtype.ext ?_
    funext a b p
    exact Complex.ofReal_eq_zero.mp (pr_pos r.2.1 e a b p)

/-- 種類：定理。殻 n の実の固有空間には、L² の内積について正規直交な 2(n² − 4) 個の基底がある -/
theorem exists_orthonormal {n : ℕ} (hn : 3 ≤ n) :
    ∃ b : Basis (Fin (2 * (n ^ 2 - 4))) ℝ (eigR ((n : ℝ) ^ 2 - 3)),
      ∀ i j, pr (ofR (b i).1) (ofR (b j).1) = if i = j then 1 else 0 := by
  obtain ⟨f1, f2⟩ := finrank_eigR hn
  letI cd : InnerProductSpace.Core ℝ (eigR ((n : ℝ) ^ 2 - 3)) := ipCore _
  letI : NormedAddCommGroup (eigR ((n : ℝ) ^ 2 - 3)) := cd.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (eigR ((n : ℝ) ^ 2 - 3)) := InnerProductSpace.ofCore cd
  haveI : FiniteDimensional ℝ (eigR ((n : ℝ) ^ 2 - 3)) := f1
  let o := (stdOrthonormalBasis ℝ (eigR ((n : ℝ) ^ 2 - 3))).reindex (finCongr f2)
  refine ⟨o.toBasis, fun i j => ?_⟩
  have k := orthonormal_iff_ite.mp o.orthonormal i j
  have k' : (pr (ofR (o i).1) (ofR (o j).1)).re = if i = j then (1 : ℝ) else 0 := k
  rw [o.coe_toBasis]
  obtain ⟨x, hx⟩ := (pr_ofR (o i).1 (o j).1).1
  rw [hx, Complex.ofReal_re] at k'
  rw [hx, k']
  split_ifs
  · exact Complex.ofReal_one
  · exact Complex.ofReal_zero

/-- 殻 n の実のモードの正規直交な基底（定義、`exists_orthonormal` から選んだもの） -/
noncomputable def modeBasis {n : ℕ} (hn : 3 ≤ n) : Basis (Fin (2 * (n ^ 2 - 4))) ℝ (eigR ((n : ℝ) ^ 2 - 3)) :=
  (exists_orthonormal hn).choose

theorem modeBasis_orth {n : ℕ} (hn : 3 ≤ n) (i j : Fin (2 * (n ^ 2 - 4))) :
    pr (ofR (modeBasis hn i).1) (ofR (modeBasis hn j).1) = if i = j then 1 else 0 :=
  (exists_orthonormal hn).choose_spec i j

end CFT.TTS3
