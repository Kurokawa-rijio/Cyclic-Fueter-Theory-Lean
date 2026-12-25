/-
  鍵 K3（XV.9 の土台）：実数値の TT テンソルの固有空間の次元。

  `finrank_eigL` は複素数値のテンソルの複素次元 2(n² − 4)。∇² は複素共役と可換なので、固有空間は実部と虚部に分かれ、
  実数値の TT テンソルで ∇²q = −(n² − 3)q をみたすもの（`eigR`）の実次元も 2(n² − 4)（`finrank_eigR`）。
  `modeBasis` はその基底で、実の重力波のモードの添字になる。
-/
import CFT.Quantum.TTTensorMultiplicity
import Mathlib.Data.Complex.FiniteDimensional

set_option maxHeartbeats 1000000

namespace CFT.TTS3

open Quaternion CFT.S3Dirac CFT.S3Op Module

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

/-- 殻 n の実のモードの基底（定義） -/
noncomputable def modeBasis {n : ℕ} (hn : 3 ≤ n) : Basis (Fin (2 * (n ^ 2 - 4))) ℝ (eigR ((n : ℝ) ^ 2 - 3)) :=
  haveI := (finrank_eigR hn).1
  Module.finBasisOfFinrankEq ℝ _ (finrank_eigR hn).2

end CFT.TTS3
