/-
  XV.22（3）：首の上のゼロモードと指数の見出し。

  首では W = 0 で、ゲージ場は等スピンの一方向の単極子 A³ = cos θ dφ。二重項の成分 k = 0, 1 は T₃ = ±½ なので電荷 q = ±½。
  * 4 次元の Dirac 作用素は二重項の成分ごとに分かれる（`ldirac_doublet`）。
  * 成分ごとに、S² の上のゼロモードの空間は 1 次元（縮退度 2|q| = 1、j = |q| − ½ = 0）、カイラリティは sign q、指数は ±1（`neck_index`）。
  * ゼロモードの上の 4 次元の Dirac 方程式 ⇔ 質量のない 2 次元の Dirac 方程式（XV.21 の `Dirac2` で m = 0、`neck_reduction`）。
  指数定理（Atiyah–Singer）は使わない。ゼロモードの空間は VII.7 の `zeroModes`（S² の切断で二乗可積分）。
-/
import CFT.Quantum.NeckDiracSplit
import CFT.Quantum.MonopoleZeroModeHeadline
import CFT.Quantum.TwistDiracSpacetime

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real Set CFT.FrameDirac CFT.LorentzDirac CFT.TwistDirac
open CFT.MonopoleDirac hiding sgn
open CFT.S3Op (sgn)

/-- 二重項の成分の電荷 T₃ = ±½（定義） -/
noncomputable def qk : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]

/-- 二重項の上の γ 行列（定義） -/
noncomputable def gD (i : Fin 4) : (Fin 2 → V4) →ₗ[ℝ] (Fin 2 → V4) := LinearMap.pi fun k => (gN4 i).comp (LinearMap.proj k)

/-- 二重項の上のゲージ場 iT₃ cos θ dφ（定義） -/
noncomputable def aD (x : X4) : X4 →ₗ[ℝ] (Fin 2 → V4) →ₗ[ℝ] (Fin 2 → V4) :=
  LinearMap.mk₂ ℝ (fun v Φ k => aQ (qk k) x v (Φ k)) (fun a b Φ => funext fun k => LinearMap.map_add₂ _ a b _)
    (fun c a Φ => funext fun k => LinearMap.map_smul₂ _ c a _) (fun a Φ Ψ => funext fun k => map_add (aQ (qk k) x a) _ _)
    (fun c a Φ => funext fun k => (aQ (qk k) x a).map_smul c _)

/-- 定理（中）：二重項の 4 次元の Dirac 作用素は、電荷 ±½ の成分ごとに分かれる -/
theorem ldirac_doublet (a : ℝ → ℝ) (l : ℝ) {Φ : X4 → Fin 2 → V4} {x : X4} (h : DifferentiableAt ℝ Φ x) (k : Fin 2) :
    ldirac sgn (nE a l) (nT a l) gD aD Φ x k = ldirac sgn (nE a l) (nT a l) gN4 (aQ (qk k)) (fun y => Φ y k) x := by
  have hd : ∀ v, fderiv ℝ Φ x v k = fderiv ℝ (fun y => Φ y k) x v := fun v => by
    rw [((hasFDerivAt_pi'.1 h.hasFDerivAt) k).fderiv]
    rfl
  unfold ldirac
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show gN4 i ((fderiv ℝ Φ x (nE a l i x) - (1 / 4 : ℝ) • ∑ b, ∑ c, lconn sgn (nE a l) (nT a l) i b c x • gD b (gD c (Φ x))
    + aD x (nE a l i x) (Φ x)) k) = _
  congr 1
  rw [Pi.add_apply, Pi.sub_apply, hd, Pi.smul_apply, Finset.sum_apply]
  congr 3
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_apply]
  rfl

/-- カイラリティ σ_z = s の関数の空間（定義） -/
noncomputable def chir (s : ℝ) : Submodule ℂ (ℝ × ℝ → Fin 2 → ℂ) where
  carrier := {ψ | ∀ x, (-Complex.I) • gam 0 (gam 1 (ψ x)) = s • ψ x}
  add_mem' {a b} ha hb x := by
    show (-Complex.I) • gam 0 (gam 1 (a x + b x)) = s • (a x + b x)
    rw [map_add, map_add, smul_add, smul_add, ha x, hb x]
  zero_mem' x := by
    show (-Complex.I) • gam 0 (gam 1 (0 : Fin 2 → ℂ)) = s • (0 : Fin 2 → ℂ)
    rw [map_zero, map_zero, smul_zero, smul_zero]
  smul_mem' c a ha x := by
    show (-Complex.I) • gam 0 (gam 1 (c • a x)) = s • (c • a x)
    have h := ha x
    rw [gam_chirality, pauli_2] at h ⊢
    rw [smul_comm s c (a x), ← h]
    funext j
    fin_cases j <;> simp

/-- 球面の指数（定義）：カイラリティ + のゼロモードの数 − カイラリティ − のゼロモードの数 -/
noncomputable def sIndex (q : ℝ) : ℤ :=
  (Module.finrank ℂ (zeroModes q ⊓ chir 1 : Submodule ℂ (ℝ × ℝ → Fin 2 → ℂ)) : ℤ)
    - Module.finrank ℂ (zeroModes q ⊓ chir (-1) : Submodule ℂ (ℝ × ℝ → Fin 2 → ℂ))

/-- ± のカイラリティを両方もつ関数は 0（補題・軽） -/
theorem chir_disj {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ} (h : zeroModes q ≤ chir s) :
    (zeroModes q ⊓ chir (-s) : Submodule ℂ (ℝ × ℝ → Fin 2 → ℂ)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ => funext fun x => ?_
  have h1 := h hψ.1 x
  have h2 := hψ.2 x
  rw [h1] at h2
  have h3 : (2 * s) • ψ x = 0 := by
    have : s • ψ x - (-s) • ψ x = 0 := sub_eq_zero.2 h2
    rw [← sub_smul] at this
    rwa [show s - -s = 2 * s by ring] at this
  have hs0 : 2 * s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact (smul_eq_zero.1 h3).resolve_left hs0

/-- 定理（重）：電荷 ±½ の成分のゼロモードの空間は 1 次元、最低の準位は j = |q| − ½ = 0、カイラリティは sign q、指数は ±1 -/
theorem neck_index : (∀ k, Module.finrank ℂ (zeroModes (qk k)) = 1 ∧ |qk k| - 1 / 2 = 0 ∧ 2 * |qk k| = 1 ∧
    ∀ ψ ∈ zeroModes (qk k), ∀ x, pauliL 2 (ψ x) = Real.sign (qk k) • ψ x) ∧ sIndex (qk 0) = 1 ∧ sIndex (qk 1) = -1 := by
  have e0 : qk 0 = 1 / 2 := rfl
  have e1 : qk 1 = -(1 / 2) := rfl
  have f0 : Module.finrank ℂ (zeroModes (qk 0)) = 1 := zeroModes_finrank (i := 0) (by rw [sgn_zero, e0]; norm_num)
  have f1 : Module.finrank ℂ (zeroModes (qk 1)) = 1 := zeroModes_finrank (i := 1) (by rw [sgn_one, e1]; norm_num)
  have g0 : Real.sign (qk 0) = 1 := Real.sign_of_pos (by rw [e0]; norm_num)
  have g1 : Real.sign (qk 1) = -1 := Real.sign_of_neg (by rw [e1]; norm_num)
  have c0 : ∀ ψ ∈ zeroModes (qk 0), ∀ x, (-Complex.I) • gam 0 (gam 1 (ψ x)) = Real.sign (qk 0) • ψ x := fun ψ hψ x =>
    zeroModes_chirality (n := 1) (by rw [e0]; norm_num) hψ x
  have c1 : ∀ ψ ∈ zeroModes (qk 1), ∀ x, (-Complex.I) • gam 0 (gam 1 (ψ x)) = Real.sign (qk 1) • ψ x := fun ψ hψ x =>
    zeroModes_chirality (n := -1) (by rw [e1]; norm_num) hψ x
  have l0 : zeroModes (qk 0) ≤ chir 1 := fun ψ hψ x => (c0 ψ hψ x).trans (by rw [g0])
  have l1 : zeroModes (qk 1) ≤ chir (-1) := fun ψ hψ x => (c1 ψ hψ x).trans (by rw [g1])
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · refine ⟨f0, ?_, ?_, fun ψ hψ x => ?_⟩
      · show |(1 / 2 : ℝ)| - 1 / 2 = 0
        rw [abs_of_pos (by norm_num)]
        norm_num
      · show 2 * |(1 / 2 : ℝ)| = 1
        rw [abs_of_pos (by norm_num)]
        norm_num
      · rw [← gam_chirality]
        exact c0 ψ hψ x
    · refine ⟨f1, ?_, ?_, fun ψ hψ x => ?_⟩
      · show |(-(1 / 2) : ℝ)| - 1 / 2 = 0
        rw [abs_neg, abs_of_pos (by norm_num)]
        norm_num
      · show 2 * |(-(1 / 2) : ℝ)| = 1
        rw [abs_neg, abs_of_pos (by norm_num)]
        norm_num
      · rw [← gam_chirality]
        exact c1 ψ hψ x
  · unfold sIndex
    rw [chir_disj (Or.inl rfl) l0, inf_eq_left.2 l0, f0, finrank_bot]
    norm_num
  · unfold sIndex
    have h := chir_disj (Or.inr rfl) l1
    rw [neg_neg] at h
    rw [h, inf_eq_left.2 l1, f1, finrank_bot]
    norm_num

end CFT.NeckDirac
