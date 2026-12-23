/-
  鍵 K2（XV.20 の土台）：S³ = 単位四元数の群の上の関数への、左不変な枠 X_a の実際の微分。

  S³ は Mathlib の `Metric.sphere (0 : ℍ) 1`（群の構造つき）。
    X_aψ(p) = d/dt|₀ ψ(p·(cos t − sin t e_a))（`Xd`、向きは X_a(p) = −p e_a）
  なめらかな関数（`Sm`）：ℍ = ℝ⁴ の上の C^∞ の関数の S³ への制限（閉じた部分多様体の上の C^∞ 関数の標準の定義）。

  示すこと：
  1. X_aψ(p) = DF(p)[−p e_a]（F は ψ の拡張、`Xd_eq`）。X_aψ もなめらか（`Sm.xd`）。
  2. [X_a, X_b] = −2 Σ_c ε_abc X_c（`Xd_commutator`、2 階の微分の対称性から）。
  3. 和・積・定数倍・線形写像との関係。
-/
import CFT.Quantum.S3DiracReduction
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.S3Op -- S³ の上の枠の微分（K2）

open Quaternion CFT.S3Dirac

/-- S³（単位四元数の全体、定義） -/
abbrev S3 : Type := Metric.sphere (0 : ℍ[ℝ]) 1

/-- S³ の群の構造（Mathlib の単位球面の群、定義） -/
noncomputable instance instGroupS3 : Group S3 := Metric.sphere.group

/-- S³ の単位元（群の単位元、定義） -/
noncomputable instance instOneS3 : One S3 := instGroupS3.toDivInvMonoid.toMonoid.toOne

/-- C^∞ の次数（定義） -/
abbrev smo : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- 補題（軽）：1 ≤ ∞ -/
theorem one_le_smo : (1 : WithTop ℕ∞) ≤ smo := by
  show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

/-- 計算（軽）：e_a² = −1 -/
theorem e_sq (a : Fin 3) : e a * e a = -1 := by
  fin_cases a <;> ext <;> simp [e]

/-- 計算（軽）：|q|² = q₀² + q₁² + q₂² + q₃² = 1 なら ‖q‖ = 1 -/
theorem norm_eq_one_of {q : ℍ[ℝ]} (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : ‖q‖ = 1 := by
  have h1 : ‖q‖ * ‖q‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    exact h
  rcases mul_self_eq_one_iff.mp h1 with h2 | h2
  · exact h2
  · have := norm_nonneg q
    linarith

/-- 補題（軽）：S³ の点は p₀² + p₁² + p₂² + p₃² = 1 -/
theorem S3_sq (p : S3) :
    (p : ℍ[ℝ]).re ^ 2 + (p : ℍ[ℝ]).imI ^ 2 + (p : ℍ[ℝ]).imJ ^ 2 + (p : ℍ[ℝ]).imK ^ 2 = 1 := by
  have h : ‖(p : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h1 := Quaternion.normSq_eq_norm_mul_self (p : ℍ[ℝ])
  rw [h, Quaternion.normSq_def', mul_one] at h1
  exact h1

/-- 計算（軽）：‖cos t − sin t e_a‖ = 1 -/
theorem ex_norm (a : Fin 3) (t : ℝ) : ‖Real.cos t • (1 : ℍ[ℝ]) - Real.sin t • e a‖ = 1 := by
  apply norm_eq_one_of
  have h := Real.sin_sq_add_cos_sq t
  fin_cases a <;> simp [e] <;> linarith

/-- 1 径数部分群 cos t − sin t e_a ∈ S³（定義） -/
noncomputable def ex (a : Fin 3) (t : ℝ) : S3 :=
  ⟨Real.cos t • (1 : ℍ[ℝ]) - Real.sin t • e a, mem_sphere_zero_iff_norm.mpr (ex_norm a t)⟩

/-- 補題（軽）：t = 0 で単位元 -/
theorem ex_zero (a : Fin 3) : ex a 0 = 1 := by
  apply Subtype.ext
  show Real.cos 0 • (1 : ℍ[ℝ]) - Real.sin 0 • e a = 1
  rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero]

/-- 線形なベクトル場 q ↦ −q e_a（定義） -/
noncomputable def fld (a : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap (-(LinearMap.mulRight ℝ (e a)))

/-- 補題（軽）：`fld` の値 -/
theorem fld_apply (a : Fin 3) (q : ℍ[ℝ]) : fld a q = -(q * e a) := rfl

/-- 補題（中）：道 p·(cos t − sin t e_a) の速度は、その点での −q e_a（実際の微分） -/
theorem ex_path (a : Fin 3) (p : S3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((p * ex a s : S3) : ℍ[ℝ])) (fld a ((p * ex a t : S3) : ℍ[ℝ])) t := by
  have h : HasDerivAt (fun s : ℝ => Real.cos s • (p : ℍ[ℝ]) - Real.sin s • ((p : ℍ[ℝ]) * e a))
      ((-Real.sin t) • (p : ℍ[ℝ]) - Real.cos t • ((p : ℍ[ℝ]) * e a)) t :=
    ((Real.hasDerivAt_cos t).smul_const (p : ℍ[ℝ])).sub ((Real.hasDerivAt_sin t).smul_const ((p : ℍ[ℝ]) * e a))
  have hv : ∀ s : ℝ, ((p * ex a s : S3) : ℍ[ℝ]) = Real.cos s • (p : ℍ[ℝ]) - Real.sin s • ((p : ℍ[ℝ]) * e a) := by
    intro s
    show (p : ℍ[ℝ]) * (Real.cos s • (1 : ℍ[ℝ]) - Real.sin s • e a) = _
    rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
  have hf : (fun s : ℝ => ((p * ex a s : S3) : ℍ[ℝ]))
      = fun s : ℝ => Real.cos s • (p : ℍ[ℝ]) - Real.sin s • ((p : ℍ[ℝ]) * e a) := funext hv
  rw [hf, hv t, fld_apply]
  refine h.congr_deriv ?_
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, e_sq, mul_neg, mul_one]
  module

section general

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- 枠の微分 X_aψ(p) = d/dt|₀ ψ(p·(cos t − sin t e_a))（定義、実際の微分） -/
noncomputable def Xd (a : Fin 3) (ψ : S3 → V) (p : S3) : V := deriv (fun t : ℝ => ψ (p * ex a t)) 0

/-- S³ の上のなめらかな関数（定義）：ℍ の上の C^∞ の関数の制限 -/
def Sm (ψ : S3 → V) : Prop := ∃ F : ℍ[ℝ] → V, ContDiff ℝ smo F ∧ ∀ p : S3, ψ p = F p

/-- 補題（中）：拡張 F の、道に沿った微分 -/
theorem path_deriv {F : ℍ[ℝ] → V} (hF : ContDiff ℝ smo F) (a : Fin 3) (p : S3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F ((p * ex a s : S3) : ℍ[ℝ]))
      (fderiv ℝ F ((p * ex a t : S3) : ℍ[ℝ]) (fld a ((p * ex a t : S3) : ℍ[ℝ]))) t :=
  (((hF.differentiable one_le_smo) ((p * ex a t : S3) : ℍ[ℝ])).hasFDerivAt).comp_hasDerivAt t (ex_path a p t)

/-- 定理（中）：X_aψ(p) = DF(p)[−p e_a] -/
theorem Xd_eq {F : ℍ[ℝ] → V} (hF : ContDiff ℝ smo F) {ψ : S3 → V} (h : ∀ p : S3, ψ p = F p) (a : Fin 3) (p : S3) :
    Xd a ψ p = fderiv ℝ F (p : ℍ[ℝ]) (fld a (p : ℍ[ℝ])) := by
  have k := (path_deriv hF a p 0).deriv
  rw [ex_zero, mul_one] at k
  rw [← k]
  unfold Xd
  congr 1
  funext t
  exact h _

/-- 補題（中）：道に沿った微分は、各時刻で X_aψ -/
theorem Sm.path {ψ : S3 → V} (h : Sm ψ) (a : Fin 3) (p : S3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (p * ex a s)) (Xd a ψ (p * ex a t)) t := by
  obtain ⟨F, hF, hψ⟩ := h
  rw [Xd_eq hF hψ a (p * ex a t)]
  have hf : (fun s : ℝ => ψ (p * ex a s)) = fun s : ℝ => F ((p * ex a s : S3) : ℍ[ℝ]) := funext fun s => hψ _
  rw [hf]
  exact path_deriv hF a p t

/-- 補題（軽）：t = 0 での微分 -/
theorem Sm.at0 {ψ : S3 → V} (h : Sm ψ) (a : Fin 3) (p : S3) :
    HasDerivAt (fun s : ℝ => ψ (p * ex a s)) (Xd a ψ p) 0 := by
  have k := h.path a p 0
  rw [ex_zero, mul_one] at k
  exact k

/-- 補題（軽）：DF(q)[−q e_a] は q の C^∞ の関数 -/
theorem contDiff_fld {F : ℍ[ℝ] → V} (hF : ContDiff ℝ smo F) (a : Fin 3) :
    ContDiff ℝ smo fun q => fderiv ℝ F q (fld a q) :=
  (hF.fderiv_right (m := smo) (le_of_eq ENat.coe_top_add_one)).clm_apply (fld a).contDiff

/-- 定理（中）：X_aψ もなめらか -/
theorem Sm.xd {ψ : S3 → V} (h : Sm ψ) (a : Fin 3) : Sm (Xd a ψ) := by
  obtain ⟨F, hF, hψ⟩ := h
  exact ⟨fun q => fderiv ℝ F q (fld a q), contDiff_fld hF a, fun p => Xd_eq hF hψ a p⟩

/-- 補題（軽）：なめらかな関数は連続 -/
theorem Sm.continuous {ψ : S3 → V} (h : Sm ψ) : Continuous ψ := by
  obtain ⟨F, hF, hψ⟩ := h
  have hf : ψ = fun p : S3 => F (p : ℍ[ℝ]) := funext hψ
  rw [hf]
  exact hF.continuous.comp continuous_subtype_val

/-- 補題（軽）：線形写像との合成 -/
theorem Sm.clm {ψ : S3 → V} (h : Sm ψ) (L : V →L[ℝ] W) : Sm fun p => L (ψ p) := by
  obtain ⟨F, hF, hψ⟩ := h
  exact ⟨fun q => L (F q), L.contDiff.comp hF, fun p => congrArg L (hψ p)⟩

/-- 補題（軽）：X_a(Lψ) = L(X_aψ) -/
theorem Xd_clm {ψ : S3 → V} (h : Sm ψ) (L : V →L[ℝ] W) (a : Fin 3) (p : S3) :
    Xd a (fun p => L (ψ p)) p = L (Xd a ψ p) :=
  (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.at0 a p)).deriv

/-- 補題（軽）：定数はなめらか -/
theorem Sm.const (c : V) : Sm fun _ : S3 => c := ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- 補題（軽）：定数の微分は 0 -/
theorem Xd_const (c : V) (a : Fin 3) (p : S3) : Xd a (fun _ : S3 => c) p = 0 := deriv_const _ _

/-- 補題（軽）：線形関数の微分 -/
theorem Xd_lin (L : ℍ[ℝ] →L[ℝ] V) (a : Fin 3) (p : S3) :
    Xd a (fun p : S3 => L (p : ℍ[ℝ])) p = L (fld a (p : ℍ[ℝ])) := by
  rw [Xd_eq (F := fun q => L q) (ψ := fun p : S3 => L (p : ℍ[ℝ])) L.contDiff (fun _ => rfl) a p]
  exact congrArg (fun M : ℍ[ℝ] →L[ℝ] V => M (fld a (p : ℍ[ℝ]))) L.hasFDerivAt.fderiv

/-- 補題（軽）：線形関数はなめらか -/
theorem Sm.lin (L : ℍ[ℝ] →L[ℝ] V) : Sm fun p : S3 => L (p : ℍ[ℝ]) := ⟨fun q => L q, L.contDiff, fun _ => rfl⟩

/-- 補題（軽）：和 -/
theorem Sm.add {ψ φ : S3 → V} (h : Sm ψ) (k : Sm φ) : Sm fun p => ψ p + φ p := by
  obtain ⟨F, hF, hψ⟩ := h
  obtain ⟨G, hG, hφ⟩ := k
  exact ⟨fun q => F q + G q, hF.add hG, fun p => congrArg₂ (· + ·) (hψ p) (hφ p)⟩

/-- 補題（軽）：和の微分 -/
theorem Xd_add {ψ φ : S3 → V} (h : Sm ψ) (k : Sm φ) (a : Fin 3) (p : S3) :
    Xd a (fun p => ψ p + φ p) p = Xd a ψ p + Xd a φ p := ((h.at0 a p).add (k.at0 a p)).deriv

/-- 定理（重）：[X_a, X_b]ψ = −2 Σ_c ε_abc X_cψ（実際の微分。2 階の微分の対称性を使う） -/
theorem Xd_commutator {ψ : S3 → V} (h : Sm ψ) (a b : Fin 3) (p : S3) :
    Xd a (Xd b ψ) p - Xd b (Xd a ψ) p = ∑ c, (-(2 * eps a b c)) • Xd c ψ p := by
  obtain ⟨F, hF, hψ⟩ := h
  have hF1 : ContDiff ℝ smo (fderiv ℝ F) := hF.fderiv_right (m := smo) (le_of_eq ENat.coe_top_add_one)
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (p : ℍ[ℝ])) (p : ℍ[ℝ]) :=
    ((hF1.differentiable one_le_smo) (p : ℍ[ℝ])).hasFDerivAt
  have hs := second_derivative_symmetric (𝕜 := ℝ)
    (fun y => ((hF.differentiable one_le_smo) y).hasFDerivAt) h2 (fld a (p : ℍ[ℝ])) (fld b (p : ℍ[ℝ]))
  have hx : ∀ c d : Fin 3, Xd c (Xd d ψ) p
      = fderiv ℝ F (p : ℍ[ℝ]) (fld d (fld c (p : ℍ[ℝ])))
        + fderiv ℝ (fderiv ℝ F) (p : ℍ[ℝ]) (fld c (p : ℍ[ℝ])) (fld d (p : ℍ[ℝ])) := by
    intro c d
    rw [Xd_eq (contDiff_fld hF d) (fun p => Xd_eq hF hψ d p) c p]
    have k := h2.clm_apply ((fld d).hasFDerivAt (x := (p : ℍ[ℝ])))
    rw [k.fderiv]
    rfl
  have hb : fld b (fld a (p : ℍ[ℝ])) - fld a (fld b (p : ℍ[ℝ])) = ∑ c, (-(2 * eps a b c)) • fld c (p : ℍ[ℝ]) := by
    have t := frame_bracket (p : ℍ[ℝ]) a b
    simp only [fld_apply, neg_mul, neg_neg, smul_neg, neg_smul]
    exact t
  rw [hx a b, hx b a, hs, add_sub_add_right_eq_sub, ← map_sub, hb, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, Xd_eq hF hψ c p]

end general

/-! ### 複素数値の関数 -/

/-- 補題（軽）：積 -/
theorem Sm.mul {f g : S3 → ℂ} (h : Sm f) (k : Sm g) : Sm fun p => f p * g p := by
  obtain ⟨F, hF, hψ⟩ := h
  obtain ⟨G, hG, hφ⟩ := k
  exact ⟨fun q => F q * G q, hF.mul hG, fun p => congrArg₂ (· * ·) (hψ p) (hφ p)⟩

/-- 補題（軽）：積の微分（Leibniz） -/
theorem Xd_mul {f g : S3 → ℂ} (h : Sm f) (k : Sm g) (a : Fin 3) (p : S3) :
    Xd a (fun p => f p * g p) p = Xd a f p * g p + f p * Xd a g p := by
  have t := ((h.at0 a p).mul (k.at0 a p)).deriv
  simp only [ex_zero, mul_one] at t
  exact t

/-- 補題（軽）：定数倍 -/
theorem Sm.cmul {f : S3 → ℂ} (c : ℂ) (h : Sm f) : Sm fun p => c * f p := (Sm.const c).mul h

/-- 補題（軽）：定数倍の微分 -/
theorem Xd_cmul {f : S3 → ℂ} (c : ℂ) (h : Sm f) (a : Fin 3) (p : S3) :
    Xd a (fun p => c * f p) p = c * Xd a f p := by
  rw [Xd_mul (Sm.const c) h, Xd_const, zero_mul, zero_add]

/-- 補題（軽）：冪 -/
theorem Sm.pow {f : S3 → ℂ} (h : Sm f) (n : ℕ) : Sm fun p => f p ^ n := by
  obtain ⟨F, hF, hψ⟩ := h
  exact ⟨fun q => F q ^ n, hF.pow n, fun p => congrArg (· ^ n) (hψ p)⟩

/-- 補題（軽）：冪の微分 X_a(f^(n+1)) = (n + 1) f^n X_af -/
theorem Xd_pow_succ {f : S3 → ℂ} (h : Sm f) (n : ℕ) (a : Fin 3) (p : S3) :
    Xd a (fun p => f p ^ (n + 1)) p = ((n : ℂ) + 1) * f p ^ n * Xd a f p := by
  induction n with
  | zero =>
    have e1 : (fun p => f p ^ (0 + 1)) = f := funext fun p => by rw [zero_add, pow_one]
    rw [e1, pow_zero, Nat.cast_zero, zero_add, mul_one, one_mul]
  | succ m ih =>
    have e1 : (fun p => f p ^ (m + 1 + 1)) = fun p => f p ^ (m + 1) * f p := funext fun p => pow_succ _ _
    rw [e1, Xd_mul (h.pow (m + 1)) h, ih, Nat.cast_add, Nat.cast_one]
    ring1

/-- 枠の Laplacian Σ_a X_a²f（定義） -/
noncomputable def lap (f : S3 → ℂ) (p : S3) : ℂ := ∑ a, Xd a (Xd a f) p

end CFT.S3Op
