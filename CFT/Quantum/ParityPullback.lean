/-
  鍵 K3（XV.10-T のパリティ）：S³ の反転 p → p⁻¹ = p̄ の引き戻しは、TT テンソルの二つのヘリシティを入れかえる。

  p e_a p̄ = Σ_c M_ca e_c（M は回転行列、`M`）。反転の微分は接ベクトル X_a(p) = −p e_a を −Σ_c M_ca X_c(p̄) に移す（`star_frame`）ので、
  q = q_ab θ^aθ^b の引き戻しは (Pq)_ab(p) = Σ_cd M_ca M_db q_cd(p̄)（`pull`、符号は二つの添字で打ち消し合う）。
  * X_k M_ca = −2ε_kad M_cd（`Xd_M`）、X_k(q∘反転) = −Σ_g M_gk (X_g q)∘反転（`Xd_iv`）。
  * `dT_pull`：D(Pq) = −6Pq − P(Dq)。`pull_mem`：Cq = cq なら C(Pq) = −c Pq。`pull_pull`：P² = 1。
  * ゲージ場の摂動 φ q_ia θ^a e_i/2 は、枠の添字から − が一つ、ゲージ変換 g = p からの e_i → p̄e_ip = Σ_a M_ia e_a（`gauge_turn`）と合わせて
    −φ (Pq)_ab θ^b e_a/2 になる（`gauge_pull`）。だから反転は (f, c, h, φ) → (−f, −c, h, −φ)（背景は `Coupled.parity_background`）。
-/
import CFT.Quantum.TTTensorMultiplicity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Module.Star

set_option maxHeartbeats 1000000

namespace CFT.Parity

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3

/-! ### 回転行列 M -/

local instance starMod : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [Quaternion.star_smul, star_trivial s]⟩

theorem e0v : e 0 = ⟨0, 1, 0, 0⟩ := rfl
theorem e1v : e 1 = ⟨0, 0, 1, 0⟩ := rfl
theorem e2v : e 2 = ⟨0, 0, 0, 1⟩ := rfl

/-- 四元数の虚部の成分 c（定義、複素数値の実線形写像） -/
noncomputable def imL (c : Fin 3) : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (((![q.imI, q.imJ, q.imK] : Fin 3 → ℝ) c : ℝ) : ℂ)
      map_add' := fun q r => by
        rcases fin3 c with rfl | rfl | rfl
        · exact Complex.ofReal_add _ _
        · exact Complex.ofReal_add _ _
        · exact Complex.ofReal_add _ _
      map_smul' := fun t q => by
        rcases fin3 c with rfl | rfl | rfl
        · exact Complex.ofReal_mul _ _
        · exact Complex.ofReal_mul _ _
        · exact Complex.ofReal_mul _ _ }

/-- 回転行列の実の成分（定義）：p e_a p̄ の e_c 成分 -/
noncomputable def Mr (c a : Fin 3) (p : S3) : ℝ :=
  (![((p : ℍ[ℝ]) * e a * star (p : ℍ[ℝ])).imI, ((p : ℍ[ℝ]) * e a * star (p : ℍ[ℝ])).imJ,
    ((p : ℍ[ℝ]) * e a * star (p : ℍ[ℝ])).imK] : Fin 3 → ℝ) c

/-- 回転行列（定義、複素数値の関数とみたもの） -/
noncomputable def M (c a : Fin 3) (p : S3) : ℂ := imL c ((p : ℍ[ℝ]) * e a * star (p : ℍ[ℝ]))

theorem M_real (c a : Fin 3) (p : S3) : M c a p = (Mr c a p : ℂ) := rfl

theorem star_smooth : ContDiff ℝ smo fun q : ℍ[ℝ] => star q := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff

theorem M_sm (c a : Fin 3) : Sm (M c a) :=
  ⟨fun q => imL c (q * e a * star q), (imL c).contDiff.comp ((contDiff_id.mul contDiff_const).mul star_smooth), fun _ => rfl⟩

theorem Xd_M_form (k c a : Fin 3) (p : S3) :
    Xd k (M c a) p = imL c ((p : ℍ[ℝ]) * (e a * e k - e k * e a) * star (p : ℍ[ℝ])) := by
  have h1 := ex_path k p 0
  rw [ex_zero, mul_one] at h1
  have h2 := (h1.mul_const (e a)).mul h1.star
  rw [ex_zero, mul_one] at h2
  have h3 := ((imL c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).deriv
  have se : star (e k) = -e k := by
    rcases fin3 k with rfl | rfl | rfl <;> ext <;> simp [e]
  have q : fld k (p : ℍ[ℝ]) * e a * star (p : ℍ[ℝ]) + (p : ℍ[ℝ]) * e a * star (fld k (p : ℍ[ℝ]))
      = (p : ℍ[ℝ]) * (e a * e k - e k * e a) * star (p : ℍ[ℝ]) := by
    rw [fld_apply, star_neg, star_mul, se]
    noncomm_ring
  rw [← q]
  exact h3

/-- 種類：定理。X_k M_ca = −2ε_kad M_cd（(k, a) ごとに書いた形） -/
theorem Xd_M (p : S3) : (∀ c, Xd 0 (M c 0) p = 0) ∧ (∀ c, Xd 1 (M c 1) p = 0) ∧ (∀ c, Xd 2 (M c 2) p = 0) ∧
    (∀ c, Xd 0 (M c 1) p = -2 * M c 2 p) ∧ (∀ c, Xd 1 (M c 2) p = -2 * M c 0 p) ∧ (∀ c, Xd 2 (M c 0) p = -2 * M c 1 p) ∧
    (∀ c, Xd 1 (M c 0) p = 2 * M c 2 p) ∧ (∀ c, Xd 2 (M c 1) p = 2 * M c 0 p) ∧ (∀ c, Xd 0 (M c 2) p = 2 * M c 1 p) := by
  have z : ∀ k c, Xd k (M c k) p = 0 := fun k c => by
    rw [Xd_M_form, sub_self, mul_zero, zero_mul, map_zero]
  have g : ∀ (k a d : Fin 3) (s : ℝ), e a * e k - e k * e a = s • e d → ∀ c, Xd k (M c a) p = (s : ℂ) * M c d p := fun k a d s h c => by
    rw [Xd_M_form, h, mul_smul_comm, smul_mul_assoc, map_smul, Complex.real_smul]
    rfl
  have two : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have two' : ((2 : ℝ) : ℂ) = 2 := by norm_num
  refine ⟨z 0, z 1, z 2, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [← two]; exact g 0 1 2 (-2) (by ext <;> simp [e] <;> norm_num) c
  · rw [← two]; exact g 1 2 0 (-2) (by ext <;> simp [e] <;> norm_num) c
  · rw [← two]; exact g 2 0 1 (-2) (by ext <;> simp [e] <;> norm_num) c
  · exact (g 1 0 2 2 (by ext <;> simp [e] <;> norm_num) c).trans (by rw [two'])
  · exact (g 2 1 0 2 (by ext <;> simp [e] <;> norm_num) c).trans (by rw [two'])
  · exact (g 0 2 1 2 (by ext <;> simp [e] <;> norm_num) c).trans (by rw [two'])

/-- M の成分の式（w, x, y, z は p の成分） -/
theorem M_val (p : S3) : ∃ w x y z : ℂ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
    M 0 0 p = w^2 + x^2 - y^2 - z^2 ∧
    M 0 1 p = -2*w*z + 2*x*y ∧
    M 0 2 p = 2*w*y + 2*x*z ∧
    M 1 0 p = 2*w*z + 2*x*y ∧
    M 1 1 p = w^2 - x^2 + y^2 - z^2 ∧
    M 1 2 p = -2*w*x + 2*y*z ∧
    M 2 0 p = -2*w*y + 2*x*z ∧
    M 2 1 p = 2*w*x + 2*y*z ∧
    M 2 2 p = w^2 - x^2 - y^2 + z^2 := by
  refine ⟨((p : ℍ[ℝ]).re : ℂ), ((p : ℍ[ℝ]).imI : ℂ), ((p : ℍ[ℝ]).imJ : ℂ), ((p : ℍ[ℝ]).imK : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast S3_sq p
  · show ((((p : ℍ[ℝ]) * e 0 * star (p : ℍ[ℝ])).imI : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 1 * star (p : ℍ[ℝ])).imI : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 2 * star (p : ℍ[ℝ])).imI : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 0 * star (p : ℍ[ℝ])).imJ : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 1 * star (p : ℍ[ℝ])).imJ : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 2 * star (p : ℍ[ℝ])).imJ : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 0 * star (p : ℍ[ℝ])).imK : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 1 * star (p : ℍ[ℝ])).imK : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring
  · show ((((p : ℍ[ℝ]) * e 2 * star (p : ℍ[ℝ])).imK : ℝ) : ℂ) = _
    simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re, Quaternion.star_imI,
      Quaternion.star_imJ, Quaternion.star_imK]
    push_cast
    ring

/-- 行の直交性 Σ_a M_ca M_da = δ_cd -/
theorem M_row (p : S3) :
    M 0 0 p * M 0 0 p + M 0 1 p * M 0 1 p + M 0 2 p * M 0 2 p = 1 ∧
    M 1 0 p * M 1 0 p + M 1 1 p * M 1 1 p + M 1 2 p * M 1 2 p = 1 ∧
    M 2 0 p * M 2 0 p + M 2 1 p * M 2 1 p + M 2 2 p * M 2 2 p = 1 ∧
    M 0 0 p * M 1 0 p + M 0 1 p * M 1 1 p + M 0 2 p * M 1 2 p = 0 ∧
    M 0 0 p * M 2 0 p + M 0 1 p * M 2 1 p + M 0 2 p * M 2 2 p = 0 ∧
    M 1 0 p * M 2 0 p + M 1 1 p * M 2 1 p + M 1 2 p * M 2 2 p = 0 := by
  obtain ⟨w, x, y, z, hn, m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ := M_val p
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (0) * hn
  · linear_combination (0) * hn
  · linear_combination (0) * hn

/-- 列の直交性 Σ_c M_ca M_cb = δ_ab -/
theorem M_col (p : S3) :
    M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p = 1 ∧
    M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p = 1 ∧
    M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p = 1 ∧
    M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p = 0 ∧
    M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p = 0 ∧
    M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p = 0 := by
  obtain ⟨w, x, y, z, hn, m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ := M_val p
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (w^2 + x^2 + y^2 + z^2 + 1) * hn
  · linear_combination (0) * hn
  · linear_combination (0) * hn
  · linear_combination (0) * hn

/-- 余因子 M_gk M_cd − M_gd M_ck = ε_hgc M_ha（(a, k, d) は巡回） -/
theorem M_cof (p : S3) :
    M 0 1 p * M 1 2 p - M 0 2 p * M 1 1 p = M 2 0 p ∧
    M 0 1 p * M 2 2 p - M 0 2 p * M 2 1 p = -M 1 0 p ∧
    M 1 1 p * M 2 2 p - M 1 2 p * M 2 1 p = M 0 0 p ∧
    M 0 2 p * M 1 0 p - M 0 0 p * M 1 2 p = M 2 1 p ∧
    M 0 2 p * M 2 0 p - M 0 0 p * M 2 2 p = -M 1 1 p ∧
    M 1 2 p * M 2 0 p - M 1 0 p * M 2 2 p = M 0 1 p ∧
    M 0 0 p * M 1 1 p - M 0 1 p * M 1 0 p = M 2 2 p ∧
    M 0 0 p * M 2 1 p - M 0 1 p * M 2 0 p = -M 1 2 p ∧
    M 1 0 p * M 2 1 p - M 1 1 p * M 2 0 p = M 0 2 p := by
  obtain ⟨w, x, y, z, hn, m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ := M_val p
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-2*w*y + 2*x*z) * hn
  · linear_combination (-2*w*z - 2*x*y) * hn
  · linear_combination (w^2 + x^2 - y^2 - z^2) * hn
  · linear_combination (2*w*x + 2*y*z) * hn
  · linear_combination (-w^2 + x^2 - y^2 + z^2) * hn
  · linear_combination (-2*w*z + 2*x*y) * hn
  · linear_combination (w^2 - x^2 - y^2 + z^2) * hn
  · linear_combination (2*w*x - 2*y*z) * hn
  · linear_combination (2*w*y + 2*x*z) * hn

/-! ### 反転 -/

/-- 反転 p → p̄ = p⁻¹（定義） -/
noncomputable def iv (p : S3) : S3 := ⟨star (p : ℍ[ℝ]), by rw [mem_sphere_zero_iff_norm, norm_star]; exact norm_eq_of_mem_sphere p⟩

theorem iv_iv (p : S3) : iv (iv p) = p := Subtype.ext (star_star _)

theorem star_mul_one (p : S3) : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
  norm_num

/-- p e_k p̄ = Σ_c M_ck e_c -/
theorem turn (p : S3) (k : Fin 3) : (p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ]) = Mr 0 k p • e 0 + Mr 1 k p • e 1 + Mr 2 k p • e 2 := by
  have i0 : Mr 0 k p = ((p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ])).imI := rfl
  have i1 : Mr 1 k p = ((p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ])).imJ := rfl
  have i2 : Mr 2 k p = ((p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ])).imK := rfl
  have r0 : ((p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ])).re = 0 := by
    rcases fin3 k with rfl | rfl | rfl <;>
      simp only [e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
        Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK] <;>
      ring
  rw [i0, i1, i2]
  generalize (p : ℍ[ℝ]) * e k * star (p : ℍ[ℝ]) = Q at *
  ext
  · simp [e, r0]
  · simp [e]
  · simp [e]
  · simp [e]

/-- 種類：定理。反転の微分 v → v̄ は、X_k(p) を −Σ_c M_ck X_c(p̄) に移す -/
theorem star_frame (p : S3) (k : Fin 3) : star (fld k (p : ℍ[ℝ]))
    = (-Mr 0 k p) • fld 0 (iv p : ℍ[ℝ]) + (-Mr 1 k p) • fld 1 (iv p : ℍ[ℝ]) + (-Mr 2 k p) • fld 2 (iv p : ℍ[ℝ]) := by
  have se : star (e k) = -e k := by
    rcases fin3 k with rfl | rfl | rfl <;> ext <;> simp [e]
  have ip : ((iv p : S3) : ℍ[ℝ]) = star (p : ℍ[ℝ]) := rfl
  have t := congrArg (fun Q => star (p : ℍ[ℝ]) * Q) (turn p k)
  simp only [← mul_assoc, star_mul_one, one_mul, mul_add, mul_smul_comm] at t
  rw [fld_apply, fld_apply, fld_apply, fld_apply, star_neg, star_mul, se, neg_mul, neg_neg, ip, t]
  module

theorem iv_sm {f : S3 → ℂ} (h : Sm f) : Sm fun p => f (iv p) := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨fun q => F (star q), hF.comp star_smooth, fun p => hf (iv p)⟩

/-- 種類：定理。X_k(f∘反転) = −Σ_g M_gk (X_g f)∘反転 -/
theorem Xd_iv {f : S3 → ℂ} (h : Sm f) (k : Fin 3) (p : S3) : Xd k (fun p => f (iv p)) p
    = -(M 0 k p * Xd 0 f (iv p) + M 1 k p * Xd 1 f (iv p) + M 2 k p * Xd 2 f (iv p)) := by
  obtain ⟨F, hF, hf⟩ := h
  have d : HasFDerivAt (fun q : ℍ[ℝ] => F (star q)) ((fderiv ℝ F (star (p : ℍ[ℝ]))).comp
      ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (p : ℍ[ℝ]) :=
    ((hF.differentiable one_le_smo) (star (p : ℍ[ℝ]))).hasFDerivAt.comp (p : ℍ[ℝ]) (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).hasFDerivAt
  rw [Xd_eq (F := fun q => F (star q)) (hF.comp star_smooth) (fun p => hf (iv p)) k p, d.fderiv, Xd_eq hF hf, Xd_eq hF hf, Xd_eq hF hf]
  show fderiv ℝ F (star (p : ℍ[ℝ])) (star (fld k (p : ℍ[ℝ]))) = _
  rw [star_frame, map_add, map_add, map_smul, map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    M_real, M_real, M_real]
  show ((-Mr 0 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 0 (star (p : ℍ[ℝ])))
    + ((-Mr 1 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 1 (star (p : ℍ[ℝ])))
    + ((-Mr 2 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 2 (star (p : ℍ[ℝ])))
    = -(((Mr 0 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 0 (star (p : ℍ[ℝ])))
      + ((Mr 1 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 1 (star (p : ℍ[ℝ])))
      + ((Mr 2 k p : ℝ) : ℂ) * fderiv ℝ F (star (p : ℍ[ℝ])) (fld 2 (star (p : ℍ[ℝ]))))
  push_cast
  ring

/-! ### 引き戻し -/

/-- 反転による引き戻し（定義）：(Pq)_ab(p) = Σ_cd M_ca(p) M_db(p) q_cd(p̄) -/
noncomputable def pull (q : T3) (a b : Fin 3) (p : S3) : ℂ := ∑ c, ∑ d, M c a p * M d b p * q c d (iv p)

theorem pull_exp (q : T3) (a b : Fin 3) (p : S3) : pull q a b p
    = (M 0 a p * M 0 b p * q 0 0 (iv p) + M 0 a p * M 1 b p * q 0 1 (iv p) + M 0 a p * M 2 b p * q 0 2 (iv p))
      + (M 1 a p * M 0 b p * q 1 0 (iv p) + M 1 a p * M 1 b p * q 1 1 (iv p) + M 1 a p * M 2 b p * q 1 2 (iv p))
      + (M 2 a p * M 0 b p * q 2 0 (iv p) + M 2 a p * M 1 b p * q 2 1 (iv p) + M 2 a p * M 2 b p * q 2 2 (iv p)) := by
  unfold pull
  simp only [Fin.sum_univ_three]

theorem term_sm {q : T3} (h : ∀ a b, Sm (q a b)) (a b c d : Fin 3) : Sm fun p => M c a p * M d b p * q c d (iv p) :=
  ((M_sm c a).mul (M_sm d b)).mul (iv_sm (h c d))

theorem pull_sm {q : T3} (h : ∀ a b, Sm (q a b)) (a b : Fin 3) : Sm (pull q a b) := by
  rw [show pull q a b = fun p => _ from funext fun p => pull_exp q a b p]
  exact ((((term_sm h a b 0 0).add (term_sm h a b 0 1)).add (term_sm h a b 0 2)).add
    (((term_sm h a b 1 0).add (term_sm h a b 1 1)).add (term_sm h a b 1 2))).add
    (((term_sm h a b 2 0).add (term_sm h a b 2 1)).add (term_sm h a b 2 2))

theorem Xd_term {q : T3} (h : ∀ a b, Sm (q a b)) (k a b c d : Fin 3) (p : S3) : Xd k (fun p => M c a p * M d b p * q c d (iv p)) p
    = (Xd k (M c a) p * M d b p + M c a p * Xd k (M d b) p) * q c d (iv p)
      + M c a p * M d b p * -(M 0 k p * Xd 0 (q c d) (iv p) + M 1 k p * Xd 1 (q c d) (iv p) + M 2 k p * Xd 2 (q c d) (iv p)) := by
  rw [Xd_mul ((M_sm c a).mul (M_sm d b)) (iv_sm (h c d)), Xd_mul (M_sm c a) (M_sm d b), Xd_iv (h c d)]

theorem Xd_pull {q : T3} (h : ∀ a b, Sm (q a b)) (k a b : Fin 3) (p : S3) : Xd k (pull q a b) p = ∑ c, ∑ d,
    ((Xd k (M c a) p * M d b p + M c a p * Xd k (M d b) p) * q c d (iv p)
      + M c a p * M d b p * -(M 0 k p * Xd 0 (q c d) (iv p) + M 1 k p * Xd 1 (q c d) (iv p) + M 2 k p * Xd 2 (q c d) (iv p))) := by
  have t := term_sm h a b
  rw [show pull q a b = fun p => _ from funext fun p => pull_exp q a b p,
    Xd_add ((((t 0 0).add (t 0 1)).add (t 0 2)).add (((t 1 0).add (t 1 1)).add (t 1 2))) (((t 2 0).add (t 2 1)).add (t 2 2)),
    Xd_add (((t 0 0).add (t 0 1)).add (t 0 2)) (((t 1 0).add (t 1 1)).add (t 1 2)),
    Xd_add ((t 0 0).add (t 0 1)) (t 0 2), Xd_add (t 0 0) (t 0 1), Xd_add ((t 1 0).add (t 1 1)) (t 1 2), Xd_add (t 1 0) (t 1 1),
    Xd_add ((t 2 0).add (t 2 1)) (t 2 2), Xd_add (t 2 0) (t 2 1)]
  simp only [Xd_term h, Fin.sum_univ_three]


/-- 引き戻しのトレースは 0 -/
theorem pull_tr {q : T3} (H : IsTT q) (p : S3) : pull q 0 0 p + pull q 1 1 p + pull q 2 2 p = 0 := by
  have s10 := H.symm 1 0
  have s20 := H.symm 2 0
  have s21 := H.symm 2 1
  obtain ⟨r00, r11, r22, r01, r02, r12⟩ := M_row p
  simp only [pull_exp, s10, s20, s21]
  linear_combination (q 0 0 (iv p)) * r00 + (q 0 1 (iv p)) * r01 + (q 0 2 (iv p)) * r02 + (q 0 1 (iv p)) * r01 + (q 1 1 (iv p)) * r11 + (q 1 2 (iv p)) * r12 + (q 0 2 (iv p)) * r02 + (q 1 2 (iv p)) * r12 + (q 2 2 (iv p)) * r22 + H.tr (iv p)

/-- 種類：定理。引き戻しは TT を保つ -/
theorem pull_tt {q : T3} (H : IsTT q) : IsTT (pull q) where
  sm := pull_sm H.sm
  symm a b := by
    funext p
    simp only [pull_exp, H.symm 1 0, H.symm 2 0, H.symm 2 1]
    ring
  tr := pull_tr H
  div b p := by
    have s10 := H.symm 1 0
    have s20 := H.symm 2 0
    have s21 := H.symm 2 1
    obtain ⟨xm00, xm11, xm22, xm01, xm12, xm20, xm10, xm21, xm02⟩ := Xd_M p

    obtain ⟨r00, r11, r22, r01, r02, r12⟩ := M_row p
    have dv0 := H.div 0 (iv p)
    have dv1 := H.div 1 (iv p)
    have dv2 := H.div 2 (iv p)
    rw [Xd_pull H.sm, Xd_pull H.sm, Xd_pull H.sm]
    simp only [Fin.sum_univ_three, s10, s20, s21] at dv0 dv1 dv2 ⊢
    rcases fin3 b with rfl | rfl | rfl <;> simp only [xm00, xm11, xm22, xm01, xm12, xm20, xm10, xm21, xm02]
    · linear_combination (-(M 0 0 p) * Xd 0 (q 0 0) (iv p)) * r00 + (-(M 1 0 p) * Xd 0 (q 0 1) (iv p)) * r00 + (-(M 2 0 p) * Xd 0 (q 0 2) (iv p)) * r00 + (-(M 0 0 p) * Xd 0 (q 0 1) (iv p)) * r01 + (-(M 1 0 p) * Xd 0 (q 1 1) (iv p)) * r01 + (-(M 2 0 p) * Xd 0 (q 1 2) (iv p)) * r01 + (-(M 0 0 p) * Xd 0 (q 0 2) (iv p)) * r02 + (-(M 1 0 p) * Xd 0 (q 1 2) (iv p)) * r02 + (-(M 2 0 p) * Xd 0 (q 2 2) (iv p)) * r02 + (-(M 0 0 p) * Xd 1 (q 0 0) (iv p)) * r01 + (-(M 1 0 p) * Xd 1 (q 0 1) (iv p)) * r01 + (-(M 2 0 p) * Xd 1 (q 0 2) (iv p)) * r01 + (-(M 0 0 p) * Xd 1 (q 0 1) (iv p)) * r11 + (-(M 1 0 p) * Xd 1 (q 1 1) (iv p)) * r11 + (-(M 2 0 p) * Xd 1 (q 1 2) (iv p)) * r11 + (-(M 0 0 p) * Xd 1 (q 0 2) (iv p)) * r12 + (-(M 1 0 p) * Xd 1 (q 1 2) (iv p)) * r12 + (-(M 2 0 p) * Xd 1 (q 2 2) (iv p)) * r12 + (-(M 0 0 p) * Xd 2 (q 0 0) (iv p)) * r02 + (-(M 1 0 p) * Xd 2 (q 0 1) (iv p)) * r02 + (-(M 2 0 p) * Xd 2 (q 0 2) (iv p)) * r02 + (-(M 0 0 p) * Xd 2 (q 0 1) (iv p)) * r12 + (-(M 1 0 p) * Xd 2 (q 1 1) (iv p)) * r12 + (-(M 2 0 p) * Xd 2 (q 1 2) (iv p)) * r12 + (-(M 0 0 p) * Xd 2 (q 0 2) (iv p)) * r22 + (-(M 1 0 p) * Xd 2 (q 1 2) (iv p)) * r22 + (-(M 2 0 p) * Xd 2 (q 2 2) (iv p)) * r22 + (-(M 0 0 p)) * dv0 + (-(M 1 0 p)) * dv1 + (-(M 2 0 p)) * dv2
    · linear_combination (-(M 0 1 p) * Xd 0 (q 0 0) (iv p)) * r00 + (-(M 1 1 p) * Xd 0 (q 0 1) (iv p)) * r00 + (-(M 2 1 p) * Xd 0 (q 0 2) (iv p)) * r00 + (-(M 0 1 p) * Xd 0 (q 0 1) (iv p)) * r01 + (-(M 1 1 p) * Xd 0 (q 1 1) (iv p)) * r01 + (-(M 2 1 p) * Xd 0 (q 1 2) (iv p)) * r01 + (-(M 0 1 p) * Xd 0 (q 0 2) (iv p)) * r02 + (-(M 1 1 p) * Xd 0 (q 1 2) (iv p)) * r02 + (-(M 2 1 p) * Xd 0 (q 2 2) (iv p)) * r02 + (-(M 0 1 p) * Xd 1 (q 0 0) (iv p)) * r01 + (-(M 1 1 p) * Xd 1 (q 0 1) (iv p)) * r01 + (-(M 2 1 p) * Xd 1 (q 0 2) (iv p)) * r01 + (-(M 0 1 p) * Xd 1 (q 0 1) (iv p)) * r11 + (-(M 1 1 p) * Xd 1 (q 1 1) (iv p)) * r11 + (-(M 2 1 p) * Xd 1 (q 1 2) (iv p)) * r11 + (-(M 0 1 p) * Xd 1 (q 0 2) (iv p)) * r12 + (-(M 1 1 p) * Xd 1 (q 1 2) (iv p)) * r12 + (-(M 2 1 p) * Xd 1 (q 2 2) (iv p)) * r12 + (-(M 0 1 p) * Xd 2 (q 0 0) (iv p)) * r02 + (-(M 1 1 p) * Xd 2 (q 0 1) (iv p)) * r02 + (-(M 2 1 p) * Xd 2 (q 0 2) (iv p)) * r02 + (-(M 0 1 p) * Xd 2 (q 0 1) (iv p)) * r12 + (-(M 1 1 p) * Xd 2 (q 1 1) (iv p)) * r12 + (-(M 2 1 p) * Xd 2 (q 1 2) (iv p)) * r12 + (-(M 0 1 p) * Xd 2 (q 0 2) (iv p)) * r22 + (-(M 1 1 p) * Xd 2 (q 1 2) (iv p)) * r22 + (-(M 2 1 p) * Xd 2 (q 2 2) (iv p)) * r22 + (-(M 0 1 p)) * dv0 + (-(M 1 1 p)) * dv1 + (-(M 2 1 p)) * dv2
    · linear_combination (-(M 0 2 p) * Xd 0 (q 0 0) (iv p)) * r00 + (-(M 1 2 p) * Xd 0 (q 0 1) (iv p)) * r00 + (-(M 2 2 p) * Xd 0 (q 0 2) (iv p)) * r00 + (-(M 0 2 p) * Xd 0 (q 0 1) (iv p)) * r01 + (-(M 1 2 p) * Xd 0 (q 1 1) (iv p)) * r01 + (-(M 2 2 p) * Xd 0 (q 1 2) (iv p)) * r01 + (-(M 0 2 p) * Xd 0 (q 0 2) (iv p)) * r02 + (-(M 1 2 p) * Xd 0 (q 1 2) (iv p)) * r02 + (-(M 2 2 p) * Xd 0 (q 2 2) (iv p)) * r02 + (-(M 0 2 p) * Xd 1 (q 0 0) (iv p)) * r01 + (-(M 1 2 p) * Xd 1 (q 0 1) (iv p)) * r01 + (-(M 2 2 p) * Xd 1 (q 0 2) (iv p)) * r01 + (-(M 0 2 p) * Xd 1 (q 0 1) (iv p)) * r11 + (-(M 1 2 p) * Xd 1 (q 1 1) (iv p)) * r11 + (-(M 2 2 p) * Xd 1 (q 1 2) (iv p)) * r11 + (-(M 0 2 p) * Xd 1 (q 0 2) (iv p)) * r12 + (-(M 1 2 p) * Xd 1 (q 1 2) (iv p)) * r12 + (-(M 2 2 p) * Xd 1 (q 2 2) (iv p)) * r12 + (-(M 0 2 p) * Xd 2 (q 0 0) (iv p)) * r02 + (-(M 1 2 p) * Xd 2 (q 0 1) (iv p)) * r02 + (-(M 2 2 p) * Xd 2 (q 0 2) (iv p)) * r02 + (-(M 0 2 p) * Xd 2 (q 0 1) (iv p)) * r12 + (-(M 1 2 p) * Xd 2 (q 1 1) (iv p)) * r12 + (-(M 2 2 p) * Xd 2 (q 1 2) (iv p)) * r12 + (-(M 0 2 p) * Xd 2 (q 0 2) (iv p)) * r22 + (-(M 1 2 p) * Xd 2 (q 1 2) (iv p)) * r22 + (-(M 2 2 p) * Xd 2 (q 2 2) (iv p)) * r22 + (-(M 0 2 p)) * dv0 + (-(M 1 2 p)) * dv1 + (-(M 2 2 p)) * dv2

/-- 種類：定理（重）。D(Pq) = −6Pq − P(Dq) -/
theorem dT_pull {q : T3} (H : IsTT q) (a b : Fin 3) (p : S3) :
    dT (pull q) a b p = -6 * pull q a b p - pull (dT q) a b p := by
  have s10 := H.symm 1 0
  have s20 := H.symm 2 0
  have s21 := H.symm 2 1
  obtain ⟨xm00, xm11, xm22, xm01, xm12, xm20, xm10, xm21, xm02⟩ := Xd_M p
  obtain ⟨k001, k002, k012, k101, k102, k112, k201, k202, k212⟩ := M_cof p
  have tr := pull_tr H p
  have d0 : ∀ b, dT q 0 b (iv p) = Xd 1 (q 2 b) (iv p) - Xd 2 (q 1 b) (iv p) := fun b => dT0 q b (iv p)
  have d1 : ∀ b, dT q 1 b (iv p) = Xd 2 (q 0 b) (iv p) - Xd 0 (q 2 b) (iv p) := fun b => dT1 q b (iv p)
  have d2 : ∀ b, dT q 2 b (iv p) = Xd 0 (q 1 b) (iv p) - Xd 1 (q 0 b) (iv p) := fun b => dT2 q b (iv p)
  simp only [pull_exp, s10, s20, s21] at tr
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [dT0, dT1, dT2, Xd_pull H.sm, Fin.sum_univ_three, pull_exp, d0, d1, d2, xm00, xm11, xm22, xm01, xm12, xm20, xm10, xm21, xm02, s10, s20, s21]
  · linear_combination (-(M 0 0 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k001 + (-(M 0 0 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k002 + (-(M 0 0 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k012 + (-(M 1 0 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k001 + (-(M 1 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k002 + (-(M 1 0 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k012 + (-(M 2 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k001 + (-(M 2 0 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k002 + (-(M 2 0 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k012 + 2 * tr
  · linear_combination (-(M 0 1 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k001 + (-(M 0 1 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k002 + (-(M 0 1 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k012 + (-(M 1 1 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k001 + (-(M 1 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k002 + (-(M 1 1 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k012 + (-(M 2 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k001 + (-(M 2 1 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k002 + (-(M 2 1 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k012
  · linear_combination (-(M 0 2 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k001 + (-(M 0 2 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k002 + (-(M 0 2 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k012 + (-(M 1 2 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k001 + (-(M 1 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k002 + (-(M 1 2 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k012 + (-(M 2 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k001 + (-(M 2 2 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k002 + (-(M 2 2 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k012
  · linear_combination (-(M 0 0 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k101 + (-(M 0 0 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k102 + (-(M 0 0 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k112 + (-(M 1 0 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k101 + (-(M 1 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k102 + (-(M 1 0 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k112 + (-(M 2 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k101 + (-(M 2 0 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k102 + (-(M 2 0 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k112
  · linear_combination (-(M 0 1 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k101 + (-(M 0 1 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k102 + (-(M 0 1 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k112 + (-(M 1 1 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k101 + (-(M 1 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k102 + (-(M 1 1 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k112 + (-(M 2 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k101 + (-(M 2 1 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k102 + (-(M 2 1 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k112 + 2 * tr
  · linear_combination (-(M 0 2 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k101 + (-(M 0 2 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k102 + (-(M 0 2 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k112 + (-(M 1 2 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k101 + (-(M 1 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k102 + (-(M 1 2 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k112 + (-(M 2 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k101 + (-(M 2 2 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k102 + (-(M 2 2 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k112
  · linear_combination (-(M 0 0 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k201 + (-(M 0 0 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k202 + (-(M 0 0 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k212 + (-(M 1 0 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k201 + (-(M 1 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k202 + (-(M 1 0 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k212 + (-(M 2 0 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k201 + (-(M 2 0 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k202 + (-(M 2 0 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k212
  · linear_combination (-(M 0 1 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k201 + (-(M 0 1 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k202 + (-(M 0 1 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k212 + (-(M 1 1 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k201 + (-(M 1 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k202 + (-(M 1 1 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k212 + (-(M 2 1 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k201 + (-(M 2 1 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k202 + (-(M 2 1 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k212
  · linear_combination (-(M 0 2 p) * (Xd 0 (q 0 1) (iv p) - Xd 1 (q 0 0) (iv p))) * k201 + (-(M 0 2 p) * (Xd 0 (q 0 2) (iv p) - Xd 2 (q 0 0) (iv p))) * k202 + (-(M 0 2 p) * (Xd 1 (q 0 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k212 + (-(M 1 2 p) * (Xd 0 (q 1 1) (iv p) - Xd 1 (q 0 1) (iv p))) * k201 + (-(M 1 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 2 (q 0 1) (iv p))) * k202 + (-(M 1 2 p) * (Xd 1 (q 1 2) (iv p) - Xd 2 (q 1 1) (iv p))) * k212 + (-(M 2 2 p) * (Xd 0 (q 1 2) (iv p) - Xd 1 (q 0 2) (iv p))) * k201 + (-(M 2 2 p) * (Xd 0 (q 2 2) (iv p) - Xd 2 (q 0 2) (iv p))) * k202 + (-(M 2 2 p) * (Xd 1 (q 2 2) (iv p) - Xd 2 (q 1 2) (iv p))) * k212 + 2 * tr

/-- 種類：定理（重、パリティ）。Cq = cq の TT テンソルの引き戻しは C(Pq) = −c Pq：反転は二つのヘリシティを入れかえる -/
theorem pull_mem {c : ℂ} {q : T3} (hq : q ∈ eigC c) : pull q ∈ eigC (-c) := by
  refine mem_of_dT (pull_tt hq.1) fun a b p => ?_
  have k : pull (dT q) a b p = (c - 3) * pull q a b p := by
    rw [pull_exp, pull_exp]
    simp only [eigC_dT hq]
    ring
  rw [dT_pull hq.1, k]
  ring

/-- ゲージ変換での回転：p̄ e_i p = Σ_a M_ia e_a -/
theorem gauge_turn (p : S3) (i : Fin 3) : star (p : ℍ[ℝ]) * e i * (p : ℍ[ℝ]) = Mr i 0 p • e 0 + Mr i 1 p • e 1 + Mr i 2 p • e 2 := by
  have t := turn (iv p) i
  have ip : ((iv p : S3) : ℍ[ℝ]) = star (p : ℍ[ℝ]) := rfl
  have m : ∀ a, Mr a i (iv p) = Mr i a p := fun a => by
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 a with rfl | rfl | rfl <;>
      simp only [Mr, ip, star_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
        Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK] <;>
      ring
  rw [ip, star_star, m, m, m] at t
  exact t

/-- 種類：定理（ゲージ場の摂動のパリティ）。点 p̄ での値 Q_ic（実数）の 1 形式 Σ Q_ic θ^c e_i/2 を、反転で引き戻し（X_b(p) → −Σ_c M_cb X_c(p̄)）、
    ゲージ変換 g = p をすると、X_b への値は −Σ_a (Σ_ic M_ia M_cb Q_ic) e_a/2：枠の添字の − が一つ残る -/
theorem gauge_pull (p : S3) (Q : Fin 3 → Fin 3 → ℝ) (b : Fin 3) :
    star (p : ℍ[ℝ]) * (∑ i, (∑ c, -Mr c b p * Q i c) • ((1 / 2 : ℝ) • e i)) * (p : ℍ[ℝ])
      = -∑ a, (∑ i, ∑ c, Mr i a p * Mr c b p * Q i c) • ((1 / 2 : ℝ) • e a) := by
  simp only [Fin.sum_univ_three, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, gauge_turn]
  module

/-- M(p̄) は M(p) の転置 -/
theorem M_iv (c a : Fin 3) (p : S3) : M c a (iv p) = M a c p := by
  rw [M_real, M_real]
  congr 1
  have ip : ((iv p : S3) : ℍ[ℝ]) = star (p : ℍ[ℝ]) := rfl
  rcases fin3 c with rfl | rfl | rfl <;> rcases fin3 a with rfl | rfl | rfl <;>
    simp only [Mr, ip, star_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      e0v, e1v, e2v, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK, Quaternion.star_re,
      Quaternion.star_imI, Quaternion.star_imJ, Quaternion.star_imK] <;>
    ring

/-- 種類：定理。反転の引き戻しは 2 回でもとに戻る：V_c と V_{−c} は引き戻しで一対一 -/
theorem pull_pull {q : T3} (H : IsTT q) (a b : Fin 3) (p : S3) : pull (pull q) a b p = q a b p := by
  have s10 := H.symm 1 0
  have s20 := H.symm 2 0
  have s21 := H.symm 2 1
  obtain ⟨l00, l11, l22, l01, l02, l12⟩ := M_col p
  simp only [pull_exp, M_iv, iv_iv, s10, s20, s21]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> try simp only [s10, s20, s21]

  · linear_combination (q 0 0 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l00 + (q 0 0 p) * l00 + (q 0 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l00 + (q 0 1 p) * l01 + (q 0 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l00 + (q 0 2 p) * l02 + (q 0 1 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l01 + (q 1 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l01 + (q 1 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l01 + (q 0 2 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l02 + (q 1 2 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l02 + (q 2 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l02
  · linear_combination (q 0 0 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l00 + (q 0 0 p) * l01 + (q 0 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l00 + (q 0 1 p) * l11 + (q 0 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l00 + (q 0 2 p) * l12 + (q 0 1 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l01 + (q 1 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l01 + (q 1 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l01 + (q 0 2 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l02 + (q 1 2 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l02 + (q 2 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l02
  · linear_combination (q 0 0 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l00 + (q 0 0 p) * l02 + (q 0 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l00 + (q 0 1 p) * l12 + (q 0 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l00 + (q 0 2 p) * l22 + (q 0 1 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l01 + (q 1 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l01 + (q 1 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l01 + (q 0 2 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l02 + (q 1 2 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l02 + (q 2 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l02
  · linear_combination (q 0 0 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l01 + (q 0 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l01 + (q 0 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l01 + (q 0 1 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l11 + (q 0 1 p) * l00 + (q 1 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l11 + (q 1 1 p) * l01 + (q 1 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l11 + (q 1 2 p) * l02 + (q 0 2 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l12 + (q 1 2 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l12 + (q 2 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l12
  · linear_combination (q 0 0 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l01 + (q 0 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l01 + (q 0 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l01 + (q 0 1 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l11 + (q 0 1 p) * l01 + (q 1 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l11 + (q 1 1 p) * l11 + (q 1 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l11 + (q 1 2 p) * l12 + (q 0 2 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l12 + (q 1 2 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l12 + (q 2 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l12
  · linear_combination (q 0 0 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l01 + (q 0 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l01 + (q 0 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l01 + (q 0 1 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l11 + (q 0 1 p) * l02 + (q 1 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l11 + (q 1 1 p) * l12 + (q 1 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l11 + (q 1 2 p) * l22 + (q 0 2 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l12 + (q 1 2 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l12 + (q 2 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l12
  · linear_combination (q 0 0 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l02 + (q 0 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l02 + (q 0 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l02 + (q 0 1 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l12 + (q 1 1 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l12 + (q 1 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l12 + (q 0 2 p * (M 0 0 p * M 0 0 p + M 1 0 p * M 1 0 p + M 2 0 p * M 2 0 p)) * l22 + (q 0 2 p) * l00 + (q 1 2 p * (M 0 0 p * M 0 1 p + M 1 0 p * M 1 1 p + M 2 0 p * M 2 1 p)) * l22 + (q 1 2 p) * l01 + (q 2 2 p * (M 0 0 p * M 0 2 p + M 1 0 p * M 1 2 p + M 2 0 p * M 2 2 p)) * l22 + (q 2 2 p) * l02
  · linear_combination (q 0 0 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l02 + (q 0 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l02 + (q 0 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l02 + (q 0 1 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l12 + (q 1 1 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l12 + (q 1 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l12 + (q 0 2 p * (M 0 1 p * M 0 0 p + M 1 1 p * M 1 0 p + M 2 1 p * M 2 0 p)) * l22 + (q 0 2 p) * l01 + (q 1 2 p * (M 0 1 p * M 0 1 p + M 1 1 p * M 1 1 p + M 2 1 p * M 2 1 p)) * l22 + (q 1 2 p) * l11 + (q 2 2 p * (M 0 1 p * M 0 2 p + M 1 1 p * M 1 2 p + M 2 1 p * M 2 2 p)) * l22 + (q 2 2 p) * l12
  · linear_combination (q 0 0 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l02 + (q 0 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l02 + (q 0 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l02 + (q 0 1 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l12 + (q 1 1 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l12 + (q 1 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l12 + (q 0 2 p * (M 0 2 p * M 0 0 p + M 1 2 p * M 1 0 p + M 2 2 p * M 2 0 p)) * l22 + (q 0 2 p) * l02 + (q 1 2 p * (M 0 2 p * M 0 1 p + M 1 2 p * M 1 1 p + M 2 2 p * M 2 1 p)) * l22 + (q 1 2 p) * l12 + (q 2 2 p * (M 0 2 p * M 0 2 p + M 1 2 p * M 1 2 p + M 2 2 p * M 2 2 p)) * l22 + (q 2 2 p) * l22

end CFT.Parity
