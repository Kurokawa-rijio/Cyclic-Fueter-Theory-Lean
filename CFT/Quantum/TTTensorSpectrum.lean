/-
  鍵 K3（XV.9 の土台）：S³ の上の横波・トレース 0（TT）の対称テンソルの固有値。

  左不変な枠 X_a（`S3FrameCalculus`、[X_a, X_b] = −2ε_abc X_c、正規直交）で q = q_ab θ^aθ^b と書く。q_ab はなめらかな複素数値の関数。
  * 接続：計量と両立しねじれのない接続は ∇_a X_b = −ε_abc X_c だけ（`conn_unique`）。
    ∇_c q_ab = X_c q_ab + ε_cad q_db + ε_cbd q_ad（`nab`）、∇²q = Σ_c ∇_c∇_c q（`lapT`）、(Cq)_ab = ε_acd ∇_c q_db（`curlT`）。
  * TT の上で C は TT を保ち、∇²q = −C²q + 3q（`lapT_eq`）。成分は ΣX_a²q_ab = −(C − 1)(C − 3)q_ab（`lap_component`）。
  * 関数の固有値の完全性（`lap_eigen_zero`）から C の固有値 c は (c − 2)² = (N + 1)²。∇q の全対称な部分のノルムが
    (c² − 9)/3·‖q‖² なので（`norm_identity`）|c| ≥ 3。
  * 明示の固有テンソル：z^(n−3) m_a m_b（m = (1, i, 0)）は C = n、z^(n−3) ν_a ν_b（ν は右不変なヌルベクトル）は C = −n。
  * 結論：C の固有値の全体は ±n（n ≥ 3）、∇² の固有値の全体は −(n² − 3)（n ≥ 3）（`curl_spectrum`・`lapT_spectrum`）。
  テンソルの調和関数の一般論や Peter–Weyl の定理は仮定しない。重力波の式に入るのは −∇² + 2 の固有値 n² − 1。
  範囲：固有値の集合だけ。縮退度は `TTTensorMultiplicity`。固有テンソルによる展開、線形化した Einstein 方程式は含まない。
-/
import CFT.Quantum.S3DiracSpectrum
import CFT.Quantum.S3DiracEigenfunctions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxHeartbeats 1000000

namespace CFT.TTS3

open Quaternion CFT.S3Dirac CFT.S3Op

/-! ### 接続 -/

theorem fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-- ε_abc の複素数の値（定義） -/
noncomputable def ec (a b c : Fin 3) : ℂ := ((eps a b c : ℝ) : ℂ)

theorem ec000 : ec 0 0 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec001 : ec 0 0 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec002 : ec 0 0 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec010 : ec 0 1 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec011 : ec 0 1 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec012 : ec 0 1 2 = 1 := by
  show ((1 : ℝ) : ℂ) = 1
  norm_num
theorem ec020 : ec 0 2 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec021 : ec 0 2 1 = -1 := by
  show ((-1 : ℝ) : ℂ) = -1
  norm_num
theorem ec022 : ec 0 2 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec100 : ec 1 0 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec101 : ec 1 0 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec102 : ec 1 0 2 = -1 := by
  show ((-1 : ℝ) : ℂ) = -1
  norm_num
theorem ec110 : ec 1 1 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec111 : ec 1 1 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec112 : ec 1 1 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec120 : ec 1 2 0 = 1 := by
  show ((1 : ℝ) : ℂ) = 1
  norm_num
theorem ec121 : ec 1 2 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec122 : ec 1 2 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec200 : ec 2 0 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec201 : ec 2 0 1 = 1 := by
  show ((1 : ℝ) : ℂ) = 1
  norm_num
theorem ec202 : ec 2 0 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec210 : ec 2 1 0 = -1 := by
  show ((-1 : ℝ) : ℂ) = -1
  norm_num
theorem ec211 : ec 2 1 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec212 : ec 2 1 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec220 : ec 2 2 0 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec221 : ec 2 2 1 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num
theorem ec222 : ec 2 2 2 = 0 := by
  show ((0 : ℝ) : ℂ) = 0
  norm_num

/-- 種類：定理。正規直交な枠 [X_a, X_b] = −2ε_abc X_c の接続 ∇_a X_b = Γ_abc X_c のうち、計量と両立し（Γ_abc = −Γ_acb）
    ねじれのない（Γ_abc − Γ_bac = −2ε_abc）ものは Γ_abc = −ε_abc だけ -/
theorem conn_unique (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ((∀ a b c, Γ a b c = -Γ a c b) ∧ ∀ a b c, Γ a b c - Γ b a c = -(2 * eps a b c)) ↔ ∀ a b c, Γ a b c = -eps a b c := by
  have anti1 : ∀ a b c, eps a b c = -eps a c b := by
    intro a b c
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> rcases fin3 c with rfl | rfl | rfl <;>
      simp [eps]
  have anti2 : ∀ a b c, eps a b c = -eps b a c := by
    intro a b c
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> rcases fin3 c with rfl | rfl | rfl <;>
      simp [eps]
  constructor
  · rintro ⟨h1, h2⟩ a b c
    have t1 := h2 a b c
    have t2 := h2 b c a
    have t3 := h2 c a b
    have s1 := h1 a b c
    have s2 := h1 b c a
    have s3 := h1 c a b
    have e1 := anti2 a b c
    have e2 := anti1 b a c
    have e3 := anti1 a b c
    have e4 := anti2 a c b
    linarith
  · intro h
    refine ⟨fun a b c => ?_, fun a b c => ?_⟩
    · rw [h, h, anti1 a b c]
    · rw [h, h, anti2 b a c]
      ring

/-- 共変微分 ∇_c q_ab = X_c q_ab + ε_cad q_db + ε_cbd q_ad（定義） -/
noncomputable def nab (c : Fin 3) (q : Fin 3 → Fin 3 → S3 → ℂ) (a b : Fin 3) (p : S3) : ℂ :=
  Xd c (q a b) p + ∑ d, ec c a d * q d b p + ∑ d, ec c b d * q a d p

/-- 2 階の共変微分 ∇_c∇_e q_ab（定義） -/
noncomputable def nab2 (c e : Fin 3) (q : Fin 3 → Fin 3 → S3 → ℂ) (a b : Fin 3) (p : S3) : ℂ :=
  Xd c (nab e q a b) p + ∑ d, ec c a d * nab e q d b p + ∑ d, ec c b d * nab e q a d p + ∑ d, ec c e d * nab d q a b p

/-- 粗い Laplacian ∇²q = Σ_c ∇_c∇_c q（定義） -/
noncomputable def lapT (q : Fin 3 → Fin 3 → S3 → ℂ) (a b : Fin 3) (p : S3) : ℂ := ∑ c, nab2 c c q a b p

/-- 回転 (Cq)_ab = ε_acd ∇_c q_db（定義） -/
noncomputable def curlT (q : Fin 3 → Fin 3 → S3 → ℂ) (a b : Fin 3) (p : S3) : ℂ := ∑ c, ∑ d, ec a c d * nab c q d b p

/-- なめらかな TT テンソル（定義）：対称、トレース 0、発散 Σ_a X_a q_ab = 0（接続の項は `div_eq` のとおり消える） -/
structure IsTT (q : Fin 3 → Fin 3 → S3 → ℂ) : Prop where
  sm : ∀ a b, Sm (q a b)
  symm : ∀ a b, q a b = q b a
  tr : ∀ p, q 0 0 p + q 1 1 p + q 2 2 p = 0
  div : ∀ b p, Xd 0 (q 0 b) p + Xd 1 (q 1 b) p + Xd 2 (q 2 b) p = 0

/-- 種類：定理。対称なら、共変な発散 Σ_a ∇_a q_ab は Σ_a X_a q_ab -/
theorem div_eq {q : Fin 3 → Fin 3 → S3 → ℂ} (hs : ∀ a b, q a b = q b a) (b : Fin 3) (p : S3) :
    ∑ a, nab a q a b p = Xd 0 (q 0 b) p + Xd 1 (q 1 b) p + Xd 2 (q 2 b) p := by
  unfold nab
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s21 := hs 2 1
  simp only [Fin.sum_univ_three]
  rcases fin3 b with rfl | rfl | rfl <;> simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21] <;> ring

/-- X_c の線形性 -/
theorem Xd_lc {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (c d : ℂ) (a : Fin 3) (p : S3) :
    Xd a (fun p => c * f p + d * g p) p = c * Xd a f p + d * Xd a g p := by
  rw [Xd_add (Sm.cmul c hf) (Sm.cmul d hg), Xd_cmul c hf, Xd_cmul d hg]

theorem sm_lc {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (c d : ℂ) : Sm fun p => c * f p + d * g p :=
  (Sm.cmul c hf).add (Sm.cmul d hg)

theorem Xd_diff {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (a : Fin 3) (p : S3) :
    Xd a (fun p => f p - g p) p = Xd a f p - Xd a g p := by
  have e : (fun p => f p - g p) = fun p => 1 * f p + -1 * g p := funext fun p => by ring
  rw [e, Xd_lc hf hg]
  ring

theorem sm_diff {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) : Sm fun p => f p - g p := by
  have e : (fun p => f p - g p) = fun p => 1 * f p + -1 * g p := funext fun p => by ring
  rw [e]
  exact sm_lc hf hg _ _

theorem Xd_zero_of {f : S3 → ℂ} (h : ∀ p, f p = 0) (a : Fin 3) (p : S3) : Xd a f p = 0 := Xd_of_const h a p

/-- トレースの微分 -/
theorem IsTT.dtr {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (c : Fin 3) (p : S3) :
    Xd c (q 0 0) p + Xd c (q 1 1) p + Xd c (q 2 2) p = 0 := by
  have k := Xd_zero_of h.tr c p
  rwa [Xd_add ((h.sm 0 0).add (h.sm 1 1)) (h.sm 2 2), Xd_add (h.sm 0 0) (h.sm 1 1)] at k

/-- 発散の微分 -/
theorem IsTT.ddiv {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (b c : Fin 3) (p : S3) :
    Xd c (Xd 0 (q 0 b)) p + Xd c (Xd 1 (q 1 b)) p + Xd c (Xd 2 (q 2 b)) p = 0 := by
  have k := Xd_zero_of (h.div b) c p
  rwa [Xd_add (((h.sm 0 b).xd 0).add ((h.sm 1 b).xd 1)) ((h.sm 2 b).xd 2), Xd_add ((h.sm 0 b).xd 0) ((h.sm 1 b).xd 1)] at k

/-- 枠の微分だけの回転 (Dq)_ab = ε_acd X_c q_db（定義） -/
noncomputable def dT (q : Fin 3 → Fin 3 → S3 → ℂ) (a b : Fin 3) : S3 → ℂ :=
  (![fun p => Xd 1 (q 2 b) p - Xd 2 (q 1 b) p, fun p => Xd 2 (q 0 b) p - Xd 0 (q 2 b) p,
    fun p => Xd 0 (q 1 b) p - Xd 1 (q 0 b) p] : Fin 3 → S3 → ℂ) a

theorem dT0 (q : Fin 3 → Fin 3 → S3 → ℂ) (b : Fin 3) (p : S3) : dT q 0 b p = Xd 1 (q 2 b) p - Xd 2 (q 1 b) p := rfl
theorem dT1 (q : Fin 3 → Fin 3 → S3 → ℂ) (b : Fin 3) (p : S3) : dT q 1 b p = Xd 2 (q 0 b) p - Xd 0 (q 2 b) p := rfl
theorem dT2 (q : Fin 3 → Fin 3 → S3 → ℂ) (b : Fin 3) (p : S3) : dT q 2 b p = Xd 0 (q 1 b) p - Xd 1 (q 0 b) p := rfl

theorem dT_sm {q : Fin 3 → Fin 3 → S3 → ℂ} (h : ∀ a b, Sm (q a b)) (a b : Fin 3) : Sm (dT q a b) := by
  rcases fin3 a with rfl | rfl | rfl
  · exact sm_diff ((h 2 b).xd 1) ((h 1 b).xd 2)
  · exact sm_diff ((h 0 b).xd 2) ((h 2 b).xd 0)
  · exact sm_diff ((h 1 b).xd 0) ((h 0 b).xd 1)

/-- 種類：定理（中）。TT の上で Cq = Dq + 3q -/
theorem curl_eq {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    curlT q a b p = dT q a b p + 3 * q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have t := h.tr p
  unfold curlT nab
  simp only [Fin.sum_univ_three]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, dT0, dT1, dT2, s10, s20, s21]
  · linear_combination (-1 : ℂ) * t
  · ring
  · ring
  · ring
  · linear_combination (-1 : ℂ) * t
  · ring
  · ring
  · ring
  · linear_combination (-1 : ℂ) * t

/-- 種類：定理（中）。D は TT を保つ -/
theorem dT_tt {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) : IsTT (dT q) := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have y01 : dT q 0 1 = dT q 1 0 := funext fun p => by
    have k1 := h.div 2 p
    have k2 := h.dtr 2 p
    rw [dT0, dT1, s21, s20]
    linear_combination k1 - k2
  have y12 : dT q 1 2 = dT q 2 1 := funext fun p => by
    have k1 := h.div 0 p
    have k2 := h.dtr 0 p
    rw [s10, s20] at k1
    rw [dT1, dT2]
    linear_combination k1 - k2
  have y20 : dT q 2 0 = dT q 0 2 := funext fun p => by
    have k1 := h.div 1 p
    have k2 := h.dtr 1 p
    rw [s21] at k1
    rw [dT0, dT2, s10]
    linear_combination k1 - k2
  refine ⟨fun a b => dT_sm h.sm a b, fun a b => ?_, fun p => ?_, fun b p => ?_⟩
  · rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
    exacts [rfl, y01, y20.symm, y01.symm, rfl, y12, y20, y12.symm, rfl]
  · rw [dT0, dT1, dT2, s10, s20, s21]
    ring
  · show Xd 0 (fun p => Xd 1 (q 2 b) p - Xd 2 (q 1 b) p) p + Xd 1 (fun p => Xd 2 (q 0 b) p - Xd 0 (q 2 b) p) p
      + Xd 2 (fun p => Xd 0 (q 1 b) p - Xd 1 (q 0 b) p) p = 0
    rw [Xd_diff ((h.sm 2 b).xd 1) ((h.sm 1 b).xd 2), Xd_diff ((h.sm 0 b).xd 2) ((h.sm 2 b).xd 0),
      Xd_diff ((h.sm 1 b).xd 0) ((h.sm 0 b).xd 1)]
    linear_combination comm01 (h.sm 2 b) p + comm12 (h.sm 0 b) p + comm20 (h.sm 1 b) p - 2 * h.div b p

theorem lap_three (f : S3 → ℂ) (p : S3) : lap f p = Xd 0 (Xd 0 f) p + Xd 1 (Xd 1 f) p + Xd 2 (Xd 2 f) p := by
  unfold lap
  rw [Fin.sum_univ_three]

/-- 種類：定理（重）。D²q + 2Dq = −ΣX_a²q（TT の上、成分ごと） -/
theorem dT_sq {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    dT (dT q) a b p = -lap (q a b) p - 2 * dT q a b p := by
  have d0 : ∀ c, Xd c (dT q 0 b) p = Xd c (Xd 1 (q 2 b)) p - Xd c (Xd 2 (q 1 b)) p := fun c =>
    Xd_diff ((h.sm 2 b).xd 1) ((h.sm 1 b).xd 2) c p
  have d1 : ∀ c, Xd c (dT q 1 b) p = Xd c (Xd 2 (q 0 b)) p - Xd c (Xd 0 (q 2 b)) p := fun c =>
    Xd_diff ((h.sm 0 b).xd 2) ((h.sm 2 b).xd 0) c p
  have d2 : ∀ c, Xd c (dT q 2 b) p = Xd c (Xd 0 (q 1 b)) p - Xd c (Xd 1 (q 0 b)) p := fun c =>
    Xd_diff ((h.sm 1 b).xd 0) ((h.sm 0 b).xd 1) c p
  rcases fin3 a with rfl | rfl | rfl
  · rw [dT0, d2, d1, lap_three, dT0]
    linear_combination h.ddiv b 0 p - comm01 (h.sm 1 b) p + comm20 (h.sm 2 b) p
  · rw [dT1, d0, d2, lap_three, dT1]
    linear_combination h.ddiv b 1 p - comm12 (h.sm 2 b) p + comm01 (h.sm 0 b) p
  · rw [dT2, d1, d0, lap_three, dT2]
    linear_combination h.ddiv b 2 p - comm20 (h.sm 0 b) p + comm12 (h.sm 1 b) p

/-- TT テンソルの線形結合 -/
theorem IsTT.lc {q r : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (k : IsTT r) (c d : ℂ) :
    IsTT fun a b p => c * q a b p + d * r a b p := by
  refine ⟨fun a b => sm_lc (h.sm a b) (k.sm a b) c d, fun a b => ?_, fun p => ?_, fun b p => ?_⟩
  · beta_reduce
    rw [h.symm a b, k.symm a b]
  · linear_combination c * h.tr p + d * k.tr p
  · rw [Xd_lc (h.sm 0 b) (k.sm 0 b), Xd_lc (h.sm 1 b) (k.sm 1 b), Xd_lc (h.sm 2 b) (k.sm 2 b)]
    linear_combination c * h.div b p + d * k.div b p

theorem dT_lc {q r : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (k : IsTT r) (c d : ℂ) (a b : Fin 3) (p : S3) :
    dT (fun a b p => c * q a b p + d * r a b p) a b p = c * dT q a b p + d * dT r a b p := by
  have x : ∀ e a b, Xd e (fun p => c * q a b p + d * r a b p) p = c * Xd e (q a b) p + d * Xd e (r a b) p :=
    fun e a b => Xd_lc (h.sm a b) (k.sm a b) c d e p
  rcases fin3 a with rfl | rfl | rfl
  · rw [dT0, dT0, dT0, x, x]
    ring
  · rw [dT1, dT1, dT1, x, x]
    ring
  · rw [dT2, dT2, dT2, x, x]
    ring

theorem curl_fun {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) :
    curlT q = fun a b p => 1 * dT q a b p + 3 * q a b p :=
  funext fun a => funext fun b => funext fun p => by rw [curl_eq h, one_mul]

/-- 種類：定理。C は TT を保つ -/
theorem curl_tt {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) : IsTT (curlT q) := by
  rw [curl_fun h]
  exact (dT_tt h).lc h 1 3

theorem curl_lc {q r : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (k : IsTT r) (c d : ℂ) (a b : Fin 3) (p : S3) :
    curlT (fun a b p => c * q a b p + d * r a b p) a b p = c * curlT q a b p + d * curlT r a b p := by
  rw [curl_eq (h.lc k c d), dT_lc h k, curl_eq h, curl_eq k]
  ring

/-- C²q = D²q + 6Dq + 9q -/
theorem curl_sq {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    curlT (curlT q) a b p = dT (dT q) a b p + 6 * dT q a b p + 9 * q a b p := by
  rw [curl_eq (curl_tt h), curl_fun h, dT_lc (dT_tt h) h]
  ring

/-- 種類：定理（重）。成分ごとの式 ΣX_a²q_ab = −(C − 1)(C − 3)q_ab = −(C²q − 4Cq + 3q)_ab -/
theorem lap_component {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    lap (q a b) p = -(curlT (curlT q) a b p - 4 * curlT q a b p + 3 * q a b p) := by
  rw [curl_sq h, curl_eq h]
  linear_combination dT_sq h a b p

/-- 補題（中）：∇_e q の成分の微分 -/
theorem Xd_nab {q : Fin 3 → Fin 3 → S3 → ℂ} (h : ∀ a b, Sm (q a b)) (c e a b : Fin 3) (p : S3) :
    Xd c (nab e q a b) p = Xd c (Xd e (q a b)) p
      + (ec e a 0 * Xd c (q 0 b) p + ec e a 1 * Xd c (q 1 b) p + ec e a 2 * Xd c (q 2 b) p)
      + (ec e b 0 * Xd c (q a 0) p + ec e b 1 * Xd c (q a 1) p + ec e b 2 * Xd c (q a 2) p) := by
  have f : nab e q a b = fun p => Xd e (q a b) p
      + (ec e a 0 * q 0 b p + ec e a 1 * q 1 b p + ec e a 2 * q 2 b p)
      + (ec e b 0 * q a 0 p + ec e b 1 * q a 1 p + ec e b 2 * q a 2 p) := funext fun p => by
    unfold nab
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have s1 : Sm fun p => ec e a 0 * q 0 b p + ec e a 1 * q 1 b p + ec e a 2 * q 2 b p :=
    ((Sm.cmul _ (h 0 b)).add (Sm.cmul _ (h 1 b))).add (Sm.cmul _ (h 2 b))
  have s2 : Sm fun p => ec e b 0 * q a 0 p + ec e b 1 * q a 1 p + ec e b 2 * q a 2 p :=
    ((Sm.cmul _ (h a 0)).add (Sm.cmul _ (h a 1))).add (Sm.cmul _ (h a 2))
  rw [f, Xd_add (((h a b).xd e).add s1) s2, Xd_add ((h a b).xd e) s1,
    Xd_add ((Sm.cmul _ (h 0 b)).add (Sm.cmul _ (h 1 b))) (Sm.cmul _ (h 2 b)),
    Xd_add (Sm.cmul _ (h 0 b)) (Sm.cmul _ (h 1 b)),
    Xd_add ((Sm.cmul _ (h a 0)).add (Sm.cmul _ (h a 1))) (Sm.cmul _ (h a 2)),
    Xd_add (Sm.cmul _ (h a 0)) (Sm.cmul _ (h a 1)),
    Xd_cmul _ (h 0 b), Xd_cmul _ (h 1 b), Xd_cmul _ (h 2 b), Xd_cmul _ (h a 0), Xd_cmul _ (h a 1), Xd_cmul _ (h a 2)]

/-- 種類：定理（重）。TT の上で ∇²q_ab = ΣX_c²q_ab − 4(Dq)_ab − 6q_ab -/
theorem lapT_frame {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    lapT q a b p = lap (q a b) p - 4 * dT q a b p - 6 * q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have t := h.tr p
  have y01 := congrFun ((dT_tt h).symm 0 1) p
  have y02 := congrFun ((dT_tt h).symm 0 2) p
  have y12 := congrFun ((dT_tt h).symm 1 2) p
  unfold lapT nab2
  simp only [Fin.sum_univ_three, Xd_nab h.sm]
  unfold nab
  simp only [Fin.sum_univ_three, lap_three]
  rw [dT0, dT1] at y01
  rw [dT0, dT2] at y02
  rw [dT1, dT2] at y12
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, dT0, dT1, dT2, s10, s20, s21] at y01 y02 y12 ⊢
  · linear_combination (2 : ℂ) * t
  · linear_combination (2 : ℂ) * y01
  · linear_combination (2 : ℂ) * y02
  · linear_combination (-2 : ℂ) * y01
  · linear_combination (2 : ℂ) * t
  · linear_combination (2 : ℂ) * y12
  · linear_combination (-2 : ℂ) * y02
  · linear_combination (-2 : ℂ) * y12
  · linear_combination (2 : ℂ) * t

/-- 種類：定理（重）。TT の上で ∇²q = −C²q + 3q -/
theorem lapT_eq {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    lapT q a b p = -curlT (curlT q) a b p + 3 * q a b p := by
  rw [lapT_frame h, curl_sq h]
  linear_combination dT_sq h a b p

/-! ### 全対称な部分のノルム -/

attribute [local instance] CFT.S3Op.instMeasS3 CFT.S3Op.instBorelS3

/-- 複素共役（定義） -/
noncomputable def bar (f : S3 → ℂ) (p : S3) : ℂ := (starRingEnd ℂ) (f p)

theorem bar_sm {f : S3 → ℂ} (h : Sm f) : Sm (bar f) := h.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem Xd_bar {f : S3 → ℂ} (h : Sm f) (a : Fin 3) : Xd a (bar f) = bar (Xd a f) :=
  funext fun p => Xd_clm h (Complex.conjCLE : ℂ →L[ℝ] ℂ) a p

/-- 有限和の平均 -/
theorem mean_sum {f : Fin 3 → S3 → ℂ} (h : ∀ i, Continuous (f i)) :
    mean (fun p => ∑ i, f i p) = ∑ i, mean (f i) := by
  have e : (fun p => ∑ i, f i p) = fun p => (f 0 p + f 1 p) + f 2 p := funext fun p => Fin.sum_univ_three _
  rw [e, mean_add ((h 0).add (h 1)) (h 2), mean_add (h 0) (h 1), Fin.sum_univ_three]

theorem cont_sum {f : Fin 3 → S3 → ℂ} (h : ∀ i, Continuous (f i)) : Continuous fun p => ∑ i, f i p :=
  continuous_finset_sum _ fun i _ => h i

/-- 実数値の非負関数の平均は非負の実数 -/
theorem mean_nonneg {f : S3 → ℝ} (h : ∀ p, 0 ≤ f p) : ∃ r : ℝ, 0 ≤ r ∧ mean (fun p => (f p : ℂ)) = (r : ℂ) :=
  ⟨∫ g, f g⁻¹ ∂hm, MeasureTheory.integral_nonneg fun g => h g⁻¹,
    integral_ofReal (𝕜 := ℂ) (μ := hm) (f := fun g : S3 => f g⁻¹)⟩

/-- ∇q の全対称な部分の 3 倍 T_cab = X_c q_ab + X_a q_bc + X_b q_ca（定義） -/
noncomputable def sT (q : Fin 3 → Fin 3 → S3 → ℂ) (c a b : Fin 3) (p : S3) : ℂ :=
  Xd c (q a b) p + Xd a (q b c) p + Xd b (q c a) p

theorem sT_sm {q : Fin 3 → Fin 3 → S3 → ℂ} (h : ∀ a b, Sm (q a b)) (c a b : Fin 3) : Sm (sT q c a b) :=
  (((h a b).xd c).add ((h b c).xd a)).add ((h c a).xd b)

/-- 種類：定理。接続の項は全対称な部分に入らない：T_cab = ∇_c q_ab + ∇_a q_bc + ∇_b q_ca -/
theorem sT_eq_nab {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (c a b : Fin 3) (p : S3) :
    sT q c a b p = nab c q a b p + nab a q b c p + nab b q c a p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  unfold sT nab
  simp only [Fin.sum_univ_three]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> rcases fin3 c with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21] <;> ring

/-- 補題（重）：Σ_c X_c T_cab = ΣX_c²q_ab − 4(Dq)_ab -/
theorem div_sT {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (a b : Fin 3) (p : S3) :
    ∑ c, Xd c (sT q c a b) p = lap (q a b) p - 4 * dT q a b p := by
  have x : ∀ c, Xd c (sT q c a b) p = Xd c (Xd c (q a b)) p + Xd c (Xd a (q b c)) p + Xd c (Xd b (q c a)) p := fun c => by
    have k := Xd_add (((h.sm a b).xd c).add ((h.sm b c).xd a)) ((h.sm c a).xd b) c p
    rw [Xd_add ((h.sm a b).xd c) ((h.sm b c).xd a)] at k
    exact k
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  have dv0 : ∀ c, Xd c (Xd 0 (q 0 0)) p + Xd c (Xd 1 (q 0 1)) p + Xd c (Xd 2 (q 0 2)) p = 0 := fun c => by
    have k := h.ddiv 0 c p
    rwa [s10, s20] at k
  have dv1 : ∀ c, Xd c (Xd 0 (q 0 1)) p + Xd c (Xd 1 (q 1 1)) p + Xd c (Xd 2 (q 1 2)) p = 0 := fun c => by
    have k := h.ddiv 1 c p
    rwa [s21] at k
  have dv2 := fun c => h.ddiv 2 c p
  have y01 := congrFun ((dT_tt h).symm 0 1) p
  have y02 := congrFun ((dT_tt h).symm 0 2) p
  have y12 := congrFun ((dT_tt h).symm 1 2) p
  rw [dT0, dT1] at y01
  rw [dT0, dT2] at y02
  rw [dT1, dT2] at y12
  rw [Fin.sum_univ_three, x, x, x, lap_three]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [dT0, dT1, dT2, s10, s20, s21] at y01 y02 y12 ⊢
  · linear_combination (-2 : ℂ) * c01 0 1 + (2 : ℂ) * c20 0 2 + (2 : ℂ) * dv0 0
  · linear_combination (1 : ℂ) * c01 0 0 + (-1 : ℂ) * c01 1 1 + (-1 : ℂ) * c12 0 2 + (1 : ℂ) * c20 1 2 + (1 : ℂ) * dv0 1 + (1 : ℂ) * dv1 0 + (2 : ℂ) * y01
  · linear_combination (-1 : ℂ) * c01 1 2 + (1 : ℂ) * c12 0 1 + (-1 : ℂ) * c20 0 0 + (1 : ℂ) * c20 2 2 + (1 : ℂ) * dv0 2 + (1 : ℂ) * dv2 0 + (2 : ℂ) * y02
  · linear_combination (1 : ℂ) * c01 0 0 + (-1 : ℂ) * c01 1 1 + (-1 : ℂ) * c12 0 2 + (1 : ℂ) * c20 1 2 + (1 : ℂ) * dv0 1 + (1 : ℂ) * dv1 0 + (-2 : ℂ) * y01
  · linear_combination (2 : ℂ) * c01 0 1 + (-2 : ℂ) * c12 1 2 + (2 : ℂ) * dv1 1
  · linear_combination (1 : ℂ) * c01 0 2 + (1 : ℂ) * c12 1 1 + (-1 : ℂ) * c12 2 2 + (-1 : ℂ) * c20 0 1 + (1 : ℂ) * dv1 2 + (1 : ℂ) * dv2 1 + (2 : ℂ) * y12
  · linear_combination (-1 : ℂ) * c01 1 2 + (1 : ℂ) * c12 0 1 + (-1 : ℂ) * c20 0 0 + (1 : ℂ) * c20 2 2 + (1 : ℂ) * dv0 2 + (1 : ℂ) * dv2 0 + (-2 : ℂ) * y02
  · linear_combination (1 : ℂ) * c01 0 2 + (1 : ℂ) * c12 1 1 + (-1 : ℂ) * c12 2 2 + (-1 : ℂ) * c20 0 1 + (1 : ℂ) * dv1 2 + (1 : ℂ) * dv2 1 + (-2 : ℂ) * y12
  · linear_combination (2 : ℂ) * c12 1 2 + (-2 : ℂ) * c20 0 2 + (2 : ℂ) * dv2 2

/-- 補題（中）：対称性から Σ_cab T_cab conj T_cab = 3 Σ_cab T_cab conj(X_c q_ab) -/
theorem sT_proj {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) (p : S3) :
    ∑ a, ∑ b, ∑ c, sT q c a b p * bar (sT q c a b) p = 3 * ∑ a, ∑ b, ∑ c, sT q c a b p * bar (Xd c (q a b)) p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  unfold bar sT
  simp only [Fin.sum_univ_three, map_add, s10, s20, s21]
  ring

/-- 種類：定理（重）。ノルムの恒等式：Cq = cq なら mean Σ|T|² = 3(c² − 9) mean Σ|q|²
    （T は ∇q の全対称な部分の 3 倍） -/
theorem norm_identity {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) {c : ℂ} (hc : ∀ a b p, curlT q a b p = c * q a b p) :
    mean (fun p => ∑ a, ∑ b, ∑ k, sT q k a b p * bar (sT q k a b) p)
      = 3 * (c ^ 2 - 9) * mean (fun p => ∑ a, ∑ b, q a b p * bar (q a b) p) := by
  have hd : ∀ a b p, dT q a b p = (c - 3) * q a b p := fun a b p => by
    have k := hc a b p
    rw [curl_eq h] at k
    linear_combination k
  have hcc : ∀ a b p, curlT (curlT q) a b p = c ^ 2 * q a b p := by
    intro a b p
    have e : curlT q = fun a b p => c * q a b p + 0 * q a b p :=
      funext fun a => funext fun b => funext fun p => by rw [hc, zero_mul, add_zero]
    conv_lhs => rw [e]
    rw [curl_lc h h, hc]
    ring
  have key : ∀ a b, ∑ k, mean (fun p => sT q k a b p * bar (Xd k (q a b)) p)
      = (c ^ 2 - 9) * mean (fun p => q a b p * bar (q a b) p) := by
    intro a b
    have i1 : ∀ k, mean (fun p => sT q k a b p * bar (Xd k (q a b)) p)
        = -mean (fun p => Xd k (sT q k a b) p * bar (q a b) p) := fun k => by
      have t := mean_ibp (sT_sm h.sm k a b) (bar_sm (h.sm a b)) k
      rw [Xd_bar (h.sm a b)] at t
      rw [t, neg_neg]
    rw [Finset.sum_congr rfl fun k _ => i1 k, Finset.sum_neg_distrib,
      ← mean_sum (f := fun k p => Xd k (sT q k a b) p * bar (q a b) p)
        fun k => (((sT_sm h.sm k a b).xd k).mul (bar_sm (h.sm a b))).continuous]
    have i2 : (fun p => ∑ k, Xd k (sT q k a b) p * bar (q a b) p)
        = fun p => -(c ^ 2 - 9) * (q a b p * bar (q a b) p) := funext fun p => by
      rw [← Finset.sum_mul, div_sT h, lap_component h, hcc, hc, hd]
      ring
    rw [i2, mean_cmul]
    ring
  have co : ∀ a b k, Continuous fun p => sT q k a b p * bar (Xd k (q a b)) p := fun a b k =>
    ((sT_sm h.sm k a b).mul (bar_sm ((h.sm a b).xd k))).continuous
  have cq : ∀ a b, Continuous fun p => q a b p * bar (q a b) p := fun a b =>
    ((h.sm a b).mul (bar_sm (h.sm a b))).continuous
  have m1 : mean (fun p => ∑ a, ∑ b, ∑ k, sT q k a b p * bar (Xd k (q a b)) p)
      = ∑ a, ∑ b, ∑ k, mean (fun p => sT q k a b p * bar (Xd k (q a b)) p) := by
    refine (mean_sum (f := fun a p => ∑ b, ∑ k, sT q k a b p * bar (Xd k (q a b)) p) fun a =>
      cont_sum (f := fun b p => ∑ k, sT q k a b p * bar (Xd k (q a b)) p) fun b =>
        cont_sum (f := fun k p => sT q k a b p * bar (Xd k (q a b)) p) fun k => co a b k).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (mean_sum (f := fun b p => ∑ k, sT q k a b p * bar (Xd k (q a b)) p) fun b =>
        cont_sum (f := fun k p => sT q k a b p * bar (Xd k (q a b)) p) fun k => co a b k).trans ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    exact mean_sum (f := fun k p => sT q k a b p * bar (Xd k (q a b)) p) fun k => co a b k
  have m2 : mean (fun p => ∑ a, ∑ b, q a b p * bar (q a b) p) = ∑ a, ∑ b, mean (fun p => q a b p * bar (q a b) p) := by
    refine (mean_sum (f := fun a p => ∑ b, q a b p * bar (q a b) p) fun a =>
      cont_sum (f := fun b p => q a b p * bar (q a b) p) fun b => cq a b).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    exact mean_sum (f := fun b p => q a b p * bar (q a b) p) fun b => cq a b
  have e0 : (fun p => ∑ a, ∑ b, ∑ k, sT q k a b p * bar (sT q k a b) p)
      = fun p => 3 * ∑ a, ∑ b, ∑ k, sT q k a b p * bar (Xd k (q a b)) p := funext fun p => sT_proj h p
  rw [e0, mean_cmul, m1, m2, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b]
  simp only [← Finset.mul_sum]
  ring

/-- |f|² は f conj f -/
theorem bar_mul (f : S3 → ℂ) (p : S3) : f p * bar f p = ((Complex.normSq (f p) : ℝ) : ℂ) := Complex.mul_conj _

/-- 種類：定理（重）。0 でない TT の固有テンソルの、実数の固有値 r は r² ≥ 9 -/
theorem curl_bound {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) {r : ℝ}
    (hc : ∀ a b p, curlT q a b p = (r : ℂ) * q a b p) (hne : ∃ a b p, q a b p ≠ 0) : 9 ≤ r ^ 2 := by
  have k := norm_identity h hc
  have e1 : (fun p => ∑ a, ∑ b, ∑ k, sT q k a b p * bar (sT q k a b) p)
      = fun p => ((∑ a, ∑ b, ∑ k, Complex.normSq (sT q k a b p) : ℝ) : ℂ) := funext fun p => by
    simp only [bar_mul, Complex.ofReal_sum]
  have e2 : (fun p => ∑ a, ∑ b, q a b p * bar (q a b) p)
      = fun p => ((∑ a, ∑ b, Complex.normSq (q a b p) : ℝ) : ℂ) := funext fun p => by
    simp only [bar_mul, Complex.ofReal_sum]
  have n2 : ∀ p, 0 ≤ ∑ a, ∑ b, Complex.normSq (q a b p) := fun p =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  obtain ⟨J, hJ, eJ⟩ := mean_nonneg (f := fun p => ∑ a, ∑ b, ∑ k, Complex.normSq (sT q k a b p)) fun p =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  obtain ⟨A, hA, eA⟩ := mean_nonneg n2
  rw [e1, e2, eJ, eA] at k
  have kr : J = 3 * (r ^ 2 - 9) * A := by exact_mod_cast k
  have A0 : A ≠ 0 := by
    intro z
    obtain ⟨a, b, p, hp⟩ := hne
    rw [z, Complex.ofReal_zero] at eA
    have co : Continuous fun p => ∑ a, ∑ b, Complex.normSq (q a b p) :=
      continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        Complex.continuous_normSq.comp (h.sm a b).continuous
    have s := eq_zero_of_mean co n2 eA p
    have s1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (q a b p)).mp s a (Finset.mem_univ a)
    have s2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg (q a b p)).mp s1 b (Finset.mem_univ b)
    exact hp (Complex.normSq_eq_zero.mp s2)
  have Ap : 0 < A := lt_of_le_of_ne hA (Ne.symm A0)
  by_contra hlt
  have : r ^ 2 - 9 < 0 := by linarith [not_le.mp hlt]
  have : (r ^ 2 - 9) * A < 0 := mul_neg_of_neg_of_pos this Ap
  linarith

/-! ### 明示の固有テンソル -/

/-- m = (1, i, 0)（定義） -/
noncomputable def mv : Fin 3 → ℂ := ![1, Complex.I, 0]

/-- C = n の固有テンソル z^(n−3) m_a m_b（定義、M = n − 3） -/
noncomputable def qP (M : ℕ) (a b : Fin 3) (p : S3) : ℂ := mv a * mv b * zf p ^ M

/-- 種類：定理。qP は TT で、C = M + 3 -/
theorem qP_tt (M : ℕ) : IsTT (qP M) ∧ ∀ a b p, curlT (qP M) a b p = ((M : ℂ) + 3) * qP M a b p := by
  have hI := Complex.I_sq
  have x : ∀ c a b p, Xd c (qP M a b) p = mv a * mv b * Xd c (fun p => zf p ^ M) p := fun c a b p =>
    Xd_cmul (mv a * mv b) (zf_sm.pow M) c p
  have m0 : mv 0 = 1 := rfl
  have m1 : mv 1 = Complex.I := rfl
  have m2 : mv 2 = 0 := rfl
  have h : IsTT (qP M) := by
    refine ⟨fun a b => Sm.cmul _ (zf_sm.pow M), fun a b => funext fun p => ?_, fun p => ?_, fun b p => ?_⟩
    · unfold qP
      ring
    · unfold qP
      rw [m0, m1, m2]
      linear_combination (zf p ^ M) * hI
    · rw [x, x, x, m0, m1, m2]
      linear_combination mv b * X01zn M p
  refine ⟨h, fun a b p => ?_⟩
  have k1 := X01zn M p
  have k2 := X2zn M p
  rw [curl_eq h]
  rcases fin3 a with rfl | rfl | rfl
  · rw [dT0, x, x, m1, m2]
    unfold qP
    rw [m0]
    linear_combination (-(Complex.I * mv b)) * k2 - ((M : ℂ) * mv b * zf p ^ M) * hI
  · rw [dT1, x, x, m0, m2]
    unfold qP
    rw [m1]
    linear_combination mv b * k2
  · rw [dT2, x, x, m0, m1]
    unfold qP
    rw [m2]
    linear_combination (Complex.I * mv b) * k1 - (mv b * Xd 1 (fun p => zf p ^ M) p) * hI

/-- 右不変なヌルベクトル ν = (−(i/2)(z² + w²), −½(z² − w²), zw)（定義） -/
noncomputable def nu (a : Fin 3) (p : S3) : ℂ :=
  (![-(Complex.I / 2) * (zf p * zf p + wf p * wf p), -(1 / 2) * (zf p * zf p - wf p * wf p), zf p * wf p] : Fin 3 → ℂ) a

theorem nu_sm (a : Fin 3) : Sm (nu a) := by
  have hz := zf_sm
  have hw := wf_sm
  rcases fin3 a with rfl | rfl | rfl
  · exact Sm.cmul _ ((hz.mul hz).add (hw.mul hw))
  · exact Sm.cmul _ (sm_diff (hz.mul hz) (hw.mul hw))
  · exact hz.mul hw

theorem nu_null (p : S3) : nu 0 p * nu 0 p + nu 1 p * nu 1 p + nu 2 p * nu 2 p = 0 := by
  show -(Complex.I / 2) * (zf p * zf p + wf p * wf p) * (-(Complex.I / 2) * (zf p * zf p + wf p * wf p))
    + -(1 / 2) * (zf p * zf p - wf p * wf p) * (-(1 / 2) * (zf p * zf p - wf p * wf p)) + zf p * wf p * (zf p * wf p) = 0
  linear_combination (1 / 4 * (zf p * zf p + wf p * wf p) ^ 2) * Complex.I_sq

/-- 補題（中）：X_cν_a = −2ε_cad ν_d（右不変なベクトル場の成分） -/
theorem Xd_nu (p : S3) : (Xd 0 (nu 0) p = 0 ∧ Xd 0 (nu 1) p = -2 * nu 2 p ∧ Xd 0 (nu 2) p = 2 * nu 1 p) ∧
    (Xd 1 (nu 0) p = 2 * nu 2 p ∧ Xd 1 (nu 1) p = 0 ∧ Xd 1 (nu 2) p = -2 * nu 0 p) ∧
    (Xd 2 (nu 0) p = -2 * nu 1 p ∧ Xd 2 (nu 1) p = 2 * nu 0 p ∧ Xd 2 (nu 2) p = 0) := by
  have hz := zf_sm
  have hw := wf_sm
  have hI := Complex.I_sq
  have e0 : ∀ c, Xd c (nu 0) p = -(Complex.I / 2) * ((Xd c zf p * zf p + zf p * Xd c zf p) + (Xd c wf p * wf p + wf p * Xd c wf p)) :=
    fun c => (Xd_cmul (-(Complex.I / 2)) ((hz.mul hz).add (hw.mul hw)) c p).trans (by
      rw [Xd_add (hz.mul hz) (hw.mul hw), Xd_mul hz hz, Xd_mul hw hw])
  have e1 : ∀ c, Xd c (nu 1) p = -(1 / 2) * ((Xd c zf p * zf p + zf p * Xd c zf p) - (Xd c wf p * wf p + wf p * Xd c wf p)) :=
    fun c => (Xd_cmul (-(1 / 2)) (sm_diff (hz.mul hz) (hw.mul hw)) c p).trans (by
      rw [Xd_diff (hz.mul hz) (hw.mul hw), Xd_mul hz hz, Xd_mul hw hw])
  have e2 : ∀ c, Xd c (nu 2) p = Xd c zf p * wf p + zf p * Xd c wf p := fun c => Xd_mul hz hw c p
  have n0 : nu 0 p = -(Complex.I / 2) * (zf p * zf p + wf p * wf p) := rfl
  have n1 : nu 1 p = -(1 / 2) * (zf p * zf p - wf p * wf p) := rfl
  have n2 : nu 2 p = zf p * wf p := rfl
  simp only [e0, e1, e2, X0z, X1z, X2z, X0w, X1w, X2w, n0, n1, n2]
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨?_, by ring, by ring⟩, ⟨?_, by ring, by ring⟩⟩
  · linear_combination (-2 * (zf p * wf p)) * hI
  · linear_combination (-(zf p * zf p - wf p * wf p)) * hI

/-- C = −n の固有テンソル z^(n−3) ν_a ν_b（定義、M = n − 3） -/
noncomputable def qM (M : ℕ) (a b : Fin 3) (p : S3) : ℂ := zf p ^ M * (nu a p * nu b p)

/-- 補題（中）：G_c = X_c z^M について G·ν = 0、G × ν = −M z^M ν -/
theorem grad_nu (M : ℕ) (p : S3) :
    Xd 0 (fun p => zf p ^ M) p * nu 0 p + Xd 1 (fun p => zf p ^ M) p * nu 1 p + Xd 2 (fun p => zf p ^ M) p * nu 2 p = 0 ∧
    Xd 1 (fun p => zf p ^ M) p * nu 2 p - Xd 2 (fun p => zf p ^ M) p * nu 1 p = -(M : ℂ) * zf p ^ M * nu 0 p ∧
    Xd 2 (fun p => zf p ^ M) p * nu 0 p - Xd 0 (fun p => zf p ^ M) p * nu 2 p = -(M : ℂ) * zf p ^ M * nu 1 p ∧
    Xd 0 (fun p => zf p ^ M) p * nu 1 p - Xd 1 (fun p => zf p ^ M) p * nu 0 p = -(M : ℂ) * zf p ^ M * nu 2 p := by
  have hI := Complex.I_sq
  have n0 : nu 0 p = -(Complex.I / 2) * (zf p * zf p + wf p * wf p) := rfl
  have n1 : nu 1 p = -(1 / 2) * (zf p * zf p - wf p * wf p) := rfl
  have n2 : nu 2 p = zf p * wf p := rfl
  cases M with
  | zero =>
    have g : ∀ c, Xd c (fun p => zf p ^ 0) p = 0 := fun c => Xd_of_const (c := 1) (fun q => pow_zero _) c p
    rw [g, g, g, Nat.cast_zero]
    refine ⟨by ring, by ring, by ring, by ring⟩
  | succ k =>
    have g : ∀ c, Xd c (fun p => zf p ^ (k + 1)) p = ((k : ℂ) + 1) * zf p ^ k * Xd c zf p := fun c =>
      Xd_pow_succ zf_sm k c p
    rw [g, g, g, X0z, X1z, X2z, n0, n1, n2, pow_succ]
    push_cast
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination (-(1 / 2) * ((k : ℂ) + 1) * zf p ^ k * zf p * (zf p * zf p + wf p * wf p)) * hI
    · linear_combination (1 / 2 * ((k : ℂ) + 1) * zf p ^ k * wf p * (zf p * zf p + wf p * wf p)) * hI

/-- 種類：定理。qM は TT で、C = −(M + 3) -/
theorem qM_tt (M : ℕ) : IsTT (qM M) ∧ ∀ a b p, curlT (qM M) a b p = -((M : ℂ) + 3) * qM M a b p := by
  have hs : ∀ a b, Sm (qM M a b) := fun a b => (zf_sm.pow M).mul ((nu_sm a).mul (nu_sm b))
  have x : ∀ c a b p, Xd c (qM M a b) p = Xd c (fun p => zf p ^ M) p * (nu a p * nu b p)
      + zf p ^ M * (Xd c (nu a) p * nu b p + nu a p * Xd c (nu b) p) := fun c a b p => by
    have k := Xd_mul (zf_sm.pow M) ((nu_sm a).mul (nu_sm b)) c p
    rw [Xd_mul (nu_sm a) (nu_sm b)] at k
    exact k
  have h : IsTT (qM M) := by
    refine ⟨hs, fun a b => funext fun p => ?_, fun p => ?_, fun b p => ?_⟩
    · unfold qM
      ring
    · unfold qM
      linear_combination (zf p ^ M) * nu_null p
    · obtain ⟨g0, -, -, -⟩ := grad_nu M p
      obtain ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩ := Xd_nu p
      rw [x, x, x]
      rcases fin3 b with rfl | rfl | rfl <;> rw [a00, a11, a22]
      · rw [a10, a20]
        linear_combination nu 0 p * g0
      · rw [a01, a21]
        linear_combination nu 1 p * g0
      · rw [a02, a12]
        linear_combination nu 2 p * g0
  refine ⟨h, fun a b p => ?_⟩
  obtain ⟨-, g0, g1, g2⟩ := grad_nu M p
  obtain ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩ := Xd_nu p
  have nn := nu_null p
  rw [curl_eq h]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [dT0, dT1, dT2, x, a00, a01, a02, a10, a11, a12, a20, a21, a22] <;> unfold qM
  · linear_combination nu 0 p * g0 + (2 * zf p ^ M) * nn
  · linear_combination nu 1 p * g0
  · linear_combination nu 2 p * g0
  · linear_combination nu 0 p * g1
  · linear_combination nu 1 p * g1 + (2 * zf p ^ M) * nn
  · linear_combination nu 2 p * g1
  · linear_combination nu 0 p * g2
  · linear_combination nu 1 p * g2
  · linear_combination nu 2 p * g2 + (2 * zf p ^ M) * nn

theorem wf_one : wf 1 = 0 := by
  unfold wf
  rw [cof_eq, cof_eq]
  show (((e 0).re * (1 : ℍ[ℝ]).re + (e 0).imI * (1 : ℍ[ℝ]).imI + (e 0).imJ * (1 : ℍ[ℝ]).imJ + (e 0).imK * (1 : ℍ[ℝ]).imK : ℝ) : ℂ)
    + -Complex.I * (((e 1).re * (1 : ℍ[ℝ]).re + (e 1).imI * (1 : ℍ[ℝ]).imI + (e 1).imJ * (1 : ℍ[ℝ]).imJ
      + (e 1).imK * (1 : ℍ[ℝ]).imK : ℝ) : ℂ) = 0
  simp [e]

theorem qP_ne (M : ℕ) : qP M 0 0 1 ≠ 0 := by
  show (1 : ℂ) * 1 * zf 1 ^ M ≠ 0
  rw [zf_one, one_pow]
  norm_num

theorem qM_ne (M : ℕ) : qM M 1 1 1 ≠ 0 := by
  show zf 1 ^ M * (-(1 / 2) * (zf 1 * zf 1 - wf 1 * wf 1) * (-(1 / 2) * (zf 1 * zf 1 - wf 1 * wf 1))) ≠ 0
  rw [zf_one, wf_one, one_pow]
  norm_num

/-! ### 固有値の全体 -/

/-- 種類：定理（重）。C の固有値は ±n（n ≥ 3）に限る -/
theorem curl_eigenvalue {q : Fin 3 → Fin 3 → S3 → ℂ} (h : IsTT q) {c : ℂ} (hc : ∀ a b p, curlT q a b p = c * q a b p)
    (hne : ∃ a b p, q a b p ≠ 0) : ∃ n : ℕ, 3 ≤ n ∧ (c = n ∨ c = -n) := by
  have hcc : ∀ a b p, curlT (curlT q) a b p = c ^ 2 * q a b p := by
    intro a b p
    have e : curlT q = fun a b p => c * q a b p + 0 * q a b p :=
      funext fun a => funext fun b => funext fun p => by rw [hc, zero_mul, add_zero]
    conv_lhs => rw [e]
    rw [curl_lc h h, hc]
    ring
  have hl : ∀ a b p, lap (q a b) p = -((c - 1) * (c - 3)) * q a b p := fun a b p => by
    rw [lap_component h, hcc, hc]
    ring
  have ex : ∃ N : ℕ, (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2) := by
    by_contra hN
    push_neg at hN
    obtain ⟨a, b, p, hp⟩ := hne
    exact hp (lap_eigen_zero (h.sm a b) _ (hl a b) (fun n hn => absurd hn (hN n)) p)
  obtain ⟨N, hN⟩ := ex
  have f : (c - (N + 3)) * (c - (1 - N)) = 0 := by linear_combination hN
  rcases mul_eq_zero.mp f with k | k
  · exact ⟨N + 3, by omega, Or.inl (by push_cast; linear_combination k)⟩
  · have e : c = ((1 - (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination k
    have b := curl_bound h (r := 1 - (N : ℝ)) (fun a b p => by rw [← e]; exact hc a b p) hne
    have hN4 : 4 ≤ N := by
      by_contra hlt
      have h3 : N ≤ 3 := by omega
      have h3r : (N : ℝ) ≤ 3 := by exact_mod_cast h3
      have h0r : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN4
    exact ⟨m + 3, by omega, Or.inr (by push_cast at k ⊢; linear_combination k)⟩

/-- 種類：定理（重）。S³ の上のなめらかな TT テンソルでの、回転 C の固有値の全体は ±n（n ≥ 3） -/
theorem curl_spectrum (c : ℂ) :
    (∃ q, IsTT q ∧ (∃ a b p, q a b p ≠ 0) ∧ ∀ a b p, curlT q a b p = c * q a b p)
      ↔ ∃ n : ℕ, 3 ≤ n ∧ (c = n ∨ c = -n) := by
  constructor
  · rintro ⟨q, h, hne, hc⟩
    exact curl_eigenvalue h hc hne
  · rintro ⟨n, hn, hc⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hn
    rcases hc with rfl | rfl
    · exact ⟨qP M, (qP_tt M).1, ⟨0, 0, 1, qP_ne M⟩, fun a b p => by rw [(qP_tt M).2]; push_cast; ring⟩
    · exact ⟨qM M, (qM_tt M).1, ⟨1, 1, 1, qM_ne M⟩, fun a b p => by rw [(qM_tt M).2]; push_cast; ring⟩

/-- 種類：定理（重）。S³ の上のなめらかな TT テンソルでの、∇² の固有値の全体は −(n² − 3)（n ≥ 3） -/
theorem lapT_spectrum (κ : ℂ) :
    (∃ q, IsTT q ∧ (∃ a b p, q a b p ≠ 0) ∧ ∀ a b p, lapT q a b p = -κ * q a b p)
      ↔ ∃ n : ℕ, 3 ≤ n ∧ κ = (n : ℂ) ^ 2 - 3 := by
  constructor
  · rintro ⟨q, h, hne, hl⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (κ + 3) (n := 2) (by norm_num)
    have hcc : ∀ a b p, curlT (curlT q) a b p = s ^ 2 * q a b p := fun a b p => by
      have k := lapT_eq h a b p
      rw [hl] at k
      rw [hs]
      linear_combination k
    have fin : ∀ n : ℕ, (s = n ∨ s = -n) → κ = (n : ℂ) ^ 2 - 3 := by
      rintro n (rfl | rfl)
      · linear_combination -hs
      · linear_combination -hs
    by_cases z : ∃ a b p, 1 * curlT q a b p + s * q a b p ≠ 0
    · obtain ⟨n, hn, k⟩ := curl_eigenvalue ((curl_tt h).lc h 1 s) (c := s) (fun a b p => by
        rw [curl_lc (curl_tt h) h, hcc]
        ring) z
      exact ⟨n, hn, fin n k⟩
    · push_neg at z
      obtain ⟨n, hn, k⟩ := curl_eigenvalue h (c := -s) (fun a b p => by linear_combination z a b p) hne
      refine ⟨n, hn, fin n ?_⟩
      rcases k with k | k
      · exact Or.inr (by linear_combination -k)
      · exact Or.inl (by linear_combination -k)
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨qP M, (qP_tt M).1, ⟨0, 0, 1, qP_ne M⟩, fun a b p => ?_⟩
    have e : curlT (qP M) = fun a b p => ((M : ℂ) + 3) * qP M a b p + 0 * qP M a b p :=
      funext fun a => funext fun b => funext fun p => by rw [(qP_tt M).2, zero_mul, add_zero]
    have k : curlT (curlT (qP M)) a b p = ((M : ℂ) + 3) ^ 2 * qP M a b p := by
      conv_lhs => rw [e]
      rw [curl_lc (qP_tt M).1 (qP_tt M).1, (qP_tt M).2]
      ring
    rw [lapT_eq (qP_tt M).1, k]
    push_cast
    ring

end CFT.TTS3
