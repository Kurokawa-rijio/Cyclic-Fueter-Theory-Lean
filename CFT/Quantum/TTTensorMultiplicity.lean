/-
  鍵 K3（XV.9 の縮退度）：S³ の上の TT テンソルの固有空間の次元。

  V_c = { q : なめらかな TT テンソル、Cq = cq }（複素線形空間、`eigC`）に、二組の回転が作用する。
  * 右からの回転の Lie 微分 𝒥_k q_ab = X_k q_ab + 2ε_kad q_db + 2ε_kbd q_ad（`jd`、∇_k とは回転の係数が 2 倍違う）
  * 左からの回転 Y_k q_ab（`yd`）
  どちらも V_c を保ち、互いに可換で、[𝒥_a, 𝒥_b] = −2ε_abc 𝒥_c、[Y_a, Y_b] = 2ε_abc Y_c。Casimir は積の形になる：
      Σ𝒥_k² = −(C + 1)(C + 3)、 ΣY_k² = −(C − 1)(C − 3)
  C = n なら (2J + 1, 2j + 1) = (n + 2, n − 2)、C = −n なら (n − 2, n + 2)。両方の最高ウェイトのベクトルは定数倍を除いて一つなので
      dim V_n = dim V_{−n} = (n − 2)(n + 2) = n² − 4（`finrank_eigC`）
      dim { ∇²q = −(n² − 3)q } = 2(n² − 4)（`finrank_eigL`）
  次元は複素線形空間としての次元（複素数値のテンソル）。実数値のテンソルの実次元については、ここでは定理にしていない。
  表現の分解の一般論（Peter–Weyl、Weyl の完全可約性、Clebsch–Gordan）は使わない。
-/
import CFT.Quantum.S3LeftFrame
import CFT.Quantum.Sl2Multiplicity

set_option maxHeartbeats 2000000

namespace CFT.TTS3

open Quaternion CFT.S3Dirac CFT.S3Op CFT.Sl2Mult Module

attribute [local instance] CFT.S3Op.instMeasS3 CFT.S3Op.instBorelS3

/-- テンソルの成分の空間 -/
abbrev T3 : Type := Fin 3 → Fin 3 → S3 → ℂ

/-! ### 右からの回転の Lie 微分 -/

/-- Lie 微分 𝒥_k q_ab = X_k q_ab + 2ε_kad q_db + 2ε_kbd q_ad（定義） -/
noncomputable def jd (k : Fin 3) (q : T3) (a b : Fin 3) (p : S3) : ℂ :=
  Xd k (q a b) p + 2 * ∑ d, ec k a d * q d b p + 2 * ∑ d, ec k b d * q a d p

/-- 種類：定理。jd は枠の括弧から決まる Lie 微分：(L_k q)(X_a, X_b) = X_k q_ab − q([X_k, X_a], X_b) − q(X_a, [X_k, X_b])、
    [X_k, X_a] = Σ_d (−2ε_kad) X_d -/
theorem jd_lie (k : Fin 3) (q : T3) (a b : Fin 3) (p : S3) :
    jd k q a b p = Xd k (q a b) p - ∑ d, (-(2 * ec k a d)) * q d b p - ∑ d, (-(2 * ec k b d)) * q a d p := by
  unfold jd
  simp only [Fin.sum_univ_three]
  ring

theorem jd_exp (k : Fin 3) (q : T3) (a b : Fin 3) (p : S3) :
    jd k q a b p = Xd k (q a b) p + 2 * (ec k a 0 * q 0 b p + ec k a 1 * q 1 b p + ec k a 2 * q 2 b p)
      + 2 * (ec k b 0 * q a 0 p + ec k b 1 * q a 1 p + ec k b 2 * q a 2 p) := by
  unfold jd
  rw [Fin.sum_univ_three, Fin.sum_univ_three]

theorem sm3 {f g l : S3 → ℂ} (hf : Sm f) (hg : Sm g) (hl : Sm l) (x y z : ℂ) :
    Sm fun p => 2 * (x * f p + y * g p + z * l p) :=
  Sm.cmul 2 (((Sm.cmul x hf).add (Sm.cmul y hg)).add (Sm.cmul z hl))

theorem Xd3 {f g l : S3 → ℂ} (hf : Sm f) (hg : Sm g) (hl : Sm l) (x y z : ℂ) (c : Fin 3) (p : S3) :
    Xd c (fun p => 2 * (x * f p + y * g p + z * l p)) p = 2 * (x * Xd c f p + y * Xd c g p + z * Xd c l p) := by
  rw [Xd_cmul 2 (((Sm.cmul x hf).add (Sm.cmul y hg)).add (Sm.cmul z hl)), Xd_add ((Sm.cmul x hf).add (Sm.cmul y hg)) (Sm.cmul z hl),
    Xd_add (Sm.cmul x hf) (Sm.cmul y hg), Xd_cmul x hf, Xd_cmul y hg, Xd_cmul z hl]

theorem jd_sm {q : T3} (h : ∀ a b, Sm (q a b)) (k a b : Fin 3) : Sm (jd k q a b) := by
  rw [show jd k q a b = fun p => _ from funext fun p => jd_exp k q a b p]
  exact (((h a b).xd k).add (sm3 (h 0 b) (h 1 b) (h 2 b) _ _ _)).add (sm3 (h a 0) (h a 1) (h a 2) _ _ _)

theorem Xd_jd {q : T3} (h : ∀ a b, Sm (q a b)) (c k a b : Fin 3) (p : S3) :
    Xd c (jd k q a b) p = Xd c (Xd k (q a b)) p
      + 2 * (ec k a 0 * Xd c (q 0 b) p + ec k a 1 * Xd c (q 1 b) p + ec k a 2 * Xd c (q 2 b) p)
      + 2 * (ec k b 0 * Xd c (q a 0) p + ec k b 1 * Xd c (q a 1) p + ec k b 2 * Xd c (q a 2) p) := by
  have s1 := sm3 (h 0 b) (h 1 b) (h 2 b) (ec k a 0) (ec k a 1) (ec k a 2)
  have s2 := sm3 (h a 0) (h a 1) (h a 2) (ec k b 0) (ec k b 1) (ec k b 2)
  rw [show jd k q a b = fun p => _ from funext fun p => jd_exp k q a b p, Xd_add (((h a b).xd k).add s1) s2,
    Xd_add ((h a b).xd k) s1, Xd3 (h 0 b) (h 1 b) (h 2 b), Xd3 (h a 0) (h a 1) (h a 2)]

/-- TT テンソルについて使う関係の一覧 -/
theorem IsTT.all {q : T3} (h : IsTT q) (p : S3) :
    ((Xd 0 (q 0 0) p + Xd 1 (q 0 1) p + Xd 2 (q 0 2) p = 0) ∧ (Xd 0 (q 0 1) p + Xd 1 (q 1 1) p + Xd 2 (q 1 2) p = 0) ∧
      (Xd 0 (q 0 2) p + Xd 1 (q 1 2) p + Xd 2 (q 2 2) p = 0)) ∧
    ((∀ c, Xd c (Xd 0 (q 0 0)) p + Xd c (Xd 1 (q 0 1)) p + Xd c (Xd 2 (q 0 2)) p = 0) ∧
      (∀ c, Xd c (Xd 0 (q 0 1)) p + Xd c (Xd 1 (q 1 1)) p + Xd c (Xd 2 (q 1 2)) p = 0) ∧
      (∀ c, Xd c (Xd 0 (q 0 2)) p + Xd c (Xd 1 (q 1 2)) p + Xd c (Xd 2 (q 2 2)) p = 0)) ∧
    (q 0 0 p + q 1 1 p + q 2 2 p = 0) ∧ (∀ c, Xd c (q 0 0) p + Xd c (q 1 1) p + Xd c (q 2 2) p = 0) ∧
    (∀ c d, Xd c (Xd d (q 0 0)) p + Xd c (Xd d (q 1 1)) p + Xd c (Xd d (q 2 2)) p = 0) := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  refine ⟨⟨?_, ?_, h.div 2 p⟩, ⟨fun c => ?_, fun c => ?_, fun c => h.ddiv 2 c p⟩, h.tr p, fun c => h.dtr c p, fun c d => ?_⟩
  · have k := h.div 0 p
    rwa [s10, s20] at k
  · have k := h.div 1 p
    rwa [s21] at k
  · have k := h.ddiv 0 c p
    rwa [s10, s20] at k
  · have k := h.ddiv 1 c p
    rwa [s21] at k
  · have k := Xd_zero_of (fun p => h.dtr d p) c p
    rwa [Xd_add (((h.sm 0 0).xd d).add ((h.sm 1 1).xd d)) ((h.sm 2 2).xd d), Xd_add ((h.sm 0 0).xd d) ((h.sm 1 1).xd d)] at k

/-- 種類：定理。𝒥_k は TT を保つ -/
theorem jd_tt {q : T3} (h : IsTT q) (k : Fin 3) : IsTT (jd k q) := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  refine ⟨fun a b => jd_sm h.sm k a b, fun a b => funext fun p => ?_, fun p => ?_, fun b p => ?_⟩
  · rw [jd_exp, jd_exp]
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> simp only [s10, s20, s21] <;> ring
  · obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
    rw [jd_exp, jd_exp, jd_exp]
    rcases fin3 k with rfl | rfl | rfl <;> simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
    · linear_combination (1 : ℂ) * dt 0
    · linear_combination (1 : ℂ) * dt 1
    · linear_combination (1 : ℂ) * dt 2
  · have c01 := fun i j => comm01 (h.sm i j) p
    have c12 := fun i j => comm12 (h.sm i j) p
    have c20 := fun i j => comm20 (h.sm i j) p
    obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
    rw [Xd_jd h.sm, Xd_jd h.sm, Xd_jd h.sm]
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
    · linear_combination (-1 : ℂ) * c01 0 1 + (1 : ℂ) * c20 0 2 + (1 : ℂ) * ddv0 0
    · linear_combination (-1 : ℂ) * c01 1 1 + (1 : ℂ) * c20 1 2 + (1 : ℂ) * ddv1 0 + (2 : ℂ) * dv2
    · linear_combination (-1 : ℂ) * c01 1 2 + (1 : ℂ) * c20 2 2 + (-2 : ℂ) * dv1 + (1 : ℂ) * ddv2 0
    · linear_combination (1 : ℂ) * c01 0 0 + (-1 : ℂ) * c12 0 2 + (1 : ℂ) * ddv0 1 + (-2 : ℂ) * dv2
    · linear_combination (1 : ℂ) * c01 0 1 + (-1 : ℂ) * c12 1 2 + (1 : ℂ) * ddv1 1
    · linear_combination (1 : ℂ) * c01 0 2 + (-1 : ℂ) * c12 2 2 + (2 : ℂ) * dv0 + (1 : ℂ) * ddv2 1
    · linear_combination (1 : ℂ) * c12 0 1 + (-1 : ℂ) * c20 0 0 + (1 : ℂ) * ddv0 2 + (2 : ℂ) * dv1
    · linear_combination (1 : ℂ) * c12 1 1 + (-1 : ℂ) * c20 0 1 + (-2 : ℂ) * dv0 + (1 : ℂ) * ddv1 2
    · linear_combination (1 : ℂ) * c12 1 2 + (-1 : ℂ) * c20 0 2 + (1 : ℂ) * ddv2 2

/-- 種類：定理（重）。𝒥_k は D と可換 -/
theorem dT_jd {q : T3} (h : IsTT q) (k a b : Fin 3) (p : S3) : dT (jd k q) a b p = jd k (dT q) a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
  have d0 : ∀ c b, Xd c (dT q 0 b) p = Xd c (Xd 1 (q 2 b)) p - Xd c (Xd 2 (q 1 b)) p := fun c b =>
    Xd_diff ((h.sm 2 b).xd 1) ((h.sm 1 b).xd 2) c p
  have d1 : ∀ c b, Xd c (dT q 1 b) p = Xd c (Xd 2 (q 0 b)) p - Xd c (Xd 0 (q 2 b)) p := fun c b =>
    Xd_diff ((h.sm 0 b).xd 2) ((h.sm 2 b).xd 0) c p
  have d2 : ∀ c b, Xd c (dT q 2 b) p = Xd c (Xd 0 (q 1 b)) p - Xd c (Xd 1 (q 0 b)) p := fun c b =>
    Xd_diff ((h.sm 1 b).xd 0) ((h.sm 0 b).xd 1) c p
  rw [jd_exp]
  rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [dT0, dT1, dT2, d0, d1, d2, Xd_jd h.sm, ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
  · linear_combination (-1 : ℂ) * c01 0 2 + (-1 : ℂ) * c20 0 1
  · linear_combination (-1 : ℂ) * c01 1 2 + (-1 : ℂ) * c20 1 1
  · linear_combination (-1 : ℂ) * c01 2 2 + (-1 : ℂ) * c20 1 2
  · linear_combination (1 : ℂ) * c20 0 0
  · linear_combination (1 : ℂ) * c20 0 1
  · linear_combination (1 : ℂ) * c20 0 2
  · linear_combination (1 : ℂ) * c01 0 0
  · linear_combination (1 : ℂ) * c01 0 1
  · linear_combination (1 : ℂ) * c01 0 2
  · linear_combination (1 : ℂ) * c12 0 1
  · linear_combination (1 : ℂ) * c12 1 1
  · linear_combination (1 : ℂ) * c12 1 2
  · linear_combination (-1 : ℂ) * c01 0 2 + (-1 : ℂ) * c12 0 0
  · linear_combination (-1 : ℂ) * c01 1 2 + (-1 : ℂ) * c12 0 1
  · linear_combination (-1 : ℂ) * c01 2 2 + (-1 : ℂ) * c12 0 2
  · linear_combination (1 : ℂ) * c01 0 1
  · linear_combination (1 : ℂ) * c01 1 1
  · linear_combination (1 : ℂ) * c01 1 2
  · linear_combination (1 : ℂ) * c12 0 2
  · linear_combination (1 : ℂ) * c12 1 2
  · linear_combination (1 : ℂ) * c12 2 2
  · linear_combination (1 : ℂ) * c20 0 2
  · linear_combination (1 : ℂ) * c20 1 2
  · linear_combination (1 : ℂ) * c20 2 2
  · linear_combination (-1 : ℂ) * c12 0 0 + (-1 : ℂ) * c20 0 1
  · linear_combination (-1 : ℂ) * c12 0 1 + (-1 : ℂ) * c20 1 1
  · linear_combination (-1 : ℂ) * c12 0 2 + (-1 : ℂ) * c20 1 2

/-- 種類：定理（重）。[𝒥_1, 𝒥_2] = −2𝒥_3 -/
theorem jd_comm01 {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) :
    jd 0 (jd 1 q) a b p - jd 1 (jd 0 q) a b p = -2 * jd 2 q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
  rw [jd_exp 0 (jd 1 q), jd_exp 1 (jd 0 q), Xd_jd h.sm, Xd_jd h.sm]
  simp only [jd_exp]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
  · linear_combination (1 : ℂ) * c01 0 0
  · linear_combination (1 : ℂ) * c01 0 1
  · linear_combination (1 : ℂ) * c01 0 2
  · linear_combination (1 : ℂ) * c01 0 1
  · linear_combination (1 : ℂ) * c01 1 1
  · linear_combination (1 : ℂ) * c01 1 2
  · linear_combination (1 : ℂ) * c01 0 2
  · linear_combination (1 : ℂ) * c01 1 2
  · linear_combination (1 : ℂ) * c01 2 2

/-- 種類：定理（重）。[𝒥_2, 𝒥_3] = −2𝒥_1 -/
theorem jd_comm12 {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) :
    jd 1 (jd 2 q) a b p - jd 2 (jd 1 q) a b p = -2 * jd 0 q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
  rw [jd_exp 1 (jd 2 q), jd_exp 2 (jd 1 q), Xd_jd h.sm, Xd_jd h.sm]
  simp only [jd_exp]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
  · linear_combination (1 : ℂ) * c12 0 0
  · linear_combination (1 : ℂ) * c12 0 1
  · linear_combination (1 : ℂ) * c12 0 2
  · linear_combination (1 : ℂ) * c12 0 1
  · linear_combination (1 : ℂ) * c12 1 1
  · linear_combination (1 : ℂ) * c12 1 2
  · linear_combination (1 : ℂ) * c12 0 2
  · linear_combination (1 : ℂ) * c12 1 2
  · linear_combination (1 : ℂ) * c12 2 2

/-- 種類：定理（重）。[𝒥_3, 𝒥_1] = −2𝒥_2 -/
theorem jd_comm20 {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) :
    jd 2 (jd 0 q) a b p - jd 0 (jd 2 q) a b p = -2 * jd 1 q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
  rw [jd_exp 2 (jd 0 q), jd_exp 0 (jd 2 q), Xd_jd h.sm, Xd_jd h.sm]
  simp only [jd_exp]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21]
  · linear_combination (1 : ℂ) * c20 0 0
  · linear_combination (1 : ℂ) * c20 0 1
  · linear_combination (1 : ℂ) * c20 0 2
  · linear_combination (1 : ℂ) * c20 0 1
  · linear_combination (1 : ℂ) * c20 1 1
  · linear_combination (1 : ℂ) * c20 1 2
  · linear_combination (1 : ℂ) * c20 0 2
  · linear_combination (1 : ℂ) * c20 1 2
  · linear_combination (1 : ℂ) * c20 2 2

/-- 種類：定理（重）。Σ𝒥_k² = ΣX_k² − 8D − 24 -/
theorem jd_cas {q : T3} (h : IsTT q) (a b : Fin 3) (p : S3) :
    jd 0 (jd 0 q) a b p + jd 1 (jd 1 q) a b p + jd 2 (jd 2 q) a b p
      = lap (q a b) p - 8 * dT q a b p - 24 * q a b p := by
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have c01 := fun i j => comm01 (h.sm i j) p
  have c12 := fun i j => comm12 (h.sm i j) p
  have c20 := fun i j => comm20 (h.sm i j) p
  obtain ⟨⟨dv0, dv1, dv2⟩, ⟨ddv0, ddv1, ddv2⟩, tr0, dt, ddt⟩ := h.all p
  rw [jd_exp 0 (jd 0 q), jd_exp 1 (jd 1 q), jd_exp 2 (jd 2 q), Xd_jd h.sm, Xd_jd h.sm, Xd_jd h.sm, lap_three]
  simp only [jd_exp]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21, dT0, dT1, dT2]
  · linear_combination (8 : ℂ) * tr0
  · linear_combination (-2 : ℂ) * c01 0 0 + (-2 : ℂ) * c01 1 1 + (-2 : ℂ) * c01 2 2 + (4 : ℂ) * dv2 + (2 : ℂ) * ddt 0 1 + (-2 : ℂ) * ddt 1 0
  · linear_combination (-4 : ℂ) * dv1 + (4 : ℂ) * dt 1
  · linear_combination (2 : ℂ) * c01 0 0 + (2 : ℂ) * c01 1 1 + (2 : ℂ) * c01 2 2 + (-4 : ℂ) * dv2 + (-2 : ℂ) * ddt 0 1 + (2 : ℂ) * ddt 1 0
  · linear_combination (8 : ℂ) * tr0
  · linear_combination (4 : ℂ) * dv0 + (-4 : ℂ) * dt 0
  · linear_combination (4 : ℂ) * dv1 + (-4 : ℂ) * dt 1
  · linear_combination (-4 : ℂ) * dv0 + (4 : ℂ) * dt 0
  · linear_combination (8 : ℂ) * tr0

/-! ### 左からの回転 -/

/-- 左からの回転 (Y_k q)_ab = Y_k(q_ab)（定義） -/
noncomputable def yd (k : Fin 3) (q : T3) (a b : Fin 3) (p : S3) : ℂ := Yd k (q a b) p

theorem Yd_diff {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (a : Fin 3) (p : S3) :
    Yd a (fun p => f p - g p) p = Yd a f p - Yd a g p := by
  have e : (fun p => f p - g p) = fun p => 1 * f p + -1 * g p := funext fun p => by ring
  rw [e, Yd_lc hf hg]
  ring

theorem Yd_zero_of {f : S3 → ℂ} (h : ∀ p, f p = 0) (a : Fin 3) (p : S3) : Yd a f p = 0 := by
  rw [show f = fun _ => 0 from funext h, Yd_const]

theorem yd_tt {q : T3} (h : IsTT q) (k : Fin 3) : IsTT (yd k q) := by
  refine ⟨fun a b => Sm.yd (h.sm a b) k, fun a b => funext fun p => ?_, fun p => ?_, fun b p => ?_⟩
  · unfold yd
    rw [h.symm a b]
  · have t := Yd_zero_of h.tr k p
    rwa [Yd_add ((h.sm 0 0).add (h.sm 1 1)) (h.sm 2 2), Yd_add (h.sm 0 0) (h.sm 1 1)] at t
  · have t := Yd_zero_of (h.div b) k p
    rw [Yd_add (((h.sm 0 b).xd 0).add ((h.sm 1 b).xd 1)) ((h.sm 2 b).xd 2), Yd_add ((h.sm 0 b).xd 0) ((h.sm 1 b).xd 1),
      ← XY_comm (h.sm 0 b), ← XY_comm (h.sm 1 b), ← XY_comm (h.sm 2 b)] at t
    exact t

theorem dT_yd {q : T3} (h : IsTT q) (k a b : Fin 3) (p : S3) : dT (yd k q) a b p = yd k (dT q) a b p := by
  have x : ∀ c a b, Xd c (yd k q a b) p = Yd k (Xd c (q a b)) p := fun c a b => XY_comm (h.sm a b) c k p
  rcases fin3 a with rfl | rfl | rfl
  · rw [dT0, x, x]
    exact (Yd_diff ((h.sm 2 b).xd 1) ((h.sm 1 b).xd 2) k p).symm
  · rw [dT1, x, x]
    exact (Yd_diff ((h.sm 0 b).xd 2) ((h.sm 2 b).xd 0) k p).symm
  · rw [dT2, x, x]
    exact (Yd_diff ((h.sm 1 b).xd 0) ((h.sm 0 b).xd 1) k p).symm

/-- 種類：定理。左右の回転は可換 -/
theorem jd_yd {q : T3} (h : IsTT q) (k l a b : Fin 3) (p : S3) : jd k (yd l q) a b p = yd l (jd k q) a b p := by
  have s1 := sm3 (h.sm 0 b) (h.sm 1 b) (h.sm 2 b) (ec k a 0) (ec k a 1) (ec k a 2)
  have s2 := sm3 (h.sm a 0) (h.sm a 1) (h.sm a 2) (ec k b 0) (ec k b 1) (ec k b 2)
  have y3 : ∀ {f g m : S3 → ℂ}, Sm f → Sm g → Sm m → ∀ x y z : ℂ,
      Yd l (fun p => 2 * (x * f p + y * g p + z * m p)) p = 2 * (x * Yd l f p + y * Yd l g p + z * Yd l m p) := by
    intro f g m hf hg hm x y z
    rw [Yd_cmul 2 (((Sm.cmul x hf).add (Sm.cmul y hg)).add (Sm.cmul z hm)),
      Yd_add ((Sm.cmul x hf).add (Sm.cmul y hg)) (Sm.cmul z hm), Yd_add (Sm.cmul x hf) (Sm.cmul y hg), Yd_cmul x hf,
      Yd_cmul y hg, Yd_cmul z hm]
  have r : yd l (jd k q) a b p = Yd l (fun p => Xd k (q a b) p
      + 2 * (ec k a 0 * q 0 b p + ec k a 1 * q 1 b p + ec k a 2 * q 2 b p)
      + 2 * (ec k b 0 * q a 0 p + ec k b 1 * q a 1 p + ec k b 2 * q a 2 p)) p := by
    unfold yd
    rw [show jd k q a b = fun p => _ from funext fun p => jd_exp k q a b p]
  rw [r, Yd_add (((h.sm a b).xd k).add s1) s2, Yd_add ((h.sm a b).xd k) s1, y3 (h.sm 0 b) (h.sm 1 b) (h.sm 2 b),
    y3 (h.sm a 0) (h.sm a 1) (h.sm a 2), jd_exp, ← XY_comm (h.sm a b)]
  rfl

/-! ### 固有空間 -/

theorem IsTT.add' {q r : T3} (h : IsTT q) (k : IsTT r) : IsTT (q + r) := by
  have e : q + r = fun a b p => 1 * q a b p + 1 * r a b p :=
    funext fun a => funext fun b => funext fun p => by rw [one_mul, one_mul]; rfl
  rw [e]
  exact h.lc k 1 1

theorem IsTT.smul' {q : T3} (h : IsTT q) (c : ℂ) : IsTT (c • q) := by
  have e : c • q = fun a b p => c * q a b p + 0 * q a b p :=
    funext fun a => funext fun b => funext fun p => by rw [zero_mul, add_zero]; rfl
  rw [e]
  exact h.lc h c 0

theorem IsTT.zero : IsTT (0 : T3) :=
  ⟨fun _ _ => Sm.const 0, fun _ _ => rfl, fun _ => by show (0 : ℂ) + 0 + 0 = 0; ring,
    fun _ p => by
      have z : ∀ (c a b : Fin 3), Xd c ((0 : T3) a b) p = 0 := fun c _ _ => Xd_const (0 : ℂ) c p
      rw [z, z, z]; ring⟩

theorem dT_add {q r : T3} (h : IsTT q) (k : IsTT r) (a b : Fin 3) (p : S3) : dT (q + r) a b p = dT q a b p + dT r a b p := by
  have e : q + r = fun a b p => 1 * q a b p + 1 * r a b p :=
    funext fun a => funext fun b => funext fun p => by rw [one_mul, one_mul]; rfl
  rw [e, dT_lc h k, one_mul, one_mul]

theorem dT_smul {q : T3} (h : IsTT q) (c : ℂ) (a b : Fin 3) (p : S3) : dT (c • q) a b p = c * dT q a b p := by
  have e : c • q = fun a b p => c * q a b p + 0 * q a b p :=
    funext fun a => funext fun b => funext fun p => by rw [zero_mul, add_zero]; rfl
  rw [e, dT_lc h h, zero_mul, add_zero]

/-- 固有空間 V_c = { q : なめらかな TT テンソル、Cq = cq }（定義、複素線形空間） -/
noncomputable def eigC (c : ℂ) : Submodule ℂ T3 where
  carrier := {q | IsTT q ∧ ∀ a b p, curlT q a b p = c * q a b p}
  zero_mem' := ⟨IsTT.zero, fun a b p => by
    rw [curl_eq IsTT.zero]
    have k := dT_smul IsTT.zero 0 a b p
    rw [zero_smul, zero_mul] at k
    rw [k]
    show (0 : ℂ) + 3 * 0 = c * 0
    ring⟩
  add_mem' := by
    rintro q r ⟨h, hc⟩ ⟨k, kc⟩
    refine ⟨h.add' k, fun a b p => ?_⟩
    have x := hc a b p
    have y := kc a b p
    rw [curl_eq h] at x
    rw [curl_eq k] at y
    rw [curl_eq (h.add' k), dT_add h k]
    show _ + 3 * (q a b p + r a b p) = c * (q a b p + r a b p)
    linear_combination x + y
  smul_mem' := by
    rintro t q ⟨h, hc⟩
    refine ⟨h.smul' t, fun a b p => ?_⟩
    have x := hc a b p
    rw [curl_eq h] at x
    rw [curl_eq (h.smul' t), dT_smul h]
    show _ + 3 * (t * q a b p) = c * (t * q a b p)
    linear_combination t * x

theorem mem_eigC {c : ℂ} {q : T3} : q ∈ eigC c ↔ IsTT q ∧ ∀ a b p, curlT q a b p = c * q a b p := Iff.rfl

/-- V_c の元では Dq = (c − 3)q -/
theorem eigC_dT {c : ℂ} {q : T3} (h : q ∈ eigC c) (a b : Fin 3) (p : S3) : dT q a b p = (c - 3) * q a b p := by
  have k := h.2 a b p
  rw [curl_eq h.1] at k
  linear_combination k

theorem mem_of_dT {c : ℂ} {q : T3} (h : IsTT q) (k : ∀ a b p, dT q a b p = (c - 3) * q a b p) : q ∈ eigC c :=
  ⟨h, fun a b p => by rw [curl_eq h, k]; ring⟩

theorem Xd_smul_fun {f : S3 → ℂ} (h : Sm f) (t : ℂ) (k : Fin 3) (p : S3) : Xd k (t • f) p = t * Xd k f p := Xd_cmul t h k p
theorem Yd_smul_fun {f : S3 → ℂ} (h : Sm f) (t : ℂ) (k : Fin 3) (p : S3) : Yd k (t • f) p = t * Yd k f p := Yd_cmul t h k p

theorem jd_add {q r : T3} (h : IsTT q) (s : IsTT r) (k a b : Fin 3) (p : S3) :
    jd k (q + r) a b p = jd k q a b p + jd k r a b p := by
  have x : Xd k ((q + r) a b) p = Xd k (q a b) p + Xd k (r a b) p := Xd_add (h.sm a b) (s.sm a b) k p
  have v : ∀ a b, (q + r) a b p = q a b p + r a b p := fun _ _ => rfl
  rw [jd_exp, jd_exp, jd_exp, x]
  simp only [v]
  ring

theorem jd_smul {q : T3} (h : IsTT q) (t : ℂ) (k a b : Fin 3) (p : S3) : jd k (t • q) a b p = t * jd k q a b p := by
  have x : Xd k ((t • q) a b) p = t * Xd k (q a b) p := Xd_cmul t (h.sm a b) k p
  have v : ∀ a b, (t • q) a b p = t * q a b p := fun _ _ => rfl
  rw [jd_exp, jd_exp, x]
  simp only [v]
  ring

theorem jd_mem {c : ℂ} {q : T3} (h : q ∈ eigC c) (k : Fin 3) : jd k q ∈ eigC c := by
  refine mem_of_dT (jd_tt h.1 k) fun a b p => ?_
  have e : dT q = (c - 3) • q := funext fun a => funext fun b => funext fun p => eigC_dT h a b p
  rw [dT_jd h.1, e, jd_smul h.1]

theorem yd_mem {c : ℂ} {q : T3} (h : q ∈ eigC c) (k : Fin 3) : yd k q ∈ eigC c := by
  refine mem_of_dT (yd_tt h.1 k) fun a b p => ?_
  have e : dT q = (c - 3) • q := funext fun a => funext fun b => funext fun p => eigC_dT h a b p
  rw [dT_yd h.1, e]
  exact Yd_cmul (c - 3) (h.1.sm a b) k p

/-- V_c の上の線形作用素としての 𝒥_k（定義） -/
noncomputable def opJ (c : ℂ) (k : Fin 3) : End ℂ (eigC c) where
  toFun q := ⟨jd k q.1, jd_mem q.2 k⟩
  map_add' q r := Subtype.ext (funext fun a => funext fun b => funext fun p => jd_add q.2.1 r.2.1 k a b p)
  map_smul' t q := Subtype.ext (funext fun a => funext fun b => funext fun p => jd_smul q.2.1 t k a b p)

/-- V_c の上の線形作用素としての Y_k（定義） -/
noncomputable def opY (c : ℂ) (k : Fin 3) : End ℂ (eigC c) where
  toFun q := ⟨yd k q.1, yd_mem q.2 k⟩
  map_add' q r := Subtype.ext (funext fun a => funext fun b => funext fun p => Yd_add (q.2.1.sm a b) (r.2.1.sm a b) k p)
  map_smul' t q := Subtype.ext (funext fun a => funext fun b => funext fun p => Yd_cmul t (q.2.1.sm a b) k p)

theorem eigC_ext {c : ℂ} {q r : eigC c} (h : ∀ a b p, q.1 a b p = r.1 a b p) : q = r :=
  Subtype.ext (funext fun a => funext fun b => funext fun p => h a b p)

/-- V_c の成分の ΣX_a² の固有値 -/
theorem eigC_lap {c : ℂ} {q : T3} (h : q ∈ eigC c) (a b : Fin 3) (p : S3) : lap (q a b) p = -((c - 1) * (c - 3)) * q a b p := by
  have e : dT q = (c - 3) • q := funext fun a => funext fun b => funext fun p => eigC_dT h a b p
  have k := dT_sq h.1 a b p
  have k2 : dT (dT q) a b p = (c - 3) * ((c - 3) * q a b p) := by
    conv_lhs => rw [e]
    rw [dT_smul h.1, eigC_dT h]
  rw [k2, eigC_dT h] at k
  linear_combination k

/-! ### 内積 -/

/-- 内積 ⟨u, v⟩ = Σ_ab mean (u_ab conj v_ab)（定義） -/
noncomputable def pr (u v : T3) : ℂ := ∑ a, ∑ b, mean (fun p => u a b p * bar (v a b) p)

theorem bar_lc (f g : S3 → ℂ) (p : S3) (x : ℂ) : (starRingEnd ℂ) (x * f p) = (starRingEnd ℂ) x * bar f p := map_mul _ _ _

theorem mean_mul_smooth {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) : Continuous fun p => f p * bar g p :=
  (hf.mul (bar_sm hg)).continuous

theorem pr_add_left {u v w : T3} (hu : IsTT u) (hv : IsTT v) (hw : IsTT w) : pr (u + v) w = pr u w + pr v w := by
  unfold pr
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mean_add (mean_mul_smooth (hu.sm a b) (hw.sm a b)) (mean_mul_smooth (hv.sm a b) (hw.sm a b))]
  congr 1
  funext p
  exact add_mul _ _ _

theorem pr_add_right {u v w : T3} (hu : IsTT u) (hv : IsTT v) (hw : IsTT w) : pr u (v + w) = pr u v + pr u w := by
  unfold pr
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mean_add (mean_mul_smooth (hu.sm a b) (hv.sm a b)) (mean_mul_smooth (hu.sm a b) (hw.sm a b))]
  congr 1
  funext p
  show u a b p * (starRingEnd ℂ) (v a b p + w a b p) = _
  rw [map_add, mul_add]
  rfl

theorem pr_smul_left (t : ℂ) (u v : T3) : pr (t • u) v = t * pr u v := by
  unfold pr
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mean_cmul]
  congr 1
  funext p
  exact mul_assoc _ _ _

theorem pr_smul_right (t : ℂ) (u v : T3) : pr u (t • v) = (starRingEnd ℂ) t * pr u v := by
  unfold pr
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mean_cmul]
  congr 1
  funext p
  show u a b p * (starRingEnd ℂ) (t * v a b p) = (starRingEnd ℂ) t * (u a b p * (starRingEnd ℂ) (v a b p))
  rw [map_mul]
  ring

/-- 種類：定理。正値性：⟨v, v⟩ = 0 なら v = 0 -/
theorem pr_pos {v : T3} (h : IsTT v) (h0 : pr v v = 0) (a b : Fin 3) (p : S3) : v a b p = 0 := by
  have ex : ∀ a b, ∃ r : ℝ, 0 ≤ r ∧ mean (fun p => v a b p * bar (v a b) p) = (r : ℂ) := fun a b => by
    obtain ⟨r, hr, e⟩ := mean_nonneg (f := fun p => Complex.normSq (v a b p)) fun p => Complex.normSq_nonneg _
    exact ⟨r, hr, by rw [← e]; congr 1; funext p; exact bar_mul _ p⟩
  choose r hr er using ex
  have s : ((∑ a, ∑ b, r a b : ℝ) : ℂ) = 0 := by
    rw [← h0]
    unfold pr
    simp only [er, Complex.ofReal_sum]
  have s0 : ∑ a, ∑ b, r a b = 0 := Complex.ofReal_eq_zero.mp s
  have s1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hr a b).mp s0 a (Finset.mem_univ a)
  have s2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hr a b).mp s1 b (Finset.mem_univ b)
  have z : mean (fun p => ((Complex.normSq (v a b p) : ℝ) : ℂ)) = 0 := by
    have e := er a b
    rw [s2, Complex.ofReal_zero] at e
    rw [← e]
    congr 1
    funext p
    exact (bar_mul _ p).symm
  exact Complex.normSq_eq_zero.mp (eq_zero_of_mean (Complex.continuous_normSq.comp (h.sm a b).continuous)
    (fun p => Complex.normSq_nonneg _) z p)

/-- 種類：定理。Y_k は反エルミート -/
theorem pr_yd {u v : T3} (hu : IsTT u) (hv : IsTT v) (k : Fin 3) : pr (yd k u) v = -pr u (yd k v) := by
  unfold pr
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have t := mean_ibpY (hu.sm a b) (bar_sm (hv.sm a b)) k
  rw [Yd_bar (hv.sm a b)] at t
  exact t

/-- 種類：定理。𝒥_k は反エルミート（部分積分と、回転の係数 2ε が実で反対称なこと） -/
theorem pr_jd {u v : T3} (hu : IsTT u) (hv : IsTT v) (k : Fin 3) : pr (jd k u) v = -pr u (jd k v) := by
  have M : ∀ a b a' b', Sm fun p => u a b p * bar (v a' b') p := fun a b a' b' => (hu.sm a b).mul (bar_sm (hv.sm a' b'))
  have ecc : ∀ a b, (starRingEnd ℂ) (ec k a b) = ec k a b := fun a b => Complex.conj_ofReal _
  have two : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofReal 2
  have L : ∀ a b, mean (fun p => jd k u a b p * bar (v a b) p) = mean (fun p => Xd k (u a b) p * bar (v a b) p)
      + ((2 * ec k a 0) * mean (fun p => u 0 b p * bar (v a b) p) + (2 * ec k a 1) * mean (fun p => u 1 b p * bar (v a b) p)
        + (2 * ec k a 2) * mean (fun p => u 2 b p * bar (v a b) p))
      + ((2 * ec k b 0) * mean (fun p => u a 0 p * bar (v a b) p) + (2 * ec k b 1) * mean (fun p => u a 1 p * bar (v a b) p)
        + (2 * ec k b 2) * mean (fun p => u a 2 p * bar (v a b) p)) := by
    intro a b
    have s0 : Sm fun p => Xd k (u a b) p * bar (v a b) p := ((hu.sm a b).xd k).mul (bar_sm (hv.sm a b))
    have g : ∀ (x y z : ℂ) (f1 f2 f3 : S3 → ℂ), Sm f1 → Sm f2 → Sm f3 →
        Sm (fun p => (x * f1 p + y * f2 p) + z * f3 p) ∧
          mean (fun p => (x * f1 p + y * f2 p) + z * f3 p) = x * mean f1 + y * mean f2 + z * mean f3 := by
      intro x y z f1 f2 f3 h1 h2 h3
      refine ⟨((Sm.cmul x h1).add (Sm.cmul y h2)).add (Sm.cmul z h3), ?_⟩
      rw [mean_add ((Sm.cmul x h1).add (Sm.cmul y h2)).continuous (Sm.cmul z h3).continuous,
        mean_add (Sm.cmul x h1).continuous (Sm.cmul y h2).continuous, mean_cmul, mean_cmul, mean_cmul]
    obtain ⟨g1, e1⟩ := g (2 * ec k a 0) (2 * ec k a 1) (2 * ec k a 2) _ _ _ (M 0 b a b) (M 1 b a b) (M 2 b a b)
    obtain ⟨g2, e2⟩ := g (2 * ec k b 0) (2 * ec k b 1) (2 * ec k b 2) _ _ _ (M a 0 a b) (M a 1 a b) (M a 2 a b)
    rw [← e1, ← e2, ← mean_add s0.continuous g1.continuous, ← mean_add (s0.add g1).continuous g2.continuous]
    congr 1
    funext p
    rw [jd_exp]
    ring
  have R : ∀ a b, mean (fun p => u a b p * bar (jd k v a b) p) = mean (fun p => u a b p * bar (Xd k (v a b)) p)
      + ((2 * ec k a 0) * mean (fun p => u a b p * bar (v 0 b) p) + (2 * ec k a 1) * mean (fun p => u a b p * bar (v 1 b) p)
        + (2 * ec k a 2) * mean (fun p => u a b p * bar (v 2 b) p))
      + ((2 * ec k b 0) * mean (fun p => u a b p * bar (v a 0) p) + (2 * ec k b 1) * mean (fun p => u a b p * bar (v a 1) p)
        + (2 * ec k b 2) * mean (fun p => u a b p * bar (v a 2) p)) := by
    intro a b
    have s0 : Sm fun p => u a b p * bar (Xd k (v a b)) p := (hu.sm a b).mul (bar_sm ((hv.sm a b).xd k))
    have g : ∀ (x y z : ℂ) (f1 f2 f3 : S3 → ℂ), Sm f1 → Sm f2 → Sm f3 →
        Sm (fun p => (x * f1 p + y * f2 p) + z * f3 p) ∧
          mean (fun p => (x * f1 p + y * f2 p) + z * f3 p) = x * mean f1 + y * mean f2 + z * mean f3 := by
      intro x y z f1 f2 f3 h1 h2 h3
      refine ⟨((Sm.cmul x h1).add (Sm.cmul y h2)).add (Sm.cmul z h3), ?_⟩
      rw [mean_add ((Sm.cmul x h1).add (Sm.cmul y h2)).continuous (Sm.cmul z h3).continuous,
        mean_add (Sm.cmul x h1).continuous (Sm.cmul y h2).continuous, mean_cmul, mean_cmul, mean_cmul]
    obtain ⟨g1, e1⟩ := g (2 * ec k a 0) (2 * ec k a 1) (2 * ec k a 2) _ _ _ (M a b 0 b) (M a b 1 b) (M a b 2 b)
    obtain ⟨g2, e2⟩ := g (2 * ec k b 0) (2 * ec k b 1) (2 * ec k b 2) _ _ _ (M a b a 0) (M a b a 1) (M a b a 2)
    rw [← e1, ← e2, ← mean_add s0.continuous g1.continuous, ← mean_add (s0.add g1).continuous g2.continuous]
    congr 1
    funext p
    unfold bar
    rw [jd_exp]
    simp only [map_add, map_mul, ecc, two]
    ring
  have I1 : ∀ a b, mean (fun p => Xd k (u a b) p * bar (v a b) p) = -mean (fun p => u a b p * bar (Xd k (v a b)) p) := fun a b => by
    have t := mean_ibp (hu.sm a b) (bar_sm (hv.sm a b)) k
    rw [Xd_bar (hv.sm a b)] at t
    exact t
  unfold pr
  simp only [L, R, I1, Fin.sum_univ_three]
  rcases fin3 k with rfl | rfl | rfl <;> simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222] <;> ring

/-! ### sl(2) の三つ組 -/

theorem opJ_apply (c : ℂ) (k : Fin 3) (q : eigC c) (a b : Fin 3) (p : S3) : (opJ c k q).1 a b p = jd k q.1 a b p := rfl
theorem opY_apply (c : ℂ) (k : Fin 3) (q : eigC c) (a b : Fin 3) (p : S3) : (opY c k q).1 a b p = Yd k (q.1 a b) p := rfl

/-- 右の三つ組 -/
theorem tripleJ {c : ℂ} {d : ℕ} (hd : (c + 1) * (c + 3) = (d : ℂ) * ((d : ℂ) + 2)) :
    Triple (eOp (opJ c 0) (Complex.I • opJ c 1)) (fOp (opJ c 0) (Complex.I • opJ c 1)) (-Complex.I • opJ c 2) d := by
  have hI := Complex.I_sq
  refine triple_of (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · apply eigC_ext
    intro a b p
    show jd 0 (Complex.I • jd 1 v.1) a b p - Complex.I * jd 1 (jd 0 v.1) a b p = 2 * (-Complex.I * jd 2 v.1 a b p)
    rw [jd_smul (jd_tt v.2.1 1)]
    linear_combination Complex.I * jd_comm01 v.2.1 a b p
  · apply eigC_ext
    intro a b p
    show Complex.I * jd 1 (-Complex.I • jd 2 v.1) a b p - -Complex.I * jd 2 (Complex.I • jd 1 v.1) a b p = -2 * jd 0 v.1 a b p
    rw [jd_smul (jd_tt v.2.1 1), jd_smul (jd_tt v.2.1 2)]
    linear_combination jd_comm12 v.2.1 a b p - (jd 1 (jd 2 v.1) a b p - jd 2 (jd 1 v.1) a b p) * hI
  · apply eigC_ext
    intro a b p
    show -Complex.I * jd 2 (jd 0 v.1) a b p - jd 0 (-Complex.I • jd 2 v.1) a b p = 2 * (Complex.I * jd 1 v.1 a b p)
    rw [jd_smul (jd_tt v.2.1 2)]
    linear_combination (-Complex.I) * jd_comm20 v.2.1 a b p
  · apply eigC_ext
    intro a b p
    show jd 0 (jd 0 v.1) a b p - Complex.I * jd 1 (Complex.I • jd 1 v.1) a b p - -Complex.I * jd 2 (-Complex.I • jd 2 v.1) a b p
      = -((d : ℂ) * ((d : ℂ) + 2)) * v.1 a b p
    rw [jd_smul (jd_tt v.2.1 1), jd_smul (jd_tt v.2.1 2)]
    have k := jd_cas v.2.1 a b p
    rw [eigC_lap v.2, eigC_dT v.2] at k
    linear_combination k - v.1 a b p * hd - (jd 1 (jd 1 v.1) a b p + jd 2 (jd 2 v.1) a b p) * hI

/-- 左の三つ組（Y₂, iY₁, −iY₃ の順） -/
theorem tripleY {c : ℂ} {N : ℕ} (hN : (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2)) :
    Triple (eOp (opY c 1) (Complex.I • opY c 0)) (fOp (opY c 1) (Complex.I • opY c 0)) (-Complex.I • opY c 2) N := by
  have hI := Complex.I_sq
  have sy : ∀ (v : eigC c) (k a b : Fin 3), Sm (yd k v.1 a b) := fun v k a b => Sm.yd (v.2.1.sm a b) k
  refine triple_of (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · apply eigC_ext
    intro a b p
    have s := v.2.1.sm a b
    show Yd 1 (Complex.I • Yd 0 (v.1 a b)) p - Complex.I * Yd 0 (Yd 1 (v.1 a b)) p = 2 * (-Complex.I * Yd 2 (v.1 a b) p)
    rw [Yd_smul_fun (Sm.yd s 0)]
    linear_combination (-Complex.I) * commY01 s p
  · apply eigC_ext
    intro a b p
    have s := v.2.1.sm a b
    show Complex.I * Yd 0 (-Complex.I • Yd 2 (v.1 a b)) p - -Complex.I * Yd 2 (Complex.I • Yd 0 (v.1 a b)) p = -2 * Yd 1 (v.1 a b) p
    rw [Yd_smul_fun (Sm.yd s 0), Yd_smul_fun (Sm.yd s 2)]
    linear_combination -commY20 s p + (Yd 2 (Yd 0 (v.1 a b)) p - Yd 0 (Yd 2 (v.1 a b)) p) * hI
  · apply eigC_ext
    intro a b p
    have s := v.2.1.sm a b
    show -Complex.I * Yd 2 (Yd 1 (v.1 a b)) p - Yd 1 (-Complex.I • Yd 2 (v.1 a b)) p = 2 * (Complex.I * Yd 0 (v.1 a b) p)
    rw [Yd_smul_fun (Sm.yd s 2)]
    linear_combination Complex.I * commY12 s p
  · apply eigC_ext
    intro a b p
    have s := v.2.1.sm a b
    show Yd 1 (Yd 1 (v.1 a b)) p - Complex.I * Yd 0 (Complex.I • Yd 0 (v.1 a b)) p
      - -Complex.I * Yd 2 (-Complex.I • Yd 2 (v.1 a b)) p = -((N : ℂ) * ((N : ℂ) + 2)) * v.1 a b p
    rw [Yd_smul_fun (Sm.yd s 0), Yd_smul_fun (Sm.yd s 2)]
    have k := lapY_eq s p
    rw [eigC_lap v.2] at k
    linear_combination k - v.1 a b p * hN - (Yd 0 (Yd 0 (v.1 a b)) p + Yd 2 (Yd 2 (v.1 a b)) p) * hI

/-- V_c の上の内積 -/
theorem formV (c : ℂ) : HForm (V := eigC c) fun u v => pr u.1 v.1 where
  add_left u v w := pr_add_left u.2.1 v.2.1 w.2.1
  smul_left t u v := pr_smul_left t u.1 v.1
  add_right u v w := pr_add_right u.2.1 v.2.1 w.2.1
  smul_right t u v := pr_smul_right t u.1 v.1
  pos v h := eigC_ext fun a b p => pr_pos v.2.1 h a b p

theorem conjI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I

theorem adjJ (c : ℂ) : (∀ u v : eigC c, pr (opJ c 0 u).1 v.1 = -pr u.1 (opJ c 0 v).1) ∧
    ∀ u v : eigC c, pr ((Complex.I • opJ c 1) u).1 v.1 = pr u.1 ((Complex.I • opJ c 1) v).1 := by
  refine ⟨fun u v => pr_jd u.2.1 v.2.1 0, fun u v => ?_⟩
  show pr (Complex.I • jd 1 u.1) v.1 = pr u.1 (Complex.I • jd 1 v.1)
  rw [pr_smul_left, pr_smul_right, pr_jd u.2.1 v.2.1 1, conjI]
  ring

theorem adjY (c : ℂ) : (∀ u v : eigC c, pr (opY c 1 u).1 v.1 = -pr u.1 (opY c 1 v).1) ∧
    ∀ u v : eigC c, pr ((Complex.I • opY c 0) u).1 v.1 = pr u.1 ((Complex.I • opY c 0) v).1 := by
  refine ⟨fun u v => pr_yd u.2.1 v.2.1 1, fun u v => ?_⟩
  show pr (Complex.I • yd 0 u.1) v.1 = pr u.1 (Complex.I • yd 0 v.1)
  rw [pr_smul_left, pr_smul_right, pr_yd u.2.1 v.2.1 0, conjI]
  ring

/-! ### 有限次元 -/

/-- 種類：定理。(c − 1)(c − 3) = N(N + 2) なら V_c は有限次元 -/
theorem eigC_finite {c : ℂ} {N : ℕ} (hN : (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2)) : FiniteDimensional ℂ (eigC c) := by
  let Φ : eigC c →ₗ[ℂ] (Fin 3 → Fin 3 → (Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) → ℂ) :=
    { toFun := fun q a b i => mean fun p => mono i.1 i.2.1 i.2.2.1 i.2.2.2 p * q.1 a b p
      map_add' := fun q r => funext fun a => funext fun b => funext fun i => by
        show mean (fun p => mono i.1 i.2.1 i.2.2.1 i.2.2.2 p * (q.1 a b p + r.1 a b p)) = _ + _
        rw [← mean_add ((mono_sm _ _ _ _).mul (q.2.1.sm a b)).continuous ((mono_sm _ _ _ _).mul (r.2.1.sm a b)).continuous]
        congr 1
        funext p
        exact mul_add _ _ _
      map_smul' := fun t q => funext fun a => funext fun b => funext fun i => by
        show mean (fun p => mono i.1 i.2.1 i.2.2.1 i.2.2.2 p * (t * q.1 a b p)) = t * _
        rw [← mean_cmul]
        congr 1
        funext p
        ring }
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).mpr fun q hq => ?_)
  apply eigC_ext
  intro a b p
  refine zero_of_mono (q.2.1.sm a b) N (fun p => by rw [eigC_lap q.2, hN]) (fun x y z w e => ?_) p
  exact congrFun (congrFun (congrFun hq a) b) (⟨x, by omega⟩, ⟨y, by omega⟩, ⟨z, by omega⟩, ⟨w, by omega⟩)

/-! ### 最高ウェイトのベクトル -/

/-- 重みの成分 q(m̄, m̄) = q₁₁ − 2i q₁₂ − q₂₂（定義、m̄ = (1, −i, 0)） -/
noncomputable def topc (q : T3) (p : S3) : ℂ := q 0 0 p + (-2 * Complex.I) * q 0 1 p + (-1) * q 1 1 p

theorem topc_sm {q : T3} (h : IsTT q) : Sm (topc q) :=
  ((h.sm 0 0).add (Sm.cmul _ (h.sm 0 1))).add (Sm.cmul _ (h.sm 1 1))

theorem Xd_topc {q : T3} (h : IsTT q) (k : Fin 3) (p : S3) :
    Xd k (topc q) p = Xd k (q 0 0) p + (-2 * Complex.I) * Xd k (q 0 1) p + (-1) * Xd k (q 1 1) p := by
  have t := Xd_add ((h.sm 0 0).add (Sm.cmul (-2 * Complex.I) (h.sm 0 1))) (Sm.cmul (-1) (h.sm 1 1)) k p
  rw [Xd_add (h.sm 0 0) (Sm.cmul (-2 * Complex.I) (h.sm 0 1)), Xd_cmul _ (h.sm 0 1), Xd_cmul _ (h.sm 1 1)] at t
  exact t

theorem Yd_topc {q : T3} (h : IsTT q) (k : Fin 3) (p : S3) :
    Yd k (topc q) p = Yd k (q 0 0) p + (-2 * Complex.I) * Yd k (q 0 1) p + (-1) * Yd k (q 1 1) p := by
  have t := Yd_add ((h.sm 0 0).add (Sm.cmul (-2 * Complex.I) (h.sm 0 1))) (Sm.cmul (-1) (h.sm 1 1)) k p
  rw [Yd_add (h.sm 0 0) (Sm.cmul (-2 * Complex.I) (h.sm 0 1)), Yd_cmul _ (h.sm 0 1), Yd_cmul _ (h.sm 1 1)] at t
  exact t

/-- 補題（重）：𝒥₁q + i𝒥₂q = 0 で q(m̄, m̄) = 0 なら q = 0（重みを一つずつ上げる） -/
theorem zero_of_topc {q : T3} (h : IsTT q) (hE : ∀ a b p, jd 0 q a b p + Complex.I * jd 1 q a b p = 0)
    (h0 : ∀ p, topc q p = 0) : ∀ a b p, q a b p = 0 := by
  have hI := Complex.I_sq
  have s10 := h.symm 1 0
  have s20 := h.symm 2 0
  have s21 := h.symm 2 1
  have X : ∀ a b p, Xd 0 (q a b) p + 2 * (ec 0 a 0 * q 0 b p + ec 0 a 1 * q 1 b p + ec 0 a 2 * q 2 b p)
      + 2 * (ec 0 b 0 * q a 0 p + ec 0 b 1 * q a 1 p + ec 0 b 2 * q a 2 p)
      + Complex.I * (Xd 1 (q a b) p + 2 * (ec 1 a 0 * q 0 b p + ec 1 a 1 * q 1 b p + ec 1 a 2 * q 2 b p)
      + 2 * (ec 1 b 0 * q a 0 p + ec 1 b 1 * q a 1 p + ec 1 b 2 * q a 2 p)) = 0 := fun a b p => by
    have k := hE a b p
    rwa [jd_exp, jd_exp] at k
  have e00 := X 0 0
  have e01 := X 0 1
  have e02 := X 0 2
  have e11 := X 1 1
  have e12 := X 1 2
  have e22 := X 2 2
  simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10, s20, s21] at e00 e01 e02 e11 e12 e22
  -- 段 1：q(m̄, e₃) = 0
  have z1 : ∀ p, q 0 2 p = Complex.I * q 1 2 p := fun p => by
    have t0 : Xd 0 (topc q) p = 0 := Xd_zero_of h0 0 p
    have t1 : Xd 1 (topc q) p = 0 := Xd_zero_of h0 1 p
    rw [Xd_topc h] at t0 t1
    linear_combination (Complex.I/8) * e00 p + (1/4) * e01 p + (-Complex.I/8) * e11 p + (-Complex.I/8) * t0 + (1/8) * t1 + (-Xd 0 (q 0 1) p/4 - Xd 1 (q 0 0) p/8 + Xd 1 (q 1 1) p/8 + q 0 2 p/2) * hI
  have d1 : ∀ k p, Xd k (q 0 2) p = Complex.I * Xd k (q 1 2) p := fun k p => by
    rw [show q 0 2 = fun p => Complex.I * q 1 2 p from funext z1, Xd_cmul _ (h.sm 1 2)]
  -- 段 2：q(e₃, e₃) = 0
  have z2 : ∀ p, q 2 2 p = 0 := fun p => by
    have tr := h.tr p
    have a0 := d1 0 p
    have a1 := d1 1 p
    linear_combination (Complex.I/6) * e02 p + (1/6) * e12 p + (-Complex.I/6) * a0 + (1/6) * a1 + (1/3) * tr + (-Xd 0 (q 1 2) p/6 - Xd 1 (q 0 2) p/6 - q 0 0 p/3 + q 2 2 p/3) * hI
  have d2 : ∀ k p, Xd k (q 2 2) p = 0 := fun k p => Xd_zero_of z2 k p
  -- 段 3：q(m, e₃) = 0
  have z3 : ∀ p, q 1 2 p = 0 := fun p => by
    have k0 := d2 0 p
    have k1 := d2 1 p
    have y := z1 p
    linear_combination (-1/8) * e22 p + (1/8) * k0 + (Complex.I/8) * k1 + (Complex.I/2) * y + (q 1 2 p/2) * hI
  have d3 : ∀ k p, Xd k (q 1 2) p = 0 := fun k p => Xd_zero_of z3 k p
  -- 段 4：q(m, m) = 0
  have z4 : ∀ p, q 1 1 p = 0 ∧ q 0 1 p = 0 ∧ q 0 0 p = 0 := fun p => by
    have tr := h.tr p
    have y2 := z2 p
    have a0 := d1 0 p
    have a1 := d1 1 p
    have b0 := d3 0 p
    have b1 := d3 1 p
    have t := h0 p
    unfold topc at t
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-1/4) * e12 p + (1/4) * tr + (1/4) * y2 + (1/4) * b0 + (Complex.I/4) * b1 + (-1/4) * t + (0) * hI
    · linear_combination (-Complex.I/4) * e12 p + (-Complex.I/4) * tr + (3 * Complex.I/4) * y2 + (Complex.I/4) * b0 + (-1/4) * b1 + (Complex.I/4) * t + (Xd 1 (q 1 2) p/4 + q 0 1 p) * hI
    · linear_combination (1/4) * e12 p + (3/4) * tr + (-5/4) * y2 + (-1/4) * b0 + (-Complex.I/4) * b1 + (1/4) * t + (0) * hI
  intro a b p
  have y1 := z1 p
  have y3 := z3 p
  obtain ⟨w1, w2, w3⟩ := z4 p
  have y0 : q 0 2 p = 0 := by rw [y1, y3, mul_zero]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  exacts [w3, w2, y0, by rw [s10]; exact w2, w1, y3, by rw [s20]; exact y0, by rw [s21]; exact y3, z2 p]

/-- 補題（重）：両方の最高ウェイトのベクトルは、一つの平均 mean (z̄^s w̄^t q(m̄, m̄)) だけで決まる -/
theorem hw_zero {c : ℂ} {d N s t : ℕ} (hd : (c + 1) * (c + 3) = (d : ℂ) * ((d : ℂ) + 2))
    (hN : (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2)) (hs : s + t = N) (hst : (s : ℂ) - t = (d : ℂ) - 4)
    [FiniteDimensional ℂ (eigC c)] {q : eigC c} (h1 : eOp (opJ c 0) (Complex.I • opJ c 1) q = 0)
    (h2 : eOp (opY c 1) (Complex.I • opY c 0) q = 0) (h3 : mean (fun p => mono 0 0 s t p * topc q.1 p) = 0) : q = 0 := by
  have hI := Complex.I_sq
  have h := q.2.1
  have w1 := (tripleJ hd).weight_of_ker h1
  have w2 := (tripleY hN).weight_of_ker h2
  have jz : ∀ a b p, jd 2 q.1 a b p = Complex.I * d * q.1 a b p := fun a b p => by
    have k : -Complex.I * jd 2 q.1 a b p = (d : ℂ) * q.1 a b p := congrFun (congrFun (congrFun (congrArg Subtype.val w1) a) b) p
    linear_combination Complex.I * k + jd 2 q.1 a b p * hI
  have yz : ∀ a b p, Yd 2 (q.1 a b) p = Complex.I * N * q.1 a b p := fun a b p => by
    have k : -Complex.I * Yd 2 (q.1 a b) p = (N : ℂ) * q.1 a b p := congrFun (congrFun (congrFun (congrArg Subtype.val w2) a) b) p
    linear_combination Complex.I * k + Yd 2 (q.1 a b) p * hI
  have eE : ∀ a b p, jd 0 q.1 a b p + Complex.I * jd 1 q.1 a b p = 0 := fun a b p => by
    have k : (1 / 2 : ℂ) * (jd 0 q.1 a b p + Complex.I * jd 1 q.1 a b p) = 0 :=
      congrFun (congrFun (congrFun (congrArg Subtype.val h1) a) b) p
    linear_combination 2 * k
  apply eigC_ext
  refine zero_of_topc h eE ?_
  refine zero_of_weight (topc_sm h) N ((d : ℂ) - 4) (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun s' t' e1 e2 => ?_)
  · -- ΣX_a²
    have x2 : ∀ k p, Xd k (Xd k (topc q.1)) p = Xd k (Xd k (q.1 0 0)) p + (-2 * Complex.I) * Xd k (Xd k (q.1 0 1)) p
        + (-1) * Xd k (Xd k (q.1 1 1)) p := fun k p => by
      have g : Xd k (topc q.1) = fun p => Xd k (q.1 0 0) p + (-2 * Complex.I) * Xd k (q.1 0 1) p + (-1) * Xd k (q.1 1 1) p :=
        funext fun p => Xd_topc h k p
      rw [g, Xd_add (((h.sm 0 0).xd k).add (Sm.cmul _ ((h.sm 0 1).xd k))) (Sm.cmul _ ((h.sm 1 1).xd k)),
        Xd_add ((h.sm 0 0).xd k) (Sm.cmul _ ((h.sm 0 1).xd k)), Xd_cmul _ ((h.sm 0 1).xd k), Xd_cmul _ ((h.sm 1 1).xd k)]
    have l0 := eigC_lap q.2 0 0 p
    have l1 := eigC_lap q.2 0 1 p
    have l2 := eigC_lap q.2 1 1 p
    rw [lap_three] at l0 l1 l2
    rw [lap_three, x2, x2, x2, ← hN]
    unfold topc
    linear_combination l0 + (-2 * Complex.I) * l1 - l2
  · have s10 := h.symm 1 0
    have a0 := jz 0 0 p
    have a1 := jz 0 1 p
    have a2 := jz 1 1 p
    rw [jd_exp] at a0 a1 a2
    simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, s10] at a0 a1 a2
    rw [Xd_topc h]
    unfold topc
    linear_combination a0 + (-2 * Complex.I) * a1 - a2 + (-8 * q.1 0 1 p) * hI
  · rw [Yd_topc h, yz, yz, yz]
    unfold topc
    ring
  · have e3 : ((2 * s' : ℕ) : ℂ) = ((2 * s : ℕ) : ℂ) := by
      have x1 : (s' : ℂ) + t' = N := by exact_mod_cast e1
      have x2 : (s : ℂ) + t = N := by exact_mod_cast hs
      push_cast
      linear_combination x1 + e2 - x2 - hst
    have e4 : 2 * s' = 2 * s := Nat.cast_injective e3
    obtain rfl : s' = s := by omega
    obtain rfl : t' = t := by omega
    exact h3

/-- 種類：定理（重）。0 でない最高ウェイトのベクトルが一つあれば dim V_c = (d + 1)(N + 1) -/
theorem finrank_of_hw {c : ℂ} {d N s t : ℕ} (hd : (c + 1) * (c + 3) = (d : ℂ) * ((d : ℂ) + 2))
    (hN : (c - 1) * (c - 3) = (N : ℂ) * ((N : ℂ) + 2)) (hs : s + t = N) (hst : (s : ℂ) - t = (d : ℂ) - 4)
    (q0 : eigC c) (hne : q0 ≠ 0) (h1 : eOp (opJ c 0) (Complex.I • opJ c 1) q0 = 0)
    (h2 : eOp (opY c 1) (Complex.I • opY c 0) q0 = 0) : finrank ℂ (eigC c) = (d + 1) * (N + 1) := by
  haveI := eigC_finite hN
  have aJ := adjJ c
  have aY := adjY c
  have co : ∀ (k l : Fin 3) (v : eigC c), opY c l (opJ c k v) = opJ c k (opY c l v) := fun k l v =>
    eigC_ext fun a b p => (jd_yd v.2.1 k l a b p).symm
  have key := finrank_double (tripleJ hd) (tripleY hN) (formV c) aJ.1 aJ.2 aY.1 aY.2
    (fun v => co 0 1 v)
    (fun v => by
      show opY c 1 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (opY c 1 v)
      rw [map_smul, co])
    (fun v => by
      show Complex.I • opY c 0 (opJ c 0 v) = opJ c 0 (Complex.I • opY c 0 v)
      rw [map_smul, co])
    (fun v => by
      show Complex.I • opY c 0 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (Complex.I • opY c 0 v)
      rw [map_smul, map_smul, co])
    (fun v => by
      show -Complex.I • opY c 2 (opJ c 0 v) = opJ c 0 (-Complex.I • opY c 2 v)
      rw [map_smul, co])
    (fun v => by
      show -Complex.I • opY c 2 (Complex.I • opJ c 1 v) = Complex.I • opJ c 1 (-Complex.I • opY c 2 v)
      rw [map_smul, map_smul, co, smul_comm])
  have one : finrank ℂ (LinearMap.ker (eOp (opJ c 0) (Complex.I • opJ c 1)) ⊓
      LinearMap.ker (eOp (opY c 1) (Complex.I • opY c 0)) : Submodule ℂ (eigC c)) = 1 := by
    let ψ : eigC c → ℂ := fun q => mean fun p => mono 0 0 s t p * topc q.1 p
    have ψs : ∀ (x : ℂ) (u v : eigC c), ψ (u + x • v) = ψ u + x * ψ v := fun x u v => by
      show mean (fun p => mono 0 0 s t p * topc (u + x • v).1 p) = _ + x * _
      rw [← mean_cmul, ← mean_add ((mono_sm 0 0 s t).mul (topc_sm u.2.1)).continuous
        (Sm.cmul x ((mono_sm 0 0 s t).mul (topc_sm v.2.1))).continuous]
      congr 1
      funext p
      show mono 0 0 s t p * ((u.1 0 0 p + x * v.1 0 0 p) + (-2 * Complex.I) * (u.1 0 1 p + x * v.1 0 1 p)
        + (-1) * (u.1 1 1 p + x * v.1 1 1 p)) = _
      unfold topc
      ring
    have ψ0 : ψ q0 ≠ 0 := fun z => hne (hw_zero hd hN hs hst h1 h2 z)
    refine finrank_eq_one (⟨q0, LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2⟩ :
      (LinearMap.ker (eOp (opJ c 0) (Complex.I • opJ c 1)) ⊓
        LinearMap.ker (eOp (opY c 1) (Complex.I • opY c 0)) : Submodule ℂ (eigC c)))
      (fun z => hne (congrArg Subtype.val z)) fun w => ⟨ψ w.1 / ψ q0, ?_⟩
    apply Subtype.ext
    show (ψ w.1 / ψ q0) • q0 = w.1
    have k1 := LinearMap.mem_ker.mp w.2.1
    have k2 := LinearMap.mem_ker.mp w.2.2
    have z := hw_zero hd hN hs hst (q := w.1 + (-(ψ w.1 / ψ q0)) • q0)
      (by rw [map_add, map_smul, k1, h1, smul_zero, add_zero]) (by rw [map_add, map_smul, k2, h2, smul_zero, add_zero])
      (by
        refine (ψs _ _ _).trans ?_
        field_simp)
    have e : w.1 = (w.1 + (-(ψ w.1 / ψ q0)) • q0) + (ψ w.1 / ψ q0) • q0 := by module
    exact (e.trans (by rw [z, zero_add])).symm
  rw [key, one, mul_one]

/-! ### 明示の最高ウェイトのベクトル -/

/-- Y₁, Y₂ の z, w への作用 -/
theorem Y01_zw (p : S3) : (Yd 1 zf p + Complex.I * Yd 0 zf p = 0) ∧ (Yd 1 wf p + Complex.I * Yd 0 wf p = 0) := by
  have hI := Complex.I_sq
  have s1 : ∀ u : ℍ[ℝ], Sm (cof u) := cof_sm
  have ez : zf = fun p => 1 * cof 1 p + -Complex.I * cof (e 2) p := funext fun p => by
    unfold zf
    rw [one_mul]
  have ew : wf = fun p => 1 * cof (e 0) p + -Complex.I * cof (e 1) p := funext fun p => by
    unfold wf
    rw [one_mul]
  constructor
  · rw [ez, Yd_lc (s1 _) (s1 _), Yd_lc (s1 _) (s1 _), Yd_cof, Yd_cof, Yd_cof, Yd_cof]
    simp only [cof_eq]
    simp [e]
    linear_combination (((p : ℍ[ℝ]).imJ : ℂ)) * hI
  · rw [ew, Yd_lc (s1 _) (s1 _), Yd_lc (s1 _) (s1 _), Yd_cof, Yd_cof, Yd_cof, Yd_cof]
    simp only [cof_eq]
    simp [e]
    linear_combination (-((p : ℍ[ℝ]).imK : ℂ)) * hI

/-- Y₂ + iY₁ で消える関数は積で閉じている -/
theorem Yp_mul {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (h1 : ∀ p, Yd 1 f p + Complex.I * Yd 0 f p = 0)
    (h2 : ∀ p, Yd 1 g p + Complex.I * Yd 0 g p = 0) (p : S3) :
    Yd 1 (fun p => f p * g p) p + Complex.I * Yd 0 (fun p => f p * g p) p = 0 := by
  rw [Yd_mul hf hg, Yd_mul hf hg]
  linear_combination g p * h1 p + f p * h2 p

theorem Yp_lc {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (x y : ℂ) (h1 : ∀ p, Yd 1 f p + Complex.I * Yd 0 f p = 0)
    (h2 : ∀ p, Yd 1 g p + Complex.I * Yd 0 g p = 0) (p : S3) :
    Yd 1 (fun p => x * f p + y * g p) p + Complex.I * Yd 0 (fun p => x * f p + y * g p) p = 0 := by
  rw [Yd_lc hf hg, Yd_lc hf hg]
  linear_combination x * h1 p + y * h2 p

theorem Yp_zpow (M : ℕ) (p : S3) : Yd 1 (fun p => zf p ^ M) p + Complex.I * Yd 0 (fun p => zf p ^ M) p = 0 := by
  induction M generalizing p with
  | zero =>
    have e1 : (fun p => zf p ^ 0) = fun _ => (1 : ℂ) := funext fun p => pow_zero _
    rw [e1, Yd_const, Yd_const, mul_zero, add_zero]
  | succ n ih =>
    have e1 : (fun p => zf p ^ (n + 1)) = fun p => zf p ^ n * zf p := funext fun p => pow_succ _ _
    rw [e1]
    exact Yp_mul (zf_sm.pow n) zf_sm ih (fun p => (Y01_zw p).1) p

theorem Yp_nu (a : Fin 3) (p : S3) : Yd 1 (nu a) p + Complex.I * Yd 0 (nu a) p = 0 := by
  have z := fun p => (Y01_zw p).1
  have w := fun p => (Y01_zw p).2
  have zz := zf_sm.mul zf_sm
  have ww := wf_sm.mul wf_sm
  rcases fin3 a with rfl | rfl | rfl
  · rw [show nu 0 = fun p => -(Complex.I / 2) * (zf p * zf p) + -(Complex.I / 2) * (wf p * wf p) from funext fun p => by
      show -(Complex.I / 2) * (zf p * zf p + wf p * wf p) = _
      ring]
    exact Yp_lc zz ww _ _ (Yp_mul zf_sm zf_sm z z) (Yp_mul wf_sm wf_sm w w) p
  · rw [show nu 1 = fun p => -(1 / 2) * (zf p * zf p) + 1 / 2 * (wf p * wf p) from funext fun p => by
      show -(1 / 2) * (zf p * zf p - wf p * wf p) = _
      ring]
    exact Yp_lc zz ww _ _ (Yp_mul zf_sm zf_sm z z) (Yp_mul wf_sm wf_sm w w) p
  · exact Yp_mul zf_sm wf_sm z w p

theorem eOp_zero_of {c : ℂ} {A B : End ℂ (eigC c)} {q : eigC c} (h : ∀ a b p, (A q).1 a b p + (B q).1 a b p = 0) :
    eOp A B q = 0 := by
  apply eigC_ext
  intro a b p
  show (1 / 2 : ℂ) * ((A q).1 a b p + (B q).1 a b p) = 0
  rw [h, mul_zero]

/-- 種類：定理（重）。dim { q : なめらかな TT、Cq = nq } = (n + 2)(n − 2)（n = M + 3） -/
theorem finrank_plus (M : ℕ) : finrank ℂ (eigC ((M : ℂ) + 3)) = (M + 5) * (M + 1) := by
  have q := qP_tt M
  let q0 : eigC ((M : ℂ) + 3) := ⟨qP M, q⟩
  have hne : q0 ≠ 0 := fun z => qP_ne M (congrFun (congrFun (congrFun (congrArg Subtype.val z) 0) 0) 1)
  have x : ∀ c a b p, Xd c (qP M a b) p = mv a * mv b * Xd c (fun p => zf p ^ M) p := fun c a b p =>
    Xd_cmul (mv a * mv b) (zf_sm.pow M) c p
  have y : ∀ c a b p, Yd c (qP M a b) p = mv a * mv b * Yd c (fun p => zf p ^ M) p := fun c a b p =>
    Yd_cmul (mv a * mv b) (zf_sm.pow M) c p
  have hI := Complex.I_sq
  refine finrank_of_hw (d := M + 4) (N := M) (s := M) (t := 0) (by push_cast; ring) (by ring) (by omega) (by push_cast; ring) q0 hne
    (eOp_zero_of fun a b p => ?_) (eOp_zero_of fun a b p => ?_)
  · show jd 0 (qP M) a b p + Complex.I * jd 1 (qP M) a b p = 0
    have k := X01zn M p
    have m0 : mv 0 = 1 := rfl
    have m1 : mv 1 = Complex.I := rfl
    have m2 : mv 2 = 0 := rfl
    have v : ∀ a b, qP M a b p = mv a * mv b * zf p ^ M := fun _ _ => rfl
    rw [jd_exp, jd_exp, x, x]
    simp only [v]
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;> simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, m0, m1, m2]
    · linear_combination (1) * k + (0) * hI
    · linear_combination (Complex.I) * k + (0) * hI
    · linear_combination (0) * k + (0) * hI
    · linear_combination (Complex.I) * k + (0) * hI
    · linear_combination (Complex.I^2) * k + (0) * hI
    · linear_combination (0) * k + (0) * hI
    · linear_combination (0) * k + (0) * hI
    · linear_combination (0) * k + (0) * hI
    · linear_combination (0) * k + (0) * hI
  · show Yd 1 (qP M a b) p + Complex.I * Yd 0 (qP M a b) p = 0
    rw [y, y]
    linear_combination (mv a * mv b) * Yp_zpow M p

/-- 種類：定理（重）。dim { q : なめらかな TT、Cq = −nq } = (n − 2)(n + 2)（n = M + 3） -/
theorem finrank_minus (M : ℕ) : finrank ℂ (eigC (-((M : ℂ) + 3))) = (M + 1) * (M + 5) := by
  have q := qM_tt M
  let q0 : eigC (-((M : ℂ) + 3)) := ⟨qM M, q⟩
  have hne : q0 ≠ 0 := fun z => qM_ne M (congrFun (congrFun (congrFun (congrArg Subtype.val z) 1) 1) 1)
  have hz := zf_sm.pow M
  refine finrank_of_hw (d := M) (N := M + 4) (s := M) (t := 4) (by ring) (by push_cast; ring) (by omega) (by push_cast; ring) q0 hne
    (eOp_zero_of fun a b p => ?_) (eOp_zero_of fun a b p => ?_)
  · show jd 0 (qM M) a b p + Complex.I * jd 1 (qM M) a b p = 0
    have k := X01zn M p
    obtain ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩ := Xd_nu p
    have x : ∀ c a b, Xd c (qM M a b) p = Xd c (fun p => zf p ^ M) p * (nu a p * nu b p)
        + zf p ^ M * (Xd c (nu a) p * nu b p + nu a p * Xd c (nu b) p) := fun c a b => by
      have k := Xd_mul hz ((nu_sm a).mul (nu_sm b)) c p
      rw [Xd_mul (nu_sm a) (nu_sm b)] at k
      exact k
    have v : ∀ a b, qM M a b p = zf p ^ M * (nu a p * nu b p) := fun _ _ => rfl
    rw [jd_exp, jd_exp, x, x]
    simp only [v]
    rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
      simp only [ec000, ec001, ec002, ec010, ec011, ec012, ec020, ec021, ec022, ec100, ec101, ec102, ec110, ec111, ec112, ec120, ec121, ec122, ec200, ec201, ec202, ec210, ec211, ec212, ec220, ec221, ec222, a00, a01, a02, a10, a11, a12]
    · linear_combination (nu 0 p * nu 0 p) * k
    · linear_combination (nu 0 p * nu 1 p) * k
    · linear_combination (nu 0 p * nu 2 p) * k
    · linear_combination (nu 1 p * nu 0 p) * k
    · linear_combination (nu 1 p * nu 1 p) * k
    · linear_combination (nu 1 p * nu 2 p) * k
    · linear_combination (nu 2 p * nu 0 p) * k
    · linear_combination (nu 2 p * nu 1 p) * k
    · linear_combination (nu 2 p * nu 2 p) * k
  · show Yd 1 (qM M a b) p + Complex.I * Yd 0 (qM M a b) p = 0
    exact Yp_mul hz ((nu_sm a).mul (nu_sm b)) (Yp_zpow M) (Yp_mul (nu_sm a) (nu_sm b) (Yp_nu a) (Yp_nu b)) p

/-! ### 縮退度 -/

/-- 種類：定理（重）。n ≥ 3 のとき dim V_n = dim V_{−n} = (n − 2)(n + 2) = n² − 4 -/
theorem finrank_eigC {n : ℕ} (hn : 3 ≤ n) :
    finrank ℂ (eigC (n : ℂ)) = n ^ 2 - 4 ∧ finrank ℂ (eigC (-(n : ℂ))) = n ^ 2 - 4 ∧ n ^ 2 - 4 = (n - 2) * (n + 2) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : ((3 + M : ℕ) : ℂ) = (M : ℂ) + 3 := by push_cast; ring
  have f : (3 + M) ^ 2 - 4 = (M + 5) * (M + 1) := by
    have : (3 + M) ^ 2 = (M + 5) * (M + 1) + 4 := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e, finrank_plus, f]
  · rw [e, finrank_minus, f, mul_comm]
  · rw [f]
    have g : 3 + M - 2 = M + 1 := by omega
    rw [g]
    ring

/-- ∇² の固有空間 { q : なめらかな TT テンソル、∇²q = −κq }（定義、複素線形空間） -/
noncomputable def eigL (κ : ℂ) : Submodule ℂ T3 where
  carrier := {q | IsTT q ∧ ∀ a b p, lapT q a b p = -κ * q a b p}
  zero_mem' := by
    refine ⟨IsTT.zero, fun a b p => ?_⟩
    have k := (eigC (0 : ℂ)).zero_mem
    have l := eigC_lap k a b p
    have m := eigC_dT k a b p
    have z : (0 : T3) a b p = 0 := rfl
    rw [z, mul_zero] at l m
    rw [lapT_frame IsTT.zero, l, m, z]
    ring
  add_mem' := by
    rintro q r ⟨h, hc⟩ ⟨k, kc⟩
    refine ⟨h.add' k, fun a b p => ?_⟩
    have x := hc a b p
    have y := kc a b p
    have l : lap ((q + r) a b) p = lap (q a b) p + lap (r a b) p := by
      have g : ∀ c, Xd c ((q + r) a b) = fun p => Xd c (q a b) p + Xd c (r a b) p := fun c =>
        funext fun p => Xd_add (h.sm a b) (k.sm a b) c p
      rw [lap_three, lap_three, lap_three, g, g, g, Xd_add ((h.sm a b).xd 0) ((k.sm a b).xd 0),
        Xd_add ((h.sm a b).xd 1) ((k.sm a b).xd 1), Xd_add ((h.sm a b).xd 2) ((k.sm a b).xd 2)]
      ring
    rw [lapT_frame h] at x
    rw [lapT_frame k] at y
    rw [lapT_frame (h.add' k), dT_add h k, l]
    show _ - 6 * (q a b p + r a b p) = -κ * (q a b p + r a b p)
    linear_combination x + y
  smul_mem' := by
    rintro t q ⟨h, hc⟩
    refine ⟨h.smul' t, fun a b p => ?_⟩
    have x := hc a b p
    have l : lap ((t • q) a b) p = t * lap (q a b) p := by
      have g : ∀ c, Xd c ((t • q) a b) = fun p => t * Xd c (q a b) p := fun c => funext fun p => Xd_cmul t (h.sm a b) c p
      rw [lap_three, lap_three, g, g, g, Xd_cmul t ((h.sm a b).xd 0), Xd_cmul t ((h.sm a b).xd 1), Xd_cmul t ((h.sm a b).xd 2)]
      ring
    rw [lapT_frame h] at x
    rw [lapT_frame (h.smul' t), dT_smul h, l]
    show _ - 6 * (t * q a b p) = -κ * (t * q a b p)
    linear_combination t * x

/-- V_c の上では ∇²q = −(c² − 3)q（∇² = −C² + 3 と C²q = c²q から） -/
theorem eigC_sq {c : ℂ} {q : T3} (h : q ∈ eigC c) (a b : Fin 3) (p : S3) : lapT q a b p = -(c ^ 2 - 3) * q a b p := by
  rw [lapT_frame h.1, eigC_lap h, eigC_dT h]
  ring

/-- 種類：定理（重）。∇² の固有空間は C = n と C = −n の直和 -/
theorem eigL_eq {n : ℕ} (hn : 3 ≤ n) :
    eigL ((n : ℂ) ^ 2 - 3) = eigC (n : ℂ) ⊔ eigC (-(n : ℂ)) ∧ eigC (n : ℂ) ⊓ eigC (-(n : ℂ)) = ⊥ := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · refine le_antisymm (fun q hq => ?_) (sup_le (fun q hq => ?_) fun q hq => ?_)
    · obtain ⟨h, hl⟩ := hq
      have sq : ∀ a b p, curlT (curlT q) a b p = (n : ℂ) ^ 2 * q a b p := fun a b p => by
        have k := lapT_eq h a b p
        rw [hl] at k
        linear_combination k
      have mem : ∀ s : ℂ, s ^ 2 = (n : ℂ) ^ 2 → (fun a b p => 1 / 2 * q a b p + 1 / (2 * s) * curlT q a b p) ∈ eigC s := by
        intro s hs
        have s0 : s ≠ 0 := fun z => n0 (pow_eq_zero_iff two_ne_zero |>.mp (by rw [← hs, z]; ring))
        refine ⟨h.lc (curl_tt h) _ _, fun a b p => ?_⟩
        rw [curl_lc h (curl_tt h), sq, ← hs]
        field_simp
        ring
      refine Submodule.mem_sup.mpr ⟨_, mem n rfl, _, mem (-n) (by ring), ?_⟩
      funext a b p
      show (1 / 2 * q a b p + 1 / (2 * (n : ℂ)) * curlT q a b p) + (1 / 2 * q a b p + 1 / (2 * -(n : ℂ)) * curlT q a b p) = q a b p
      field_simp
      ring
    · exact ⟨hq.1, eigC_sq hq⟩
    · exact ⟨hq.1, fun a b p => by rw [eigC_sq hq]; ring⟩
  · rw [eq_bot_iff]
    rintro q ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    funext a b p
    have x := h1.2 a b p
    have y := h2.2 a b p
    have z : (2 * (n : ℂ)) * q a b p = 0 := by linear_combination y - x
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero two_ne_zero n0)

/-- 種類：定理（重、縮退度）。n ≥ 3 のとき、S³ の上のなめらかな TT テンソルで ∇²q = −(n² − 3)q をみたすものの全体は 2(n² − 4) 次元 -/
theorem finrank_eigL {n : ℕ} (hn : 3 ≤ n) : finrank ℂ (eigL ((n : ℂ) ^ 2 - 3)) = 2 * (n ^ 2 - 4) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : ((3 + M : ℕ) : ℂ) = (M : ℂ) + 3 := by push_cast; ring
  haveI : FiniteDimensional ℂ (eigC ((3 + M : ℕ) : ℂ)) := eigC_finite (N := M) (by rw [e]; ring)
  haveI : FiniteDimensional ℂ (eigC (-((3 + M : ℕ) : ℂ))) := eigC_finite (N := M + 4) (by rw [e]; push_cast; ring)
  obtain ⟨h1, h2⟩ := eigL_eq hn
  obtain ⟨d1, d2, -⟩ := finrank_eigC hn
  have k := Submodule.finrank_sup_add_finrank_inf_eq (eigC ((3 + M : ℕ) : ℂ)) (eigC (-((3 + M : ℕ) : ℂ)))
  rw [h2, finrank_bot, add_zero, d1, d2, ← h1] at k
  rw [k]
  ring

/-- 種類：定理。∇² の固有空間は有限次元（次元が正であることから） -/
theorem eigL_finite {n : ℕ} (hn : 3 ≤ n) : FiniteDimensional ℂ (eigL ((n : ℂ) ^ 2 - 3)) := by
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_eigL hn]
  have : 3 * 3 ≤ n ^ 2 := by nlinarith
  omega

end CFT.TTS3
