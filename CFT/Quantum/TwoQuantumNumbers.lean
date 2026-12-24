/-
  α-XIV.7：二つの n は、同じ sl(2,ℝ) の別の種類の表現に属する。

  sl(2,ℝ) の生成子を P, D, K とし、交換関係を [P, D] = P、[P, K] = 2D、[D, K] = K とする。
  Casimir は C = D² − D − K P。同じ式の C を、次の二つの側で使う。

  * 量子の側：複素ベクトル空間の上のユニタリな表現。H（重さ）、E（上げる）、F（下げる）で書き、
    P = −iH − (i/2)(E + F)、D = (E − F)/2、K = −iH + (i/2)(E + F) が上の交換関係をみたし、
    反エルミートで、C = H² − H − EF。
    最低の重さのベクトル（F v = 0、H v = h v）があれば、h は実数で 0 以上、n 番目の準位 Eⁿv の重さは
    h + n、C はどの準位でも h(h − 1) ≥ −1/4。したがって C = −1 にはならない。
  * 古典の側：首の AdS₂（ℓ = 1、計量 −e^{2s}dt² + ds²）の Killing ベクトル場
    P = ∂_t、D = t∂_t − ∂_s、K = (t² + e^{−2s})∂_t − 2t∂_s。
    C^∞ 関数の上で同じ交換関係をみたし、C は計量の □ に等しい。W = 0 のまわりで線形化した
    Yang–Mills の式 □W = W(W² − 1) は C w = −w になる。静的な解の節は、間隔 2π/√3 で並ぶ。
  * C = −1 は Δ(Δ − 1) = −1、つまり Δ = ½ ± i√3/2（主系列、C = −1/4 − ν²、ν = √3/2）。
    C = −1 のユニタリな表現の重さのベクトルは、何度上げても下げても 0 にならず、最低の重さも最高の重さもない。
  * 離散系列（すべての h > 0）と主系列（すべての実数 ν）の例を、行列の成分で作る。

  範囲：ユニタリな表現の分類は使わないし、示さない。古典の W の摂動は、Casimir の値で主系列と
  結びつける。W の摂動の関数が、主系列のヒルベルト空間のベクトルであるとは述べない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic
import CFT.Foundations.SmoothFunctionDerivations

set_option maxHeartbeats 3000000

open Complex (I)

namespace CFT.TwoN

/-! ## (1) sl(2,ℝ) と Casimir -/

/-- 結合的な環の元 P, D, K が sl(2,ℝ) の交換関係 [P, D] = P、[P, K] = 2D、[D, K] = K をみたすこと -/
structure IsSL2 {A : Type*} [Ring A] (P D K : A) : Prop where
  pd : P * D - D * P = P
  pk : P * K - K * P = D + D
  dk : D * K - K * D = K

/-- Casimir C = D² − D − K P -/
def cas {A : Type*} [Ring A] (P D K : A) : A := D * D - D - K * P

/-- 種類：定理。C は P, D, K のすべてと可換 -/
theorem cas_central {A : Type*} [Ring A] {P D K : A} (h : IsSL2 P D K) :
    cas P D K * P = P * cas P D K ∧ cas P D K * D = D * cas P D K
      ∧ cas P D K * K = K * cas P D K := by
  have r1 : P * D - D * P - P = 0 := sub_eq_zero.2 h.pd
  have r2 : P * K - K * P - (D + D) = 0 := sub_eq_zero.2 h.pk
  have r3 : D * K - K * D - K = 0 := sub_eq_zero.2 h.dk
  refine ⟨?_, ?_, ?_⟩
  · have e : cas P D K * P - P * cas P D K
        = -(D * (P * D - D * P - P)) - (P * D - D * P - P) * D
          + (P * K - K * P - (D + D)) * P := by
      unfold cas; noncomm_ring
    rw [r1, r2] at e
    exact sub_eq_zero.1 (by rw [e]; simp)
  · have e : cas P D K * D - D * cas P D K
        = (D * K - K * D - K) * P - K * (P * D - D * P - P) := by
      unfold cas; noncomm_ring
    rw [r1, r3] at e
    exact sub_eq_zero.1 (by rw [e]; simp)
  · have e : cas P D K * K - K * cas P D K
        = (D * K - K * D - K) * D + D * (D * K - K * D - K)
          - K * (P * K - K * P - (D + D)) := by
      unfold cas; noncomm_ring
    rw [r2, r3] at e
    exact sub_eq_zero.1 (by rw [e]; simp)

/-! ## (2) ユニタリな表現 -/

section Unitary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ユニタリな表現（重さの基底で書いたもの）。ip は正定値のエルミートな内積、H はエルミート、
    E と F は互いに共役で、[H, E] = E、[H, F] = −F、[F, E] = 2H -/
structure UnitaryRep (ip : V → V → ℂ) (H E F : V →ₗ[ℂ] V) : Prop where
  add_right : ∀ x y z, ip x (y + z) = ip x y + ip x z
  smul_right : ∀ (c : ℂ) x y, ip x (c • y) = c * ip x y
  symm : ∀ x y, (starRingEnd ℂ) (ip x y) = ip y x
  pos : ∀ x, x ≠ 0 → 0 < (ip x x).re
  adjH : ∀ x y, ip (H x) y = ip x (H y)
  adjE : ∀ x y, ip (E x) y = ip x (F y)
  HE : ∀ x, H (E x) = E (H x) + E x
  HF : ∀ x, H (F x) = F (H x) - F x
  FE : ∀ x, F (E x) = E (F x) + (2 : ℂ) • H x

/-- 実の生成子 P = −iH − (i/2)(E + F) -/
noncomputable def gP (H E F : V →ₗ[ℂ] V) : Module.End ℂ V := (-I) • H + (-(I / 2)) • (E + F)

/-- 実の生成子 D = (E − F)/2 -/
noncomputable def gD (E F : V →ₗ[ℂ] V) : Module.End ℂ V := (1 / 2 : ℂ) • (E - F)

/-- 実の生成子 K = −iH + (i/2)(E + F) -/
noncomputable def gK (H E F : V →ₗ[ℂ] V) : Module.End ℂ V := (-I) • H + (I / 2) • (E + F)

variable {ip : V → V → ℂ} {H E F : V →ₗ[ℂ] V}

theorem gP_apply (x : V) : gP H E F x = (-I) • H x + (-(I / 2)) • (E x + F x) := rfl
theorem gD_apply (x : V) : gD E F x = (1 / 2 : ℂ) • (E x - F x) := rfl
theorem gK_apply (x : V) : gK H E F x = (-I) • H x + (I / 2) • (E x + F x) := rfl

/-- 種類：定理。P, D, K は sl(2,ℝ) の交換関係をみたし、C = H² − H − EF -/
theorem real_generators (h : UnitaryRep ip H E F) :
    IsSL2 (gP H E F) (gD E F) (gK H E F)
    ∧ ∀ x, cas (gP H E F) (gD E F) (gK H E F) x = H (H x) - H x - E (F x) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · refine LinearMap.ext fun x => ?_
    show gP H E F (gD E F x) - gD E F (gP H E F x) = gP H E F x
    simp only [gP_apply, gD_apply, map_add, map_sub, map_smul, h.HE, h.HF, h.FE]
    match_scalars <;>
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; try ring1)
  · refine LinearMap.ext fun x => ?_
    show gP H E F (gK H E F x) - gK H E F (gP H E F x) = gD E F x + gD E F x
    simp only [gP_apply, gD_apply, gK_apply, map_add, map_sub, map_smul, h.HE, h.HF, h.FE]
    match_scalars <;>
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; try ring1)
  · refine LinearMap.ext fun x => ?_
    show gD E F (gK H E F x) - gK H E F (gD E F x) = gK H E F x
    simp only [gD_apply, gK_apply, map_add, map_sub, map_smul, h.HE, h.HF, h.FE]
    match_scalars <;>
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; try ring1)
  · show gD E F (gD E F x) - gD E F x - gK H E F (gP H E F x) = _
    simp only [gP_apply, gD_apply, gK_apply, map_add, map_sub, map_smul, h.HE, h.HF, h.FE]
    match_scalars <;>
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; try ring1)

theorem ip_add_left (h : UnitaryRep ip H E F) (x y z : V) : ip (x + y) z = ip x z + ip y z := by
  rw [← h.symm z (x + y), h.add_right, map_add, h.symm, h.symm]

theorem ip_smul_left (h : UnitaryRep ip H E F) (c : ℂ) (x y : V) :
    ip (c • x) y = (starRingEnd ℂ) c * ip x y := by
  rw [← h.symm y (c • x), h.smul_right, map_mul, h.symm]

theorem adjF (h : UnitaryRep ip H E F) (x y : V) : ip (F x) y = ip x (E y) := by
  rw [← h.symm y (F x), ← h.adjE, h.symm]

/-- 種類：定理。P, D, K は反エルミート（表現がユニタリであることの、実の生成子での言い方） -/
theorem real_generators_skew (h : UnitaryRep ip H E F) (x y : V) :
    ip (gP H E F x) y = -ip x (gP H E F y) ∧ ip (gD E F x) y = -ip x (gD E F y)
      ∧ ip (gK H E F x) y = -ip x (gK H E F y) := by
  have hs : ∀ a b : V, ip x (a - b) = ip x a - ip x b := fun a b => by
    have := h.smul_right (-1) x b
    rw [sub_eq_add_neg, h.add_right, ← neg_one_smul ℂ b, this]; ring
  have hs' : ∀ a b : V, ip (a - b) y = ip a y - ip b y := fun a b => by
    have := ip_smul_left h (-1) b y
    rw [sub_eq_add_neg, ip_add_left h, ← neg_one_smul ℂ b, this]; simp; ring
  have hI2 : (starRingEnd ℂ) (I / 2) = -(I / 2) := by
    rw [map_div₀, Complex.conj_I, Complex.conj_ofNat]; ring
  have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [gP_apply, gP_apply, ip_add_left h, ip_smul_left h, ip_smul_left h, ip_add_left h,
      h.add_right, h.smul_right, h.smul_right, h.add_right, h.adjH, h.adjE, adjF h, map_neg, map_neg,
      Complex.conj_I, hI2]
    ring
  · rw [gD_apply, gD_apply, ip_smul_left h, hs', h.smul_right, hs, h.adjE, adjF h, h12]
    ring
  · rw [gK_apply, gK_apply, ip_add_left h, ip_smul_left h, ip_smul_left h, ip_add_left h,
      h.add_right, h.smul_right, h.smul_right, h.add_right, h.adjH, h.adjE, adjF h, map_neg,
      Complex.conj_I, hI2]
    ring

/-- 種類：補題。重さ（H の固有値）は実数 -/
theorem weight_real (h : UnitaryRep ip H E F) {v : V} (hv : v ≠ 0) {c : ℂ} (hc : H v = c • v) :
    ∃ k : ℝ, c = (k : ℂ) := by
  have h1 := h.adjH v v
  rw [hc, ip_smul_left h, h.smul_right] at h1
  have h0 : ip v v ≠ 0 := fun e => by
    have := h.pos v hv
    rw [e] at this
    simp at this
  have h2 : (starRingEnd ℂ) c = c := mul_right_cancel₀ h0 h1
  exact ⟨c.re, ((Complex.conj_eq_iff_re).1 h2).symm⟩

/-- 種類：定理（量子の n の側）。最低の重さのベクトル v（F v = 0、H v = h v）から作った n 番目の準位 Eⁿv は、
    重さが h + n。F で一つ下の準位の (n + 1)(2h + n) 倍になり、C の値はどの準位でも h(h − 1) -/
theorem levels (h : UnitaryRep ip H E F) {v : V} {k : ℝ} (hF : F v = 0) (hH : H v = (k : ℂ) • v)
    (n : ℕ) :
    H ((E ^ n) v) = ((k : ℂ) + n) • (E ^ n) v
    ∧ F ((E ^ (n + 1)) v) = (((n : ℂ) + 1) * (2 * k + n)) • (E ^ n) v
    ∧ cas (gP H E F) (gD E F) (gK H E F) ((E ^ n) v) = ((k : ℂ) * (k - 1)) • (E ^ n) v := by
  have hs : ∀ m : ℕ, (E ^ (m + 1)) v = E ((E ^ m) v) := fun m => by
    rw [pow_succ']; rfl
  have hw : ∀ m : ℕ, H ((E ^ m) v) = ((k : ℂ) + m) • (E ^ m) v := by
    intro m
    induction m with
    | zero => simpa using hH
    | succ m ih =>
        rw [hs, h.HE, ih, map_smul]
        push_cast
        module
  have hf : ∀ m : ℕ, F ((E ^ (m + 1)) v) = (((m : ℂ) + 1) * (2 * k + m)) • (E ^ m) v := by
    intro m
    induction m with
    | zero =>
        rw [hs, h.FE, hw]
        simp only [pow_zero, LinearMap.one_apply, hF, map_zero, Nat.cast_zero]
        module
    | succ m ih =>
        rw [hs (m + 1), h.FE, ih, map_smul, ← hs, hw]
        push_cast
        module
  refine ⟨hw n, hf n, ?_⟩
  rw [(real_generators h).2, hw, map_smul, hw]
  cases n with
  | zero =>
      simp only [pow_zero, LinearMap.one_apply, hF, map_zero, Nat.cast_zero]
      module
  | succ m =>
      rw [hf, map_smul, ← hs]
      push_cast
      module

/-- 種類：定理（量子の n の側の制限）。ユニタリな表現の最低の重さは実数で 0 以上。C = h(h − 1) ≥ −1/4 で、
    C = −1 にはならない。h > 0 なら、すべての n について準位は 0 でない -/
theorem lowest_weight (h : UnitaryRep ip H E F) {v : V} (hv : v ≠ 0) {c : ℂ} (hF : F v = 0)
    (hH : H v = c • v) :
    ∃ k : ℝ, c = (k : ℂ) ∧ 0 ≤ k ∧ -1 / 4 ≤ k * (k - 1)
      ∧ (∀ n : ℕ, H ((E ^ n) v) = ((k : ℂ) + n) • (E ^ n) v
        ∧ cas (gP H E F) (gD E F) (gK H E F) ((E ^ n) v) = ((k * (k - 1) : ℝ) : ℂ) • (E ^ n) v)
      ∧ (0 < k → ∀ n : ℕ, (E ^ n) v ≠ 0)
      ∧ cas (gP H E F) (gD E F) (gK H E F) v ≠ -v := by
  obtain ⟨k, rfl⟩ := weight_real h hv hH
  have hk0 : 0 ≤ k := by
    have e := h.adjE v (E v)
    rw [h.FE, hF, map_zero, zero_add, hH, smul_smul, h.smul_right] at e
    have hp := h.pos v hv
    by_cases hz : E v = 0
    · have h00 : ip (E v) (E v) = 0 := by
        rw [hz]
        have := h.smul_right 0 (0 : V) 0
        simpa using this
      rw [h00] at e
      have h1 := congrArg Complex.re e
      have h2 : ((2 : ℂ) * (k : ℂ) * ip v v).re = 2 * k * (ip v v).re := by
        rw [show (2 : ℂ) * (k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      rw [h2, Complex.zero_re] at h1
      nlinarith
    · have h3 := h.pos (E v) hz
      have h2 : ((2 : ℂ) * (k : ℂ) * ip v v).re = 2 * k * (ip v v).re := by
        rw [show (2 : ℂ) * (k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      rw [e, h2] at h3
      by_contra hneg
      push_neg at hneg
      nlinarith
  refine ⟨k, rfl, hk0, by nlinarith [sq_nonneg (k - 1 / 2)], fun n => ⟨(levels h hF hH n).1, ?_⟩,
    fun hk n => ?_, fun hc => ?_⟩
  · rw [(levels h hF hH n).2.2]
    push_cast
    rfl
  · induction n with
    | zero => simpa using hv
    | succ n ih =>
        intro h0
        have h1 := (levels h hF hH n).2.1
        rw [h0, map_zero] at h1
        have h2 : (((n : ℂ) + 1) * (2 * k + n)) ≠ 0 := by
          have : (((n : ℝ) + 1) * (2 * k + n)) ≠ 0 := by positivity
          exact_mod_cast this
        exact (smul_ne_zero h2 ih) h1.symm
  · have h1 := (levels h hF hH 0).2.2
    simp only [pow_zero, LinearMap.one_apply] at h1
    rw [hc] at h1
    have h2 : ((k : ℂ) * (k - 1) + 1) • v = 0 := by
      rw [add_smul, ← h1, one_smul]; simp
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have h4 : k * (k - 1) + 1 = 0 := by exact_mod_cast h3
      nlinarith [sq_nonneg (k - 1 / 2)]
    · exact hv h3

/-- C = −1 の重さのベクトル -/
def IsMinusOne (H E F : V →ₗ[ℂ] V) (v : V) : Prop :=
  v ≠ 0 ∧ (∃ k : ℝ, H v = (k : ℂ) • v) ∧ H (H v) - H v - E (F v) = -v

theorem minusOne_step (h : UnitaryRep ip H E F) {v : V} (hv : IsMinusOne H E F v) :
    IsMinusOne H E F (E v) ∧ IsMinusOne H E F (F v) := by
  obtain ⟨h0, ⟨k, hk⟩, hc⟩ := hv
  have key : ∀ q : ℝ, q ≠ 0 → (q : ℂ) • v = 0 → False := fun q hq e =>
    (smul_ne_zero (by exact_mod_cast hq) h0) e
  refine ⟨⟨fun hz => ?_, ⟨k + 1, ?_⟩, ?_⟩, ⟨fun hz => ?_, ⟨k - 1, ?_⟩, ?_⟩⟩
  · have h1 := h.FE v
    rw [hz, map_zero] at h1
    have h2 : E (F v) = -((2 : ℂ) • H v) := eq_neg_of_add_eq_zero_left h1.symm
    rw [h2, hk, map_smul, hk] at hc
    refine key (k * k + k + 1) (by nlinarith [sq_nonneg (k + 1 / 2)]) ?_
    have : ((k * k + k + 1 : ℝ) : ℂ) • v
        = ((k : ℂ) • (k : ℂ) • v - (k : ℂ) • v - -((2 : ℂ) • (k : ℂ) • v)) + v := by
      push_cast; module
    rw [this, hc]; simp
  · rw [h.HE, hk, map_smul]; push_cast; module
  · have : H (H (E v)) - H (E v) - E (F (E v)) = E (H (H v) - H v - E (F v)) := by
      simp only [h.HE, h.FE, map_add, map_sub, map_smul]
      module
    rw [this, hc, map_neg]
  · rw [hz, map_zero, hk, map_smul, hk] at hc
    refine key (k * k - k + 1) (by nlinarith [sq_nonneg (k - 1 / 2)]) ?_
    have : ((k * k - k + 1 : ℝ) : ℂ) • v = ((k : ℂ) • (k : ℂ) • v - (k : ℂ) • v - 0) + v := by
      push_cast; module
    rw [this, hc]; simp
  · rw [h.HF, hk, map_smul]; push_cast; module
  · have : H (H (F v)) - H (F v) - E (F (F v)) = F (H (H v) - H v - E (F v)) := by
      simp only [h.HF, h.FE, map_add, map_sub, map_smul]
      module
    rw [this, hc, map_neg]

/-- 種類：定理。C = −1 のユニタリな表現の重さのベクトルは、何度上げても下げても 0 にならない
    （最低の重さも最高の重さもない） -/
theorem minusOne_two_sided (h : UnitaryRep ip H E F) {v : V} (hv : v ≠ 0) {c : ℂ}
    (hH : H v = c • v) (hC : cas (gP H E F) (gD E F) (gK H E F) v = -v) (n : ℕ) :
    (E ^ n) v ≠ 0 ∧ (F ^ n) v ≠ 0 := by
  obtain ⟨k, rfl⟩ := weight_real h hv hH
  rw [(real_generators h).2] at hC
  have h0 : IsMinusOne H E F v := ⟨hv, ⟨k, hH⟩, hC⟩
  have hE : ∀ m : ℕ, IsMinusOne H E F ((E ^ m) v) := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [pow_succ']; exact (minusOne_step h ih).1
  have hF : ∀ m : ℕ, IsMinusOne H E F ((F ^ m) v) := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [pow_succ']; exact (minusOne_step h ih).2
  exact ⟨(hE n).1, (hF n).1⟩

end Unitary

/-! ## (3) 離散系列と主系列の例 -/

section Models

variable {ι : Type*} [DecidableEq ι]

/-- 基底 e_i を c_i e_{u(i)} に移す線形写像 -/
noncomputable def sh (c : ι → ℝ) (u : ι → ι) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) :=
  Finsupp.lsum ℂ (fun i => ((c i : ℝ) : ℂ) • Finsupp.lsingle (u i))

theorem sh_single (c : ι → ℝ) (u : ι → ι) (i : ι) (a : ℂ) :
    sh c u (Finsupp.single i a) = Finsupp.single (u i) ((c i : ℂ) * a) := by
  unfold sh
  rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
    smul_eq_mul]

/-- 基底 e_i を正規直交とする内積 -/
noncomputable def fip (f g : ι →₀ ℂ) : ℂ := g.sum (fun i b => (starRingEnd ℂ) (f i) * b)

theorem fip_union (f g : ι →₀ ℂ) :
    fip f g = ∑ i ∈ f.support ∪ g.support, (starRingEnd ℂ) (f i) * g i :=
  Finsupp.sum_of_support_subset g Finset.subset_union_right _ (fun i _ => mul_zero _)

theorem fip_add_right (f g k : ι →₀ ℂ) : fip f (g + k) = fip f g + fip f k :=
  Finsupp.sum_add_index' (fun i => mul_zero _) (fun i a b => mul_add _ a b)

theorem fip_smul_right (c : ℂ) (f g : ι →₀ ℂ) : fip f (c • g) = c * fip f g := by
  unfold fip
  rw [Finsupp.sum_smul_index' (fun i => mul_zero _), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [smul_eq_mul]; ring

theorem fip_symm (f g : ι →₀ ℂ) : (starRingEnd ℂ) (fip f g) = fip g f := by
  rw [fip_union, fip_union, map_sum, Finset.union_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_conj]; ring

theorem fip_pos (f : ι →₀ ℂ) (hf : f ≠ 0) : 0 < (fip f f).re := by
  have h1 : (fip f f).re = ∑ i ∈ f.support, Complex.normSq (f i) := by
    unfold fip Finsupp.sum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((starRingEnd ℂ) (f i) * f i).re = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [h1]
  exact Finset.sum_pos (fun i hi => Complex.normSq_pos.2 (Finsupp.mem_support_iff.1 hi))
    (Finsupp.support_nonempty_iff.2 hf)

theorem fip_add_left (f g k : ι →₀ ℂ) : fip (f + g) k = fip f k + fip g k := by
  rw [← fip_symm k (f + g), fip_add_right, map_add, fip_symm, fip_symm]

theorem fip_zero_right (f : ι →₀ ℂ) : fip f 0 = 0 := Finsupp.sum_zero_index

theorem fip_zero_left (f : ι →₀ ℂ) : fip 0 f = 0 := by
  rw [← fip_symm f 0, fip_zero_right, map_zero]

theorem fip_single (i j : ι) (a b : ℂ) :
    fip (Finsupp.single i a) (Finsupp.single j b)
      = if i = j then (starRingEnd ℂ) a * b else 0 := by
  unfold fip
  rw [Finsupp.sum_single_index (mul_zero _), Finsupp.single_apply]
  split_ifs <;> simp

/-- 移す先が対応していれば、二つの線形写像は互いに共役 -/
theorem sh_adj (c d : ι → ℝ) (u w : ι → ι)
    (hcd : ∀ i j, (if u i = j then c i else 0) = if i = w j then d j else 0) (x y : ι →₀ ℂ) :
    fip (sh c u x) y = fip x (sh d w y) := by
  refine @Finsupp.induction_linear _ _ _ (fun x => fip (sh c u x) y = fip x (sh d w y)) x ?_ ?_ ?_
  · beta_reduce
    rw [map_zero, fip_zero_left, fip_zero_left]
  · intro f g hf hg
    rw [map_add, fip_add_left, fip_add_left, hf, hg]
  · intro i a
    refine @Finsupp.induction_linear _ _ _ (fun y => fip (sh c u (Finsupp.single i a)) y
      = fip (Finsupp.single i a) (sh d w y)) y ?_ ?_ ?_
    · beta_reduce
      rw [map_zero, fip_zero_right, fip_zero_right]
    · intro f g hf hg
      rw [map_add, fip_add_right, fip_add_right, hf, hg]
    · intro j b
      rw [sh_single, sh_single, fip_single, fip_single, map_mul, Complex.conj_ofReal]
      have h1 := hcd i j
      split_ifs at h1 ⊢ with h2 h3 h3
      · rw [h1]; ring
      · rw [h1]; simp
      · rw [← h1]; simp
      · rfl

/-- 種類：補題。重さ w、上げる係数 α、下げる係数 β が対応していれば、ユニタリな表現になる -/
theorem model_unitary (w α β : ι → ℝ) (up dn : ι → ι)
    (h1 : ∀ i, w (up i) = w i + 1) (h2 : ∀ i, dn (up i) = i) (h3 : ∀ i, β (up i) = α i)
    (h4 : ∀ i, β i ≠ 0 → up (dn i) = i) (h5 : ∀ i, α i * α i - β i * β i = 2 * w i) :
    UnitaryRep fip (sh w id) (sh α up) (sh β dn) := by
  have hadj : ∀ i j, (if up i = j then α i else 0) = if i = dn j then β j else 0 := by
    intro i j
    by_cases h : up i = j
    · subst h
      rw [if_pos rfl, h2, if_pos rfl, h3]
    · rw [if_neg h]
      by_cases h' : i = dn j
      · rw [if_pos h']
        by_contra hb
        exact h (by rw [h']; exact h4 j (Ne.symm hb))
      · rw [if_neg h']
  refine ⟨fip_add_right, fip_smul_right, fip_symm, fip_pos,
    sh_adj w w id id (fun i j => ?_), sh_adj α β up dn hadj, ?_, ?_, ?_⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp only [id, if_neg h]
  · refine fun x => LinearMap.congr_fun
      (f := (sh w id).comp (sh α up)) (g := (sh α up).comp (sh w id) + sh α up) ?_ x
    refine Finsupp.lhom_ext fun i a => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, sh_single, id]
    rw [← Finsupp.single_add, h1]
    congr 1
    push_cast; ring
  · refine fun x => LinearMap.congr_fun
      (f := (sh w id).comp (sh β dn)) (g := (sh β dn).comp (sh w id) - sh β dn) ?_ x
    refine Finsupp.lhom_ext fun i a => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, sh_single, id]
    rw [← Finsupp.single_sub]
    congr 1
    by_cases hb : β i = 0
    · rw [hb]; simp
    · have e := h1 (dn i)
      rw [h4 i hb] at e
      rw [e]; push_cast; ring
  · refine fun x => LinearMap.congr_fun
      (f := (sh β dn).comp (sh α up)) (g := (sh α up).comp (sh β dn) + (2 : ℂ) • sh w id) ?_ x
    refine Finsupp.lhom_ext fun i a => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, sh_single, id]
    rw [h2, h3, Finsupp.smul_single, smul_eq_mul]
    have e5 : ((α i : ℂ)) * α i - β i * β i = 2 * w i := by exact_mod_cast h5 i
    by_cases hb : β i = 0
    · rw [hb] at e5 ⊢
      rw [Complex.ofReal_zero, zero_mul, mul_zero, Finsupp.single_zero, zero_add]
      congr 1
      rw [Complex.ofReal_zero] at e5
      linear_combination a * e5
    · have e : α (dn i) = β i := by rw [← h3, h4 i hb]
      rw [h4 i hb, e, ← Finsupp.single_add]
      congr 1
      linear_combination a * e5

/-- 離散系列の重さ h + n、上げる係数 √((n+1)(n+2h))、下げる係数 √(n(n−1+2h)) -/
theorem discrete_unitary (h : ℝ) (hh : 0 < h) :
    UnitaryRep fip (sh (fun n : ℕ => h + n) id)
      (sh (fun n : ℕ => √(((n : ℝ) + 1) * (n + 2 * h))) (fun n => n + 1))
      (sh (fun n : ℕ => √((n : ℝ) * (n - 1 + 2 * h))) (fun n => n - 1)) := by
  refine model_unitary _ _ _ _ _ (fun n => ?_) (fun n => rfl) (fun n => ?_) (fun n hn => ?_)
    (fun n => ?_)
  · push_cast; ring
  · push_cast; congr 1; ring
  · rcases n with _ | n
    · simp at hn
    · rfl
  · have h1 : 0 ≤ ((n : ℝ) + 1) * (n + 2 * h) := by positivity
    have h2 : 0 ≤ (n : ℝ) * (n - 1 + 2 * h) := by
      rcases n with _ | n
      · simp
      · push_cast
        have : ((n : ℝ) + 1) * (n + 1 - 1 + 2 * h) = ((n : ℝ) + 1) * (n + 2 * h) := by ring
        rw [this]; positivity
    show √(((n : ℝ) + 1) * (n + 2 * h)) * √(((n : ℝ) + 1) * (n + 2 * h))
      - √((n : ℝ) * (n - 1 + 2 * h)) * √((n : ℝ) * (n - 1 + 2 * h)) = 2 * (h + n)
    rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
    ring

/-- 主系列（重さは整数 n、係数の 2 乗は (n + ½)² + ν²） -/
theorem principal_unitary (ν : ℝ) :
    UnitaryRep fip (sh (fun n : ℤ => (n : ℝ)) id)
      (sh (fun n : ℤ => √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)) (fun n => n + 1))
      (sh (fun n : ℤ => √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)) (fun n => n - 1)) := by
  refine model_unitary _ _ _ _ _ (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n _ => ?_)
    (fun n => ?_)
  · push_cast; ring
  · show n + 1 - 1 = n
    ring
  · push_cast; congr 1; ring
  · show n - 1 + 1 = n
    ring
  · show √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2) * √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)
      - √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2) * √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2) = 2 * (n : ℝ)
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    ring

/-- 種類：定理。主系列のすべてのベクトルの上で C = −1/4 − ν² -/
theorem principal_casimir (ν : ℝ) (x : ℤ →₀ ℂ) :
    cas (gP (sh (fun n : ℤ => (n : ℝ)) id)
          (sh (fun n : ℤ => √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)) (fun n => n + 1))
          (sh (fun n : ℤ => √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)) (fun n => n - 1)))
        (gD (sh (fun n : ℤ => √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)) (fun n => n + 1))
          (sh (fun n : ℤ => √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)) (fun n => n - 1)))
        (gK (sh (fun n : ℤ => (n : ℝ)) id)
          (sh (fun n : ℤ => √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)) (fun n => n + 1))
          (sh (fun n : ℤ => √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)) (fun n => n - 1))) x
      = ((-1 / 4 - ν ^ 2 : ℝ) : ℂ) • x := by
  rw [(real_generators (principal_unitary ν)).2]
  generalize hHd : sh (fun n : ℤ => (n : ℝ)) id = H
  generalize hEd : sh (fun n : ℤ => √(((n : ℝ) + 1 / 2) ^ 2 + ν ^ 2)) (fun n => n + 1) = E
  generalize hFd : sh (fun n : ℤ => √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)) (fun n => n - 1) = F
  refine @Finsupp.induction_linear _ _ _
    (fun x => H (H x) - H x - E (F x) = ((-1 / 4 - ν ^ 2 : ℝ) : ℂ) • x) x ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp only [map_add, smul_add, ← hf, ← hg]
    abel
  · intro n a
    subst hHd hEd hFd
    simp only [sh_single, id]
    have e : ((n - 1 : ℤ) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 := by push_cast; ring
    have hq : ((√(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2) : ℝ) : ℂ) * √(((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2)
        = ((((n : ℝ) - 1 / 2) ^ 2 + ν ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [e, sub_add_cancel, ← Finsupp.single_sub, ← Finsupp.single_sub, Finsupp.smul_single,
      smul_eq_mul]
    congr 1
    push_cast at hq ⊢
    linear_combination (-a) * hq

end Models

/-! ## (4) 首の AdS₂ の Killing ベクトル場と、C^∞ 関数の上の Casimir -/

section Neck

open CFT.SmoothBridge

/-- s だけの関数 φ(s) を、(t, s) = (x⁰, x¹) の C^∞ 関数とみる -/
def lift1 (φ : ℝ → ℝ) (hφ : ∀ k : ℕ, ContDiff ℝ k φ) : Sm 2 :=
  ⟨fun x => φ (x 1), (mem_smooth 2).2 fun k => (hφ k).comp (contDiff_apply ℝ ℝ 1)⟩

theorem lift1_t (φ : ℝ → ℝ) (hφ : ∀ k : ℕ, ContDiff ℝ k φ) : pd 2 0 (lift1 φ hφ) = 0 := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y : Fin 2 → ℝ => φ (y 1)) x (Pi.single 0 1) = 0
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have hd : HasDerivAt φ (deriv φ (x 1)) (x 1) :=
    (((hφ 1).differentiable (by norm_num)) (x 1)).hasDerivAt
  have h2 := hd.comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y : Fin 2 → ℝ => φ (y 1)) x = _ := h2.fderiv
  rw [h3]
  simp

theorem lift1_s (φ ψ : ℝ → ℝ) (hφ : ∀ k : ℕ, ContDiff ℝ k φ) (hψ : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hd : ∀ s, HasDerivAt φ (ψ s) s) : pd 2 1 (lift1 φ hφ) = lift1 ψ hψ := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y : Fin 2 → ℝ => φ (y 1)) x (Pi.single 1 1) = ψ (x 1)
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h2 := (hd (x 1)).comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y : Fin 2 → ℝ => φ (y 1)) x = _ := h2.fderiv
  rw [h3]
  simp

/-- 座標 t -/
def cT : Sm 2 := ⟨fun x => x 0, (mem_smooth 2).2 fun _ => contDiff_apply ℝ ℝ 0⟩

theorem cT_t : pd 2 0 cT = 1 := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y : Fin 2 → ℝ => y 0) x (Pi.single 0 1) = 1
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  rw [h1.fderiv]
  simp

theorem cT_s : pd 2 1 cT = 0 := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun y : Fin 2 → ℝ => y 0) x (Pi.single 1 1) = 0
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  rw [h1.fderiv]
  simp

theorem exp_smooth (k : ℕ) : ContDiff ℝ k Real.exp := Real.contDiff_exp

theorem expneg_smooth (k : ℕ) : ContDiff ℝ k (fun s : ℝ => Real.exp (-s)) :=
  Real.contDiff_exp.comp contDiff_neg

/-- e^{s} -/
noncomputable def ep : Sm 2 := lift1 Real.exp exp_smooth

/-- e^{−s} -/
noncomputable def em : Sm 2 := lift1 (fun s => Real.exp (-s)) expneg_smooth

theorem ep_t : pd 2 0 ep = 0 := lift1_t _ _
theorem em_t : pd 2 0 em = 0 := lift1_t _ _
theorem ep_s : pd 2 1 ep = ep := lift1_s _ _ _ _ Real.hasDerivAt_exp

theorem em_s : pd 2 1 em = -em := by
  have h := lift1_s (fun s => Real.exp (-s)) (fun s => -Real.exp (-s)) expneg_smooth
    (fun k => (expneg_smooth k).neg) (fun s => by
      have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      exact this.congr_deriv (by ring))
  exact h

theorem ep_em : ep * em = 1 := by
  apply Subtype.ext
  funext x
  show Real.exp (x 1) * Real.exp (-(x 1)) = 1
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- ベクトル場 a∂_t + b∂_s（C^∞ 関数の上の線形写像 f ↦ a f_t + b f_s） -/
noncomputable def vf (a b : Sm 2) : Module.End ℤ (Sm 2) :=
  (LinearMap.mulLeft ℤ a).comp (pd 2 0).toLinearMap
    + (LinearMap.mulLeft ℤ b).comp (pd 2 1).toLinearMap

theorem vf_apply (a b f : Sm 2) : vf a b f = a * pd 2 0 f + b * pd 2 1 f := rfl

/-- 計量 −e^{2s}dt² + ds² の Lie 微分の三つの成分（tt, ts, ss）。X = a∂_t + b∂_s -/
noncomputable def lieG (a b : Sm 2) : Sm 2 × Sm 2 × Sm 2 :=
  (vf a b (-(ep * ep)) + (-(ep * ep)) * pd 2 0 a + (-(ep * ep)) * pd 2 0 a,
   (-(ep * ep)) * pd 2 1 a + pd 2 0 b,
   vf a b 1 + pd 2 1 b + pd 2 1 b)

/-- 計量 −e^{2s}dt² + ds² の波動作用素 (1/√−g)∂_i(√−g g^{ij}∂_j f)。√−g = e^{s} -/
noncomputable def boxN (f : Sm 2) : Sm 2 :=
  em * (pd 2 0 (ep * (-(em * em)) * pd 2 0 f) + pd 2 1 (ep * pd 2 1 f))

/-- P = ∂_t -/
noncomputable def kP : Module.End ℤ (Sm 2) := vf 1 0
/-- D = t∂_t − ∂_s -/
noncomputable def kD : Module.End ℤ (Sm 2) := vf cT (-1)
/-- K = (t² + e^{−2s})∂_t − 2t∂_s -/
noncomputable def kK : Module.End ℤ (Sm 2) := vf (cT * cT + em * em) (-(cT + cT))

theorem pd_mul (i : Fin 2) (a b : Sm 2) : pd 2 i (a * b) = a * pd 2 i b + b * pd 2 i a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem pd_one (i : Fin 2) : pd 2 i (1 : Sm 2) = 0 := Derivation.map_one_eq_zero _

theorem kP_apply (f : Sm 2) : kP f = pd 2 0 f := by
  unfold kP; rw [vf_apply]; ring
theorem kD_apply (f : Sm 2) : kD f = cT * pd 2 0 f - pd 2 1 f := by
  unfold kD; rw [vf_apply]; ring
theorem kK_apply (f : Sm 2) :
    kK f = (cT * cT + em * em) * pd 2 0 f - (cT + cT) * pd 2 1 f := by
  unfold kK; rw [vf_apply]; ring

/-- 種類：定理。三つのベクトル場は計量 −e^{2s}dt² + ds² の Killing ベクトル場 -/
theorem neck_killing :
    lieG 1 0 = 0 ∧ lieG cT (-1) = 0 ∧ lieG (cT * cT + em * em) (-(cT + cT)) = 0 := by
  have hh := ep_em
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show vf 1 0 (-(ep * ep)) + (-(ep * ep)) * pd 2 0 1 + (-(ep * ep)) * pd 2 0 1 = 0
      simp only [vf_apply, map_neg, pd_mul, pd_one, ep_t, ep_s]; ring
    · show (-(ep * ep)) * pd 2 1 1 + pd 2 0 0 = 0
      simp only [pd_one, map_zero]; ring
    · show vf 1 0 1 + pd 2 1 0 + pd 2 1 0 = 0
      simp only [vf_apply, pd_one, map_zero]; ring
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show vf cT (-1) (-(ep * ep)) + (-(ep * ep)) * pd 2 0 cT + (-(ep * ep)) * pd 2 0 cT = 0
      simp only [vf_apply, map_neg, pd_mul, ep_t, ep_s, cT_t]; ring
    · show (-(ep * ep)) * pd 2 1 cT + pd 2 0 (-1) = 0
      simp only [map_neg, pd_one, cT_s]; ring
    · show vf cT (-1) 1 + pd 2 1 (-1) + pd 2 1 (-1) = 0
      simp only [vf_apply, map_neg, pd_one]; ring
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show vf (cT * cT + em * em) (-(cT + cT)) (-(ep * ep))
        + (-(ep * ep)) * pd 2 0 (cT * cT + em * em)
        + (-(ep * ep)) * pd 2 0 (cT * cT + em * em) = 0
      simp only [vf_apply, map_neg, map_add, pd_mul, ep_t, ep_s, em_t, cT_t]; ring
    · show (-(ep * ep)) * pd 2 1 (cT * cT + em * em) + pd 2 0 (-(cT + cT)) = 0
      simp only [map_neg, map_add, pd_mul, em_s, cT_t, cT_s]
      linear_combination (2 * (ep * em + 1)) * hh
    · show vf (cT * cT + em * em) (-(cT + cT)) 1 + pd 2 1 (-(cT + cT)) + pd 2 1 (-(cT + cT)) = 0
      simp only [vf_apply, map_neg, map_add, pd_one, cT_s]; ring

/-- C^∞ 関数の上の線形写像とみた三つの Killing ベクトル場 -/
noncomputable def eP : Module.End ℤ (Sm 2) := kP
noncomputable def eD : Module.End ℤ (Sm 2) := kD
noncomputable def eK : Module.End ℤ (Sm 2) := kK

/-- 種類：定理（古典の側の sl(2,ℝ)）。Killing ベクトル場は、C^∞ 関数の上で同じ交換関係をみたし、
    同じ式の Casimir は計量の波動作用素に等しい：C f = □f = f_ss + f_s − e^{−2s}f_tt -/
theorem neck_sl2 :
    IsSL2 eP eD eK ∧ (∀ f, cas eP eD eK f = boxN f)
    ∧ ∀ f, boxN f = pd 2 1 (pd 2 1 f) + pd 2 1 f - em * em * pd 2 0 (pd 2 0 f) := by
  have hh := ep_em
  have hbox : ∀ f, boxN f = pd 2 1 (pd 2 1 f) + pd 2 1 f - em * em * pd 2 0 (pd 2 0 f) := by
    intro f
    unfold boxN
    simp only [map_neg, pd_mul, ep_t, ep_s, em_t]
    linear_combination (pd 2 1 (pd 2 1 f) + pd 2 1 f - em * em * pd 2 0 (pd 2 0 f)) * hh
  refine ⟨⟨?_, ?_, ?_⟩, fun f => ?_, hbox⟩
  · refine LinearMap.ext fun f => ?_
    show kP (kD f) - kD (kP f) = kP f
    simp only [kP_apply, kD_apply, map_sub, pd_mul, cT_t, cT_s]
    rw [pd_comm 2 0 1 f]
    ring
  · refine LinearMap.ext fun f => ?_
    show kP (kK f) - kK (kP f) = kD f + kD f
    simp only [kP_apply, kD_apply, kK_apply, map_sub, map_add, pd_mul, cT_t, cT_s, em_t]
    rw [pd_comm 2 0 1 f]
    ring
  · refine LinearMap.ext fun f => ?_
    show kD (kK f) - kK (kD f) = kK f
    simp only [kD_apply, kK_apply, map_sub, map_add, pd_mul, cT_t, cT_s, em_t, em_s]
    rw [pd_comm 2 0 1 f]
    ring
  · rw [hbox]
    show kD (kD f) - kD f - kK (kP f) = _
    simp only [kP_apply, kD_apply, kK_apply, map_sub, map_add, pd_mul, cT_t, cT_s]
    rw [pd_comm 2 0 1 f]
    ring

/-- 定数 c の関数 -/
def kc (c : ℝ) : Sm 2 := ⟨fun _ => c, (mem_smooth 2).2 fun _ => contDiff_const⟩

theorem pd_kc (i : Fin 2) (c : ℝ) : pd 2 i (kc c) = 0 := by
  apply Subtype.ext
  funext x
  show fderiv ℝ (fun _ : Fin 2 → ℝ => c) x (Pi.single i 1) = 0
  rw [fderiv_const]
  rfl

/-- 首の上の Yang–Mills の式の残差 □W − W(W² − 1)（ℓ = 1） -/
noncomputable def ymRes (W : Sm 2) : Sm 2 := boxN W - W * (W * W - 1)

/-- 種類：定理。W = εw を代入して ε = 0 で微分すると、C w + w が残る（線形化の質量は m²ℓ² = −1） -/
theorem ym_linearized (w : Sm 2) (x : Fin 2 → ℝ) :
    HasDerivAt (fun ε : ℝ => (ymRes (kc ε * w) : (Fin 2 → ℝ) → ℝ) x)
      (((cas eP eD eK w + w : Sm 2) : (Fin 2 → ℝ) → ℝ) x) 0 := by
  have e1 : ∀ ε : ℝ, ymRes (kc ε * w)
      = kc ε * boxN w - kc ε * w * (kc ε * w * (kc ε * w) - 1) := by
    intro ε
    unfold ymRes
    rw [neck_sl2.2.2, neck_sl2.2.2]
    simp only [pd_mul, pd_kc, mul_zero, add_zero]
    ring
  have e2 : (fun ε : ℝ => (ymRes (kc ε * w) : (Fin 2 → ℝ) → ℝ) x)
      = fun ε : ℝ => ε * (boxN w : (Fin 2 → ℝ) → ℝ) x
        - ε * (w : (Fin 2 → ℝ) → ℝ) x
          * (ε * (w : (Fin 2 → ℝ) → ℝ) x * (ε * (w : (Fin 2 → ℝ) → ℝ) x) - 1) := by
    funext ε
    rw [e1]
    rfl
  rw [e2, neck_sl2.2.1]
  show HasDerivAt _ ((boxN w : (Fin 2 → ℝ) → ℝ) x + (w : (Fin 2 → ℝ) → ℝ) x) 0
  generalize (boxN w : (Fin 2 → ℝ) → ℝ) x = b
  generalize (w : (Fin 2 → ℝ) → ℝ) x = a
  have hi := hasDerivAt_id (0 : ℝ)
  have h1 := hi.mul_const b
  have h2 := hi.mul_const a
  have h3 := h1.sub (h2.mul ((h2.mul h2).sub_const 1))
  refine HasDerivAt.congr_deriv (f := fun ε : ℝ => ε * b - ε * a * (ε * a * (ε * a) - 1)) h3 ?_
  simp

/-! ## (5) 静的な摂動と節 -/

/-- ω = √3/2 -/
noncomputable def om : ℝ := √3 / 2

theorem om_pos : 0 < om := by unfold om; positivity

theorem om_sq : om ^ 2 = 3 / 4 := by
  unfold om; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- 種類：定理。静的な摂動 w = φ(s) について、C w = −w ⇔ φ″ + φ′ + φ = 0 -/
theorem static_iff (φ φ1 φ2 : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ)
    (h1 : ∀ s, HasDerivAt φ (φ1 s) s) (h2 : ∀ s, HasDerivAt φ1 (φ2 s) s) :
    cas eP eD eK (lift1 φ h0) = -lift1 φ h0 ↔ ∀ s, φ2 s + φ1 s + φ s = 0 := by
  have e1 : φ1 = deriv φ := funext fun s => (h1 s).deriv.symm
  have e2 : φ2 = deriv φ1 := funext fun s => (h2 s).deriv.symm
  have hd : ∀ g : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k g) → ∀ k : ℕ, ContDiff ℝ k (deriv g) := by
    intro g hg k
    have := hg (k + 1)
    push_cast at this
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have c1 : ∀ k : ℕ, ContDiff ℝ k φ1 := by rw [e1]; exact hd φ h0
  have c2 : ∀ k : ℕ, ContDiff ℝ k φ2 := by rw [e2]; exact hd φ1 c1
  rw [neck_sl2.2.1, neck_sl2.2.2, lift1_t, map_zero, mul_zero, sub_zero, lift1_s φ φ1 h0 c1 h1,
    lift1_s φ1 φ2 c1 c2 h2]
  constructor
  · intro h s
    have := congrFun (congrArg Subtype.val h) (fun _ => s)
    have h' : φ2 s + φ1 s = -φ s := this
    linarith
  · intro h
    apply Subtype.ext
    funext x
    show φ2 (x 1) + φ1 (x 1) = -φ (x 1)
    linarith [h (x 1)]

/-- 種類：定理。φ″ + φ′ + φ = 0 の解はすべて e^{−s/2}(a cos ωs + b sin ωs)、ω = √3/2 -/
theorem static_solution (φ φ1 φ2 : ℝ → ℝ) (h1 : ∀ s, HasDerivAt φ (φ1 s) s)
    (h2 : ∀ s, HasDerivAt φ1 (φ2 s) s) (he : ∀ s, φ2 s + φ1 s + φ s = 0) :
    ∃ a b : ℝ, ∀ s, φ s = Real.exp (-(s / 2)) * (a * Real.cos (om * s) + b * Real.sin (om * s)) := by
  have hω := om_pos.ne'
  have hsq := om_sq
  have dE : ∀ s : ℝ, HasDerivAt (fun y : ℝ => Real.exp (y / 2)) (Real.exp (s / 2) * (1 / 2)) s :=
    fun s => ((hasDerivAt_id' s).div_const 2).exp
  have dl : ∀ s : ℝ, HasDerivAt (fun y : ℝ => om * y) om s := fun s => by
    simpa using (hasDerivAt_id s).const_mul om
  have dC : ∀ s : ℝ, HasDerivAt (fun y : ℝ => Real.cos (om * y)) (-Real.sin (om * s) * om) s :=
    fun s => (Real.hasDerivAt_cos (om * s)).comp s (dl s)
  have dS : ∀ s : ℝ, HasDerivAt (fun y : ℝ => Real.sin (om * y)) (Real.cos (om * s) * om) s :=
    fun s => (Real.hasDerivAt_sin (om * s)).comp s (dl s)
  have dG : ∀ s, HasDerivAt (fun y => (φ1 y + φ y / 2) / om) ((φ2 s + φ1 s / 2) / om) s :=
    fun s => ((h2 s).add ((h1 s).div_const 2)).div_const om
  have dA : ∀ s, HasDerivAt (fun y => Real.exp (y / 2)
      * (φ y * Real.cos (om * y) - (φ1 y + φ y / 2) / om * Real.sin (om * y))) 0 s := by
    intro s
    refine ((dE s).mul (((h1 s).mul (dC s)).sub ((dG s).mul (dS s)))).congr_deriv ?_
    have e2 : φ2 s = -φ1 s - φ s := by linarith [he s]
    beta_reduce
    rw [e2]
    field_simp
    linear_combination (-(8 * om * Real.exp (s / 2) * φ s * Real.sin (om * s))) * hsq
  have dB : ∀ s, HasDerivAt (fun y => Real.exp (y / 2)
      * (φ y * Real.sin (om * y) + (φ1 y + φ y / 2) / om * Real.cos (om * y))) 0 s := by
    intro s
    refine ((dE s).mul (((h1 s).mul (dS s)).add ((dG s).mul (dC s)))).congr_deriv ?_
    have e2 : φ2 s = -φ1 s - φ s := by linarith [he s]
    beta_reduce
    rw [e2]
    field_simp
    linear_combination (8 * om * Real.exp (s / 2) * φ s * Real.cos (om * s)) * hsq
  have cA := is_const_of_deriv_eq_zero (fun s => (dA s).differentiableAt) (fun s => (dA s).deriv)
  have cB := is_const_of_deriv_eq_zero (fun s => (dB s).differentiableAt) (fun s => (dB s).deriv)
  refine ⟨Real.exp ((0 : ℝ) / 2)
      * (φ 0 * Real.cos (om * 0) - (φ1 0 + φ 0 / 2) / om * Real.sin (om * 0)),
    Real.exp ((0 : ℝ) / 2)
      * (φ 0 * Real.sin (om * 0) + (φ1 0 + φ 0 / 2) / om * Real.cos (om * 0)), fun s => ?_⟩
  · have hA := cA s 0
    have hB := cB s 0
    rw [← hA, ← hB]
    have hx : Real.exp (-(s / 2)) * Real.exp (s / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hc := Real.sin_sq_add_cos_sq (om * s)
    linear_combination (-(φ s * (Real.sin (om * s) ^ 2 + Real.cos (om * s) ^ 2))) * hx
      - φ s * hc

/-- 種類：定理（古典の n の側）。φ″ + φ′ + φ = 0 の 0 でない解は節をもち、一つの節 s₀ から見た節の全体は
    s₀ + 2πk/√3（k は整数）。隣り合う節の間隔は 2π/√3 -/
theorem static_nodes (φ φ1 φ2 : ℝ → ℝ) (h1 : ∀ s, HasDerivAt φ (φ1 s) s)
    (h2 : ∀ s, HasDerivAt φ1 (φ2 s) s) (he : ∀ s, φ2 s + φ1 s + φ s = 0) (hne : ∃ s, φ s ≠ 0) :
    ∃ s0, φ s0 = 0 ∧ ∀ s, φ s = 0 ↔ ∃ k : ℤ, s = s0 + k * (2 * Real.pi / √3) := by
  obtain ⟨a, b, hs⟩ := static_solution φ φ1 φ2 h1 h2 he
  have hω := om_pos.ne'
  have hz : ∀ s, φ s = 0 ↔ a * Real.cos (om * s) + b * Real.sin (om * s) = 0 := fun s => by
    rw [hs s]; simp [Real.exp_ne_zero]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, a * Real.cos θ + b * Real.sin θ = 0 := by
    by_cases hb : b = 0
    · exact ⟨Real.pi / 2, by rw [hb, Real.cos_pi_div_two]; ring⟩
    · refine ⟨Real.arctan (-a / b), ?_⟩
      have h3 := Real.tan_arctan (-a / b)
      have h4 := (Real.cos_arctan_pos (-a / b)).ne'
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff h4 hb] at h3
      linear_combination h3
  have hl : -a * Real.sin θ + b * Real.cos θ ≠ 0 := by
    intro h0
    have hc := Real.sin_sq_add_cos_sq θ
    have ha : a = 0 := by linear_combination Real.cos θ * hθ - Real.sin θ * h0 - a * hc
    have hb : b = 0 := by linear_combination Real.sin θ * hθ + Real.cos θ * h0 - b * hc
    obtain ⟨s, hsn⟩ := hne
    exact hsn (by rw [hs s, ha, hb]; ring)
  have e0 : om * (θ / om) = θ := by field_simp
  refine ⟨θ / om, (hz _).2 (by rw [e0]; exact hθ), fun s => ?_⟩
  have key : a * Real.cos (om * s) + b * Real.sin (om * s)
      = (-a * Real.sin θ + b * Real.cos θ) * Real.sin (om * s - θ) := by
    rw [Real.sin_sub]
    have hc := Real.sin_sq_add_cos_sq θ
    linear_combination (-(a * Real.cos (om * s) + b * Real.sin (om * s))) * hc
      + (Real.cos (om * s) * Real.cos θ + Real.sin (om * s) * Real.sin θ) * hθ
  rw [hz, key, mul_eq_zero, or_iff_right hl, Real.sin_eq_zero_iff]
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have e1 : 2 * Real.pi / √3 = Real.pi / om := by
    unfold om; field_simp; ring
  rw [e1]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp
    linear_combination -hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp

end Neck

/-! ## (6) まとめ -/

/-- 種類：補題。Δ(Δ − 1) = −1 ⇔ Δ = ½ ± i√3/2 -/
theorem weight_roots (Δ : ℂ) :
    Δ * (Δ - 1) = -1 ↔ Δ = 1 / 2 + (√3 / 2 : ℝ) * I ∨ Δ = 1 / 2 - (√3 / 2 : ℝ) * I := by
  have h3 : (((√3 / 2 : ℝ) : ℂ)) ^ 2 = 3 / 4 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    push_cast; norm_num
  have key : Δ * (Δ - 1) + 1 = (Δ - (1 / 2 + (√3 / 2 : ℝ) * I)) * (Δ - (1 / 2 - (√3 / 2 : ℝ) * I)) := by
    linear_combination (-1) * h3 + (((√3 / 2 : ℝ) : ℂ)) ^ 2 * Complex.I_sq
  rw [← sub_eq_zero (a := Δ * (Δ - 1)), sub_neg_eq_add, key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- 種類：組立て定理（α-XIV.7 の見出し）。
    (1) 量子の n：ユニタリな表現の最低の重さのベクトル v から作った n 番目の準位 Eⁿv は、重さが h + n
        （h は 0 以上の実数）で、Casimir は n によらず h(h − 1) ≥ −1/4。−1 にはならない。
    (2) 離散系列はすべての h > 0 で存在し、すべての準位が 0 でない。
    (3) 首の AdS₂ の Killing ベクトル場は、C^∞ 関数の上で同じ交換関係をみたし、同じ式の Casimir は □ に等しい。
        W = 0 のまわりの Yang–Mills の線形化は C w = −w。
    (4) 古典の n：静的で 0 でない w の節は、間隔 2π/√3 で並ぶ。
    (5) Casimir −1 は Δ = ½ ± i√3/2（主系列の ν = √3/2）。ユニタリな表現の中で Casimir −1 の重さのベクトルは、
        何度上げても下げても 0 にならない。 -/
theorem xiv7_headline :
    (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (H E F : V →ₗ[ℂ] V),
      UnitaryRep ip H E F → IsSL2 (gP H E F) (gD E F) (gK H E F)
        ∧ (∀ (v : V) (c : ℂ), v ≠ 0 → F v = 0 → H v = c • v →
          ∃ h : ℝ, c = (h : ℂ) ∧ 0 ≤ h ∧ -1 / 4 ≤ h * (h - 1)
            ∧ (∀ n : ℕ, H ((E ^ n) v) = ((h : ℂ) + n) • (E ^ n) v
              ∧ cas (gP H E F) (gD E F) (gK H E F) ((E ^ n) v)
                = ((h * (h - 1) : ℝ) : ℂ) • (E ^ n) v)
            ∧ (0 < h → ∀ n : ℕ, (E ^ n) v ≠ 0)
            ∧ cas (gP H E F) (gD E F) (gK H E F) v ≠ -v)
        ∧ ∀ (v : V) (c : ℂ), v ≠ 0 → H v = c • v →
          cas (gP H E F) (gD E F) (gK H E F) v = -v → ∀ n : ℕ, (E ^ n) v ≠ 0 ∧ (F ^ n) v ≠ 0)
    ∧ (∀ h : ℝ, 0 < h → ∃ H E F : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ), UnitaryRep fip H E F
        ∧ F (Finsupp.single 0 1) = 0
        ∧ H (Finsupp.single 0 1) = (h : ℂ) • Finsupp.single 0 1
        ∧ ∀ n : ℕ, (E ^ n) (Finsupp.single 0 1) ≠ 0)
    ∧ (IsSL2 eP eD eK ∧ (∀ f, cas eP eD eK f = boxN f)
        ∧ ∀ w x, HasDerivAt (fun ε : ℝ => (ymRes (kc ε * w) : (Fin 2 → ℝ) → ℝ) x)
          (((cas eP eD eK w + w : CFT.SmoothBridge.Sm 2) : (Fin 2 → ℝ) → ℝ) x) 0)
    ∧ (∀ (φ φ1 φ2 : ℝ → ℝ) (h0 : ∀ k : ℕ, ContDiff ℝ k φ), (∀ s, HasDerivAt φ (φ1 s) s) →
        (∀ s, HasDerivAt φ1 (φ2 s) s) → (∃ s, φ s ≠ 0) →
        cas eP eD eK (lift1 φ h0) = -lift1 φ h0 →
        ∃ s0, φ s0 = 0 ∧ ∀ s, φ s = 0 ↔ ∃ k : ℤ, s = s0 + k * (2 * Real.pi / √3))
    ∧ (∀ Δ : ℂ, Δ * (Δ - 1) = -1 ↔ Δ = 1 / 2 + (√3 / 2 : ℝ) * I ∨ Δ = 1 / 2 - (√3 / 2 : ℝ) * I)
    ∧ ∃ H E F : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ), UnitaryRep fip H E F
        ∧ ∀ x, cas (gP H E F) (gD E F) (gK H E F) x = -x := by
  refine ⟨?_, ?_, ⟨neck_sl2.1, neck_sl2.2.1, ym_linearized⟩, ?_, weight_roots, ?_⟩
  · intro V _ _ ip H E F h
    exact ⟨(real_generators h).1, fun v c hv hF hH => lowest_weight h hv hF hH,
      fun v c hv hH hC n => minusOne_two_sided h hv hH hC n⟩
  · intro h hh
    have hu := discrete_unitary h hh
    have hF : sh (fun n : ℕ => √((n : ℝ) * (n - 1 + 2 * h))) (fun n => n - 1)
        (Finsupp.single 0 1) = 0 := by
      rw [sh_single]; simp
    have hH : sh (fun n : ℕ => h + n) id (Finsupp.single 0 1)
        = (h : ℂ) • Finsupp.single 0 1 := by
      rw [sh_single, Finsupp.smul_single]; simp
    have hv : (Finsupp.single 0 1 : ℕ →₀ ℂ) ≠ 0 := by simp
    refine ⟨_, _, _, hu, hF, hH, ?_⟩
    obtain ⟨k, hk, -, -, -, hn, -⟩ := lowest_weight hu hv hF hH
    have : h = k := by exact_mod_cast hk
    exact hn (this ▸ hh)
  · intro φ φ1 φ2 h0 h1 h2 hne hC
    exact static_nodes φ φ1 φ2 h1 h2 ((static_iff φ φ1 φ2 h0 h1 h2).1 hC) hne
  · refine ⟨_, _, _, principal_unitary (√3 / 2), fun x => ?_⟩
    rw [principal_casimir, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end CFT.TwoN
