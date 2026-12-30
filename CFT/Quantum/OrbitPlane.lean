/-
  VI.6：首の軌道の空間は平面 ℂ に同相（K = K₀ を含む）。

  不変量 (B, S, J)（`OrbitInvariants`）の関係 J² = S(B² − ℓ²) は、ρ = B² − ℓ² とおいて
      w = (ρ − S) + 2iJ、 |w| = ρ + S
  で解ける（ρ = (|w| + Re w)/2、S = (|w| − Re w)/2、J = Im w/2）。
  * 二点が同じ軌道の上 ⇔ w が等しい。w は ℂ の全体をとる。軌道の空間 {H = 0、b > 0}/軌道 ≃ₜ ℂ（`orbit_plane`）
  * K > K₀ では w = ρ(1 + 4icT)²。w = 0 は平衡点 (a, b, p_a, p_b) = (0, ℓ, 0, 0) だけ
  * 拘束 dh = 0 の接ベクトルの上で |w|·B·ω = (c/2) d(Im w)∧d(Re w)（`symp_plane`）。平衡点の外では ω は 0 でない（`symp_nondeg`）。
  接空間・簡約した面積形式・(K, T) の半平面は `OrbitReduced`。
  注記（ここでは定理にしない）：ζ² = w、ζ = ξ + iη とおくと ρ = ξ²、ω = (2c/√(ℓ² + ξ²)) dη∧dξ で、ζ の平面では滑らかで 0 にならない。
  軌道の空間はそれを ζ ~ −ζ で割ったもので、w = 0 は錐の点。
-/
import CFT.Quantum.OrbitInvariants
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph
import CFT.Foundations.HypothesisType

namespace CFT.NeckOrbit

open Real Set Filter Topology CFT.AlphaVI CFT.AlphaCompleteA

set_option maxHeartbeats 1000000

variable {c l : ℝ}

/-- w = (B² − ℓ² − S) + 2iJ（定義） -/
noncomputable def wm (c l : ℝ) (z : Pt) : ℂ := ⟨iB c l z ^ 2 - l ^ 2 - iS c z, 2 * iJ c l z⟩

theorem csq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  ring

/-- 補題（中）：|w| = (B² − ℓ²) + S -/
theorem wm_norm (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : Surf c l z) : ‖wm c l z‖ = iB c l z ^ 2 - l ^ 2 + iS c z := by
  obtain ⟨r, s⟩ := inv_rel hc h
  have b := (iB_ge (l := l) hc h.b).1
  have ρ : 0 ≤ iB c l z ^ 2 - l ^ 2 := by nlinarith
  have e : ‖wm c l z‖ ^ 2 = (iB c l z ^ 2 - l ^ 2 + iS c z) ^ 2 := by
    rw [csq]
    show (iB c l z ^ 2 - l ^ 2 - iS c z) ^ 2 + (2 * iJ c l z) ^ 2 = _
    linear_combination 4 * r
  have f : (‖wm c l z‖ - (iB c l z ^ 2 - l ^ 2 + iS c z)) * (‖wm c l z‖ + (iB c l z ^ 2 - l ^ 2 + iS c z)) = 0 := by linear_combination e
  have n := norm_nonneg (wm c l z)
  rcases mul_eq_zero.1 f with g | g <;> linarith

/-- 補題（中）：w から (B, S, J) が決まる -/
theorem wm_inj (hc : 0 < c) (hl : 0 < l) {z z' : Pt} (h : Surf c l z) (h' : Surf c l z') :
    wm c l z = wm c l z' ↔ iB c l z = iB c l z' ∧ iS c z = iS c z' ∧ iJ c l z = iJ c l z' := by
  constructor
  · intro e
    have n : ‖wm c l z‖ = ‖wm c l z'‖ := by rw [e]
    rw [wm_norm hc hl h, wm_norm hc hl h'] at n
    have r : iB c l z ^ 2 - l ^ 2 - iS c z = iB c l z' ^ 2 - l ^ 2 - iS c z' := congrArg Complex.re e
    have i : 2 * iJ c l z = 2 * iJ c l z' := congrArg Complex.im e
    have b := (iB_ge (l := l) hc h.b).1
    have b' := (iB_ge (l := l) hc h'.b).1
    refine ⟨?_, by linarith, by linarith⟩
    have f : (iB c l z - iB c l z') * (iB c l z + iB c l z') = 0 := by linarith
    rcases mul_eq_zero.1 f with g | g <;> linarith
  · rintro ⟨h1, h2, h3⟩
    unfold wm
    rw [h1, h2, h3]

/-- 補題（中）：w は ℂ の全体をとる -/
theorem wm_surj (hc : 0 < c) (hl : 0 < l) (w : ℂ) : ∃ z, Surf c l z ∧ wm c l z = w := by
  have n := abs_le.1 (Complex.abs_re_le_abs w)
  rw [← Complex.norm_eq_abs] at n
  have q := csq w
  have l2 : 0 < l ^ 2 := by positivity
  have s : √((‖w‖ + w.re) / 2 + l ^ 2) ^ 2 = (‖w‖ + w.re) / 2 + l ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨z, h, h1, h2, h3⟩ := (inv_range hc hl (√((‖w‖ + w.re) / 2 + l ^ 2)) ((‖w‖ - w.re) / 2) (w.im / 2)).2
    ⟨Real.le_sqrt_of_sq_le (by linarith), by linarith, by rw [s]; linear_combination (-1 / 4) * q⟩
  refine ⟨z, h, Complex.ext ?_ ?_⟩
  · show iB c l z ^ 2 - l ^ 2 - iS c z = w.re
    rw [h1, h2, s]
    ring
  · show 2 * iJ c l z = w.im
    rw [h3]
    ring

/-- 補題（中）：K > K₀ では w = ρ(1 + 4icT)²、w = 0 は平衡点だけ -/
theorem wm_form (hc : 0 < c) (hl : 0 < l) {z : Pt} :
    (On c l z → wm c l z = ((iB c l z ^ 2 - l ^ 2 : ℝ) : ℂ) * (1 + ((4 * c * Tc c l z : ℝ) : ℂ) * Complex.I) ^ 2) ∧
    (Surf c l z → (wm c l z = 0 ↔ z = ⟨0, l, 0, 0⟩)) := by
  constructor
  · intro h
    obtain ⟨j, s⟩ := inv_T hc hl h
    have e : (1 + ((4 * c * Tc c l z : ℝ) : ℂ) * Complex.I) ^ 2 = ⟨1 - (4 * c * Tc c l z) ^ 2, 2 * (4 * c * Tc c l z)⟩ := by
      rw [sq]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.mul_im]
        ring
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.mul_im]
        ring
    rw [e]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      show iB c l z ^ 2 - l ^ 2 - iS c z = _
      rw [s]
      ring
    · rw [Complex.im_ofReal_mul]
      show 2 * iJ c l z = _
      rw [j]
      ring
  · intro h
    constructor
    · intro e
      have n := wm_norm hc hl h
      rw [e, norm_zero] at n
      have s := (inv_rel hc h).2
      have b := (iB_ge (l := l) hc h.b).1
      have ρ : 0 ≤ iB c l z ^ 2 - l ^ 2 := by nlinarith
      have S0 : iS c z = 0 := by linarith
      have f : (iB c l z - l) * (iB c l z + l) = 0 := by linarith
      have B0 : iB c l z = l := by
        rcases mul_eq_zero.1 f with g | g <;> linarith
      obtain ⟨α, k⟩ := base_form hc hl h.b B0
      rw [S0, Real.sqrt_zero, zero_div, zero_mul, zero_mul, mul_zero] at k
      exact k
    · rintro rfl
      have B0 : iB c l ⟨0, l, 0, 0⟩ = l := (iB_ge hc hl).2.2 ⟨rfl, rfl⟩
      unfold wm
      rw [B0]
      unfold iS iJ
      apply Complex.ext <;> simp

/-! ### 軌道の空間 -/

/-- 座標 (a, b, p_a, p_b) から点へ（定義） -/
def toPt (p : ℝ × ℝ × ℝ × ℝ) : Pt := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- 拘束面 {H = 0、b > 0} ⊂ ℝ⁴（定義、相対位相） -/
abbrev Sf (c l : ℝ) : Type := {p : ℝ × ℝ × ℝ × ℝ // Surf c l (toPt p)}

theorem orb_wm (hc : 0 < c) (hl : 0 < l) (p q : Sf c l) :
    SameOrbit c l (toPt p.1) (toPt q.1) ↔ wm c l (toPt p.1) = wm c l (toPt q.1) :=
  (same_orbit_iff hc hl p.2 q.2).trans (wm_inj hc hl p.2 q.2).symm

/-- 同じ軌道の上にあるという同値関係（定義） -/
def orbS (hc : 0 < c) (hl : 0 < l) : Setoid (Sf c l) where
  r p q := SameOrbit c l (toPt p.1) (toPt q.1)
  iseqv := ⟨fun p => (orb_wm hc hl p p).2 rfl, fun {p q} h => (orb_wm hc hl q p).2 ((orb_wm hc hl p q).1 h).symm,
    fun {p q r} h k => (orb_wm hc hl p r).2 (((orb_wm hc hl p q).1 h).trans ((orb_wm hc hl q r).1 k))⟩

theorem wm_cont (hc : 0 < c) : Continuous fun p : Sf c l => wm c l (toPt p.1) := by
  have b0 : ∀ p : Sf c l, 2 * p.1.2.1 ≠ 0 := fun p => mul_ne_zero two_ne_zero p.2.b.ne'
  have B : Continuous fun p : Sf c l => iB c l (toPt p.1) := by
    unfold iB toPt
    exact Continuous.div (by fun_prop) (by fun_prop) b0
  have S : Continuous fun p : Sf c l => iS c (toPt p.1) := by
    unfold iS toPt
    fun_prop
  have J : Continuous fun p : Sf c l => iJ c l (toPt p.1) := by
    unfold iJ toPt
    fun_prop
  have e : (fun p : Sf c l => wm c l (toPt p.1)) = fun p : Sf c l =>
      ((iB c l (toPt p.1) ^ 2 - l ^ 2 - iS c (toPt p.1) : ℝ) : ℂ) + ((2 * iJ c l (toPt p.1) : ℝ) : ℂ) * Complex.I :=
    funext fun p => (Complex.mk_eq_add_mul_I _ _)
  rw [e]
  exact (Complex.continuous_ofReal.comp (((B.pow 2).sub continuous_const).sub S)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul J)).mul continuous_const)

/-- 補題（中）：|w| ≤ R なら (a, b, p_a, p_b) は有界で、b は 0 から離れる -/
theorem wm_bound (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : Surf c l z) {R M : ℝ} (hR : ‖wm c l z‖ ≤ R) (hM : R + l ^ 2 + 1 ≤ M) :
    l ^ 2 / (2 * M) ≤ z.b ∧ z.b ≤ 2 * M ∧ |z.pa| ≤ 4 * c * M ∧ |z.a| ≤ (R + 1) * (2 * M / l ^ 2) ∧ |z.pb| ≤ 2 * c * ((R + 1) * (2 * M / l ^ 2)) := by
  have l2 : 0 < l ^ 2 := by positivity
  have R0 : 0 ≤ R := (norm_nonneg _).trans hR
  have M1 : 0 < M := by linarith
  rw [wm_norm hc hl h] at hR
  have s := (inv_rel hc h).2
  have b := (iB_ge (l := l) hc h.b).1
  have ρ : 0 ≤ iB c l z ^ 2 - l ^ 2 := by nlinarith
  have BM : iB c l z ≤ M := by nlinarith [sq_nonneg (iB c l z - 1)]
  have SR : iS c z ≤ R := by linarith
  have eB : iB c l z * (2 * z.b) = (z.pa / (2 * c)) ^ 2 + z.b ^ 2 + l ^ 2 := by
    unfold iB
    exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h.b.ne')
  have bM : iB c l z * (2 * z.b) ≤ M * (2 * z.b) := mul_le_mul_of_nonneg_right BM (by linarith [h.b])
  have p2 := sq_nonneg (z.pa / (2 * c))
  have b2 := sq_nonneg z.b
  have lo : l ^ 2 / (2 * M) ≤ z.b := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi : z.b ≤ 2 * M := by
    refine le_of_mul_le_mul_right (?_ : z.b * z.b ≤ 2 * M * z.b) h.b
    linarith [sq z.b]
  have div : ∀ x : ℝ, (x * z.b) ^ 2 ≤ R → |x| ≤ (R + 1) * (2 * M / l ^ 2) := fun x hx => by
    have k : |x| * z.b ≤ R + 1 := by
      rw [← abs_of_pos h.b, ← abs_mul]
      exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    have g : |x| * (l ^ 2 / (2 * M)) ≤ R + 1 := (mul_le_mul_of_nonneg_left lo (abs_nonneg x)).trans k
    have u : |x| = |x| * (l ^ 2 / (2 * M)) * (2 * M / l ^ 2) := by
      field_simp
    rw [u]
    exact mul_le_mul_of_nonneg_right g (by positivity)
  have c2 : (0 : ℝ) < 2 * c := by linarith
  have scale : ∀ {x y : ℝ}, |x / (2 * c)| ≤ y → |x| ≤ 2 * c * y := fun {x y} hx => by
    rw [abs_div, abs_of_pos c2, div_le_iff₀ c2] at hx
    linarith
  refine ⟨lo, hi, ?_, div _ ?_, scale (div _ ?_)⟩
  · have := scale (x := z.pa) (y := 2 * M) (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
    linarith
  · unfold iS at SR
    nlinarith [sq_nonneg (z.b * (z.pb / (2 * c)))]
  · unfold iS at SR
    nlinarith [sq_nonneg (z.a * z.b)]

/-- 補題（重）：w は固有写像 -/
theorem wm_proper (hc : 0 < c) (hl : 0 < l) : IsProperMap fun p : Sf c l => wm c l (toPt p.1) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨wm_cont hc, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set M := R + l ^ 2 + 1
  set A := (R + 1) * (2 * M / l ^ 2)
  let C : Set (ℝ × ℝ × ℝ × ℝ) := Icc (-A) A ×ˢ Icc (l ^ 2 / (2 * M)) (2 * M) ×ˢ Icc (-(4 * c * M)) (4 * c * M) ×ˢ Icc (-(2 * c * A)) (2 * c * A)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  rcases (Set.eq_empty_or_nonempty K) with rfl | ⟨w0, hw0⟩
  · simp
  have R0 : 0 ≤ R := (norm_nonneg w0).trans (by simpa using hR hw0)
  have l2 : 0 < l ^ 2 := by positivity
  have M0 : 0 < M := by positivity
  have hD : IsCompact ((Subtype.val : Sf c l → ℝ × ℝ × ℝ × ℝ) ⁻¹' C) := by
    rw [Subtype.isCompact_iff]
    have e : (Subtype.val : Sf c l → ℝ × ℝ × ℝ × ℝ) '' (Subtype.val ⁻¹' C) = C ∩ {p | p.1 * (p.2.2.1 / (2 * c)) ^ 2
        - 2 * (p.2.2.1 / (2 * c)) * (p.2.2.2 / (2 * c)) * p.2.1 - p.1 * (p.2.1 ^ 2 - l ^ 2) = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, hn_zero hc q.2⟩
      · rintro ⟨h1, h2⟩
        have b : 0 < p.2.1 := lt_of_lt_of_le (by positivity) h1.2.1.1
        refine ⟨⟨p, b, ?_⟩, h1, rfl⟩
        have k : Hfun p.1 p.2.1 p.2.2.1 p.2.2.2 c l = c / p.2.1 ^ 2 * (p.1 * (p.2.2.1 / (2 * c)) ^ 2
            - 2 * (p.2.2.1 / (2 * c)) * (p.2.2.2 / (2 * c)) * p.2.1 - p.1 * (p.2.1 ^ 2 - l ^ 2)) := by
          have := hc.ne'
          have := b.ne'
          unfold Hfun
          field_simp
          ring
        simp only [mem_setOf_eq] at h2
        exact k.trans (by rw [h2, mul_zero])
    rw [e]
    exact hC.inter_right (isClosed_eq (by fun_prop) continuous_const)
  refine hD.of_isClosed_subset (hK.isClosed.preimage (wm_cont hc)) fun p hp => ?_
  have n : ‖wm c l (toPt p.1)‖ ≤ R := by simpa using hR hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := wm_bound hc hl p.2 n le_rfl
  exact ⟨abs_le.1 h4, ⟨h1, h2⟩, abs_le.1 h3, abs_le.1 h5⟩

/-- 定理（重・主）：首の軌道の空間は w によって ℂ に同相（K = K₀ の軌道と平衡点を含む） -/
theorem orbit_plane (hc : 0 < c) (hl : 0 < l) :
    ∃ Φ : Quotient (orbS hc hl) ≃ₜ ℂ, ∀ p : Sf c l, Φ (Quotient.mk (orbS hc hl) p) = wm c l (toPt p.1) := by
  have sj : Function.Surjective fun p : Sf c l => wm c l (toPt p.1) := fun w => by
    obtain ⟨z, h, e⟩ := wm_surj hc hl w
    exact ⟨⟨(z.a, z.b, z.pa, z.pb), h⟩, e⟩
  have q := (wm_proper hc hl).isClosedMap.isQuotientMap (wm_cont hc) sj
  let f : Quotient (orbS hc hl) → ℂ := Quotient.lift (fun p : Sf c l => wm c l (toPt p.1)) fun p r h => (orb_wm hc hl p r).1 h
  have fb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y fun p r h => Quotient.sound ((orb_wm hc hl p r).2 h)
    · intro w
      obtain ⟨p, e⟩ := sj w
      exact ⟨Quotient.mk _ p, e⟩
  let e := Equiv.ofBijective f fb
  refine ⟨⟨e, Continuous.quotient_lift (wm_cont hc) _, ?_⟩, fun p => rfl⟩
  refine q.continuous_iff.2 ?_
  have k : (e.symm ∘ fun p : Sf c l => wm c l (toPt p.1)) = Quotient.mk (orbS hc hl) :=
    funext fun p => (Equiv.symm_apply_eq e).2 rfl
  show Continuous (e.symm ∘ fun p : Sf c l => wm c l (toPt p.1))
  rw [k]
  exact continuous_quotient_mk'

/-! ### 平面の上のシンプレクティック形式 -/

/-- 定理（重）：dh = 0 の接ベクトルの上で |w|·B·ω = (c/2) d(Im w)∧d(Re w)。d(Re w) = 2B dB − dS、d(Im w) = 2dJ は曲線に沿った微分 -/
theorem symp_plane (hc : 0 < c) (hl : 0 < l) :
    (∀ z v w : Pt, Surf c l z → dh c l z v = 0 → dh c l z w = 0 →
      ‖wm c l z‖ * iB c l z * symp v w = c / 2 * (2 * dJ c l z v * (2 * iB c l z * dB c l z w - dS c z w)
        - 2 * dJ c l z w * (2 * iB c l z * dB c l z v - dS c z v))) ∧
    (∀ (γ : ℝ → Pt) (v : Pt), Vel γ v → (∀ᶠ t in 𝓝 (0 : ℝ), Surf c l (γ t)) → dh c l (γ 0) v = 0 ∧
      HasDerivAt (fun t => (wm c l (γ t)).re) (2 * iB c l (γ 0) * dB c l (γ 0) v - dS c (γ 0) v) 0 ∧
      HasDerivAt (fun t => (wm c l (γ t)).im) (2 * dJ c l (γ 0) v) 0) := by
  refine ⟨fun z v w h hv hw => ?_, fun γ v h hs => ?_⟩
  · obtain ⟨m1, -, m3⟩ := symp_alg hc h.b.ne' hv hw
    rw [wm_norm hc hl h]
    linear_combination m1 + iB c l z * m3
  · obtain ⟨b, s, j, t⟩ := inv_deriv hc h hs
    refine ⟨t, (((b.pow 2).sub_const (l ^ 2)).sub s).congr_deriv ?_, j.const_mul 2⟩
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]

/-- 定理（重）：平衡点 (0, ℓ, 0, 0) の外では、dh = 0 の接ベクトルの上で ω は 0 でない（(Re w, Im w) が独立） -/
theorem symp_nondeg (hc : 0 < c) (hl : 0 < l) {z : Pt} (h : Surf c l z) (h0 : z ≠ ⟨0, l, 0, 0⟩) :
    ∃ v w : Pt, dh c l z v = 0 ∧ dh c l z w = 0 ∧ 0 < symp v w ∧
      (2 * dJ c l z v) * (2 * iB c l z * dB c l z w - dS c z w) - (2 * dJ c l z w) * (2 * iB c l z * dB c l z v - dS c z v) ≠ 0 := by
  have c0 := hc.ne'
  have b0 := h.b.ne'
  have fin : ∀ v w : Pt, dh c l z v = 0 → dh c l z w = 0 → 0 < symp v w →
      (2 * dJ c l z v) * (2 * iB c l z * dB c l z w - dS c z w) - (2 * dJ c l z w) * (2 * iB c l z * dB c l z v - dS c z v) ≠ 0 := by
    intro v w hv hw hs e
    have k := (symp_plane hc hl).1 z v w h hv hw
    rw [e, mul_zero] at k
    have n : ‖wm c l z‖ ≠ 0 := norm_ne_zero_iff.2 fun g => h0 (((wm_form hc hl).2 h).1 g)
    have b := (iB_ge (l := l) hc h.b).1
    exact mul_ne_zero (mul_ne_zero n (by linarith)) hs.ne' k
  have pa : ∀ x : ℝ, 2 * c * x / (2 * c) = x := fun x => by field_simp
  by_cases k : z.a = 0 ∧ z.pb = 0
  · let D := (z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2
    let N := 2 * (z.pa / (2 * c)) * z.b
    have v1 : dh c l z ⟨N, 0, 0, 2 * c * D⟩ = 0 := by
      show N * ((z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2) + 0 * (-2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) - 2 * z.a * z.b)
        + 0 / (2 * c) * (2 * z.a * (z.pa / (2 * c)) - 2 * (z.pb / (2 * c)) * z.b) - 2 * c * D / (2 * c) * (2 * (z.pa / (2 * c)) * z.b) = 0
      rw [pa]
      ring
    have v2 : dh c l z ⟨0, -D, 2 * c * N, 0⟩ = 0 := by
      show 0 * ((z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2) + -D * (-2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) - 2 * z.a * z.b)
        + 2 * c * N / (2 * c) * (2 * z.a * (z.pa / (2 * c)) - 2 * (z.pb / (2 * c)) * z.b) - 0 / (2 * c) * (2 * (z.pa / (2 * c)) * z.b) = 0
      rw [k.1, k.2]
      ring
    have s : symp ⟨N, 0, 0, 2 * c * D⟩ ⟨0, -D, 2 * c * N, 0⟩ = 2 * c * (N ^ 2 + D ^ 2) := by
      show N * (2 * c * N) - 0 * 0 + (0 * 0 - 2 * c * D * -D) = _
      ring
    have p : 0 < N ^ 2 + D ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun e => h0 ?_
      have q1 := sq_nonneg N
      have q2 := sq_nonneg D
      have n0 : N = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have d0 : D = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have P0 : z.pa / (2 * c) = 0 := by
        rcases mul_eq_zero.1 n0 with g | g
        · linarith
        · exact absurd g b0
      have a0 : z.pa = 0 := (div_eq_zero_iff.1 P0).resolve_right (by positivity)
      have bl : z.b = l := by
        have d1 : (z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2 = 0 := d0
        rw [P0] at d1
        have f : (l - z.b) * (l + z.b) = 0 := by linarith
        have := h.b
        rcases mul_eq_zero.1 f with g | g <;> linarith
      have e : z = ⟨z.a, z.b, z.pa, z.pb⟩ := rfl
      exact e.trans (by rw [k.1, k.2, a0, bl])
    have sp : 0 < symp ⟨N, 0, 0, 2 * c * D⟩ ⟨0, -D, 2 * c * N, 0⟩ := by
      rw [s]
      positivity
    exact ⟨_, _, v1, v2, sp, fin _ _ v1 v2 sp⟩
  · have hn := hn_zero hc h
    have v1 : dh c l z ⟨z.a, 0, 0, z.pb⟩ = 0 := by
      show z.a * ((z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2) + 0 * (-2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) - 2 * z.a * z.b)
        + 0 / (2 * c) * (2 * z.a * (z.pa / (2 * c)) - 2 * (z.pb / (2 * c)) * z.b) - z.pb / (2 * c) * (2 * (z.pa / (2 * c)) * z.b) = 0
      linear_combination hn
    have v2 : dh c l z ⟨0, -(z.pb / (2 * c)), 2 * c * z.a, 2 * c * ((z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b)⟩ = 0 := by
      show 0 * ((z.pa / (2 * c)) ^ 2 - z.b ^ 2 + l ^ 2) + -(z.pb / (2 * c)) * (-2 * (z.pa / (2 * c)) * (z.pb / (2 * c)) - 2 * z.a * z.b)
        + 2 * c * z.a / (2 * c) * (2 * z.a * (z.pa / (2 * c)) - 2 * (z.pb / (2 * c)) * z.b)
        - 2 * c * ((z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b) / (2 * c) * (2 * (z.pa / (2 * c)) * z.b) = 0
      rw [pa, pa]
      have u : (z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b * z.b = z.a ^ 2 + (z.pb / (2 * c)) ^ 2 := div_mul_cancel₀ _ b0
      linear_combination (-(2 * (z.pa / (2 * c)))) * u
    have s : symp ⟨z.a, 0, 0, z.pb⟩ ⟨0, -(z.pb / (2 * c)), 2 * c * z.a, 2 * c * ((z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b)⟩
        = 2 * c * (z.a ^ 2 + (z.pb / (2 * c)) ^ 2) := by
      show z.a * (2 * c * z.a) - 0 * 0 + (0 * (2 * c * ((z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b)) - z.pb * -(z.pb / (2 * c))) = _
      field_simp
      ring
    have p : 0 < z.a ^ 2 + (z.pb / (2 * c)) ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun e => k ?_
      have q1 := sq_nonneg z.a
      have q2 := sq_nonneg (z.pb / (2 * c))
      have g : z.pb / (2 * c) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), (div_eq_zero_iff.1 g).resolve_right (by positivity)⟩
    have sp : 0 < symp ⟨z.a, 0, 0, z.pb⟩ ⟨0, -(z.pb / (2 * c)), 2 * c * z.a, 2 * c * ((z.a ^ 2 + (z.pb / (2 * c)) ^ 2) / z.b)⟩ := by
      rw [s]
      positivity
    exact ⟨_, _, v1, v2, sp, fin _ _ v1 v2 sp⟩

/-! ### 仮定をみたす例（c = ℓ = 1、K = K₀ の点 (1, 1, 0, 0)。K > K₀ の点があることは `vi6_orbits`） -/

theorem surf_base (a q : ℝ) : Surf 1 1 ⟨a, 1, 0, q⟩ := by
  refine ⟨one_pos, ?_⟩
  show Hfun a 1 0 q 1 1 = 0
  unfold Hfun
  simp

/-- (1, 1, 0, 0) と (0, 1, 0, 2)：K = K₀ の楕円の 1/4 周 -/
theorem same_orbit_iff_nonempty : hyp% same_orbit_iff :=
  ⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, ⟨0, 1, 0, 2⟩, surf_base 1 0, surf_base 0 2, trivial⟩

/-- 点 (0, 2, 0, 0)（K = 10 > 8 = K₀）で、b と p_b の方向の二つの曲線。ω = 1 -/
theorem symp_forms_nonempty : hyp% symp_forms := by
  have s : ∀ b q : ℝ, 0 < b → Surf 1 1 ⟨0, b, 0, q⟩ := fun b q hb => by
    refine ⟨hb, ?_⟩
    show Hfun 0 b 0 q 1 1 = 0
    unfold Hfun
    simp
  have o : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 2 + t :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine ⟨1, 1, one_pos, one_pos, fun t => ⟨0, 2 + t, 0, 0⟩, fun t => ⟨0, 2, 0, 0 + t⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩,
    ⟨hasDerivAt_const _ _, (hasDerivAt_id' _).const_add 2, hasDerivAt_const _ _, hasDerivAt_const _ _⟩,
    ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, (hasDerivAt_id' _).const_add 0⟩,
    o.mono fun t ht => s _ _ ht, Eventually.of_forall fun t => s 2 (0 + t) two_pos, ?_, trivial⟩
  show (⟨0, 2, 0, 0 + 0⟩ : Pt) = ⟨0, 2 + 0, 0, 0⟩
  rw [add_zero, add_zero]

theorem orbit_plane_nonempty : hyp% orbit_plane := ⟨1, 1, one_pos, one_pos, trivial⟩

theorem symp_nondeg_nonempty : hyp% symp_nondeg :=
  ⟨1, 1, one_pos, one_pos, ⟨1, 1, 0, 0⟩, surf_base 1 0, fun h => one_ne_zero (congrArg Pt.a h), trivial⟩

end CFT.NeckOrbit
