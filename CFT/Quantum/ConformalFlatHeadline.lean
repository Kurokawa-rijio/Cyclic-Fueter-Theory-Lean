/-
  XIII.4：見出しの組立て。共形平坦（計量 Ω²(−dη² + dΩ₃²)、一つの Ω）のままでは、帽子から首へ移れない。

  (1) 静的な（Ω も W も η によらない）磁気の解は首だけ（`static_is_neck`）。
  (2) 時間対称で W = r′ の切り口の極値球面では、r = ℓ で、r″ は 0 か −1/ℓ だけ（`extremal_values`）。
  (3) そのような切り口の族で r″ が連続に変わるなら、r″ は変わらない（`family_const`）。帽子の球面（r″ = −1/ℓ）と首の球面（r″ = 0）は
      どちらも仮定をみたす（`cap_extremal`、`neck_extremal`）ので、一つの族でつなぐことはできない。
  範囲：(2)(3) は極値球面だけ、W = r′ の切り口だけ。一般の W ではほかの r″ も許される。
-/
import CFT.Quantum.ExtremalSphereValues
import CFT.Quantum.ConstraintUniqueness
import CFT.Quantum.NeckUniqueOnStrip

set_option maxHeartbeats 1000000

namespace CFT.ConformalEinstein

open Real Set Filter Topology CFT.DAlembert CFT.TraceKey CFT.Superposition

/-- 時間対称で W = r′ の切り口 η = 0 の、χ₀ の極値球面で Einstein 方程式が成り立つこと（定義、`extremal_values` の仮定） -/
structure ExtSphere (l : ℝ) (Ω W : ℝ × ℝ → ℝ) (χ₀ θ : ℝ) : Prop where
  C2 : ContDiffOn ℝ 2 Ω strip
  C2W : ContDiffOn ℝ 2 W strip
  pos : 0 < χ₀
  lt : χ₀ < π
  th : sin θ ≠ 0
  Om : 0 < Ω (0, χ₀)
  tsym : ∀ χ, 0 < χ → χ < π → pE Ω (0, χ) = 0
  Wr : ∀ᶠ χ in 𝓝 χ₀, W (0, χ) = pC (areaR Ω) (0, χ) / Ω (0, χ)
  ext : pC (areaR Ω) (0, χ₀) = 0
  eq : EymAt l Ω W (0, χ₀) θ

/-- 固有の長さについての 2 階の微分 r″ = (1/Ω)d/dχ(r_χ/Ω)（定義、実際の微分） -/
noncomputable def rss (Ω : ℝ × ℝ → ℝ) (χ₀ : ℝ) : ℝ := deriv (fun χ => pC (areaR Ω) (0, χ) / Ω (0, χ)) χ₀ / Ω (0, χ₀)

/-- 定理（重）：極値球面では r = ℓ で、r″ は 0 か −1/ℓ -/
theorem ExtSphere.values {l : ℝ} (hl : 0 < l) {Ω W : ℝ × ℝ → ℝ} {χ₀ θ : ℝ} (h : ExtSphere l Ω W χ₀ θ) :
    areaR Ω (0, χ₀) = l ∧ (rss Ω χ₀ = 0 ∨ rss Ω χ₀ = -1 / l) := by
  obtain ⟨a, b, c⟩ := extremal_values hl h.C2 h.C2W h.pos h.lt h.th h.Om h.tsym h.Wr h.ext h.eq
  have e : rss Ω χ₀ = sin χ₀ * pEE Ω (0, χ₀) / Ω (0, χ₀) ^ 2 := by
    unfold rss
    rw [b.deriv]
    exact mul_div_cancel_left₀ _ h.Om.ne'
  rw [e]
  exact ⟨a, c⟩

/-- 定理（中）：連結な族で r″ が連続なら、r″ は変わらない -/
theorem family_const {l : ℝ} (hl : 0 < l) {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {Ω W : X → ℝ × ℝ → ℝ} {χ₀ θ : X → ℝ} (h : ∀ s ∈ S, ExtSphere l (Ω s) (W s) (χ₀ s) (θ s))
    (hc : ContinuousOn (fun s => rss (Ω s) (χ₀ s)) S) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    rss (Ω a) (χ₀ a) = rss (Ω b) (χ₀ b) :=
  no_transition hS hl hc (fun s hs => ((h s hs).values hl).2) ha hb

/-- 例（中）：首 Ω = ℓ/sin χ、W = 0 の球面 χ₀ = π/2 は仮定をみたし、r″ = 0 -/
theorem neck_extremal {l : ℝ} (hl : 0 < l) :
    ExtSphere l (CFT.NeckIsometry.neckO l) (fun _ => 0) (π / 2) (π / 2) ∧ rss (CFT.NeckIsometry.neckO l) (π / 2) = 0 := by
  have hpi := pi_pos
  have hC := CFT.NeckIsometry.neckO_C2 l
  have k : ∀ χ, 0 < χ → χ < π → pC (areaR (CFT.NeckIsometry.neckO l)) (0, χ) = 0 := fun χ a b => by
    have hs := (sin_pos_of_pos_of_lt_pi a b).ne'
    rw [(areaR_first_mixed _ hC 0 χ a b).2.1, (CFT.NeckIsometry.neckO_partials l 0 χ a b).2.1]
    show -(l * cos χ) / (sin χ * sin χ) * sin χ + l / sin χ * cos χ = 0
    field_simp
    ring
  have ev : ∀ᶠ χ in 𝓝 (π / 2), (0 : ℝ) = pC (areaR (CFT.NeckIsometry.neckO l)) (0, χ) / CFT.NeckIsometry.neckO l (0, χ) := by
    filter_upwards [Ioo_mem_nhds (show 0 < π / 2 by linarith) (show π / 2 < π by linarith)] with χ hχ
    rw [k χ hχ.1 hχ.2, zero_div]
  have p1 : 0 < π / 2 := by linarith
  have p2 : π / 2 < π := by linarith
  have e0 : CFT.NeckIsometry.neckO l (0, π / 2) = l := by
    show l / sin (π / 2) = l
    rw [sin_pi_div_two, div_one]
  have st : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  refine ⟨⟨hC, contDiffOn_const, p1, p2, st, by rw [e0]; exact hl, fun χ a b => (CFT.NeckIsometry.neckO_partials l 0 χ a b).1, ev,
    k _ p1 p2, ?_⟩, ?_⟩
  · exact (eymFull_iff_eymAt l _ _ hC 0 (π / 2) (π / 2) p1 p2 st (by rw [e0]; exact hl.ne')).1
      ((CFT.Residual.neck_solves hl.ne').1 (0, π / 2) (mem_strip p1 p2) (π / 2) st)
  · unfold rss
    rw [((hasDerivAt_const (π / 2) (0 : ℝ)).congr_of_eventuallyEq (ev.mono fun _ h => h.symm)).deriv, zero_div]

/-- 例（中）：帽子 Ω = ℓ cos η、W = cos χ の球面 χ₀ = π/2 は仮定をみたし、r″ = −1/ℓ -/
theorem cap_extremal {l : ℝ} (hl : 0 < l) :
    ExtSphere l (fun q => l * cos q.1) (fun q => cos q.2) (π / 2) (π / 2) ∧ rss (fun q => l * cos q.1) (π / 2) = -1 / l := by
  have hpi := pi_pos
  have hC : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => l * cos q.1) strip :=
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).contDiffOn
  have eS : (fun q : ℝ × ℝ => l * cos q.1) = supO l 0 := by
    funext q
    show l * cos q.1 = l * cos q.1 + 0 / sin q.2
    rw [zero_div, add_zero]
  have hP : ∀ χ, 0 < χ → χ < π → pE (fun q : ℝ × ℝ => l * cos q.1) (0, χ) = 0 ∧ pC (fun q : ℝ × ℝ => l * cos q.1) (0, χ) = 0 :=
    fun χ a b => by
      rw [eS]
      obtain ⟨h1, h2, -⟩ := supO_partials l 0 0 χ a b
      rw [h1, h2]
      simp
  have k : ∀ χ, 0 < χ → χ < π → pC (areaR fun q : ℝ × ℝ => l * cos q.1) (0, χ) = l * cos χ := fun χ a b => by
    rw [(areaR_first_mixed _ hC 0 χ a b).2.1, (hP χ a b).2]
    show 0 * sin χ + l * cos 0 * cos χ = l * cos χ
    rw [cos_zero]
    ring
  have p1 : 0 < π / 2 := by linarith
  have p2 : π / 2 < π := by linarith
  have e0 : ∀ χ : ℝ, (fun q : ℝ × ℝ => l * cos q.1) (0, χ) = l := fun χ => by
    show l * cos 0 = l
    rw [cos_zero, mul_one]
  have ev : ∀ᶠ χ in 𝓝 (π / 2), (fun q : ℝ × ℝ => cos q.2) (0, χ)
      = pC (areaR fun q : ℝ × ℝ => l * cos q.1) (0, χ) / (fun q : ℝ × ℝ => l * cos q.1) (0, χ) := by
    filter_upwards [Ioo_mem_nhds p1 p2] with χ hχ
    rw [k χ hχ.1 hχ.2]
    show cos χ = l * cos χ / (l * cos 0)
    rw [cos_zero, mul_one, mul_div_cancel_left₀ _ hl.ne']
  have st : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have hd : ((0, π / 2) : ℝ × ℝ) ∈ CFT.CapLinear.capDom := ⟨⟨by show -(π / 2) < 0; linarith, p1⟩, p1, p2⟩
  refine ⟨⟨hC, (Real.contDiff_cos.comp contDiff_snd).contDiffOn, p1, p2, st, lt_of_lt_of_eq hl (e0 _).symm, fun χ a b => (hP χ a b).1, ev, ?_, ?_⟩, ?_⟩
  · rw [k _ p1 p2, cos_pi_div_two, mul_zero]
  · exact (eymFull_iff_eymAt l _ _ hC 0 (π / 2) (π / 2) p1 p2 st ((e0 _).trans_ne hl.ne')).1
      ((CFT.Residual.cap_solves hl.ne').1.1 (0, π / 2) hd (π / 2) st)
  · unfold rss
    have h := (hasDerivAt_cos (π / 2)).congr_of_eventuallyEq (ev.mono fun _ h => h.symm)
    refine (congrArg (· / (l * cos 0)) h.deriv).trans ?_
    beta_reduce
    rw [cos_zero, mul_one, sin_pi_div_two]

/-- 見出し XIII.4（組立て定理・重）。(1) 静的な解は首だけ、(2) 極値球面では r = ℓ で r″ ∈ {0, −1/ℓ}、(3) 族で r″ が連続なら変わらない、
    (4) 帽子と首は仮定をみたし値が違うので、一つの Ω のまま、r″ が連続な族で帽子の球面を首の球面へ移すことはできない -/
theorem xiii4_headline {l : ℝ} (hl : 0 < l) :
    (∀ (a b : ℝ) (o w : ℝ → ℝ), 0 ≤ a → a < b → b ≤ π →
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ => o p.2) strip → ContDiffOn ℝ 2 (fun p : ℝ × ℝ => w p.2) strip →
      (∀ χ ∈ Ioo a b, o χ ≠ 0) →
      (∀ χ ∈ Ioo a b, ∃ θ, sin θ ≠ 0 ∧ EymAt l (fun p : ℝ × ℝ => o p.2) (fun p : ℝ × ℝ => w p.2) (0, χ) θ) →
      (∀ χ ∈ Ioo a b, pEE (fun p : ℝ × ℝ => w p.2) (0, χ) - pCC (fun p : ℝ × ℝ => w p.2) (0, χ)
        = w χ * (1 - w χ ^ 2) / sin χ ^ 2) →
      ∃ A : ℝ, A ^ 2 = l ^ 2 ∧ ∀ χ ∈ Ioo a b, w χ = 0 ∧ o χ = A / sin χ) ∧
    (∀ (Ω W : ℝ × ℝ → ℝ) (χ₀ θ : ℝ), ExtSphere l Ω W χ₀ θ → areaR Ω (0, χ₀) = l ∧ (rss Ω χ₀ = 0 ∨ rss Ω χ₀ = -1 / l)) ∧
    (ExtSphere l (fun q => l * cos q.1) (fun q => cos q.2) (π / 2) (π / 2) ∧ rss (fun q => l * cos q.1) (π / 2) = -1 / l ∧
      ExtSphere l (CFT.NeckIsometry.neckO l) (fun _ => 0) (π / 2) (π / 2) ∧ rss (CFT.NeckIsometry.neckO l) (π / 2) = 0) ∧
    ∀ (X : Type) [TopologicalSpace X] (S : Set X) (Ω W : X → ℝ × ℝ → ℝ) (χ₀ θ : X → ℝ), IsPreconnected S →
      (∀ s ∈ S, ExtSphere l (Ω s) (W s) (χ₀ s) (θ s)) → ContinuousOn (fun s => rss (Ω s) (χ₀ s)) S →
      (∀ a ∈ S, ∀ b ∈ S, rss (Ω a) (χ₀ a) = rss (Ω b) (χ₀ b)) ∧
      ¬ ∃ a ∈ S, ∃ b ∈ S, (Ω a = (fun q => l * cos q.1) ∧ χ₀ a = π / 2) ∧ (Ω b = CFT.NeckIsometry.neckO l ∧ χ₀ b = π / 2) := by
  refine ⟨fun a b o w h0 hab h1 hO hW hne hE hY => static_is_neck h0 hab h1 hO hW hne hE hY, fun Ω W χ₀ θ h => h.values hl,
    ⟨(cap_extremal hl).1, (cap_extremal hl).2, (neck_extremal hl).1, (neck_extremal hl).2⟩, fun X _ S Ω W χ₀ θ hS h hc => ?_⟩
  refine ⟨fun a ha b hb => family_const hl hS h hc ha hb, ?_⟩
  rintro ⟨a, ha, b, hb, ⟨a1, a2⟩, b1, b2⟩
  have k := family_const hl hS h hc ha hb
  rw [a1, a2, b1, b2, (cap_extremal hl).2, (neck_extremal hl).2] at k
  exact (div_neg_of_neg_of_pos (by norm_num) hl).ne k

end CFT.ConformalEinstein

