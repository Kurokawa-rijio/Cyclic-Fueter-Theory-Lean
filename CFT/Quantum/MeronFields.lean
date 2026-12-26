import CFT.Quantum.MeronAction
import CFT.Quantum.S3LaplaceCompleteness

/-!
# S³ の上の実際の関数での揺らぎ（V.7′ の部品）

* S³ の上のなめらかな複素関数の空間 `F` と、左不変な枠の微分 X_a = −(d/dt)f(p·(cos t − sin t e_a))（`S3Op.Xd`）は [X_a, X_b] = 2ε_abc X_c をみたす。
* N = F³（su(2) 値の関数）は `MeronAction.Fields` の性質をすべてもつ（P は Haar 測度の平均、部分積分は `mean_ibp`）。
* 水準 k の関数：z₁ = p₀ − ip₃、z₂ = p₁ + ip₂ として、z₁^m z₂^{k−m}（m = 0, …, k）は独立な最高の重さ k のベクトルで、
  それぞれ k + 1 次元の既約表現をつくる（`Level`）。k + 1 個あることが、右の重複 k + 1 にあたる。
-/

open Quaternion

attribute [local instance] CFT.S3Op.instMeasS3 CFT.S3Op.instBorelS3

namespace CFT.MeronFields

open CFT.S3Op CFT.S3Dirac CFT.MeronSpectrum CFT.Sl2Strings

/-- なめらかな関数の空間（定義） -/
noncomputable def F : Submodule ℂ (S3 → ℂ) where
  carrier := {f | Sm f}
  add_mem' h k := Sm.add h k
  zero_mem' := Sm.const 0
  smul_mem' c _ h := Sm.cmul c h

theorem sm (f : F) : Sm (f : S3 → ℂ) := f.2

/-- X_a = −Xd_a（定義） -/
noncomputable def XF (a : Fin 3) : Module.End ℂ F where
  toFun f := ⟨fun p => (-1 : ℂ) * Xd a f p, Sm.cmul _ ((sm f).xd a)⟩
  map_add' f g := Subtype.ext (funext fun p => by
    show (-1 : ℂ) * Xd a (fun p => (f : S3 → ℂ) p + (g : S3 → ℂ) p) p = -1 * Xd a f p + -1 * Xd a g p
    rw [Xd_add (sm f) (sm g)]; ring)
  map_smul' c f := Subtype.ext (funext fun p => by
    show (-1 : ℂ) * Xd a (fun p => c * (f : S3 → ℂ) p) p = c * (-1 * Xd a f p)
    rw [Xd_cmul c (sm f)]; ring)

theorem XF_apply (a : Fin 3) (f : F) (p : S3) : (XF a f : S3 → ℂ) p = -Xd a f p := by
  show (-1 : ℂ) * Xd a f p = _
  ring

/-- 補題（中）：[X_a, X_b] = 2Σε_abc X_c -/
theorem XF_comm (a b : Fin 3) (f : F) (p : S3) : (XF a (XF b f) : S3 → ℂ) p - (XF b (XF a f) : S3 → ℂ) p
    = ∑ c, ((2 * eps a b c : ℝ) : ℂ) * (XF c f : S3 → ℂ) p := by
  have h : ∀ a b, (XF a (XF b f) : S3 → ℂ) p = Xd a (Xd b f) p := fun a b => by
    rw [XF_apply]
    have : ((XF b f : F) : S3 → ℂ) = fun p => (-1 : ℂ) * Xd b f p := rfl
    rw [this, Xd_cmul _ ((sm f).xd b)]; ring
  rw [h, h, Xd_commutator (sm f)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [XF_apply, Complex.real_smul]
  push_cast; ring

theorem XF_su2 : Su2 (XF 0) (XF 1) (XF 2) := by
  have k : ∀ a b c : Fin 3, (∀ x : Fin 3 → ℂ, ∑ d, ((2 * eps a b d : ℝ) : ℂ) * x d = 2 * x c) → XF a * XF b - XF b * XF a = 2 * XF c := fun a b c h =>
    LinearMap.ext fun f => Subtype.ext (funext fun p => by
      have e := XF_comm a b f p
      rw [h (fun d => (XF d f : S3 → ℂ) p)] at e
      have t : (2 * XF c : Module.End ℂ F) f = (2 : ℂ) • XF c f := two_end (XF c f)
      rw [t]
      exact e)
  refine ⟨k 0 1 2 fun x => ?_, k 1 2 0 fun x => ?_, k 2 0 1 fun x => ?_⟩ <;> simp [Fin.sum_univ_three, eps]

/-- 積（定義） -/
noncomputable def mulF : F →ₗ[ℂ] F →ₗ[ℂ] F :=
  LinearMap.mk₂ ℂ (fun f g => (⟨fun p => (f : S3 → ℂ) p * (g : S3 → ℂ) p, (sm f).mul (sm g)⟩ : F))
    (fun f f' g => Subtype.ext (funext fun p => add_mul _ _ _)) (fun c f g => Subtype.ext (funext fun p => mul_assoc _ _ _))
    (fun f g g' => Subtype.ext (funext fun p => mul_add _ _ _)) (fun c f g => Subtype.ext (funext fun p => mul_left_comm _ _ _))

theorem mulF_apply (f g : F) (p : S3) : (mulF f g : S3 → ℂ) p = (f : S3 → ℂ) p * (g : S3 → ℂ) p := rfl

/-- 平均（定義） -/
noncomputable def meanF : F →ₗ[ℂ] ℂ where
  toFun f := mean f
  map_add' f g := mean_add (sm f).continuous (sm g).continuous
  map_smul' c f := mean_cmul c f

/-- 補題（中）：X_a は積の微分 -/
theorem XF_mul (a : Fin 3) (f g : F) : XF a (mulF f g) = mulF (XF a f) g + mulF f (XF a g) := Subtype.ext (funext fun p => by
  show (XF a (mulF f g) : S3 → ℂ) p = (XF a f : S3 → ℂ) p * (g : S3 → ℂ) p + (f : S3 → ℂ) p * (XF a g : S3 → ℂ) p
  rw [XF_apply, XF_apply, XF_apply]
  have := Xd_mul (sm f) (sm g) a p
  show -Xd a (fun p => (f : S3 → ℂ) p * (g : S3 → ℂ) p) p = _
  rw [this]; ring)

theorem XF_ibp (a : Fin 3) (f g : F) : meanF (mulF (XF a f) g) = -meanF (mulF f (XF a g)) := by
  have h : meanF (XF a (mulF f g)) = 0 := by
    show mean (fun p => (-1 : ℂ) * Xd a (mulF f g : S3 → ℂ) p) = 0
    rw [mean_cmul, mean_Xd (sm (mulF f g)), mul_zero]
  rw [XF_mul, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### su(2) 値の関数 -/

/-- su(2) 値の関数の空間（定義） -/
abbrev Nf := Fin 3 → F

/-- 括弧 [u, v] = 2 u × v（定義） -/
noncomputable def brN : Nf →ₗ[ℂ] Nf →ₗ[ℂ] Nf :=
  LinearMap.mk₂ ℂ (fun u v => ![(2 : ℂ) • (mulF (u 1) (v 2) - mulF (u 2) (v 1)), (2 : ℂ) • (mulF (u 2) (v 0) - mulF (u 0) (v 2)),
      (2 : ℂ) • (mulF (u 0) (v 1) - mulF (u 1) (v 0))])
    (fun u u' v => by funext i; fin_cases i <;> simp <;> module) (fun c u v => by funext i; fin_cases i <;> simp <;> module)
    (fun u v v' => by funext i; fin_cases i <;> simp <;> module) (fun c u v => by funext i; fin_cases i <;> simp <;> module)

theorem brN_apply (u v : Nf) : brN u v = ![(2 : ℂ) • (mulF (u 1) (v 2) - mulF (u 2) (v 1)), (2 : ℂ) • (mulF (u 2) (v 0) - mulF (u 0) (v 2)),
      (2 : ℂ) • (mulF (u 0) (v 1) - mulF (u 1) (v 0))] := rfl

/-- 内積の平均（定義） -/
noncomputable def PN : Nf →ₗ[ℂ] Nf →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => meanF (mulF (u 0) (v 0)) + meanF (mulF (u 1) (v 1)) + meanF (mulF (u 2) (v 2)))
    (fun u u' v => by simp; ring) (fun c u v => by simp; ring) (fun u v v' => by simp; ring) (fun c u v => by simp; ring)

theorem PN_apply (u v : Nf) : PN u v = meanF (mulF (u 0) (v 0)) + meanF (mulF (u 1) (v 1)) + meanF (mulF (u 2) (v 2)) := rfl

theorem mulF_comm (f g : F) : mulF f g = mulF g f := Subtype.ext (funext fun p => mul_comm _ _)
theorem mulF_assoc (f g k : F) : mulF (mulF f g) k = mulF f (mulF g k) := Subtype.ext (funext fun p => mul_assoc _ _ _)

/-- 定数関数 1（定義） -/
noncomputable def oneF : F := ⟨fun _ => 1, Sm.const 1⟩
theorem oneF_mul (f : F) : mulF oneF f = f := Subtype.ext (funext fun p => one_mul _)
theorem mul_oneF (f : F) : mulF f oneF = f := Subtype.ext (funext fun p => mul_one _)
theorem XF_one (a : Fin 3) : XF a oneF = 0 := Subtype.ext (funext fun p => by
  rw [XF_apply]; show -Xd a (fun _ => (1 : ℂ)) p = 0; rw [Xd_const, neg_zero])

/-- 定理（重・主）：S³ の上の su(2) 値のなめらかな関数は `Fields` の性質をすべてみたす -/
noncomputable def s3 : MeronAction.Fields Nf where
  X1 := (XF 0).compLeft (Fin 3)
  X2 := (XF 1).compLeft (Fin 3)
  X3 := (XF 2).compLeft (Fin 3)
  br := brN
  P := PN
  e1 := ![oneF, 0, 0]
  e2 := ![0, oneF, 0]
  e3 := ![0, 0, oneF]
  symm u v := by simp only [PN_apply, mulF_comm]
  skew u v := by
    rw [brN_apply, brN_apply]
    funext i; fin_cases i <;> simp [mulF_comm (v _) (u _)] <;> module
  inv u v w := by
    simp only [PN_apply, brN_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, map_smul,
      map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    have k : ∀ i j l, meanF (mulF (mulF (u i) (v j)) (w l)) = meanF (mulF (u i) (mulF (v j) (w l))) := fun i j l => by rw [mulF_assoc]
    simp only [k]
    ring
  ibp1 u v := by simp only [PN_apply, LinearMap.compLeft_apply, Function.comp_apply, XF_ibp]; ring
  ibp2 u v := by simp only [PN_apply, LinearMap.compLeft_apply, Function.comp_apply, XF_ibp]; ring
  ibp3 u v := by simp only [PN_apply, LinearMap.compLeft_apply, Function.comp_apply, XF_ibp]; ring
  br12 := by rw [brN_apply]; funext i; fin_cases i <;> simp [oneF_mul]
  br23 := by rw [brN_apply]; funext i; fin_cases i <;> simp [oneF_mul]
  br31 := by rw [brN_apply]; funext i; fin_cases i <;> simp [oneF_mul]
  const := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (funext i; fin_cases i <;> simp [LinearMap.compLeft_apply, XF_one])

/-! ### 水準 k の関数 -/

/-- 複素共役（定義） -/
noncomputable def cj (f : F) : F := ⟨fun p => Complex.conjCLE ((f : S3 → ℂ) p), (sm f).clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)⟩

theorem cj_apply (f : F) (p : S3) : (cj f : S3 → ℂ) p = (starRingEnd ℂ) ((f : S3 → ℂ) p) := rfl

theorem XF_cj (a : Fin 3) (f : F) : XF a (cj f) = cj (XF a f) := Subtype.ext (funext fun p => by
  rw [XF_apply, cj_apply, XF_apply, map_neg]
  exact congrArg Neg.neg (Xd_clm (sm f) (Complex.conjCLE : ℂ →L[ℝ] ℂ) a p))

/-- エルミート内積 ⟨f, g⟩ = mean(f̄ g)（定義） -/
noncomputable def ip (f g : F) : ℂ := meanF (mulF (cj f) g)

theorem ip_X (a : Fin 3) (f g : F) : ip (XF a f) g = -ip f (XF a g) := by
  unfold ip; rw [← XF_cj, XF_ibp]

/-- 補題（中）：⟨f, f⟩ は 0 以上の実数で、0 なら f = 0 -/
theorem ip_self (f : F) : ∃ r : ℝ, 0 ≤ r ∧ ip f f = r ∧ (r = 0 → f = 0) := by
  have hc : Continuous fun p => Complex.normSq ((f : S3 → ℂ) p) := Complex.continuous_normSq.comp (sm f).continuous
  have e : ip f f = mean (fun p => ((Complex.normSq ((f : S3 → ℂ) p) : ℝ) : ℂ)) := by
    show mean _ = mean _
    congr 1; funext p
    show (starRingEnd ℂ) ((f : S3 → ℂ) p) * (f : S3 → ℂ) p = _
    rw [mul_comm, Complex.mul_conj]
  have e2 : mean (fun p => ((Complex.normSq ((f : S3 → ℂ) p) : ℝ) : ℂ)) = ((∫ g, Complex.normSq ((f : S3 → ℂ) g⁻¹) ∂hm : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (μ := hm) (f := fun g : S3 => Complex.normSq ((f : S3 → ℂ) g⁻¹))
  refine ⟨_, MeasureTheory.integral_nonneg fun g => Complex.normSq_nonneg _, e.trans e2, fun h0 => ?_⟩
  refine Subtype.ext (funext fun p => ?_)
  exact Complex.normSq_eq_zero.mp (eq_zero_of_mean hc (fun p => Complex.normSq_nonneg _) (by rw [e2, h0]; rfl) p)

noncomputable abbrev hF : Module.End ℂ F := hh (XF 2)
noncomputable abbrev eF : Module.End ℂ F := ee (XF 0) (XF 1)
noncomputable abbrev fF : Module.End ℂ F := ff (XF 0) (XF 1)

theorem ip_f (u w : F) : ip (fF u) w = ip u (eF w) := by
  have h1 := ip_X 0 u w
  have h2 := ip_X 1 u w
  have a : ∀ u u' : F, ∀ w, ip (u + u') w = ip u w + ip u' w := fun u u' w => by
    have : cj (u + u') = cj u + cj u' := Subtype.ext (funext fun p => map_add (starRingEnd ℂ) _ _)
    unfold ip; rw [this, map_add, LinearMap.add_apply, map_add]
  have b : ∀ (c : ℂ) (u w : F), ip (c • u) w = (starRingEnd ℂ) c * ip u w := fun c u w => by
    have : cj (c • u) = (starRingEnd ℂ) c • cj u := Subtype.ext (funext fun p => map_mul (starRingEnd ℂ) _ _)
    unfold ip; rw [this, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  have c : ∀ u w w' : F, ip u (w - w') = ip u w - ip u w' := fun u w w' => by unfold ip; rw [map_sub, map_sub]
  have d : ∀ (c : ℂ) (u w : F), ip u (c • w) = c * ip u w := fun c u w => by unfold ip; rw [map_smul, map_smul, smul_eq_mul]
  simp only [fF, eF, ee, ff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, a, b, c, d, h1, h2, map_div₀, Complex.conj_I, map_one,
    Complex.conj_ofNat]
  ring

/-- 補題（重）：最高の重さ k のなめらかな関数では f^{k+1} = 0（内積の正値性から） -/
theorem f_top {q : F} {k : ℕ} (P : Prim hF eF q k) : (fF ^ (k + 1)) q = 0 := by
  have R := su2_rep XF_su2
  set w := (fF ^ (k + 1)) q with hw
  have hw1 : hF w = ((k : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)) • w := string_h R P (k + 1)
  have hw2 : eF w = 0 := by rw [hw, string_e R P k, sub_self, mul_zero, zero_smul]
  obtain ⟨r, hr, hr1, hr2⟩ := ip_self w
  obtain ⟨t, ht, ht1, -⟩ := ip_self (fF w)
  have k1 : ip (fF w) (fF w) = ((k : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)) * ip w w := by
    rw [ip_f, R.e_f, hw2, map_zero, zero_add, hw1]
    unfold ip; rw [map_smul, map_smul, smul_eq_mul]
  rw [ht1, hr1] at k1
  have k2 : t = ((k : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * r := by exact_mod_cast k1
  apply hr2
  push_cast at k2
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- z₁ = p₀ − ip₃、z₂ = p₁ + ip₂（定義）：z_u = ⟨u, p⟩ − i⟨u e₂, p⟩（u = 1, e₀） -/
noncomputable def zz (u : ℍ[ℝ]) : F := ⟨fun p => ln u p + (-Complex.I) * ln (u * e 2) p, (ln_sm u).add (Sm.cmul _ (ln_sm _))⟩

theorem Xd_zz (u : ℍ[ℝ]) (a : Fin 3) (p : S3) : Xd a (zz u : S3 → ℂ) p = ln (u * e a) p + (-Complex.I) * ln (u * e 2 * e a) p := by
  show Xd a (fun p => ln u p + (-Complex.I) * ln (u * e 2) p) p = _
  rw [Xd_add (ln_sm u) (Sm.cmul _ (ln_sm _)), Xd_cmul _ (ln_sm _), Xd_ln, Xd_ln]

theorem ln_neg' (u : ℍ[ℝ]) (p : S3) : ln (-u) p = -ln u p := by
  rw [ln_eq, ln_eq, map_neg, ContinuousLinearMap.neg_apply]; push_cast; ring

/-- 補題（中）：z_u は最高の重さ 1（hz = z、ez = 0） -/
theorem zz_weight (u : ℍ[ℝ]) : hF (zz u) = (1 : ℂ) • zz u ∧ eF (zz u) = 0 := by
  have e20 : e 2 * e 0 = e 1 := by ext <;> simp [e]
  have e21 : e 2 * e 1 = -e 0 := by ext <;> simp [e]
  constructor
  · refine Subtype.ext (funext fun p => ?_)
    show Complex.I * (XF 2 (zz u) : S3 → ℂ) p = 1 * (ln u p + (-Complex.I) * ln (u * e 2) p)
    rw [XF_apply, Xd_zz, show u * e 2 * e 2 = -u by rw [mul_assoc, e_sq, mul_neg, mul_one], ln_neg']
    linear_combination (-ln u p) * Complex.I_sq
  · refine Subtype.ext (funext fun p => ?_)
    show Complex.I / 2 * (XF 0 (zz u) : S3 → ℂ) p - 1 / 2 * (XF 1 (zz u) : S3 → ℂ) p = 0
    rw [XF_apply, XF_apply, Xd_zz, Xd_zz, show u * e 2 * e 0 = u * e 1 by rw [mul_assoc, e20],
      show u * e 2 * e 1 = -(u * e 0) by rw [mul_assoc, e21, mul_neg], ln_neg']
    linear_combination (1 / 2 * ln (u * e 1) p) * Complex.I_sq

theorem h_mul (f g : F) : hF (mulF f g) = mulF (hF f) g + mulF f (hF g) := by
  simp only [hF, hh, LinearMap.smul_apply, XF_mul, map_smul, smul_add]
theorem e_mul (f g : F) : eF (mulF f g) = mulF (eF f) g + mulF f (eF g) := by
  simp only [eF, ee, LinearMap.smul_apply, LinearMap.sub_apply, XF_mul, map_smul, map_sub, smul_add]
  abel

/-- 積のべき z₁^m z₂^n（定義） -/
noncomputable def pw (u : F) : ℕ → F → F
  | 0, g => g
  | n + 1, g => mulF u (pw u n g)

theorem pw_apply (u : F) (n : ℕ) (g : F) (p : S3) : (pw u n g : S3 → ℂ) p = (u : S3 → ℂ) p ^ n * (g : S3 → ℂ) p := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [pw, mulF_apply, ih, pow_succ]; ring

theorem pw_weight (u : ℍ[ℝ]) (n : ℕ) {g : F} {k : ℕ} (h : hF g = (k : ℂ) • g) (h0 : eF g = 0) :
    hF (pw (zz u) n g) = ((n + k : ℕ) : ℂ) • pw (zz u) n g ∧ eF (pw (zz u) n g) = 0 := by
  induction n with
  | zero => simpa [pw] using ⟨h, h0⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := zz_weight u
    constructor
    · rw [pw, h_mul, a, ih.1, map_smul, LinearMap.smul_apply, map_smul, ← add_smul]
      congr 1; push_cast; ring
    · rw [pw, e_mul, b, ih.2, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- 水準 k の最高の重さの関数 q_m = z₁^m z₂^{k−m}（定義） -/
noncomputable def qq (k m : ℕ) : F := pw (zz 1) m (pw (zz (e 0)) (k - m) oneF)

/-- 定理（中）：q_0, …, q_k は独立 -/
theorem qq_independent (k : ℕ) : LinearIndependent ℂ fun m : Fin (k + 1) => qq k m := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- 点 p = (t, 1, 0, 0)/√(1+t²)
  have pt : ∀ t : ℝ, ∑ m : Fin (k + 1), c m * (t : ℂ) ^ (m : ℕ) = 0 := fun t => by
    have hs : 0 < 1 + t ^ 2 := by positivity
    set s := (√(1 + t ^ 2))⁻¹ with hsd
    have hs0 : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hs).ne'
    have hs2 : s ^ 2 * (1 + t ^ 2) = 1 := by rw [hsd, inv_pow, Real.sq_sqrt hs.le]; exact inv_mul_cancel₀ hs.ne'
    let p : S3 := ⟨⟨t * s, s, 0, 0⟩, mem_sphere_zero_iff_norm.mpr (norm_eq_one_of (by simp; linear_combination hs2))⟩
    have z1 : (zz 1 : S3 → ℂ) p = ((t * s : ℝ) : ℂ) := by
      show ln 1 p + (-Complex.I) * ln (1 * e 2) p = _
      rw [ln_eq, ln_eq, inner_comp, inner_comp]; simp [e, p]
    have z2 : (zz (e 0) : S3 → ℂ) p = (s : ℂ) := by
      show ln (e 0) p + (-Complex.I) * ln (e 0 * e 2) p = _
      rw [ln_eq, ln_eq, inner_comp, inner_comp]; simp [e, p]
    have h := congrFun (congrArg Subtype.val hc) p
    have h' : ∑ m : Fin (k + 1), c m * (qq k m : S3 → ℂ) p = 0 := by
      simpa [Submodule.coe_sum, Finset.sum_apply] using h
    have h2 : ∀ m : Fin (k + 1), c m * (qq k m : S3 → ℂ) p = (s : ℂ) ^ k * (c m * (t : ℂ) ^ (m : ℕ)) := fun m => by
      have hm : (m : ℕ) + (k - m) = k := by omega
      have hk : (s : ℂ) ^ k = (s : ℂ) ^ (m : ℕ) * (s : ℂ) ^ (k - m) := by rw [← pow_add, hm]
      rw [qq, pw_apply, pw_apply, z1, z2, show (oneF : S3 → ℂ) p = 1 from rfl, mul_one, hk]
      push_cast; ring
    rw [Finset.sum_congr rfl fun m _ => h2 m, ← Finset.mul_sum] at h'
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (by exact_mod_cast hs0))
  let P : Polynomial ℂ := ∑ m : Fin (k + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective))
    rintro _ ⟨t, rfl⟩
    simpa [P, Polynomial.eval_finset_sum] using pt t
  intro m
  have h := congrArg (fun q => Polynomial.coeff q (m : ℕ)) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · simpa using h
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
  · simp

/-- 定理（中・主）：q_m は最高の重さ k のベクトル -/
theorem qq_prim {k m : ℕ} (hm : m ≤ k) : Prim hF eF (qq k m) k := by
  have h1 : hF oneF = ((0 : ℕ) : ℂ) • oneF := by simp [hF, hh, XF_one]
  have h2 : eF oneF = 0 := by simp [eF, ee, XF_one]
  obtain ⟨a, b⟩ := pw_weight (e 0) (k - m) h1 h2
  obtain ⟨a', b'⟩ := pw_weight 1 m a b
  refine ⟨(qq_independent k).ne_zero ⟨m, by omega⟩, ?_, b'⟩
  have : m + (k - m + 0) = k := by omega
  rw [this] at a'
  exact a'

end CFT.MeronFields
