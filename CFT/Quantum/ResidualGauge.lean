/-
  鍵 K3（XV.6）：共形平坦・球対称な計量の族に残る無限小の座標変換の分類と、見出しの組立て。

  座標 p = (η, χ, θ, φ)、0 < χ < π、0 < θ < π の上で ĝ = −dη² + dχ² + sin²χ(dθ² + sin²θ dφ²) とし、
  族 {Ω(η, χ)²ĝ : Ω > 0} を考える。ベクトル場 ξ（四つの成分は四つの座標の関数）が「残る座標変換」であるとは、
  族のどの計量についても、Lie 微分 L_ξ(Ω²ĝ) が族に接すること、つまり 2Ω·ω(η, χ)·ĝ の形になること（`IsResidual`）。
  * 残る座標変換 ⇔ ξ = aξ₀ + bξ₁ + cξ₂ + （球面の回転）（`residual_iff`）。
    θ, φ によらないこと、共形 Killing であること、回転が三つだけであることは、定義から導く。仮定には置かない。
  * Ω への作用は δΩ = ξ(Ω) + φΩ で、三つの共形 Killing ベクトルの作用だけ。回転は何も変えない（`residual_action`）。
  * ゲージ場への作用は δW = ξ(W) とゲージ変換の和。ゲージ変換は球面の回転だけから出る（`gauge_action`）。
  証明：Ω = 1 から共形 Killing 方程式、Ω = e^η, e^χ から成分 A, B が (η, χ) だけの関数。球面の成分は、θθ 成分から
    C_θ が定数 k で、可積分条件 C_φφ = −C + k sin θ cos θ を二つの θ で比べると k = 0。残りは振動子の解。
  仮定：ξ の成分は範囲の上で C² 級。極（χ = 0, π と θ = 0, π）での条件は仮定しない。
-/
import CFT.Quantum.ConstraintUniqueness
import CFT.Quantum.ConformalKillingBracket
import CFT.Quantum.NeckLinearModes

set_option maxHeartbeats 2000000

namespace CFT.Residual

open Real Set Filter Topology CFT.DAlembert CFT.ConformalEinstein CFT.ReducedAction CFT.NeckInvariant
  CFT.NeckIsometry CFT.CapLinear CFT.TraceKey

/-! ### 四つの座標の偏微分 -/

/-- 座標 (η, χ, θ, φ) の空間（定義） -/
abbrev E4 := Fin 4 → ℝ

/-- 座標方向の偏微分（定義） -/
noncomputable def dd (k : Fin 4) (f : E4 → ℝ) (p : E4) : ℝ := fderiv ℝ f p (Pi.single k 1)

/-- 座標の範囲 0 < χ < π、0 < θ < π（定義） -/
def dom : Set E4 := {p | p 1 ∈ Ioo 0 π ∧ p 2 ∈ Ioo 0 π}

theorem dom_open : IsOpen dom :=
  (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))

theorem dom_convex : Convex ℝ dom :=
  ((convex_Ioo 0 π).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)).inter
    ((convex_Ioo 0 π).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2))

theorem dd_congr {f g : E4 → ℝ} (h : ∀ q ∈ dom, f q = g q) {p : E4} (hp : p ∈ dom) (k : Fin 4) :
    dd k f p = dd k g p := by
  have e : f =ᶠ[𝓝 p] g := by filter_upwards [dom_open.mem_nhds hp] with q hq using h q hq
  unfold dd
  rw [e.fderiv_eq]

theorem dd_const (c : ℝ) (p : E4) (k : Fin 4) : dd k (fun _ => c) p = 0 := by
  unfold dd
  rw [fderiv_const]
  rfl

theorem dd_mul {f g : E4 → ℝ} {p : E4} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (k : Fin 4) :
    dd k (fun q => f q * g q) p = f p * dd k g p + g p * dd k f p := by
  unfold dd
  rw [fderiv_mul hf hg]
  rfl

theorem dd_add {f g : E4 → ℝ} {p : E4} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (k : Fin 4) :
    dd k (fun q => f q + g q) p = dd k f p + dd k g p := by
  unfold dd
  rw [fderiv_add hf hg]
  rfl

theorem dd_sub {f g : E4 → ℝ} {p : E4} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (k : Fin 4) :
    dd k (fun q => f q - g q) p = dd k f p - dd k g p := by
  unfold dd
  rw [fderiv_sub hf hg]
  rfl

/-- 補題（軽）：一つの座標だけの関数の偏微分 -/
theorem dd_coord {g : ℝ → ℝ} {d : ℝ} (j k : Fin 4) {p : E4} (hg : HasDerivAt g d (p j)) :
    DifferentiableAt ℝ (fun q : E4 => g (q j)) p ∧
      dd k (fun q : E4 => g (q j)) p = d * (Pi.single k (1 : ℝ) : E4) j := by
  have h1 : HasFDerivAt (fun y : E4 => y j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E4 => g (q j))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) p := hg.comp_hasFDerivAt p h1
  refine ⟨h2.differentiableAt, ?_⟩
  unfold dd
  rw [h2.fderiv]
  rfl

/-- (η, χ) の関数を四つの座標の関数とみる（定義） -/
def red (Ω : ℝ × ℝ → ℝ) (p : E4) : ℝ := Ω (p 0, p 1)

theorem red_diff {Ω : ℝ × ℝ → ℝ} {p : E4} (h : DifferentiableAt ℝ Ω (p 0, p 1)) (k : Fin 4) :
    DifferentiableAt ℝ (red Ω) p ∧
      dd k (red Ω) p = fderiv ℝ Ω (p 0, p 1) ((Pi.single k (1 : ℝ) : E4) 0, (Pi.single k (1 : ℝ) : E4) 1) := by
  have h1 : HasFDerivAt (fun y : E4 => ((y 0, y 1) : ℝ × ℝ))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)).hasFDerivAt
  have h2 : HasFDerivAt (red Ω) _ p := HasFDerivAt.comp p h.hasFDerivAt h1
  refine ⟨h2.differentiableAt, ?_⟩
  unfold dd
  rw [h2.fderiv]
  rfl

theorem red_partials {Ω : ℝ × ℝ → ℝ} {p : E4} (h : DifferentiableAt ℝ Ω (p 0, p 1)) :
    dd 0 (red Ω) p = pE Ω (p 0, p 1) ∧ dd 1 (red Ω) p = pC Ω (p 0, p 1) ∧ dd 2 (red Ω) p = 0 ∧
      dd 3 (red Ω) p = 0 := by
  have z : fderiv ℝ Ω (p 0, p 1) ((0 : ℝ), (0 : ℝ)) = 0 := map_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(red_diff h 0).2]; simp [pE]
  · rw [(red_diff h 1).2]; simp [pC]
  · rw [(red_diff h 2).2]; simpa using z
  · rw [(red_diff h 3).2]; simpa using z

/-! ### 範囲の上の C² 級の関数 -/

theorem diff_dom {f : E4 → ℝ} (hf : ContDiffOn ℝ 2 f dom) {p : E4} (hp : p ∈ dom) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (dom_open.mem_nhds hp)).differentiableAt (by norm_num)

theorem dd_C1 {f : E4 → ℝ} (hf : ContDiffOn ℝ 2 f dom) (k : Fin 4) : ContDiffOn ℝ 1 (dd k f) dom :=
  (hf.fderiv_of_isOpen dom_open (by norm_num)).clm_apply contDiffOn_const

theorem diff_dd {f : E4 → ℝ} (hf : ContDiffOn ℝ 2 f dom) (k : Fin 4) {p : E4} (hp : p ∈ dom) :
    DifferentiableAt ℝ (dd k f) p :=
  ((dd_C1 hf k).contDiffAt (dom_open.mem_nhds hp)).differentiableAt le_rfl

/-- 補題（中）：混合偏微分の対称性 -/
theorem dd_symm {f : E4 → ℝ} (hf : ContDiffOn ℝ 2 f dom) (j k : Fin 4) {p : E4} (hp : p ∈ dom) :
    dd j (dd k f) p = dd k (dd j f) p := by
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (hf.contDiffAt (dom_open.mem_nhds hp)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := (hC1.differentiableAt le_rfl).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [dom_open.mem_nhds hp] with y hy
    exact (diff_dom hf hy).hasFDerivAt
  have hs := second_derivative_symmetric_of_eventually hev hd (Pi.single j 1) (Pi.single k 1)
  have key : ∀ a b : E4, fderiv ℝ (fun q => fderiv ℝ f q a) p b = fderiv ℝ (fderiv ℝ f) p b a := by
    intro a b
    have h1 := hd.clm_apply (hasFDerivAt_const a p)
    rw [h1.fderiv]
    simp
  show fderiv ℝ (fun q => fderiv ℝ f q (Pi.single k 1)) p (Pi.single j 1)
    = fderiv ℝ (fun q => fderiv ℝ f q (Pi.single j 1)) p (Pi.single k 1)
  rw [key, key]
  exact hs

/-- 補題（中）：四つの偏微分がすべて 0 なら定数 -/
theorem const_dom {f : E4 → ℝ} (hd : ∀ p ∈ dom, DifferentiableAt ℝ f p) (h : ∀ p ∈ dom, ∀ k, dd k f p = 0)
    {p q : E4} (hp : p ∈ dom) (hq : q ∈ dom) : f p = f q := by
  refine dom_convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f)
    (fun x hx => (hd x hx).differentiableWithinAt) (fun x hx => ?_) hp hq
  rw [fderivWithin_of_isOpen dom_open hx]
  have e : ((fderiv ℝ f x : E4 →L[ℝ] ℝ) : E4 →ₗ[ℝ] ℝ) = 0 := by
    refine LinearMap.pi_ext fun i y => ?_
    have s : (Pi.single i y : E4) = y • (Pi.single i (1 : ℝ) : E4) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hi : fderiv ℝ f x (Pi.single i 1) = 0 := h x hx i
    show fderiv ℝ f x (Pi.single i y) = 0
    rw [s, map_smul, hi, smul_zero]
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun e v

/-! ### 計量と Lie 微分 -/

/-- 静的宇宙の計量 ĝ の対角成分 (−1, 1, sin²χ, sin²χ sin²θ)（定義） -/
noncomputable def gd (p : E4) : Fin 4 → ℝ :=
  ![-1, 1, sin (p 1) * sin (p 1), sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2))]

/-- 静的宇宙の計量 ĝ（定義） -/
noncomputable def gh (p : E4) (i j : Fin 4) : ℝ := if i = j then gd p i else 0

/-- 計量の Lie 微分（定義）：(L_ξ g)_ij = ξ^k ∂_k g_ij + g_kj ∂_i ξ^k + g_ik ∂_j ξ^k -/
noncomputable def lie4 (g : E4 → Fin 4 → Fin 4 → ℝ) (ξ : Fin 4 → E4 → ℝ) (p : E4) (i j : Fin 4) : ℝ :=
  (∑ k, ξ k p * dd k (fun q => g q i j) p)
    + ((∑ k, g p k j * dd i (ξ k) p) + ∑ k, g p i k * dd j (ξ k) p)

/-- 族の計量 Ω²ĝ（定義） -/
noncomputable def fam (Ω : ℝ × ℝ → ℝ) (p : E4) (i j : Fin 4) : ℝ := red Ω p * red Ω p * gh p i j

/-- 残る座標変換（定義）：族 {Ω²ĝ} のどの計量でも、Lie 微分が族に接する -/
def IsResidual (ξ : Fin 4 → E4 → ℝ) : Prop :=
  ∀ Ω : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Ω strip → (∀ q ∈ strip, 0 < Ω q) →
    ∃ ω : ℝ × ℝ → ℝ, ∀ p ∈ dom, ∀ i j, lie4 (fam Ω) ξ p i j = 2 * red Ω p * ω (p 0, p 1) * gh p i j

/-- ĝ の対角成分の偏微分（定義）：∂_k ĝ_ii -/
noncomputable def dgt (p : E4) (k i : Fin 4) : ℝ :=
  ![![0, 0, 0, 0],
    ![0, 0, 2 * (sin (p 1) * cos (p 1)), 2 * (sin (p 1) * cos (p 1)) * (sin (p 2) * sin (p 2))],
    ![0, 0, 0, sin (p 1) * sin (p 1) * (2 * (sin (p 2) * cos (p 2)))],
    ![0, 0, 0, 0]] k i

theorem sin_coord (j k : Fin 4) (p : E4) : DifferentiableAt ℝ (fun q : E4 => sin (q j) * sin (q j)) p ∧
    dd k (fun q : E4 => sin (q j) * sin (q j)) p
      = 2 * (sin (p j) * cos (p j)) * (Pi.single k (1 : ℝ) : E4) j := by
  have h : HasDerivAt (fun x : ℝ => sin x * sin x) (2 * (sin (p j) * cos (p j))) (p j) :=
    ((hasDerivAt_sin (p j)).mul (hasDerivAt_sin (p j))).congr_deriv (by ring)
  exact dd_coord (g := fun x => sin x * sin x) j k h

theorem gd_diff (i k : Fin 4) (p : E4) :
    DifferentiableAt ℝ (fun q => gd q i) p ∧ dd k (fun q => gd q i) p = dgt p k i := by
  fin_cases i
  · refine ⟨differentiableAt_const (-1 : ℝ), ?_⟩
    have h : dd k (fun _ : E4 => (-1 : ℝ)) p = 0 := dd_const _ p k
    refine h.trans ?_
    fin_cases k <;> rfl
  · refine ⟨differentiableAt_const (1 : ℝ), ?_⟩
    have h : dd k (fun _ : E4 => (1 : ℝ)) p = 0 := dd_const _ p k
    refine h.trans ?_
    fin_cases k <;> rfl
  · refine ⟨(sin_coord 1 k p).1, ((sin_coord 1 k p).2).trans ?_⟩
    fin_cases k
    · show _ = (0 : ℝ); simp
    · show _ = 2 * (sin (p 1) * cos (p 1)); simp
    · show _ = (0 : ℝ); simp
    · show _ = (0 : ℝ); simp
  · have h := dd_mul (sin_coord 1 k p).1 (sin_coord 2 k p).1 k
    refine ⟨(sin_coord 1 k p).1.mul (sin_coord 2 k p).1, h.trans ?_⟩
    rw [(sin_coord 1 k p).2, (sin_coord 2 k p).2]
    fin_cases k
    · show _ = (0 : ℝ); simp
    · show _ = 2 * (sin (p 1) * cos (p 1)) * (sin (p 2) * sin (p 2)); simp; ring
    · show _ = sin (p 1) * sin (p 1) * (2 * (sin (p 2) * cos (p 2))); simp
    · show _ = (0 : ℝ); simp

theorem gh_diag (p : E4) (i : Fin 4) : gh p i i = gd p i := if_pos rfl
theorem gh_off (p : E4) {i j : Fin 4} (h : i ≠ j) : gh p i j = 0 := if_neg h

theorem gh_diff (i j k : Fin 4) (p : E4) :
    DifferentiableAt ℝ (fun q => gh q i j) p ∧ dd k (fun q => gh q i j) p = if i = j then dgt p k i else 0 := by
  by_cases h : i = j
  · subst h
    have e : (fun q => gh q i i) = fun q => gd q i := funext fun q => gh_diag q i
    rw [e, if_pos rfl]
    exact gd_diff i k p
  · have e : (fun q => gh q i j) = fun _ => 0 := funext fun q => gh_off q h
    rw [e, if_neg h]
    exact ⟨differentiableAt_const 0, dd_const 0 p k⟩

theorem sum_left (ξ : Fin 4 → E4 → ℝ) (p : E4) (i j : Fin 4) :
    ∑ k, gh p k j * dd i (ξ k) p = gd p j * dd i (ξ j) p := by
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [gh_off p hk, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h), gh_diag]

theorem sum_right (ξ : Fin 4 → E4 → ℝ) (p : E4) (i j : Fin 4) :
    ∑ k, gh p i k * dd j (ξ k) p = gd p i * dd j (ξ i) p := by
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [gh_off p (Ne.symm hk), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), gh_diag]

/-- 計算（中）：ĝ の Lie 微分の対角成分 -/
theorem hat_diag (ξ : Fin 4 → E4 → ℝ) (p : E4) (i : Fin 4) : lie4 gh ξ p i i
    = (ξ 0 p * dgt p 0 i + ξ 1 p * dgt p 1 i + ξ 2 p * dgt p 2 i + ξ 3 p * dgt p 3 i)
      + 2 * (gd p i * dd i (ξ i) p) := by
  unfold lie4
  rw [sum_left, sum_right, Fin.sum_univ_four, (gh_diff i i 0 p).2, (gh_diff i i 1 p).2, (gh_diff i i 2 p).2,
    (gh_diff i i 3 p).2, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
  ring

/-- 計算（中）：ĝ の Lie 微分の非対角成分 -/
theorem hat_off (ξ : Fin 4 → E4 → ℝ) (p : E4) {i j : Fin 4} (h : i ≠ j) :
    lie4 gh ξ p i j = gd p j * dd i (ξ j) p + gd p i * dd j (ξ i) p := by
  unfold lie4
  rw [sum_left, sum_right, Fin.sum_univ_four, (gh_diff i j 0 p).2, (gh_diff i j 1 p).2, (gh_diff i j 2 p).2,
    (gh_diff i j 3 p).2, if_neg h, if_neg h, if_neg h, if_neg h]
  ring

/-- 計算（重）：族の計量の Lie 微分 L_ξ(Ω²ĝ) = 2Ω·ξ(Ω)·ĝ + Ω²·L_ξĝ -/
theorem lie_fam {Ω : ℝ × ℝ → ℝ} (ξ : Fin 4 → E4 → ℝ) {p : E4} (h : DifferentiableAt ℝ Ω (p 0, p 1)) (i j : Fin 4) :
    lie4 (fam Ω) ξ p i j = 2 * red Ω p * (ξ 0 p * pE Ω (p 0, p 1) + ξ 1 p * pC Ω (p 0, p 1)) * gh p i j
      + red Ω p * red Ω p * lie4 gh ξ p i j := by
  have dr := (red_diff h 0).1
  obtain ⟨r0, r1, r2, r3⟩ := red_partials h
  have D : ∀ k, dd k (fun q => fam Ω q i j) p
      = red Ω p * red Ω p * dd k (fun q => gh q i j) p + gh p i j * (2 * red Ω p * dd k (red Ω) p) := by
    intro k
    have a : dd k (fun q => red Ω q * red Ω q) p = 2 * red Ω p * dd k (red Ω) p := by
      rw [dd_mul dr dr]; ring
    have b : dd k (fun q => fam Ω q i j) p = _ := dd_mul (dr.mul dr) (gh_diff i j k p).1 k
    rw [b, a]
  have s1 : ∑ k, fam Ω p k j * dd i (ξ k) p = red Ω p * red Ω p * ∑ k, gh p k j * dd i (ξ k) p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold fam; ring
  have s2 : ∑ k, fam Ω p i k * dd j (ξ k) p = red Ω p * red Ω p * ∑ k, gh p i k * dd j (ξ k) p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold fam; ring
  have t : ∑ k, ξ k p * dd k (fun q => fam Ω q i j) p
      = 2 * red Ω p * (ξ 0 p * pE Ω (p 0, p 1) + ξ 1 p * pC Ω (p 0, p 1)) * gh p i j
        + red Ω p * red Ω p * ∑ k, ξ k p * dd k (fun q => gh q i j) p := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, D, D, D, D, r0, r1, r2, r3]
    ring
  unfold lie4
  rw [t, s1, s2]
  ring

/-! ### 分類 -/

/-- (η, χ) の平面を θ = π/2、φ = 0 に置く（定義） -/
noncomputable def emb (q : ℝ × ℝ) : E4 := ![q.1, q.2, π / 2, 0]

theorem emb_mem {q : ℝ × ℝ} (hq : q ∈ strip) : emb q ∈ dom := by
  have hpi := pi_pos
  refine ⟨⟨hq.1, hq.2⟩, ⟨?_, ?_⟩⟩
  · show 0 < π / 2
    linarith
  · show π / 2 < π
    linarith

theorem emb_smooth : ContDiff ℝ 2 emb := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd
  · exact contDiff_const
  · exact contDiff_const

/-- η = 0、χ = π/2 の点（定義） -/
noncomputable def pt (θ φ : ℝ) : E4 := ![0, π / 2, θ, φ]

theorem pt_mem {θ φ : ℝ} (h : θ ∈ Ioo 0 π) : pt θ φ ∈ dom := by
  have hpi := pi_pos
  refine ⟨⟨?_, ?_⟩, h⟩
  · show 0 < π / 2
    linarith
  · show π / 2 < π
    linarith

theorem pt_theta (θ φ : ℝ) : HasDerivAt (fun s => pt s φ) (Pi.single 2 1) θ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hasDerivAt_const θ (0 : ℝ)).congr_deriv (by simp)
  · exact (hasDerivAt_const θ (π / 2)).congr_deriv (by simp)
  · exact (hasDerivAt_id' θ).congr_deriv (by simp)
  · exact (hasDerivAt_const θ φ).congr_deriv (by simp)

theorem pt_phi (θ φ : ℝ) : HasDerivAt (fun s => pt θ s) (Pi.single 3 1) φ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hasDerivAt_const φ (0 : ℝ)).congr_deriv (by simp)
  · exact (hasDerivAt_const φ (π / 2)).congr_deriv (by simp)
  · exact (hasDerivAt_const φ θ).congr_deriv (by simp)
  · exact (hasDerivAt_id' φ).congr_deriv (by simp)

theorem along_theta {f : E4 → ℝ} {θ φ : ℝ} (h : DifferentiableAt ℝ f (pt θ φ)) :
    HasDerivAt (fun s => f (pt s φ)) (dd 2 f (pt θ φ)) θ :=
  HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => pt s φ) θ h.hasFDerivAt (pt_theta θ φ)

theorem along_phi {f : E4 → ℝ} {θ φ : ℝ} (h : DifferentiableAt ℝ f (pt θ φ)) :
    HasDerivAt (fun s => f (pt θ s)) (dd 3 f (pt θ φ)) φ :=
  HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => pt θ s) φ h.hasFDerivAt (pt_phi θ φ)

theorem cot_deriv {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt (fun y : ℝ => cos y * (sin y)⁻¹) (-((sin x)⁻¹ * (sin x)⁻¹)) x := by
  refine ((hasDerivAt_cos x).mul ((hasDerivAt_sin x).inv hx)).congr_deriv ?_
  have h := sin_sq_add_cos_sq x
  field_simp
  linear_combination (-(sin x ^ 2)) * h

/-- 種類：定理（重）。球面の方向の成分の分類。C, D が範囲の上で C² 級で、C_η = C_χ = D_η = D_χ = 0、
    C_θ が (η, χ) だけの関数、sin²θ·D_θ + C_φ = 0、sin θ·D_φ = sin θ·C_θ − cos θ·C をみたすなら、
    C_θ = 0 で、(C, D) は球面の三つの回転の線形結合 -/
theorem sphere_part {C D : E4 → ℝ} (hC : ContDiffOn ℝ 2 C dom) (hD : ContDiffOn ℝ 2 D dom)
    (C0 : ∀ p ∈ dom, dd 0 C p = 0) (C1 : ∀ p ∈ dom, dd 1 C p = 0) (D0 : ∀ p ∈ dom, dd 0 D p = 0)
    (D1 : ∀ p ∈ dom, dd 1 D p = 0) {κ : ℝ × ℝ → ℝ} (hκ : ∀ p ∈ dom, dd 2 C p = κ (p 0, p 1))
    (h23 : ∀ p ∈ dom, sin (p 2) * sin (p 2) * dd 2 D p + dd 3 C p = 0)
    (h33 : ∀ p ∈ dom, sin (p 2) * dd 3 D p = sin (p 2) * dd 2 C p - cos (p 2) * C p) :
    (∀ p ∈ dom, dd 2 C p = 0) ∧ ∃ α β γ : ℝ, ∀ p ∈ dom, C p = α * cos (p 3) + β * sin (p 3) ∧
      D p = γ + cos (p 2) * (sin (p 2))⁻¹ * (-(α * sin (p 3)) + β * cos (p 3)) := by
  have hpi := pi_pos
  have hsn : ∀ p ∈ dom, sin (p 2) ≠ 0 := fun p hp => (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have base : emb (0, π / 2) ∈ dom := emb_mem ⟨by show 0 < π / 2; linarith, by show π / 2 < π; linarith⟩
  -- C_θ は定数
  have zz : ∀ (f : E4 → ℝ), (∀ q ∈ dom, f q = 0) → ∀ p ∈ dom, ∀ k, dd k f p = 0 := fun f h p hp k =>
    (dd_congr (g := fun _ => 0) h hp k).trans (dd_const 0 p k)
  let κ1 : ℝ × ℝ → ℝ := fun q => dd 2 C (emb q)
  have hκ1 : ∀ p ∈ dom, dd 2 C p = red κ1 p := by
    intro p hp
    have hq : ((p 0, p 1) : ℝ × ℝ) ∈ strip := hp.1
    exact (hκ p hp).trans (hκ _ (emb_mem hq)).symm
  have dκ1 : ∀ p ∈ dom, DifferentiableAt ℝ κ1 (p 0, p 1) := by
    intro p hp
    have hq : ((p 0, p 1) : ℝ × ℝ) ∈ strip := hp.1
    exact DifferentiableAt.comp (g := dd 2 C) (f := emb) _ (diff_dd hC 2 (emb_mem hq))
      ((emb_smooth.differentiable (by norm_num)) _)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ p ∈ dom, dd 2 C p = k := by
    refine ⟨dd 2 C (emb (0, π / 2)), fun p hp => const_dom (fun q hq => diff_dd hC 2 hq) (fun q hq j => ?_) hp base⟩
    fin_cases j
    · exact (dd_symm hC 0 2 hq).trans (zz _ C0 q hq 2)
    · exact (dd_symm hC 1 2 hq).trans (zz _ C1 q hq 2)
    · exact (dd_congr hκ1 hq 2).trans (red_partials (dκ1 q hq)).2.2.1
    · exact (dd_congr hκ1 hq 3).trans (red_partials (dκ1 q hq)).2.2.2
  -- D の偏微分を C で書く
  have D3 : ∀ p ∈ dom, dd 3 D p = k - cos (p 2) * (sin (p 2))⁻¹ * C p := by
    intro p hp
    have hs := hsn p hp
    have h := h33 p hp
    rw [hk p hp] at h
    field_simp
    linear_combination h
  have D2 : ∀ p ∈ dom, dd 2 D p = -((sin (p 2))⁻¹ * (sin (p 2))⁻¹ * dd 3 C p) := by
    intro p hp
    have hs := hsn p hp
    have h := h23 p hp
    field_simp
    linear_combination h
  -- 可積分条件 C_φφ = −C + k sin θ cos θ
  have Cpp : ∀ p ∈ dom, dd 3 (dd 3 C) p = -C p + k * (sin (p 2) * cos (p 2)) := by
    intro p hp
    have hs := hsn p hp
    have dC := diff_dom hC hp
    obtain ⟨ct1, ct2⟩ := dd_coord 2 2 (cot_deriv hs)
    have a : dd 2 (dd 3 D) p = (sin (p 2))⁻¹ * (sin (p 2))⁻¹ * C p - cos (p 2) * (sin (p 2))⁻¹ * k := by
      rw [dd_congr D3 hp 2, dd_sub (differentiableAt_const k) (ct1.mul dC), dd_const, dd_mul ct1 dC, ct2, hk p hp,
        Pi.single_eq_same]
      ring
    have iv : HasDerivAt (fun y : ℝ => (sin y)⁻¹ * (sin y)⁻¹)
        (-(2 * (sin (p 2))⁻¹ * (cos (p 2) / sin (p 2) ^ 2))) (p 2) :=
      (((hasDerivAt_sin (p 2)).inv hs).mul ((hasDerivAt_sin (p 2)).inv hs)).congr_deriv (by ring)
    obtain ⟨iv1, iv2⟩ := dd_coord 2 3 iv
    have b : dd 3 (dd 2 D) p = -((sin (p 2))⁻¹ * (sin (p 2))⁻¹ * dd 3 (dd 3 C) p) := by
      have e : ∀ q ∈ dom, dd 2 D q = (fun _ => (0 : ℝ)) q - (sin (q 2))⁻¹ * (sin (q 2))⁻¹ * dd 3 C q := fun q hq => by
        rw [D2 q hq]; ring
      rw [dd_congr e hp 3, dd_sub (differentiableAt_const 0) (iv1.mul (diff_dd hC 3 hp)), dd_const,
        dd_mul iv1 (diff_dd hC 3 hp), iv2, Pi.single_eq_of_ne (by decide)]
      ring
    have h := (dd_symm hD 2 3 hp)
    rw [a, b] at h
    have hi : sin (p 2) * (sin (p 2))⁻¹ = 1 := mul_inv_cancel₀ hs
    generalize (sin (p 2))⁻¹ = i at h hi
    linear_combination (sin (p 2) * sin (p 2)) * h
      + (-(C p * (sin (p 2) * i + 1)) + cos (p 2) * sin (p 2) * k
          - dd 3 (dd 3 C) p * (sin (p 2) * i + 1)) * hi
  -- 二つの θ で比べると k = 0
  have hk0 : k = 0 := by
    have m1 : (π / 2) ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
    have m2 : (π / 4) ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
    have Cp2 : ∀ p ∈ dom, dd 2 (dd 3 C) p = 0 := fun p hp =>
      (dd_symm hC 2 3 hp).trans ((dd_congr (g := fun _ => k) hk hp 3).trans (dd_const k p 3))
    have eY : ∀ φ : ℝ, dd 3 C (pt (π / 2) φ) = dd 3 C (pt (π / 4) φ) := fun φ =>
      CFT.SliceInterval.const_on_Ioo 0 π (fun s => dd 3 C (pt s φ))
        (fun s hs => (along_theta (diff_dd hC 3 (pt_mem hs))).congr_deriv (Cp2 _ (pt_mem hs))) _ m1 _ m2
    have eZ : dd 3 (dd 3 C) (pt (π / 2) 0) = dd 3 (dd 3 C) (pt (π / 4) 0) := by
      have a := along_phi (diff_dd hC 3 (pt_mem (φ := 0) m1))
      have b := along_phi (diff_dd hC 3 (pt_mem (φ := 0) m2))
      have e : (fun s => dd 3 C (pt (π / 2) s)) = fun s => dd 3 C (pt (π / 4) s) := funext eY
      rw [e] at a
      exact a.unique b
    have eC : C (pt (π / 2) 0) - k * (π / 2) = C (pt (π / 4) 0) - k * (π / 4) :=
      CFT.SliceInterval.const_on_Ioo 0 π (fun s => C (pt s 0) - k * s)
        (fun s hs => ((along_theta (diff_dom hC (pt_mem hs))).sub ((hasDerivAt_id' s).const_mul k)).congr_deriv
          (by rw [hk _ (pt_mem hs)]; ring)) _ m1 _ m2
    rw [Cpp _ (pt_mem m1), Cpp _ (pt_mem m2)] at eZ
    have q1 : (pt (π / 2) 0) 2 = π / 2 := rfl
    have q2 : (pt (π / 4) 0) 2 = π / 4 := rfl
    rw [q1, q2, sin_pi_div_two, cos_pi_div_two, sin_pi_div_four, cos_pi_div_four] at eZ
    have h2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
    have e : k * (π / 4 + 1 / 2) = 0 := by
      linear_combination (-1 : ℝ) * eC - eZ - (k / 4) * h2
    exact (mul_eq_zero.mp e).resolve_right (by positivity)
  subst hk0
  refine ⟨hk, ?_⟩
  have Cpp' : ∀ p ∈ dom, dd 3 (dd 3 C) p = -C p := fun p hp => by rw [Cpp p hp]; ring
  have Cp : ∀ p ∈ dom, dd 0 (dd 3 C) p = 0 ∧ dd 1 (dd 3 C) p = 0 ∧ dd 2 (dd 3 C) p = 0 := fun p hp =>
    ⟨(dd_symm hC 0 3 hp).trans (zz _ C0 p hp 3), (dd_symm hC 1 3 hp).trans (zz _ C1 p hp 3),
      (dd_symm hC 2 3 hp).trans (zz _ hk p hp 3)⟩
  have cs : ∀ (p : E4) (j : Fin 4), DifferentiableAt ℝ (fun q : E4 => cos (q 3)) p ∧
      dd j (fun q : E4 => cos (q 3)) p = -sin (p 3) * (Pi.single j (1 : ℝ) : E4) 3 := fun p j =>
    dd_coord 3 j (hasDerivAt_cos (p 3))
  have sn : ∀ (p : E4) (j : Fin 4), DifferentiableAt ℝ (fun q : E4 => sin (q 3)) p ∧
      dd j (fun q : E4 => sin (q 3)) p = cos (p 3) * (Pi.single j (1 : ℝ) : E4) 3 := fun p j =>
    dd_coord 3 j (hasDerivAt_sin (p 3))
  -- 三つの定数
  let K1 : E4 → ℝ := fun q => C q * cos (q 3) - dd 3 C q * sin (q 3)
  let K2 : E4 → ℝ := fun q => C q * sin (q 3) + dd 3 C q * cos (q 3)
  let K3 : E4 → ℝ := fun q => D q - cos (q 2) * (sin (q 2))⁻¹ * dd 3 C q
  have k1 : ∀ p ∈ dom, K1 p = K1 (emb (0, π / 2)) := fun p hp => by
    refine const_dom (fun q hq => ((diff_dom hC hq).mul (cs q 0).1).sub ((diff_dd hC 3 hq).mul (sn q 0).1))
      (fun q hq j => ?_) hp base
    have a := diff_dom hC hq
    have b := diff_dd hC 3 hq
    have e : dd j K1 q = _ := dd_sub (a.mul (cs q j).1) (b.mul (sn q j).1) j
    rw [e, dd_mul a (cs q j).1, dd_mul b (sn q j).1, (cs q j).2, (sn q j).2]
    fin_cases j
    · show C q * (-sin (q 3) * (Pi.single 0 (1 : ℝ) : E4) 3) + cos (q 3) * dd 0 C q
        - (dd 3 C q * (cos (q 3) * (Pi.single 0 (1 : ℝ) : E4) 3) + sin (q 3) * dd 0 (dd 3 C) q) = 0
      rw [C0 q hq, (Cp q hq).1, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (-sin (q 3) * (Pi.single 1 (1 : ℝ) : E4) 3) + cos (q 3) * dd 1 C q
        - (dd 3 C q * (cos (q 3) * (Pi.single 1 (1 : ℝ) : E4) 3) + sin (q 3) * dd 1 (dd 3 C) q) = 0
      rw [C1 q hq, (Cp q hq).2.1, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (-sin (q 3) * (Pi.single 2 (1 : ℝ) : E4) 3) + cos (q 3) * dd 2 C q
        - (dd 3 C q * (cos (q 3) * (Pi.single 2 (1 : ℝ) : E4) 3) + sin (q 3) * dd 2 (dd 3 C) q) = 0
      rw [hk q hq, (Cp q hq).2.2, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (-sin (q 3) * (Pi.single 3 (1 : ℝ) : E4) 3) + cos (q 3) * dd 3 C q
        - (dd 3 C q * (cos (q 3) * (Pi.single 3 (1 : ℝ) : E4) 3) + sin (q 3) * dd 3 (dd 3 C) q) = 0
      rw [Cpp' q hq, Pi.single_eq_same]; ring
  have k2 : ∀ p ∈ dom, K2 p = K2 (emb (0, π / 2)) := fun p hp => by
    refine const_dom (fun q hq => ((diff_dom hC hq).mul (sn q 0).1).add ((diff_dd hC 3 hq).mul (cs q 0).1))
      (fun q hq j => ?_) hp base
    have a := diff_dom hC hq
    have b := diff_dd hC 3 hq
    have e : dd j K2 q = _ := dd_add (a.mul (sn q j).1) (b.mul (cs q j).1) j
    rw [e, dd_mul a (sn q j).1, dd_mul b (cs q j).1, (cs q j).2, (sn q j).2]
    fin_cases j
    · show C q * (cos (q 3) * (Pi.single 0 (1 : ℝ) : E4) 3) + sin (q 3) * dd 0 C q
        + (dd 3 C q * (-sin (q 3) * (Pi.single 0 (1 : ℝ) : E4) 3) + cos (q 3) * dd 0 (dd 3 C) q) = 0
      rw [C0 q hq, (Cp q hq).1, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (cos (q 3) * (Pi.single 1 (1 : ℝ) : E4) 3) + sin (q 3) * dd 1 C q
        + (dd 3 C q * (-sin (q 3) * (Pi.single 1 (1 : ℝ) : E4) 3) + cos (q 3) * dd 1 (dd 3 C) q) = 0
      rw [C1 q hq, (Cp q hq).2.1, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (cos (q 3) * (Pi.single 2 (1 : ℝ) : E4) 3) + sin (q 3) * dd 2 C q
        + (dd 3 C q * (-sin (q 3) * (Pi.single 2 (1 : ℝ) : E4) 3) + cos (q 3) * dd 2 (dd 3 C) q) = 0
      rw [hk q hq, (Cp q hq).2.2, Pi.single_eq_of_ne (by decide)]; ring
    · show C q * (cos (q 3) * (Pi.single 3 (1 : ℝ) : E4) 3) + sin (q 3) * dd 3 C q
        + (dd 3 C q * (-sin (q 3) * (Pi.single 3 (1 : ℝ) : E4) 3) + cos (q 3) * dd 3 (dd 3 C) q) = 0
      rw [Cpp' q hq, Pi.single_eq_same]; ring
  have k3 : ∀ p ∈ dom, K3 p = K3 (emb (0, π / 2)) := fun p hp => by
    refine const_dom (fun q hq => (diff_dom hD hq).sub ((dd_coord 2 0 (cot_deriv (hsn q hq))).1.mul (diff_dd hC 3 hq)))
      (fun q hq j => ?_) hp base
    obtain ⟨ct1, ct2⟩ := dd_coord 2 j (cot_deriv (hsn q hq))
    have b := diff_dd hC 3 hq
    have e : dd j K3 q = _ := dd_sub (diff_dom hD hq) (ct1.mul b) j
    rw [e, dd_mul ct1 b, ct2]
    fin_cases j
    · show dd 0 D q - (cos (q 2) * (sin (q 2))⁻¹ * dd 0 (dd 3 C) q
        + dd 3 C q * (-((sin (q 2))⁻¹ * (sin (q 2))⁻¹) * (Pi.single 0 (1 : ℝ) : E4) 2)) = 0
      rw [D0 q hq, (Cp q hq).1, Pi.single_eq_of_ne (by decide)]; ring
    · show dd 1 D q - (cos (q 2) * (sin (q 2))⁻¹ * dd 1 (dd 3 C) q
        + dd 3 C q * (-((sin (q 2))⁻¹ * (sin (q 2))⁻¹) * (Pi.single 1 (1 : ℝ) : E4) 2)) = 0
      rw [D1 q hq, (Cp q hq).2.1, Pi.single_eq_of_ne (by decide)]; ring
    · show dd 2 D q - (cos (q 2) * (sin (q 2))⁻¹ * dd 2 (dd 3 C) q
        + dd 3 C q * (-((sin (q 2))⁻¹ * (sin (q 2))⁻¹) * (Pi.single 2 (1 : ℝ) : E4) 2)) = 0
      rw [D2 q hq, (Cp q hq).2.2, Pi.single_eq_same]; ring
    · show dd 3 D q - (cos (q 2) * (sin (q 2))⁻¹ * dd 3 (dd 3 C) q
        + dd 3 C q * (-((sin (q 2))⁻¹ * (sin (q 2))⁻¹) * (Pi.single 3 (1 : ℝ) : E4) 2)) = 0
      rw [D3 q hq, Cpp' q hq, Pi.single_eq_of_ne (by decide)]; ring
  refine ⟨K1 (emb (0, π / 2)), K2 (emb (0, π / 2)), K3 (emb (0, π / 2)), fun p hp => ?_⟩
  rw [← k1 p hp, ← k2 p hp, ← k3 p hp]
  have hc := sin_sq_add_cos_sq (p 3)
  constructor
  · show C p = (C p * cos (p 3) - dd 3 C p * sin (p 3)) * cos (p 3)
      + (C p * sin (p 3) + dd 3 C p * cos (p 3)) * sin (p 3)
    linear_combination (-(C p)) * hc
  · show D p = (D p - cos (p 2) * (sin (p 2))⁻¹ * dd 3 C p) + cos (p 2) * (sin (p 2))⁻¹
      * (-((C p * cos (p 3) - dd 3 C p * sin (p 3)) * sin (p 3))
        + (C p * sin (p 3) + dd 3 C p * cos (p 3)) * cos (p 3))
    linear_combination (-(cos (p 2) * (sin (p 2))⁻¹ * dd 3 C p)) * hc

/-- 残る座標変換の標準形（定義）：aξ₀ + bξ₁ + cξ₂ と球面の回転 (α, β, γ) -/
def IsStandard (ξ : Fin 4 → E4 → ℝ) (a b c α β γ : ℝ) : Prop :=
  ∀ p ∈ dom, ξ 0 p = spanA a b c (p 0) (p 1) ∧ ξ 1 p = spanB b c (p 0) (p 1) ∧
    ξ 2 p = α * cos (p 3) + β * sin (p 3) ∧
    ξ 3 p = γ + cos (p 2) * (sin (p 2))⁻¹ * (-(α * sin (p 3)) + β * cos (p 3))

/-- 計算（重）：標準形のベクトル場では L_ξĝ = 2φĝ、φ = (b cos η − c sin η)cos χ -/
theorem standard_hat {ξ : Fin 4 → E4 → ℝ} {a b c α β γ : ℝ} (h : IsStandard ξ a b c α β γ) {p : E4} (hp : p ∈ dom)
    (i j : Fin 4) : lie4 gh ξ p i j
      = 2 * (b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1))) * gh p i j := by
  have hq : ((p 0, p 1) : ℝ × ℝ) ∈ strip := hp.1
  have hS : sin (p 1) ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have hs : sin (p 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have cA : ContDiff ℝ 2 (fun q : ℝ × ℝ => spanA a b c q.1 q.2) :=
    (contDiff_const.add (contDiff_const.mul ((contDiff_sin.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)))).add
      (contDiff_const.mul ((contDiff_cos.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)))
  have cB : ContDiff ℝ 2 (fun q : ℝ × ℝ => spanB b c q.1 q.2) :=
    (contDiff_const.mul ((contDiff_cos.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd))).add
      (contDiff_const.mul ((contDiff_sin.comp contDiff_fst).mul (contDiff_sin.comp contDiff_snd)).neg)
  obtain ⟨s1, s2, s3⟩ := span_imp_system cA.contDiffOn cB.contDiffOn
    a b c (fun η χ _ _ => ⟨rfl, rfl⟩) (p 0, p 1) hq
  have hdA := red_partials (p := p) ((cA.differentiable (by norm_num)) (p 0, p 1))
  have hdB := red_partials (p := p) ((cB.differentiable (by norm_num)) (p 0, p 1))
  have eA := fun k => dd_congr (f := ξ 0) (g := red fun q => spanA a b c q.1 q.2) (fun q hq => (h q hq).1) hp k
  have eB := fun k => dd_congr (f := ξ 1) (g := red fun q => spanB b c q.1 q.2) (fun q hq => (h q hq).2.1) hp k
  -- C と D の偏微分
  have cs : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : E4 => α * cos (q 3) + β * sin (q 3)) p ∧
      dd k (fun q : E4 => α * cos (q 3) + β * sin (q 3)) p
        = (-(α * sin (p 3)) + β * cos (p 3)) * (Pi.single k (1 : ℝ) : E4) 3 := fun k =>
    dd_coord (g := fun x => α * cos x + β * sin x) 3 k
      ((((hasDerivAt_cos (p 3)).const_mul α).add ((hasDerivAt_sin (p 3)).const_mul β)).congr_deriv (by ring))
  have cs' : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : E4 => -(α * sin (q 3)) + β * cos (q 3)) p ∧
      dd k (fun q : E4 => -(α * sin (q 3)) + β * cos (q 3)) p
        = (-(α * cos (p 3) + β * sin (p 3))) * (Pi.single k (1 : ℝ) : E4) 3 := fun k =>
    dd_coord (g := fun x => -(α * sin x) + β * cos x) 3 k
      ((((hasDerivAt_sin (p 3)).const_mul α).neg.add ((hasDerivAt_cos (p 3)).const_mul β)).congr_deriv (by ring))
  have eC : ∀ k, dd k (ξ 2) p = (-(α * sin (p 3)) + β * cos (p 3)) * (Pi.single k (1 : ℝ) : E4) 3 := fun k =>
    (dd_congr (fun q hq => (h q hq).2.2.1) hp k).trans (cs k).2
  have eD : ∀ k, dd k (ξ 3) p = cos (p 2) * (sin (p 2))⁻¹ * (-(α * cos (p 3) + β * sin (p 3)) * (Pi.single k (1 : ℝ) : E4) 3)
      + (-(α * sin (p 3)) + β * cos (p 3)) * (-((sin (p 2))⁻¹ * (sin (p 2))⁻¹) * (Pi.single k (1 : ℝ) : E4) 2) := by
    intro k
    obtain ⟨ct1, ct2⟩ := dd_coord 2 k (cot_deriv hs)
    rw [dd_congr (fun q hq => (h q hq).2.2.2) hp k, dd_add (differentiableAt_const γ) (ct1.mul (cs' k).1), dd_const,
      dd_mul ct1 (cs' k).1, ct2, (cs' k).2, zero_add]
  have hi : sin (p 2) * (sin (p 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hB : ξ 1 p = spanB b c (p 0) (p 1) := (h p hp).2.1
  have hC : ξ 2 p = α * cos (p 3) + β * sin (p 3) := (h p hp).2.2.1
  -- φ の値
  have hφ : spanB b c (p 0) (p 1) * cos (p 1)
      = (b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1))) * sin (p 1) := by unfold spanB; ring
  have p1 : pE (fun q : ℝ × ℝ => spanA a b c q.1 q.2) (p 0, p 1)
      = b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1)) :=
    mul_right_cancel₀ hS (s1.trans hφ)
  have p2 : pC (fun q : ℝ × ℝ => spanB b c q.1 q.2) (p 0, p 1)
      = b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1)) :=
    mul_right_cancel₀ hS (s2.trans hφ)
  generalize hF : b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1)) = F at *
  -- 非対角の六つ
  have o01 : gd p 1 * dd 0 (ξ 1) p + gd p 0 * dd 1 (ξ 0) p = 0 := by
    rw [eB 0, eA 1, hdB.1, hdA.2.1]
    show 1 * _ + -1 * _ = (0 : ℝ)
    linear_combination -s3
  have o02 : gd p 2 * dd 0 (ξ 2) p + gd p 0 * dd 2 (ξ 0) p = 0 := by
    rw [eC 0, eA 2, hdA.2.2.1, Pi.single_eq_of_ne (by decide)]; ring
  have o03 : gd p 3 * dd 0 (ξ 3) p + gd p 0 * dd 3 (ξ 0) p = 0 := by
    rw [eD 0, eA 3, hdA.2.2.2, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]; ring
  have o12 : gd p 2 * dd 1 (ξ 2) p + gd p 1 * dd 2 (ξ 1) p = 0 := by
    rw [eC 1, eB 2, hdB.2.2.1, Pi.single_eq_of_ne (by decide)]; ring
  have o13 : gd p 3 * dd 1 (ξ 3) p + gd p 1 * dd 3 (ξ 1) p = 0 := by
    rw [eD 1, eB 3, hdB.2.2.2, Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]; ring
  have o23 : gd p 3 * dd 2 (ξ 3) p + gd p 2 * dd 3 (ξ 2) p = 0 := by
    rw [eD 2, eC 3, Pi.single_eq_of_ne (by decide), Pi.single_eq_same, Pi.single_eq_same]
    show sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2)) * _ + sin (p 1) * sin (p 1) * _ = (0 : ℝ)
    linear_combination (-(sin (p 1) * sin (p 1) * (-(α * sin (p 3)) + β * cos (p 3)) * (sin (p 2) * (sin (p 2))⁻¹ + 1))) * hi
  by_cases hij : i = j
  · subst hij
    rw [hat_diag, gh_diag]
    fin_cases i
    · show (ξ 0 p * 0 + ξ 1 p * 0 + ξ 2 p * 0 + ξ 3 p * 0) + 2 * (-1 * dd 0 (ξ 0) p) = 2 * F * -1
      rw [eA 0, hdA.1, p1]; ring
    · show (ξ 0 p * 0 + ξ 1 p * 0 + ξ 2 p * 0 + ξ 3 p * 0) + 2 * (1 * dd 1 (ξ 1) p) = 2 * F * 1
      rw [eB 1, hdB.2.1, p2]; ring
    · show (ξ 0 p * 0 + ξ 1 p * (2 * (sin (p 1) * cos (p 1))) + ξ 2 p * 0 + ξ 3 p * 0)
        + 2 * (sin (p 1) * sin (p 1) * dd 2 (ξ 2) p) = 2 * F * (sin (p 1) * sin (p 1))
      rw [eC 2, hB, Pi.single_eq_of_ne (by decide)]
      linear_combination (2 * sin (p 1)) * hφ
    · show (ξ 0 p * 0 + ξ 1 p * (2 * (sin (p 1) * cos (p 1)) * (sin (p 2) * sin (p 2)))
          + ξ 2 p * (sin (p 1) * sin (p 1) * (2 * (sin (p 2) * cos (p 2)))) + ξ 3 p * 0)
        + 2 * (sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2)) * dd 3 (ξ 3) p)
        = 2 * F * (sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2)))
      rw [eD 3, hB, hC, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]
      linear_combination (2 * sin (p 1) * (sin (p 2) * sin (p 2))) * hφ
        - (2 * (sin (p 1) * sin (p 1)) * sin (p 2) * cos (p 2) * (α * cos (p 3) + β * sin (p 3))) * hi
  · rw [hat_off ξ p hij, gh_off p hij, mul_zero]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact o01
      | exact o02
      | exact o03
      | exact o12
      | exact o13
      | exact o23
      | exact (add_comm _ _).trans o01
      | exact (add_comm _ _).trans o02
      | exact (add_comm _ _).trans o03
      | exact (add_comm _ _).trans o12
      | exact (add_comm _ _).trans o13
      | exact (add_comm _ _).trans o23

/-- 種類：定理（重）。標準形の座標変換の、族への作用：L_ξ(Ω²ĝ) = 2Ω·δΩ·ĝ、
    δΩ = A·Ω_η + B·Ω_χ + φΩ（三つの共形 Killing ベクトルの作用）。回転 (α, β, γ) は現れない -/
theorem residual_action {ξ : Fin 4 → E4 → ℝ} {a b c α β γ : ℝ} (h : IsStandard ξ a b c α β γ) {Ω : ℝ × ℝ → ℝ}
    {p : E4} (hp : p ∈ dom) (hΩ : DifferentiableAt ℝ Ω (p 0, p 1)) (i j : Fin 4) :
    lie4 (fam Ω) ξ p i j = 2 * red Ω p * deltaOmega (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1))
      (b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1))) (pE Ω (p 0, p 1)) (pC Ω (p 0, p 1))
      (Ω (p 0, p 1)) * gh p i j := by
  rw [lie_fam ξ hΩ i j, standard_hat h hp i j, (h p hp).1, (h p hp).2.1]
  unfold deltaOmega red
  ring

/-- 種類：定理（重）。残る座標変換の分類。仮定：成分は範囲の上で C² 級 -/
theorem residual_iff {ξ : Fin 4 → E4 → ℝ} (hξ : ∀ k, ContDiffOn ℝ 2 (ξ k) dom) :
    IsResidual ξ ↔ ∃ a b c α β γ : ℝ, IsStandard ξ a b c α β γ := by
  constructor
  · intro H
    -- Ω = 1：共形 Killing 方程式
    obtain ⟨w, hw⟩ := H (fun _ => 1) contDiffOn_const (fun _ _ => one_pos)
    have hat : ∀ p ∈ dom, ∀ i j, lie4 gh ξ p i j = 2 * w (p 0, p 1) * gh p i j := by
      intro p hp i j
      have h := hw p hp i j
      rw [lie_fam ξ (differentiableAt_const (1 : ℝ)) i j, pE_const, pC_const] at h
      have e : red (fun _ => (1 : ℝ)) p = 1 := rfl
      rw [e] at h
      linear_combination h
    -- Ω = e^η, e^χ：A と B は (η, χ) だけの関数
    have ex1 : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun r : ℝ × ℝ => exp r.1) q ∧
        pE (fun r : ℝ × ℝ => exp r.1) q = exp q.1 ∧ pC (fun r : ℝ × ℝ => exp r.1) q = 0 := by
      intro q
      have h : HasFDerivAt (fun r : ℝ × ℝ => exp r.1) (exp q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        (hasDerivAt_exp q.1).comp_hasFDerivAt q hasFDerivAt_fst
      refine ⟨h.differentiableAt, ?_, ?_⟩
      · unfold pE; rw [h.fderiv]; simp
      · unfold pC; rw [h.fderiv]; simp
    have ex2 : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun r : ℝ × ℝ => exp r.2) q ∧
        pE (fun r : ℝ × ℝ => exp r.2) q = 0 ∧ pC (fun r : ℝ × ℝ => exp r.2) q = exp q.2 := by
      intro q
      have h : HasFDerivAt (fun r : ℝ × ℝ => exp r.2) (exp q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (hasDerivAt_exp q.2).comp_hasFDerivAt q hasFDerivAt_snd
      refine ⟨h.differentiableAt, ?_, ?_⟩
      · unfold pE; rw [h.fderiv]; simp
      · unfold pC; rw [h.fderiv]; simp
    obtain ⟨u, hu⟩ := H (fun r => exp r.1) (contDiff_exp.comp contDiff_fst).contDiffOn (fun _ _ => exp_pos _)
    obtain ⟨v, hv⟩ := H (fun r => exp r.2) (contDiff_exp.comp contDiff_snd).contDiffOn (fun _ _ => exp_pos _)
    have fA : ∀ p ∈ dom, ξ 0 p = u (p 0, p 1) * exp (-(p 0)) - w (p 0, p 1) := by
      intro p hp
      have h := hu p hp 1 1
      rw [lie_fam ξ (ex1 _).1 1 1, hat p hp 1 1, (ex1 _).2.1, (ex1 _).2.2, gh_diag] at h
      have e : red (fun r : ℝ × ℝ => exp r.1) p = exp (p 0) := rfl
      have g : gd p 1 = 1 := rfl
      rw [e, g] at h
      have hx : exp (p 0) * exp (-(p 0)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h0 := exp_pos (p 0)
      have h2 : 2 * exp (p 0) * (ξ 0 p * exp (p 0) + w (p 0, p 1) * exp (p 0) - u (p 0, p 1)) = 0 := by
        linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
      linear_combination exp (-(p 0)) * h3 - (ξ 0 p + w (p 0, p 1)) * hx
    have fB : ∀ p ∈ dom, ξ 1 p = v (p 0, p 1) * exp (-(p 1)) - w (p 0, p 1) := by
      intro p hp
      have h := hv p hp 1 1
      rw [lie_fam ξ (ex2 _).1 1 1, hat p hp 1 1, (ex2 _).2.1, (ex2 _).2.2, gh_diag] at h
      have e : red (fun r : ℝ × ℝ => exp r.2) p = exp (p 1) := rfl
      have g : gd p 1 = 1 := rfl
      rw [e, g] at h
      have hx : exp (p 1) * exp (-(p 1)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h0 := exp_pos (p 1)
      have h2 : 2 * exp (p 1) * (ξ 1 p * exp (p 1) + w (p 0, p 1) * exp (p 1) - v (p 0, p 1)) = 0 := by
        linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
      linear_combination exp (-(p 1)) * h3 - (ξ 1 p + w (p 0, p 1)) * hx
    let A : ℝ × ℝ → ℝ := fun q => ξ 0 (emb q)
    let B : ℝ × ℝ → ℝ := fun q => ξ 1 (emb q)
    have hA : ContDiffOn ℝ 2 A strip := (hξ 0).comp emb_smooth.contDiffOn fun q hq => emb_mem hq
    have hB : ContDiffOn ℝ 2 B strip := (hξ 1).comp emb_smooth.contDiffOn fun q hq => emb_mem hq
    have rA : ∀ p ∈ dom, ξ 0 p = red A p := fun p hp => by
      have hq : ((p 0, p 1) : ℝ × ℝ) ∈ strip := hp.1
      exact (fA p hp).trans (fA _ (emb_mem hq)).symm
    have rB : ∀ p ∈ dom, ξ 1 p = red B p := fun p hp => by
      have hq : ((p 0, p 1) : ℝ × ℝ) ∈ strip := hp.1
      exact (fB p hp).trans (fB _ (emb_mem hq)).symm
    have pA : ∀ p ∈ dom, dd 0 (ξ 0) p = pE A (p 0, p 1) ∧ dd 1 (ξ 0) p = pC A (p 0, p 1) ∧ dd 2 (ξ 0) p = 0 ∧
        dd 3 (ξ 0) p = 0 := fun p hp => by
      have r := red_partials (p := p) (diff_of_C2 isOpen_strip' hA hp.1)
      rw [dd_congr rA hp, dd_congr rA hp, dd_congr rA hp, dd_congr rA hp]
      exact r
    have pB : ∀ p ∈ dom, dd 0 (ξ 1) p = pE B (p 0, p 1) ∧ dd 1 (ξ 1) p = pC B (p 0, p 1) ∧ dd 2 (ξ 1) p = 0 ∧
        dd 3 (ξ 1) p = 0 := fun p hp => by
      have r := red_partials (p := p) (diff_of_C2 isOpen_strip' hB hp.1)
      rw [dd_congr rB hp, dd_congr rB hp, dd_congr rB hp, dd_congr rB hp]
      exact r
    have hS : ∀ p ∈ dom, sin (p 1) ≠ 0 := fun p hp => (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
    have hs : ∀ p ∈ dom, sin (p 2) ≠ 0 := fun p hp => (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
    have off : ∀ p ∈ dom, ∀ i j, i ≠ j → gd p j * dd i (ξ j) p + gd p i * dd j (ξ i) p = 0 := fun p hp i j hij => by
      rw [← hat_off ξ p hij, hat p hp i j, gh_off p hij, mul_zero]
    have dia : ∀ p ∈ dom, ∀ i, (ξ 0 p * dgt p 0 i + ξ 1 p * dgt p 1 i + ξ 2 p * dgt p 2 i + ξ 3 p * dgt p 3 i)
        + 2 * (gd p i * dd i (ξ i) p) = 2 * w (p 0, p 1) * gd p i := fun p hp i => by
      rw [← hat_diag, hat p hp i i, gh_diag]
    -- 成分ごとの式
    have e00 : ∀ p ∈ dom, pE A (p 0, p 1) = w (p 0, p 1) := fun p hp => by
      have h : (ξ 0 p * 0 + ξ 1 p * 0 + ξ 2 p * 0 + ξ 3 p * 0) + 2 * (-1 * dd 0 (ξ 0) p)
        = 2 * w (p 0, p 1) * -1 := dia p hp 0
      rw [(pA p hp).1] at h
      linear_combination (-1 / 2 : ℝ) * h
    have e11 : ∀ p ∈ dom, pC B (p 0, p 1) = w (p 0, p 1) := fun p hp => by
      have h : (ξ 0 p * 0 + ξ 1 p * 0 + ξ 2 p * 0 + ξ 3 p * 0) + 2 * (1 * dd 1 (ξ 1) p)
        = 2 * w (p 0, p 1) * 1 := dia p hp 1
      rw [(pB p hp).2.1] at h
      linear_combination (1 / 2 : ℝ) * h
    have e01 : ∀ p ∈ dom, pC A (p 0, p 1) = pE B (p 0, p 1) := fun p hp => by
      have h : 1 * dd 0 (ξ 1) p + -1 * dd 1 (ξ 0) p = 0 := off p hp 0 1 (by decide)
      rw [(pA p hp).2.1, (pB p hp).1] at h
      linear_combination -h
    have g2 : ∀ p : E4, gd p 2 = sin (p 1) * sin (p 1) := fun p => rfl
    have g3 : ∀ p : E4, gd p 3 = sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2)) := fun p => rfl
    have n2 : ∀ p ∈ dom, gd p 2 ≠ 0 := fun p hp => by rw [g2]; exact mul_ne_zero (hS p hp) (hS p hp)
    have n3 : ∀ p ∈ dom, gd p 3 ≠ 0 := fun p hp => by
      rw [g3]; exact mul_ne_zero (mul_ne_zero (hS p hp) (hS p hp)) (mul_ne_zero (hs p hp) (hs p hp))
    have c0 : ∀ p ∈ dom, dd 0 (ξ 2) p = 0 := fun p hp => by
      have h := off p hp 0 2 (by decide)
      rw [(pA p hp).2.2.1, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (n2 p hp)
    have c1 : ∀ p ∈ dom, dd 1 (ξ 2) p = 0 := fun p hp => by
      have h := off p hp 1 2 (by decide)
      rw [(pB p hp).2.2.1, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (n2 p hp)
    have d0 : ∀ p ∈ dom, dd 0 (ξ 3) p = 0 := fun p hp => by
      have h := off p hp 0 3 (by decide)
      rw [(pA p hp).2.2.2, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (n3 p hp)
    have d1 : ∀ p ∈ dom, dd 1 (ξ 3) p = 0 := fun p hp => by
      have h := off p hp 1 3 (by decide)
      rw [(pB p hp).2.2.2, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (n3 p hp)
    have e22 : ∀ p ∈ dom, sin (p 1) * dd 2 (ξ 2) p = sin (p 1) * w (p 0, p 1) - cos (p 1) * ξ 1 p := fun p hp => by
      have h : (ξ 0 p * 0 + ξ 1 p * (2 * (sin (p 1) * cos (p 1))) + ξ 2 p * 0 + ξ 3 p * 0)
        + 2 * (sin (p 1) * sin (p 1) * dd 2 (ξ 2) p) = 2 * w (p 0, p 1) * (sin (p 1) * sin (p 1)) := dia p hp 2
      refine mul_left_cancel₀ (hS p hp) ?_
      linear_combination (1 / 2 : ℝ) * h
    obtain ⟨hk, α, β, γ, hCD⟩ := sphere_part (hξ 2) (hξ 3) c0 c1 d0 d1
      (κ := fun q => w q - cos q.2 * (sin q.2)⁻¹ * B q) (fun p hp => by
        have h := e22 p hp
        rw [rB p hp] at h
        have hs1 := hS p hp
        show dd 2 (ξ 2) p = w (p 0, p 1) - cos (p 1) * (sin (p 1))⁻¹ * B (p 0, p 1)
        have hb : red B p = B (p 0, p 1) := rfl
        rw [hb] at h
        have hi : sin (p 1) * (sin (p 1))⁻¹ = 1 := mul_inv_cancel₀ hs1
        linear_combination (sin (p 1))⁻¹ * h + (w (p 0, p 1) - dd 2 (ξ 2) p) * hi)
      (fun p hp => by
        have h := off p hp 2 3 (by decide)
        rw [g2, g3] at h
        refine mul_left_cancel₀ (mul_ne_zero (hS p hp) (hS p hp)) ?_
        linear_combination h)
      (fun p hp => by
        have h : (ξ 0 p * 0 + ξ 1 p * (2 * (sin (p 1) * cos (p 1)) * (sin (p 2) * sin (p 2)))
            + ξ 2 p * (sin (p 1) * sin (p 1) * (2 * (sin (p 2) * cos (p 2)))) + ξ 3 p * 0)
          + 2 * (sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2)) * dd 3 (ξ 3) p)
          = 2 * w (p 0, p 1) * (sin (p 1) * sin (p 1) * (sin (p 2) * sin (p 2))) := dia p hp 3
        have h2 := e22 p hp
        refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hS p hp) (hS p hp)) (hs p hp)) ?_
        linear_combination (1 / 2 : ℝ) * h - (sin (p 1) * (sin (p 2) * sin (p 2))) * h2)
    have hsys : KillingSystem A B := by
      intro q hq
      have hp := emb_mem hq
      have h1 := e00 _ hp
      have h2 := e11 _ hp
      have h3 := e01 _ hp
      have h4 := e22 _ hp
      rw [hk _ hp, mul_zero] at h4
      have h5 : sin q.2 * w q - cos q.2 * B q = 0 := h4.symm
      have h1' : pE A q = w q := h1
      have h2' : pC B q = w q := h2
      exact ⟨by rw [h1']; linear_combination h5, by rw [h2']; linear_combination h5, h3⟩
    obtain ⟨a, b, c, hs0⟩ := system_imp_span hA hB hsys
    refine ⟨a, b, c, α, β, γ, fun p hp => ?_⟩
    obtain ⟨t1, t2⟩ := hs0 (p 0) (p 1) hp.1.1 hp.1.2
    exact ⟨(rA p hp).trans t1, (rB p hp).trans t2, (hCD p hp).1, (hCD p hp).2⟩
  · rintro ⟨a, b, c, α, β, γ, h⟩ Ω hΩ _
    exact ⟨fun q => deltaOmega (spanA a b c q.1 q.2) (spanB b c q.1 q.2)
      (b * (cos q.1 * cos q.2) + c * -(sin q.1 * cos q.2)) (pE Ω q) (pC Ω q) (Ω q),
      fun p hp i j => residual_action h hp (diff_of_C2 isOpen_strip' hΩ hp.1) i j⟩

/-! ### ゲージ場への作用 -/

/-- ゲージ場 A^a_i の Lie 微分（定義）：(L_ξA)_i = ξ^k ∂_k A_i + A_k ∂_i ξ^k -/
noncomputable def lieA (a : E4 → Fin 3 → Fin 4 → ℝ) (ξ : Fin 4 → E4 → ℝ) (p : E4) (m : Fin 3) (i : Fin 4) : ℝ :=
  (∑ k, ξ k p * dd k (fun q => a q m i) p) + ∑ k, a p m k * dd i (ξ k) p

/-- 磁気的なゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ（定義） -/
noncomputable def gA (W : ℝ × ℝ → ℝ) (p : E4) : Fin 3 → Fin 4 → ℝ :=
  CFT.YMAnsatz.ymA (red W p) (sin (p 2)) (cos (p 2))

/-- 回転を補うゲージ変換 λ = (0, 0, C_φ/sin θ)、C_φ = −α sin φ + β cos φ（定義） -/
noncomputable def lam (α β : ℝ) (p : E4) : Fin 3 → ℝ :=
  ![0, 0, (sin (p 2))⁻¹ * (-(α * sin (p 3)) + β * cos (p 3))]

/-- 計算（中）：標準形の球面の成分の偏微分 -/
theorem standard_sphere {ξ : Fin 4 → E4 → ℝ} {a b c α β γ : ℝ} (h : IsStandard ξ a b c α β γ) {p : E4} (hp : p ∈ dom)
    (k : Fin 4) : dd k (ξ 2) p = (-(α * sin (p 3)) + β * cos (p 3)) * (Pi.single k (1 : ℝ) : E4) 3 ∧
      dd k (ξ 3) p = cos (p 2) * (sin (p 2))⁻¹ * (-(α * cos (p 3) + β * sin (p 3)) * (Pi.single k (1 : ℝ) : E4) 3)
        + (-(α * sin (p 3)) + β * cos (p 3)) * (-((sin (p 2))⁻¹ * (sin (p 2))⁻¹) * (Pi.single k (1 : ℝ) : E4) 2) ∧
      dd k (fun q => (sin (q 2))⁻¹ * (-(α * sin (q 3)) + β * cos (q 3))) p
        = (sin (p 2))⁻¹ * (-(α * cos (p 3) + β * sin (p 3)) * (Pi.single k (1 : ℝ) : E4) 3)
        + (-(α * sin (p 3)) + β * cos (p 3))
          * (-(cos (p 2) * ((sin (p 2))⁻¹ * (sin (p 2))⁻¹)) * (Pi.single k (1 : ℝ) : E4) 2) := by
  have hs : sin (p 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have cs : dd k (fun q : E4 => α * cos (q 3) + β * sin (q 3)) p
        = (-(α * sin (p 3)) + β * cos (p 3)) * (Pi.single k (1 : ℝ) : E4) 3 :=
    (dd_coord (g := fun x => α * cos x + β * sin x) 3 k
      ((((hasDerivAt_cos (p 3)).const_mul α).add ((hasDerivAt_sin (p 3)).const_mul β)).congr_deriv (by ring))).2
  obtain ⟨c1, c2⟩ := dd_coord (g := fun x => -(α * sin x) + β * cos x) (d := -(α * cos (p 3) + β * sin (p 3))) 3 k
      ((((hasDerivAt_sin (p 3)).const_mul α).neg.add ((hasDerivAt_cos (p 3)).const_mul β)).congr_deriv (by ring))
  obtain ⟨ct1, ct2⟩ := dd_coord 2 k (cot_deriv hs)
  obtain ⟨i1, i2⟩ := dd_coord (g := fun x => (sin x)⁻¹) (d := -(cos (p 2) * ((sin (p 2))⁻¹ * (sin (p 2))⁻¹))) 2 k
    (((hasDerivAt_sin (p 2)).inv hs).congr_deriv (by ring))
  refine ⟨(dd_congr (fun q hq => (h q hq).2.2.1) hp k).trans cs, ?_, ?_⟩
  · rw [dd_congr (fun q hq => (h q hq).2.2.2) hp k, dd_add (differentiableAt_const γ) (ct1.mul c1), dd_const,
      dd_mul ct1 c1, ct2, c2, zero_add]
  · rw [dd_mul i1 c1, i2, c2]

/-- 種類：定理（重）。残る座標変換のゲージ場への作用：L_ξA[W] は、W を δW = ξ(W) だけ動かす変化と、
    ゲージ変換 D_Aλ = ∂λ + [A, λ] の和。λ は球面の回転 α, β だけから出る（α = β = 0 なら λ = 0） -/
theorem gauge_action {ξ : Fin 4 → E4 → ℝ} {a b c α β γ : ℝ} (h : IsStandard ξ a b c α β γ) {W : ℝ × ℝ → ℝ}
    {p : E4} (hp : p ∈ dom) (hW : DifferentiableAt ℝ W (p 0, p 1)) (m : Fin 3) (i : Fin 4) :
    lieA (gA W) ξ p m i
      = ![![0, 0, deltaW (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1)) (pE W (p 0, p 1)) (pC W (p 0, p 1)), 0],
          ![0, 0, 0, deltaW (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1)) (pE W (p 0, p 1)) (pC W (p 0, p 1))
            * sin (p 2)], ![0, 0, 0, 0]] m i
        + (dd i (fun q => lam α β q m) p + ∑ d, ∑ e, CFT.YMAnsatz.eps m d e * gA W p d i * lam α β p e) := by
  have hs : sin (p 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hi : sin (p 2) * (sin (p 2))⁻¹ = 1 := mul_inv_cancel₀ hs
  have hx := sin_sq_add_cos_sq (p 2)
  have dr := (red_diff hW 0).1
  obtain ⟨r0, r1, r2, r3⟩ := red_partials hW
  have ds := fun k => dd_coord 2 k (hasDerivAt_sin (p 2))
  have dc := fun k => dd_coord 2 k (hasDerivAt_cos (p 2))
  -- ゲージ場の成分の偏微分
  have DA : ∀ k, dd k (fun q => gA W q m i) p
      = CFT.YMAnsatz.ymdA (red W p) (pE W (p 0, p 1)) (pC W (p 0, p 1)) (sin (p 2)) (cos (p 2)) k m i := by
    have z : ∀ k, dd k (fun _ : E4 => (0 : ℝ)) p = 0 := fun k => dd_const 0 p k
    have q1 : ∀ k, dd k (red W) p = ![pE W (p 0, p 1), pC W (p 0, p 1), 0, 0] k := fun k => by
      fin_cases k
      · exact r0
      · exact r1
      · exact r2
      · exact r3
    have q2 : ∀ k, dd k (fun q => red W q * sin (q 2)) p
        = ![pE W (p 0, p 1) * sin (p 2), pC W (p 0, p 1) * sin (p 2), red W p * cos (p 2), 0] k := fun k => by
      rw [dd_mul dr (ds k).1, (ds k).2, q1]
      fin_cases k
      · show red W p * (cos (p 2) * (Pi.single 0 (1 : ℝ) : E4) 2) + sin (p 2) * pE W (p 0, p 1) = _
        rw [Pi.single_eq_of_ne (by decide)]
        show _ = pE W (p 0, p 1) * sin (p 2); ring
      · show red W p * (cos (p 2) * (Pi.single 1 (1 : ℝ) : E4) 2) + sin (p 2) * pC W (p 0, p 1) = _
        rw [Pi.single_eq_of_ne (by decide)]
        show _ = pC W (p 0, p 1) * sin (p 2); ring
      · show red W p * (cos (p 2) * (Pi.single 2 (1 : ℝ) : E4) 2) + sin (p 2) * 0 = _
        rw [Pi.single_eq_same]
        show _ = red W p * cos (p 2); ring
      · show red W p * (cos (p 2) * (Pi.single 3 (1 : ℝ) : E4) 2) + sin (p 2) * 0 = _
        rw [Pi.single_eq_of_ne (by decide)]
        show _ = (0 : ℝ); ring
    have q3 : ∀ k, dd k (fun q : E4 => cos (q 2)) p = ![0, 0, -sin (p 2), 0] k := fun k => by
      rw [(dc k).2]
      fin_cases k
      · show -sin (p 2) * (Pi.single 0 (1 : ℝ) : E4) 2 = 0; rw [Pi.single_eq_of_ne (by decide)]; ring
      · show -sin (p 2) * (Pi.single 1 (1 : ℝ) : E4) 2 = 0; rw [Pi.single_eq_of_ne (by decide)]; ring
      · show -sin (p 2) * (Pi.single 2 (1 : ℝ) : E4) 2 = -sin (p 2); rw [Pi.single_eq_same]; ring
      · show -sin (p 2) * (Pi.single 3 (1 : ℝ) : E4) 2 = 0; rw [Pi.single_eq_of_ne (by decide)]; ring
    intro k
    fin_cases m <;> fin_cases i <;>
      first
      | exact (z k).trans (by fin_cases k <;> rfl)
      | exact (q1 k).trans (by fin_cases k <;> rfl)
      | exact (q2 k).trans (by fin_cases k <;> rfl)
      | exact (q3 k).trans (by fin_cases k <;> rfl)
  have L0 : dd i (fun _ : E4 => (0 : ℝ)) p = 0 := dd_const 0 p i
  obtain ⟨eC, eD, eL⟩ := standard_sphere h hp i
  unfold lieA
  rw [Fin.sum_univ_four, DA, DA, DA, DA, Fin.sum_univ_four]
  rw [(h p hp).1, (h p hp).2.1, (h p hp).2.2.1, eC, eD]
  generalize ξ 3 p = X3
  generalize dd i (ξ 0) p = Y0
  generalize dd i (ξ 1) p = Y1
  generalize spanA a b c (p 0) (p 1) = A0
  generalize spanB b c (p 0) (p 1) = B0
  generalize hWe : pE W (p 0, p 1) = We
  generalize hWc : pC W (p 0, p 1) = Wc
  have gv : gA W p = CFT.YMAnsatz.ymA (red W p) (sin (p 2)) (cos (p 2)) := rfl
  have lv : lam α β p = ![0, 0, (sin (p 2))⁻¹ * (-(α * sin (p 3)) + β * cos (p 3))] := rfl
  have l0 : dd i (fun q => lam α β q 0) p = 0 := L0
  have l1 : dd i (fun q => lam α β q 1) p = 0 := L0
  have l2 := eL
  rw [gv, lv]
  generalize (sin (p 2))⁻¹ = j at hi l2 ⊢
  generalize red W p = w
  generalize sin (p 2) = u at hi hx ⊢
  generalize cos (p 2) = v at hx l2 ⊢
  generalize hCp : -(α * sin (p 3)) + β * cos (p 3) = P at l2 ⊢
  generalize hC : α * cos (p 3) + β * sin (p 3) = Q at l2 ⊢
  fin_cases m
  · show _ = _ + (dd i (fun q => lam α β q 0) p + _)
    rw [l0]
    fin_cases i <;> simp [CFT.YMAnsatz.ymdA, CFT.YMAnsatz.ymA, CFT.YMAnsatz.eps, Fin.sum_univ_three, deltaW]
    linear_combination (-(w * P)) * hi
  · show _ = _ + (dd i (fun q => lam α β q 1) p + _)
    rw [l1]
    fin_cases i <;> simp [CFT.YMAnsatz.ymdA, CFT.YMAnsatz.ymA, CFT.YMAnsatz.eps, Fin.sum_univ_three, deltaW]
    · linear_combination (w * P * j) * hi
    · linear_combination (-(w * v * Q)) * hi
  · have l2' : dd i (fun q => lam α β q 2) p = _ := l2
    show _ = _ + (dd i (fun q => lam α β q 2) p + _)
    rw [l2']
    fin_cases i <;> simp [CFT.YMAnsatz.ymdA, CFT.YMAnsatz.ymA, CFT.YMAnsatz.eps, Fin.sum_univ_three, deltaW]
    · ring
    · linear_combination (Q * u) * hi - Q * j * hx

/-- 種類：定理。三つの共形 Killing ベクトルは一次独立（帯の上で aξ₀ + bξ₁ + cξ₂ = 0 なら a = b = c = 0） -/
theorem span_independent {a b c : ℝ} (h : ∀ η χ : ℝ, 0 < χ → χ < π → spanA a b c η χ = 0 ∧ spanB b c η χ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hpi := pi_pos
  have h1 : 0 < π / 2 := by linarith
  have h2 : π / 2 < π := by linarith
  have a1 := (h 0 (π / 2) h1 h2).1
  have b1 := (h 0 (π / 2) h1 h2).2
  have c1 := (h (π / 2) (π / 2) h1 h2).2
  unfold spanA at a1
  unfold spanB at b1 c1
  rw [cos_pi_div_two] at a1
  rw [cos_zero, sin_zero, sin_pi_div_two] at b1
  rw [cos_pi_div_two, sin_pi_div_two] at c1
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 見出し -/

/-- 種類：組立て定理（α-XV.6 の見出し）。
    (1) 共形平坦・球対称な計量の族 {Ω²ĝ} に残る無限小の座標変換は、三つの共形 Killing ベクトルの線形結合と
        球面の回転。Ω には δΩ = AΩ_η + BΩ_χ + φΩ、W には δW = AW_η + BW_χ（ゲージ変換を除いて）と作用し、
        回転はどちらも変えない。三つは一次独立。
    (2) 三つの交換関係は [ξ₀, ξ₁] = ξ₂、[ξ₀, ξ₂] = −ξ₁、[ξ₁, ξ₂] = −ξ₀ で、sl(2,ℝ) の基底 K₀, K₁, K₂ と同じ。
    (3) sl(2,ℝ) の中心拡大は分裂する（外部の定理は使わない）。
    (4) Einstein–Yang–Mills の解では Ω が W² を決め、W ≠ 0 の連結な所では W は符号を除いて決まる。
        W → −W は解を解に移す。Einstein 方程式（拘束 M, N_±）だけでは W² は決まらない。
    (5) 帽子のまわりの線形化した方程式の C² 級の解は、(1) の三つの生成子の作用だけ。
    (6) 首のまわりでは、そうならない：Ω を動かさず w が w_ηη − w_χχ = w/sin²χ をみたせば線形化した方程式の解で、
        帯の全体で C² 級の 0 でない解がある（型にあるのは後半の存在。前半の一般の含意は `neck_linearized`）。
        首は三つの生成子で動かない（XV.7 の定理）ので、これは生成子の作用ではない。1 次の主張で、非線形の解の族が
        あるとは言っていない。
    仮定：ℓ ≠ 0、場とベクトル場は C² 級、(4) は帯の中の開集合 U の上で Ω ≠ 0（帽子は |η| < π/2、首は帯の全体） -/
theorem xv6_headline {l : ℝ} (hl : l ≠ 0) :
    (∀ ξ : Fin 4 → E4 → ℝ, (∀ k, ContDiffOn ℝ 2 (ξ k) dom) →
      (IsResidual ξ ↔ ∃ a b c α β γ : ℝ, IsStandard ξ a b c α β γ)) ∧
    (∀ (ξ : Fin 4 → E4 → ℝ) (a b c α β γ : ℝ), IsStandard ξ a b c α β γ → ∀ Ω W : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 Ω strip → ContDiffOn ℝ 2 W strip → ∀ p ∈ dom,
      (∀ i j, lie4 (fam Ω) ξ p i j
        = 2 * red Ω p * deltaOmega (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1))
          (b * (cos (p 0) * cos (p 1)) + c * -(sin (p 0) * cos (p 1))) (pE Ω (p 0, p 1)) (pC Ω (p 0, p 1))
          (Ω (p 0, p 1)) * gh p i j) ∧
      ∀ m i, lieA (gA W) ξ p m i
        = ![![0, 0, deltaW (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1)) (pE W (p 0, p 1)) (pC W (p 0, p 1)), 0],
            ![0, 0, 0, deltaW (spanA a b c (p 0) (p 1)) (spanB b c (p 0) (p 1)) (pE W (p 0, p 1)) (pC W (p 0, p 1))
              * sin (p 2)], ![0, 0, 0, 0]] m i
          + (dd i (fun q => lam α β q m) p + ∑ d, ∑ e, CFT.YMAnsatz.eps m d e * gA W p d i * lam α β p e)) ∧
    (∀ a b c : ℝ, (∀ η χ : ℝ, 0 < χ → χ < π → spanA a b c η χ = 0 ∧ spanB b c η χ = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (∀ η χ : ℝ, ((CFT.ConformalKilling.bracket CFT.ConformalKilling.xiEta CFT.ConformalKilling.xi1).1 η χ
          = CFT.ConformalKilling.xi2.1 η χ ∧
        (CFT.ConformalKilling.bracket CFT.ConformalKilling.xiEta CFT.ConformalKilling.xi1).2 η χ
          = CFT.ConformalKilling.xi2.2 η χ) ∧
      ((CFT.ConformalKilling.bracket CFT.ConformalKilling.xiEta CFT.ConformalKilling.xi2).1 η χ
          = -(CFT.ConformalKilling.xi1.1 η χ) ∧
        (CFT.ConformalKilling.bracket CFT.ConformalKilling.xiEta CFT.ConformalKilling.xi2).2 η χ
          = -(CFT.ConformalKilling.xi1.2 η χ)) ∧
      ((CFT.ConformalKilling.bracket CFT.ConformalKilling.xi1 CFT.ConformalKilling.xi2).1 η χ
          = -(CFT.ConformalKilling.xiEta.1 η χ) ∧
        (CFT.ConformalKilling.bracket CFT.ConformalKilling.xi1 CFT.ConformalKilling.xi2).2 η χ
          = -(CFT.ConformalKilling.xiEta.2 η χ))) ∧
    (⁅slBasis 0, slBasis 1⁆ = slBasis 2 ∧ ⁅slBasis 0, slBasis 2⁆ = -slBasis 1 ∧
      ⁅slBasis 1, slBasis 2⁆ = -slBasis 0) ∧
    (∀ {E : Type} [LieRing E] [LieAlgebra ℝ E] (pr : E →ₗ⁅ℝ⁆ Sl2), Function.Surjective pr →
      (∀ c : E, pr c = 0 → ∀ y : E, ⁅c, y⁆ = 0) → ∃ σ : Sl2 →ₗ⁅ℝ⁆ E, ∀ g, pr (σ g) = g) ∧
    (∀ U : Set (ℝ × ℝ), IsOpen U → U ⊆ strip → ∀ Ω W1 W2 : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Ω U → (∀ p ∈ U, Ω p ≠ 0) →
      ContDiffOn ℝ 2 W1 U → ContDiffOn ℝ 2 W2 U → SolvesEym U l Ω W1 →
      SolvesEym U l Ω (fun q => -W1 q) ∧ (SolvesEym U l Ω W2 → (∀ p ∈ U, W1 p ^ 2 = W2 p ^ 2) ∧
        ∀ S : Set (ℝ × ℝ), IsPreconnected S → S ⊆ U → (∀ p ∈ S, W1 p ≠ 0) →
          (∀ p ∈ S, W2 p = W1 p) ∨ ∀ p ∈ S, W2 p = -W1 p)) ∧
    (SolvesEym capDom l (fun q => l * cos q.1) (fun q => cos q.2) ∧ SolvesEym strip l (neckO l) (fun _ => 0)) ∧
    (∃ (Ω : ℝ × ℝ → ℝ) (w1 w2 : ℝ), w1 ^ 2 ≠ w2 ^ 2 ∧ (∀ p ∈ strip, Ω p ≠ 0) ∧
      ∀ p ∈ strip, ∀ θ : ℝ, sin θ ≠ 0 → EymFull l Ω (fun _ => w1) p θ ∧ EymFull l Ω (fun _ => w2) p θ) ∧
    (∀ f w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f capDom → ContDiffOn ℝ 2 w capDom → (IsLinearSolution l f w ↔
      ∃ a b g : ℝ, ∀ η χ : ℝ, ((η, χ) : ℝ × ℝ) ∈ capDom →
        l * f (η, χ) = deltaOmega (spanA a b g η χ) (spanB b g η χ)
          (b * (cos η * cos χ) + g * -(sin η * cos χ)) (-(l * sin η)) 0 (l * cos η) ∧
        w (η, χ) = deltaW (spanA a b g η χ) (spanB b g η χ) 0 (-sin χ))) ∧
    (∃ w : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 w strip ∧ (∃ p ∈ strip, w p ≠ 0) ∧ ∀ p ∈ strip,
      (∀ θ : ℝ, sin θ ≠ 0 → ∀ i j, HasDerivAt (fun ε => eymRes l (neckO l) (fun q => ε * w q) p θ i j) 0 0) ∧
        HasDerivAt (fun ε => wRes (fun q => ε * w q) p) 0 0) := by
  refine ⟨fun ξ h => residual_iff h,
    fun ξ a b c α β γ h Ω W hΩ hW p hp => ⟨fun i j => residual_action h hp (diff_of_C2 isOpen_strip' hΩ hp.1) i j,
      fun m i => gauge_action h hp (diff_of_C2 isOpen_strip' hW hp.1) m i⟩,
    fun a b c h => span_independent h,
    CFT.ConformalKilling.sl2_bracket_relations, slBasis_brackets,
    fun pr hs hk => sl2_central_extension_splits pr hs hk,
    fun U hU hUs Ω W1 W2 hΩ hne c1 c2 h1 => ⟨solves_neg hU hUs hΩ hne h1,
      fun h2 => ⟨w_sq_unique hU hUs hl hΩ hne c1 c2 h1 h2,
        fun S hS hSs h0 => w_unique_up_to_sign hU hUs hl hΩ hne c1 c2 h1 h2 hS hSs h0⟩⟩,
    ⟨(cap_solves hl).1, neck_solves hl⟩, ?_, (x11_headline l hl).2.2.2, neck_not_rigid hl⟩
  obtain ⟨h, h1, h2, h3, -⟩ := constraints_not_enough hl
  have hk : (3 / 4 : ℝ) ≠ 0 := by norm_num
  exact ⟨neckO (l * (3 / 4)), 1 / 2, √7 / 2, h3,
    fun p hp => div_ne_zero (mul_ne_zero hl hk) (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne',
    fun p hp θ hθ => ⟨h _ _ hk h1 p hp θ hθ, h _ _ hk h2 p hp θ hθ⟩⟩

end CFT.Residual
