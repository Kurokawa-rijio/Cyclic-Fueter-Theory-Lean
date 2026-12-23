/-
  Riccati 型微分不等式と焦点

  ヌル測地線束の膨張率 θ に対する Raychaudhuri の式は、剪断 σ と
  Ricci 項 R = Ric(k, k) を用いて θ′ = −θ²/2 − σ² − R と書ける。
  ヌルエネルギー条件のもとでは R ≥ 0 であり、σ² ≥ 0 であるから
  θ′ ≤ −θ²/2 が従う。このモジュールは、幾何の恒等式そのものではなく、
  一般の Riccati 型微分不等式

      θ′ ≤ −c θ² − f,   c > 0,   f ≥ 0

  から従う解析的な帰結を証明する。f は σ² + R のような非負の寄与を
  まとめたものである。

  * `antitoneOn_riccati`:θ は単調非増加。とくに θ(a) < 0 なら
    区間全体で θ ≤ θ(a) < 0 であり、符号は仮定ではなく結論である。
  * `inv_ge`:逆数 1/θ は 1/θ(s) ≥ 1/θ(a) + c (s − a) をみたす。
    剪断と Ricci 項は (1/θ)′ ≥ c + f/θ² という形で定量的に効く
    (`inv_deriv_ge`)。
  * `focusing_length`:解が区間 [a, Λ] 全体に存在すれば
    Λ − a < −1/(c θ(a))。c = 1/2 の場合が Λ − a < −2/θ(a) であり、
    有限のアフィン助変数のうちに焦点を結ぶことの正確な形である。
  * `theta_le_profile`:θ(s) ≤ 1/(1/θ(a) + c (s − a))。
    右辺は等号の場合の解そのものであり (`profile_hasDerivAt`)、
    評価は最良である。
  * `crossing`:任意の水準 M < θ(a) に対して、区間が
    a + (1/M − 1/θ(a))/c より前に終わるか、θ が M 以下に達する。
    すなわち θ は有限時間で任意の負の水準を下回るか、解が
    その前に存在しなくなる。
  * `marginal_focusing`:θ(a) ≤ 0 でも f ≥ f₀ > 0 であれば焦点を結ぶ。
    剪断または Ricci 項が一様に正なら、周辺的に捕捉された場合
    (θ(a) = 0) でも有限時間で θ → −∞ となる。
  * `raychaudhuri_focusing`:c = 1/2、f = σ² + R の場合。
    θ < 0 を区間全体で仮定する形の焦点定理
    (`CFT.Second.focusing`) は、符号の仮定なしに回復される
    (`focusing_recovered`)。

  Raychaudhuri の式そのものの幾何からの導出、すなわち膨張率の定義と
  測地線束の Jacobi 方程式からの θ′ = −θ²/2 − σ² − Ric(k, k) の
  導出、および Einstein 方程式とヌルエネルギー条件から R ≥ 0 を
  得る段は、このモジュールの外にある。ここで証明するのは、
  その不等式を受け取った後の焦点への推論の全体である。
-/
import CFT.Quantum.SecondLawPhaseTransitions
import Mathlib.Analysis.Calculus.MeanValue

namespace CFT.RiccatiFocusing

open Set

/-- 負の範囲では逆数は順序を反転する:x ≤ y < 0 なら 1/y ≤ 1/x -/
theorem inv_le_inv_of_neg {x y : ℝ} (hxy : x ≤ y) (hy : y < 0) :
    y⁻¹ ≤ x⁻¹ := by
  have hx : x < 0 := lt_of_le_of_lt hxy hy
  have hprod : 0 < x * y := by
    have h := mul_pos (neg_pos.mpr hx) (neg_pos.mpr hy)
    simpa using h
  apply (mul_le_mul_right hprod).mp
  have e1 : y⁻¹ * (x * y) = x := by
    rw [mul_comm x y, ← mul_assoc, inv_mul_cancel₀ hy.ne, one_mul]
  have e2 : x⁻¹ * (x * y) = y := by
    rw [← mul_assoc, inv_mul_cancel₀ hx.ne, one_mul]
  rw [e1, e2]
  exact hxy

/-- 微分が区間上で非正なら関数は単調非増加 -/
theorem antitoneOn_of_hasDerivAt_nonpos {θ θd : ℝ → ℝ} {a Λ : ℝ}
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hd : ∀ s ∈ Icc a Λ, θd s ≤ 0) : AntitoneOn θ (Icc a Λ) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a Λ)
  · exact fun s hs => (hθ s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hθ s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    rw [(hθ s hs').deriv]
    exact hd s hs'

/-- Riccati 型不等式 θ′ ≤ −c θ² − f (c > 0、f ≥ 0) のもとで θ は単調非増加 -/
theorem antitoneOn_riccati {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s) :
    AntitoneOn θ (Icc a Λ) :=
  antitoneOn_of_hasDerivAt_nonpos hθ (fun s hs => by
    have h := mul_nonneg hc.le (sq_nonneg (θ s))
    linarith [hineq s hs, hf s hs])

/-- θ(a) < 0 なら区間全体で θ(s) ≤ θ(a) < 0:符号は仮定でなく結論 -/
theorem neg_of_riccati {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c) (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) :
    ∀ s ∈ Icc a Λ, θ s ≤ θ a ∧ θ s < 0 := by
  have hanti := antitoneOn_riccati hc hθ hf hineq
  have ha : a ∈ Icc a Λ := ⟨le_refl a, haΛ⟩
  intro s hs
  have hle : θ s ≤ θ a := hanti ha hs hs.1
  exact ⟨hle, lt_of_le_of_lt hle hθa⟩

/-- 逆数の微分:(1/θ)′ = −θ′/θ² ≥ c + f/θ²。
    剪断と Ricci 項の寄与 f はこの形で定量的に現れる -/
theorem inv_deriv_ge {θ θd f : ℝ → ℝ} {c a Λ : ℝ}
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    {s : ℝ} (hs : s ∈ Icc a Λ) (hθs : θ s ≠ 0) :
    HasDerivAt (fun x => (θ x)⁻¹) (-(θd s) / θ s ^ 2) s ∧
      c + f s / θ s ^ 2 ≤ -(θd s) / θ s ^ 2 := by
  refine ⟨(hθ s hs).inv hθs, ?_⟩
  have hpos : 0 < θ s ^ 2 := sq_pos_of_ne_zero hθs
  rw [le_div_iff₀ hpos]
  have h2 : θ s ^ 2 ≠ 0 := pow_ne_zero 2 hθs
  have e : (c + f s / θ s ^ 2) * θ s ^ 2 = c * θ s ^ 2 + f s := by
    field_simp
  rw [e]
  linarith [hineq s hs]

/-- 1/θ(s) − c s は単調非減少 -/
theorem monotoneOn_inv_sub {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c)
    (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) :
    MonotoneOn (fun s => (θ s)⁻¹ - c * s) (Icc a Λ) := by
  have hneg := neg_of_riccati hc haΛ hθ hf hineq hθa
  have hd : ∀ s ∈ Icc a Λ,
      HasDerivAt (fun x => (θ x)⁻¹ - c * x) (-(θd s) / θ s ^ 2 - c) s := by
    intro s hs
    have h := ((hθ s hs).inv (hneg s hs).2.ne).sub
      ((hasDerivAt_id' s).const_mul c)
    simpa using h
  apply monotoneOn_of_deriv_nonneg (convex_Icc a Λ)
  · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    rw [(hd s hs').deriv]
    have hge := (inv_deriv_ge hθ hineq hs' (hneg s hs').2.ne).2
    have hfs : 0 ≤ f s / θ s ^ 2 :=
      div_nonneg (hf s hs') (sq_nonneg (θ s))
    linarith

/-- 逆数の下界:1/θ(s) ≥ 1/θ(a) + c (s − a) -/
theorem inv_ge {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c) (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) {s : ℝ} (hs : s ∈ Icc a Λ) :
    (θ a)⁻¹ + c * (s - a) ≤ (θ s)⁻¹ := by
  have hmono := monotoneOn_inv_sub hc haΛ hθ hf hineq hθa
  have ha : a ∈ Icc a Λ := ⟨le_refl a, haΛ⟩
  have hle := hmono ha hs hs.1
  have e : c * (s - a) = c * s - c * a := by ring
  dsimp only at hle
  linarith

/-- 焦点:解が [a, Λ] 全体に存在すれば Λ − a < −1/(c θ(a))。
    有限のアフィン助変数のうちに θ が発散し、それより先へは
    微分可能な解として延長できない -/
theorem focusing_length {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c)
    (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) :
    Λ - a < -1 / (c * θ a) := by
  have hΛ : Λ ∈ Icc a Λ := ⟨haΛ, le_refl Λ⟩
  have hge := inv_ge hc haΛ hθ hf hineq hθa hΛ
  have hnegΛ : θ Λ < 0 := (neg_of_riccati hc haΛ hθ hf hineq hθa Λ hΛ).2
  have hinv : (θ Λ)⁻¹ < 0 := inv_lt_zero.mpr hnegΛ
  have hlt : c * (Λ - a) < -(θ a)⁻¹ := by linarith
  have e : -1 / (c * θ a) = (-(θ a)⁻¹) / c := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [e, lt_div_iff₀ hc]
  have e2 : (Λ - a) * c = c * (Λ - a) := by ring
  linarith

/-- 焦点時刻より先には解は存在しない:初期値 θ(a) = θ₀ < 0 の解は
    長さ −1/(c θ₀) 以上の区間では微分可能ではありえない -/
theorem no_solution_beyond_focal {c a Λ θ₀ : ℝ} (hc : 0 < c) (haΛ : a ≤ Λ)
    (hθ₀ : θ₀ < 0) (hΛ : -1 / (c * θ₀) ≤ Λ - a) :
    ¬ ∃ θ θd f : ℝ → ℝ,
      θ a = θ₀ ∧
      (∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s) ∧
      (∀ s ∈ Icc a Λ, 0 ≤ f s) ∧
      (∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s) := by
  rintro ⟨θ, θd, f, hinit, hθ, hf, hineq⟩
  have h := focusing_length hc haΛ hθ hf hineq (by rw [hinit]; exact hθ₀)
  rw [hinit] at h
  linarith

/-- 等号の場合の解の形による評価:θ(s) ≤ 1/(1/θ(a) + c (s − a)) -/
theorem theta_le_profile {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c)
    (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) {s : ℝ} (hs : s ∈ Icc a Λ) :
    θ s ≤ ((θ a)⁻¹ + c * (s - a))⁻¹ := by
  have hge := inv_ge hc haΛ hθ hf hineq hθa hs
  have hneg : θ s < 0 := (neg_of_riccati hc haΛ hθ hf hineq hθa s hs).2
  have hinv : (θ s)⁻¹ < 0 := inv_lt_zero.mpr hneg
  have h := inv_le_inv_of_neg hge hinv
  rwa [inv_inv] at h

/-- 任意の水準への到達:M < θ(a) に対して、区間が
    a + (1/M − 1/θ(a))/c より前に終わるか、θ が M 以下に達する -/
theorem crossing {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c) (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) {M : ℝ} (hM : M < θ a) :
    Λ < a + (M⁻¹ - (θ a)⁻¹) / c ∨ ∃ s ∈ Icc a Λ, θ s ≤ M := by
  set t := a + (M⁻¹ - (θ a)⁻¹) / c with ht
  have hMinv : (θ a)⁻¹ ≤ M⁻¹ := inv_le_inv_of_neg hM.le hθa
  have htge : a ≤ t := by
    rw [ht]
    have h : 0 ≤ (M⁻¹ - (θ a)⁻¹) / c :=
      div_nonneg (by linarith) hc.le
    linarith
  by_cases hΛt : Λ < t
  · exact Or.inl hΛt
  · refine Or.inr ⟨t, ⟨htge, le_of_not_gt hΛt⟩, ?_⟩
    have hprof := theta_le_profile hc haΛ hθ hf hineq hθa
      (s := t) ⟨htge, le_of_not_gt hΛt⟩
    have e : (θ a)⁻¹ + c * (t - a) = M⁻¹ := by
      have hc' : c ≠ 0 := hc.ne'
      rw [ht]
      field_simp
      ring
    rw [e, inv_inv] at hprof
    exact hprof

/-- 任意の水準を厳密に下回る形:任意の M に対して、区間が
    a + (1/(M−1) − 1/θ(a))/c より前に終わるか、θ < M となる点がある -/
theorem crossing_strict {θ θd f : ℝ → ℝ} {c a Λ : ℝ} (hc : 0 < c)
    (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, 0 ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a < 0) (M : ℝ) :
    Λ < a + ((M - 1)⁻¹ - (θ a)⁻¹) / c ∨ ∃ s ∈ Icc a Λ, θ s < M := by
  rcases lt_or_ge (M - 1) (θ a) with h | h
  · rcases crossing hc haΛ hθ hf hineq hθa h with hΛ | ⟨s, hs, hθs⟩
    · exact Or.inl hΛ
    · exact Or.inr ⟨s, hs, by linarith⟩
  · refine Or.inr ⟨a, ⟨le_refl a, haΛ⟩, by linarith⟩

/-- 周辺的な場合:θ(a) ≤ 0 でも f ≥ f₀ > 0 なら焦点を結ぶ。
    a < s₁ ≤ Λ なる任意の s₁ に対して Λ < s₁ + 1/(c f₀ (s₁ − a)) -/
theorem marginal_focusing {θ θd f : ℝ → ℝ} {c a Λ f₀ s₁ : ℝ} (hc : 0 < c)
    (hf₀ : 0 < f₀) (haΛ : a ≤ Λ) (hs₁ : a < s₁) (hs₁Λ : s₁ ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hf : ∀ s ∈ Icc a Λ, f₀ ≤ f s)
    (hineq : ∀ s ∈ Icc a Λ, θd s ≤ -(c * θ s ^ 2) - f s)
    (hθa : θ a ≤ 0) :
    Λ < s₁ + 1 / (c * (f₀ * (s₁ - a))) := by
  have hf' : ∀ s ∈ Icc a Λ, 0 ≤ f s :=
    fun s hs => le_trans hf₀.le (hf s hs)
  -- θ(s) + f₀ s は単調非増加、ゆえに θ(s₁) ≤ θ(a) − f₀ (s₁ − a)
  have hanti : AntitoneOn (fun s => θ s + f₀ * s) (Icc a Λ) := by
    apply antitoneOn_of_hasDerivAt_nonpos
      (θd := fun s => θd s + f₀)
    · intro s hs
      have h := (hθ s hs).add ((hasDerivAt_id' s).const_mul f₀)
      simpa using h
    · intro s hs
      have h := mul_nonneg hc.le (sq_nonneg (θ s))
      linarith [hineq s hs, hf s hs]
  have ha : a ∈ Icc a Λ := ⟨le_refl a, haΛ⟩
  have hs₁mem : s₁ ∈ Icc a Λ := ⟨hs₁.le, hs₁Λ⟩
  have hle := hanti ha hs₁mem hs₁.le
  dsimp only at hle
  have hθs₁ : θ s₁ ≤ -(f₀ * (s₁ - a)) := by
    have e : f₀ * (s₁ - a) = f₀ * s₁ - f₀ * a := by ring
    linarith
  have hpos : 0 < f₀ * (s₁ - a) := mul_pos hf₀ (by linarith)
  have hθs₁neg : θ s₁ < 0 := lt_of_le_of_lt hθs₁ (by linarith)
  -- [s₁, Λ] 上で焦点の評価を適用する
  have hsub : ∀ s ∈ Icc s₁ Λ, s ∈ Icc a Λ :=
    fun s hs => ⟨le_trans hs₁.le hs.1, hs.2⟩
  have hlen := focusing_length (a := s₁) hc hs₁Λ
    (fun s hs => hθ s (hsub s hs))
    (fun s hs => hf' s (hsub s hs))
    (fun s hs => hineq s (hsub s hs))
    hθs₁neg
  have hbound : -1 / (c * θ s₁) ≤ 1 / (c * (f₀ * (s₁ - a))) := by
    have e : -1 / (c * θ s₁) = 1 / (c * (-θ s₁)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_neg, inv_neg]
      ring
    rw [e]
    apply one_div_le_one_div_of_le (mul_pos hc hpos)
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith
  linarith

/-- 等号の場合の解 θ(s) = 1/(1/θ₀ + c s) は θ′ = −c θ² をみたす。
    `theta_le_profile` の評価が最良であることの裏付け -/
theorem profile_hasDerivAt {c θ₀ s : ℝ}
    (hs : (θ₀)⁻¹ + c * s ≠ 0) :
    HasDerivAt (fun x => ((θ₀)⁻¹ + c * x)⁻¹)
      (-c * (((θ₀)⁻¹ + c * s)⁻¹) ^ 2) s := by
  have h := (((hasDerivAt_id' s).const_mul c).const_add (θ₀)⁻¹).inv hs
  have e : -(c * 1) / ((θ₀)⁻¹ + c * s) ^ 2
      = -c * (((θ₀)⁻¹ + c * s)⁻¹) ^ 2 := by
    rw [inv_pow, div_eq_mul_inv]
    ring
  rw [e] at h
  exact h

/-- Raychaudhuri の形:θ′ ≤ −θ²/2 − σ² − R、R ≥ 0、θ(a) < 0 なら
    区間全体で θ ≤ θ(a) < 0 であり、Λ − a < −2/θ(a)。
    σ² は剪断の 2 乗、R は Ricci 項 Ric(k, k) で、
    ヌルエネルギー条件のもとで R ≥ 0 である -/
theorem raychaudhuri_focusing {θ θd σ R : ℝ → ℝ} {a Λ : ℝ} (haΛ : a ≤ Λ)
    (hθ : ∀ s ∈ Icc a Λ, HasDerivAt θ (θd s) s)
    (hR : ∀ s ∈ Icc a Λ, 0 ≤ R s)
    (hray : ∀ s ∈ Icc a Λ, θd s ≤ -(θ s ^ 2 / 2) - σ s ^ 2 - R s)
    (hθa : θ a < 0) :
    (∀ s ∈ Icc a Λ, θ s ≤ θ a ∧ θ s < 0) ∧ Λ - a < -2 / θ a := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hf : ∀ s ∈ Icc a Λ, 0 ≤ σ s ^ 2 + R s :=
    fun s hs => add_nonneg (sq_nonneg (σ s)) (hR s hs)
  have hineq : ∀ s ∈ Icc a Λ,
      θd s ≤ -((1 / 2) * θ s ^ 2) - (σ s ^ 2 + R s) := by
    intro s hs
    have e : θ s ^ 2 / 2 = (1 / 2) * θ s ^ 2 := by ring
    linarith [hray s hs]
  refine ⟨neg_of_riccati hc haΛ hθ hf hineq hθa, ?_⟩
  have hlen := focusing_length hc haΛ hθ hf hineq hθa
  have e : -1 / ((1 / 2) * θ a) = -2 / θ a := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring_nf
  rwa [e] at hlen

/-- θ < 0 を区間全体で仮定する焦点定理 (`CFT.Second.focusing`) の結論は、
    θ(0) < 0 のみから、符号の仮定なしに得られる -/
theorem focusing_recovered (θ θd : ℝ → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hθ : ∀ s ∈ Icc 0 Λ, HasDerivAt θ (θd s) s)
    (hθ0 : θ 0 < 0)
    (hray : ∀ s ∈ Icc 0 Λ, θd s ≤ -(θ s ^ 2 / 2)) :
    Λ < -2 / θ 0 := by
  have h := (raychaudhuri_focusing hΛ hθ (σ := fun _ => 0) (R := fun _ => 0)
    (fun s _ => le_refl 0) (fun s hs => by simpa using hray s hs) hθ0).2
  simpa using h

end CFT.RiccatiFocusing
