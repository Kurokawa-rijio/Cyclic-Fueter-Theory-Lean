/-
  XV.27：球対称な Einstein–Yang–Mills–Dirac 系の縮約と整合性（見出しの定理）。

  計量 −2Ω du dv + r²dΩ²（Ω = e^ω、r, ω は (u, v) の一般の関数）、磁気の ansatz A = W τ₁dθ + W sin θ τ₂dφ + cos θ τ₃dφ、
  質量のない 4 次元の Dirac 場（SU(2) の 2 重項、両方のカイラリティ）の球対称な ansatz（`Psi`、係数 c r⁻¹e^{−ω/4}）。
  `xv27_headline`（連言）：
  1. 4 次元の Dirac 方程式 DΨ = 0 ⇔ a_v = −iμb、b_u = −iμa。
  2. μ = Wν、ν = e^{ω/2}/(√2 r)。
  3. 4 次元の全部の方程式（Dirac 8 成分、Einstein 16 成分、Yang–Mills 12 成分）⇔ 2 次元の系（W, r, ω の式の B の項、
     拘束の τ/r・τ′/r を含む、`Sys2`）。
  4. フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0、 5. τ_v = (μ_uB − μB_u)/4、 6. 源は XV.23 の保存則をみたす、
  7. ∂_v(rC) = 0（C は拘束の左辺）。
  8. 長方形 [u₀, u₁] × [v₀, v₁] ⊆ U の上で、二つの拘束が最初のヌルの辺（v = v₀ と u = u₀）で成り立てば長方形の全体で成り立ち、
     そこで 4 次元の全部の方程式が成り立つ。
  4〜8 は U で発展の方程式（`Evol2`）が成り立つとき。
  `xv27_neck_example`：首 r = ℓ、W = 0、Ω = 2ℓ²/(v − u)² の上の a = α(u)、b = iβ(v)（α, β は任意の実数値の C² 級の関数）は
  4 次元の全部の方程式の解で、Dirac 場は 0 でない（この例では B = τ = τ′ = 0、Dirac 場の応力は 0）。

  約束と入力：Einstein 方程式 G = 8πG(T^YM + T^D)、T^D は対称化した応力（`strD`）、カレントは Lagrangian 密度のゲージ場による微分
  （`current_variation`）、ℓ² = 4πG/g²、場の規格化 16√2πG c² = 1。場は可換な（量子化していない）スピノル。
  作用の停留（対称臨界性）は使わず、4 次元の方程式の成分から直接導く。
-/
import CFT.Spherical.EYMDPropagation

namespace CFT.EYMD -- XV.27 の見出し（XV.27、鍵 K2）

open Real Set Filter Topology CFT.LorentzDirac

/-- 見出しの定理（XV.27、定理・重）。
    仮定：U は開集合、r は C³ 級、ω, W, a, b は C² 級、U で r ≠ 0、G, g ≠ 0、ℓ² = 4πG/g²、規格化 16√2πG c² = 1 -/
theorem xv27_headline {U : Set (ℝ × ℝ)} (hU : IsOpen U) {G g c l : ℝ} (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    (hc : 16 * √2 * π * G * c ^ 2 = 1) {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ} (hr : ContDiffOn ℝ 3 r U) (hw : ContDiffOn ℝ 2 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 2 b U) (hr0 : ∀ q ∈ U, r q ≠ 0) :
    -- 1. Dirac 方程式の縮約
    (∀ x : X4, uv x ∈ U → Real.sin (x 2) ≠ 0 →
      (ldirac sg (fr r w) (cofr r w) gam (gaugeA W) (Psi c r w a b) x = 0 ↔
        dv a (uv x) = -(Complex.I * mu r w W (uv x) * b (uv x)) ∧ du b (uv x) = -(Complex.I * mu r w W (uv x) * a (uv x)))) ∧
    -- 2. 質量
    (∀ q, mu r w W q = W q * (Real.exp (w q / 2) / (√2 * r q))) ∧
    -- 3. 全部の方程式の縮約
    (∀ x : X4, uv x ∈ U → Real.sin (x 2) ≠ 0 → (EYMD4 G g c r w W a b x ↔ Sys2 l r w W a b (uv x))) ∧
    -- 4〜8. 発展の方程式のもとでの整合性
    ((∀ q ∈ U, Evol2 l r w W a b q) →
      (∀ p ∈ U, dv (fun q => Complex.normSq (a q)) p + du (fun q => Complex.normSq (b q)) p = 0) ∧
      (∀ p ∈ U, dv (tauU a) p = (du (mu r w W) p * BB a b p - mu r w W p * du (BB a b) p) / 4) ∧
      (∀ p ∈ U, r p * dv (srcB l r W a) p + srcB l r W a p * dv r p + du (srcA l r w W a b) p - du w p * srcA l r w W a b p
        + r p * srcD l r w W a b p * du r p = 0) ∧
      (∀ p ∈ U, dv (fun q => r q * Cuu l r w W a q) p = 0) ∧
      (∀ u0 u1 v0 v1 : ℝ, Icc u0 u1 ×ˢ Icc v0 v1 ⊆ U → (∀ u ∈ Icc u0 u1, Cuu l r w W a (u, v0) = 0) →
        (∀ v ∈ Icc v0 v1, Cvv l r w W b (u0, v) = 0) → ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
          (Cuu l r w W a p = 0 ∧ Cvv l r w W b p = 0) ∧
          ∀ x : X4, uv x = p → Real.sin (x 2) ≠ 0 → EYMD4 G g c r w W a b x)) := by
  have hr1 := hr.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hr2 := hr.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hw1 := hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hW1 := hW.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have ha1 := ha.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hb1 := hb.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  have hl0 : l ≠ 0 := by
    intro h
    have k := (coupling hg hG hl hc).2.1
    rw [h] at k
    norm_num at k
  have R : ∀ x : X4, uv x ∈ U → Real.sin (x 2) ≠ 0 → (EYMD4 G g c r w W a b x ↔ Sys2 l r w W a b (uv x)) := fun x hx hs =>
    reduction_iff hU hG hg hl hc hr2 hw hW ha1 hb1 hr0 hx hs
  refine ⟨fun x hx hs => dirac_iff hc0 (diff_C1 hU hr1 hx) (diff_C1 hU hw1 hx) (diff_C1 hU ha1 hx) (diff_C1 hU hb1 hx) (hr0 _ hx) hs,
    fun q => rfl, R, fun H => ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩⟩
  · exact number_conserved (diff_C1 hU ha1 hp) (diff_C1 hU hb1 hp) (H p hp).1 (H p hp).2.1
  · exact (tau_v hU hr1 hw1 hW1 ha hb1 hr0 (fun q hq => (H q hq).1) (fun q hq => (H q hq).2.1) hp).2
  · exact source_conservation hU hl0 hr1 hw1 hW ha hb1 hr0 H hp
  · exact (constraint_transport hU hl0 hr hw hW ha hb1 hr0 H hp).2
  · intro u0 u1 v0 v1 hK h1 h2 p hp
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv⟩ := hp
    have k1 := constraint_preserved hU hl0 hr hw hW ha hb1 hr0 H (u := u) (v0 := v0) (v1 := v1) (fun t ht => hK ⟨hu, ht⟩) (h1 u hu) v hv
    have k2 := constraint_preserved_vv hU hl0 hr hw hW ha1 hb hr0 H (v := v) (u0 := u0) (u1 := u1) (fun t ht => hK ⟨ht, hv⟩)
      (h2 v hv) u hu
    refine ⟨⟨k1, k2⟩, fun x hx hs => ?_⟩
    have hxU : uv x ∈ U := by
      rw [hx]
      exact hK ⟨hu, hv⟩
    refine (R x hxU hs).mpr ?_
    rw [hx]
    exact ⟨H _ (hK ⟨hu, hv⟩), k1, k2⟩

/-! ### 0 でない例：首の上の Dirac 場 -/

/-- 首の ω：Ω = e^ω = 2ℓ²/(v − u)²（定義） -/
noncomputable def wN (l : ℝ) (q : ℝ × ℝ) : ℝ := Real.log (2 * l ^ 2) - 2 * Real.log (q.2 - q.1)

/-- 右向きの場 a = α(u)（定義） -/
noncomputable def aN (α : ℝ → ℝ) (q : ℝ × ℝ) : ℂ := ((α q.1 : ℝ) : ℂ)

/-- 左向きの場 b = iβ(v)（定義） -/
noncomputable def bN (β : ℝ → ℝ) (q : ℝ × ℝ) : ℂ := Complex.I * ((β q.2 : ℝ) : ℂ)

/-- 領域 u < v（定義） -/
def UN : Set (ℝ × ℝ) := {q | q.1 < q.2}

/-- 補題（軽）：領域は開集合 -/
theorem UN_open : IsOpen UN := isOpen_lt continuous_fst continuous_snd

/-- 補題（中）：首の Ω。仮定：ℓ ≠ 0、u < v -/
theorem Om_neck {l : ℝ} (hl : l ≠ 0) {q : ℝ × ℝ} (hq : q ∈ UN) : Om (wN l) q = 2 * l ^ 2 / (q.2 - q.1) ^ 2 := by
  have h1 : 0 < q.2 - q.1 := sub_pos.mpr hq
  have h2 : 0 < 2 * l ^ 2 := by positivity
  unfold Om wN
  rw [Real.exp_sub, Real.exp_log h2, two_mul (Real.log _), Real.exp_add, Real.exp_log h1, pow_two (q.2 - q.1)]

/-- 補題（中）：首の ω の微分：ω_u = 2/(v − u)、ω_uv = −2/(v − u)²。仮定：u < v -/
theorem wN_deriv (l : ℝ) {q : ℝ × ℝ} (hq : q ∈ UN) : D1 (wN l) q (2 * (q.2 - q.1)⁻¹) (-(2 * (q.2 - q.1)⁻¹)) ∧
    dv (du (wN l)) q = -(2 / (q.2 - q.1) ^ 2) := by
  have d : ∀ q : ℝ × ℝ, D1 (fun q : ℝ × ℝ => q.2 - q.1) q (-1) 1 := fun q =>
    ((D1.of_has hasFDerivAt_snd rfl rfl : D1 (fun q : ℝ × ℝ => q.2) q 0 1).sub
      (D1.of_has hasFDerivAt_fst rfl rfl : D1 (fun q : ℝ × ℝ => q.1) q 1 0)).congr (by norm_num) (by norm_num)
  have D : ∀ q ∈ UN, D1 (wN l) q (2 * (q.2 - q.1)⁻¹) (-(2 * (q.2 - q.1)⁻¹)) := by
    intro q hq
    have h1 : q.2 - q.1 ≠ 0 := (sub_pos.mpr hq).ne'
    exact ((D1.const (Real.log (2 * l ^ 2)) q).sub ((D1.const (2 : ℝ) q).mul ((d q).comp (Real.hasDerivAt_log h1)))).congr
      (by ring1) (by ring1)
  refine ⟨D q hq, ?_⟩
  have h1 : q.2 - q.1 ≠ 0 := (sub_pos.mpr hq).ne'
  have e : du (wN l) =ᶠ[𝓝 q] fun q => (fun _ => (2 : ℝ)) q * (q.2 - q.1)⁻¹ := near_eq UN_open (fun q hq => (D q hq).2.1) hq
  rw [(du_dv_congr e).2, ((D1.const (2 : ℝ) q).mul ((d q).inv h1)).2.2]
  ring1

/-- 補題（軽）：定数関数の偏微分は 0 の関数 -/
theorem du_dv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : E) :
    du (fun _ : ℝ × ℝ => k) = (fun _ => 0) ∧ dv (fun _ : ℝ × ℝ => k) = fun _ => 0 :=
  ⟨funext fun p => (D1.const k p).2.1, funext fun p => (D1.const k p).2.2⟩

/-- 補題（中）：a = α(u) と b = iβ(v) の微分 -/
theorem ab_D1 {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (q : ℝ × ℝ) :
    D1 (aN α) q ((deriv α q.1 : ℝ) : ℂ) 0 ∧ D1 (bN β) q 0 (Complex.I * ((deriv β q.2 : ℝ) : ℂ)) := by
  have d1 : D1 (fun q : ℝ × ℝ => q.1) q 1 0 := D1.of_has hasFDerivAt_fst rfl rfl
  have d2 : D1 (fun q : ℝ × ℝ => q.2) q 0 1 := D1.of_has hasFDerivAt_snd rfl rfl
  have h1 : HasDerivAt α (deriv α q.1) q.1 := (hα.differentiable (by norm_num) q.1).hasDerivAt
  have h2 : HasDerivAt β (deriv β q.2) q.2 := (hβ.differentiable (by norm_num) q.2).hasDerivAt
  have k1 := (d1.comp h1).clm Complex.ofRealCLM
  have k2 := (d2.comp h2).clm ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM)
  refine ⟨D1.congr k1 ?_ ?_, D1.congr k2 ?_ ?_⟩
  · rw [mul_one]
    rfl
  · rw [mul_zero, map_zero]
  · rw [mul_zero, map_zero]
  · rw [mul_one]
    rfl

/-- 例（定理・重）：首 r = ℓ、W = 0、Ω = 2ℓ²/(v − u)² の上の a = α(u)、b = iβ(v)（α, β は任意の実数値の C² 級の関数）は、
    u < v の全体で 2 次元の系を、したがって sin θ ≠ 0 の全部の点で 4 次元の Einstein–Yang–Mills–Dirac の方程式をみたす。
    α(u) ≠ 0 の点では Dirac 場は 0 でない（この例では Dirac 場の応力とカレントは 0）。
    仮定：G > 0、g ≠ 0。規格化の定数 ℓ と c は存在として述べる -/
theorem xv27_neck_example {G g : ℝ} (hG : 0 < G) (hg : g ≠ 0) {α β : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) :
    ∃ l c : ℝ, 0 < l ∧ 0 < c ∧ l ^ 2 = 4 * π * G / g ^ 2 ∧ 16 * √2 * π * G * c ^ 2 = 1 ∧
      (∀ q ∈ UN, Sys2 l (fun _ => l) (wN l) (fun _ => 0) (aN α) (bN β) q) ∧
      (∀ x : X4, x 0 < x 1 → Real.sin (x 2) ≠ 0 → EYMD4 G g c (fun _ => l) (wN l) (fun _ => 0) (aN α) (bN β) x) ∧
      ∀ x : X4, α (x 0) ≠ 0 → Psi c (fun _ => l) (wN l) (aN α) (bN β) x ≠ 0 := by
  have hq2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hl2 : 0 < 4 * π * G / g ^ 2 := by positivity
  have hc2 : 0 < 1 / (16 * √2 * π * G) := by positivity
  have l1 : √(4 * π * G / g ^ 2) ^ 2 = 4 * π * G / g ^ 2 := Real.sq_sqrt hl2.le
  have c1 : 16 * √2 * π * G * √(1 / (16 * √2 * π * G)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hc2.le]
    have h : 16 * √2 * π * G ≠ 0 := by positivity
    exact mul_one_div_cancel h
  have l0 : 0 < √(4 * π * G / g ^ 2) := Real.sqrt_pos.mpr hl2
  have c0 : 0 < √(1 / (16 * √2 * π * G)) := Real.sqrt_pos.mpr hc2
  generalize √(4 * π * G / g ^ 2) = l at l1 l0
  generalize √(1 / (16 * √2 * π * G)) = c at c1 c0
  have S : ∀ q ∈ UN, Sys2 l (fun _ => l) (wN l) (fun _ => 0) (aN α) (bN β) q := by
    intro q hq
    obtain ⟨da, db⟩ := ab_D1 hα hβ q
    obtain ⟨-, w2⟩ := wN_deriv l hq
    have hO := Om_neck l0.ne' hq
    have h1 : q.2 - q.1 ≠ 0 := (sub_pos.mpr hq).ne'
    have m0 : mu (fun _ => l) (wN l) (fun _ => 0) q = 0 := zero_mul _
    have B0 : BB (aN α) (bN β) q = 0 := by
      rw [BB_eq]
      unfold aN bN
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring1
    have t1 : tauU (aN α) q = 0 := by
      unfold tauU
      rw [da.2.1]
      unfold aN
      rw [Complex.ofReal_im, Complex.ofReal_im]
      ring1
    have t2 : tauV (bN β) q = 0 := by
      unfold tauV
      rw [db.2.2]
      unfold bN
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring1
    obtain ⟨cu, cv⟩ := du_dv_const (E := ℝ) l
    obtain ⟨zu, zv⟩ := du_dv_const (E := ℝ) 0
    have hl := l0.ne'
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [da.2.2, m0, Complex.ofReal_zero]
      ring1
    · rw [db.2.1, m0, Complex.ofReal_zero]
      ring1
    · simp only [zu, zv, B0] <;> ring1
    · simp only [cu, cv, zv, m0] <;> first | (field_simp; ring1) | (field_simp; done)
    · simp only [cu, zv, m0, w2, hO] <;> first | (field_simp; ring1) | (field_simp; done)
    · unfold Cuu
      simp only [cu, zu, t1] <;> ring1
    · unfold Cvv
      simp only [cv, zv, t2] <;> ring1
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have ca : ContDiffOn ℝ 1 (aN α) UN := by
    have h : ContDiff ℝ 1 fun q : ℝ × ℝ => Complex.ofRealCLM (α q.1) := Complex.ofRealCLM.contDiff.comp (hα1.comp contDiff_fst)
    exact h.contDiffOn
  have cb : ContDiffOn ℝ 1 (bN β) UN := by
    have h : ContDiff ℝ 1 fun q : ℝ × ℝ => Complex.ofRealCLM (β q.2) := Complex.ofRealCLM.contDiff.comp (hβ1.comp contDiff_snd)
    exact (contDiff_const.mul h).contDiffOn
  have cw : ContDiffOn ℝ 2 (wN l) UN :=
    contDiffOn_const.sub (contDiffOn_const.mul (ContDiffOn.log (contDiff_snd.sub contDiff_fst).contDiffOn
      fun q hq => (sub_pos.mpr hq).ne'))
  refine ⟨l, c, l0, c0, l1, c1, S, fun x hx hs => ?_, fun x hx h => ?_⟩
  · have hU : uv x ∈ UN := hx
    exact (reduction_iff UN_open hG.ne' hg l1 c1 contDiffOn_const cw contDiffOn_const ca cb (fun _ _ => l0.ne') hU hs).mpr (S _ hU)
  · have k : wt c (fun _ => l) (wN l) (uv x) • aN α (uv x) = 0 := congrFun (congrFun (congrFun h 0) 0) 1
    have hwt : wt c (fun _ => l) (wN l) (uv x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero c0.ne' (inv_ne_zero l0.ne')) (Real.exp_pos _).ne'
    have k2 : ((α (x 0) : ℝ) : ℂ) = 0 := (smul_eq_zero.mp k).resolve_left hwt
    exact hx (Complex.ofReal_eq_zero.mp k2)

end CFT.EYMD
