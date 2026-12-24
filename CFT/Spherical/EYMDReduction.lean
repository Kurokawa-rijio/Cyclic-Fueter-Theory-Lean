/-
  XV.27（6）：4 次元の Einstein–Yang–Mills–Dirac の方程式から 2 次元の系への縮約（全成分の同値）。

  4 次元の方程式（`EYMD4`、各点）：
    DΨ = 0（質量のない Dirac 方程式、2 重項）
    G_ij = 8πG((1/g²)T^YM_ij + T^D_ij)（16 成分）
    (D_mF^{mn})^a = −g²J^{an}（12 成分）
  場：計量 −2e^ω du dv + r²dΩ²、磁気の ansatz W(u, v)、球対称な Dirac 場 `Psi`（重み c r⁻¹e^{−ω/4}）。
  2 次元の系（`Sys2`、各点）：μ = Wν、ν = e^{ω/2}/(√2 r)、B = 2Re(āb)、ℓ² = 4πG/g²、Ω = e^ω
    a_v = −iμb、 b_u = −iμa
    W_uv = ΩW(1 − W²)/(2r²) − νB/(8ℓ²)
    r r_uv + r_u r_v + Ω/2 = ℓ²Ω(1 − W²)²/(2r²) + μB/4
    ω_uv = −2r_uv/r − ℓ²Ω(1 − W²)²/r⁴ − μB/(2r²)
    r_uu − ω_u r_u + 2ℓ²W_u²/r + τ/r = 0、 r_vv − ω_v r_v + 2ℓ²W_v²/r + τ′/r = 0
  定理 `reduction_iff`：規格化 16√2πG c² = 1 のとき、`EYMD4` ⇔ `Sys2`。
  作用の停留や対称臨界性は使わず、4 次元の方程式の全成分を直接計算する。
-/
import CFT.Spherical.EYMDStress

namespace CFT.EYMD -- 4 次元の方程式と 2 次元の系の同値（XV.27、鍵 K2）

open Real Set Filter Topology CFT.FrameDirac CFT.LorentzDirac CFT.YMAnsatz

/-- 4 次元の Einstein–Yang–Mills–Dirac の方程式（点 x での全成分、定義） -/
def EYMD4 (G g c : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (x : X4) : Prop :=
  ldirac sg (fr r w) (cofr r w) gam (gaugeA W) (Psi c r w a b) x = 0 ∧
  (∀ i j, ein (gm r w) (gi r w) i j x
    = 8 * π * G * (1 / g ^ 2 * ymT (gm r w x) (gi r w x) (fs W x) i j + TDc r w W (Psi c r w a b) x i j)) ∧
  ∀ d n, divF r w W d n x = -g ^ 2 * Jc r w (Psi c r w a b) x d n

/-- 拘束の左辺 r_uu − ω_u r_u + 2ℓ²W_u²/r + τ/r（定義） -/
noncomputable def Cuu (l : ℝ) (r w W : ℝ × ℝ → ℝ) (a : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  du (du r) p - du w p * du r p + 2 * l ^ 2 * du W p ^ 2 / r p + tauU a p / r p

/-- 拘束の左辺 r_vv − ω_v r_v + 2ℓ²W_v²/r + τ′/r（定義） -/
noncomputable def Cvv (l : ℝ) (r w W : ℝ × ℝ → ℝ) (b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  dv (dv r) p - dv w p * dv r p + 2 * l ^ 2 * dv W p ^ 2 / r p + tauV b p / r p

/-- 2 次元の系の発展の方程式（点 p、定義）：Dirac 場、W、r、ω -/
def Evol2 (l : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  dv a p = -(Complex.I * mu r w W p * b p) ∧ du b p = -(Complex.I * mu r w W p * a p) ∧
  dv (du W) p = Om w p * W p * (1 - W p ^ 2) / (2 * r p ^ 2) - nu r w p * BB a b p / (8 * l ^ 2) ∧
  r p * dv (du r) p + du r p * dv r p + Om w p / 2
    = l ^ 2 * Om w p * (1 - W p ^ 2) ^ 2 / (2 * r p ^ 2) + mu r w W p * BB a b p / 4 ∧
  dv (du w) p = -2 * dv (du r) p / r p - l ^ 2 * Om w p * (1 - W p ^ 2) ^ 2 / r p ^ 4 - mu r w W p * BB a b p / (2 * r p ^ 2)

/-- 2 次元の系（点 p、定義）：発展の方程式と二つの拘束 -/
def Sys2 (l : ℝ) (r w W : ℝ × ℝ → ℝ) (a b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  Evol2 l r w W a b p ∧ Cuu l r w W a p = 0 ∧ Cvv l r w W b p = 0

/-- 補題（軽）：C − D が A − B の 0 でない倍なら A = B ⇔ C = D -/
theorem iff_of_scale {A B C D κ : ℝ} (hκ : κ ≠ 0) (h : C - D = κ * (A - B)) : A = B ↔ C = D := by
  constructor
  · intro e
    have : C - D = 0 := by rw [h, e, sub_self, mul_zero]
    exact sub_eq_zero.mp this
  · intro e
    rw [e, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hκ)

/-- 補題（中）：Dirac 方程式の同値：DΨ = 0 ⇔ a_v = −iμb ∧ b_u = −iμa、μ = We^{ω/2}/(√2 r)。
    仮定：c ≠ 0、r, ω, a, b は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem dirac_iff {c : ℝ} (hc : c ≠ 0) {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ} {x : X4} (hr : DifferentiableAt ℝ r (uv x))
    (hw : DifferentiableAt ℝ w (uv x)) (ha : DifferentiableAt ℝ a (uv x)) (hb : DifferentiableAt ℝ b (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ldirac sg (fr r w) (cofr r w) gam (gaugeA W) (Psi c r w a b) x = 0 ↔
      dv a (uv x) = -(Complex.I * mu r w W (uv x) * b (uv x)) ∧ du b (uv x) = -(Complex.I * mu r w W (uv x) * a (uv x)) := by
  have hwt : wt c r w (uv x) ≠ 0 := mul_ne_zero (mul_ne_zero hc (inv_ne_zero hr0)) (Real.exp_pos _).ne'
  have hk : 2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (fF_facts w _).1.ne')) (Complex.ofReal_ne_zero.mpr hwt)
  rw [ldirac_ansatz c hr hw ha hb hr0 hs]
  constructor
  · intro h
    have h1 : 2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (dv a (uv x) + Complex.I * mu r w W (uv x) * b (uv x)) = 0 :=
      congrFun (congrFun (congrFun h 1) 0) 1
    have h2 : -(2 * (fF w (uv x) : ℂ) * (wt c r w (uv x) : ℂ) * (du b (uv x) + Complex.I * mu r w W (uv x) * a (uv x))) = 0 :=
      congrFun (congrFun (congrFun h 1) 1) 0
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hk),
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left hk)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mk8_c, Pi.zero_apply] <;> ring1

/-- 補題（中）：結合定数の関係。8πG(1/g² X + √2c²Y) = 2ℓ²X + Y/2、g²√2c² = 1/(4ℓ²)。
    仮定：G, g ≠ 0、ℓ² = 4πG/g²、16√2πG c² = 1 -/
theorem coupling {G g c l : ℝ} (hg : g ≠ 0) (hG : G ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) (hc : 16 * √2 * π * G * c ^ 2 = 1) :
    (∀ X Y : ℝ, 8 * π * G * (1 / g ^ 2 * X + √2 * c ^ 2 * Y) = 2 * l ^ 2 * X + Y / 2) ∧ l ^ 2 ≠ 0 ∧
      g ^ 2 * (√2 * c ^ 2) = 1 / (4 * l ^ 2) := by
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have h1 : l ^ 2 * g ^ 2 = 4 * π * G := by rw [hl, div_mul_cancel₀ _ hg2]
  have hl0 : l ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hG h1.symm
  refine ⟨fun X Y => ?_, hl0, ?_⟩
  · rw [hl]
    linear_combination (Y / 2) * hc
  · rw [eq_div_iff (mul_ne_zero four_ne_zero hl0)]
    linear_combination (4 * √2 * c ^ 2) * h1 + hc

set_option maxHeartbeats 0 in
/-- 縮約の定理（定理・重）：4 次元の Einstein–Yang–Mills–Dirac の方程式の全成分（Dirac 8 成分、Einstein 16 成分、
    Yang–Mills 12 成分）は、点 (u, v) での 2 次元の系と同値。
    仮定：U は開集合、r, ω, W は U で C² 級、a, b は U で C¹ 級、U で r ≠ 0、(u, v) ∈ U、sin θ ≠ 0、
    G, g ≠ 0、ℓ² = 4πG/g²、規格化 16√2πG c² = 1 -/
theorem reduction_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U) {G g c l : ℝ} (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    (hc : 16 * √2 * π * G * c ^ 2 = 1) {r w W : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℂ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U)
    (hW : ContDiffOn ℝ 2 W U) (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U) (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4}
    (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) : EYMD4 G g c r w W a b x ↔ Sys2 l r w W a b (uv x) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  obtain ⟨K1, hl0, K2⟩ := coupling hg hG hl hc
  have dr := diff_C1 hU (hr.of_le (by norm_num)) hx
  have dw := diff_C1 hU (hw.of_le (by norm_num)) hx
  have dW := diff_C1 hU (hW.of_le (by norm_num)) hx
  have da := diff_C1 hU ha hx
  have db := diff_C1 hU hb hx
  have r0 := hr0 _ hx
  have hOm : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  obtain ⟨hf, hO⟩ := fF_facts w (uv x)
  have hn := two_f_nu r w (uv x)
  have hs2 : Real.sin (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  unfold EYMD4 Sys2 Evol2
  rw [dirac_iff hc0 dr dw da db r0 hs]
  -- 四つのスカラーの同値
  have q00 : -2 * (du (du r) (uv x) - du w (uv x) * du r (uv x)) / r (uv x)
        = 2 * l ^ 2 * (2 * du W (uv x) ^ 2 / r (uv x) ^ 2) + 4 * tauU a (uv x) / r (uv x) ^ 2 / 2 ↔ Cuu l r w W a (uv x) = 0 := by
    refine iff_of_scale (κ := -(r (uv x) / 2)) (neg_ne_zero.mpr (div_ne_zero r0 two_ne_zero)) ?_
    unfold Cuu
    field_simp
    ring1
  have q11 : -2 * (dv (dv r) (uv x) - dv w (uv x) * dv r (uv x)) / r (uv x)
        = 2 * l ^ 2 * (2 * dv W (uv x) ^ 2 / r (uv x) ^ 2) + 4 * tauV b (uv x) / r (uv x) ^ 2 / 2 ↔ Cvv l r w W b (uv x) = 0 := by
    refine iff_of_scale (κ := -(r (uv x) / 2)) (neg_ne_zero.mpr (div_ne_zero r0 two_ne_zero)) ?_
    unfold Cvv
    field_simp
    ring1
  have q01 : (2 * r (uv x) * dv (du r) (uv x) + 2 * du r (uv x) * dv r (uv x) + Om w (uv x)) / r (uv x) ^ 2
        = 2 * l ^ 2 * (Om w (uv x) * (1 - W (uv x) ^ 2) ^ 2 / (2 * r (uv x) ^ 4)) + mu r w W (uv x) * BB a b (uv x) / r (uv x) ^ 2 / 2 ↔
      r (uv x) * dv (du r) (uv x) + du r (uv x) * dv r (uv x) + Om w (uv x) / 2
        = l ^ 2 * Om w (uv x) * (1 - W (uv x) ^ 2) ^ 2 / (2 * r (uv x) ^ 2) + mu r w W (uv x) * BB a b (uv x) / 4 := by
    refine iff_of_scale (κ := r (uv x) ^ 2 / 2) (div_ne_zero (pow_ne_zero 2 r0) two_ne_zero) ?_
    field_simp
    ring1
  have q22 : -(r (uv x) * (r (uv x) * dv (du w) (uv x) + 2 * dv (du r) (uv x))) / Om w (uv x)
        = 2 * l ^ 2 * ((1 - W (uv x) ^ 2) ^ 2 / (2 * r (uv x) ^ 2)) + mu r w W (uv x) * BB a b (uv x) / Om w (uv x) / 2 ↔
      dv (du w) (uv x) = -2 * dv (du r) (uv x) / r (uv x) - l ^ 2 * Om w (uv x) * (1 - W (uv x) ^ 2) ^ 2 / r (uv x) ^ 4
        - mu r w W (uv x) * BB a b (uv x) / (2 * r (uv x) ^ 2) := by
    refine iff_of_scale (κ := -(Om w (uv x) / r (uv x) ^ 2)) (neg_ne_zero.mpr (div_ne_zero hOm (pow_ne_zero 2 r0))) ?_
    field_simp
    ring1
  have hnu : fF w (uv x) * Om w (uv x) = nu r w (uv x) * r (uv x) := by
    have hri : r (uv x) * (r (uv x))⁻¹ = 1 := mul_inv_cancel₀ r0
    linear_combination (-(fF w (uv x) * Om w (uv x))) * hri + (nu r w (uv x) * r (uv x)) * hO
      - (fF w (uv x) * Om w (uv x) * r (uv x)) * hn
  have qW : ymE r w W (uv x) = -g ^ 2 * -(√2 * c ^ 2 * fF w (uv x) * BB a b (uv x) * (r (uv x))⁻¹ ^ 3) ↔
      dv (du W) (uv x) = Om w (uv x) * W (uv x) * (1 - W (uv x) ^ 2) / (2 * r (uv x) ^ 2)
        - nu r w (uv x) * BB a b (uv x) / (8 * l ^ 2) := by
    refine iff_of_scale (κ := -(Om w (uv x) * r (uv x) ^ 2 / 2))
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hOm (pow_ne_zero 2 r0)) two_ne_zero)) ?_
    have e : -g ^ 2 * -(√2 * c ^ 2 * fF w (uv x) * BB a b (uv x) * (r (uv x))⁻¹ ^ 3)
        = 1 / (4 * l ^ 2) * fF w (uv x) * BB a b (uv x) * (r (uv x))⁻¹ ^ 3 := by
      rw [← K2]
      ring1
    have e2 : nu r w (uv x) = fF w (uv x) * Om w (uv x) / r (uv x) := by rw [hnu, mul_div_cancel_right₀ _ r0]
    rw [e, e2]
    unfold ymE
    have hl1 : l ≠ 0 := fun h => hl0 (by rw [h]; norm_num)
    field_simp
    ring1
  constructor
  · rintro ⟨⟨e1, e2⟩, hE, hY⟩
    have T := TDc_null (W := W) c dr dw da db r0 hs e1 e2
    have E : ∀ i j, einT r w (uv x) (x 2) i j
        = 8 * π * G * (1 / g ^ 2 * ymTt r w W (uv x) (x 2) i j + TDT c r w W a b (uv x) (x 2) i j) := by
      intro i j
      rw [← ein_null hU hr hw hr0 hx hs, ← ymT_null dW r0 hs, ← T]
      exact hE i j
    have Y : divT r w W (uv x) (x 2) 0 2 = -g ^ 2 * JT c r w a b (uv x) (x 2) 0 2 := by
      rw [← divF_null hU hr hw hW hr0 hx hs, ← Jc_null]
      exact hY 0 2
    exact ⟨⟨e1, e2, qW.mp Y, q01.mp ((E 0 1).trans (K1 _ _)), q22.mp ((E 2 2).trans (K1 _ _))⟩,
      q00.mp ((E 0 0).trans (K1 _ _)), q11.mp ((E 1 1).trans (K1 _ _))⟩
  · rintro ⟨⟨e1, e2, eW, er, ew⟩, eu, ev⟩
    have T := TDc_null (W := W) c dr dw da db r0 hs e1 e2
    have z : ∀ X : ℝ, (0 : ℝ) = 8 * π * G * (1 / g ^ 2 * 0 + 0) := fun _ => by ring1
    have z' : (0 : ℝ) = -g ^ 2 * 0 := by ring1
    have t00 := (q00.mpr eu).trans (K1 _ _).symm
    have t11 := (q11.mpr ev).trans (K1 _ _).symm
    have t01 := (q01.mpr er).trans (K1 _ _).symm
    have t22 := (q22.mpr ew).trans (K1 _ _).symm
    have tW := qW.mpr eW
    refine ⟨⟨e1, e2⟩, ?_, ?_⟩
    · intro i j
      rw [ein_null hU hr hw hr0 hx hs, ymT_null dW r0 hs, T]
      revert i j
      refine all4 (all4 t00 t01 (z 0) (z 0)) (all4 t01 t11 (z 0) (z 0)) (all4 (z 0) (z 0) t22 (z 0)) (all4 (z 0) (z 0) (z 0) ?_)
      show -(r (uv x) * (r (uv x) * dv (du w) (uv x) + 2 * dv (du r) (uv x))) / Om w (uv x) * Real.sin (x 2) ^ 2
        = 8 * π * G * (1 / g ^ 2 * ((1 - W (uv x) ^ 2) ^ 2 / (2 * r (uv x) ^ 2) * Real.sin (x 2) ^ 2)
          + √2 * c ^ 2 * (mu r w W (uv x) * BB a b (uv x) / Om w (uv x) * Real.sin (x 2) ^ 2))
      rw [t22]
      ring1
    · intro d n
      rw [divF_null hU hr hw hW hr0 hx hs, Jc_null]
      revert d n
      refine all3 (all4 z' z' tW z') (all4 z' z' z' ?_) (all4 z' z' z' z')
      show ymE r w W (uv x) / Real.sin (x 2)
        = -g ^ 2 * (-(√2 * c ^ 2 * fF w (uv x) * BB a b (uv x) * (r (uv x))⁻¹ ^ 3) * (Real.sin (x 2))⁻¹)
      rw [tW]
      ring1

end CFT.EYMD
