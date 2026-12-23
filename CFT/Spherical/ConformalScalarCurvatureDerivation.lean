/-
  共形変換でのスカラー曲率の公式の成分計算。

  静的宇宙 ℝ × S³ の計量を座標 (η, χ, θ, ϕ)（添字 0, 1, 2, 3）で
    ĝ = diag(−1, 1, sin²χ, sin²χ sin²θ)
  とし、物理の計量を g = Ω²ĝ とする。一点での値を
  s = sin χ、c = cos χ、u = sin θ、v = cos θ、Ω の値と
  1 階・2 階の偏微分の値 O i = ∂_iΩ、Q i j = ∂_i∂_jΩ として与える。
  計量・逆計量・それらの微分を成分で定義し、Christoffel 記号、
  Ricci テンソル、スカラー曲率を一般の公式から組み立てると
    R̂ = 6、
    R = (6 − 6□̂Ω/Ω)/Ω²、  □̂Ω = ĝ^{ij}(∂_i∂_jΩ − Γ̂^k_ij ∂_kΩ)
  が得られる。ここで R̂ は ĝ のスカラー曲率である。
  したがって Einstein–Hilbert の密度は、体積要素の規格化
  det g = −Ω⁸ のもとで 6Ω² − 6Ω□̂Ω になる
  （`CFT.ConformalEHDensity.eh_density_conformal_frame` への接続）。
  座標 (η, χ, θ, ϕ) での対角成分の積は −Ω⁸s⁴u² であり、
  その平方根を掛けた密度は s²u(6Ω² − 6Ω□̂Ω) である。

  残る同定：O、Q が実際の滑らかな関数 Ω の偏微分の値であること
  （混合偏微分の対称性を含む）と、det g = −Ω⁸ という体積要素の
  規格化。ĝ の成分の微分が sin、cos の微分に一致することは
  実関数の補題として示す。
-/
import CFT.Spherical.ConformalFrameEHDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace CFT.ConformalScalarCurvature

/-! ### 静的宇宙の計量とその微分（成分） -/

/-- 静的宇宙 ĝ = diag(−1, 1, s², s²u²) の対角成分（定義）。
    s = sin χ、u = sin θ -/
def ghatDiag (s u : ℝ) : Fin 4 → ℝ := ![-1, 1, s ^ 2, s ^ 2 * u ^ 2]

/-- 静的宇宙の計量 ĝ_ij（定義） -/
def ghat (s u : ℝ) (i j : Fin 4) : ℝ := if i = j then ghatDiag s u i else 0

/-- 静的宇宙の逆計量 ĝ^{ij}（定義） -/
noncomputable def ghatInv (s u : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then ![-1, 1, 1 / s ^ 2, 1 / (s ^ 2 * u ^ 2)] i else 0

/-- ĝ の微分 ∂_e ĝ_ij（定義）：χ 微分で ∂_χ(s²) = 2sc、
    ∂_χ(s²u²) = 2scu²、θ 微分で ∂_θ(s²u²) = 2s²uv。c = cos χ、v = cos θ -/
def dghat (s c u v : ℝ) (e i j : Fin 4) : ℝ :=
  if i = j then
    (if e = 1 then ![0, 0, 2 * s * c, 2 * s * c * u ^ 2] i
     else if e = 2 then ![0, 0, 0, 2 * s ^ 2 * u * v] i else 0)
  else 0

/-- ĝ の 2 階微分 ∂_{e₂}∂_{e₁} ĝ_ij（定義）：
    ∂_χ²(s²) = 2(c² − s²)、∂_χ²(s²u²) = 2(c² − s²)u²、
    ∂_θ∂_χ(s²u²) = 4scuv、∂_θ²(s²u²) = 2s²(v² − u²) -/
def ddghat (s c u v : ℝ) (e2 e1 i j : Fin 4) : ℝ :=
  if i = j then
    (if e2 = 1 ∧ e1 = 1 then ![0, 0, 2 * (c ^ 2 - s ^ 2), 2 * (c ^ 2 - s ^ 2) * u ^ 2] i
     else if (e2 = 1 ∧ e1 = 2) ∨ (e2 = 2 ∧ e1 = 1) then ![0, 0, 0, 4 * s * c * u * v] i
     else if e2 = 2 ∧ e1 = 2 then ![0, 0, 0, 2 * s ^ 2 * (v ^ 2 - u ^ 2)] i else 0)
  else 0

/-! ### 物理の計量 g = Ω²ĝ とその微分（成分） -/

/-- 物理の計量 g_ij = Ω²ĝ_ij（定義） -/
def g (Om s u : ℝ) (i j : Fin 4) : ℝ := Om ^ 2 * ghat s u i j

/-- 物理の逆計量 g^{ij}（定義） -/
noncomputable def gInv (Om s u : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then ![-1 / Om ^ 2, 1 / Om ^ 2, 1 / (Om ^ 2 * s ^ 2),
    1 / (Om ^ 2 * s ^ 2 * u ^ 2)] i else 0

/-- g の微分（定義）：∂_e g_ij = 2Ω(∂_eΩ)ĝ_ij + Ω²∂_eĝ_ij。
    O e は ∂_eΩ の値 -/
def dg (Om : ℝ) (O : Fin 4 → ℝ) (s c u v : ℝ) (e i j : Fin 4) : ℝ :=
  2 * Om * O e * ghat s u i j + Om ^ 2 * dghat s c u v e i j

/-- g の 2 階微分（定義）：
    ∂_{e₂}∂_{e₁}g_ij = 2((∂_{e₂}Ω)(∂_{e₁}Ω) + Ω∂_{e₂}∂_{e₁}Ω)ĝ_ij
      + 2Ω((∂_{e₂}Ω)∂_{e₁}ĝ_ij + (∂_{e₁}Ω)∂_{e₂}ĝ_ij)
      + Ω²∂_{e₂}∂_{e₁}ĝ_ij。
    Q e2 e1 は ∂_{e₂}∂_{e₁}Ω の値 -/
def ddg (Om : ℝ) (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (s c u v : ℝ)
    (e2 e1 i j : Fin 4) : ℝ :=
  2 * (O e2 * O e1 + Om * Q e2 e1) * ghat s u i j
    + 2 * Om * (O e2 * dghat s c u v e1 i j + O e1 * dghat s c u v e2 i j)
    + Om ^ 2 * ddghat s c u v e2 e1 i j

/-- 逆計量の微分（定義）：対角計量では ∂_e g^{ii} = −(∂_e g_ii)/g_ii²、
    非対角成分は 0。引数は計量とその微分の成分 -/
noncomputable def dInvOf (gm dgm : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (e i j : Fin 4) : ℝ :=
  if i = j then -(dgm e i i) / (gm 0 i i) ^ 2 else 0

/-! ### Christoffel 記号・Ricci テンソル・スカラー曲率（一般の公式） -/

/-- 第 1 種の Christoffel 記号 Γ_abc = ½(∂_b g_ac + ∂_c g_ab − ∂_a g_bc)（定義） -/
noncomputable def chr1Of (dgm : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  (dgm b a c + dgm c a b - dgm a b c) / 2

/-- 第 2 種の Christoffel 記号 Γ^a_bc = Σ_d g^{ad}Γ_dbc（定義） -/
noncomputable def chrOf (ginv : Fin 4 → Fin 4 → ℝ)
    (dgm : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  ∑ d, ginv a d * chr1Of dgm d b c

/-- Christoffel 記号の微分（定義）：
    ∂_eΓ^a_bc = Σ_d ((∂_e g^{ad})Γ_dbc + g^{ad}∂_eΓ_dbc)、
    ∂_eΓ_dbc = ½(∂_e∂_b g_dc + ∂_e∂_c g_db − ∂_e∂_d g_bc) -/
noncomputable def dchrOf (ginv : Fin 4 → Fin 4 → ℝ)
    (dginv : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dgm : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddgm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e a b c : Fin 4) : ℝ :=
  ∑ d, (dginv e a d * chr1Of dgm d b c
    + ginv a d * ((ddgm e b d c + ddgm e c d b - ddgm e d b c) / 2))

/-- Ricci テンソル（定義）：
    R_bd = Σ_a ∂_aΓ^a_bd − Σ_a ∂_dΓ^a_ba
      + Σ_{a,e} Γ^a_aeΓ^e_bd − Σ_{a,e} Γ^a_deΓ^e_ba -/
noncomputable def ricOf (chr : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dchr : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) : ℝ :=
  ∑ a, dchr a a b d - ∑ a, dchr d a b a
    + ∑ a, ∑ e, chr a a e * chr e b d - ∑ a, ∑ e, chr a d e * chr e b a

/-- スカラー曲率（定義）：R = Σ_{b,d} g^{bd}R_bd -/
noncomputable def scalOf (ginv : Fin 4 → Fin 4 → ℝ)
    (ric : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ b, ∑ d, ginv b d * ric b d

/-! ### 静的宇宙と物理の計量への適用 -/

/-- ĝ の Christoffel 記号 Γ̂（定義） -/
noncomputable def chrHat (s c u v : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  chrOf (ghatInv s u) (dghat s c u v)

/-- ĝ の Christoffel 記号の微分 ∂Γ̂（定義）。
    逆計量の微分は対角成分の商の微分で与える -/
noncomputable def dchrHat (s c u v : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  dchrOf (ghatInv s u)
    (dInvOf (fun _ => ghat s u) (dghat s c u v))
    (dghat s c u v) (ddghat s c u v)

/-- ĝ のスカラー曲率 R̂（定義） -/
noncomputable def scalHat (s c u v : ℝ) : ℝ :=
  scalOf (ghatInv s u) (ricOf (chrHat s c u v) (dchrHat s c u v))

/-- g = Ω²ĝ の Christoffel 記号 Γ（定義） -/
noncomputable def chrConf (Om : ℝ) (O : Fin 4 → ℝ) (s c u v : ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  chrOf (gInv Om s u) (dg Om O s c u v)

/-- g = Ω²ĝ の Christoffel 記号の微分 ∂Γ（定義） -/
noncomputable def dchrConf (Om : ℝ) (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ)
    (s c u v : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  dchrOf (gInv Om s u)
    (dInvOf (fun _ => g Om s u) (dg Om O s c u v))
    (dg Om O s c u v) (ddg Om O Q s c u v)

/-- g = Ω²ĝ のスカラー曲率 R（定義） -/
noncomputable def scalConf (Om : ℝ) (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ)
    (s c u v : ℝ) : ℝ :=
  scalOf (gInv Om s u) (ricOf (chrConf Om O s c u v) (dchrConf Om O Q s c u v))

/-- 静的宇宙の上の波動作用素（定義）：
    □̂Ω = Σ_{i,j} ĝ^{ij}(∂_i∂_jΩ − Σ_k Γ̂^k_ij ∂_kΩ) -/
noncomputable def boxHat (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ)
    (s c u v : ℝ) : ℝ :=
  ∑ i, ∑ j, ghatInv s u i j * (Q i j - ∑ k, chrHat s c u v k i j * O k)

/-! ### 成分の微分の実関数への同定 -/

/-- 補題（計算・軽）：∂_χ(sin²χ) = 2sinχcosχ（sin²χ は sinχ·sinχ と書く）。
    `dghat` の (χ, θ, θ) 成分 2sc の同定。仮定なし -/
theorem dghat_sin_sq (χ : ℝ) :
    HasDerivAt (fun χ => Real.sin χ * Real.sin χ)
      (2 * Real.sin χ * Real.cos χ) χ :=
  ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).congr_deriv (by ring)

/-- 補題（計算・軽）：∂_χ(2sinχcosχ) = 2(cos²χ − sin²χ)。
    `ddghat` の (χ, χ, θ, θ) 成分の同定。仮定なし -/
theorem ddghat_sin_sq (χ : ℝ) :
    HasDerivAt (fun χ => 2 * Real.sin χ * Real.cos χ)
      (2 * (Real.cos χ ^ 2 - Real.sin χ ^ 2)) χ :=
  (((Real.hasDerivAt_sin χ).const_mul 2).mul (Real.hasDerivAt_cos χ)).congr_deriv
    (by ring)

/-- 補題（計算・軽）：θ を固定して ∂_χ(sin²χsin²θ) = 2sinχcosχsin²θ。
    `dghat` の (χ, ϕ, ϕ) 成分の同定。仮定なし -/
theorem dghat_sin_sq_sin_sq_chi (χ θ : ℝ) :
    HasDerivAt (fun χ => (Real.sin χ * Real.sin χ) * (Real.sin θ * Real.sin θ))
      (2 * Real.sin χ * Real.cos χ * (Real.sin θ * Real.sin θ)) χ :=
  ((dghat_sin_sq χ).mul_const _).congr_deriv (by ring)

/-- 補題（計算・軽）：χ を固定して ∂_θ(sin²χsin²θ) = 2sin²χsinθcosθ。
    `dghat` の (θ, ϕ, ϕ) 成分の同定。仮定なし -/
theorem dghat_sin_sq_sin_sq_theta (χ θ : ℝ) :
    HasDerivAt (fun θ => (Real.sin χ * Real.sin χ) * (Real.sin θ * Real.sin θ))
      (2 * (Real.sin χ * Real.sin χ) * Real.sin θ * Real.cos θ) θ :=
  ((dghat_sin_sq θ).const_mul _).congr_deriv (by ring)

/-- 補題（計算・軽）：∂_θ(2sinχcosχsin²θ) = 4sinχcosχsinθcosθ。
    `ddghat` の混合微分の成分の同定。仮定なし -/
theorem ddghat_mixed (χ θ : ℝ) :
    HasDerivAt (fun θ => (2 * Real.sin χ * Real.cos χ)
        * (Real.sin θ * Real.sin θ))
      (4 * Real.sin χ * Real.cos χ * Real.sin θ * Real.cos θ) θ :=
  ((dghat_sin_sq θ).const_mul _).congr_deriv (by ring)

/-- 補題（計算・軽）：積の微分による `dg` の形。
    一つの座標方向の切り口で、Ω と ĝ の成分が微分可能なら
    ∂(Ω²ĝ) = 2Ω(∂Ω)ĝ + Ω²∂ĝ。仮定：その微分可能性 -/
theorem dg_product (Omf Gf : ℝ → ℝ) (Oe dGe x : ℝ)
    (hOm : HasDerivAt Omf Oe x) (hG : HasDerivAt Gf dGe x) :
    HasDerivAt (fun x => Omf x ^ 2 * Gf x)
      (2 * Omf x * Oe * Gf x + Omf x ^ 2 * dGe) x :=
  (((hOm.pow 2).mul hG)).congr_deriv (by ring)

/-- 補題（計算・中）：積の微分による `ddg` の形（同じ方向の 2 階微分）。
    ∂Ω の切り口 Of、∂ĝ の切り口 dGf も微分可能なら
    ∂²(Ω²ĝ) = 2((∂Ω)² + Ω∂²Ω)ĝ + 4Ω(∂Ω)(∂ĝ) + Ω²∂²ĝ。
    仮定：その微分可能性 -/
theorem ddg_product (Omf Of Gf dGf : ℝ → ℝ) (Qe dGe ddGe x : ℝ)
    (hOm : HasDerivAt Omf (Of x) x) (hO : HasDerivAt Of Qe x)
    (hG : HasDerivAt Gf dGe x) (hdG : HasDerivAt dGf ddGe x)
    (hdGeq : dGf x = dGe) :
    HasDerivAt (fun x => 2 * Omf x * Of x * Gf x + Omf x ^ 2 * dGf x)
      (2 * (Of x * Of x + Omf x * Qe) * Gf x
        + 2 * Omf x * (Of x * dGe + Of x * dGe) + Omf x ^ 2 * ddGe) x := by
  have h1 := ((hOm.const_mul 2).mul hO).mul hG
  have h2 := (hOm.pow 2).mul hdG
  exact (h1.add h2).congr_deriv (by rw [hdGeq]; ring)

/-! ### スカラー曲率の公式 -/

set_option maxHeartbeats 1600000 in
/-- 定理（計算・中）：静的宇宙のスカラー曲率は R̂ = 6。
    成分を一般の公式に代入して計算する。
    種類：定理／強さ：ĝ の成分・微分・2 階微分からの直接計算／
    仮定：s² + c² = 1、s ≠ 0、u ≠ 0（座標の特異点を除く） -/
theorem scalHat_eq_six (s c u v : ℝ) (hs : s ^ 2 + c ^ 2 = 1)
    (hs0 : s ≠ 0) (hu0 : u ≠ 0) : scalHat s c u v = 6 := by
  have hdiff : scalHat s c u v - 6 = -2 * (c ^ 2 + s ^ 2 - 1) / s ^ 2 := by
    simp [scalHat, chrHat, dchrHat, scalOf, ricOf, chrOf, dchrOf, chr1Of,
      dInvOf, ghat, ghatInv, dghat, ddghat, ghatDiag, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      first | (field_simp; ring) | (field_simp; done) | ring
  have h0 : c ^ 2 + s ^ 2 - 1 = 0 := by linarith
  rw [h0] at hdiff
  simp at hdiff
  linarith

set_option maxHeartbeats 1600000 in
/-- 定理（計算・中）：共形変換のスカラー曲率の公式
    R = (6 − 6□̂Ω/Ω)/Ω²。
    g = Ω²ĝ の成分・微分・2 階微分を一般の公式
    （Christoffel 記号 → Ricci テンソル → 縮約）に代入して計算する。
    種類：定理／強さ：成分レベルの直接計算。Ω の 1 階・2 階の
    偏微分の値は独立な実数として扱い、混合偏微分の対称性は使わない／
    仮定：Ω ≠ 0、s² + c² = 1、s ≠ 0、u ≠ 0 -/
theorem scalConf_eq (Om : ℝ) (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ)
    (s c u v : ℝ) (hOm : Om ≠ 0) (hs : s ^ 2 + c ^ 2 = 1)
    (hs0 : s ≠ 0) (hu0 : u ≠ 0) :
    scalConf Om O Q s c u v
      = (6 - 6 * boxHat O Q s c u v / Om) / Om ^ 2 := by
  have hdiff : scalConf Om O Q s c u v
        - (6 - 6 * boxHat O Q s c u v / Om) / Om ^ 2
      = -2 * (c ^ 2 + s ^ 2 - 1) / (Om ^ 2 * s ^ 2) := by
    simp [scalConf, chrConf, dchrConf, boxHat, chrHat, scalOf, ricOf, chrOf,
      dchrOf, chr1Of, dInvOf, g, gInv, dg, ddg, ghat, ghatInv, dghat, ddghat,
      ghatDiag, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons] <;>
      first | (field_simp; ring) | (field_simp; done) | ring
  have h0 : c ^ 2 + s ^ 2 - 1 = 0 := by linarith
  rw [h0] at hdiff
  simp at hdiff
  linarith

/-- 組立て定理（計算・中）：共形の枠の Einstein–Hilbert の密度は
    √(−det g) R = 6Ω² − 6Ω□̂Ω（Ω の 2 次式）である。
    スカラー曲率の公式は `scalConf_eq` で成分から導出し、
    体積要素との合成は
    `CFT.ConformalEHDensity.eh_density_conformal_frame` による。
    種類：組立て定理／強さ：スカラー曲率の公式の入力が解消され、
    残る仮定は体積要素の規格化のみ／
    仮定：Ω > 0、det g = −Ω⁸、s² + c² = 1、s ≠ 0、u ≠ 0 -/
theorem eh_density_conformal_frame_derived (Om detg : ℝ)
    (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (s c u v : ℝ)
    (hOm : 0 < Om) (hdet : detg = -Om ^ 8) (hs : s ^ 2 + c ^ 2 = 1)
    (hs0 : s ≠ 0) (hu0 : u ≠ 0) :
    Real.sqrt (-detg) * scalConf Om O Q s c u v
      = 6 * Om ^ 2 - 6 * Om * boxHat O Q s c u v :=
  CFT.ConformalEHDensity.eh_density_conformal_frame Om detg
    (scalConf Om O Q s c u v) (boxHat O Q s c u v) hOm hdet
    (scalConf_eq Om O Q s c u v hOm.ne' hs hs0 hu0)

/-- 系（計算・中）：トレースの方程式 □̂Ω = Ω のもとでは密度は 0 であり、
    一般には密度は −6Ω(□̂Ω − Ω) と書ける。
    種類：系／強さ：`eh_density_conformal_frame_derived` からの代数／
    仮定：同定理と同じ -/
theorem eh_density_eq_neg_six_omega_box_sub_derived (Om detg : ℝ)
    (O : Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → ℝ) (s c u v : ℝ)
    (hOm : 0 < Om) (hdet : detg = -Om ^ 8) (hs : s ^ 2 + c ^ 2 = 1)
    (hs0 : s ≠ 0) (hu0 : u ≠ 0) :
    Real.sqrt (-detg) * scalConf Om O Q s c u v
        = -6 * Om * (boxHat O Q s c u v - Om)
      ∧ (boxHat O Q s c u v = Om
          → Real.sqrt (-detg) * scalConf Om O Q s c u v = 0) := by
  have h := eh_density_conformal_frame_derived Om detg O Q s c u v
    hOm hdet hs hs0 hu0
  constructor
  · rw [h]; ring
  · intro hbox
    rw [h, hbox]; ring

/-- 座標 (η, χ, θ, ϕ) での g の対角成分の積（定義）：
    (−Ω²)(Ω²)(Ω²s²)(Ω²s²u²)。対角計量の行列式に等しい -/
def diagProd (Om s u : ℝ) : ℝ :=
  (-Om ^ 2) * (Om ^ 2) * (Om ^ 2 * s ^ 2) * (Om ^ 2 * s ^ 2 * u ^ 2)

/-- 補題（計算・軽）：√(−diagProd) = Ω⁴s²u（Ω, s, u ≥ 0）。
    種類：補題／強さ：対角成分の積の平方根／仮定：Ω ≥ 0、s ≥ 0、u ≥ 0 -/
theorem sqrt_neg_diagProd (Om s u : ℝ) (hOm : 0 ≤ Om) (hs : 0 ≤ s)
    (hu : 0 ≤ u) : Real.sqrt (-diagProd Om s u) = Om ^ 4 * s ^ 2 * u := by
  have h : -diagProd Om s u = (Om ^ 4 * s ^ 2 * u) ^ 2 := by
    simp only [diagProd]; ring
  rw [h, Real.sqrt_sq (mul_nonneg (mul_nonneg (pow_nonneg hOm 4)
    (pow_nonneg hs 2)) hu)]

/-- 組立て定理（計算・中）：座標 (η, χ, θ, ϕ) の体積要素では
    √(−diagProd) R = s²u(6Ω² − 6Ω□̂Ω)。
    det g = −Ω⁸ という規格化との差は因子 s²u = sin²χ sinθ であり、
    規格化した密度との関係を明示する。
    種類：組立て定理／強さ：`scalConf_eq` と `sqrt_neg_diagProd` の合成／
    仮定：Ω > 0、s > 0、u > 0、s² + c² = 1 -/
theorem eh_density_coordinate_volume (Om : ℝ) (O : Fin 4 → ℝ)
    (Q : Fin 4 → Fin 4 → ℝ) (s c u v : ℝ) (hOm : 0 < Om)
    (hspos : 0 < s) (hupos : 0 < u) (hs : s ^ 2 + c ^ 2 = 1) :
    Real.sqrt (-diagProd Om s u) * scalConf Om O Q s c u v
      = s ^ 2 * u * (6 * Om ^ 2 - 6 * Om * boxHat O Q s c u v) := by
  rw [sqrt_neg_diagProd Om s u hOm.le hspos.le hupos.le,
    scalConf_eq Om O Q s c u v hOm.ne' hs hspos.ne' hupos.ne']
  field_simp
  ring

end CFT.ConformalScalarCurvature
