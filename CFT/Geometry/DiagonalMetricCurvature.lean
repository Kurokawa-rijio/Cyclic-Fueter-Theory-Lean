/-
  対角計量の Christoffel 記号・Ricci テンソル・スカラー曲率の成分公式。

  座標成分の jet（計量の対角成分の値 h i、その偏微分の値 dh e i = ∂_e h_i、
  2 階偏微分の値 ddh e₂ e₁ i = ∂_{e₂}∂_{e₁}h_i）から、逆計量・第 1 種／
  第 2 種の Christoffel 記号・Ricci テンソル・スカラー曲率・Einstein
  テンソルを成分で組み立てる。符号規約は
    Γ_abc = ½(∂_b g_ac + ∂_c g_ab − ∂_a g_bc)、 Γ^a_bc = g^{ad}Γ_dbc、
    R_bd = ∂_aΓ^a_bd − ∂_dΓ^a_ba + Γ^a_aeΓ^e_bd − Γ^a_deΓ^e_ba、
    R = g^{bd}R_bd、 G_bd = R_bd − ½g_bd R
  であり、Γ と ∂Γ の組み立ては `CFT.Classical.MetricJet` の
  `chr1`・`chr2`・`dchr2`・`riem` を使う。対角計量では
    Γ^a_aa = (∂_a h_a)/(2h_a)、 Γ^a_bb = −(∂_a h_b)/(2h_a) (a ≠ b)、
    Γ^a_ab = (∂_b h_a)/(2h_a) (a ≠ b)、 Γ^a_bc = 0 (a, b, c 相異なる)
  となり、スカラー曲率は R = Σ_i R_ii/h_i に縮約する。

  具体例として次を成分表の形で与える。
  * 2 次元対角計量 E dx² + G dy²（E, G は両座標の関数）：
    Γ の表、Ricci テンソル（非対角成分は消え、R_00 = (R/2)E、
    R_11 = (R/2)G）、スカラー曲率。とくに warped 計量
    dx² + f(x)²dy² では R = −2f″/f、Gauss 曲率 K = R/2 = −f″/f。
  * 球対称 4 次元計量 −N²dt² + A²dr² + R²(dθ² + sin²θ dφ²)
    （N, A, R は (t, r) の関数、s = sin θ、c = cos θ）：
    Γ の表（とくに Γ^t_rt = N_r/N、Γ^θ_φφ = −sc、Γ^φ_θφ = c/s）、
    Ricci テンソル（非零成分は R_tt, R_tr, R_rr, R_θθ, R_φφ = s²R_θθ）、
    スカラー曲率、Einstein テンソル。

  dh・ddh は偏微分の「値」として与える。実際の滑らかな関数の偏微分との
  同定（混合偏微分の対称性を含む）は別の段であり、ここでは逆計量の成分
  h_i⁻¹ と二乗 h_i = f² の微分の形だけを実関数の補題として与える。
  2 次元と球対称の jet では混合偏微分の対称性を値の置き方に組み込んで
  ある（∂_x∂_y と ∂_y∂_x に同じ値を置く）。
-/
import CFT.Foundations.CurvatureJetAlgebra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace CFT.DiagonalMetricCurvature

variable {n : ℕ}

/-! ### 対角計量とその逆・微分（成分） -/

/-- 対角計量 g_ij（定義）：対角成分 h i、非対角成分 0 -/
def diagMetric (h : Fin n → ℝ) (i j : Fin n) : ℝ := if i = j then h i else 0

/-- 対角計量の逆計量 g^{ij}（定義）：対角成分 (h i)⁻¹、非対角成分 0 -/
noncomputable def diagInv (h : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then (h i)⁻¹ else 0

/-- 対角計量の微分 ∂_e g_ij（定義）：dh e i は ∂_e h_i の値 -/
def diagDg (dh : Fin n → Fin n → ℝ) (e i j : Fin n) : ℝ :=
  if i = j then dh e i else 0

/-- 対角計量の 2 階微分 ∂_{e₂}∂_{e₁}g_ij（定義）：
    ddh e₂ e₁ i は ∂_{e₂}∂_{e₁}h_i の値 -/
def diagDdg (ddh : Fin n → Fin n → Fin n → ℝ) (e2 e1 i j : Fin n) : ℝ :=
  if i = j then ddh e2 e1 i else 0

/-- 逆計量の微分 ∂_e g^{ij}（定義）：
    対角成分は商の微分 −(∂_e h_i)/h_i²、非対角成分は 0 -/
noncomputable def diagDginv (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (e i j : Fin n) : ℝ :=
  if i = j then -dh e i / (h i) ^ 2 else 0

theorem diagMetric_diag (h : Fin n → ℝ) (i : Fin n) :
    diagMetric h i i = h i := if_pos rfl

theorem diagMetric_offdiag (h : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagMetric h i j = 0 := if_neg hij

theorem diagInv_diag (h : Fin n → ℝ) (i : Fin n) :
    diagInv h i i = (h i)⁻¹ := if_pos rfl

theorem diagInv_offdiag (h : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagInv h i j = 0 := if_neg hij

theorem diagDg_diag (dh : Fin n → Fin n → ℝ) (e i : Fin n) :
    diagDg dh e i i = dh e i := if_pos rfl

theorem diagDg_offdiag (dh : Fin n → Fin n → ℝ) (e : Fin n)
    {i j : Fin n} (hij : i ≠ j) :
    diagDg dh e i j = 0 := if_neg hij

/-- 定理：対角成分がすべて非零なら、逆計量と計量の積は単位行列。
    Σ_k g^{ik}g_kj = δ^i_j。仮定：∀ i, h i ≠ 0 -/
theorem diagInv_mul_diagMetric (h : Fin n → ℝ) (hh : ∀ i, h i ≠ 0)
    (i j : Fin n) :
    ∑ k, diagInv h i k * diagMetric h k j = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      rw [diagInv_diag, diagMetric_diag, if_pos rfl]
      exact inv_mul_cancel₀ (hh i)
    · rw [diagMetric_offdiag h hij, if_neg hij, mul_zero]
  · intro k _ hki
    have hik : i ≠ k := fun h' => hki h'.symm
    rw [diagInv_offdiag h hik, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- 対角計量の jet（定義）：`CFT.Classical.MetricJet` への組み立て。
    ginv・dginv・dg・ddg は上の成分定義そのもの -/
noncomputable def diagJet (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) : CFT.Classical.MetricJet n where
  ginv := diagInv h
  dginv := diagDginv h dh
  dg := diagDg dh
  ddg := diagDdg ddh
  dg_symm := by
    intro c a b
    by_cases hab : a = b
    · subst hab
      rfl
    · have hba : b ≠ a := fun h' => hab h'.symm
      simp [diagDg, hab, hba]
  ddg_symm := by
    intro e c a b
    by_cases hab : a = b
    · subst hab
      rfl
    · have hba : b ≠ a := fun h' => hab h'.symm
      simp [diagDdg, hab, hba]

/-! ### Christoffel 記号の成分公式（対角計量） -/

/-- 定理：第 1 種の Christoffel 記号の対角成分 Γ_aaa = (∂_a h_a)/2 -/
theorem chr1_diag_diag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) (a : Fin n) :
    (diagJet h dh ddh).chr1 a a a = dh a a / 2 := by
  show (diagDg dh a a a + diagDg dh a a a - diagDg dh a a a) / 2 = dh a a / 2
  rw [diagDg_diag]
  ring

/-- 定理：第 1 種の Christoffel 記号 Γ_abb = −(∂_a h_b)/2（a ≠ b） -/
theorem chr1_diag_offdiag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    (diagJet h dh ddh).chr1 a b b = -dh a b / 2 := by
  show (diagDg dh b a b + diagDg dh b a b - diagDg dh a b b) / 2 = -dh a b / 2
  rw [diagDg_offdiag dh b hab, diagDg_diag]
  ring

/-- 定理：第 1 種の Christoffel 記号 Γ_aab = (∂_b h_a)/2（a ≠ b） -/
theorem chr1_offdiag_diag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    (diagJet h dh ddh).chr1 a a b = dh b a / 2 := by
  show (diagDg dh a a b + diagDg dh b a a - diagDg dh a a b) / 2 = dh b a / 2
  rw [diagDg_offdiag dh a hab, diagDg_diag]
  ring

/-- 定理：第 1 種の Christoffel 記号は、添字が相異なれば消える -/
theorem chr1_distinct (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (diagJet h dh ddh).chr1 a b c = 0 := by
  show (diagDg dh b a c + diagDg dh c a b - diagDg dh a b c) / 2 = 0
  rw [diagDg_offdiag dh b hac, diagDg_offdiag dh c hab,
    diagDg_offdiag dh a hbc]
  ring

/-- 定理：第 2 種の Christoffel 記号は逆計量の対角成分との積に縮約する。
    Γ^a_bc = (h a)⁻¹Γ_abc -/
theorem chr2_eq_inv_mul_chr1 (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    (diagJet h dh ddh).chr2 a b c
      = (h a)⁻¹ * (diagJet h dh ddh).chr1 a b c := by
  show (∑ d, diagInv h a d * (diagJet h dh ddh).chr1 d b c)
      = (h a)⁻¹ * (diagJet h dh ddh).chr1 a b c
  rw [Finset.sum_eq_single a]
  · rw [diagInv_diag]
  · intro d _ hda
    have had : a ≠ d := fun h' => hda h'.symm
    rw [diagInv_offdiag h had, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- 定理：Γ^a_aa = (h a)⁻¹(∂_a h_a)/2 -/
theorem chr2_diag_diag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) (a : Fin n) :
    (diagJet h dh ddh).chr2 a a a = (h a)⁻¹ * (dh a a / 2) := by
  rw [chr2_eq_inv_mul_chr1, chr1_diag_diag]

/-- 定理：Γ^a_bb = −(h a)⁻¹(∂_a h_b)/2（a ≠ b） -/
theorem chr2_diag_offdiag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    (diagJet h dh ddh).chr2 a b b = (h a)⁻¹ * (-dh a b / 2) := by
  rw [chr2_eq_inv_mul_chr1, chr1_diag_offdiag h dh ddh hab]

/-- 定理：Γ^a_ab = (h a)⁻¹(∂_b h_a)/2（a ≠ b） -/
theorem chr2_offdiag_diag (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    (diagJet h dh ddh).chr2 a a b = (h a)⁻¹ * (dh b a / 2) := by
  rw [chr2_eq_inv_mul_chr1, chr1_offdiag_diag h dh ddh hab]

/-- 定理：第 2 種の Christoffel 記号は、添字が相異なれば消える -/
theorem chr2_distinct (h : Fin n → ℝ) (dh : Fin n → Fin n → ℝ)
    (ddh : Fin n → Fin n → Fin n → ℝ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (diagJet h dh ddh).chr2 a b c = 0 := by
  rw [chr2_eq_inv_mul_chr1, chr1_distinct h dh ddh hab hac hbc, mul_zero]

/-! ### Ricci テンソル・スカラー曲率・Einstein テンソル（一般次元） -/

/-- Ricci テンソル（定義）：
    R_bd = Σ_a ∂_aΓ^a_bd − Σ_a ∂_dΓ^a_ba
      + Σ_{a,e} Γ^a_aeΓ^e_bd − Σ_{a,e} Γ^a_deΓ^e_ba -/
noncomputable def ricciOf (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ :=
  ∑ a, dΓ a a b d - ∑ a, dΓ d a b a
    + ∑ a, ∑ e, Γ a a e * Γ e b d - ∑ a, ∑ e, Γ a d e * Γ e b a

/-- スカラー曲率（定義）：R = Σ_{b,d} g^{bd}R_bd -/
noncomputable def scalarOf (ginv : Fin n → Fin n → ℝ)
    (ric : Fin n → Fin n → ℝ) : ℝ :=
  ∑ b, ∑ d, ginv b d * ric b d

/-- Einstein テンソル（定義）：G_bd = R_bd − ½g_bd R -/
noncomputable def einsteinOf (g ginv : Fin n → Fin n → ℝ)
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ :=
  ricciOf Γ dΓ b d - 1 / 2 * g b d * scalarOf ginv (ricciOf Γ dΓ)

/-- 定理：Ricci テンソルは Riemann テンソルの縮約である。
    Γ と ∂Γ が下の 2 添字で対称なら R_bd = Σ_a R^a_bad。
    ここで R^a_bcd は `CFT.Classical.riemann` -/
theorem ricciOf_eq_sum_riemann (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ a b c, Γ a b c = Γ a c b)
    (hdΓ : ∀ e a b c, dΓ e a b c = dΓ e a c b) (b d : Fin n) :
    ricciOf Γ dΓ b d = ∑ a, CFT.Classical.riemann Γ dΓ a b a d := by
  have hterm : ∀ a, CFT.Classical.riemann Γ dΓ a b a d
      = (dΓ a a b d - dΓ d a b a)
        + ((∑ e, Γ a a e * Γ e b d) - ∑ e, Γ a d e * Γ e b a) := by
    intro a
    unfold CFT.Classical.riemann
    rw [hdΓ a a d b, hdΓ d a a b, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [hΓ e d b, hΓ e a b]
  unfold ricciOf
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- 定理：対角計量の Ricci テンソルは Riemann テンソルの縮約である。
    対称性は `MetricJet.chr2_symm`・`dchr2_symm` が供給する -/
theorem ricciOf_diagJet_eq_sum_riem (h : Fin n → ℝ)
    (dh : Fin n → Fin n → ℝ) (ddh : Fin n → Fin n → Fin n → ℝ)
    (b d : Fin n) :
    ricciOf (diagJet h dh ddh).chr2 (diagJet h dh ddh).dchr2 b d
      = ∑ a, (diagJet h dh ddh).riem a b a d :=
  ricciOf_eq_sum_riemann _ _ (diagJet h dh ddh).chr2_symm
    (diagJet h dh ddh).dchr2_symm b d

/-- 定理：対角計量ではスカラー曲率は対角成分だけの和に縮約する。
    R = Σ_i R_ii/h_i -/
theorem scalarOf_diagInv (h : Fin n → ℝ) (ric : Fin n → Fin n → ℝ) :
    scalarOf (diagInv h) ric = ∑ i, (h i)⁻¹ * ric i i := by
  unfold scalarOf
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single b]
  · rw [diagInv_diag]
  · intro d _ hdb
    have hbd : b ≠ d := fun h' => hdb h'.symm
    rw [diagInv_offdiag h hbd, zero_mul]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- 定理：対角計量の跡は次元に等しい。Σ_i g^{ii}g_ii = n。
    仮定：∀ i, h i ≠ 0 -/
theorem scalarOf_diagInv_diagMetric (h : Fin n → ℝ)
    (hh : ∀ i, h i ≠ 0) :
    scalarOf (diagInv h) (diagMetric h) = n := by
  rw [scalarOf_diagInv]
  have hterm : ∀ i : Fin n, (h i)⁻¹ * diagMetric h i i = 1 := fun i => by
    rw [diagMetric_diag]
    exact inv_mul_cancel₀ (hh i)
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- 定理：Einstein テンソルの跡は (1 − n/2)R である（対角計量）。
    仮定：∀ i, h i ≠ 0 -/
theorem scalarOf_einsteinOf_diagInv (h : Fin n → ℝ)
    (hh : ∀ i, h i ≠ 0) (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ) :
    scalarOf (diagInv h) (einsteinOf (diagMetric h) (diagInv h) Γ dΓ)
      = (1 - n / 2) * scalarOf (diagInv h) (ricciOf Γ dΓ) := by
  set R := scalarOf (diagInv h) (ricciOf Γ dΓ) with hR
  rw [scalarOf_diagInv]
  have hterm : ∀ i : Fin n,
      (h i)⁻¹ * einsteinOf (diagMetric h) (diagInv h) Γ dΓ i i
        = (h i)⁻¹ * ricciOf Γ dΓ i i - R / 2 := by
    intro i
    have hi : h i ≠ 0 := hh i
    unfold einsteinOf
    rw [diagMetric_diag, ← hR]
    field_simp <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, (h i)⁻¹ * ricciOf Γ dΓ i i = R := by
    rw [hR, scalarOf_diagInv]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-! ### 成分の微分の実関数への同定 -/

/-- 補題：逆計量の対角成分 h_i⁻¹ の微分は −(∂h_i)/h_i²。
    `diagDginv` の対角成分の同定。仮定：f x ≠ 0 -/
theorem hasDerivAt_diagInv_entry (f : ℝ → ℝ) (f' x : ℝ)
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun t => (f t)⁻¹) (-f' / (f x) ^ 2) x :=
  (hf.inv hx).congr_deriv (by ring)

/-- 補題：二乗で与えた対角成分 f² の微分は 2ff′。
    球対称 ansatz の −N²・A²・R² の微分の同定 -/
theorem hasDerivAt_sq_entry (f : ℝ → ℝ) (f' x : ℝ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by ring)

/-! ### 2 次元対角計量 E dx² + G dy² -/

/-- 2 次元対角計量の jet（定義）。Ex = ∂_xE、Ey = ∂_yE、Gx = ∂_xG、
    Gy = ∂_yG、Exx = ∂_x²E、Exy = ∂_x∂_yE、Eyy = ∂_y²E、
    Gxx = ∂_x²G、Gxy = ∂_x∂_yG、Gyy = ∂_y²G の値。
    混合偏微分は両順序に同じ値を置く -/
noncomputable def jet2 (E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy : ℝ) :
    CFT.Classical.MetricJet 2 :=
  diagJet ![E, G] ![![Ex, Gx], ![Ey, Gy]]
    ![![![Exx, Gxx], ![Exy, Gxy]], ![![Exy, Gxy], ![Eyy, Gyy]]]

/-- 2 次元対角計量の Christoffel 記号の表 Γ^a_bc（定義） -/
noncomputable def gamma2 (E G Ex Ey Gx Gy : ℝ) :
    Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![Ex / (2 * E), Ey / (2 * E)], ![Ey / (2 * E), -Gx / (2 * E)]],
    ![![-Ey / (2 * G), Gx / (2 * G)], ![Gx / (2 * G), Gy / (2 * G)]]]

/-- 2 次元対角計量の Ricci テンソルの分子（定義）。
    R_00 = M/(4EG²)、R_11 = M/(4E²G)、R = M/(2E²G²) の M -/
def ric2Num (E G Ex Ey Gx Gy _Exx _Exy Eyy Gxx _Gxy _Gyy : ℝ) : ℝ :=
  E * Ey * Gy - 2 * E * Eyy * G - 2 * E * G * Gxx
    + E * Gx ^ 2 + Ex * G * Gx + Ey ^ 2 * G

/-- 2 次元対角計量の Ricci テンソルの表（定義）：非対角成分は 0 -/
noncomputable def ric2 (E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy : ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  ![![ric2Num E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy / (4 * E * G ^ 2), 0],
    ![0, ric2Num E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy / (4 * E ^ 2 * G)]]

section TwoDim

variable (E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy : ℝ)

set_option maxHeartbeats 0 in
/-- 定理：2 次元対角計量の Christoffel 記号は `gamma2` の表に等しい。
    仮定：E ≠ 0、G ≠ 0 -/
theorem chr2_jet2 (hE : E ≠ 0) (hG : G ≠ 0) :
    (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).chr2
      = gamma2 E G Ex Ey Gx Gy := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [jet2, gamma2, CFT.Classical.MetricJet.chr2,
      CFT.Classical.MetricJet.chr1, diagJet, diagInv, diagDg,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> field_simp <;> ring_nf <;> tauto

set_option maxHeartbeats 0 in
/-- 定理：2 次元対角計量の Ricci テンソルは `ric2` の表に等しい。
    非対角成分は消える。仮定：E ≠ 0、G ≠ 0 -/
theorem ricciOf_jet2 (hE : E ≠ 0) (hG : G ≠ 0) :
    ricciOf (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).chr2
        (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).dchr2
      = ric2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy := by
  funext b d
  fin_cases b <;> fin_cases d <;>
    simp [ricciOf, ric2, ric2Num, jet2, CFT.Classical.MetricJet.chr2,
      CFT.Classical.MetricJet.chr1, CFT.Classical.MetricJet.dchr2,
      CFT.Classical.MetricJet.dchr1, diagJet, diagInv, diagDg, diagDdg,
      diagDginv, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] <;> field_simp <;> ring

/-- 定理：2 次元対角計量のスカラー曲率 R = M/(2E²G²)。
    M は `ric2Num`。仮定：E ≠ 0、G ≠ 0 -/
theorem scalarOf_jet2 (hE : E ≠ 0) (hG : G ≠ 0) :
    scalarOf (diagInv ![E, G])
        (ricciOf (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).chr2
          (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).dchr2)
      = ric2Num E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy
        / (2 * E ^ 2 * G ^ 2) := by
  have hric := ricciOf_jet2 (E := E) (G := G) (Ex := Ex) (Ey := Ey)
    (Gx := Gx) (Gy := Gy) (Exx := Exx) (Exy := Exy) (Eyy := Eyy)
    (Gxx := Gxx) (Gxy := Gxy) (Gyy := Gyy) (hE := hE) (hG := hG)
  rw [hric]
  simp [scalarOf, ric2, diagInv, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] <;> field_simp <;> ring

/-- 定理：2 次元では Ricci テンソルはスカラー曲率の半分と計量の積である。
    R_bd = (R/2)g_bd。仮定：E ≠ 0、G ≠ 0 -/
theorem ricciOf_jet2_eq_half_scalar (hE : E ≠ 0) (hG : G ≠ 0)
    (b d : Fin 2) :
    ricciOf (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).chr2
        (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).dchr2 b d
      = (scalarOf (diagInv ![E, G])
          (ricciOf (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).chr2
            (jet2 E G Ex Ey Gx Gy Exx Exy Eyy Gxx Gxy Gyy).dchr2) / 2)
        * diagMetric ![E, G] b d := by
  have hric := ricciOf_jet2 (E := E) (G := G) (Ex := Ex) (Ey := Ey)
    (Gx := Gx) (Gy := Gy) (Exx := Exx) (Exy := Exy) (Eyy := Eyy)
    (Gxx := Gxx) (Gxy := Gxy) (Gyy := Gyy) (hE := hE) (hG := hG)
  have hscal := scalarOf_jet2 (E := E) (G := G) (Ex := Ex) (Ey := Ey)
    (Gx := Gx) (Gy := Gy) (Exx := Exx) (Exy := Exy) (Eyy := Eyy)
    (Gxx := Gxx) (Gxy := Gxy) (Gyy := Gyy) (hE := hE) (hG := hG)
  rw [hric] at hscal
  rw [hric, hscal]
  fin_cases b <;> fin_cases d <;>
    simp [ric2, diagMetric, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;> field_simp <;> ring

end TwoDim

/-- 定理：warped 計量 dx² + f(x)²dy² のスカラー曲率は R = −2f″/f。
    fp = f′、fpp = f″ の値。仮定：f ≠ 0 -/
theorem scalarOf_warped2 (f fp fpp : ℝ) (hf : f ≠ 0) :
    scalarOf (diagInv ![1, f ^ 2])
        (ricciOf (jet2 1 (f ^ 2) 0 0 (2 * f * fp) 0 0 0 0
            (2 * (fp ^ 2 + f * fpp)) 0 0).chr2
          (jet2 1 (f ^ 2) 0 0 (2 * f * fp) 0 0 0 0
            (2 * (fp ^ 2 + f * fpp)) 0 0).dchr2)
      = -2 * fpp / f := by
  have hscal := scalarOf_jet2 (E := 1) (G := f ^ 2) (Ex := 0) (Ey := 0)
    (Gx := 2 * f * fp) (Gy := 0) (Exx := 0) (Exy := 0) (Eyy := 0)
    (Gxx := 2 * (fp ^ 2 + f * fpp)) (Gxy := 0) (Gyy := 0)
    (hE := by norm_num) (hG := pow_ne_zero 2 hf)
  rw [hscal]
  unfold ric2Num
  field_simp <;> ring

/-- 定理：warped 計量 dx² + f(x)²dy² の Gauss 曲率 K = R/2 = −f″/f。
    仮定：f ≠ 0 -/
theorem gauss_warped2 (f fp fpp : ℝ) (hf : f ≠ 0) :
    scalarOf (diagInv ![1, f ^ 2])
        (ricciOf (jet2 1 (f ^ 2) 0 0 (2 * f * fp) 0 0 0 0
            (2 * (fp ^ 2 + f * fpp)) 0 0).chr2
          (jet2 1 (f ^ 2) 0 0 (2 * f * fp) 0 0 0 0
            (2 * (fp ^ 2 + f * fpp)) 0 0).dchr2) / 2
      = -fpp / f := by
  rw [scalarOf_warped2 f fp fpp hf]
  field_simp <;> ring

/-! ### 球対称 4 次元計量 −N²dt² + A²dr² + R²(dθ² + s²dφ²) -/

/-- 球対称計量の対角成分（定義）：(−N², A², R², R²s²)。
    s = sin θ の値 -/
def sphH (N A R s : ℝ) : Fin 4 → ℝ := ![-N ^ 2, A ^ 2, R ^ 2, R ^ 2 * s ^ 2]

/-- 球対称計量の対角成分の偏微分の値の表（定義）：dh e i = ∂_e h_i。
    座標は (t, r, θ, φ)、Nt = ∂_tN、Nr = ∂_rN など、c = cos θ の値。
    N, A, R は (t, r) のみに依存し、θ 依存性は s² の微分 2sc のみ -/
def sphDh (N A R s c Nt Nr At Ar Rt Rr : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-2 * N * Nt, 2 * A * At, 2 * R * Rt, 2 * R * Rt * s ^ 2],
    ![-2 * N * Nr, 2 * A * Ar, 2 * R * Rr, 2 * R * Rr * s ^ 2],
    ![0, 0, 0, 2 * R ^ 2 * s * c],
    ![0, 0, 0, 0]]

/-- 球対称計量の対角成分の 2 階偏微分の値の表（定義）：
    ddh e₂ e₁ i = ∂_{e₂}∂_{e₁}h_i。Ntt = ∂_t²N、Ntr = ∂_t∂_rN など。
    混合偏微分は両順序に同じ値を置く -/
def sphDdh (N A R s c Nt Nr At Ar Rt Rr
    Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr : ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![-2 * (Nt ^ 2 + N * Ntt), 2 * (At ^ 2 + A * Att),
        2 * (Rt ^ 2 + R * Rtt), 2 * (Rt ^ 2 + R * Rtt) * s ^ 2],
      ![-2 * (Nt * Nr + N * Ntr), 2 * (At * Ar + A * Atr),
        2 * (Rt * Rr + R * Rtr), 2 * (Rt * Rr + R * Rtr) * s ^ 2],
      ![0, 0, 0, 4 * R * Rt * s * c],
      ![0, 0, 0, 0]],
    ![![-2 * (Nt * Nr + N * Ntr), 2 * (At * Ar + A * Atr),
        2 * (Rt * Rr + R * Rtr), 2 * (Rt * Rr + R * Rtr) * s ^ 2],
      ![-2 * (Nr ^ 2 + N * Nrr), 2 * (Ar ^ 2 + A * Arr),
        2 * (Rr ^ 2 + R * Rrr), 2 * (Rr ^ 2 + R * Rrr) * s ^ 2],
      ![0, 0, 0, 4 * R * Rr * s * c],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 4 * R * Rt * s * c],
      ![0, 0, 0, 4 * R * Rr * s * c],
      ![0, 0, 0, 2 * R ^ 2 * (c ^ 2 - s ^ 2)],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- 球対称計量の jet（定義） -/
noncomputable def sphJet (N A R s c Nt Nr At Ar Rt Rr
    Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr : ℝ) :
    CFT.Classical.MetricJet 4 :=
  diagJet (sphH N A R s) (sphDh N A R s c Nt Nr At Ar Rt Rr)
    (sphDdh N A R s c Nt Nr At Ar Rt Rr Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr)

/-- 球対称計量の Christoffel 記号の表 Γ^a_bc（定義）。
    座標は (t, r, θ, φ) -/
noncomputable def gammaSph (N A R s c Nt Nr At Ar Rt Rr : ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![Nt / N, Nr / N, 0, 0], ![Nr / N, A * At / N ^ 2, 0, 0],
      ![0, 0, R * Rt / N ^ 2, 0], ![0, 0, 0, R * Rt * s ^ 2 / N ^ 2]],
    ![![N * Nr / A ^ 2, At / A, 0, 0], ![At / A, Ar / A, 0, 0],
      ![0, 0, -R * Rr / A ^ 2, 0], ![0, 0, 0, -R * Rr * s ^ 2 / A ^ 2]],
    ![![0, 0, Rt / R, 0], ![0, 0, Rr / R, 0],
      ![Rt / R, Rr / R, 0, 0], ![0, 0, 0, -s * c]],
    ![![0, 0, 0, Rt / R], ![0, 0, 0, Rr / R],
      ![0, 0, 0, c / s], ![Rt / R, Rr / R, c / s, 0]]]

/-- 球対称計量の Ricci テンソルの表（定義）：非零成分は
    R_tt, R_tr = R_rt, R_rr, R_θθ, R_φφ = s²R_θθ のみ -/
noncomputable def ricSph (N A R s _c Nt Nr At Ar Rt Rr
    _Ntt _Ntr Nrr Att _Atr _Arr Rtt Rtr Rrr : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  ![![-(2 * A ^ 3 * N * Rtt - 2 * A ^ 3 * Nt * Rt - A ^ 2 * At * Nt * R
          + A ^ 2 * Att * N * R - 2 * A * N ^ 2 * Nr * Rr
          - A * N ^ 2 * Nrr * R + Ar * N ^ 2 * Nr * R) / (A ^ 3 * N * R),
      -2 * (A * N * Rtr - A * Nr * Rt - At * N * Rr) / (A * N * R), 0, 0],
    ![-2 * (A * N * Rtr - A * Nr * Rt - At * N * Rr) / (A * N * R),
      (2 * A ^ 2 * At * N * Rt - A ^ 2 * At * Nt * R + A ^ 2 * Att * N * R
          - 2 * A * N ^ 3 * Rrr - A * N ^ 2 * Nrr * R
          + 2 * Ar * N ^ 3 * Rr + Ar * N ^ 2 * Nr * R) / (A * N ^ 3 * R),
      0, 0],
    ![0, 0,
      (A ^ 3 * N ^ 3 + A ^ 3 * N * R * Rtt + A ^ 3 * N * Rt ^ 2
          - A ^ 3 * Nt * R * Rt + A ^ 2 * At * N * R * Rt
          - A * N ^ 3 * R * Rrr - A * N ^ 3 * Rr ^ 2
          - A * N ^ 2 * Nr * R * Rr + Ar * N ^ 3 * R * Rr) / (A ^ 3 * N ^ 3),
      0],
    ![0, 0, 0,
      s ^ 2 * ((A ^ 3 * N ^ 3 + A ^ 3 * N * R * Rtt + A ^ 3 * N * Rt ^ 2
          - A ^ 3 * Nt * R * Rt + A ^ 2 * At * N * R * Rt
          - A * N ^ 3 * R * Rrr - A * N ^ 3 * Rr ^ 2
          - A * N ^ 2 * Nr * R * Rr + Ar * N ^ 3 * R * Rr)
        / (A ^ 3 * N ^ 3))]]

/-- 球対称計量の Einstein テンソルの表（定義）：非零成分は
    G_tt, G_tr = G_rt（= R_tr）、G_rr, G_θθ, G_φφ = s²G_θθ のみ -/
noncomputable def einSph (N A R s _c Nt Nr At Ar Rt Rr
    _Ntt _Ntr Nrr Att _Atr _Arr Rtt Rtr Rrr : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  ![![(A ^ 3 * N ^ 2 + A ^ 3 * Rt ^ 2 + 2 * A ^ 2 * At * R * Rt
          - 2 * A * N ^ 2 * R * Rrr - A * N ^ 2 * Rr ^ 2
          + 2 * Ar * N ^ 2 * R * Rr) / (A ^ 3 * R ^ 2),
      -2 * (A * N * Rtr - A * Nr * Rt - At * N * Rr) / (A * N * R), 0, 0],
    ![-2 * (A * N * Rtr - A * Nr * Rt - At * N * Rr) / (A * N * R),
      -(A ^ 2 * N ^ 3 + 2 * A ^ 2 * N * R * Rtt + A ^ 2 * N * Rt ^ 2
          - 2 * A ^ 2 * Nt * R * Rt - N ^ 3 * Rr ^ 2
          - 2 * N ^ 2 * Nr * R * Rr) / (N ^ 3 * R ^ 2), 0, 0],
    ![0, 0,
      -R * (A ^ 3 * N * Rtt - A ^ 3 * Nt * Rt + A ^ 2 * At * N * Rt
          - A ^ 2 * At * Nt * R + A ^ 2 * Att * N * R - A * N ^ 3 * Rrr
          - A * N ^ 2 * Nr * Rr - A * N ^ 2 * Nrr * R + Ar * N ^ 3 * Rr
          + Ar * N ^ 2 * Nr * R) / (A ^ 3 * N ^ 3), 0],
    ![0, 0, 0,
      s ^ 2 * (-R * (A ^ 3 * N * Rtt - A ^ 3 * Nt * Rt + A ^ 2 * At * N * Rt
          - A ^ 2 * At * Nt * R + A ^ 2 * Att * N * R - A * N ^ 3 * Rrr
          - A * N ^ 2 * Nr * Rr - A * N ^ 2 * Nrr * R + Ar * N ^ 3 * Rr
          + Ar * N ^ 2 * Nr * R) / (A ^ 3 * N ^ 3))]]

section Spherical

variable (N A R s c Nt Nr At Ar Rt Rr
  Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr : ℝ)

set_option maxHeartbeats 0 in
/-- 定理：球対称計量の Christoffel 記号は `gammaSph` の表に等しい。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem chr2_sphJet (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    (sphJet N A R s c Nt Nr At Ar Rt Rr
        Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2
      = gammaSph N A R s c Nt Nr At Ar Rt Rr := by
  funext a b e
  fin_cases a <;> fin_cases b <;> fin_cases e <;>
    simp [sphJet, gammaSph, sphH, sphDh, CFT.Classical.MetricJet.chr2,
      CFT.Classical.MetricJet.chr1, diagJet, diagInv, diagDg,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons] <;> field_simp <;> ring

/-- 定理：Γ^t_rt = N_r/N（静的計量の Tolman–Ehrenfest の係数）。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem chr2_sphJet_t_rt (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    (sphJet N A R s c Nt Nr At Ar Rt Rr
        Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2 0 1 0 = Nr / N := by
  have hchr := chr2_sphJet (N := N) (A := A) (R := R) (s := s) (c := c)
    (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := Rt) (Rr := Rr)
    (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att) (Atr := Atr)
    (Arr := Arr) (Rtt := Rtt) (Rtr := Rtr) (Rrr := Rrr)
    (hN := hN) (hA := hA) (hR := hR) (hs := hs)
  rw [hchr]
  simp [gammaSph, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

/-- 定理：Γ^θ_φφ = −sc、Γ^φ_θφ = c/s（単位球面の接続）。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem chr2_sphJet_sphere (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    (sphJet N A R s c Nt Nr At Ar Rt Rr
        Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2 2 3 3 = -s * c
      ∧ (sphJet N A R s c Nt Nr At Ar Rt Rr
        Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2 3 2 3 = c / s := by
  have hchr := chr2_sphJet (N := N) (A := A) (R := R) (s := s) (c := c)
    (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := Rt) (Rr := Rr)
    (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att) (Atr := Atr)
    (Arr := Arr) (Rtt := Rtt) (Rtr := Rtr) (Rrr := Rrr)
    (hN := hN) (hA := hA) (hR := hR) (hs := hs)
  rw [hchr]
  constructor <;>
    simp [gammaSph, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]

set_option maxHeartbeats 0 in
/-- 定理：球対称計量の Ricci テンソルは `ricSph` の表に等しい。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem ricciOf_sphJet (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    ricciOf (sphJet N A R s c Nt Nr At Ar Rt Rr
        Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2
        (sphJet N A R s c Nt Nr At Ar Rt Rr
          Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).dchr2
      = ricSph N A R s c Nt Nr At Ar Rt Rr
          Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr := by
  funext b d
  fin_cases b <;> fin_cases d <;>
    simp [ricciOf, ricSph, sphJet, sphH, sphDh, sphDdh,
      CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.dchr1,
      diagJet, diagInv, diagDg, diagDdg, diagDginv, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
    field_simp <;> ring

/-- 定理：球対称計量のスカラー曲率。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem scalarOf_sphJet (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    scalarOf (diagInv (sphH N A R s))
        (ricciOf (sphJet N A R s c Nt Nr At Ar Rt Rr
            Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2
          (sphJet N A R s c Nt Nr At Ar Rt Rr
            Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).dchr2)
      = 2 * (A ^ 3 * N ^ 3 + 2 * A ^ 3 * N * R * Rtt + A ^ 3 * N * Rt ^ 2
            - 2 * A ^ 3 * Nt * R * Rt + 2 * A ^ 2 * At * N * R * Rt
            - A ^ 2 * At * Nt * R ^ 2 + A ^ 2 * Att * N * R ^ 2
            - 2 * A * N ^ 3 * R * Rrr - A * N ^ 3 * Rr ^ 2
            - 2 * A * N ^ 2 * Nr * R * Rr - A * N ^ 2 * Nrr * R ^ 2
            + 2 * Ar * N ^ 3 * R * Rr + Ar * N ^ 2 * Nr * R ^ 2)
          / (A ^ 3 * N ^ 3 * R ^ 2) := by
  have hric := ricciOf_sphJet (N := N) (A := A) (R := R) (s := s) (c := c)
    (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := Rt) (Rr := Rr)
    (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att) (Atr := Atr)
    (Arr := Arr) (Rtt := Rtt) (Rtr := Rtr) (Rrr := Rrr)
    (hN := hN) (hA := hA) (hR := hR) (hs := hs)
  rw [hric]
  simp [scalarOf, ricSph, sphH, diagInv, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
    field_simp <;> ring

set_option maxHeartbeats 0 in
/-- 定理：球対称計量の Einstein テンソルは `einSph` の表に等しい。
    仮定：N ≠ 0、A ≠ 0、R ≠ 0、s ≠ 0 -/
theorem einsteinOf_sphJet (hN : N ≠ 0) (hA : A ≠ 0) (hR : R ≠ 0)
    (hs : s ≠ 0) :
    einsteinOf (diagMetric (sphH N A R s)) (diagInv (sphH N A R s))
        (sphJet N A R s c Nt Nr At Ar Rt Rr
          Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).chr2
        (sphJet N A R s c Nt Nr At Ar Rt Rr
          Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr).dchr2
      = einSph N A R s c Nt Nr At Ar Rt Rr
          Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr := by
  have hric := ricciOf_sphJet (N := N) (A := A) (R := R) (s := s) (c := c)
    (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := Rt) (Rr := Rr)
    (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att) (Atr := Atr)
    (Arr := Arr) (Rtt := Rtt) (Rtr := Rtr) (Rrr := Rrr)
    (hN := hN) (hA := hA) (hR := hR) (hs := hs)
  have hscal := scalarOf_sphJet (N := N) (A := A) (R := R) (s := s)
    (c := c) (Nt := Nt) (Nr := Nr) (At := At) (Ar := Ar) (Rt := Rt)
    (Rr := Rr) (Ntt := Ntt) (Ntr := Ntr) (Nrr := Nrr) (Att := Att)
    (Atr := Atr) (Arr := Arr) (Rtt := Rtt) (Rtr := Rtr) (Rrr := Rrr)
    (hN := hN) (hA := hA) (hR := hR) (hs := hs)
  funext b d
  unfold einsteinOf
  rw [hscal, hric]
  fin_cases b <;> fin_cases d <;>
    simp [ricSph, einSph, diagMetric, sphH, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons] <;> field_simp <;> ring

end Spherical

end CFT.DiagonalMetricCurvature
