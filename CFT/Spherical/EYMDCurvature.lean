/-
  XV.27（2）：計量 g = −2e^ω du dv + r²(dθ² + sin²θ dφ²) の Einstein テンソル（r, ω は (u, v) の一般の関数）。

  計量の成分を座標の関数として書き、Christoffel 記号、Ricci テンソル、Einstein テンソルを実際の偏微分 `pd` で定義する。
    Γ^a_bc = ½ g^{ad}(∂_b g_dc + ∂_c g_db − ∂_d g_bc)（`chr`）
    R_bd = ∂_aΓ^a_bd − ∂_dΓ^a_ba + Γ^a_aeΓ^e_bd − Γ^a_deΓ^e_ba（`ric`）、 G = Ric − ½ g R（`ein`）
  結果（`ein_null`、16 成分）：Ω = e^ω（`Om`）として
    G_uu = −2(r_uu − ω_u r_u)/r、 G_vv = −2(r_vv − ω_v r_v)/r、 G_uv = (2r r_uv + 2r_u r_v + Ω)/r²、
    G_θθ = −r(r ω_uv + 2r_uv)/Ω、 G_φφ = sin²θ G_θθ、 ほかは 0。
  仮定：r, ω は開集合 U で C² 級、U の上で r ≠ 0、sin θ ≠ 0。
  表 `gH`・`gK`・`cH`・`cK` は成分を h(u, v)·k(θ) の形に分けたもの。微分の表は `D1`・`HasDerivAt` で実際の微分と確かめる。
-/
import CFT.Spherical.EYMDCalculus

namespace CFT.EYMD -- 二重ヌルの計量の曲率（XV.27、鍵 K2）

open Real Set Filter Topology

/-! ### 一般の計量についての定義 -/

/-- Christoffel 記号 Γ^a_bc = ½ Σ_d g^{ad}(∂_b g_dc + ∂_c g_db − ∂_d g_bc)（定義、実際の偏微分） -/
noncomputable def chr (g gi : X4 → Fin 4 → Fin 4 → ℝ) (a b c : Fin 4) (x : X4) : ℝ :=
  1 / 2 * ∑ d, gi x a d * (pd b (fun y => g y d c) x + pd c (fun y => g y d b) x - pd d (fun y => g y b c) x)

/-- Ricci テンソル R_bd = Σ_a(∂_aΓ^a_bd − ∂_dΓ^a_ba) + Σ_ae(Γ^a_aeΓ^e_bd − Γ^a_deΓ^e_ba)（定義、実際の偏微分） -/
noncomputable def ric (g gi : X4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) (x : X4) : ℝ :=
  ∑ a, (pd a (chr g gi a b d) x - pd d (chr g gi a b a) x
    + ∑ e, (chr g gi a a e x * chr g gi e b d x - chr g gi a d e x * chr g gi e b a x))

/-- Einstein テンソル G_bd = R_bd − ½ g_bd Σ g^{ij}R_ij（定義） -/
noncomputable def ein (g gi : X4 → Fin 4 → Fin 4 → ℝ) (b d : Fin 4) (x : X4) : ℝ :=
  ric g gi b d x - 1 / 2 * g x b d * ∑ i, ∑ j, gi x i j * ric g gi i j x

/-! ### 二重ヌルの計量 -/

/-- Ω = e^ω（定義） -/
noncomputable def Om (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := Real.exp (w q)

/-- 補題（軽）：Ω > 0 -/
theorem Om_pos (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : 0 < Om w q := Real.exp_pos _

/-- 計量 −2e^ω du dv + r²(dθ² + sin²θ dφ²) の成分（定義） -/
noncomputable def gm (r w : ℝ × ℝ → ℝ) (x : X4) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -Om w (uv x), 0, 0], ![-Om w (uv x), 0, 0, 0], ![0, 0, r (uv x) ^ 2, 0],
    ![0, 0, 0, r (uv x) ^ 2 * Real.sin (x 2) ^ 2]]

/-- 逆計量の成分（定義） -/
noncomputable def gi (r w : ℝ × ℝ → ℝ) (x : X4) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -(Om w (uv x))⁻¹, 0, 0], ![-(Om w (uv x))⁻¹, 0, 0, 0], ![0, 0, (r (uv x) ^ 2)⁻¹, 0],
    ![0, 0, 0, (r (uv x) ^ 2 * Real.sin (x 2) ^ 2)⁻¹]]

/-- 定理（軽）：`gi` は `gm` の逆行列。仮定：r ≠ 0、sin θ ≠ 0 -/
theorem gi_inverse (r w : ℝ × ℝ → ℝ) (x : X4) (hr : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ i j, ∑ k, gi r w x i k * gm r w x k j = if i = j then 1 else 0 := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  unfold gi gm
  generalize Om w (uv x) = O at hO ⊢
  generalize r (uv x) = R at hr ⊢
  generalize Real.sin (x 2) = s at hs ⊢
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> first | (field_simp; ring1) | (field_simp; done)

/-! ### 計量の成分とその微分 -/

/-- 零の関数（定義） -/
def fz (_ : ℝ × ℝ) : ℝ := 0

/-- 定数 1（θ の部分、定義） -/
def k1 (_ : ℝ) : ℝ := 1

/-- sin²θ（定義） -/
noncomputable def kss (θ : ℝ) : ℝ := Real.sin θ * Real.sin θ

/-- sin θ cos θ（定義） -/
noncomputable def ksc (θ : ℝ) : ℝ := Real.sin θ * Real.cos θ

/-- cos θ/sin θ（定義） -/
noncomputable def kct (θ : ℝ) : ℝ := Real.cos θ * (Real.sin θ)⁻¹

/-- sin²θ の微分の値（定義） -/
noncomputable def dss (θ : ℝ) : ℝ := Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ

/-- sin θ cos θ の微分の値（定義） -/
noncomputable def dsc (θ : ℝ) : ℝ := Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ

/-- cos θ/sin θ の微分の値（定義） -/
noncomputable def dct (θ : ℝ) : ℝ := -Real.sin θ * (Real.sin θ)⁻¹ + Real.cos θ * (-(Real.sin θ ^ 2)⁻¹ * Real.cos θ)

/-- 補題（軽）：θ の部分の微分 -/
theorem k_has {θ : ℝ} (hs : Real.sin θ ≠ 0) : HasDerivAt k1 0 θ ∧ HasDerivAt kss (dss θ) θ ∧ HasDerivAt ksc (dsc θ) θ ∧
    HasDerivAt kct (dct θ) θ :=
  ⟨hasDerivAt_const θ 1, (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ), (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ),
    (Real.hasDerivAt_cos θ).mul ((hasDerivAt_inv hs).comp θ (Real.hasDerivAt_sin θ))⟩

/-- −Ω（定義） -/
noncomputable def nO (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -1 * Om w q

/-- r²（定義） -/
def rr2 (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := r q * r q

/-- 計量の成分の (u, v) の部分（定義） -/
noncomputable def gH (r w : ℝ × ℝ → ℝ) : Fin 4 → Fin 4 → ℝ × ℝ → ℝ :=
  ![![fz, nO w, fz, fz], ![nO w, fz, fz, fz], ![fz, fz, rr2 r, fz], ![fz, fz, fz, rr2 r]]

/-- 計量の成分の θ の部分（定義） -/
noncomputable def gK : Fin 4 → Fin 4 → ℝ → ℝ := ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, kss]]

/-- `gH` の ∂_u の値（定義） -/
noncomputable def gHu (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -(Om w p * du w p), 0, 0], ![-(Om w p * du w p), 0, 0, 0], ![0, 0, 2 * r p * du r p, 0], ![0, 0, 0, 2 * r p * du r p]]

/-- `gH` の ∂_v の値（定義） -/
noncomputable def gHv (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -(Om w p * dv w p), 0, 0], ![-(Om w p * dv w p), 0, 0, 0], ![0, 0, 2 * r p * dv r p, 0], ![0, 0, 0, 2 * r p * dv r p]]

/-- `gK` の微分の値（定義） -/
noncomputable def gKd (θ : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, dss θ]]

/-- 補題（軽）：Ω の微分 -/
theorem Om_D1 {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hw : DifferentiableAt ℝ w p) : D1 (Om w) p (Om w p * du w p) (Om w p * dv w p) :=
  (D1.of_diff hw).exp

/-- 補題（軽）：零の関数の微分 -/
theorem fz_D1 (p : ℝ × ℝ) : D1 fz p 0 0 := D1.const 0 p

/-- 補題（中）：計量の成分は h(u, v)·k(θ) -/
theorem gm_sep (r w : ℝ × ℝ → ℝ) (y : X4) : ∀ i j, gm r w y i j = sep (gH r w i j) (gK i j) y := by
  have z : (0 : ℝ) = fz (uv y) * k1 (y 2) := (zero_mul _).symm
  have a : -Om w (uv y) = nO w (uv y) * k1 (y 2) := by
    unfold nO k1
    ring1
  have b : r (uv y) ^ 2 = rr2 r (uv y) * k1 (y 2) := by
    unfold rr2 k1
    ring1
  have c : r (uv y) ^ 2 * Real.sin (y 2) ^ 2 = rr2 r (uv y) * kss (y 2) := by
    unfold rr2 kss
    ring1
  exact all4 (all4 z a z z) (all4 a z z z) (all4 z z b z) (all4 z z z c)

/-- 補題（中）：計量の成分の実際の偏微分。仮定：r, ω は (u, v) で微分可能、sin θ ≠ 0 -/
theorem gm_pd {r w : ℝ × ℝ → ℝ} {x : X4} (hr : DifferentiableAt ℝ r (uv x)) (hw : DifferentiableAt ℝ w (uv x))
    (hs : Real.sin (x 2) ≠ 0) (e i j : Fin 4) : pd e (fun y => gm r w y i j) x
      = (![gHu r w (uv x) i j * gK i j (x 2), gHv r w (uv x) i j * gK i j (x 2), gH r w i j (uv x) * gKd (x 2) i j, 0] :
          Fin 4 → ℝ) e := by
  have z := fz_D1 (uv x)
  have a : D1 (nO w) (uv x) (-(Om w (uv x) * du w (uv x))) (-(Om w (uv x) * dv w (uv x))) :=
    ((D1.const (-1 : ℝ) (uv x)).mul (Om_D1 hw)).congr (by ring1) (by ring1)
  have b : D1 (rr2 r) (uv x) (2 * r (uv x) * du r (uv x)) (2 * r (uv x) * dv r (uv x)) :=
    ((D1.of_diff hr).mul (D1.of_diff hr)).congr (by ring1) (by ring1)
  have H : ∀ i j, D1 (gH r w i j) (uv x) (gHu r w (uv x) i j) (gHv r w (uv x) i j) :=
    all4 (all4 z a z z) (all4 a z z z) (all4 z z b z) (all4 z z z b)
  obtain ⟨h1, hss, -, -⟩ := k_has hs
  have K : ∀ i j, HasDerivAt (gK i j) (gKd (x 2) i j) (x 2) :=
    all4 (all4 h1 h1 h1 h1) (all4 h1 h1 h1 h1) (all4 h1 h1 h1 h1) (all4 h1 h1 h1 hss)
  have E : (fun y => gm r w y i j) = sep (gH r w i j) (gK i j) := funext fun y => gm_sep r w y i j
  rw [E]
  exact (pd_sep (H i j) (K i j)).2 e

/-! ### Christoffel 記号 -/

/-- r r_v/Ω（定義） -/
noncomputable def fA (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := r q * dv r q * (Om w q)⁻¹

/-- r r_u/Ω（定義） -/
noncomputable def fB (r w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := r q * du r q * (Om w q)⁻¹

/-- r_u/r（定義） -/
noncomputable def fC (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := du r q * (r q)⁻¹

/-- r_v/r（定義） -/
noncomputable def fD (r : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := dv r q * (r q)⁻¹

/-- Christoffel 記号の (u, v) の部分（定義） -/
noncomputable def cH (r w : ℝ × ℝ → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ × ℝ → ℝ :=
  ![![![du w, fz, fz, fz], ![fz, fz, fz, fz], ![fz, fz, fA r w, fz], ![fz, fz, fz, fA r w]],
    ![![fz, fz, fz, fz], ![fz, dv w, fz, fz], ![fz, fz, fB r w, fz], ![fz, fz, fz, fB r w]],
    ![![fz, fz, fC r, fz], ![fz, fz, fD r, fz], ![fC r, fD r, fz, fz], ![fz, fz, fz, fun _ => -1]],
    ![![fz, fz, fz, fC r], ![fz, fz, fz, fD r], ![fz, fz, fz, fun _ => 1], ![fC r, fD r, fun _ => 1, fz]]]

/-- Christoffel 記号の θ の部分（定義） -/
noncomputable def cK : Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ :=
  ![![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, kss]],
    ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, kss]],
    ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, ksc]],
    ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, kct], ![k1, k1, kct, k1]]]

set_option maxHeartbeats 0 in
/-- 定理（重）：Christoffel 記号の 64 成分。仮定：r, ω は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem chr_null {r w : ℝ × ℝ → ℝ} {x : X4} (hr : DifferentiableAt ℝ r (uv x)) (hw : DifferentiableAt ℝ w (uv x))
    (hr0 : r (uv x) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ a b c, chr (gm r w) (gi r w) a b c x = sep (cH r w a b c) (cK a b c) x := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  unfold chr sep
  simp only [gm_pd hr hw hs]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, gi, gH, gHu, gHv, gK, gKd, cH, cK, fz, k1, kss, ksc, kct, dss, nO, rr2, fA, fB, fC, fD,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-! ### Christoffel 記号の微分 -/

/-- ∂_u(r r_v/Ω)（定義） -/
noncomputable def dAu (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du r p * dv r p + r p * dv (du r) p - r p * dv r p * du w p) * (Om w p)⁻¹

/-- ∂_v(r r_v/Ω)（定義） -/
noncomputable def dAv (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dv r p * dv r p + r p * dv (dv r) p - r p * dv r p * dv w p) * (Om w p)⁻¹

/-- ∂_u(r r_u/Ω)（定義） -/
noncomputable def dBu (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du r p * du r p + r p * du (du r) p - r p * du r p * du w p) * (Om w p)⁻¹

/-- ∂_v(r r_u/Ω)（定義） -/
noncomputable def dBv (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dv r p * du r p + r p * dv (du r) p - r p * du r p * dv w p) * (Om w p)⁻¹

/-- ∂_u(r_u/r)（定義） -/
noncomputable def dCu (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := du (du r) p * (r p)⁻¹ - du r p * du r p * (r p ^ 2)⁻¹

/-- ∂_v(r_u/r)（定義） -/
noncomputable def dCv (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dv (du r) p * (r p)⁻¹ - du r p * dv r p * (r p ^ 2)⁻¹

/-- ∂_u(r_v/r)（定義） -/
noncomputable def dDu (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dv (du r) p * (r p)⁻¹ - du r p * dv r p * (r p ^ 2)⁻¹

/-- ∂_v(r_v/r)（定義） -/
noncomputable def dDv (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dv (dv r) p * (r p)⁻¹ - dv r p * dv r p * (r p ^ 2)⁻¹

/-- `cH` の ∂_u の値（定義） -/
noncomputable def cHu (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![du (du w) p, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, dAu r w p, 0], ![0, 0, 0, dAu r w p]],
    ![![0, 0, 0, 0], ![0, dv (du w) p, 0, 0], ![0, 0, dBu r w p, 0], ![0, 0, 0, dBu r w p]],
    ![![0, 0, dCu r p, 0], ![0, 0, dDu r p, 0], ![dCu r p, dDu r p, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, dCu r p], ![0, 0, 0, dDu r p], ![0, 0, 0, 0], ![dCu r p, dDu r p, 0, 0]]]

/-- `cH` の ∂_v の値（定義） -/
noncomputable def cHv (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![dv (du w) p, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, dAv r w p, 0], ![0, 0, 0, dAv r w p]],
    ![![0, 0, 0, 0], ![0, dv (dv w) p, 0, 0], ![0, 0, dBv r w p, 0], ![0, 0, 0, dBv r w p]],
    ![![0, 0, dCv r p, 0], ![0, 0, dDv r p, 0], ![dCv r p, dDv r p, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, dCv r p], ![0, 0, 0, dDv r p], ![0, 0, 0, 0], ![dCv r p, dDv r p, 0, 0]]]

/-- `cK` の微分の値（定義） -/
noncomputable def cKd (θ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, dss θ]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, dss θ]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, dsc θ]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, dct θ], ![0, 0, dct θ, 0]]]

variable {U : Set (ℝ × ℝ)}

/-- 補題（軽）：C² 級の関数の 2 階までの `D1` -/
theorem jet_D1 (hU : IsOpen U) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    D1 f p (du f p) (dv f p) ∧ D1 (du f) p (du (du f) p) (dv (du f) p) ∧ D1 (dv f) p (dv (du f) p) (dv (dv f) p) :=
  ⟨D1.of_diff (diff_C1 hU (hf.of_le (by norm_num)) hp), D1.of_diff (diff_C1 hU (du_C1 hU hf) hp),
    (D1.of_diff (diff_C1 hU (dv_C1 hU hf) hp)).congr (dudv_symm hU hf hp) rfl⟩

/-- 補題（重）：`cH` の実際の偏微分。仮定：r, ω は開集合 U で C² 級、U の点で r ≠ 0 -/
theorem cH_D1 (hU : IsOpen U) {r w : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) {p : ℝ × ℝ} (hp : p ∈ U)
    (hr0 : r p ≠ 0) : ∀ a b c, D1 (cH r w a b c) p (cHu r w p a b c) (cHv r w p a b c) := by
  have hO : Om w p ≠ 0 := (Om_pos w p).ne'
  obtain ⟨r0, ru, rv⟩ := jet_D1 hU hr hp
  obtain ⟨w0, hWu, hWv⟩ := jet_D1 hU hw hp
  have iO := (Om_D1 w0.1).inv hO
  have ir := r0.inv hr0
  have hz := fz_D1 p
  have hm : D1 (fun _ : ℝ × ℝ => (-1 : ℝ)) p 0 0 := D1.const (-1) p
  have ho : D1 (fun _ : ℝ × ℝ => (1 : ℝ)) p 0 0 := D1.const 1 p
  have hA : D1 (fA r w) p (dAu r w p) (dAv r w p) := ((r0.mul rv).mul iO).congr
    (by
      unfold dAu
      field_simp
      ring1)
    (by
      unfold dAv
      field_simp
      ring1)
  have hB : D1 (fB r w) p (dBu r w p) (dBv r w p) := ((r0.mul ru).mul iO).congr
    (by
      unfold dBu
      field_simp
      ring1)
    (by
      unfold dBv
      field_simp
      ring1)
  have hC : D1 (fC r) p (dCu r p) (dCv r p) := (ru.mul ir).congr
    (by
      unfold dCu
      ring1)
    (by
      unfold dCv
      ring1)
  have hD : D1 (fD r) p (dDu r p) (dDv r p) := (rv.mul ir).congr
    (by
      unfold dDu
      ring1)
    (by
      unfold dDv
      ring1)
  exact all4
      (all4 (all4 hWu hz hz hz)
        (all4 hz hz hz hz)
        (all4 hz hz hA hz)
        (all4 hz hz hz hA))
      (all4 (all4 hz hz hz hz)
        (all4 hz hWv hz hz)
        (all4 hz hz hB hz)
        (all4 hz hz hz hB))
      (all4 (all4 hz hz hC hz)
        (all4 hz hz hD hz)
        (all4 hC hD hz hz)
        (all4 hz hz hz hm))
      (all4 (all4 hz hz hz hC)
        (all4 hz hz hz hD)
        (all4 hz hz hz ho)
        (all4 hC hD ho hz))

/-- 補題（中）：`cK` の実際の微分。仮定：sin θ ≠ 0 -/
theorem cK_has {θ : ℝ} (hs : Real.sin θ ≠ 0) : ∀ a b c, HasDerivAt (cK a b c) (cKd θ a b c) θ := by
  obtain ⟨h1, hss, hsc, hct⟩ := k_has hs
  exact all4
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 hss))
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 hss))
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 hsc))
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 hct)
        (all4 h1 h1 hct h1))

/-- 補題（中）：(u, v) ∈ U、sin θ ≠ 0 の点は開集合 -/
theorem near (hU : IsOpen U) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) :
    ∀ᶠ y in 𝓝 x, uv y ∈ U ∧ Real.sin (y 2) ≠ 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, uv y ∈ U := uv_cont.continuousAt.eventually_mem (hU.mem_nhds hx)
  have c : Continuous fun y : X4 => Real.sin (y 2) := Real.continuous_sin.comp (continuous_apply 2)
  have h2 : ∀ᶠ y in 𝓝 x, Real.sin (y 2) ≠ 0 := c.continuousAt.eventually_ne hs
  exact h1.and h2

/-- 補題（中）：近くで h(u, v)·k(θ) に等しい関数の偏微分 -/
theorem pd_of_sep {F : X4 → ℝ} {h : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {x : X4} {a b k' : ℝ} (e : F =ᶠ[𝓝 x] sep h k)
    (hh : D1 h (uv x) a b) (hk : HasDerivAt k k' (x 2)) (μ : Fin 4) :
    pd μ F x = (![a * k (x 2), b * k (x 2), h (uv x) * k', 0] : Fin 4 → ℝ) μ := by
  have h1 : pd μ F x = pd μ (sep h k) x := by
    unfold pd
    rw [e.fderiv_eq]
  rw [h1]
  exact (pd_sep hh hk).2 μ

/-- 定理（重）：Christoffel 記号の実際の偏微分。仮定：r, ω は開集合 U で C² 級、U で r ≠ 0、(u, v) ∈ U、sin θ ≠ 0 -/
theorem chr_pd (hU : IsOpen U) {r w : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U)
    (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) (e a b c : Fin 4) :
    pd e (chr (gm r w) (gi r w) a b c) x
      = (![cHu r w (uv x) a b c * cK a b c (x 2), cHv r w (uv x) a b c * cK a b c (x 2),
          cH r w a b c (uv x) * cKd (x 2) a b c, 0] : Fin 4 → ℝ) e := by
  refine pd_of_sep ?_ (cH_D1 hU hr hw hx (hr0 _ hx) a b c) (cK_has hs a b c) e
  filter_upwards [near hU hx hs] with y hy
  exact chr_null (diff_C1 hU (hr.of_le (by norm_num)) hy.1) (diff_C1 hU (hw.of_le (by norm_num)) hy.1) (hr0 _ hy.1) hy.2 a b c

/-! ### Ricci テンソルと Einstein テンソル -/

/-- R_uu の値（定義） -/
noncomputable def R00 (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -2 * (du (du r) p - du w p * du r p) / r p

/-- R_vv の値（定義） -/
noncomputable def R11 (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -2 * (dv (dv r) p - dv w p * dv r p) / r p

/-- R_uv の値（定義） -/
noncomputable def R01 (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -dv (du w) p - 2 * dv (du r) p / r p

/-- R_θθ の値（定義） -/
noncomputable def R22 (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 + 2 * (r p * dv (du r) p + du r p * dv r p) / Om w p

/-- Ricci テンソルの表（定義） -/
noncomputable def ricT (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![R00 r w p, R01 r w p, 0, 0], ![R01 r w p, R11 r w p, 0, 0], ![0, 0, R22 r w p, 0], ![0, 0, 0, R22 r w p * Real.sin θ ^ 2]]

set_option maxHeartbeats 0 in
/-- 定理（重）：Ricci テンソルの 16 成分。仮定は `chr_pd` と同じ -/
theorem ric_null (hU : IsOpen U) {r w : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U)
    (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) :
    ∀ b d, ric (gm r w) (gi r w) b d x = ricT r w (uv x) (x 2) b d := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  have h0 : r (uv x) ≠ 0 := hr0 _ hx
  have cv := chr_null (diff_C1 hU (hr.of_le (by norm_num)) hx) (diff_C1 hU (hw.of_le (by norm_num)) hx) h0 hs
  unfold ric
  simp only [cv, chr_pd hU hr hw hr0 hx hs, sep]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, cH, cHu, cHv, cK, cKd, ricT, fz, k1, kss, ksc, kct, dss, dsc, dct, fA, fB, fC, fD, dAu, dAv,
      dBu, dBv, dCu, dCv, dDu, dDv, R00, R01, R11, R22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero, sub_self]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-- Einstein テンソルの表（定義）：G_uu, G_uv, G_vv, G_θθ, G_φφ -/
noncomputable def einT (r w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-2 * (du (du r) p - du w p * du r p) / r p, (2 * r p * dv (du r) p + 2 * du r p * dv r p + Om w p) / r p ^ 2, 0, 0],
    ![(2 * r p * dv (du r) p + 2 * du r p * dv r p + Om w p) / r p ^ 2, -2 * (dv (dv r) p - dv w p * dv r p) / r p, 0, 0],
    ![0, 0, -(r p * (r p * dv (du w) p + 2 * dv (du r) p)) / Om w p, 0],
    ![0, 0, 0, -(r p * (r p * dv (du w) p + 2 * dv (du r) p)) / Om w p * Real.sin θ ^ 2]]

set_option maxHeartbeats 0 in
/-- 定理（重）：計量 −2e^ω du dv + r²dΩ² の Einstein テンソルの 16 成分。仮定は `chr_pd` と同じ -/
theorem ein_null (hU : IsOpen U) {r w : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U)
    (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) :
    ∀ b d, ein (gm r w) (gi r w) b d x = einT r w (uv x) (x 2) b d := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  have h0 : r (uv x) ≠ 0 := hr0 _ hx
  unfold ein
  simp only [ric_null hU hr hw hr0 hx hs]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, ricT, einT, gi, gm, R00, R01, R11, R22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero, sub_self]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

end CFT.EYMD
