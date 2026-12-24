/-
  XV.27（3）：磁気の ansatz A = W τ₁dθ + W sin θ τ₂dφ + cos θ τ₃dφ（W = W(u, v)）の Yang–Mills の側。

  計量は −2e^ω du dv + r²dΩ²（`EYMDCurvature`）。ゲージ場の成分は `CFT.YMAnsatz.ymA`（座標の順は (u, v, θ, φ)）。
    F^a_ij = ∂_iA^a_j − ∂_jA^a_i + ε_abc A^b_iA^c_j（`fs`、実際の偏微分）
    (D_mF^{mn})^a = ∂_mF^{a mn} + Γ^m_mk F^{a kn} + Γ^n_mk F^{a mk} + ε_abc A^b_mF^{c mn}（`divF`、Γ は計量から計算した `chr`）
  結果：
  * 応力（`ymT_null`、g² 倍）：T_uu = 2W_u²/r²、T_vv = 2W_v²/r²、T_uv = Ω(1 − W²)²/(2r⁴)、T_θθ = (1 − W²)²/(2r²)、T_φφ = sin²θT_θθ。
  * 発散（`divF_null`、12 成分）：(D_mF^{mθ})¹ = sin θ (D_mF^{mφ})² = W(1 − W²)/r⁴ − 2W_uv/(Ωr²)、ほかは 0。
-/
import CFT.Spherical.EYMDCurvature
import CFT.Quantum.YangMillsAnsatzStress

namespace CFT.EYMD -- Yang–Mills の側（XV.27、鍵 K2）

open Real Set Filter Topology CFT.YMAnsatz

/-- ゲージ場の成分 A^a_i（定義、`YMAnsatz.ymA` に W(u, v)、sin θ、cos θ を入れたもの） -/
noncomputable def gA (W : ℝ × ℝ → ℝ) (x : X4) : Fin 3 → Fin 4 → ℝ := ymA (W (uv x)) (Real.sin (x 2)) (Real.cos (x 2))

/-- 場の強さ F^a_ij = ∂_iA^a_j − ∂_jA^a_i + Σ ε_abc A^b_iA^c_j（定義、実際の偏微分） -/
noncomputable def fs (W : ℝ × ℝ → ℝ) (x : X4) (a : Fin 3) (i j : Fin 4) : ℝ :=
  pd i (fun y => gA W y a j) x - pd j (fun y => gA W y a i) x + ∑ b, ∑ d, eps a b d * gA W x b i * gA W x d j

/-- 添字を上げた場の強さ F^{a mn}（定義） -/
noncomputable def fup (r w W : ℝ × ℝ → ℝ) (a : Fin 3) (m n : Fin 4) (x : X4) : ℝ :=
  ∑ i, ∑ j, gi r w x m i * gi r w x n j * fs W x a i j

/-- 共変な発散 (D_mF^{mn})^a（定義、Christoffel 記号は計量から計算した `chr`） -/
noncomputable def divF (r w W : ℝ × ℝ → ℝ) (a : Fin 3) (n : Fin 4) (x : X4) : ℝ :=
  ∑ m, (pd m (fup r w W a m n) x + ∑ k, (chr (gm r w) (gi r w) m m k x * fup r w W a k n x
      + chr (gm r w) (gi r w) n m k x * fup r w W a m k x))
    + ∑ b, ∑ d, ∑ m, eps a b d * gA W x b m * fup r w W d m n x

/-! ### 場の強さ -/

/-- 補題（中）：ゲージ場の成分の偏微分は表 `ymdA`。仮定：W は (u, v) で微分可能 -/
theorem gA_pd {W : ℝ × ℝ → ℝ} {x : X4} (hW : DifferentiableAt ℝ W (uv x)) (i : Fin 4) (a : Fin 3) (j : Fin 4) :
    pd i (fun y => gA W y a j) x
      = ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i a j := by
  have hk1 : HasDerivAt k1 0 (x 2) := hasDerivAt_const _ 1
  have w0 := D1.of_diff hW
  have o0 : D1 (fun _ : ℝ × ℝ => (1 : ℝ)) (uv x) 0 0 := D1.const 1 _
  have z : ∀ i, pd i (fun _ : X4 => (0 : ℝ)) x = 0 := fun i => by
    unfold pd
    rw [fderiv_const_apply]
    rfl
  have p1 : ∀ i, pd i (fun y : X4 => W (uv y)) x = (![du W (uv x), dv W (uv x), 0, 0] : Fin 4 → ℝ) i := (pd_uv w0).2
  have e2 : (fun y : X4 => W (uv y) * Real.sin (y 2)) =ᶠ[𝓝 x] sep W Real.sin := Eventually.of_forall fun y => rfl
  have p2 := pd_of_sep e2 w0 (Real.hasDerivAt_sin (x 2))
  have e3 : (fun y : X4 => Real.cos (y 2)) =ᶠ[𝓝 x] sep (fun _ => 1) Real.cos := Eventually.of_forall fun y => (one_mul _).symm
  have p3 := pd_of_sep e3 o0 (Real.hasDerivAt_cos (x 2))
  have q1 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 0 2
      = (![du W (uv x), dv W (uv x), 0, 0] : Fin 4 → ℝ) i := all4 rfl rfl rfl rfl
  have q2 : ∀ i, (![du W (uv x) * Real.sin (x 2), dv W (uv x) * Real.sin (x 2), W (uv x) * Real.cos (x 2), 0] : Fin 4 → ℝ) i
      = ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 1 3 := all4 rfl rfl rfl rfl
  have q3 : ∀ i, (![0 * Real.cos (x 2), 0 * Real.cos (x 2), 1 * -Real.sin (x 2), 0] : Fin 4 → ℝ) i
      = ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 2 3 :=
    all4 (zero_mul _) (zero_mul _) (one_mul _) rfl
  have y0 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 0 0 = 0 := all4 rfl rfl rfl rfl
  have y1 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 0 1 = 0 := all4 rfl rfl rfl rfl
  have y2 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 0 3 = 0 := all4 rfl rfl rfl rfl
  have y3 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 1 0 = 0 := all4 rfl rfl rfl rfl
  have y4 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 1 1 = 0 := all4 rfl rfl rfl rfl
  have y5 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 1 2 = 0 := all4 rfl rfl rfl rfl
  have y6 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 2 0 = 0 := all4 rfl rfl rfl rfl
  have y7 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 2 1 = 0 := all4 rfl rfl rfl rfl
  have y8 : ∀ i, ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i 2 2 = 0 := all4 rfl rfl rfl rfl
  have key : ∀ a j, pd i (fun y => gA W y a j) x
      = ymdA (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) (Real.cos (x 2)) i a j :=
    all3
      (all4 ((z i).trans (y0 i).symm) ((z i).trans (y1 i).symm) ((p1 i).trans (q1 i).symm) ((z i).trans (y2 i).symm))
      (all4 ((z i).trans (y3 i).symm) ((z i).trans (y4 i).symm) ((z i).trans (y5 i).symm) ((p2 i).trans (q2 i)))
      (all4 ((z i).trans (y6 i).symm) ((z i).trans (y7 i).symm) ((z i).trans (y8 i).symm) ((p3 i).trans (q3 i)))
  exact key a j

/-- 定理（中）：場の強さは表 `ymFt`（F¹_uθ = W_u、F³_θφ = −(1 − W²) sin θ など）。仮定：W は (u, v) で微分可能 -/
theorem fs_eq {W : ℝ × ℝ → ℝ} {x : X4} (hW : DifferentiableAt ℝ W (uv x)) (a : Fin 3) (i j : Fin 4) :
    fs W x a i j = ymFt (W (uv x)) (du W (uv x)) (dv W (uv x)) (Real.sin (x 2)) a i j := by
  rw [← ymF_eq _ _ _ _ (Real.cos (x 2))]
  unfold fs ymF
  rw [gA_pd hW, gA_pd hW]
  rfl

/-! ### 応力 -/

/-- Yang–Mills の応力の表（g² 倍、定義） -/
noncomputable def ymTt (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * du W p ^ 2 / r p ^ 2, Om w p * (1 - W p ^ 2) ^ 2 / (2 * r p ^ 4), 0, 0],
    ![Om w p * (1 - W p ^ 2) ^ 2 / (2 * r p ^ 4), 2 * dv W p ^ 2 / r p ^ 2, 0, 0],
    ![0, 0, (1 - W p ^ 2) ^ 2 / (2 * r p ^ 2), 0], ![0, 0, 0, (1 - W p ^ 2) ^ 2 / (2 * r p ^ 2) * Real.sin θ ^ 2]]

/-- F^a_ik F^a_j^k の表（定義） -/
noncomputable def ymKt (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * du W p ^ 2 / r p ^ 2, 2 * du W p * dv W p / r p ^ 2, 0, 0],
    ![2 * du W p * dv W p / r p ^ 2, 2 * dv W p ^ 2 / r p ^ 2, 0, 0],
    ![0, 0, (1 - W p ^ 2) ^ 2 / r p ^ 2 - 2 * du W p * dv W p / Om w p, 0],
    ![0, 0, 0, ((1 - W p ^ 2) ^ 2 / r p ^ 2 - 2 * du W p * dv W p / Om w p) * Real.sin θ ^ 2]]

set_option maxHeartbeats 0 in
/-- 計算（重）：F^a_ik F^a_j^k の 16 成分 -/
theorem ymK_null {r w W : ℝ × ℝ → ℝ} {x : X4} (hW : DifferentiableAt ℝ W (uv x)) (hr0 : r (uv x) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : ∀ i j, ymK (gi r w x) (fs W x) i j = ymKt r w W (uv x) (x 2) i j := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  unfold ymK
  simp only [fs_eq hW]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_three, gi, ymFt, ymKt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

set_option maxHeartbeats 0 in
/-- 定理（重）：Yang–Mills の応力（g² 倍）の 16 成分。仮定：W は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem ymT_null {r w W : ℝ × ℝ → ℝ} {x : X4} (hW : DifferentiableAt ℝ W (uv x)) (hr0 : r (uv x) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : ∀ i j, ymT (gm r w x) (gi r w x) (fs W x) i j = ymTt r w W (uv x) (x 2) i j := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  unfold ymT ymFsq
  simp only [ymK_null hW hr0 hs]
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, gi, gm, ymKt, ymTt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-! ### 添字を上げた場の強さ -/

/-- 符号を変えた関数（定義） -/
def gn (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -f q

/-- W_v/(Ωr²)（定義） -/
noncomputable def uV (r w W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := dv W q * (Om w q)⁻¹ * (r q * r q)⁻¹

/-- W_u/(Ωr²)（定義） -/
noncomputable def uU (r w W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := du W q * (Om w q)⁻¹ * (r q * r q)⁻¹

/-- (1 − W²)/r⁴（定義） -/
noncomputable def uQ (r W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := (1 - W q * W q) * (r q * r q * (r q * r q))⁻¹

/-- 1/sin θ（定義） -/
noncomputable def kin (θ : ℝ) : ℝ := (Real.sin θ)⁻¹

/-- 1/sin θ の微分の値（定義） -/
noncomputable def din (θ : ℝ) : ℝ := -(Real.sin θ ^ 2)⁻¹ * Real.cos θ

/-- F^{a mn} の (u, v) の部分（定義） -/
noncomputable def uH (r w W : ℝ × ℝ → ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ × ℝ → ℝ :=
  ![![![fz, fz, gn (uV r w W), fz], ![fz, fz, gn (uU r w W), fz], ![uV r w W, uU r w W, fz, fz], ![fz, fz, fz, fz]],
    ![![fz, fz, fz, gn (uV r w W)], ![fz, fz, fz, gn (uU r w W)], ![fz, fz, fz, fz], ![uV r w W, uU r w W, fz, fz]],
    ![![fz, fz, fz, fz], ![fz, fz, fz, fz], ![fz, fz, fz, gn (uQ r W)], ![fz, fz, uQ r W, fz]]]

/-- F^{a mn} の θ の部分（定義） -/
noncomputable def uK : Fin 3 → Fin 4 → Fin 4 → ℝ → ℝ :=
  ![![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, k1]],
    ![![k1, k1, k1, kin], ![k1, k1, k1, kin], ![k1, k1, k1, k1], ![kin, kin, k1, k1]],
    ![![k1, k1, k1, k1], ![k1, k1, k1, k1], ![k1, k1, k1, kin], ![k1, k1, kin, k1]]]

set_option maxHeartbeats 0 in
/-- 定理（重）：F^{a mn} の 48 成分。仮定：W は (u, v) で微分可能、r ≠ 0、sin θ ≠ 0 -/
theorem fup_eq {r w W : ℝ × ℝ → ℝ} {x : X4} (hW : DifferentiableAt ℝ W (uv x)) (hr0 : r (uv x) ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : ∀ a m n, fup r w W a m n x = sep (uH r w W a m n) (uK a m n) x := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  unfold fup sep
  simp only [fs_eq hW]
  refine all3 ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, gi, ymFt, uH, uK, fz, k1, kin, gn, uV, uU, uQ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

/-- ∂_u(W_v/(Ωr²))（定義） -/
noncomputable def dVu (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dv (du W) p - dv W p * du w p - 2 * dv W p * du r p * (r p)⁻¹) * (Om w p)⁻¹ * (r p * r p)⁻¹

/-- ∂_v(W_v/(Ωr²))（定義） -/
noncomputable def dVv (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dv (dv W) p - dv W p * dv w p - 2 * dv W p * dv r p * (r p)⁻¹) * (Om w p)⁻¹ * (r p * r p)⁻¹

/-- ∂_u(W_u/(Ωr²))（定義） -/
noncomputable def dUu (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du (du W) p - du W p * du w p - 2 * du W p * du r p * (r p)⁻¹) * (Om w p)⁻¹ * (r p * r p)⁻¹

/-- ∂_v(W_u/(Ωr²))（定義） -/
noncomputable def dUv (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dv (du W) p - du W p * dv w p - 2 * du W p * dv r p * (r p)⁻¹) * (Om w p)⁻¹ * (r p * r p)⁻¹

/-- ∂_u((1 − W²)/r⁴)（定義） -/
noncomputable def dQu (r W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-2 * W p * du W p - 4 * (1 - W p * W p) * du r p * (r p)⁻¹) * (r p * r p * (r p * r p))⁻¹

/-- ∂_v((1 − W²)/r⁴)（定義） -/
noncomputable def dQv (r W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-2 * W p * dv W p - 4 * (1 - W p * W p) * dv r p * (r p)⁻¹) * (r p * r p * (r p * r p))⁻¹

/-- `uH` の ∂_u の値（定義） -/
noncomputable def uHu (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, -dVu r w W p, 0], ![0, 0, -dUu r w W p, 0], ![dVu r w W p, dUu r w W p, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, -dVu r w W p], ![0, 0, 0, -dUu r w W p], ![0, 0, 0, 0], ![dVu r w W p, dUu r w W p, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -dQu r W p], ![0, 0, dQu r W p, 0]]]

/-- `uH` の ∂_v の値（定義） -/
noncomputable def uHv (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, -dVv r w W p, 0], ![0, 0, -dUv r w W p, 0], ![dVv r w W p, dUv r w W p, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, -dVv r w W p], ![0, 0, 0, -dUv r w W p], ![0, 0, 0, 0], ![dVv r w W p, dUv r w W p, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -dQv r W p], ![0, 0, dQv r W p, 0]]]

/-- `uK` の微分の値（定義） -/
noncomputable def uKd (θ : ℝ) : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, din θ], ![0, 0, 0, din θ], ![0, 0, 0, 0], ![din θ, din θ, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, din θ], ![0, 0, din θ, 0]]]

variable {U : Set (ℝ × ℝ)}

/-- 補題（軽）：符号を変えた関数の微分 -/
theorem gn_D1 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (h : D1 f p a b) : D1 (gn f) p (-a) (-b) :=
  D1.of_has h.1.hasFDerivAt.neg (congrArg Neg.neg h.2.1) (congrArg Neg.neg h.2.2)

/-- 補題（重）：`uH` の実際の偏微分。仮定：r, ω, W は開集合 U で C² 級、r ≠ 0 -/
theorem uH_D1 (hU : IsOpen U) {r w W : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) (hW : ContDiffOn ℝ 2 W U)
    {p : ℝ × ℝ} (hp : p ∈ U) (hr0 : r p ≠ 0) :
    ∀ a m n, D1 (uH r w W a m n) p (uHu r w W p a m n) (uHv r w W p a m n) := by
  have hO : Om w p ≠ 0 := (Om_pos w p).ne'
  obtain ⟨r0, -, -⟩ := jet_D1 hU hr hp
  obtain ⟨w0, -, -⟩ := jet_D1 hU hw hp
  obtain ⟨W0, Wu, Wv⟩ := jet_D1 hU hW hp
  have iO := (Om_D1 w0.1).inv hO
  have r2 := r0.mul r0
  have r20 : r p * r p ≠ 0 := mul_ne_zero hr0 hr0
  have i2 := r2.inv r20
  have i4 := (r2.mul r2).inv (mul_ne_zero r20 r20)
  have o1 : D1 (fun _ : ℝ × ℝ => (1 : ℝ)) p 0 0 := D1.const 1 p
  have hz := fz_D1 p
  have hV : D1 (uV r w W) p (dVu r w W p) (dVv r w W p) := ((Wv.mul iO).mul i2).congr
    (by
      unfold dVu
      field_simp
      ring1)
    (by
      unfold dVv
      field_simp
      ring1)
  have hU1 : D1 (uU r w W) p (dUu r w W p) (dUv r w W p) := ((Wu.mul iO).mul i2).congr
    (by
      unfold dUu
      field_simp
      ring1)
    (by
      unfold dUv
      field_simp
      ring1)
  have hQ : D1 (uQ r W) p (dQu r W p) (dQv r W p) := ((o1.sub (W0.mul W0)).mul i4).congr
    (by
      unfold dQu
      field_simp
      ring1)
    (by
      unfold dQv
      field_simp
      ring1)
  have nV := gn_D1 hV
  have nU := gn_D1 hU1
  have nQ := gn_D1 hQ
  exact all3
      (all4 (all4 hz hz nV hz)
        (all4 hz hz nU hz)
        (all4 hV hU1 hz hz)
        (all4 hz hz hz hz))
      (all4 (all4 hz hz hz nV)
        (all4 hz hz hz nU)
        (all4 hz hz hz hz)
        (all4 hV hU1 hz hz))
      (all4 (all4 hz hz hz hz)
        (all4 hz hz hz hz)
        (all4 hz hz hz nQ)
        (all4 hz hz hQ hz))

/-- 補題（中）：`uK` の実際の微分。仮定：sin θ ≠ 0 -/
theorem uK_has {θ : ℝ} (hs : Real.sin θ ≠ 0) : ∀ a m n, HasDerivAt (uK a m n) (uKd θ a m n) θ := by
  have h1 : HasDerivAt k1 0 θ := hasDerivAt_const θ 1
  have hin : HasDerivAt kin (din θ) θ := (hasDerivAt_inv hs).comp θ (Real.hasDerivAt_sin θ)
  exact all3
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1))
      (all4 (all4 h1 h1 h1 hin)
        (all4 h1 h1 h1 hin)
        (all4 h1 h1 h1 h1)
        (all4 hin hin h1 h1))
      (all4 (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 h1)
        (all4 h1 h1 h1 hin)
        (all4 h1 h1 hin h1))

/-- 定理（重）：F^{a mn} の実際の偏微分。仮定：r, ω, W は開集合 U で C² 級、U で r ≠ 0、(u, v) ∈ U、sin θ ≠ 0 -/
theorem fup_pd (hU : IsOpen U) {r w W : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) (hW : ContDiffOn ℝ 2 W U)
    (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) (e : Fin 4) (a : Fin 3) (m n : Fin 4) :
    pd e (fup r w W a m n) x
      = (![uHu r w W (uv x) a m n * uK a m n (x 2), uHv r w W (uv x) a m n * uK a m n (x 2),
          uH r w W a m n (uv x) * uKd (x 2) a m n, 0] : Fin 4 → ℝ) e := by
  refine pd_of_sep ?_ (uH_D1 hU hr hw hW hx (hr0 _ hx) a m n) (uK_has hs a m n) e
  filter_upwards [near hU hx hs] with y hy
  exact fup_eq (diff_C1 hU (hW.of_le (by norm_num)) hy.1) (hr0 _ hy.1) hy.2 a m n

/-- 発散の W 方向の成分 W(1 − W²)/r⁴ − 2W_uv/(Ωr²)（定義） -/
noncomputable def ymE (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  W p * (1 - W p ^ 2) / r p ^ 4 - 2 * dv (du W) p / (Om w p * r p ^ 2)

/-- 発散の表（定義） -/
noncomputable def divT (r w W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![0, 0, ymE r w W p, 0], ![0, 0, 0, ymE r w W p / Real.sin θ], ![0, 0, 0, 0]]

set_option maxHeartbeats 0 in
/-- 定理（重）：Yang–Mills 方程式の左辺 (D_mF^{mn})^a の 12 成分。仮定は `fup_pd` と同じ -/
theorem divF_null (hU : IsOpen U) {r w W : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r U) (hw : ContDiffOn ℝ 2 w U) (hW : ContDiffOn ℝ 2 W U)
    (hr0 : ∀ q ∈ U, r q ≠ 0) {x : X4} (hx : uv x ∈ U) (hs : Real.sin (x 2) ≠ 0) :
    ∀ a n, divF r w W a n x = divT r w W (uv x) (x 2) a n := by
  have hO : Om w (uv x) ≠ 0 := (Om_pos w _).ne'
  have h0 : r (uv x) ≠ 0 := hr0 _ hx
  have cv := chr_null (diff_C1 hU (hr.of_le (by norm_num)) hx) (diff_C1 hU (hw.of_le (by norm_num)) hx) h0 hs
  have fv := fup_eq (r := r) (w := w) (diff_C1 hU (hW.of_le (by norm_num)) hx) h0 hs
  unfold divF
  simp only [cv, fv, fup_pd hU hr hw hW hr0 hx hs, sep, gA]
  refine all3 ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    (simp only [Fin.sum_univ_four, Fin.sum_univ_three, cH, cK, uH, uHu, uHv, uK, uKd, ymA, eps, divT, ymE, fz, k1, kss, ksc, kct,
      kin, din, gn, fA, fB, fC, fD, uV, uU, uQ, dVu, dVv, dUu, dUv, dQu, dQv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero, sub_self]) <;>
    first | (field_simp; ring1) | (field_simp; done) | ring1

end CFT.EYMD
