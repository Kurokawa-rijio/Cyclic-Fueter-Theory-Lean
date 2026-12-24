/-
  XV.27（1）：球対称な EYM–Dirac 系の縮約に使う微分の道具。

  4 次元の座標は x = (u, v, θ, φ)（`X4`）。場は (u, v) の関数で、4 次元の成分は h(u, v)·k(θ) の形（`sep`）になる。
    ∂_μ = `pd μ`（実際の偏微分）、∂_u = `du`、∂_v = `dv`（(u, v) の関数の実際の偏微分）
  * `D1 h p a b`：h は p で微分可能で、∂_u h = a、∂_v h = b。積・合成・逆数の規則。
  * `pd_sep`：∂_μ(h(u, v) k(θ)) = (h_u k, h_v k, h k′, 0)。
  * `dudv_symm`：C² 級なら ∂_u∂_v h = ∂_v∂_u h。
-/
import CFT.Quantum.SphericalJetRealization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.EYMD -- 球対称な EYM–Dirac 系の縮約（微分の道具）（XV.27、鍵 K2）

open Real Set Filter Topology

/-- 4 次元の座標の空間 (u, v, θ, φ) -/
abbrev X4 := Fin 4 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 座標による偏微分 ∂_μ（定義、実際の微分） -/
noncomputable def pd (μ : Fin 4) (f : X4 → E) (x : X4) : E := fderiv ℝ f x (Pi.single μ 1)

/-- ∂_u（定義、(u, v) の関数の実際の偏微分） -/
noncomputable def du (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ f p (1, 0)

/-- ∂_v（定義、(u, v) の関数の実際の偏微分） -/
noncomputable def dv (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ f p (0, 1)

/-- 点 x の (u, v) 座標（定義） -/
def uv (x : X4) : ℝ × ℝ := (x 0, x 1)

/-- `uv` を連続線形写像とみたもの（定義） -/
noncomputable def uvL : X4 →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)

/-- 補題（軽）：Fin 4 の場合分け -/
theorem all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ μ, P μ := by
  intro μ
  fin_cases μ
  exacts [h0, h1, h2, h3]

/-- 補題（軽）：Fin 3 の場合分け -/
theorem all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ μ, P μ := by
  intro μ
  fin_cases μ
  exacts [h0, h1, h2]

/-- 補題（軽）：`uv` の微分は `uvL` -/
theorem uv_has (x : X4) : HasFDerivAt uv uvL x := by
  have h : HasFDerivAt (fun y : X4 => uvL y) uvL x := uvL.hasFDerivAt
  exact h

/-- 補題（軽）：`uv` は連続 -/
theorem uv_cont : Continuous uv := by
  have h : Continuous (fun y : X4 => uvL y) := uvL.continuous
  exact h

/-- 補題（軽）：座標の単位ベクトルの (u, v) 成分 -/
theorem uvL_single : uvL (Pi.single 0 1) = (1, 0) ∧ uvL (Pi.single 1 1) = (0, 1) ∧ uvL (Pi.single 2 1) = 0 ∧
    uvL (Pi.single 3 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [uvL, Pi.single_apply]

/-! ### 1 次の微分の組 -/

/-- h は p で微分可能で、∂_u h = a、∂_v h = b（定義） -/
def D1 (h : ℝ × ℝ → E) (p : ℝ × ℝ) (a b : E) : Prop := DifferentiableAt ℝ h p ∧ du h p = a ∧ dv h p = b

/-- 補題（軽）：微分可能な関数の `D1` -/
theorem D1.of_diff {h : ℝ × ℝ → E} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p) : D1 h p (du h p) (dv h p) := ⟨hh, rfl, rfl⟩

/-- 補題（軽）：微分の値の書き換え -/
theorem D1.congr {h : ℝ × ℝ → E} {p : ℝ × ℝ} {a b a' b' : E} (hh : D1 h p a b) (ha : a = a') (hb : b = b') : D1 h p a' b' :=
  ⟨hh.1, hh.2.1.trans ha, hh.2.2.trans hb⟩

/-- 補題（軽）：近くで等しい関数の `D1` -/
theorem D1.congr_fun {h h' : ℝ × ℝ → E} {p : ℝ × ℝ} {a b : E} (hh : D1 h p a b) (e : h' =ᶠ[𝓝 p] h) : D1 h' p a b := by
  refine ⟨e.symm.differentiableAt_iff.mp hh.1, ?_, ?_⟩
  · show fderiv ℝ h' p (1, 0) = a
    rw [e.fderiv_eq]
    exact hh.2.1
  · show fderiv ℝ h' p (0, 1) = b
    rw [e.fderiv_eq]
    exact hh.2.2

/-- 補題（軽）：微分から `D1` を作る -/
theorem D1.of_has {h : ℝ × ℝ → E} {p : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] E} {a b : E} (hh : HasFDerivAt h L p) (ha : L (1, 0) = a)
    (hb : L (0, 1) = b) : D1 h p a b := by
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · show fderiv ℝ h p (1, 0) = a
    rw [hh.fderiv, ha]
  · show fderiv ℝ h p (0, 1) = b
    rw [hh.fderiv, hb]

/-- 補題（軽）：定数 -/
theorem D1.const (c : E) (p : ℝ × ℝ) : D1 (fun _ => c) p 0 0 := D1.of_has (hasFDerivAt_const c p) rfl rfl

/-- 補題（軽）：和 -/
theorem D1.add {f g : ℝ × ℝ → E} {p : ℝ × ℝ} {a b c d : E} (hf : D1 f p a b) (hg : D1 g p c d) :
    D1 (fun q => f q + g q) p (a + c) (b + d) := by
  refine D1.of_has (hf.1.hasFDerivAt.add hg.1.hasFDerivAt) ?_ ?_
  · rw [ContinuousLinearMap.add_apply]
    exact congrArg₂ HAdd.hAdd hf.2.1 hg.2.1
  · rw [ContinuousLinearMap.add_apply]
    exact congrArg₂ HAdd.hAdd hf.2.2 hg.2.2

/-- 補題（軽）：差 -/
theorem D1.sub {f g : ℝ × ℝ → E} {p : ℝ × ℝ} {a b c d : E} (hf : D1 f p a b) (hg : D1 g p c d) :
    D1 (fun q => f q - g q) p (a - c) (b - d) := by
  refine D1.of_has (hf.1.hasFDerivAt.sub hg.1.hasFDerivAt) ?_ ?_
  · rw [ContinuousLinearMap.sub_apply]
    exact congrArg₂ HSub.hSub hf.2.1 hg.2.1
  · rw [ContinuousLinearMap.sub_apply]
    exact congrArg₂ HSub.hSub hf.2.2 hg.2.2

/-- 補題（中）：実数倍 f(p)·g(p)（g は E に値をとる） -/
theorem D1.smul {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → E} {p : ℝ × ℝ} {a b : ℝ} {c d : E} (hf : D1 f p a b) (hg : D1 g p c d) :
    D1 (fun q => f q • g q) p (f p • c + a • g p) (f p • d + b • g p) := by
  have ha : fderiv ℝ f p (1, 0) = a := hf.2.1
  have hb : fderiv ℝ f p (0, 1) = b := hf.2.2
  have hc : fderiv ℝ g p (1, 0) = c := hg.2.1
  have hd : fderiv ℝ g p (0, 1) = d := hg.2.2
  refine D1.of_has (hf.1.hasFDerivAt.smul hg.1.hasFDerivAt) ?_ ?_
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ha, hc]
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, hb, hd]

/-- 補題（中）：積 -/
theorem D1.mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b c d : ℝ} (hf : D1 f p a b) (hg : D1 g p c d) :
    D1 (fun q => f q * g q) p (a * g p + f p * c) (b * g p + f p * d) := by
  have h := hf.smul hg
  exact h.congr (add_comm _ _) (add_comm _ _)

/-- 補題（中）：1 変数の関数との合成 -/
theorem D1.comp {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (hf : D1 f p a b) {k : ℝ → ℝ} {k' : ℝ} (hk : HasDerivAt k k' (f p)) :
    D1 (fun q => k (f q)) p (k' * a) (k' * b) := by
  have ha : fderiv ℝ f p (1, 0) = a := hf.2.1
  have hb : fderiv ℝ f p (0, 1) = b := hf.2.2
  have h : HasFDerivAt (fun q => k (f q)) (k' • fderiv ℝ f p) p := hk.comp_hasFDerivAt p hf.1.hasFDerivAt
  refine D1.of_has h ?_ ?_
  · rw [ContinuousLinearMap.smul_apply, ha, smul_eq_mul]
  · rw [ContinuousLinearMap.smul_apply, hb, smul_eq_mul]

/-- 補題（軽）：連続線形写像との合成 -/
theorem D1.clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → E} {p : ℝ × ℝ} {a b : E} (hf : D1 f p a b)
    (L : E →L[ℝ] F) : D1 (fun q => L (f q)) p (L a) (L b) := by
  have h : HasFDerivAt (fun q => L (f q)) (L.comp (fderiv ℝ f p)) p := L.hasFDerivAt.comp p hf.1.hasFDerivAt
  refine D1.of_has h ?_ ?_
  · rw [ContinuousLinearMap.comp_apply]
    exact congrArg L hf.2.1
  · rw [ContinuousLinearMap.comp_apply]
    exact congrArg L hf.2.2

/-- 補題（中）：逆数。仮定：f(p) ≠ 0 -/
theorem D1.inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (hf : D1 f p a b) (h0 : f p ≠ 0) :
    D1 (fun q => (f q)⁻¹) p (-(f p ^ 2)⁻¹ * a) (-(f p ^ 2)⁻¹ * b) := hf.comp (hasDerivAt_inv h0)

/-- 補題（軽）：指数関数 -/
theorem D1.exp {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (hf : D1 f p a b) :
    D1 (fun q => Real.exp (f q)) p (Real.exp (f p) * a) (Real.exp (f p) * b) := hf.comp (Real.hasDerivAt_exp (f p))

/-! ### 2 階微分 -/

variable {U : Set (ℝ × ℝ)}

/-- 補題（軽）：C¹ 級なら微分可能 -/
theorem diff_C1 (hU : IsOpen U) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 1 f U) {p : ℝ × ℝ} (hp : p ∈ U) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt le_rfl

/-- 補題（軽）：C² 級なら ∂_u は C¹ 級 -/
theorem du_C1 (hU : IsOpen U) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (du f) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- 補題（軽）：C² 級なら ∂_v は C¹ 級 -/
theorem dv_C1 (hU : IsOpen U) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (dv f) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- 補題（中）：混合偏微分の対称性 ∂_u∂_v f = ∂_v∂_u f。仮定：f は開集合 U の上で C² 級 -/
theorem dudv_symm (hU : IsOpen U) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    du (dv f) p = dv (du f) p := by
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := (hf.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := (hC1.differentiableAt le_rfl).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact (diff_C1 hU (hf.of_le (by norm_num)) hy).hasFDerivAt
  have hs := second_derivative_symmetric_of_eventually hev hd (1, 0) (0, 1)
  have key : ∀ a b : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q a) p b = fderiv ℝ (fderiv ℝ f) p b a := by
    intro a b
    have h1 := hd.clm_apply (hasFDerivAt_const a p)
    rw [h1.fderiv]
    simp
  show fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [key, key]
  exact hs

/-! ### 4 次元の関数 -/

/-- h(u, v)·k(θ)（定義） -/
def sep (h : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (x : X4) : ℝ := h (uv x) * k (x 2)

/-- 定理（中）：(u, v) だけの関数の 4 次元の偏微分 -/
theorem pd_uv {f : ℝ × ℝ → E} {x : X4} {a b : E} (hf : D1 f (uv x) a b) :
    DifferentiableAt ℝ (fun y => f (uv y)) x ∧
      ∀ μ, pd μ (fun y => f (uv y)) x = (![a, b, 0, 0] : Fin 4 → E) μ := by
  have H : HasFDerivAt (fun y => f (uv y)) ((fderiv ℝ f (uv x)).comp uvL) x := hf.1.hasFDerivAt.comp x (uv_has x)
  obtain ⟨s0, s1, s2, s3⟩ := uvL_single
  refine ⟨H.differentiableAt, all4 ?_ ?_ ?_ ?_⟩
  · unfold pd
    rw [H.fderiv, ContinuousLinearMap.comp_apply, s0]
    exact hf.2.1
  · unfold pd
    rw [H.fderiv, ContinuousLinearMap.comp_apply, s1]
    exact hf.2.2
  · unfold pd
    rw [H.fderiv, ContinuousLinearMap.comp_apply, s2, map_zero]
    rfl
  · unfold pd
    rw [H.fderiv, ContinuousLinearMap.comp_apply, s3, map_zero]
    rfl

/-- 定理（中）：∂_μ(h(u, v) k(θ)) = (h_u k, h_v k, h k′, 0) -/
theorem pd_sep {h : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {x : X4} {a b k' : ℝ} (hh : D1 h (uv x) a b) (hk : HasDerivAt k k' (x 2)) :
    DifferentiableAt ℝ (sep h k) x ∧
      ∀ μ, pd μ (sep h k) x = (![a * k (x 2), b * k (x 2), h (uv x) * k', 0] : Fin 4 → ℝ) μ := by
  obtain ⟨d1, p1⟩ := pd_uv hh
  have H2 : HasFDerivAt (fun y : X4 => k (y 2)) (k' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    hk.comp_hasFDerivAt x (hasFDerivAt_apply 2 x)
  have H : HasFDerivAt (sep h k) _ x := d1.hasFDerivAt.mul H2
  have e : ∀ μ, pd μ (sep h k) x = h (uv x) * (k' * (Pi.single μ (1 : ℝ) : X4) 2) + k (x 2) * pd μ (fun y => h (uv y)) x := by
    intro μ
    unfold pd
    rw [H.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine ⟨H.differentiableAt, all4 ?_ ?_ ?_ ?_⟩
  · rw [e, p1, Pi.single_eq_of_ne (by decide)]
    show h (uv x) * (k' * 0) + k (x 2) * a = a * k (x 2)
    ring1
  · rw [e, p1, Pi.single_eq_of_ne (by decide)]
    show h (uv x) * (k' * 0) + k (x 2) * b = b * k (x 2)
    ring1
  · rw [e, p1, Pi.single_eq_same]
    show h (uv x) * (k' * 1) + k (x 2) * 0 = h (uv x) * k'
    ring1
  · rw [e, p1, Pi.single_eq_of_ne (by decide)]
    show h (uv x) * (k' * 0) + k (x 2) * 0 = 0
    ring1

/-- 補題（中）：微分を座標の偏微分で展開する：Df(t) = Σ_μ t^μ ∂_μ f -/
theorem fderiv_expand (f : X4 → E) (x t : X4) : fderiv ℝ f x t = ∑ μ, t μ • pd μ f x := by
  have ht : t = ∑ μ, t μ • (Pi.single μ (1 : ℝ) : X4) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  conv_lhs => rw [ht]
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _

end CFT.EYMD
