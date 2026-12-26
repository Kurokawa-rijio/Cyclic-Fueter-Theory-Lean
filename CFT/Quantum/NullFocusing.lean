/-
  IX.31：焦点を結ぶ定理を、4 次元の計量から導く。

  計量 ds² = −2e^f du dv + h_AB dx^A dx^B（f, h は (u, v, x¹, x²) の関数、h は正定値）で、v = 一定の面をつくる光の束 ∂_u を考える。
  * ∂_u は測地線の方向で、Γ^u_uu = f_u、ほかの Γ^c_uu = 0（`geodesic_uu`）。だから dλ = e^f du の λ がアフィン助変数。
  * 膨張率 θ = ½ tr(h⁻¹h_λ) = ½ e^{−f} tr(h⁻¹h_u)（定義 `expan`）は dθ/du = −e^{−f}(R_uu + ¼ tr((h⁻¹h_u)²))（`expan_deriv`）。
  * h が正定値なら tr(X²) ≥ ½(tr X)²（X = h⁻¹h_u、`trace_sq_le`）。R_uu ≥ 0 なら dθ/dλ ≤ −½θ²。
  * だから θ < 0 の点から、滑らかで h が正定値のまま進めるアフィンの長さは −2/θ より短い（`ix31_focusing`）。
  * R_uu ≥ 0 で、手前では h が正定値なら、断面がつぶれる点（det h = 0）に近づくと θ → −∞（`ix31_diverge`・`ix31_nec_diverge`）。
    つぶれが必ず起きるとは述べない（滑らかさが先に切れることもある）。
  * Einstein 方程式（宇宙定数つき）と T_uu ≥ 0 から同じ長さの上限（`ix31_nec`）。Yang–Mills の応力では、断面が正定値なら T_uu ≥ 0（`ix31_eym`）。
  * 縮む波面 h = (1 − u)²δ では θ = −2/(1 − u)、R_uu = 0（`flat_cone_sharp`）。
  範囲：ずれのない 2+2 の計量で、v = 一定の面の生成線の束（ねじれ 0）。共役点・最大化・大域的な不完全性は述べない。
  f, h の C² は、u の線の全体で仮定する。
-/
import CFT.Quantum.NullSplitRaychaudhuri
import CFT.Foundations.ShootingLevel

namespace CFT.NullSplit

set_option maxHeartbeats 1000000

open CFT.DiagonalMetricCurvature CFT.YMAnsatz Real Set Filter Topology

/-- 断面の行列式 pt − s²（定義） -/
def secD (p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := p y * t y - s y ^ 2
/-- 断面の逆行列の成分（定義） -/
noncomputable def iP (p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := t y / secD p s t y
/-- 断面の逆行列の成分（定義） -/
noncomputable def iM (p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := -s y / secD p s t y
/-- 断面の逆行列の成分（定義） -/
noncomputable def iT (p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ := p y / secD p s t y

/-- 計量の逆行列の場（定義） -/
noncomputable def invG (f p s t : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  nullGi f (iP p s t) (iM p s t) (iT p s t)

/-- `invG` は逆行列（補題・軽） -/
theorem invG_inv (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (hD : secD p s t y ≠ 0) (i j : Fin 4) :
    ∑ k, nullG f p s t y i k * invG f p s t y k j = if i = j then 1 else 0 := by
  refine nullGi_inv f p s t _ _ _ y ?_ ?_ ?_ ?_ i j <;> simp only [iP, iM, iT]
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]
    unfold secD
    ring
  · ring
  · ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD]
    unfold secD
    ring

/-- 光の束 ∂_u の膨張率 θ = ½ e^{−f} tr(h⁻¹h_u)（定義） -/
noncomputable def expan (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  exp (-f y) * trU p s t (iP p s t) (iM p s t) (iT p s t) y / 2

/-- 計算（中）：∂_u の方向の Christoffel 記号。Γ^u_uu = f_u、ほかは 0 -/
theorem geodesic_uu (f p s t P M T : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : DifferentiableAt ℝ (fun τ => f (Function.update x 0 τ)) (x 0)) :
    (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).chr2 0 0 0 = pd 0 f x ∧
    (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).chr2 1 0 0 = 0 ∧
    (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).chr2 2 0 0 = 0 ∧
    (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).chr2 3 0 0 = 0 := by
  have hdg : ∀ c a b, (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).dg c a b
      = blk (pd c (fun y => -exp (f y)) x) (pd c p x) (pd c s x) (pd c t x) a b :=
    fun c a b => pd_blk c (fun y => -exp (f y)) p s t x a b
  have hg : ∀ a b, (fieldJet (nullG f p s t) (nullGi f P M T) (nullG_symm f p s t) x).ginv a b
      = blk (-exp (-f x)) (P x) (M x) (T x) a b := fun _ _ => rfl
  have hE : pd 0 (fun y => -exp (f y)) x = -(exp (f x) * pd 0 f x) := by
    have h := (hf.hasDerivAt.exp).neg.deriv
    rw [line_self] at h
    exact h
  have hEE : exp (-f x) * exp (f x) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, hdg, hg, Fin.sum_univ_four,
      blk_00, blk_01, blk_02, blk_03, blk_10, blk_11, blk_12, blk_13, blk_20, blk_21, blk_22, blk_23, blk_30, blk_31, blk_32, blk_33,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_div, hE]
  linear_combination pd 0 f x * hEE

/-- 計算（中）：正定値な逆行列 [[P, M], [M, T]] と対称な [[a, b], [b, c]] について (tr X)² ≤ 2 tr(X²) -/
theorem trace_sq_le {P M T : ℝ} (hP : 0 < P) (hD : 0 < P * T - M ^ 2) (a b c : ℝ) :
    (P * a + 2 * (M * b) + T * c) ^ 2
      ≤ 2 * ((P * a + M * b) ^ 2 + 2 * ((P * b + M * c) * (M * a + T * b)) + (M * b + T * c) ^ 2) := by
  have e : P ^ 2 * (2 * ((P * a + M * b) ^ 2 + 2 * ((P * b + M * c) * (M * a + T * b)) + (M * b + T * c) ^ 2)
      - (P * a + 2 * (M * b) + T * c) ^ 2)
      = (P ^ 2 * a + 2 * P * M * b + M ^ 2 * c - (P * T - M ^ 2) * c) ^ 2 + 4 * (P * T - M ^ 2) * (P * b + M * c) ^ 2 := by ring
  have h : 0 ≤ P ^ 2 * (2 * ((P * a + M * b) ^ 2 + 2 * ((P * b + M * c) * (M * a + T * b)) + (M * b + T * c) ^ 2)
      - (P * a + 2 * (M * b) + T * c) ^ 2) := by
    rw [e]
    positivity
  have := nonneg_of_mul_nonneg_right h (by positivity : 0 < P ^ 2)
  linarith

/-- 逆行列も正定値（補題・軽） -/
theorem inv_pos_def (p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (hp : 0 < p y) (hD : 0 < secD p s t y) :
    0 < iP p s t y ∧ 0 < iP p s t y * iT p s t y - iM p s t y ^ 2 := by
  have ht : 0 < t y := by
    have h : 0 < p y * t y := by
      unfold secD at hD
      linarith [sq_nonneg (s y)]
    exact pos_of_mul_pos_right h hp.le
  refine ⟨div_pos ht hD, ?_⟩
  have e : iP p s t y * iT p s t y - iM p s t y ^ 2 = 1 / secD p s t y := by
    have h0 := hD.ne'
    have h1 : t y * p y - s y ^ 2 = secD p s t y := by unfold secD; ring
    unfold iP iT iM
    rw [div_mul_div_comm, div_pow, neg_sq, ← sq, ← sub_div, h1, sq, div_mul_eq_div_div, div_self h0]
  rw [e]
  exact one_div_pos.2 hD

/-- Raychaudhuri の式（定理・重）：dθ/du = −e^{−f}(R_uu + ¼ tr((h⁻¹h_u)²))。
    仮定：u の線の上で f, h は C²、点で断面の行列式は 0 でない -/
theorem expan_deriv (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (u : ℝ)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hD : secD p s t (Function.update x 0 u) ≠ 0) :
    HasDerivAt (fun τ => expan f p s t (Function.update x 0 τ))
      (-(exp (-f (Function.update x 0 u)) * (ricF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0
        + 1 / 4 * trU2 p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u)))) u := by
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have df := hf.differentiable one
  have dp := hp.differentiable one
  have ds := hs.differentiable one
  have dt := ht.differentiable one
  have dD : DifferentiableAt ℝ (fun τ => secD p s t (Function.update x 0 τ)) u :=
    ((dp u).mul (dt u)).sub ((ds u).pow 2)
  have dP : DifferentiableAt ℝ (fun τ => iP p s t (Function.update x 0 τ)) u := (dt u).div dD hD
  have dM : DifferentiableAt ℝ (fun τ => iM p s t (Function.update x 0 τ)) u := (ds u).neg.div dD hD
  have dT : DifferentiableAt ℝ (fun τ => iT p s t (Function.update x 0 τ)) u := (dp u).div dD hD
  have dtr : DifferentiableAt ℝ (fun τ => trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 τ)) u := by
    have e : (fun τ => trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 τ))
        = fun τ => iP p s t (Function.update x 0 τ) * deriv (fun σ => p (Function.update x 0 σ)) τ
          + 2 * (iM p s t (Function.update x 0 τ) * deriv (fun σ => s (Function.update x 0 σ)) τ)
          + iT p s t (Function.update x 0 τ) * deriv (fun σ => t (Function.update x 0 σ)) τ := by
      funext τ
      simp only [trU, pd_line]
    rw [e]
    exact ((dP.mul (diff_deriv hp u)).add ((dM.mul (diff_deriv hs u)).const_mul 2)).add (dT.mul (diff_deriv ht u))
  have R := ricci_uu f p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u)
    (by simp only [Function.update_idem, Function.update_self]; exact df u)
    (by simp only [Function.update_idem, Function.update_self]; exact dP)
    (by simp only [Function.update_idem, Function.update_self]; exact dM)
    (by simp only [Function.update_idem, Function.update_self]; exact dT)
    (by simp only [Function.update_idem]; exact hp) (by simp only [Function.update_idem]; exact hs)
    (by simp only [Function.update_idem]; exact ht)
  rw [pd_line, pd_line] at R
  refine (((df u).hasDerivAt.neg.exp.mul dtr.hasDerivAt).div_const 2).congr_deriv ?_
  have R' : ricF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0 = _ := R
  rw [R']
  ring

/-- 焦点（定理・中）：θ′ ≤ −½Eθ²、λ′ = E ≥ 0、θ(0) < 0 なら λ(U) − λ(0) < −2/θ(0)、θ は θ(0) 以下のまま -/
theorem focus_affine {θ θ' E lam : ℝ → ℝ} {U : ℝ} (hU : 0 ≤ U) (hθ : ∀ u ∈ Icc 0 U, HasDerivAt θ (θ' u) u)
    (hl : ∀ u ∈ Icc 0 U, HasDerivAt lam (E u) u) (hE : ∀ u ∈ Icc 0 U, 0 ≤ E u)
    (h : ∀ u ∈ Icc 0 U, θ' u ≤ -(1 / 2 * E u * θ u ^ 2)) (h0 : θ 0 < 0) :
    lam U - lam 0 < -2 / θ 0 ∧ ∀ u ∈ Icc 0 U, θ u ≤ θ 0 := by
  have h1 : ∀ u ∈ Icc 0 U, θ u ≤ θ 0 := by
    have hm := CFT.Shooting.mono_Icc (f := fun u => -θ u) (f' := fun u => -θ' u) (fun u hu => (hθ u hu).neg) fun u hu => by
      have a1 := h u hu
      have a2 : 0 ≤ 1 / 2 * E u * θ u ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (hE u hu)) (sq_nonneg _)
      beta_reduce
      linarith
    intro u hu
    have a : -θ 0 ≤ -θ u := hm (left_mem_Icc.2 hU) hu hu.1
    linarith
  refine ⟨?_, h1⟩
  have hn : ∀ u ∈ Icc 0 U, θ u < 0 := fun u hu => (h1 u hu).trans_lt h0
  have hm := CFT.Shooting.mono_Icc (f := fun u => (θ u)⁻¹ - lam u / 2) (f' := fun u => -θ' u / θ u ^ 2 - E u / 2)
    (fun u hu => ((hθ u hu).inv (hn u hu).ne).sub ((hl u hu).div_const 2)) fun u hu => by
      have hq : 0 < θ u ^ 2 := sq_pos_of_neg (hn u hu)
      have a : E u / 2 ≤ -θ' u / θ u ^ 2 := by
        rw [le_div_iff₀ hq]
        linarith [h u hu]
      beta_reduce
      linarith
  have k : (θ 0)⁻¹ - lam 0 / 2 ≤ (θ U)⁻¹ - lam U / 2 := hm (left_mem_Icc.2 hU) (right_mem_Icc.2 hU) hU
  have k1 : (θ U)⁻¹ < 0 := inv_lt_zero.2 (hn U (right_mem_Icc.2 hU))
  have e : -2 / θ 0 = -2 * (θ 0)⁻¹ := div_eq_mul_inv _ _
  rw [e]
  linarith

/-- 見出し IX.31（定理・重）。計量 −2e^f du dv + h_AB dx^A dx^B の上の光の束 ∂_u が、x を通る線で θ(0) < 0、R_uu ≥ 0 なら、
    f, h が滑らかで h が正定値のまま進めるアフィンの長さ λ(U) − λ(0)（dλ = e^f du）は −2/θ(0) より短い -/
theorem ix31_focusing (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hpos : ∀ u ∈ Icc 0 U, 0 < p (Function.update x 0 u) ∧ 0 < secD p s t (Function.update x 0 u)) {lam : ℝ → ℝ}
    (hl : ∀ u ∈ Icc 0 U, HasDerivAt lam (exp (f (Function.update x 0 u))) u)
    (hR : ∀ u ∈ Icc 0 U, 0 ≤ ricF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0)
    (h0 : expan f p s t (Function.update x 0 0) < 0) :
    lam U - lam 0 < -2 / expan f p s t (Function.update x 0 0) ∧
      ∀ u ∈ Icc 0 U, expan f p s t (Function.update x 0 u) ≤ expan f p s t (Function.update x 0 0) := by
  refine focus_affine (θ := fun u => expan f p s t (Function.update x 0 u)) hU
    (fun u hu => expan_deriv f p s t x u hf hp hs ht (hpos u hu).2.ne') hl (fun u _ => (exp_pos _).le) (fun u hu => ?_) h0
  set y := Function.update x 0 u with hy
  obtain ⟨a1, a2⟩ := inv_pos_def p s t y (hpos u hu).1 (hpos u hu).2
  have k : trU p s t (iP p s t) (iM p s t) (iT p s t) y ^ 2 ≤ 2 * trU2 p s t (iP p s t) (iM p s t) (iT p s t) y :=
    trace_sq_le a1 a2 (pd 0 p y) (pd 0 s y) (pd 0 t y)
  have hEE : exp (f y) * exp (-f y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e : 1 / 2 * exp (f y) * expan f p s t y ^ 2
      = exp (-f y) * (1 / 8 * trU p s t (iP p s t) (iM p s t) (iT p s t) y ^ 2) := by
    unfold expan
    linear_combination (1 / 8 * exp (-f y) * trU p s t (iP p s t) (iM p s t) (iT p s t) y ^ 2) * hEE
  beta_reduce
  rw [e]
  refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  linarith [hR u hu]

/-- 断面がつぶれると θ → −∞（定理・重）。u < U で h は正定値、R_uu ≥ 0、u = U で det h = 0 なら、u → U で θ → −∞ -/
theorem ix31_diverge (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) {U : ℝ} (hU : 0 < U)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hpos : ∀ u ∈ Ico 0 U, 0 < p (Function.update x 0 u) ∧ 0 < secD p s t (Function.update x 0 u))
    (hend : secD p s t (Function.update x 0 U) = 0)
    (hR : ∀ u ∈ Ico 0 U, 0 ≤ ricF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0) :
    Tendsto (fun u => expan f p s t (Function.update x 0 u)) (𝓝[<] U) atBot := by
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have df := hf.differentiable one
  have dp := hp.differentiable one
  have ds := hs.differentiable one
  have dt := ht.differentiable one
  -- θ は減少
  have anti : ∀ a ∈ Ico 0 U, ∀ b ∈ Ico 0 U, a ≤ b →
      expan f p s t (Function.update x 0 b) ≤ expan f p s t (Function.update x 0 a) := by
    intro a ha b hb hab
    have hm := CFT.Shooting.mono_Icc (a := a) (b := b) (f := fun u => -expan f p s t (Function.update x 0 u))
      (fun u hu => (expan_deriv f p s t x u hf hp hs ht (hpos u ⟨ha.1.trans hu.1, hu.2.trans_lt hb.2⟩).2.ne').neg) fun u hu => by
        have hu' : u ∈ Ico 0 U := ⟨ha.1.trans hu.1, hu.2.trans_lt hb.2⟩
        obtain ⟨a1, a2⟩ := inv_pos_def p s t _ (hpos u hu').1 (hpos u hu').2
        have k : trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u) ^ 2
            ≤ 2 * trU2 p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u) := trace_sq_le a1 a2 _ _ _
        have k2 := sq_nonneg (trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u))
        beta_reduce
        rw [neg_neg]
        refine mul_nonneg (exp_pos _).le ?_
        linarith [hR u hu']
    have h : -expan f p s t (Function.update x 0 a) ≤ -expan f p s t (Function.update x 0 b) :=
      hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    linarith
  -- 下に有界でない
  have unb : ∀ c : ℝ, ∃ u ∈ Ico 0 U, expan f p s t (Function.update x 0 u) < c := by
    intro c
    by_contra hno
    push_neg at hno
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U)).exists_bound_of_continuousOn
      (f := fun u => exp (f (Function.update x 0 u))) (Real.continuous_exp.comp hf.continuous).continuousOn
    have hM' : ∀ u ∈ Ico 0 U, exp (f (Function.update x 0 u)) ≤ M := fun u hu => (le_abs_self _).trans (hM u ⟨hu.1, hu.2.le⟩)
    set C := 2 * (M * |c|) with hC
    have dD : ∀ u ∈ Ico 0 U, HasDerivAt (fun τ => secD p s t (Function.update x 0 τ))
        (trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u) * secD p s t (Function.update x 0 u)) u := by
      intro u hu
      have hD := (hpos u hu).2.ne'
      refine (((dp u).hasDerivAt.mul (dt u).hasDerivAt).sub ((ds u).hasDerivAt.pow 2)).congr_deriv ?_
      simp only [trU, pd_line, iP, iM, iT]
      generalize deriv (fun σ => p (Function.update x 0 σ)) u = p'
      generalize deriv (fun σ => s (Function.update x 0 σ)) u = s'
      generalize deriv (fun σ => t (Function.update x 0 σ)) u = t'
      generalize secD p s t (Function.update x 0 u) = D at hD
      field_simp
      ring
    have dex : ∀ u : ℝ, HasDerivAt (fun τ => exp (C * τ)) (exp (C * u) * (C * 1)) u := fun u => ((hasDerivAt_id' u).const_mul C).exp
    have low : ∀ w ∈ Ico 0 U, secD p s t (Function.update x 0 0) ≤ secD p s t (Function.update x 0 w) * exp (C * w) := by
      intro w hw
      have hm := CFT.Shooting.mono_Icc (a := 0) (b := w) (f := fun u => secD p s t (Function.update x 0 u) * exp (C * u))
        (fun u hu => (dD u ⟨hu.1, hu.2.trans_lt hw.2⟩).mul (dex u)) fun u hu => by
          have hu' : u ∈ Ico 0 U := ⟨hu.1, hu.2.trans_lt hw.2⟩
          have hEE : exp (f (Function.update x 0 u)) * exp (-f (Function.update x 0 u)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
          have e : trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u)
              = 2 * (exp (f (Function.update x 0 u)) * expan f p s t (Function.update x 0 u)) := by
            unfold expan
            linear_combination (-trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u)) * hEE
          have b1 : -|c| ≤ expan f p s t (Function.update x 0 u) := (neg_abs_le c).trans (hno u hu')
          have b2 := mul_le_mul_of_nonneg_left b1 (exp_pos (f (Function.update x 0 u))).le
          have b3 := mul_le_mul_of_nonneg_right (hM' u hu') (abs_nonneg c)
          have b4 : 0 ≤ trU p s t (iP p s t) (iM p s t) (iT p s t) (Function.update x 0 u) + C := by
            rw [e, hC]
            linarith
          have b5 := mul_nonneg (mul_nonneg (hpos u hu').2.le (exp_pos (C * u)).le) b4
          beta_reduce
          linarith
      have h := hm (left_mem_Icc.2 hw.1) (right_mem_Icc.2 hw.1) hw.1
      beta_reduce at h
      rwa [mul_zero, exp_zero, mul_one] at h
    have cont : Continuous fun u => secD p s t (Function.update x 0 u) * exp (C * u) :=
      ((hp.continuous.mul ht.continuous).sub (hs.continuous.pow 2)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have lim : Tendsto (fun u => secD p s t (Function.update x 0 u) * exp (C * u)) (𝓝[<] U)
        (𝓝 (secD p s t (Function.update x 0 U) * exp (C * U))) := (cont.tendsto U).mono_left nhdsWithin_le_nhds
    have h := ge_of_tendsto lim (by
      filter_upwards [Ioo_mem_nhdsWithin_Iio' hU] with w hw
      exact low w ⟨hw.1.le, hw.2⟩)
    rw [hend, zero_mul] at h
    exact absurd h (not_le.2 (hpos 0 ⟨le_rfl, hU⟩).2)
  refine tendsto_atBot.2 fun c => ?_
  obtain ⟨u, hu, hc⟩ := unb c
  filter_upwards [Ioo_mem_nhdsWithin_Iio' hu.2] with w hw
  exact (anti u hu w ⟨hu.1.trans hw.1.le, hw.2⟩ hw.1.le).trans hc.le

/-- Einstein 方程式 G + Λg = κT の uu 成分と T_uu ≥ 0（κ ≥ 0、Λ は任意）から R_uu ≥ 0（定理・軽） -/
theorem ric_uu_nonneg (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) {κ Lc Tuu : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ Tuu)
    (h : einF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) y 0 0 + Lc * nullG f p s t y 0 0 = κ * Tuu) :
    0 ≤ ricF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) y 0 0 := by
  have g0 : nullG f p s t y 0 0 = 0 := rfl
  rw [einF_eq, g0, mul_zero, mul_zero, zero_mul, sub_zero, add_zero] at h
  rw [h]
  exact mul_nonneg hκ hT

/-- 見出し IX.31、エネルギー条件の形（定理・重）。Einstein 方程式 G + Λg = κT（κ ≥ 0、Λ は任意）と、光の方向のエネルギー条件 T_uu ≥ 0 から、
    θ(0) < 0 の束が正則で h が正定値のまま進めるアフィンの長さは −2/θ(0) より短い -/
theorem ix31_nec (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hpos : ∀ u ∈ Icc 0 U, 0 < p (Function.update x 0 u) ∧ 0 < secD p s t (Function.update x 0 u)) {lam : ℝ → ℝ}
    (hl : ∀ u ∈ Icc 0 U, HasDerivAt lam (exp (f (Function.update x 0 u))) u) {κ Lc : ℝ} (hκ : 0 ≤ κ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hT : ∀ u ∈ Icc 0 U, 0 ≤ T (Function.update x 0 u) 0 0)
    (hE : ∀ u ∈ Icc 0 U, einF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0
      + Lc * nullG f p s t (Function.update x 0 u) 0 0 = κ * T (Function.update x 0 u) 0 0)
    (h0 : expan f p s t (Function.update x 0 0) < 0) :
    lam U - lam 0 < -2 / expan f p s t (Function.update x 0 0) :=
  (ix31_focusing f p s t x hU hf hp hs ht hpos hl (fun u hu => ric_uu_nonneg f p s t _ hκ (hT u hu) (hE u hu)) h0).1

/-- 見出し IX.31、断面がつぶれる点（定理・重）。Einstein 方程式 G + Λg = κT（κ ≥ 0、Λ は任意）と T_uu ≥ 0 のもとで、
    u < U で h が正定値、u = U で det h = 0 なら、u → U で θ → −∞ -/
theorem ix31_nec_diverge (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) {U : ℝ} (hU : 0 < U)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hpos : ∀ u ∈ Ico 0 U, 0 < p (Function.update x 0 u) ∧ 0 < secD p s t (Function.update x 0 u))
    (hend : secD p s t (Function.update x 0 U) = 0) {κ Lc : ℝ} (hκ : 0 ≤ κ)
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hT : ∀ u ∈ Ico 0 U, 0 ≤ T (Function.update x 0 u) 0 0)
    (hE : ∀ u ∈ Ico 0 U, einF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0
      + Lc * nullG f p s t (Function.update x 0 u) 0 0 = κ * T (Function.update x 0 u) 0 0) :
    Tendsto (fun u => expan f p s t (Function.update x 0 u)) (𝓝[<] U) atBot :=
  ix31_diverge f p s t x hU hf hp hs ht hpos hend fun u hu => ric_uu_nonneg f p s t _ hκ (hT u hu) (hE u hu)

/-- Yang–Mills の場の応力は T_uu ≥ 0（定理・中）。仮定：断面は正定値、F_uu = 0 -/
theorem ymT_uu_pos (f p s t : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (hp : 0 < p y) (hD : 0 < secD p s t y)
    (F : Fin 3 → Fin 4 → Fin 4 → ℝ) (hF : ∀ a, F a 0 0 = 0) : 0 ≤ ymT (nullG f p s t y) (invG f p s t y) F 0 0 := by
  obtain ⟨a1, a2⟩ := inv_pos_def p s t y hp hD
  unfold invG
  rw [ymT_uu _ _ _ _ _ _ _ _ _ hF]
  refine Finset.sum_nonneg fun a _ => ?_
  have e : iP p s t y * (iP p s t y * F a 0 2 ^ 2 + 2 * iM p s t y * F a 0 2 * F a 0 3 + iT p s t y * F a 0 3 ^ 2)
      = (iP p s t y * F a 0 2 + iM p s t y * F a 0 3) ^ 2 + (iP p s t y * iT p s t y - iM p s t y ^ 2) * F a 0 3 ^ 2 := by ring
  refine nonneg_of_mul_nonneg_right ?_ a1
  rw [e]
  positivity

/-- 見出し IX.31、Einstein–Yang–Mills の場合（定理・重）。Einstein 方程式 G + Λg = κT の uu 成分（κ ≥ 0、宇宙定数 Λ は任意、
    T は Yang–Mills の応力）を使う。エネルギー条件は仮定せず、`ymT_uu_pos` から出す。
    `ymT` は応力の g² 倍で、κ に 1/g² を含む。F は 3 成分（SU(2)） -/
theorem ix31_eym (f p s t : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ContDiff ℝ 2 fun τ => f (Function.update x 0 τ)) (hp : ContDiff ℝ 2 fun τ => p (Function.update x 0 τ))
    (hs : ContDiff ℝ 2 fun τ => s (Function.update x 0 τ)) (ht : ContDiff ℝ 2 fun τ => t (Function.update x 0 τ))
    (hpos : ∀ u ∈ Icc 0 U, 0 < p (Function.update x 0 u) ∧ 0 < secD p s t (Function.update x 0 u)) {lam : ℝ → ℝ}
    (hl : ∀ u ∈ Icc 0 U, HasDerivAt lam (exp (f (Function.update x 0 u))) u) {κ Lc : ℝ} (hκ : 0 ≤ κ)
    (F : (Fin 4 → ℝ) → Fin 3 → Fin 4 → Fin 4 → ℝ) (hF : ∀ y a, F y a 0 0 = 0)
    (hE : ∀ u ∈ Icc 0 U, einF (nullG f p s t) (invG f p s t) (nullG_symm f p s t) (Function.update x 0 u) 0 0
      + Lc * nullG f p s t (Function.update x 0 u) 0 0
        = κ * ymT (nullG f p s t (Function.update x 0 u)) (invG f p s t (Function.update x 0 u)) (F (Function.update x 0 u)) 0 0)
    (h0 : expan f p s t (Function.update x 0 0) < 0) :
    lam U - lam 0 < -2 / expan f p s t (Function.update x 0 0) :=
  ix31_nec f p s t x hU hf hp hs ht hpos hl hκ (fun y => ymT (nullG f p s t y) (invG f p s t y) (F y))
    (fun u hu => ymT_uu_pos f p s t _ (hpos u hu).1 (hpos u hu).2 _ (hF _)) hE h0

/-- 例（定理・中）：縮む波面 −2du dv + (1 − u)²(dx² + dy²)。u < 1 で h は正定値、θ = −2/(1 − u)、R_uu = 0。
    θ(0) = −2 で、`ix31_focusing` の限界の長さは 1 -/
theorem flat_cone_sharp {u : ℝ} (hu : u < 1) :
    let p : (Fin 4 → ℝ) → ℝ := fun y => (1 - y 0) ^ 2
    let z : (Fin 4 → ℝ) → ℝ := fun _ => 0
    0 < p (Function.update 0 0 u) ∧ 0 < secD p z p (Function.update 0 0 u) ∧
    expan z p z p (Function.update 0 0 u) = -2 / (1 - u) ∧
    ricF (nullG z p z p) (invG z p z p) (nullG_symm z p z p) (Function.update 0 0 u) 0 0 = 0 := by
  intro p z
  have h1 : 0 < 1 - u := sub_pos.2 hu
  have ep : ∀ τ : ℝ, p (Function.update (0 : Fin 4 → ℝ) 0 τ) = (1 - τ) ^ 2 := fun τ => by
    simp only [p, Function.update_self]
  have eD : ∀ τ : ℝ, secD p z p (Function.update (0 : Fin 4 → ℝ) 0 τ) = (1 - τ) ^ 4 := fun τ => by
    unfold secD
    rw [ep]
    ring
  have dp : ∀ τ : ℝ, pd 0 p (Function.update (0 : Fin 4 → ℝ) 0 τ) = -2 * (1 - τ) := fun τ => by
    rw [pd_line, funext ep]
    exact ((((hasDerivAt_id' τ).const_sub 1).pow 2).congr_deriv (by push_cast; ring)).deriv
  have dz : ∀ y, pd 0 z y = 0 := fun y => pd_const 0 0 y
  have eθ : ∀ τ : ℝ, τ < 1 → expan z p z p (Function.update (0 : Fin 4 → ℝ) 0 τ) = -2 / (1 - τ) := fun τ hτ => by
    have h2 : (1 - τ) ≠ 0 := (sub_pos.2 hτ).ne'
    unfold expan trU iP iM iT
    rw [dp, dz, eD, ep]
    simp only [z, neg_zero, exp_zero]
    field_simp
    ring
  have cz : ContDiff ℝ 2 fun τ : ℝ => z (Function.update (0 : Fin 4 → ℝ) 0 τ) := contDiff_const
  have cp : ContDiff ℝ 2 fun τ : ℝ => p (Function.update (0 : Fin 4 → ℝ) 0 τ) := by
    rw [funext ep]
    exact (contDiff_const.sub contDiff_id).pow 2
  have hD0 : 0 < secD p z p (Function.update (0 : Fin 4 → ℝ) 0 u) := by
    rw [eD]
    positivity
  refine ⟨by rw [ep]; positivity, hD0, eθ u hu, ?_⟩
  have k1 := expan_deriv z p z p 0 u cz cp cz cp hD0.ne'
  have k2 : HasDerivAt (fun τ : ℝ => expan z p z p (Function.update (0 : Fin 4 → ℝ) 0 τ)) (-2 / (1 - u) ^ 2) u := by
    have k3 : HasDerivAt (fun τ : ℝ => -2 / (1 - τ)) (-2 / (1 - u) ^ 2) u :=
      ((hasDerivAt_const u (-2 : ℝ)).div ((hasDerivAt_id' u).const_sub 1) h1.ne').congr_deriv (by ring)
    refine k3.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu] with τ hτ
    exact eθ τ hτ
  have k := k1.unique k2
  have e2 : trU2 p z p (iP p z p) (iM p z p) (iT p z p) (Function.update (0 : Fin 4 → ℝ) 0 u) = 8 / (1 - u) ^ 2 := by
    unfold trU2 iP iM iT
    rw [dp, dz, eD, ep]
    simp only [z]
    field_simp
    ring
  have e3 : exp (-z (Function.update (0 : Fin 4 → ℝ) 0 u)) = 1 := by simp only [z, neg_zero, exp_zero]
  rw [e2, e3, one_mul] at k
  have e4 : 1 / 4 * (8 / (1 - u) ^ 2) = 2 / (1 - u) ^ 2 := by ring
  have e5 : -2 / (1 - u) ^ 2 = -(2 / (1 - u) ^ 2) := by ring
  rw [e4, e5] at k
  linarith

end CFT.NullSplit
