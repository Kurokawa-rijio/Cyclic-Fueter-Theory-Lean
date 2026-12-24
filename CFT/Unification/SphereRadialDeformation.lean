/-
  単位球面の法線方向の変形（X.10-B）。

  X_ε(ω) = (1 + εf(ω))ω の誘導計量を、埋め込みの実際の微分から計算する。
  * 誘導計量 g_ε(u,v) = (1 + εf)²⟨u,v⟩ + ε² Df(u)Df(v)（`indMetric_eq`）
  * d/dε|₀ g_ε = 2f·g₀：一次では共形な変化（`hasDerivAt_indMetric`）
  * k = 1（f = ⟨c, ω⟩）は形を変えない：中心を εc にずらした単位球面の動径の関数の一次が f（`translated_sphere`）、
    計量の変化 2f g₀ は接ベクトル場 c − ⟨c,ω⟩ω に沿う Lie 微分の −1 倍（共形 Killing、`conformal_killing`）
  * k = 2（f = ⟨ω, Aω⟩）は楕円体 ⟨x,x⟩ − 2ε⟨x,Ax⟩ = 1 の動径の関数の一次（`ellipsoid_radius`）
-/
import CFT.Unification.SphereHarmonics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace CFT.SphereVar -- 球面の法線方向の変形（X.10-B）。

open Finset

section

variable {N : ℕ}

/-- 法線方向の変形 X_ε(x) = (1 + εf(x))x（定義。球面の上で使う） -/
noncomputable def radMap (f : V N → ℝ) (ε : ℝ) (x : V N) : V N := (1 + ε * f x) • x

/-- 誘導計量 g_ε(u,v) = ⟨DX_ε(ω)u, DX_ε(ω)v⟩（定義） -/
noncomputable def indMetric (f : V N → ℝ) (ε : ℝ) (ω u v : V N) : ℝ :=
  ip (fderiv ℝ (radMap f ε) ω u) (fderiv ℝ (radMap f ε) ω v)

/-- 補題（軽）：変形の速度は法線の方向で、大きさは f -/
theorem radMap_normal (f : V N → ℝ) (ω : V N) (ε : ℝ) : HasDerivAt (fun s => radMap f s ω) (f ω • ω) ε := by
  have h : HasDerivAt (fun s : ℝ => 1 + s * f ω) (f ω) ε := by
    simpa using ((hasDerivAt_id ε).mul_const (f ω)).const_add 1
  exact h.smul_const ω

/-- 補題（中）：埋め込みの微分 DX_ε(x)u = (1 + εf)u + ε Df(u) x -/
theorem fderiv_radMap {f : V N → ℝ} (hf : Differentiable ℝ f) (ε : ℝ) (x u : V N) :
    fderiv ℝ (radMap f ε) x u = (1 + ε * f x) • u + (ε * fderiv ℝ f x u) • x := by
  have h1 := (((hf x).hasFDerivAt.const_mul ε).const_add 1).smul (hasFDerivAt_id x)
  have h2 : fderiv ℝ (radMap f ε) x = _ := h1.fderiv
  rw [h2]
  simp [smul_smul]

/-- 補題（中）：DX_ε(ω)u は、球面の上の曲線 cos s·ω + sin s·u の像の速度である -/
theorem radMap_curve {f : V N → ℝ} (hf : Differentiable ℝ f) (ε : ℝ) (ω u : V N) :
    HasDerivAt (fun s : ℝ => radMap f ε (Real.cos s • ω + Real.sin s • u)) (fderiv ℝ (radMap f ε) ω u) 0 := by
  have hd : DifferentiableAt ℝ (radMap f ε) (Real.cos 0 • ω + Real.sin 0 • u) :=
    ((((hf _).const_mul ε).const_add 1).smul differentiableAt_id)
  have hc : HasDerivAt (fun s : ℝ => Real.cos s • ω + Real.sin s • u)
      (-Real.sin 0 • ω + Real.cos 0 • u) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const ω).add ((Real.hasDerivAt_sin 0).smul_const u)
  have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  simpa using h

/-- 補題（軽）：内積の線形性（左） -/
theorem ip_add_left (u v x : V N) : ip (u + v) x = ip u x + ip v x := inner_add_left _ _ _

/-- 補題（軽）：内積の線形性（左） -/
theorem ip_smul_left (u x : V N) (c : ℝ) : ip (c • u) x = c * ip u x := real_inner_smul_left _ _ _

/-- 補題（軽）：内積の線形性（右） -/
theorem ip_add_r (u x y : V N) : ip u (x + y) = ip u x + ip u y := inner_add_right _ _ _

/-- 補題（軽）：内積の線形性（右） -/
theorem ip_smul_r (u x : V N) (c : ℝ) : ip u (c • x) = c * ip u x := real_inner_smul_right _ _ _

/-- 補題（軽）：内積の対称性 -/
theorem ip_comm (u v : V N) : ip u v = ip v u := real_inner_comm _ _

/-- 定理（重）：誘導計量は g_ε = (1 + εf)²g₀ + ε² df⊗df -/
theorem indMetric_eq {f : V N → ℝ} (hf : Differentiable ℝ f) (ε : ℝ) {ω u v : V N} (hω : ‖ω‖ = 1)
    (hu : ip ω u = 0) (hv : ip ω v = 0) :
    indMetric f ε ω u v = (1 + ε * f ω) ^ 2 * ip u v + ε ^ 2 * (fderiv ℝ f ω u * fderiv ℝ f ω v) := by
  have hu' : ip u ω = 0 := by rw [ip_comm, hu]
  have h1 : ip ω ω = 1 := by rw [ip_self, hω, one_pow]
  unfold indMetric
  rw [fderiv_radMap hf, fderiv_radMap hf]
  simp only [ip_add_left, ip_add_r, ip_smul_left, ip_smul_r, hu', hv, h1]
  ring

/-- 定理（中）：一次では共形な変化 d/dε|₀ g_ε = 2f·g₀ -/
theorem hasDerivAt_indMetric {f : V N → ℝ} (hf : Differentiable ℝ f) {ω u v : V N} (hω : ‖ω‖ = 1)
    (hu : ip ω u = 0) (hv : ip ω v = 0) :
    HasDerivAt (fun ε => indMetric f ε ω u v) (2 * f ω * ip u v) 0 := by
  have h0 : (fun ε => indMetric f ε ω u v) = fun ε : ℝ =>
      (1 + ε * f ω) ^ 2 * ip u v + ε ^ 2 * (fderiv ℝ f ω u * fderiv ℝ f ω v) :=
    funext fun ε => indMetric_eq hf ε hω hu hv
  rw [h0]
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * f ω) (f ω) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f ω)).const_add 1
  have h2 := ((h1.pow 2).mul_const (ip u v)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (fderiv ℝ f ω u * fderiv ℝ f ω v))
  convert h2 using 1
  simp

/-- 中心を εc にずらした単位球面の動径の関数（定義） -/
noncomputable def transRad (c : V N) (ω : V N) (ε : ℝ) : ℝ :=
  ε * ip c ω + Real.sqrt (1 - ε ^ 2 * (‖c‖ ^ 2 - ip c ω ^ 2))

/-- 定理（重）：k = 1 は形を変えない。r_ε(ω)ω は中心 εc の単位球面の上にあり、r_ε = 1 + ε⟨c,ω⟩ + O(ε²) の一次の
    係数は f(ω) = ⟨c, ω⟩ である。 -/
theorem translated_sphere (c : V N) {ω : V N} (hω : ‖ω‖ = 1) :
    (∀ ε : ℝ, ε ^ 2 * ‖c‖ ^ 2 ≤ 1 → ‖transRad c ω ε • ω - ε • c‖ = 1)
      ∧ transRad c ω 0 = 1 ∧ HasDerivAt (transRad c ω) (ip c ω) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    have hp : 0 ≤ 1 - ε ^ 2 * (‖c‖ ^ 2 - ip c ω ^ 2) := by nlinarith [sq_nonneg (ε * ip c ω)]
    have hs := Real.sq_sqrt hp
    have hωc : @inner ℝ (V N) _ ω c = ip c ω := real_inner_comm _ _
    have h : ‖transRad c ω ε • ω - ε • c‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hωc, hω, mul_one,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      unfold transRad
      linear_combination hs
    have h1 : ‖transRad c ω ε • ω - ε • c‖ ^ 2 = 1 ^ 2 := by rw [h, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  · unfold transRad
    simp
  · have h1 : HasDerivAt (fun ε : ℝ => 1 - ε ^ 2 * (‖c‖ ^ 2 - ip c ω ^ 2)) 0 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖c‖ ^ 2 - ip c ω ^ 2)).const_sub 1
      convert this using 1
      simp
    have h2 := h1.sqrt (by simp)
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (ip c ω)).add h2
    convert h3 using 1
    simp

/-- 接ベクトル場 Y(x) = c − ⟨c,x⟩x（定義） -/
noncomputable def ckv (c x : V N) : V N := c - ip c x • x

/-- 定理（中）：k = 1 の計量の変化は微分同相による。Y = c − ⟨c,ω⟩ω は球面に接し、
    ⟨D_uY, v⟩ + ⟨u, D_vY⟩ = −2⟨c,ω⟩⟨u,v⟩（共形 Killing）なので、2f g₀ は Y に沿う Lie 微分の −1 倍である。 -/
theorem conformal_killing (c : V N) {ω u v : V N} (hω : ‖ω‖ = 1) (hu : ip ω u = 0) (hv : ip ω v = 0) :
    ip ω (ckv c ω) = 0 ∧
      ip (fderiv ℝ (ckv c) ω u) v + ip u (fderiv ℝ (ckv c) ω v) = -(2 * ip c ω * ip u v) := by
  have h1 : ip ω ω = 1 := by rw [ip_self, hω, one_pow]
  have hu' : ip u ω = 0 := by rw [ip_comm, hu]
  have hd : ∀ w, fderiv ℝ (ckv c) ω w = (-(ip c ω)) • w + (-(ip c w)) • ω := by
    intro w
    have hi : HasFDerivAt (ip c) (innerSL ℝ c) ω := (innerSL ℝ c).hasFDerivAt
    have h : fderiv ℝ (ckv c) ω = _ := ((hi.smul (hasFDerivAt_id ω)).const_sub c).fderiv
    rw [h]
    simp only [id_eq, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply]
    show -(ip c ω • w + ip c w • ω) = _
    module
  constructor
  · have : ckv c ω = c + (-(ip c ω)) • ω := by
      unfold ckv
      module
    rw [this, ip_add_r, ip_smul_r, h1, ip_comm ω c]
    ring
  · rw [hd, hd]
    simp only [ip_add_left, ip_add_r, ip_smul_left, ip_smul_r, hu', hv]
    ring

/-- 定理（中）：k = 2 は楕円体。r_ε = (1 − 2ε⟨ω,Aω⟩)^{−1/2} について、r_εω は二次曲面
    ⟨x,x⟩ − 2ε⟨x,Ax⟩ = 1 の上にあり、r_ε の一次の係数は f(ω) = ⟨ω, Aω⟩ である。 -/
theorem ellipsoid_radius (A : Matrix (Fin N) (Fin N) ℝ) {ω : V N} (hω : ‖ω‖ = 1) :
    (∀ ε : ℝ, 0 < 1 - 2 * ε * quad A ω →
      ip ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω) ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω)
        - 2 * ε * quad A ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω) = 1)
      ∧ HasDerivAt (fun ε : ℝ => (Real.sqrt (1 - 2 * ε * quad A ω))⁻¹) (quad A ω) 0 := by
  have hq : ∀ (c : ℝ) (x : V N), quad A (c • x) = c ^ 2 * quad A x := by
    intro c x
    unfold quad
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro ε hε
    rw [ip_smul_left, ip_smul_r, ip_self, hω, hq]
    have hs : ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹) ^ 2 * (1 - 2 * ε * quad A ω) = 1 := by
      rw [inv_pow, Real.sq_sqrt hε.le]
      exact inv_mul_cancel₀ hε.ne'
    linear_combination hs
  · have h1 : HasDerivAt (fun ε : ℝ => 1 - 2 * ε * quad A ω) (-(2 * quad A ω)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (quad A ω)).const_sub 1
      convert this using 1
      simp
    have h2 := (h1.sqrt (by simp)).inv (by simp)
    convert h2 using 1
    simp
    ring

end

end CFT.SphereVar
