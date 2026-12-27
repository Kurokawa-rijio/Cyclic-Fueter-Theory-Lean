/-
  VIII.2 の 6 段目:帽子と首の計量 U² δ が、球座標の形に等しいこと

  帽子(r ≠ 0):r = √(x₀² + x₁² + x₂² + x₃²)、σ = log r、n_i = x_i/r とすると
    U(p)² Σ_i v_i w_i = ℓ²cosh²σ ( dσ(v)dσ(w) + Σ_i dn_i(v) dn_i(w) )              (cap_metric)
  首(ρ ≠ 0):ρ = √(x₁² + x₂² + x₃²)、m_i = x_i/ρ(i = 1, 2, 3)とすると
    U(p)² Σ_i v_i w_i = (ℓ²/ρ²)( v₀w₀ + dρ(v)dρ(w) ) + ℓ² Σ_i dm_i(v) dm_i(w)        (neck_metric)
  v, w は任意の接ベクトル、d は実際の微分(fderiv)、U は DumbbellSpinConnection.lean の capU, neckU の値。
  Σ n_i² = 1、e^σ n_i = x_i、Σ m_i² = 1、ρ m_i = x_i も示す(座標の読みかえ)。
  枠 e_a = U⁻¹∂_a であること(capFrame_e, neckFrame_e)と UV = 1 を合わせて読めば、
  ℓ ≠ 0 のとき e_a はこの計量の正規直交枠である(定理としては述べていない)。

  断り:
    * Σ dn_i² を S³ の、Σ dm_i² を S² の標準の計量と読むのは、単位球面に ℝ⁴、ℝ³ から誘導した計量としてである
      (角度座標の式は書いていない)。(ℓ²/ρ²)(dx₀² + dρ²) は半径 ℓ の H² の上半平面の計量
    * ローレンツ側の帽子 ℓ²cos²η(−dη² + dΩ₃²) は σ = iη とした解析接続で、この対応は Lean では扱わない。
      ℝ⁴ の直交座標の Wick 回転ではない。Euclid 側の計量は、σ = 0 でくびれた全体(−∞ < σ < ∞)である
    * 示すのは各点での双線形形式の等式。ℝ × S³、H² × S² との微分同相は主張しない。
      「半径 ℓ」と読むのは ℓ > 0 のとき
-/
import CFT.Unification.DumbbellSpinConnection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CFT.BdR

open CFT.SmoothBridge

/-! ### 枠と座標(e_a x_i = V δ_ai) -/

theorem capFrame_e {l : ℝ} (hl : l ≠ 0) (a i : Fin 4) :
    (capFrame hl).e a (coordOn capDom i) = capV l * dl (SmOn capDom) a i := by
  show (capV l • pdQ capDom_open a) (coordOn capDom i) = _
  rw [Derivation.smul_apply, pdQ_coord, smul_eq_mul]

theorem neckFrame_e {l : ℝ} (hl : l ≠ 0) (a i : Fin 4) :
    (neckFrame hl).e a (coordOn neckDom i) = neckV l * dl (SmOn neckDom) a i := by
  show (neckV l • pdQ neckDom_open a) (coordOn neckDom i) = _
  rw [Derivation.smul_apply, pdQ_coord, smul_eq_mul]

/-! ### 動径と方向の微分 -/

/-- x_i/r の微分(r の微分が分かっているとき) -/
theorem fderiv_dir {r : (Fin 4 → ℝ) → ℝ} {r' : (Fin 4 → ℝ) →L[ℝ] ℝ} {p : Fin 4 → ℝ}
    (hr : HasFDerivAt r r' p) (h0 : r p ≠ 0) (i : Fin 4) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun x => x i * (r x)⁻¹) p v = v i / r p - p i * r' v / r p ^ 2 := by
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have h2 : HasFDerivAt (fun x => (r x)⁻¹) (-(r p ^ 2)⁻¹ • r') p :=
    (hasDerivAt_inv h0).comp_hasFDerivAt p hr
  rw [(h1.mul h2).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  field_simp
  ring

/-- 座標の積の微分 -/
theorem hasFDerivAt_sq (i : Fin 4) (p : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ => x i * x i)
      ((2 * p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) p := by
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have h2 := h1.mul h1
  rwa [← add_smul, ← two_mul] at h2

/-- 帽子の動径 r -/
noncomputable def capR (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)

/-- 帽子の座標 σ = log r -/
noncomputable def capSigma (x : Fin 4 → ℝ) : ℝ := Real.log (capR x)

/-- 帽子の方向 n_i = x_i/r -/
noncomputable def capN (i : Fin 4) (x : Fin 4 → ℝ) : ℝ := x i * (capR x)⁻¹

/-- 首の動径 ρ -/
noncomputable def neckR (x : Fin 4 → ℝ) : ℝ := Real.sqrt (x 1 * x 1 + x 2 * x 2 + x 3 * x 3)

/-- 首の方向 m_i = x_i/ρ(i = 1, 2, 3 で使う) -/
noncomputable def neckM (i : Fin 4) (x : Fin 4 → ℝ) : ℝ := x i * (neckR x)⁻¹

theorem capR_pos {p : Fin 4 → ℝ} (hp : p ∈ capDom) : 0 < capR p := Real.sqrt_pos.mpr hp

theorem capR_sq {p : Fin 4 → ℝ} (hp : p ∈ capDom) :
    capR p ^ 2 = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 := Real.sq_sqrt (le_of_lt hp)

theorem neckR_pos {p : Fin 4 → ℝ} (hp : p ∈ neckDom) : 0 < neckR p := Real.sqrt_pos.mpr hp

theorem neckR_sq {p : Fin 4 → ℝ} (hp : p ∈ neckDom) :
    neckR p ^ 2 = p 1 * p 1 + p 2 * p 2 + p 3 * p 3 := Real.sq_sqrt (le_of_lt hp)

/-- r の微分 dr(v) = (Σ x_i v_i)/r -/
theorem capR_deriv {p : Fin 4 → ℝ} (hp : p ∈ capDom) :
    ∃ r' : (Fin 4 → ℝ) →L[ℝ] ℝ, HasFDerivAt capR r' p ∧
      ∀ v, r' v = (p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3) / capR p := by
  have h := (((hasFDerivAt_sq 0 p).add (hasFDerivAt_sq 1 p)).add (hasFDerivAt_sq 2 p)).add
    (hasFDerivAt_sq 3 p)
  refine ⟨_, h.sqrt (ne_of_gt hp), fun v => ?_⟩
  have h0 := (capR_pos hp).ne'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  change 1 / (2 * capR p) * _ = _
  field_simp
  ring

/-- ρ の微分 dρ(v) = (Σ x_i v_i)/ρ -/
theorem neckR_deriv {p : Fin 4 → ℝ} (hp : p ∈ neckDom) :
    ∃ r' : (Fin 4 → ℝ) →L[ℝ] ℝ, HasFDerivAt neckR r' p ∧
      ∀ v, r' v = (p 1 * v 1 + p 2 * v 2 + p 3 * v 3) / neckR p := by
  have h := ((hasFDerivAt_sq 1 p).add (hasFDerivAt_sq 2 p)).add (hasFDerivAt_sq 3 p)
  refine ⟨_, h.sqrt (ne_of_gt hp), fun v => ?_⟩
  have h0 := (neckR_pos hp).ne'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  change 1 / (2 * neckR p) * _ = _
  field_simp
  ring

/-! ### 帽子 -/

/-- 共形因子の値:U r = ℓ cosh σ -/
theorem capU_mul_r (l : ℝ) {p : Fin 4 → ℝ} (hp : p ∈ capDom) :
    (capU l : capDom → ℝ) ⟨p, hp⟩ * capR p = l * Real.cosh (capSigma p) := by
  have h0 := (capR_pos hp).ne'
  have h1 : (capU l : capDom → ℝ) ⟨p, hp⟩
      = l / 2 * (1 + (p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3)⁻¹) := rfl
  rw [h1, ← capR_sq hp, Real.cosh_eq, capSigma, Real.exp_neg, Real.exp_log (capR_pos hp)]
  field_simp
  ring

/-- 座標の読みかえ:Σ n_i² = 1、e^σ n_i = x_i -/
theorem cap_coords {p : Fin 4 → ℝ} (hp : p ∈ capDom) :
    (capN 0 p ^ 2 + capN 1 p ^ 2 + capN 2 p ^ 2 + capN 3 p ^ 2 = 1)
      ∧ ∀ i, Real.exp (capSigma p) * capN i p = p i := by
  have h0 := (capR_pos hp).ne'
  constructor
  · simp only [capN]
    field_simp
    linear_combination -capR_sq hp
  · intro i
    rw [capSigma, Real.exp_log (capR_pos hp), capN]
    field_simp

/-- **帽子の計量**:U² δ = ℓ²cosh²σ(dσ² + dΩ₃²) -/
theorem cap_metric (l : ℝ) {p : Fin 4 → ℝ} (hp : p ∈ capDom) (v w : Fin 4 → ℝ) :
    (capU l : capDom → ℝ) ⟨p, hp⟩ ^ 2 * ∑ i, v i * w i
      = l ^ 2 * Real.cosh (capSigma p) ^ 2
        * (fderiv ℝ capSigma p v * fderiv ℝ capSigma p w
          + ∑ i, fderiv ℝ (capN i) p v * fderiv ℝ (capN i) p w) := by
  obtain ⟨r', hr, hr'⟩ := capR_deriv hp
  have h0 := (capR_pos hp).ne'
  have hs : ∀ v, fderiv ℝ capSigma p v = r' v / capR p := by
    intro v
    have h : HasFDerivAt capSigma ((capR p)⁻¹ • r') p := hr.log h0
    rw [h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hn : ∀ i v, fderiv ℝ (capN i) p v = v i / capR p - p i * r' v / capR p ^ 2 :=
    fun i v => fderiv_dir hr h0 i v
  have hq := capR_sq hp
  have hU : (capU l : capDom → ℝ) ⟨p, hp⟩ = l * Real.cosh (capSigma p) / capR p := by
    rw [← capU_mul_r l hp]; field_simp
  have key : (∑ i, v i * w i) / capR p ^ 2
      = r' v / capR p * (r' w / capR p)
        + ∑ i, (v i / capR p - p i * r' v / capR p ^ 2) * (w i / capR p - p i * r' w / capR p ^ 2) := by
    have e1 : p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = r' v * capR p := by
      rw [hr' v]; field_simp
    have e2 : p 0 * w 0 + p 1 * w 1 + p 2 * w 2 + p 3 * w 3 = r' w * capR p := by
      rw [hr' w]; field_simp
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have hi : capR p * (capR p)⁻¹ = 1 := mul_inv_cancel₀ h0
    simp only [div_eq_mul_inv, ← inv_pow]
    generalize (capR p)⁻¹ = i at hi ⊢
    linear_combination r' w * i ^ 3 * e1 + r' v * i ^ 3 * e2 + r' v * r' w * i ^ 4 * hq
      - r' v * r' w * i ^ 2 * (i * capR p - 1) * hi
  rw [hU, hs, hs]
  simp only [hn]
  rw [← key]
  ring

/-! ### 首 -/

/-- 座標の読みかえ:Σ m_i² = 1、ρ m_i = x_i -/
theorem neck_coords {p : Fin 4 → ℝ} (hp : p ∈ neckDom) :
    (neckM 1 p ^ 2 + neckM 2 p ^ 2 + neckM 3 p ^ 2 = 1) ∧ ∀ i, neckR p * neckM i p = p i := by
  have h0 := (neckR_pos hp).ne'
  constructor
  · simp only [neckM]
    field_simp
    linear_combination -neckR_sq hp
  · intro i
    rw [neckM]
    field_simp

/-- **首の計量**:U² δ = (ℓ²/ρ²)(dx₀² + dρ²) + ℓ²dΩ₂² -/
theorem neck_metric (l : ℝ) {p : Fin 4 → ℝ} (hp : p ∈ neckDom) (v w : Fin 4 → ℝ) :
    (neckU l : neckDom → ℝ) ⟨p, hp⟩ ^ 2 * ∑ i, v i * w i
      = l ^ 2 / neckR p ^ 2 * (v 0 * w 0 + fderiv ℝ neckR p v * fderiv ℝ neckR p w)
        + l ^ 2 * (fderiv ℝ (neckM 1) p v * fderiv ℝ (neckM 1) p w
          + fderiv ℝ (neckM 2) p v * fderiv ℝ (neckM 2) p w
          + fderiv ℝ (neckM 3) p v * fderiv ℝ (neckM 3) p w) := by
  obtain ⟨r', hr, hr'⟩ := neckR_deriv hp
  have h0 := (neckR_pos hp).ne'
  have hn : ∀ i v, fderiv ℝ (neckM i) p v = v i / neckR p - p i * r' v / neckR p ^ 2 :=
    fun i v => fderiv_dir hr h0 i v
  have hq := neckR_sq hp
  have hU : (neckU l : neckDom → ℝ) ⟨p, hp⟩ = l * (neckR p)⁻¹ := rfl
  have e1 : p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = r' v * neckR p := by
    rw [hr' v]; field_simp
  have e2 : p 1 * w 1 + p 2 * w 2 + p 3 * w 3 = r' w * neckR p := by
    rw [hr' w]; field_simp
  rw [hU, hr.fderiv, hn, hn, hn, hn, hn, hn, Fin.sum_univ_four]
  have hi : neckR p * (neckR p)⁻¹ = 1 := mul_inv_cancel₀ h0
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize (neckR p)⁻¹ = i at hi ⊢
  linear_combination l ^ 2 * (r' w * i ^ 3 * e1 + r' v * i ^ 3 * e2 + r' v * r' w * i ^ 4 * hq
    - r' v * r' w * i ^ 2 * (i * neckR p - 1) * hi)

end CFT.BdR
