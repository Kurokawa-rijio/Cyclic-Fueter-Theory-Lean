/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) (E2-2b)
  (2026-11-23 夜間): 接合から出る光円錐の内側で W = r′ は保たれるか

  命題帳 E2: E2-1 で一般のデータでは拘束は r″ について一次式、E2-2a で
  接合点では崩れは帽子側だけに局在すること (Δ = 2NN′/ℓ) が分かった。
  残る問い: 接合から出る光円錐の内側 (ウェッジ u > 0, v > 0) で W = r′ は
  保たれるか。

  この段の枠組み (ℓ = 1 単位、WedgeEYMSystem の二重ヌル系):
  計量は ds² = −2Ω du dv + r² dΩ²。t = (u+v)/√2、s_c = (v−u)/√2 と置くと
  −2Ω du dv = −Ω(dt² − ds_c²) なので、固有長さは ds = √Ω · ds_c。よって
  固有長さでの r′ は r′ = (Dv r − Du r)/(√2·√Ω) で、診断量は
    D̃ := √2·√Ω·W − (Dv r − Du r)、D̃ = 0 ⟺ W = r′ (Ω > 0)。
  純粋な帽子解では D̃ ≡ 0 (下の e2_cap_dtilde)。角では D̃ = 0
  (e2_dtilde_corner_data)。

  数値診断 (2026-11-23 夜間、numerics/WedgeEvolution.py の発展に D̃ を載せたもの、
  N = 100/200/400、u, v ∈ [0, 1]、/tmp/e2_2b_check2.py・check3.py):
  * 純粋な帽子解の D̃ は max |D̃| = 5.7e-6 (有限差分の誤差レベル) で診断量は検証済み。
  * ウェッジ内部では D̃ < 0 (真に負): 対角線上で (0.1, 0.1) −0.00050、
    (0.25, 0.25) −0.00757、(0.5, 0.5) −0.0552、(0.75, 0.75) −0.160、
    (1, 1) −0.317。W − r′ は (1, 1) で −0.54。すなわち W は r′ より遅れる。
  * 角の近くで D̃ ≈ −t³/2 (対角線上で D̃/t³ ≈ −0.499 → −0.49、t → 0 で −1/2 に近づく)。
  * 境界の2本の光線 (u = 0, v = 0) の上では D̃ = 0 (N を上げるほど 0 に近づく)。
    混合方程式の右辺がその光線上のデータだけで決まるためで、純粋解と同じ
    常微分方程式・同じ初期値を満たす (解析的な証明は残り: ODE の一意性)。
  * N = 100/200/400 での D̃ の収束は 2 次 (差が 1/4 ずつ縮む)。
  すなわち E2-2b への答えは数値診断としては「保たれない (W < r′、内部で真に負)」
  で、D̃ = 0 になるのは境界の光線の上だけ。解析的な証明 (光線上の ODE の
  一意性と内部での符号) は残るため、E2 は「着手」のまま。
-/
import CFT.Spherical.WedgeEYMSystem

open Real

namespace CFT.E2

/-- 光円錐の内側での W = r′ の診断量。
    D̃ = √2·√Ω·W − (Dv r − Du r)。Ω > 0 なら D̃ = 0 ⟺ W = r′。 -/
noncomputable def e2Dtilde (Om W r : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (Om u v) * W u v
    - (CFT.Wedge.Dv r u v - CFT.Wedge.Du r u v)

/-- 固有長さでの r′ = (Dv r − Du r)/(√2·√Ω)。 -/
noncomputable def e2RPrime (Om r : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (CFT.Wedge.Dv r u v - CFT.Wedge.Du r u v) / (Real.sqrt 2 * Real.sqrt (Om u v))

/-- D̃ = √2·√Ω·(W − r′)。 -/
theorem e2_dtilde_eq (Om W r : ℝ → ℝ → ℝ) (u v : ℝ) (hOm : 0 < Om u v) :
    e2Dtilde Om W r u v
      = Real.sqrt 2 * Real.sqrt (Om u v) * (W u v - e2RPrime Om r u v) := by
  have h1 : Real.sqrt 2 * Real.sqrt (Om u v) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr hOm)
  simp only [e2Dtilde, e2RPrime]
  field_simp
  ring

/-- D̃ = 0 ⟺ W = r′ (Ω > 0)。 -/
theorem e2_dtilde_eq_zero_iff (Om W r : ℝ → ℝ → ℝ) (u v : ℝ) (hOm : 0 < Om u v) :
    e2Dtilde Om W r u v = 0 ↔ W u v = e2RPrime Om r u v := by
  have h1 : Real.sqrt 2 * Real.sqrt (Om u v) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Real.sqrt_ne_zero'.mpr hOm)
  rw [e2_dtilde_eq Om W r u v hOm]
  constructor
  · intro h
    have h2 : W u v - e2RPrime Om r u v = 0 := (mul_eq_zero.mp h).resolve_left h1
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- 純粋な帽子 (トールマン) 解の動径: r = cos η sin χ (η = (u+v)/√2、
    χ = π/2 − (u−v)/√2)。積の形 cos η cos((u−v)/√2) と等しい。 -/
noncomputable def e2CapR (u v : ℝ) : ℝ :=
  (Real.cos (Real.sqrt 2 * u) + Real.cos (Real.sqrt 2 * v)) / 2

/-- 純粋な帽子解の計量関数: Ω = cos²η。 -/
noncomputable def e2CapOm (u v : ℝ) : ℝ := (Real.cos ((u + v) / Real.sqrt 2)) ^ 2

/-- 純粋な帽子解のゲージ場: W = cos χ = sin((u−v)/√2)。 -/
noncomputable def e2CapW (u v : ℝ) : ℝ := Real.sin ((u - v) / Real.sqrt 2)

/-- 和の形の動径は積の形 cos η · cos((u−v)/√2) と等しい。 -/
theorem e2_cap_r_eq_prod (u v : ℝ) :
    e2CapR u v
      = Real.cos ((u + v) / Real.sqrt 2) * Real.cos ((u - v) / Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : Real.sqrt 2 * u = (u + v) / Real.sqrt 2 + (u - v) / Real.sqrt 2 := by
    rw [div_add_div_same, show (u + v) + (u - v) = 2 * u by ring, eq_div_iff h2]
    calc Real.sqrt 2 * u * Real.sqrt 2 = u * (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = u * 2 := by rw [hsq]
    _ = 2 * u := by ring
  have e2 : Real.sqrt 2 * v = (u + v) / Real.sqrt 2 - (u - v) / Real.sqrt 2 := by
    rw [div_sub_div_same, show (u + v) - (u - v) = 2 * v by ring, eq_div_iff h2]
    calc Real.sqrt 2 * v * Real.sqrt 2 = v * (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = v * 2 := by rw [hsq]
    _ = 2 * v := by ring
  have hcos : Real.cos (Real.sqrt 2 * u) + Real.cos (Real.sqrt 2 * v)
      = 2 * (Real.cos ((u + v) / Real.sqrt 2) * Real.cos ((u - v) / Real.sqrt 2)) := by
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  simp only [e2CapR]
  linarith

/-- 純粋な帽子解は v = 0 面上でウェッジの帽子データと一致する。 -/
theorem e2_cap_data (u : ℝ) :
    e2CapR u 0 = CFT.Wedge.capR u ∧ e2CapOm u 0 = CFT.Wedge.capOm u
      ∧ e2CapW u 0 = CFT.Wedge.capW u := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2u : Real.sqrt 2 * u = 2 * (u / Real.sqrt 2) := by
    rw [← mul_div_assoc, eq_div_iff h2]
    calc Real.sqrt 2 * u * Real.sqrt 2 = u * (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = u * 2 := by rw [hsq]
    _ = 2 * u := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2CapR, CFT.Wedge.capR, mul_zero, Real.cos_zero]
    rw [h2u, Real.cos_two_mul]; ring
  · simp only [e2CapOm, CFT.Wedge.capOm, add_zero]
  · simp only [e2CapW, CFT.Wedge.capW, sub_zero]

/-- 純粋な帽子解の動径の u 微分。 -/
theorem e2_cap_Du_r (u v : ℝ) :
    CFT.Wedge.Du e2CapR u v = -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * u) := by
  have hlin : HasDerivAt (fun x => Real.sqrt 2 * x) (Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).const_mul (Real.sqrt 2)
  have hcos : HasDerivAt (fun x => Real.cos (Real.sqrt 2 * x))
      (-(Real.sin (Real.sqrt 2 * u)) * Real.sqrt 2) u := by
    simpa using (Real.hasDerivAt_cos (Real.sqrt 2 * u)).comp u hlin
  have h2 := (hcos.add_const (Real.cos (Real.sqrt 2 * v))).div_const 2
  have h3 : HasDerivAt (fun x => e2CapR x v)
      (-(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * u)) u := by
    have h4 : -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * u)
        = -Real.sin (Real.sqrt 2 * u) * Real.sqrt 2 / 2 := by ring
    rw [h4]
    exact h2
  exact h3.deriv

/-- 純粋な帽子解の動径の v 微分。 -/
theorem e2_cap_Dv_r (u v : ℝ) :
    CFT.Wedge.Dv e2CapR u v = -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * v) := by
  have hlin : HasDerivAt (fun y => Real.sqrt 2 * y) (Real.sqrt 2) v := by
    simpa using (hasDerivAt_id v).const_mul (Real.sqrt 2)
  have hcos : HasDerivAt (fun y => Real.cos (Real.sqrt 2 * y))
      (-(Real.sin (Real.sqrt 2 * v)) * Real.sqrt 2) v := by
    simpa using (Real.hasDerivAt_cos (Real.sqrt 2 * v)).comp v hlin
  have h2 := ((hasDerivAt_const v (Real.cos (Real.sqrt 2 * u))).add hcos).div_const 2
  have h3 : HasDerivAt (fun y => e2CapR u y)
      (-(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * v)) v := by
    have h4 : -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * v)
        = (0 + -Real.sin (Real.sqrt 2 * v) * Real.sqrt 2) / 2 := by ring
    rw [h4]
    exact h2
  exact h3.deriv

/-- 純粋な帽子解では診断量は恒等的に 0 (cos η ≥ 0 の範囲で)。 -/
theorem e2_cap_dtilde (u v : ℝ) (hcos : 0 ≤ Real.cos ((u + v) / Real.sqrt 2)) :
    e2Dtilde e2CapOm e2CapW e2CapR u v = 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hOm : Real.sqrt (e2CapOm u v) = Real.cos ((u + v) / Real.sqrt 2) := by
    simp only [e2CapOm]; exact Real.sqrt_sq hcos
  have hdiff : CFT.Wedge.Dv e2CapR u v - CFT.Wedge.Du e2CapR u v
      = Real.sqrt 2 * Real.cos ((u + v) / Real.sqrt 2)
        * Real.sin ((u - v) / Real.sqrt 2) := by
    rw [e2_cap_Dv_r, e2_cap_Du_r]
    have e1 : Real.sqrt 2 * u = (u + v) / Real.sqrt 2 + (u - v) / Real.sqrt 2 := by
      rw [div_add_div_same, show (u + v) + (u - v) = 2 * u by ring, eq_div_iff h2]
      calc Real.sqrt 2 * u * Real.sqrt 2 = u * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = u * 2 := by rw [hsq]
      _ = 2 * u := by ring
    have e2 : Real.sqrt 2 * v = (u + v) / Real.sqrt 2 - (u - v) / Real.sqrt 2 := by
      rw [div_sub_div_same, show (u + v) - (u - v) = 2 * v by ring, eq_div_iff h2]
      calc Real.sqrt 2 * v * Real.sqrt 2 = v * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = v * 2 := by rw [hsq]
      _ = 2 * v := by ring
    have hsin : Real.sin (Real.sqrt 2 * u) - Real.sin (Real.sqrt 2 * v)
        = 2 * Real.cos ((u + v) / Real.sqrt 2) * Real.sin ((u - v) / Real.sqrt 2) := by
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    have hstep : -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * v)
        - (-(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * u))
        = (Real.sqrt 2 / 2) * (Real.sin (Real.sqrt 2 * u)
          - Real.sin (Real.sqrt 2 * v)) := by ring
    rw [hstep, hsin]; ring
  simp only [e2Dtilde, e2CapW, hOm, hdiff]
  ring

/-- 角での診断量は 0 (データの角での値がそうなれば)。 -/
theorem e2_dtilde_corner (Om W r : ℝ → ℝ → ℝ)
    (hOm : Om 0 0 = 1) (hW : W 0 0 = 0)
    (hru : CFT.Wedge.Du r 0 0 = 0) (hrv : CFT.Wedge.Dv r 0 0 = 0) :
    e2Dtilde Om W r 0 0 = 0 := by
  simp [e2Dtilde, hOm, hW, hru, hrv]

/-- 角での診断量は 0 (特性データのもとで)。 -/
theorem e2_dtilde_corner_data {F : CFT.Wedge.WedgeFields}
    (hF : CFT.Wedge.HasWedgeData F) :
    e2Dtilde F.Om F.W F.r 0 0 = 0 := by
  apply e2_dtilde_corner
  · exact (hF.1 0).2.1.trans CFT.Wedge.corner_values.2.1
  · exact (hF.1 0).2.2.trans CFT.Wedge.corner_values.2.2.1
  · have hslice : (fun u' => F.r u' 0) = CFT.Wedge.capR :=
      funext fun u' => (hF.1 u').1
    simp only [CFT.Wedge.Du, hslice]
    exact CFT.Wedge.corner_capR_slope
  · have hslice : (fun v' => F.r 0 v') = fun _ => 1 :=
      funext fun v' => (hF.2 v').1
    simp only [CFT.Wedge.Dv, hslice]
    simp

/-- まとめ: 純粋な帽子解では D̃ = 0 で、W = r′ が成り立つ (Ω > 0 の範囲で)。 -/
theorem e2_lightcone_summary (u v : ℝ)
    (hcos : 0 ≤ Real.cos ((u + v) / Real.sqrt 2)) (hOm : 0 < e2CapOm u v) :
    e2Dtilde e2CapOm e2CapW e2CapR u v = 0 ∧
      e2CapW u v = e2RPrime e2CapOm e2CapR u v := by
  refine ⟨e2_cap_dtilde u v hcos, ?_⟩
  exact (e2_dtilde_eq_zero_iff e2CapOm e2CapW e2CapR u v hOm).mp
    (e2_cap_dtilde u v hcos)

end CFT.E2
