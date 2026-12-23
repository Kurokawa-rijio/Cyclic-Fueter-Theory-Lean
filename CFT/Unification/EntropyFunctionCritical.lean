/-
  ディラトンを含むエントロピー関数の臨界点の特徴付け

  Einstein–ディラトン–Maxwell（結合 a = 1）の近地平線
  ds² = v₁(−r²dt² + dr²/r²) + v₂ dΩ²、F_rt = e、F_θφ = p sinθ、
  ディラトン φ = u（定数）、w = e^{−2u} に対するエントロピー関数
  ℰ = 2π(qe − f)、
  f = ¼(2v₁ − 2v₂ + w(2e²v₂/v₁ − 2p²v₁/v₂))
  について、四つの変数 e、v₁、v₂、w（および u）に関する偏微分を
  実際に計算し、臨界点（すべての偏微分が 0）と代数的な臨界条件の
  同値を示す。p, q > 0 では臨界点は v₁ = v₂ = 2pq、e = p、w = q/p
  の一つだけで、臨界値は 2πpq = 4πv₂/4、有効ポテンシャル
  V(w) = wp² + q²/w はそこで最小値 v₂ を取る。磁荷だけ（q = 0、
  p ≠ 0）では e と w（あるいは u）に関する臨界点は存在しない。

  エントロピー関数の臨界点と近地平線の運動方程式の同値、臨界値と
  Wald エントロピーの同定、作用の切り詰めの無矛盾性は、ここでは
  扱わない外部入力である。
-/
import CFT.Unification.ClaimAssemblyVIIVIII
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

namespace CFT.EntropyFunctionCritical

/-- f の e に関する偏微分は w e v₂/v₁ -/
theorem fD_deriv_e (p v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.fD p v1 v2 x w) (w * e * v2 / v1) e := by
  have h := (((hasDerivAt_pow 2 e).const_mul (w * (2 * v2 / v1))).const_add
    (2 * v1 - 2 * v2 - w * (2 * p ^ 2 * v1 / v2))).const_mul (1 / 4 : ℝ)
  convert h using 1
  · funext x; simp only [CFT.StringAttractor.fD]; field_simp; ring
  · field_simp; ring

/-- f の v₁ に関する偏微分 -/
theorem fD_deriv_v1 (p v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.fD p x v2 e w)
      ((1 / 4) * (2 - w * (2 * e ^ 2 * v2 / v1 ^ 2 + 2 * p ^ 2 / v2))) v1 := by
  have h := ((((hasDerivAt_id v1).const_mul (2 - w * (2 * p ^ 2 / v2))).add
    ((hasDerivAt_inv h1).const_mul (w * (2 * e ^ 2 * v2)))).const_add
    (-2 * v2)).const_mul (1 / 4 : ℝ)
  convert h using 1
  · funext x; simp only [CFT.StringAttractor.fD, id]; field_simp; ring
  · field_simp; ring

/-- f の v₂ に関する偏微分 -/
theorem fD_deriv_v2 (p v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.fD p v1 x e w)
      ((1 / 4) * (-2 + w * (2 * e ^ 2 / v1 + 2 * p ^ 2 * v1 / v2 ^ 2))) v2 := by
  have h := ((((hasDerivAt_id v2).const_mul (-2 + w * (2 * e ^ 2 / v1))).add
    ((hasDerivAt_inv h2).const_mul (w * (-2 * p ^ 2 * v1)))).const_add
    (2 * v1)).const_mul (1 / 4 : ℝ)
  convert h using 1
  · funext x; simp only [CFT.StringAttractor.fD, id]; field_simp; ring
  · field_simp; ring

/-- エントロピー関数 ℰ の e に関する偏微分は 2π(q − w e v₂/v₁) -/
theorem entropy_deriv_e (p q v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w)
      (2 * π * (q - w * e * v2 / v1)) e := by
  have h := (((hasDerivAt_id' e).const_mul q).sub
    (fD_deriv_e p v1 v2 e w h1 h2)).const_mul (2 * π)
  convert h using 1
  ring

/-- エントロピー関数 ℰ の v₁ に関する偏微分 -/
theorem entropy_deriv_v1 (p q v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w)
      (-2 * π * ((1 / 4) * (2 - w * (2 * e ^ 2 * v2 / v1 ^ 2 + 2 * p ^ 2 / v2)))) v1 := by
  have h := ((fD_deriv_v1 p v1 v2 e w h1 h2).const_sub (q * e)).const_mul (2 * π)
  convert h using 1
  ring

/-- エントロピー関数 ℰ の v₂ に関する偏微分 -/
theorem entropy_deriv_v2 (p q v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w)
      (-2 * π * ((1 / 4) * (-2 + w * (2 * e ^ 2 / v1 + 2 * p ^ 2 * v1 / v2 ^ 2)))) v2 := by
  have h := ((fD_deriv_v2 p v1 v2 e w h1 h2).const_sub (q * e)).const_mul (2 * π)
  convert h using 1
  ring

/-- エントロピー関数 ℰ の w に関する偏微分 -/
theorem entropy_deriv_w (p q v1 v2 e w : ℝ) :
    HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x)
      (-2 * π * ((1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2))) w := by
  have h := ((CFT.StringAttractor.fD_deriv_w p v1 v2 e w).const_sub (q * e)).const_mul (2 * π)
  convert h using 1
  ring

/-- エントロピー関数 ℰ の u に関する偏微分（w = e^{−2u} の連鎖律）。
    係数 4π e^{−2u} は消えないので、u 方向の臨界条件は w 方向の
    臨界条件と同値である。 -/
theorem entropy_deriv_u (p q v1 v2 e u : ℝ) :
    HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e (exp (-2 * x)))
      (4 * π * exp (-2 * u)
        * ((1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2))) u := by
  have hu : HasDerivAt (fun x => exp (-2 * x)) (exp (-2 * u) * (-2)) u := by
    have h := ((hasDerivAt_id' u).const_mul (-2 : ℝ)).exp
    simpa using h
  have h := (entropy_deriv_w p q v1 v2 e (exp (-2 * u))).comp u hu
  convert h using 1
  ring

/-- 種類：組立て定理（偏微分の計算と臨界条件の同値）。
    強さ：エントロピー関数の四つの偏微分がすべて 0 であることと、
    代数的な四つの臨界条件が同値であることまでを述べる。臨界点と
    近地平線の運動方程式の同値は含めない。
    仮定：v1 ≠ 0、v2 ≠ 0。
    結論：e、v₁、v₂、w に関する偏微分の消去 ⇔ 四つの臨界条件。 -/
theorem entropy_critical_iff (p q v1 v2 e w : ℝ) (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    (HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w) 0 e
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w) 0 v1
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w) 0 v2
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x) 0 w)
    ↔ (q - w * e * v2 / v1 = 0
      ∧ (1 / 4) * (2 - w * (2 * e ^ 2 * v2 / v1 ^ 2 + 2 * p ^ 2 / v2)) = 0
      ∧ (1 / 4) * (-2 + w * (2 * e ^ 2 / v1 + 2 * p ^ 2 * v1 / v2 ^ 2)) = 0
      ∧ (1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2) = 0) := by
  have hπ : π ≠ 0 := pi_ne_zero
  constructor
  · intro h
    obtain ⟨he, hv1, hv2, hw⟩ := h
    have ke := (entropy_deriv_e p q v1 v2 e w h1 h2).unique he
    have kv1 := (entropy_deriv_v1 p q v1 v2 e w h1 h2).unique hv1
    have kv2 := (entropy_deriv_v2 p q v1 v2 e w h1 h2).unique hv2
    have kw := (entropy_deriv_w p q v1 v2 e w).unique hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp ke).resolve_left (mul_ne_zero two_ne_zero hπ)
    · have : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) hπ
      exact (mul_eq_zero.mp kv1).resolve_left this
    · have : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) hπ
      exact (mul_eq_zero.mp kv2).resolve_left this
    · have : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) hπ
      exact (mul_eq_zero.mp kw).resolve_left this
  · intro h
    obtain ⟨de, dv1, dv2, dw⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd := entropy_deriv_e p q v1 v2 e w h1 h2
      rw [de, mul_zero] at hd
      exact hd
    · have hd := entropy_deriv_v1 p q v1 v2 e w h1 h2
      rw [dv1, mul_zero] at hd
      exact hd
    · have hd := entropy_deriv_v2 p q v1 v2 e w h1 h2
      rw [dv2, mul_zero] at hd
      exact hd
    · have hd := entropy_deriv_w p q v1 v2 e w
      rw [dw, mul_zero] at hd
      exact hd

/-- 種類：組立て定理（臨界点の存在と一意性の特徴付け）。
    強さ：p, q > 0、v₁, v₂, w > 0 の範囲で、エントロピー関数の
    臨界点であることとアトラクターの値 v₁ = v₂ = 2pq、e = p、
    w = q/p を取ることが同値であることまでを述べる。運動方程式や
    Wald エントロピーとの同定は含めない。
    仮定：0 < p、0 < q、0 < v1、0 < v2、0 < w。
    結論：四つの偏微分の消去 ⇔ アトラクターの値。 -/
theorem entropy_critical_iff_attractor (p q v1 v2 e w : ℝ)
    (hp : 0 < p) (hq : 0 < q) (h1 : 0 < v1) (h2 : 0 < v2) (hw : 0 < w) :
    (HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w) 0 e
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w) 0 v1
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w) 0 v2
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x) 0 w)
    ↔ (v1 = 2 * p * q ∧ v2 = 2 * p * q ∧ e = p ∧ w = q / p) := by
  constructor
  · intro h
    obtain ⟨de, dv1, dv2, dw⟩ :=
      (entropy_critical_iff p q v1 v2 e w h1.ne' h2.ne').mp h
    exact CFT.StringAttractor.string_attractor p q v1 v2 e w hp hq h1 h2 hw de dv1 dv2 dw
  · intro h
    obtain ⟨hv1, hv2, he, hweq⟩ := h
    rw [hv1, hv2, he, hweq]
    have hp0 : p ≠ 0 := hp.ne'
    have hq0 : q ≠ 0 := hq.ne'
    apply (entropy_critical_iff p q (2 * p * q) (2 * p * q) p (q / p)
      (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0)
      (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0)).mpr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- 種類：組立て定理（臨界点から臨界値と有効ポテンシャルの最小値へ）。
    強さ：エントロピー関数の臨界点であることを仮定として与える。
    臨界点と運動方程式の同値、臨界値と Wald エントロピーの同定は
    含めない。
    仮定：0 < p、0 < q、0 < v1、0 < v2、0 < w と四つの偏微分の消去。
    結論：v₁ = v₂ = 2pq、e = p、w = q/p で、エントロピー関数の値は
    2πpq = 4πv₂/4、有効ポテンシャルは w で最小値 v₂ を取る。 -/
theorem attractor_from_entropy_critical (p q v1 v2 e w : ℝ)
    (hp : 0 < p) (hq : 0 < q) (h1 : 0 < v1) (h2 : 0 < v2) (hw : 0 < w)
    (hcrit : HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w) 0 e
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w) 0 v1
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w) 0 v2
      ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x) 0 w) :
    v1 = 2 * p * q ∧ v2 = 2 * p * q ∧ e = p ∧ w = q / p
      ∧ CFT.StringAttractor.entropyD p q v1 v2 e w = 2 * π * p * q
      ∧ CFT.StringAttractor.entropyD p q v1 v2 e w = 4 * π * v2 / 4
      ∧ CFT.StringAttractor.veff p q w = v2
      ∧ ∀ w' : ℝ, 0 < w' → v2 ≤ CFT.StringAttractor.veff p q w' := by
  obtain ⟨de, dv1, dv2, dw⟩ :=
    (entropy_critical_iff p q v1 v2 e w h1.ne' h2.ne').mp hcrit
  exact CFT.AssemblyVIIVIII.attractor_entropy_veff p q v1 v2 e w hp hq h1 h2 hw de dv1 dv2 dw

/-- 種類：組立て定理（磁荷だけでは臨界点がないこと）。
    強さ：q = 0、p ≠ 0 では、e と w に関する偏微分が同時に消える
    点は存在しないことまでを述べる。ディラトンの逃走の描像そのもの
    は有効ポテンシャルの評価が担い、ここでは臨界点の不存在を示す。
    仮定：p ≠ 0、0 < v1、0 < v2、0 < w と e、w 方向の偏微分の消去。
    結論：False。 -/
theorem no_entropy_critical_magnetic (p v1 v2 e w : ℝ) (hp : p ≠ 0)
    (h1 : 0 < v1) (h2 : 0 < v2) (hw : 0 < w)
    (he : HasDerivAt (fun x => CFT.StringAttractor.entropyD p 0 v1 v2 x w) 0 e)
    (hw' : HasDerivAt (fun x => CFT.StringAttractor.entropyD p 0 v1 v2 e x) 0 w) :
    False := by
  have hπ : π ≠ 0 := pi_ne_zero
  have ke := (entropy_deriv_e p 0 v1 v2 e w h1.ne' h2.ne').unique he
  have kw := (entropy_deriv_w p 0 v1 v2 e w).unique hw'
  have de : 0 - w * e * v2 / v1 = 0 :=
    (mul_eq_zero.mp ke).resolve_left (mul_ne_zero two_ne_zero hπ)
  have dw : (1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2) = 0 := by
    have hne : (-2 * π) ≠ 0 := mul_ne_zero (by norm_num) hπ
    exact (mul_eq_zero.mp kw).resolve_left hne
  exact CFT.StringAttractor.no_attractor_magnetic p v1 v2 e w hp h1 h2 hw de dw

/-- 磁荷だけでは、e と u（w = e^{−2u}）に関する臨界点も存在しない -/
theorem no_entropy_critical_magnetic_u (p v1 v2 e u : ℝ) (hp : p ≠ 0)
    (h1 : 0 < v1) (h2 : 0 < v2)
    (he : HasDerivAt (fun x => CFT.StringAttractor.entropyD p 0 v1 v2 x (exp (-2 * u))) 0 e)
    (hu : HasDerivAt (fun x => CFT.StringAttractor.entropyD p 0 v1 v2 e (exp (-2 * x))) 0 u) :
    False := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hw : 0 < exp (-2 * u) := exp_pos _
  have ke := (entropy_deriv_e p 0 v1 v2 e (exp (-2 * u)) h1.ne' h2.ne').unique he
  have ku := (entropy_deriv_u p 0 v1 v2 e u).unique hu
  have de : 0 - exp (-2 * u) * e * v2 / v1 = 0 :=
    (mul_eq_zero.mp ke).resolve_left (mul_ne_zero two_ne_zero hπ)
  have dw : (1 / 4) * (2 * e ^ 2 * v2 / v1 - 2 * p ^ 2 * v1 / v2) = 0 := by
    have hne : (4 * π * exp (-2 * u)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hπ) hw.ne'
    exact (mul_eq_zero.mp ku).resolve_left hne
  exact CFT.StringAttractor.no_attractor_magnetic p v1 v2 e (exp (-2 * u)) hp h1 h2 hw de dw

end CFT.EntropyFunctionCritical
