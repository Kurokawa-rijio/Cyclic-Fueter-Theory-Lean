/-
  XI.7-B の重力の部分、1 段目:Prasad–Sommerfield 解のまわりの線形化の、具体的な基本解

  Bogomolny の方程式 W' = −Wh、h' = (1 − W²)/r² を W + w、h + k で線形化すると
    (L)  w' = −h w − W k + f、  k' = −(2W/r²) w + g
  その随伴は
    (A)  p' = h p + (2W/r²) q + s、  q' = W p + t
  どちらも r > 0 で基本解を具体的に書ける。S = sinh r、C = cosh r として
    (wL, kL) = ((rS − r²C)/S², (SC − r)/S²):伸縮 W = λr/sinh(λr) の λ の微分。原点で正則、遠方で k → 1
    (wC, kC) = (−rC/S², −1/S²):ずらし W = r/sinh(r + c) の c の微分。原点で特異、遠方で減衰
    (pL, qL) = (−(SC − r)/(rS), (S − rC)/S):原点で正則、遠方で増大
    (pC, qC) = (−1/(rS), C/S):原点で特異、遠方で p は減衰、q → 1

  定理:
    * wL_deriv … qC_deriv:四本とも同次の方程式の解
    * det_fund:wL kC − wC kL = W
    * inv_ww など:二組の基本解は互いに逆行列
    * solve_L, solve_A:定数変化法。積分した係数から (L) と (A) の解ができる
    * first_order_F, first_order_K:重力を入れた動径の方程式を F = W' + Wh、K = r²h' − (1 − W²) で書くと、
      F' = hF + (W/r²)K + s₁、K' = 2WF + s₂ になる(s₁、s₂ は重力から来る項)。
      p = F、q = K/2、s = s₁、t = s₂/2 とおくと (A) と同じ形。ただし、ここの W、h は重力を入れた未知関数で、
      (A) の係数は平坦な解なので、その差は 2 次の項として別に扱う

  断り:ここにあるのは線形化の解の公式と、方程式の書きかえだけ。重力を入れた解の存在はこのファイルでは示していない(`MonopoleGravity`)。
  動径の方程式 (Nσ W')' = σ(W(W² − 1)/r² + W h²)、(r² Nσ h')' = 2σ W² h は、計量
  −Nσ² dt² + dr²/N + r² dΩ² のもの(静的、電場なし、ゲージ結合 1、Higgs のポテンシャル 0)として仮定の形で置いた。
  4 次元の方程式からの導出と、N、σ を決める Einstein の方程式は、ここにはない。
-/
import CFT.Quantum.MonopoleProfile

namespace CFT.PsMonopole

open Filter Topology Set

/-! ### 基本解 -/

/-- 伸縮の方向(w の成分) -/
noncomputable def wL (r : ℝ) : ℝ := (r * Real.sinh r - r ^ 2 * Real.cosh r) / Real.sinh r ^ 2
/-- 伸縮の方向(k の成分) -/
noncomputable def kL (r : ℝ) : ℝ := (Real.sinh r * Real.cosh r - r) / Real.sinh r ^ 2
/-- ずらしの方向(w の成分) -/
noncomputable def wC (r : ℝ) : ℝ := -(r * Real.cosh r) / Real.sinh r ^ 2
/-- ずらしの方向(k の成分) -/
noncomputable def kC (r : ℝ) : ℝ := -1 / Real.sinh r ^ 2
/-- 随伴の、原点で正則な解(p の成分) -/
noncomputable def pL (r : ℝ) : ℝ := -(Real.sinh r * Real.cosh r - r) / (r * Real.sinh r)
/-- 随伴の、原点で正則な解(q の成分) -/
noncomputable def qL (r : ℝ) : ℝ := (Real.sinh r - r * Real.cosh r) / Real.sinh r
/-- 随伴の、遠方でおとなしい解(p の成分) -/
noncomputable def pC (r : ℝ) : ℝ := -1 / (r * Real.sinh r)
/-- 随伴の、遠方でおとなしい解(q の成分) -/
noncomputable def qC (r : ℝ) : ℝ := Real.cosh r / Real.sinh r

variable {r : ℝ}

theorem cs (r : ℝ) : Real.cosh r ^ 2 - Real.sinh r ^ 2 - 1 = 0 := by
  linarith [Real.cosh_sq r]

theorem wL_deriv (hr : r ≠ 0) :
    HasDerivAt wL (-(psh r * wL r) - psW r * kL r) r := by
  have hs := sinh_ne hr
  have h1 := (((hasDerivAt_id' r).mul (Real.hasDerivAt_sinh r)).sub
    ((hasDerivAt_pow 2 r).mul (Real.hasDerivAt_cosh r))).div
    ((Real.hasDerivAt_sinh r).pow 2) (pow_ne_zero 2 hs)
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, psh_eq hr, wL, kL, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (-(r ^ 2 / Real.sinh r ^ 3)))
  field_simp; linear_combination (-(r ^ 3 * Real.sinh r ^ 7)) * hc

theorem kL_deriv (hr : r ≠ 0) :
    HasDerivAt kL (-(2 * psW r / r ^ 2 * wL r)) r := by
  have hs := sinh_ne hr
  have h1 := (((Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_cosh r)).sub (hasDerivAt_id' r)).div
    ((Real.hasDerivAt_sinh r).pow 2) (pow_ne_zero 2 hs)
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, wL, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (1 / Real.sinh r ^ 2))
  field_simp; linear_combination (r ^ 2 * Real.sinh r ^ 5) * hc

theorem wC_deriv (hr : r ≠ 0) :
    HasDerivAt wC (-(psh r * wC r) - psW r * kC r) r := by
  have hs := sinh_ne hr
  have h1 := ((hasDerivAt_id' r).mul (Real.hasDerivAt_cosh r)).neg.div
    ((Real.hasDerivAt_sinh r).pow 2) (pow_ne_zero 2 hs)
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, psh_eq hr, wC, kC, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (-(r / Real.sinh r ^ 3)))
  field_simp; linear_combination (-(r ^ 2 * Real.sinh r ^ 7)) * hc

theorem kC_deriv (hr : r ≠ 0) :
    HasDerivAt kC (-(2 * psW r / r ^ 2 * wC r)) r := by
  have hs := sinh_ne hr
  have h1 := (hasDerivAt_const r (-1 : ℝ)).div ((Real.hasDerivAt_sinh r).pow 2) (pow_ne_zero 2 hs)
  convert h1 using 1
  rw [psW_eq hr, wC]
  field_simp; ring

theorem pL_deriv (hr : r ≠ 0) :
    HasDerivAt pL (psh r * pL r + 2 * psW r / r ^ 2 * qL r) r := by
  have hs := sinh_ne hr
  have h1 := (((Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_cosh r)).sub (hasDerivAt_id' r)).neg.div
    ((hasDerivAt_id' r).mul (Real.hasDerivAt_sinh r)) (mul_ne_zero hr hs)
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, psh_eq hr, pL, qL, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (-(1 / (Real.sinh r * r))))
  field_simp; linear_combination (-(r ^ 5 * Real.sinh r ^ 5)) * hc

theorem qL_deriv (hr : r ≠ 0) : HasDerivAt qL (psW r * pL r) r := by
  have hs := sinh_ne hr
  have h1 := ((Real.hasDerivAt_sinh r).sub ((hasDerivAt_id' r).mul (Real.hasDerivAt_cosh r))).div
    (Real.hasDerivAt_sinh r) hs
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, pL, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (-(r / Real.sinh r ^ 2)))
  field_simp; linear_combination (-(r ^ 2 * Real.sinh r ^ 2)) * hc

theorem pC_deriv (hr : r ≠ 0) :
    HasDerivAt pC (psh r * pC r + 2 * psW r / r ^ 2 * qC r) r := by
  have hs := sinh_ne hr
  have h1 := (hasDerivAt_const r (-1 : ℝ)).div
    ((hasDerivAt_id' r).mul (Real.hasDerivAt_sinh r)) (mul_ne_zero hr hs)
  convert h1 using 1
  rw [psW_eq hr, psh_eq hr, pC, qC]
  field_simp; ring

theorem qC_deriv (hr : r ≠ 0) : HasDerivAt qC (psW r * pC r) r := by
  have hs := sinh_ne hr
  have h1 := (Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) hs
  convert h1 using 1
  have hc := cs r
  rw [psW_eq hr, pC, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (1 / Real.sinh r ^ 2))
  field_simp; linear_combination (r * Real.sinh r ^ 2) * hc

/-- 行列式は W -/
theorem det_fund (hr : r ≠ 0) : wL r * kC r - wC r * kL r = psW r := by
  have hs := sinh_ne hr
  have hc := cs r
  rw [psW_eq hr, wL, wC, kL, kC, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (r / Real.sinh r ^ 3))
  field_simp; linear_combination (r * Real.sinh r ^ 2) * hc

/-! ### 互いに逆行列 -/

theorem inv_ww (hr : r ≠ 0) : wL r * pC r + wC r * pL r = 1 := by
  have hs := sinh_ne hr
  have hc := cs r
  rw [wL, wC, pL, pC, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (1 / Real.sinh r ^ 2))
  field_simp; linear_combination (r * Real.sinh r) * hc

theorem inv_wk (hr : r ≠ 0) : wL r * qC r + wC r * qL r = 0 := by
  have hs := sinh_ne hr
  rw [wL, wC, qL, qC]
  field_simp; ring

theorem inv_kw (hr : r ≠ 0) : kL r * pC r + kC r * pL r = 0 := by
  have hs := sinh_ne hr
  rw [kL, kC, pL, pC]
  field_simp

theorem inv_kk (hr : r ≠ 0) : kL r * qC r + kC r * qL r = 1 := by
  have hs := sinh_ne hr
  have hc := cs r
  rw [kL, kC, qL, qC, ← sub_eq_zero]
  refine Eq.trans ?_ (mul_eq_zero_of_left hc (1 / Real.sinh r ^ 2))
  field_simp; linear_combination (Real.sinh r) * hc

/-! ### 定数変化法 -/

/-- (L) の解:a' = pC f + qC g、b' = pL f + qL g なら、a (wL, kL) + b (wC, kC) は (L) の解 -/
theorem solve_L (hr : r ≠ 0) {a b : ℝ → ℝ} {f g : ℝ}
    (ha : HasDerivAt a (pC r * f + qC r * g) r) (hb : HasDerivAt b (pL r * f + qL r * g) r) :
    HasDerivAt (fun t => a t * wL t + b t * wC t)
      (-(psh r * (a r * wL r + b r * wC r)) - psW r * (a r * kL r + b r * kC r) + f) r ∧
    HasDerivAt (fun t => a t * kL t + b t * kC t)
      (-(2 * psW r / r ^ 2 * (a r * wL r + b r * wC r)) + g) r := by
  constructor
  · have h := (ha.mul (wL_deriv hr)).add (hb.mul (wC_deriv hr))
    convert h using 1
    linear_combination -f * inv_ww hr - g * inv_wk hr
  · have h := (ha.mul (kL_deriv hr)).add (hb.mul (kC_deriv hr))
    convert h using 1
    linear_combination -f * inv_kw hr - g * inv_kk hr

/-- (A) の解:a' = wC s + kC t、b' = wL s + kL t なら、a (pL, qL) + b (pC, qC) は (A) の解 -/
theorem solve_A (hr : r ≠ 0) {a b : ℝ → ℝ} {s t : ℝ}
    (ha : HasDerivAt a (wC r * s + kC r * t) r) (hb : HasDerivAt b (wL r * s + kL r * t) r) :
    HasDerivAt (fun x => a x * pL x + b x * pC x)
      (psh r * (a r * pL r + b r * pC r) + 2 * psW r / r ^ 2 * (a r * qL r + b r * qC r) + s) r ∧
    HasDerivAt (fun x => a x * qL x + b x * qC x)
      (psW r * (a r * pL r + b r * pC r) + t) r := by
  constructor
  · have h := (ha.mul (pL_deriv hr)).add (hb.mul (pC_deriv hr))
    convert h using 1
    linear_combination -s * inv_ww hr - t * inv_kw hr
  · have h := (ha.mul (qL_deriv hr)).add (hb.mul (qC_deriv hr))
    convert h using 1
    linear_combination -s * inv_wk hr - t * inv_kk hr

/-! ### 重力を入れた動径の方程式の書きかえ -/

/-- ゲージ場の式の右辺 V = W(W² − 1)/r² + W h² -/
noncomputable def srcV (r W h : ℝ) : ℝ := W * (W ^ 2 - 1) / r ^ 2 + W * h ^ 2

/-- (Nσ W')' = σV を F = W' + Wh で書くと F' = hF + W K/r² + s₁、
    s₁ = (1/N − 1)V − (N'/N + σ'/σ) W' -/
theorem first_order_F (hr : r ≠ 0) {N σ W W1 h : ℝ → ℝ} {N1 σ1 W2 h1 : ℝ}
    (hN0 : N r ≠ 0) (hσ0 : σ r ≠ 0) (hN : HasDerivAt N N1 r) (hσ : HasDerivAt σ σ1 r)
    (hW : HasDerivAt W (W1 r) r) (hW1 : HasDerivAt W1 W2 r) (hh : HasDerivAt h h1 r) :
    HasDerivAt (fun t => N t * σ t * W1 t) (σ r * srcV r (W r) (h r)) r ↔
    HasDerivAt (fun t => W1 t + W t * h t)
      (h r * (W1 r + W r * h r) + W r * (r ^ 2 * h1 - (1 - W r ^ 2)) / r ^ 2
        + ((1 / N r - 1) * srcV r (W r) (h r) - (N1 / N r + σ1 / σ r) * W1 r)) r := by
  have e1 := (hN.mul hσ).mul hW1
  have e2 := hW1.add (hW.mul hh)
  have key : N r * σ r * ((h r * (W1 r + W r * h r) + W r * (r ^ 2 * h1 - (1 - W r ^ 2)) / r ^ 2
        + ((1 / N r - 1) * srcV r (W r) (h r) - (N1 / N r + σ1 / σ r) * W1 r))
        - (W2 + (W1 r * h r + W r * h1)))
      = σ r * srcV r (W r) (h r) - ((N1 * σ r + N r * σ1) * W1 r + N r * σ r * W2) := by
    unfold srcV; field_simp; ring
  constructor
  · intro H
    have h3 := H.unique e1
    rw [← h3, sub_self] at key
    have h4 := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hN0 hσ0)
    rw [sub_eq_zero.mp h4]; exact e2
  · intro H
    have h3 := H.unique e2
    rw [h3, sub_self, mul_zero] at key
    rw [sub_eq_zero.mp key.symm]; exact e1

/-- (r² Nσ h')' = 2σ W² h を K = r²h' − (1 − W²) で書くと K' = 2WF + s₂、
    s₂ = 2W²h (1/N − 1) − (N'/N + σ'/σ) r² h'。q には r² h' を入れて使う(型の上では任意の微分可能な関数) -/
theorem first_order_K {N σ W q h : ℝ → ℝ} {N1 σ1 W1 q1 : ℝ}
    (hN0 : N r ≠ 0) (hσ0 : σ r ≠ 0) (hN : HasDerivAt N N1 r) (hσ : HasDerivAt σ σ1 r)
    (hW : HasDerivAt W W1 r) (hq : HasDerivAt q q1 r) :
    HasDerivAt (fun t => N t * σ t * q t) (2 * σ r * W r ^ 2 * h r) r ↔
    HasDerivAt (fun t => q t - (1 - W t ^ 2))
      (2 * W r * (W1 + W r * h r)
        + (2 * W r ^ 2 * h r * (1 / N r - 1) - (N1 / N r + σ1 / σ r) * q r)) r := by
  have e1 := (hN.mul hσ).mul hq
  have e2 := hq.sub ((hW.pow 2).const_sub 1)
  have key : N r * σ r * ((2 * W r * (W1 + W r * h r)
        + (2 * W r ^ 2 * h r * (1 / N r - 1) - (N1 / N r + σ1 / σ r) * q r))
        - (q1 - -(((2 : ℕ) : ℝ) * W r ^ (2 - 1) * W1)))
      = 2 * σ r * W r ^ 2 * h r - ((N1 * σ r + N r * σ1) * q r + N r * σ r * q1) := by
    norm_num; field_simp; ring
  constructor
  · intro H
    have h3 := H.unique e1
    rw [← h3, sub_self] at key
    have h4 := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hN0 hσ0)
    rw [sub_eq_zero.mp h4]; exact e2
  · intro H
    have h3 := H.unique e2
    rw [h3, sub_self, mul_zero] at key
    rw [sub_eq_zero.mp key.symm]; exact e1

end CFT.PsMonopole
