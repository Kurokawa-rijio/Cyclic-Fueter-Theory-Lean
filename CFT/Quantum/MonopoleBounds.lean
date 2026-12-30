/-
  XI.7-B の重力の部分、2 段目の準備:基本解の大きさの評価(r > 0)

  ρ = 1 + r として
    W ≤ 2ρe^{−r}、0 ≤ h ≤ 2r/ρ(W < 1、h < 1 は MonopoleProfile の ps_bounds)
    |wL| ≤ 4r²e^{−r}、0 ≤ kL ≤ 2r/ρ、|wC| ≤ 2ρ²e^{−r}/r、|kC| ≤ 4ρ²e^{−2r}/r²
    |pL| ≤ 4re^{r}/ρ²、|qL| ≤ 2r²/ρ、|pC| ≤ 2ρe^{−r}/r²、0 ≤ qC ≤ ρ/r
  定数は最良ではない。証明には、四本の基本解を W、h、kL、sinh r で書いた次の式を使う。
    wL = −r h W、wC = −qC W、kC = −(W/r)²、pL = −kL sinh r/r、qL = −r h、pC = −W/r²、qC = h + 1/r

  断り:ここにあるのは具体的な関数の不等式だけで、重力を入れた解の存在はこのファイルでは示していない(`MonopoleGravity`)。
-/
import CFT.Quantum.MonopoleGravityLinear

namespace CFT.PsMonopole

open Real

variable {r : ℝ}

/-- re^{r} ≤ 2(1 + r) sinh r -/
theorem sinh_lower (hr : 0 < r) : r * exp r ≤ 2 * (1 + r) * sinh r := by
  have h1 : exp (-r) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have h2 : 1 + r ≤ exp r := by linarith [add_one_le_exp r]
  have h3 := sinh_eq r
  have h4 : (1 + r) * exp (-r) ≤ 1 + r := by nlinarith
  rw [Real.sinh_eq]
  linarith [mul_comm r (exp r)]

theorem cosh_le_expr (hr : 0 < r) : cosh r ≤ exp r := by
  have h1 : exp (-r) ≤ exp r := exp_le_exp.mpr (by linarith)
  rw [Real.cosh_eq]; linarith

/-- sinh r ≤ r cosh r -/
theorem sinh_le_mul_cosh (hr : 0 < r) : sinh r ≤ r * cosh r := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have h := (ps_bounds hr).2.2.1
  rw [psh_eq hr.ne', sub_pos, div_lt_div_iff₀ hr hs, one_mul] at h
  linarith

/-- (1 + r) sinh r ≤ 2re^{r} -/
theorem sinh_upper (hr : 0 < r) : (1 + r) * sinh r ≤ 2 * r * exp r := by
  have h1 := sinh_le_mul_cosh hr
  have h2 := cosh_le_expr hr
  have h3 : r * cosh r ≤ r * exp r := mul_le_mul_of_nonneg_left h2 hr.le
  have h4 : sinh r ≤ exp r := (sinh_lt_cosh r).le.trans h2
  have h5 : r * sinh r ≤ r * exp r := mul_le_mul_of_nonneg_left h4 hr.le
  linarith

/-! ### W と h -/

theorem bd_W (hr : 0 < r) : psW r ≤ 2 * (1 + r) * exp (-r) := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  rw [psW_eq hr.ne', div_le_iff₀ hs]
  have h := mul_le_mul_of_nonneg_right (sinh_lower hr) (exp_pos (-r)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
  linarith

theorem min_bound {x : ℝ} (hr : 0 < r) (h1 : x ≤ r) (h2 : x ≤ 1) : x ≤ 2 * r / (1 + r) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem kL_nonneg (hr : 0 < r) : 0 ≤ kL r := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have h1 : r ≤ sinh r := self_le_sinh_iff.mpr hr.le
  have h2 := one_le_cosh r
  refine div_nonneg ?_ (by positivity)
  nlinarith

theorem kL_le (hr : 0 < r) : kL r ≤ 2 * r / (1 + r) := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have hc := cs r
  refine min_bound hr ?_ ?_
  · rw [kL, div_le_iff₀ (by positivity)]
    have h1 := sinh_le_mul_cosh hr
    have h2 := cosh_pos r
    nlinarith [mul_le_mul_of_nonneg_right h1 h2.le]
  · rw [kL, div_le_one (by positivity)]
    have h1 : cosh r - sinh r = exp (-r) := cosh_sub_sinh r
    have h2 : sinh r * exp (-r) ≤ r := by
      have h3 : exp r * exp (-r) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h4 : 1 - 2 * r ≤ exp (-r) * exp (-r) := by
        rw [← exp_add]; linarith [add_one_le_exp (-r + -r)]
      rw [Real.sinh_eq]; nlinarith
    rw [← h1] at h2
    nlinarith

theorem h_nonneg (hr : 0 < r) : 0 ≤ psh r := (ps_bounds hr).2.2.1.le

theorem bd_h (hr : 0 < r) : psh r ≤ 2 * r / (1 + r) := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  refine le_trans ?_ (kL_le hr)
  have h1 : r ≤ sinh r := self_le_sinh_iff.mpr hr.le
  have e : kL r - psh r = (sinh r - r) * (sinh r + r) / (r * sinh r ^ 2) := by
    rw [kL, psh_eq hr.ne']; field_simp; ring
  have h2 : 0 ≤ kL r - psh r := by
    rw [e]; refine div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-! ### 基本解を W と h で書く -/

theorem wL_eq (hr : 0 < r) : wL r = -(r * psh r * psW r) := by
  have hs := sinh_ne hr.ne'
  rw [wL, psh_eq hr.ne', psW_eq hr.ne']; field_simp; ring

theorem qC_eq (hr : 0 < r) : qC r = psh r + 1 / r := by
  rw [qC, psh_eq hr.ne']; ring

theorem wC_eq (hr : 0 < r) : wC r = -(qC r * psW r) := by
  have hs := sinh_ne hr.ne'
  rw [wC, qC, psW_eq hr.ne']; field_simp; ring

theorem kC_eq (hr : 0 < r) : kC r = -(psW r / r) ^ 2 := by
  have hs := sinh_ne hr.ne'
  rw [kC, psW_eq hr.ne']; field_simp; ring

theorem pL_eq (hr : 0 < r) : pL r = -(kL r * (sinh r / r)) := by
  have hs := sinh_ne hr.ne'
  rw [pL, kL]; field_simp; ring

theorem qL_eq (hr : 0 < r) : qL r = -(r * psh r) := by
  have hs := sinh_ne hr.ne'
  rw [qL, psh_eq hr.ne']; field_simp; ring

theorem pC_eq (hr : 0 < r) : pC r = -(psW r / r ^ 2) := by
  have hs := sinh_ne hr.ne'
  rw [pC, psW_eq hr.ne']; field_simp; ring

/-! ### 評価 -/

theorem bd_wL (hr : 0 < r) : |wL r| ≤ 4 * r ^ 2 * exp (-r) := by
  have hW := bd_W hr
  have hW0 := (ps_bounds hr).1.1
  have hh := bd_h hr
  have hh0 := h_nonneg hr
  have hx := exp_pos (-r)
  rw [wL_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  calc r * psh r * psW r ≤ r * (2 * r / (1 + r)) * (2 * (1 + r) * exp (-r)) := by gcongr
    _ = 4 * r ^ 2 * exp (-r) := by field_simp; ring

theorem bd_kL (hr : 0 < r) : |kL r| ≤ 2 * r / (1 + r) := by
  rw [abs_of_nonneg (kL_nonneg hr)]; exact kL_le hr

theorem qC_nonneg (hr : 0 < r) : 0 ≤ qC r := by
  have hh0 := h_nonneg hr
  rw [qC_eq hr]; positivity

theorem qC_le (hr : 0 < r) : qC r ≤ (1 + r) / r := by
  have h1 := (ps_bounds hr).2.2.2
  have e : (1 + r) / r = 1 + 1 / r := by field_simp; ring
  rw [qC_eq hr, e]; linarith

theorem bd_qC (hr : 0 < r) : |qC r| ≤ (1 + r) / r := by
  rw [abs_of_nonneg (qC_nonneg hr)]; exact qC_le hr

theorem bd_wC (hr : 0 < r) : |wC r| ≤ 2 * (1 + r) ^ 2 * exp (-r) / r := by
  have hW := bd_W hr
  have hW0 := (ps_bounds hr).1.1
  have hq := qC_le hr
  have hq0 := qC_nonneg hr
  have hx := exp_pos (-r)
  rw [wC_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  calc qC r * psW r ≤ (1 + r) / r * (2 * (1 + r) * exp (-r)) := by gcongr
    _ = 2 * (1 + r) ^ 2 * exp (-r) / r := by field_simp; ring

theorem bd_kC (hr : 0 < r) : |kC r| ≤ 4 * (1 + r) ^ 2 * exp (-r) ^ 2 / r ^ 2 := by
  have hW := bd_W hr
  have hW0 := (ps_bounds hr).1.1
  have hx := exp_pos (-r)
  rw [kC_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  calc (psW r / r) ^ 2 ≤ (2 * (1 + r) * exp (-r) / r) ^ 2 := by gcongr
    _ = 4 * (1 + r) ^ 2 * exp (-r) ^ 2 / r ^ 2 := by field_simp; ring

theorem bd_pL (hr : 0 < r) : |pL r| ≤ 4 * r * exp r / (1 + r) ^ 2 := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have hk := kL_le hr
  have hk0 := kL_nonneg hr
  have hx := exp_pos r
  have h1 : sinh r / r ≤ 2 * exp r / (1 + r) := by
    rw [div_le_div_iff₀ hr (by linarith)]
    linarith [sinh_upper hr]
  rw [pL_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  calc kL r * (sinh r / r) ≤ 2 * r / (1 + r) * (2 * exp r / (1 + r)) := by gcongr
    _ = 4 * r * exp r / (1 + r) ^ 2 := by field_simp; ring

theorem bd_qL (hr : 0 < r) : |qL r| ≤ 2 * r ^ 2 / (1 + r) := by
  have hh := bd_h hr
  have hh0 := h_nonneg hr
  rw [qL_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  calc r * psh r ≤ r * (2 * r / (1 + r)) := by gcongr
    _ = 2 * r ^ 2 / (1 + r) := by ring

theorem bd_pC (hr : 0 < r) : |pC r| ≤ 2 * (1 + r) * exp (-r) / r ^ 2 := by
  have hW := bd_W hr
  have hW0 := (ps_bounds hr).1.1
  rw [pC_eq hr, abs_neg, abs_of_nonneg (by positivity)]
  gcongr

end CFT.PsMonopole
