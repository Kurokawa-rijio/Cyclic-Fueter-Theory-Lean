/-
  XI.7-B の補い:平坦な解のまわりの、半径が 9ε の重みつきの球の中で、重力を入れた単極子の動径の方程式の解はただ一つ

  線形の系 (L) の解 (w, k) と系 (A) の解 (P, Q) について (wP + kQ)' = 0 なので、同次の解と基本解の組み合わせは定数になる。
  重みによる評価から、その定数は r → 0 または r → ∞ の極限で 0 になる。だから、重みつきの評価をもつ解は積分作用素
  opP、opQ、opW、opK の値に等しく、動径の方程式の解は写像 phi の不動点になる。

  球 InBall ε は、r > 0 のすべてで
    |W − W₀| ≤ 9ε r√r e、|h − h₀| ≤ 9ε r/(√(r(1 + r))(1 + r))、|W' + Wh| ≤ 9ε r e、
    |r²h' − (1 − W²)| ≤ 9ε r²/(1 + r)²、|m| ≤ 9ε² r²/(1 + r)²(e = e^{−r/2})
  をみたすこと。

  定理:
    * homA、homL:同次の系の、重みつきの評価をもつ解は 0
    * fix_of_radial:球の中の動径の方程式の解は、phi の不動点を与える
    * unique_of_fix:球の中の解は、不動点から作った解に等しい
    * unique_explicit:0 < ε < 10⁻¹⁶ なら、球の中にあって σ → 1 となる解が存在し、r > 0 でただ一つ

  断り:
    * 球の半径は ε に比例し(m は ε²)、ε → 0 で縮む。平坦な解に近くても、この球の外にある解については何も言っていない。
      W → −W とした解は、r → 0 の条件から球の外。節をもつ解が球の中にないことは、ここでは示していない
    * InBall は、W、h だけでなく、W' + Wh と r²h' − (1 − W²) の評価も含む。境界条件(r → 0 で W → 1、h → 0、m → 0、
      r → ∞ で W → 0、h → 1)も含んでいる
    * 球対称の形の中での一意性で、4 次元の静的な解すべての中での一意性ではない。静的、電場なし、ゲージ結合 1、
      Higgs の遠方の値 1、ポテンシャル 0
-/
import CFT.Quantum.MonopoleExplicit
import Mathlib.Data.Complex.ExponentialBounds

namespace CFT.PsMonopole

open Real Set Filter Topology MeasureTheory

variable {ε r c : ℝ}

/-! ### 定数になること -/

theorem const_of {f : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt f 0 r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  have hc : ContinuousOn f (Ioi 0) := fun r hr => (h r hr).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Ioi 0)) := by
    rw [interior_Ioi]; exact fun r hr => (h r hr).differentiableAt.differentiableWithinAt
  have h1 : MonotoneOn f (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hc hd (by
    intro r hr; rw [interior_Ioi] at hr; exact (h r hr).deriv.ge)
  have h2 : AntitoneOn f (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0) hc hd (by
    intro r hr; rw [interior_Ioi] at hr; exact (h r hr).deriv.le)
  rcases le_total x y with hxy | hxy
  · exact le_antisymm (h1 hx hy hxy) (h2 hx hy hxy)
  · exact le_antisymm (h2 hy hx hxy) (h1 hy hx hxy)

/-- 定数で、0 の近くで |f| ≤ K r なら 0 -/
theorem zero_at_zero {f : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt f 0 r) {K : ℝ}
    (hb : ∀ r, 0 < r → r ≤ 1 → |f r| ≤ K * r) (hr : 0 < r) : f r = 0 := by
  have t : Tendsto (fun x : ℝ => K * x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => K * x) (𝓝 0) (𝓝 (K * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have a : |f r| ≤ 0 := by
    refine ge_of_tendsto t ?_
    filter_upwards [Ioc_mem_nhdsWithin_Ioi (left_mem_Ico.mpr one_pos)] with x hx
    rw [const_of h hr hx.1]; exact hb x hx.1 hx.2
  exact abs_eq_zero.mp (le_antisymm a (abs_nonneg _))

/-- 定数で、遠方で |f| ≤ u → 0 なら 0 -/
theorem zero_at_top {f u : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt f 0 r) (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ r, 1 ≤ r → |f r| ≤ u r) (hr : 0 < r) : f r = 0 := by
  have a : |f r| ≤ 0 := by
    refine ge_of_tendsto hu ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [const_of h hr (one_pos.trans_le hx)]; exact hb x hx
  exact abs_eq_zero.mp (le_antisymm a (abs_nonneg _))

/-! ### 同次の系 -/

/-- (A) の同次の解で、重みつきの評価をもつものは 0 -/
theorem homA {P Q : ℝ → ℝ} (hc : 0 ≤ c)
    (dP : ∀ r, 0 < r → HasDerivAt P (psh r * P r + 2 * psW r / r ^ 2 * Q r) r)
    (dQ : ∀ r, 0 < r → HasDerivAt Q (psW r * P r) r)
    (bP : ∀ r, 0 < r → |P r| ≤ c * (r * ee r)) (bQ : ∀ r, 0 < r → |Q r| ≤ c * (r ^ 2 / (1 + r) ^ 2))
    (hr : 0 < r) : P r = 0 ∧ Q r = 0 := by
  have bQ' : ∀ r, 0 < r → |Q r| ≤ c := fun r hr => (bQ r hr).trans (by
    refine mul_le_of_le_one_right hc ?_
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hr.le (by linarith) 2)
  have d1 : ∀ r, 0 < r → HasDerivAt (fun x => wL x * P x + kL x * Q x) 0 r := fun r hr =>
    (((wL_deriv hr.ne').mul (dP r hr)).add ((kL_deriv hr.ne').mul (dQ r hr))).congr_deriv (by ring)
  have d2 : ∀ r, 0 < r → HasDerivAt (fun x => wC x * P x + kC x * Q x) 0 r := fun r hr =>
    (((wC_deriv hr.ne').mul (dP r hr)).add ((kC_deriv hr.ne').mul (dQ r hr))).congr_deriv (by ring)
  have z1 : wL r * P r + kL r * Q r = 0 := by
    refine zero_at_zero (f := fun x => wL x * P x + kL x * Q x) d1 (K := 6 * c) (fun x hx hx1 => ?_) hr
    have a1 : |wL x| ≤ 4 * x := (bd_wL hx).trans (by
      have e1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have e2 := (exp_pos (-x)).le
      calc 4 * x ^ 2 * exp (-x) ≤ 4 * x ^ 2 * 1 := by gcongr
        _ ≤ 4 * x := by nlinarith)
    have a2 : |P x| ≤ c := (bP x hx).trans (by
      refine mul_le_of_le_one_right hc ?_
      calc x * ee x ≤ 1 * 1 := mul_le_mul hx1 (ee_le hx) (ee_pos x).le zero_le_one
        _ = 1 := one_mul 1)
    have a3 : |kL x| ≤ 2 * x := (bd_kL hx).trans (div_le_self (by positivity) (by linarith))
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |wL x| * |P x| + |kL x| * |Q x| ≤ 4 * x * c + 2 * x * c := by
          have := bQ' x hx
          gcongr
      _ = _ := by ring
  have z2 : wC r * P r + kC r * Q r = 0 := by
    have t : Tendsto (fun x => 96 * c * ee x) atTop (𝓝 0) := by simpa using ee_tendsto.const_mul (96 * c)
    refine zero_at_top (f := fun x => wC x * P x + kC x * Q x) d2 t (fun x hx => ?_) hr
    have hx0 : 0 < x := one_pos.trans_le hx
    have e0 := ee_pos x
    have e1 := ee_le hx0
    have e2 := rho_ee hx0
    have a1 : |wC x| * |P x| ≤ 32 * c * ee x := by
      calc |wC x| * |P x| ≤ 2 * (1 + x) ^ 2 * exp (-x) / x * (c * (x * ee x)) :=
            mul_le_mul (bd_wC hx0) (bP x hx0) (abs_nonneg _) (by positivity)
        _ = 2 * c * ((1 + x) ^ 2 * ee x) * ee x * ee x := by rw [ee_sq]; field_simp; ring
        _ ≤ 2 * c * 16 * ee x * 1 := by gcongr
        _ = _ := by ring
    have a2 : |kC x| * |Q x| ≤ 64 * c * ee x := by
      have h1 : 4 * (1 + x) ^ 2 * exp (-x) ^ 2 / x ^ 2 ≤ 4 * (1 + x) ^ 2 * exp (-x) ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ hx)
      calc |kC x| * |Q x| ≤ 4 * (1 + x) ^ 2 * exp (-x) ^ 2 * c :=
            mul_le_mul ((bd_kC hx0).trans h1) (bQ' x hx0) (abs_nonneg _) (by positivity)
        _ = 4 * c * ((1 + x) ^ 2 * ee x) * ee x * (ee x * ee x) := by rw [ee_sq]; ring
        _ ≤ 4 * c * 16 * ee x * (1 * 1) := by gcongr
        _ = _ := by ring
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith
  have hr' := hr.ne'
  constructor
  · linear_combination pC r * z1 + pL r * z2 - P r * inv_ww hr' - Q r * inv_kw hr'
  · linear_combination qC r * z1 + qL r * z2 - P r * inv_wk hr' - Q r * inv_kk hr'

/-- (L) の同次の解で、重みつきの評価をもつものは 0 -/
theorem homL {w k : ℝ → ℝ} (hc : 0 ≤ c)
    (dw : ∀ r, 0 < r → HasDerivAt w (-(psh r * w r) - psW r * k r) r)
    (dk : ∀ r, 0 < r → HasDerivAt k (-(2 * psW r / r ^ 2 * w r)) r)
    (bw : ∀ r, 0 < r → |w r| ≤ c * (r * √r * ee r)) (bk : ∀ r, 0 < r → |k r| ≤ c * (r / (yy r * (1 + r))))
    (hr : 0 < r) : w r = 0 ∧ k r = 0 := by
  have d1 : ∀ r, 0 < r → HasDerivAt (fun x => pL x * w x + qL x * k x) 0 r := fun r hr =>
    (((pL_deriv hr.ne').mul (dw r hr)).add ((qL_deriv hr.ne').mul (dk r hr))).congr_deriv (by ring)
  have d2 : ∀ r, 0 < r → HasDerivAt (fun x => pC x * w x + qC x * k x) 0 r := fun r hr =>
    (((pC_deriv hr.ne').mul (dw r hr)).add ((qC_deriv hr.ne').mul (dk r hr))).congr_deriv (by ring)
  have z1 : pL r * w r + qL r * k r = 0 := by
    refine zero_at_zero (f := fun x => pL x * w x + qL x * k x) d1 (K := 14 * c) (fun x hx hx1 => ?_) hr
    have a1 : |pL x| ≤ 12 * x := (bd_pL hx).trans (by
      have e1 : exp x ≤ 3 := (exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
      have e2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      calc 4 * x * exp x / (1 + x) ^ 2 ≤ 4 * x * exp x := div_le_self (by positivity) e2
        _ ≤ 4 * x * 3 := by gcongr
        _ = _ := by ring)
    have a2 : |w x| ≤ c := (bw x hx).trans (by
      refine mul_le_of_le_one_right hc ?_
      have e1 : √x ≤ 1 := sqrt_le_one.mpr hx1
      calc x * √x * ee x ≤ 1 * 1 * 1 := by
            have := ee_le hx
            have := (ee_pos x).le
            gcongr
        _ = 1 := by norm_num)
    have a3 : |qL x| ≤ 2 * x := (bd_qL hx).trans (by
      calc 2 * x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := div_le_self (by positivity) (by linarith)
        _ ≤ 2 * x := by nlinarith)
    have a4 : |k x| ≤ c := (bk x hx).trans (by
      refine mul_le_of_le_one_right hc ?_
      have hy := yy_pos hx
      rw [div_le_one (by positivity)]
      nlinarith [yy_ge hx, mul_pos hy hx])
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |pL x| * |w x| + |qL x| * |k x| ≤ 12 * x * c + 2 * x * c := by gcongr
      _ = _ := by ring
  have z2 : pC r * w r + qC r * k r = 0 := by
    have t : Tendsto (fun x => 2 * c * ee x + c * (1 / yy x)) atTop (𝓝 0) := by
      simpa using (ee_tendsto.const_mul (2 * c)).add (cmpY_tendsto.const_mul c)
    refine zero_at_top (f := fun x => pC x * w x + qC x * k x) d2 t (fun x hx => ?_) hr
    have hx0 : 0 < x := one_pos.trans_le hx
    have e0 := ee_pos x
    have e2 := rho_ee2 x
    have hy := yy_pos hx0
    have s1 : √x ≤ x := by
      rw [sqrt_le_left hx0.le]; nlinarith
    have a1 : |pC x| * |w x| ≤ 2 * c * ee x := by
      calc |pC x| * |w x| ≤ 2 * (1 + x) * exp (-x) / x ^ 2 * (c * (x * √x * ee x)) :=
            mul_le_mul (bd_pC hx0) (bw x hx0) (abs_nonneg _) (by positivity)
        _ ≤ 2 * (1 + x) * exp (-x) / x ^ 2 * (c * (x * x * ee x)) := by gcongr
        _ = 2 * c * ((1 + x) * ee x ^ 2) * ee x := by rw [ee_sq]; field_simp; ring
        _ ≤ 2 * c * 1 * ee x := by gcongr
        _ = _ := by ring
    have a2 : |qC x| * |k x| ≤ c * (1 / yy x) := by
      calc |qC x| * |k x| ≤ (1 + x) / x * (c * (x / (yy x * (1 + x)))) :=
            mul_le_mul (bd_qC hx0) (bk x hx0) (abs_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith
  have hr' := hr.ne'
  constructor
  · linear_combination wC r * z1 + wL r * z2 - w r * inv_ww hr' - k r * inv_wk hr'
  · linear_combination kC r * z1 + kL r * z2 - w r * inv_kw hr' - k r * inv_kk hr'

/-! ### 動径の方程式の解 → 不動点 -/

/-- 平坦な解のまわりの重みつきの球(半径 9) -/
structure InBall (ε : ℝ) (W W1 h h1 m : ℝ → ℝ) : Prop where
  bW : ∀ r, 0 < r → |W r - psW r| ≤ 9 * ε * (r * √r * ee r)
  bh : ∀ r, 0 < r → |h r - psh r| ≤ 9 * ε * (r / (yy r * (1 + r)))
  bF : ∀ r, 0 < r → |W1 r + W r * h r| ≤ 9 * ε * (r * ee r)
  bK : ∀ r, 0 < r → |r ^ 2 * h1 r - (1 - W r ^ 2)| ≤ 9 * ε * (r ^ 2 / (1 + r) ^ 2)
  bm : ∀ r, 0 < r → |m r| ≤ 9 * ε ^ 2 * (r ^ 2 / (1 + r) ^ 2)

/-- 解を重みで割ったもの -/
noncomputable def ofSol (ε : ℝ) (W W1 h h1 m : ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  ![fun r => (W r - psW r) / ε / wz 3 0 1 r,
    fun r => (h r - psh r) / ε / wz 1 (-3) 0 r,
    fun r => (W1 r + W r * h r) / ε / wz 2 0 1 r,
    fun r => (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / wz 4 (-4) 0 r,
    fun r => m r / ε ^ 2 / wz 4 (-4) 0 r]

section conv
variable {W W1 h h1 m σ : ℝ → ℝ}

theorem os_tW (hr : 0 < r) : tW ε r (at' (ofSol ε W W1 h h1 m) r) = (W r - psW r) / ε :=
  mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'
theorem os_tK (hr : 0 < r) : tK ε r (at' (ofSol ε W W1 h h1 m) r) = (h r - psh r) / ε :=
  mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'
theorem os_tP (hr : 0 < r) : tP ε r (at' (ofSol ε W W1 h h1 m) r) = (W1 r + W r * h r) / ε :=
  mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'
theorem os_tQ (hr : 0 < r) : tQ ε r (at' (ofSol ε W W1 h h1 m) r) = (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε :=
  mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'
theorem os_tM (hr : 0 < r) : tM ε r (at' (ofSol ε W W1 h h1 m) r) = m r / ε ^ 2 :=
  mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

theorem os_gW (h0 : 0 < ε) (hr : 0 < r) : gW ε r (at' (ofSol ε W W1 h h1 m) r) = W r := by
  rw [gW, os_tW hr, mul_div_cancel₀ _ h0.ne']; ring
theorem os_gH (h0 : 0 < ε) (hr : 0 < r) : gH ε r (at' (ofSol ε W W1 h h1 m) r) = h r := by
  rw [gH, os_tK hr, mul_div_cancel₀ _ h0.ne']; ring
theorem os_gW1 (h0 : 0 < ε) (hr : 0 < r) : gW1 ε r (at' (ofSol ε W W1 h h1 m) r) = W1 r := by
  rw [gW1, os_tP hr, os_gW h0 hr, os_gH h0 hr, mul_div_cancel₀ _ h0.ne']; ring
theorem os_gR (h0 : 0 < ε) (hr : 0 < r) : gR ε r (at' (ofSol ε W W1 h h1 m) r) = r ^ 2 * h1 r := by
  rw [gR, gU_eq, os_tQ hr, os_gW h0 hr, mul_div_cancel₀ _ h0.ne']; ring
theorem os_gN (h0 : 0 < ε) (hr : 0 < r) : gN ε r (at' (ofSol ε W W1 h h1 m) r) = 1 - 2 * m r / r := by
  have h0' := h0.ne'
  rw [gN, os_tM hr]; field_simp; ring

variable (R : RadialEYMH (ε ^ 2) W W1 h h1 m σ) (I : InBall ε W W1 h h1 m)

theorem os_bd {x w : ℝ} (h0 : 0 < ε) (hw : 0 < w) (hx : |x| ≤ 9 * ε * w) : |x / ε / w| ≤ 9 := by
  rw [div_div, abs_div, abs_of_pos (mul_pos h0 hw), div_le_iff₀ (mul_pos h0 hw)]; linarith

include R I in
theorem os_good (h0 : 0 < ε) : Good 9 (ofSol ε W W1 h h1 m) := by
  have cw : ∀ (a b : ℤ) (c : ℕ), ContinuousOn (wz a b c) (Ioi 0) := fun a b c =>
    (Cl.wt (R := 9) (n := 0) a b c).cont (1 / 9) (fun _ _ => 0) ⟨by norm_num, by norm_num, by norm_num⟩
      (fun _ => continuousOn_const) (fun _ _ _ => by norm_num)
  have nw : ∀ (a b : ℤ) (c : ℕ), ∀ x ∈ Ioi (0 : ℝ), wz a b c x ≠ 0 := fun a b c x hx => (wz_pos hx a b c).ne'
  have cW : ContinuousOn W (Ioi 0) := fun r hr => (R.dW r hr).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (Ioi 0) := fun r hr => (R.dh r hr).continuousAt.continuousWithinAt
  have cm : ContinuousOn m (Ioi 0) := fun r hr => (R.mass r hr).continuousAt.continuousWithinAt
  have cσ : ContinuousOn σ (Ioi 0) := fun r hr => (R.lapse r hr).continuousAt.continuousWithinAt
  have cN : ContinuousOn (fun t => 1 - 2 * m t / t) (Ioi 0) :=
    continuousOn_const.sub ((continuousOn_const.mul cm).div continuousOn_id fun x hx => ne_of_gt hx)
  have cW1 : ContinuousOn W1 (Ioi 0) := by
    have a : ContinuousOn (fun t => (1 - 2 * m t / t) * σ t * W1 t) (Ioi 0) :=
      fun r hr => (R.ym r hr).continuousAt.continuousWithinAt
    refine (a.div (cN.mul cσ) fun x hx => (mul_pos (R.Npos x hx) (R.σpos x hx)).ne').congr fun x hx => ?_
    exact (mul_div_cancel_left₀ _ (mul_pos (R.Npos x hx) (R.σpos x hx)).ne').symm
  have ch1 : ContinuousOn h1 (Ioi 0) := by
    have a : ContinuousOn (fun t => t ^ 2 * ((1 - 2 * m t / t) * σ t) * h1 t) (Ioi 0) :=
      fun r hr => (R.higgs r hr).continuousAt.continuousWithinAt
    have p : ∀ x ∈ Ioi (0 : ℝ), x ^ 2 * ((1 - 2 * m x / x) * σ x) ≠ 0 := fun x hx =>
      (mul_pos (pow_pos hx 2) (mul_pos (R.Npos x hx) (R.σpos x hx))).ne'
    refine (a.div ((continuousOn_id.pow 2).mul (cN.mul cσ)) p).congr fun x hx => ?_
    exact (mul_div_cancel_left₀ _ (p x hx)).symm
  have hh := h0.ne'
  have c0 : ContinuousOn psW (Ioi 0) := psW_contDiff.continuous.continuousOn
  have c1 : ContinuousOn psh (Ioi 0) := psh_contDiff.continuous.continuousOn
  constructor
  · intro i
    fin_cases i
    · exact ((cW.sub c0).div_const ε).div (cw 3 0 1) (nw 3 0 1)
    · exact ((ch.sub c1).div_const ε).div (cw 1 (-3) 0) (nw 1 (-3) 0)
    · exact ((cW1.add (cW.mul ch)).div_const ε).div (cw 2 0 1) (nw 2 0 1)
    · exact ((((continuousOn_id.pow 2).mul ch1).sub (continuousOn_const.sub (cW.pow 2))).div_const ε).div
        (cw 4 (-4) 0) (nw 4 (-4) 0)
    · exact (cm.div_const (ε ^ 2)).div (cw 4 (-4) 0) (nw 4 (-4) 0)
  · intro i r hr
    fin_cases i
    · exact os_bd h0 (wz_pos hr 3 0 1) (by rw [w301 hr]; exact I.bW r hr)
    · exact os_bd h0 (wz_pos hr 1 (-3) 0) (by rw [w130 hr]; exact I.bh r hr)
    · exact os_bd h0 (wz_pos hr 2 0 1) (by rw [w201 hr]; exact I.bF r hr)
    · exact os_bd h0 (wz_pos hr 4 (-4) 0) (by rw [w440 hr]; exact I.bK r hr)
    · have hw := wz_pos hr 4 (-4) 0
      have hp := mul_pos (pow_pos h0 2) hw
      show |m r / ε ^ 2 / wz 4 (-4) 0 r| ≤ 9
      rw [div_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have := I.bm r hr
      rw [← w440 hr] at this
      linarith

theorem quot_bd {x w : ℝ} (h0 : 0 < ε) (hx : |x| ≤ 9 * ε * w) : |x / ε / ε| ≤ 9 / ε * w := by
  rw [div_div, abs_div, abs_of_pos (mul_pos h0 h0), div_le_iff₀ (mul_pos h0 h0)]
  refine hx.trans (le_of_eq ?_)
  have := h0.ne'
  field_simp; ring

include R I in
/-- 球の中の動径の方程式の解は、phi の不動点 -/
theorem fix_of_radial (hε : Adm 9 ε) : ∀ i r, 0 < r →
    ofSol ε W W1 h h1 m i r = phi ε (ofSol ε W W1 h h1 m) i r := by
  have h0 := hε.pos
  have hh := h0.ne'
  have H := con_nine
  have hV := os_good R I h0
  obtain ⟨V, hVd⟩ : ∃ V, V = ofSol ε W W1 h h1 m := ⟨_, rfl⟩
  have oW : ∀ r, 0 < r → tW ε r (at' V r) = (W r - psW r) / ε := fun r hr => by rw [hVd]; exact os_tW hr
  have oK : ∀ r, 0 < r → tK ε r (at' V r) = (h r - psh r) / ε := fun r hr => by rw [hVd]; exact os_tK hr
  have oP : ∀ r, 0 < r → tP ε r (at' V r) = (W1 r + W r * h r) / ε := fun r hr => by rw [hVd]; exact os_tP hr
  have oQ : ∀ r, 0 < r → tQ ε r (at' V r) = (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε := fun r hr => by
    rw [hVd]; exact os_tQ hr
  have oM : ∀ r, 0 < r → tM ε r (at' V r) = m r / ε ^ 2 := fun r hr => by rw [hVd]; exact os_tM hr
  have ogW : ∀ r, 0 < r → gW ε r (at' V r) = W r := fun r hr => by rw [hVd]; exact os_gW h0 hr
  have ogH : ∀ r, 0 < r → gH ε r (at' V r) = h r := fun r hr => by rw [hVd]; exact os_gH h0 hr
  have ogW1 : ∀ r, 0 < r → gW1 ε r (at' V r) = W1 r := fun r hr => by rw [hVd]; exact os_gW1 h0 hr
  have ogR : ∀ r, 0 < r → gR ε r (at' V r) = r ^ 2 * h1 r := fun r hr => by rw [hVd]; exact os_gR h0 hr
  have ogN : ∀ r, 0 < r → gN ε r (at' V r) = 1 - 2 * m r / r := fun r hr => by rw [hVd]; exact os_gN h0 hr
  rw [← hVd] at hV ⊢
  have hE : ∀ r, 0 < r → mass ε r (at' V r) = (1 - 2 * m r / r) * W1 r ^ 2 + (1 - W r ^ 2) ^ 2 / (2 * r ^ 2)
      + r ^ 2 * (1 - 2 * m r / r) * h1 r ^ 2 / 2 + W r ^ 2 * h r ^ 2 := by
    intro r hr
    have hr' := hr.ne'
    rw [mass, gU_eq, ogN r hr, ogW1 r hr, ogW r hr, ogR r hr, ogH r hr]
    generalize 1 - 2 * m r / r = n
    field_simp; ring
  -- N、σ の微分
  have dN : ∀ r, 0 < r → HasDerivAt (fun t => 1 - 2 * m t / t)
      (ε ^ 2 * (2 * (tM ε r (at' V r) * (1 / r ^ 2)) - 2 * (mass ε r (at' V r) * (1 / r ^ 1)))) r := by
    intro r hr
    have hr' := hr.ne'
    have a := (((R.mass r hr).const_mul 2).div (hasDerivAt_id' r) hr').const_sub 1
    refine a.congr_deriv ?_
    rw [hE r hr, oM r hr]
    generalize (1 - 2 * m r / r) * W1 r ^ 2 + (1 - W r ^ 2) ^ 2 / (2 * r ^ 2)
        + r ^ 2 * (1 - 2 * m r / r) * h1 r ^ 2 / 2 + W r ^ 2 * h r ^ 2 = E
    field_simp; ring
  have hNσ : ∀ r, 0 < r →
      ε ^ 2 * (2 * (tM ε r (at' V r) * (1 / r ^ 2)) - 2 * (mass ε r (at' V r) * (1 / r ^ 1))) / (1 - 2 * m r / r)
        + σ r * (ε ^ 2 * (2 * W1 r ^ 2 / r + r * h1 r ^ 2)) / σ r = ε ^ 2 * pee ε r (at' V r) := by
    intro r hr
    have hr' := hr.ne'
    have x : 2 * W1 r ^ 2 / r + r * h1 r ^ 2 = 2 * (W1 r * W1 r * (1 / r ^ 1))
        + r ^ 2 * h1 r * (r ^ 2 * h1 r) * (1 / r ^ 3) := by field_simp; ring
    rw [mul_div_cancel_left₀ _ (R.σpos r hr).ne', pee, ogN r hr, ogW1 r hr, ogR r hr, x, div_eq_mul_inv]
    ring
  have hG : ∀ r, 0 < r → 1 / (1 - 2 * m r / r) - 1 = ε ^ 2 * gG ε r (at' V r) := by
    intro r hr
    have a := gG_eq (ε := ε) (V := V) hr (by rw [ogN r hr]; exact (R.Npos r hr).ne')
    rwa [ogN r hr] at a
  have dW1 : ∀ r, 0 < r → ∃ x, HasDerivAt W1 x r := by
    intro r hr
    have a := (R.ym r hr).div ((dN r hr).mul (R.lapse r hr)) (mul_pos (R.Npos r hr) (R.σpos r hr)).ne'
    refine ⟨_, a.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (mul_div_cancel_left₀ _ (mul_pos (R.Npos t ht) (R.σpos t ht)).ne').symm
  have dq : ∀ r, 0 < r → ∃ x, HasDerivAt (fun t => t ^ 2 * h1 t) x r := by
    intro r hr
    have a := (R.higgs r hr).div ((dN r hr).mul (R.lapse r hr)) (mul_pos (R.Npos r hr) (R.σpos r hr)).ne'
    refine ⟨_, a.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have n := (mul_pos (R.Npos t ht) (R.σpos t ht)).ne'
    show t ^ 2 * h1 t = t ^ 2 * ((1 - 2 * m t / t) * σ t) * h1 t / ((1 - 2 * m t / t) * σ t)
    rw [eq_div_iff n]; ring
  -- F と K の 1 階の方程式
  have dF : ∀ r, 0 < r → HasDerivAt (fun t => (W1 t + W t * h t) / ε / ε)
      (psh r * ((W1 r + W r * h r) / ε / ε)
        + 2 * psW r / r ^ 2 * ((r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / ε / 2) + S1 ε V r) r := by
    intro r hr
    have hr' := hr.ne'
    obtain ⟨x, hx⟩ := dW1 r hr
    have a := (first_order_F hr' (N := fun t => 1 - 2 * m t / t) (σ := σ) (R.Npos r hr).ne' (R.σpos r hr).ne' (dN r hr) (R.lapse r hr) (R.dW r hr) hx
      (R.dh r hr)).mp (R.ym r hr)
    refine ((a.div_const ε).div_const ε).congr_deriv ?_
    rw [hG r hr, hNσ r hr]
    show _ = _ + src1 ε r (at' V r)
    have e2 : srcV r (W r) (h r) = -(W r * (1 - W r ^ 2) * (1 / r ^ 2)) + W r * (h r * h r) := by
      rw [srcV]; ring
    rw [e2, src1, gU_eq, ogW r hr, ogH r hr, ogW1 r hr, oK r hr, oP r hr, oW r hr, oQ r hr]
    generalize gG ε r (at' V r) = gg0
    generalize pee ε r (at' V r) = pp
    generalize r ^ 2 * h1 r - (1 - W r ^ 2) = K
    generalize eF : W1 r + W r * h r = F
    field_simp; ring
  have dK : ∀ r, 0 < r → HasDerivAt (fun t => (t ^ 2 * h1 t - (1 - W t ^ 2)) / ε / ε / 2)
      (psW r * ((W1 r + W r * h r) / ε / ε) + S2 ε V r) r := by
    intro r hr
    have hr' := hr.ne'
    obtain ⟨x, hx⟩ := dq r hr
    have a := (first_order_K (N := fun t => 1 - 2 * m t / t) (σ := σ) (h := h) (R.Npos r hr).ne' (R.σpos r hr).ne' (dN r hr) (R.lapse r hr) (R.dW r hr) hx).mp
      ((R.higgs r hr).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        show (1 - 2 * m t / t) * σ t * (t ^ 2 * h1 t) = t ^ 2 * ((1 - 2 * m t / t) * σ t) * h1 t
        ring))
    refine (((a.div_const ε).div_const ε).div_const 2).congr_deriv ?_
    rw [hG r hr, hNσ r hr]
    show _ = _ + src2 ε r (at' V r)
    rw [src2, ogW r hr, ogH r hr, ogR r hr, oP r hr, oW r hr]
    generalize gG ε r (at' V r) = gg0
    generalize pee ε r (at' V r) = pp
    generalize W1 r + W r * h r = F
    field_simp; ring
  -- (A) の部分
  have A : ∀ r, 0 < r → (W1 r + W r * h r) / ε / ε = Ph ε V r ∧
      (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / ε / 2 = Qh ε V r := by
    intro r hr
    have sA := srcA H hε hV
    have hc : (0 : ℝ) ≤ 9 / ε + 600000 * 1000000 := by positivity
    have z := homA (c := 9 / ε + 600000 * 1000000)
      (P := fun t => (W1 t + W t * h t) / ε / ε - Ph ε V t)
      (Q := fun t => (t ^ 2 * h1 t - (1 - W t ^ 2)) / ε / ε / 2 - Qh ε V t) hc
      (fun r hr => ((dF r hr).sub (solA sA hr).1).congr_deriv (by
        show _ = psh r * (_ - Ph ε V r) + 2 * psW r / r ^ 2 * (_ - Qh ε V r)
        unfold Ph Qh; ring))
      (fun r hr => ((dK r hr).sub (solA sA hr).2).congr_deriv (by
        show _ = psW r * (_ - Ph ε V r)
        unfold Ph; ring))
      (fun r hr => by
        refine (abs_sub _ _).trans ?_
        have b1 := bdP sA hr
        have b2 := quot_bd h0 (I.bF r hr)
        have b3 : |Ph ε V r| ≤ 600000 * 1000000 * (r * ee r) := b1
        rw [add_mul]; exact add_le_add b2 b3)
      (fun r hr => by
        refine (abs_sub _ _).trans ?_
        have b1 := bdQ sA hr
        have hw : 0 ≤ r ^ 2 / (1 + r) ^ 2 := by positivity
        have b2 : |(r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / ε / 2| ≤ 9 / ε * (r ^ 2 / (1 + r) ^ 2) := by
          have x := quot_bd h0 (I.bK r hr)
          rw [abs_div, abs_two]
          linarith [abs_nonneg ((r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / ε)]
        have b3 : |Qh ε V r| ≤ 600000 * 1000000 * (r ^ 2 / (1 + r) ^ 2) := b1
        rw [add_mul]; exact add_le_add b2 b3) hr
    exact ⟨sub_eq_zero.mp z.1, sub_eq_zero.mp z.2⟩
  -- (L) の部分
  have dw : ∀ r, 0 < r → HasDerivAt (fun t => (W t - psW t) / ε / ε)
      (-(psh r * ((W r - psW r) / ε / ε)) - psW r * ((h r - psh r) / ε / ε) + ff ε V r) r := by
    intro r hr
    refine ((((R.dW r hr).sub (psW_deriv r)).div_const ε).div_const ε).congr_deriv ?_
    have e1 : ff ε V r = Ph ε V r - tW ε r (at' V r) * tK ε r (at' V r) := rfl
    rw [e1, ← (A r hr).1, oW r hr, oK r hr]
    field_simp; ring
  have dk : ∀ r, 0 < r → HasDerivAt (fun t => (h t - psh t) / ε / ε)
      (-(2 * psW r / r ^ 2 * ((W r - psW r) / ε / ε)) + gg ε V r) r := by
    intro r hr
    have hr' := hr.ne'
    refine ((((R.dh r hr).sub (psh_hasDerivAt hr')).div_const ε).div_const ε).congr_deriv ?_
    have e1 : gg ε V r = 2 * Qh ε V r / r ^ 2 - tW ε r (at' V r) * tW ε r (at' V r) * (1 / r ^ 2) := rfl
    rw [e1, ← (A r hr).2, oW r hr]
    field_simp; ring
  have B : ∀ r, 0 < r → (W r - psW r) / ε / ε = opW (ff ε V) (gg ε V) r ∧
      (h r - psh r) / ε / ε = opK (ff ε V) (gg ε V) r := by
    intro r hr
    have sL := srcL H hε hV
    have hc : (0 : ℝ) ≤ 9 / ε + 400 * (2000000 * 1000000) := by positivity
    have z := homL (c := 9 / ε + 400 * (2000000 * 1000000))
      (w := fun t => (W t - psW t) / ε / ε - opW (ff ε V) (gg ε V) t)
      (k := fun t => (h t - psh t) / ε / ε - opK (ff ε V) (gg ε V) t) hc
      (fun r hr => ((dw r hr).sub (solL sL hr).1).congr_deriv (by ring))
      (fun r hr => ((dk r hr).sub (solL sL hr).2).congr_deriv (by ring))
      (fun r hr => by
        refine (abs_sub _ _).trans ?_
        rw [add_mul]; exact add_le_add (quot_bd h0 (I.bW r hr)) (bdW sL hr))
      (fun r hr => by
        refine (abs_sub _ _).trans ?_
        rw [add_mul]; exact add_le_add (quot_bd h0 (I.bh r hr)) (bdK sL hr)) hr
    exact ⟨sub_eq_zero.mp z.1, sub_eq_zero.mp z.2⟩
  -- 質量の関数
  have D : ∀ r, 0 < r → m r / ε ^ 2 = mh ε V r := by
    intro r hr
    have d : ∀ r, 0 < r → HasDerivAt (fun t => m t / ε ^ 2 - mh ε V t) 0 r := by
      intro r hr
      refine (((R.mass r hr).div_const (ε ^ 2)).sub (mh_deriv H hε hV hr)).congr_deriv ?_
      rw [hE r hr, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh), sub_self]
    refine sub_eq_zero.mp (zero_at_zero (f := fun t => m t / ε ^ 2 - mh ε V t) d (K := 1000009) (fun x hx hx1 => ?_) hr)
    have hw : x ^ 2 / (1 + x) ^ 2 ≤ x := by
      calc x ^ 2 / (1 + x) ^ 2 ≤ x ^ 2 := div_le_self (by positivity) (one_le_pow₀ (by linarith))
        _ ≤ x := by nlinarith
    have b1 : |m x / ε ^ 2| ≤ 9 * (x ^ 2 / (1 + x) ^ 2) := by
      rw [abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
      linarith [I.bm x hx]
    have b2 := (mh_int H hε hV hx).2
    refine (abs_sub _ _).trans ?_
    linarith
  have two : ∀ {x o : ℝ}, x / ε / ε = o → x / ε = ε * o := by
    intro x o hx
    rw [← hx]; field_simp; ring
  intro i r hr
  fin_cases i
  · have e : V 0 r = (W r - psW r) / ε / wz 3 0 1 r := by rw [hVd]; rfl
    show V 0 r = ε * opW (ff ε V) (gg ε V) r / wz 3 0 1 r
    rw [e, two (B r hr).1]
  · have e : V 1 r = (h r - psh r) / ε / wz 1 (-3) 0 r := by rw [hVd]; rfl
    show V 1 r = ε * opK (ff ε V) (gg ε V) r / wz 1 (-3) 0 r
    rw [e, two (B r hr).2]
  · have e : V 2 r = (W1 r + W r * h r) / ε / wz 2 0 1 r := by rw [hVd]; rfl
    show V 2 r = ε * Ph ε V r / wz 2 0 1 r
    rw [e, two (A r hr).1]
  · have e : V 3 r = (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / wz 4 (-4) 0 r := by rw [hVd]; rfl
    show V 3 r = ε * (2 * Qh ε V r) / wz 4 (-4) 0 r
    have e2 : (r ^ 2 * h1 r - (1 - W r ^ 2)) / ε / ε = 2 * Qh ε V r := by rw [← (A r hr).2]; ring
    rw [e, two e2]
  · have e : V 4 r = m r / ε ^ 2 / wz 4 (-4) 0 r := by rw [hVd]; rfl
    show V 4 r = mh ε V r / wz 4 (-4) 0 r
    rw [e, D r hr]

end conv

/-- 不動点から作った解は球の中にある -/
theorem ball_of_good {V : Fin 5 → ℝ → ℝ} (h0 : 0 < ε) (hV : Good 9 V) :
    InBall ε (sW ε V) (sW1 ε V) (sH ε V) (fun r => sR ε V r / r ^ 2) (sM ε V) := by
  have key : ∀ {w x : ℝ}, 0 < w → |x| ≤ 9 → |ε * (w * x)| ≤ 9 * ε * w := by
    intro w x hw hx
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hw]
    calc ε * (w * |x|) ≤ ε * (w * 9) := by gcongr
      _ = _ := by ring
  constructor
  · intro r hr
    have a := key (wz_pos hr 3 0 1) (hV.2 0 r hr)
    rw [w301 hr] at a
    refine le_trans (le_of_eq ?_) a
    congr 1
    show psW r + ε * (wz 3 0 1 r * V 0 r) - psW r = _
    rw [w301 hr]; ring
  · intro r hr
    have a := key (wz_pos hr 1 (-3) 0) (hV.2 1 r hr)
    rw [w130 hr] at a
    refine le_trans (le_of_eq ?_) a
    congr 1
    show psh r + ε * (wz 1 (-3) 0 r * V 1 r) - psh r = _
    rw [w130 hr]; ring
  · intro r hr
    have a := key (wz_pos hr 2 0 1) (hV.2 2 r hr)
    rw [w201 hr] at a
    refine le_trans (le_of_eq ?_) a
    congr 1
    show ε * (wz 2 0 1 r * V 2 r) - gW ε r (at' V r) * gH ε r (at' V r) + gW ε r (at' V r) * gH ε r (at' V r) = _
    rw [w201 hr]; ring
  · intro r hr
    have a := key (wz_pos hr 4 (-4) 0) (hV.2 3 r hr)
    rw [w440 hr] at a
    refine le_trans (le_of_eq ?_) a
    congr 1
    show r ^ 2 * (gR ε r (at' V r) / r ^ 2) - (1 - gW ε r (at' V r) ^ 2) = _
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne'), ← gU_eq]
    show ε * (wz 4 (-4) 0 r * V 3 r) + gU ε r (at' V r) - gU ε r (at' V r) = _
    rw [w440 hr]; ring
  · intro r hr
    have hw := wz_pos hr 4 (-4) 0
    show |ε ^ 2 * (wz 4 (-4) 0 r * V 4 r)| ≤ _
    rw [← w440 hr, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (pow_pos h0 2)]
    calc ε ^ 2 * (wz 4 (-4) 0 r * |V 4 r|) ≤ ε ^ 2 * (wz 4 (-4) 0 r * 9) := by
          have := hV.2 4 r hr
          gcongr
      _ = _ := by ring

/-- σ は、σ → 1 で一つに決まる -/
theorem sigma_unique {σ σ' q : ℝ → ℝ} (p : ∀ r, 0 < r → 0 < σ r)
    (d : ∀ r, 0 < r → HasDerivAt σ (σ r * q r) r) (d' : ∀ r, 0 < r → HasDerivAt σ' (σ' r * q r) r)
    (t : Tendsto σ atTop (𝓝 1)) (t' : Tendsto σ' atTop (𝓝 1)) (hr : 0 < r) : σ' r = σ r := by
  have z : ∀ r, 0 < r → HasDerivAt (fun x => σ' x / σ x) 0 r := fun r hr =>
    ((d' r hr).div (d r hr) (p r hr).ne').congr_deriv (by
      have := (p r hr).ne'
      field_simp; ring)
  have l : Tendsto (fun x => σ' x / σ x) atTop (𝓝 (1 / 1)) := t'.div t one_ne_zero
  have c : Tendsto (fun x => σ' x / σ x) atTop (𝓝 (σ' r / σ r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using const_of z hr hx
  have e := tendsto_nhds_unique c l
  rwa [div_one, div_eq_one_iff_eq (p r hr).ne'] at e

/-- 球の中の解は、不動点 V から作った解に等しい -/
theorem unique_of_fix (h0 : 0 < ε) (hε : Adm 9 ε) {V : Fin 5 → ℝ → ℝ} (hV : Good 9 V)
    (hf : ∀ i r, 0 < r → V i r = phi ε V i r)
    (hu : ∀ V', Good 9 V' → (∀ i r, 0 < r → V' i r = phi ε V' i r) → ∀ i r, 0 < r → V' i r = V i r)
    {W' W1' h' h1' m' σ' : ℝ → ℝ} (R : RadialEYMH (ε ^ 2) W' W1' h' h1' m' σ') (I : InBall ε W' W1' h' h1' m')
    (T : Tendsto σ' atTop (𝓝 1)) : ∀ r, 0 < r → W' r = sW ε V r ∧ W1' r = sW1 ε V r ∧ h' r = sH ε V r
      ∧ h1' r = sR ε V r / r ^ 2 ∧ m' r = sM ε V r ∧ σ' r = sS ε V r := by
  have Rs := radial_of_fix con_nine hε hV hf
  have e : ∀ r, 0 < r → at' (ofSol ε W' W1' h' h1' m') r = at' V r := fun r hr => by
    funext i
    exact hu _ (os_good R I h0) (fix_of_radial R I hε) i r hr
  have e1 : ∀ r, 0 < r → W' r = sW ε V r := fun r hr => by
    rw [← os_gW (W := W') (W1 := W1') (h := h') (h1 := h1') (m := m') h0 hr, e r hr]; rfl
  have e2 : ∀ r, 0 < r → W1' r = sW1 ε V r := fun r hr => by
    rw [← os_gW1 (W := W') (W1 := W1') (h := h') (h1 := h1') (m := m') h0 hr, e r hr]; rfl
  have e3 : ∀ r, 0 < r → h' r = sH ε V r := fun r hr => by
    rw [← os_gH (W := W') (W1 := W1') (h := h') (h1 := h1') (m := m') h0 hr, e r hr]; rfl
  have e4 : ∀ r, 0 < r → h1' r = sR ε V r / r ^ 2 := fun r hr => by
    have a := os_gR (W := W') (W1 := W1') (h := h') (h1 := h1') (m := m') h0 hr
    rw [e r hr] at a
    rw [eq_div_iff (pow_ne_zero 2 hr.ne'), mul_comm]; exact a.symm
  have e5 : ∀ r, 0 < r → m' r = sM ε V r := fun r hr => by
    have a := os_tM (ε := ε) (W := W') (W1 := W1') (h := h') (h1 := h1') (m := m') hr
    rw [e r hr] at a
    show m' r = ε ^ 2 * tM ε r (at' V r)
    rw [a, mul_div_cancel₀ _ (pow_ne_zero 2 h0.ne')]
  intro r hr
  refine ⟨e1 r hr, e2 r hr, e3 r hr, e4 r hr, e5 r hr, ?_⟩
  refine sigma_unique Rs.σpos Rs.lapse (fun x hx => ?_) (sS_tendsto hε hV) T hr
  have a := R.lapse x hx
  rw [e2 x hx, e4 x hx] at a
  exact a

/-- 0 < ε < 10⁻¹⁶ なら、球の中にあって σ → 1 となる動径の方程式の解が存在し、r > 0 でただ一つ -/
theorem unique_explicit (h0 : 0 < ε) (hε1 : ε < 1 / 10 ^ 16) :
    ∃ W W1 h h1 m σ : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧ InBall ε W W1 h h1 m ∧ Tendsto σ atTop (𝓝 1) ∧
      ∀ W' W1' h' h1' m' σ' : ℝ → ℝ, RadialEYMH (ε ^ 2) W' W1' h' h1' m' σ' → InBall ε W' W1' h' h1' m' →
        Tendsto σ' atTop (𝓝 1) → ∀ r, 0 < r → W' r = W r ∧ W1' r = W1 r ∧ h' r = h r ∧ h1' r = h1 r ∧ m' r = m r
          ∧ σ' r = σ r := by
  obtain ⟨hε, V, hV, hf, hu⟩ := fix_explicit h0 hε1
  exact ⟨_, _, _, _, _, _, radial_of_fix con_nine hε hV hf, ball_of_good h0 hV, sS_tendsto hε hV,
    fun _ _ _ _ _ _ R I T => unique_of_fix h0 hε hV hf hu R I T⟩

end CFT.PsMonopole
