/-
  XI.7-B の重力の部分、5 段目:小さい結合で、重力を入れた単極子の動径の方程式の解がある

  計量 −Nσ²dt² + dr²/N + r²dΩ²、N = 1 − 2m/r、SU(2) Yang–Mills + 随伴 Higgs(ポテンシャル 0)の動径の方程式
    (Nσ W')' = σ(W(W² − 1)/r² + W h²)
    (r² Nσ h')' = 2σ W² h
    m' = α²[N W'² + (1 − W²)²/(2r²) + r²N h'²/2 + W²h²]
    σ' = σ α²(2W'²/r + r h'²)
  (α² = 4πG、ゲージ結合 1、Higgs の遠方の値 1)を RadialEYMH とする。

  定理:
    * flat_solution:α² = 0 のとき、平坦な解 W₀、h₀(m = 0、σ = 1)は RadialEYMH をみたす
    * exists_gravitating:ε₀ > 0 と K があって、0 < ε < ε₀、α² = ε² のとき、r > 0 で RadialEYMH の解 (W, h, m, σ) があり
        N ≥ 1/2(地平線がない)、
        |W − W₀| ≤ K ε² r√r e^{−r/2}、|h − h₀| ≤ K ε² r/(√(r(1 + r)) (1 + r))、|m| ≤ K ε² r²/(1 + r)²、
        σ → 1(r → ∞)、中心の近くの粗い評価 Rough(|W'| ≤ C√r、|h'| ≤ C/√r、σ ≥ σ₀ > 0)
    * Near.limits:上の評価から、r → 0 で W → 1、h → 0、m/r → 0、r → ∞ で W → 0、h → 1

  断り:動径の方程式は定義として置いた(4 次元の方程式との対応は MonopoleFourDim と MonopoleEinstein)。中心での滑らかさは MonopoleSmooth。
  解の一意性、ε についての連続性、W'、h'、σ の平坦な解への近さは述べていない。
  ε₀ はとても小さい数で、臨界の結合については何も言っていない。
-/
import CFT.Quantum.MonopoleFixedPoint

namespace CFT.PsMonopole

open Real Set Filter Topology MeasureTheory

/-- 動径の Einstein–Yang–Mills–Higgs の方程式(r > 0、静的、電場なし、Higgs のポテンシャル 0)。W1 = W'、h1 = h'。
    Npos と σpos は方程式ではなく、地平線がないことと時間の向きの条件 -/
structure RadialEYMH (α2 : ℝ) (W W1 h h1 m σ : ℝ → ℝ) : Prop where
  dW : ∀ r, 0 < r → HasDerivAt W (W1 r) r
  dh : ∀ r, 0 < r → HasDerivAt h (h1 r) r
  Npos : ∀ r, 0 < r → 0 < 1 - 2 * m r / r
  σpos : ∀ r, 0 < r → 0 < σ r
  ym : ∀ r, 0 < r → HasDerivAt (fun t => (1 - 2 * m t / t) * σ t * W1 t)
    (σ r * (W r * (W r ^ 2 - 1) / r ^ 2 + W r * h r ^ 2)) r
  higgs : ∀ r, 0 < r → HasDerivAt (fun t => t ^ 2 * ((1 - 2 * m t / t) * σ t) * h1 t)
    (2 * σ r * W r ^ 2 * h r) r
  mass : ∀ r, 0 < r → HasDerivAt m (α2 * ((1 - 2 * m r / r) * W1 r ^ 2 + (1 - W r ^ 2) ^ 2 / (2 * r ^ 2)
    + r ^ 2 * (1 - 2 * m r / r) * h1 r ^ 2 / 2 + W r ^ 2 * h r ^ 2)) r
  lapse : ∀ r, 0 < r → HasDerivAt σ (σ r * (α2 * (2 * W1 r ^ 2 / r + r * h1 r ^ 2))) r

/-- 平坦な解 -/
theorem flat_solution : RadialEYMH 0 psW (fun r => -(psW r * psh r)) psh
    (fun r => (1 - psW r ^ 2) / r ^ 2) (fun _ => 0) (fun _ => 1) where
  dW := fun r _ => psW_deriv r
  dh := fun r hr => psh_hasDerivAt hr.ne'
  Npos := fun r _ => by simp
  σpos := fun _ _ => one_pos
  ym := fun r hr => by
    have h := ((psW_deriv r).mul (psh_hasDerivAt hr.ne')).neg
    simp only [mul_zero, zero_div, sub_zero, one_mul]
    convert h using 1
    field_simp; ring
  higgs := fun r hr => by
    have h := ((psW_deriv r).pow 2).const_sub 1
    have h2 : HasDerivAt (fun t => 1 - psW t ^ 2) (2 * 1 * psW r ^ 2 * psh r) r := by
      convert h using 1
      push_cast; ring
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    field_simp
  mass := fun r _ => by simpa using hasDerivAt_const r (0 : ℝ)
  lapse := fun r _ => by simpa using hasDerivAt_const r (1 : ℝ)

/-! ### 不動点から作る場 -/

/-- σ'/σ を α² で割ったもの -/
noncomputable def sig (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  2 * (gW1 ε r v * gW1 ε r v * (1 / r ^ 1)) + gR ε r v * gR ε r v * (1 / r ^ 3)

theorem cl_sig {R : ℝ} : Cl R 0 0 (-4) 0 sig :=
  (((cl_gW1.mul cl_gW1).mul (Cl.rinv 1)).smul 2).weak.mono
      (by omega) (by omega) (by omega) |>.add
    (((cl_gR.mul cl_gR).mul (Cl.rinv 3)).weak.mono
      (by omega) (by omega) (by omega))

section sol
variable {R C ε r : ℝ} {V : Fin 5 → ℝ → ℝ}

/-- 解の候補 -/
noncomputable def sW (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := gW ε r (at' V r)
noncomputable def sH (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := gH ε r (at' V r)
noncomputable def sW1 (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := gW1 ε r (at' V r)
noncomputable def sR (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := gR ε r (at' V r)
noncomputable def sM (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := ε ^ 2 * tM ε r (at' V r)
noncomputable def sS (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ :=
  exp (ε ^ 2 * -∫ x in Ioi r, sig ε x (at' V x))

theorem eW (hf : ∀ i r, 0 < r → V i r = phi ε V i r) (hr : 0 < r) :
    tW ε r (at' V r) = ε * opW (ff ε V) (gg ε V) r := by
  show wz 3 0 1 r * V 0 r = _
  rw [hf 0 r hr]
  exact mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

theorem eK (hf : ∀ i r, 0 < r → V i r = phi ε V i r) (hr : 0 < r) :
    tK ε r (at' V r) = ε * opK (ff ε V) (gg ε V) r := by
  show wz 1 (-3) 0 r * V 1 r = _
  rw [hf 1 r hr]
  exact mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

theorem eP (hf : ∀ i r, 0 < r → V i r = phi ε V i r) (hr : 0 < r) :
    tP ε r (at' V r) = ε * Ph ε V r := by
  show wz 2 0 1 r * V 2 r = _
  rw [hf 2 r hr]
  exact mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

theorem eQ (hf : ∀ i r, 0 < r → V i r = phi ε V i r) (hr : 0 < r) :
    tQ ε r (at' V r) = ε * (2 * Qh ε V r) := by
  show wz 4 (-4) 0 r * V 3 r = _
  rw [hf 3 r hr]
  exact mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

theorem eM (hf : ∀ i r, 0 < r → V i r = phi ε V i r) (hr : 0 < r) :
    tM ε r (at' V r) = mh ε V r := by
  show wz 4 (-4) 0 r * V 4 r = _
  rw [hf 4 r hr]
  exact mul_div_cancel₀ _ (wz_pos hr _ _ _).ne'

variable (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hf : ∀ i r, 0 < r → V i r = phi ε V i r)

include H hε hV hf in
theorem d_sW (hr : 0 < r) : HasDerivAt (sW ε V) (sW1 ε V r) r := by
  have h1 := (solL (srcL H hε hV) hr).1
  have h2 := (psW_deriv r).add ((h1.const_mul ε).const_mul ε)
  have h3 : HasDerivAt (sW ε V) _ r := h2.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    show psW t + ε * tW ε t (at' V t) = _
    rw [eW hf ht])
  convert h3 using 1
  have e1 : ff ε V r = Ph ε V r - tW ε r (at' V r) * tK ε r (at' V r) := rfl
  unfold sW1 gW1 gW gH
  rw [e1, eP hf hr, eW hf hr, eK hf hr]
  ring

include H hε hV hf in
theorem d_sH (hr : 0 < r) : HasDerivAt (sH ε V) (sR ε V r / r ^ 2) r := by
  have h1 := (solL (srcL H hε hV) hr).2
  have h2 := (psh_hasDerivAt hr.ne').add ((h1.const_mul ε).const_mul ε)
  have h3 : HasDerivAt (sH ε V) _ r := h2.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    show psh t + ε * tK ε t (at' V t) = _
    rw [eK hf ht])
  convert h3 using 1
  have e1 : gg ε V r = 2 * Qh ε V r / r ^ 2 - tW ε r (at' V r) * tW ε r (at' V r) * (1 / r ^ 2) := rfl
  unfold sR gR gU
  rw [e1, eQ hf hr, eW hf hr]
  ring

include H hε hV hf in
theorem d_sM (hr : 0 < r) : HasDerivAt (sM ε V) (ε ^ 2 * mass ε r (at' V r)) r := by
  refine ((mh_deriv H hε hV hr).const_mul (ε ^ 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  show ε ^ 2 * tM ε t (at' V t) = _
  rw [eM hf ht]

theorem sN_eq (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : 1 - 2 * sM ε V r / r = gN ε r (at' V r) := by
  unfold sM gN; ring

/-- sig の積分 -/
theorem sig_int (hε : Adm R ε) (hV : Good R V) : ∃ c : ℝ, 0 ≤ c ∧ ∀ r, 0 < r →
    IntegrableOn (fun x => sig ε x (at' V x)) (Ioi r) ∧
      |∫ x in Ioi r, sig ε x (at' V x)| ≤ c * (1 / (1 + r)) := by
  obtain ⟨c, hc, Hc⟩ := (cl_sig (R := R)).bd
  refine ⟨c, hc, fun r hr => ?_⟩
  refine tail_int (ψ := fun x => c * (1 / (1 + x) ^ 2)) (Ψ := fun x => c * (1 / (1 + x)))
    (cl_sig.cont ε V hε hV.1 hV.2) (fun x hx => ?_) (fun x hx => ?_) ?_ hr
  · have h0 : 1 + x ≠ 0 := by linarith
    have h := (((hasDerivAt_id' x).const_add 1).inv h0).const_mul c
    simp only [one_div]
    convert h using 1
    ring
  · have h := (Hc ε x _ _ 0 hε hx (at_bd hV hx) (at_bd hV hx) (by simp)).1
    rwa [w040 hx] at h
  · have h1 : Tendsto (fun x : ℝ => 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul c

theorem d_sS (hε : Adm R ε) (hV : Good R V) (hr : 0 < r) :
    HasDerivAt (sS ε V) (sS ε V r * (ε ^ 2 * sig ε r (at' V r))) r := by
  obtain ⟨c, -, hc⟩ := sig_int hε hV
  exact ((tail_deriv (cl_sig.cont ε V hε hV.1 hV.2) (fun x hx => (hc x hx).1) hr).const_mul
    (ε ^ 2)).exp

theorem sS_tendsto (hε : Adm R ε) (hV : Good R V) : Tendsto (sS ε V) atTop (𝓝 1) := by
  obtain ⟨c, hc0, hc⟩ := sig_int hε hV
  have h1 : Tendsto (fun x : ℝ => 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h2 : Tendsto (fun x : ℝ => c * (1 / (1 + x))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul c
  have h3 : Tendsto (fun r => ∫ x in Ioi r, sig ε x (at' V x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.norm_eq_abs]; exact (hc x hx).2
  have h4 := (h3.neg.const_mul (ε ^ 2)).rexp
  rw [neg_zero, mul_zero, exp_zero] at h4
  exact h4

/-- 1/N − 1 = ε² gG -/
theorem gG_eq (hr : 0 < r) (hN : gN ε r (at' V r) ≠ 0) :
    1 / gN ε r (at' V r) - 1 = ε ^ 2 * gG ε r (at' V r) := by
  have e1 : 1 - gN ε r (at' V r) = ε ^ 2 * (2 * (tM ε r (at' V r) * (1 / r ^ 1))) := by
    unfold gN; ring
  have e2 : 1 / gN ε r (at' V r) - 1 = (1 - gN ε r (at' V r)) * (gN ε r (at' V r))⁻¹ := by
    field_simp
  rw [e2, e1, gG]; ring

include H hε hV hf in
/-- 不動点から作った場は、動径の方程式の解 -/
theorem radial_of_fix : RadialEYMH (ε ^ 2) (sW ε V) (sW1 ε V) (sH ε V) (fun r => sR ε V r / r ^ 2)
    (sM ε V) (sS ε V) := by
  have hN : ∀ r, 0 < r → 1 / 2 ≤ gN ε r (at' V r) := fun r hr => gN_ge hε hr (at_bd hV hr)
  have hSpos : ∀ r, 0 < sS ε V r := fun r => exp_pos _
  -- N の微分
  have dN : ∀ r, 0 < r → HasDerivAt (fun t => 1 - 2 * sM ε V t / t)
      (ε ^ 2 * (2 * (tM ε r (at' V r) * (1 / r ^ 2)) - 2 * (mass ε r (at' V r) * (1 / r ^ 1)))) r := by
    intro r hr
    have h := (((d_sM H hε hV hf hr).const_mul 2).div (hasDerivAt_id' r) hr.ne').const_sub 1
    convert h using 1
    unfold sM
    have hr' := hr.ne'
    field_simp; ring
  -- N'/N + σ'/σ
  have hP : ∀ r, 0 < r →
      ε ^ 2 * (2 * (tM ε r (at' V r) * (1 / r ^ 2)) - 2 * (mass ε r (at' V r) * (1 / r ^ 1)))
        / (1 - 2 * sM ε V r / r) + sS ε V r * (ε ^ 2 * sig ε r (at' V r)) / sS ε V r
      = ε ^ 2 * pee ε r (at' V r) := by
    intro r hr
    rw [mul_div_cancel_left₀ _ (hSpos r).ne', sN_eq, pee, sig, div_eq_mul_inv]; ring
  have hG : ∀ r, 0 < r → 1 / (1 - 2 * sM ε V r / r) - 1 = ε ^ 2 * gG ε r (at' V r) := by
    intro r hr
    rw [sN_eq]
    exact gG_eq hr (by linarith [hN r hr])
  -- F = ε² P̂
  have eF : ∀ t, 0 < t → sW1 ε V t + sW ε V t * sH ε V t = ε * (ε * Ph ε V t) := by
    intro t ht
    show gW1 ε t (at' V t) + gW ε t (at' V t) * gH ε t (at' V t) = _
    rw [gW1, eP hf ht]; ring
  have dF : ∀ r, 0 < r → HasDerivAt (fun t => sW1 ε V t + sW ε V t * sH ε V t)
      (ε * (ε * (psh r * Ph ε V r + 2 * psW r / r ^ 2 * Qh ε V r + S1 ε V r))) r := by
    intro r hr
    refine (((solA (srcA H hε hV) hr).1.const_mul ε).const_mul ε).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht using eF t ht
  -- K = 2ε² Q̂
  have eKq : ∀ t, 0 < t → sR ε V t - (1 - sW ε V t ^ 2) = ε * (ε * (2 * Qh ε V t)) := by
    intro t ht
    show gR ε t (at' V t) - (1 - gW ε t (at' V t) ^ 2) = _
    rw [← gU_eq, gR, eQ hf ht]; ring
  have dK : ∀ r, 0 < r → HasDerivAt (fun t => sR ε V t - (1 - sW ε V t ^ 2))
      (ε * (ε * (2 * (psW r * Ph ε V r + S2 ε V r)))) r := by
    intro r hr
    refine ((((solA (srcA H hε hV) hr).2.const_mul 2).const_mul ε).const_mul ε).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht using eKq t ht
  constructor
  · exact fun r hr => d_sW H hε hV hf hr
  · exact fun r hr => d_sH H hε hV hf hr
  · intro r hr
    rw [sN_eq]; linarith [hN r hr]
  · exact fun r _ => hSpos r
  · intro r hr
    have hr' := hr.ne'
    have dW1 := ((dF r hr).sub ((d_sW H hε hV hf hr).mul (d_sH H hε hV hf hr))).congr_of_eventuallyEq
      (f₁ := sW1 ε V) (Eventually.of_forall fun t => by
        show sW1 ε V t = sW1 ε V t + sW ε V t * sH ε V t - sW ε V t * sH ε V t
        ring)
    refine (first_order_F hr' (N := fun t => 1 - 2 * sM ε V t / t) (σ := sS ε V)
      (by show 1 - 2 * sM ε V r / r ≠ 0; rw [sN_eq]; linarith [hN r hr])
      (hSpos r).ne' (dN r hr) (d_sS hε hV hr) (d_sW H hε hV hf hr) dW1 (d_sH H hε hV hf hr)).mpr ?_
    convert dF r hr using 1
    rw [hG r hr, hP r hr, eF r hr]
    have e1 : r ^ 2 * (sR ε V r / r ^ 2) - (1 - sW ε V r ^ 2) = ε * (ε * (2 * Qh ε V r)) := by
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr'), eKq r hr]
    rw [e1]
    show gH ε r (at' V r) * (ε * (ε * Ph ε V r)) + gW ε r (at' V r) * (ε * (ε * (2 * Qh ε V r))) / r ^ 2
      + (ε ^ 2 * gG ε r (at' V r) * srcV r (gW ε r (at' V r)) (gH ε r (at' V r))
        - ε ^ 2 * pee ε r (at' V r) * gW1 ε r (at' V r)) = _
    have e2 : srcV r (gW ε r (at' V r)) (gH ε r (at' V r))
        = -(gW ε r (at' V r) * gU ε r (at' V r) * (1 / r ^ 2))
          + gW ε r (at' V r) * (gH ε r (at' V r) * gH ε r (at' V r)) := by
      rw [gU_eq, srcV]; ring
    rw [e2]
    show _ = ε * (ε * (psh r * Ph ε V r + 2 * psW r / r ^ 2 * Qh ε V r + src1 ε r (at' V r)))
    rw [src1, eP hf hr, eQ hf hr]
    generalize gU ε r (at' V r) = u
    generalize gG ε r (at' V r) = gg0
    generalize pee ε r (at' V r) = pp
    generalize gW1 ε r (at' V r) = w1
    unfold gW gH
    ring
  · intro r hr
    have hr' := hr.ne'
    have dR := ((dK r hr).add (((d_sW H hε hV hf hr).pow 2).const_sub 1)).congr_of_eventuallyEq
      (f₁ := sR ε V) (Eventually.of_forall fun t => by
        show sR ε V t = sR ε V t - (1 - sW ε V t ^ 2) + (1 - sW ε V t ^ 2)
        ring)
    have h := (first_order_K (N := fun t => 1 - 2 * sM ε V t / t) (σ := sS ε V) (h := sH ε V)
      (by show 1 - 2 * sM ε V r / r ≠ 0; rw [sN_eq]; linarith [hN r hr])
      (hSpos r).ne' (dN r hr) (d_sS hε hV hr) (d_sW H hε hV hf hr) dR).mpr ?_
    · refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht' : t ≠ 0 := ne_of_gt ht
      show t ^ 2 * ((1 - 2 * sM ε V t / t) * sS ε V t) * (sR ε V t / t ^ 2)
        = (1 - 2 * sM ε V t / t) * sS ε V t * sR ε V t
      generalize 1 - 2 * sM ε V t / t = n
      field_simp; ring
    · convert dK r hr using 1
      rw [hG r hr, hP r hr, eF r hr]
      show 2 * gW ε r (at' V r) * (ε * (ε * Ph ε V r))
        + (2 * gW ε r (at' V r) ^ 2 * gH ε r (at' V r) * (ε ^ 2 * gG ε r (at' V r))
          - ε ^ 2 * pee ε r (at' V r) * gR ε r (at' V r))
        = ε * (ε * (2 * (psW r * Ph ε V r + src2 ε r (at' V r))))
      rw [src2, eP hf hr]
      generalize gR ε r (at' V r) = u
      generalize gG ε r (at' V r) = gg0
      generalize pee ε r (at' V r) = pp
      unfold gW gH
      ring
  · intro r hr
    have hr' := hr.ne'
    convert d_sM H hε hV hf hr using 1
    rw [sN_eq]
    show ε ^ 2 * (gN ε r (at' V r) * gW1 ε r (at' V r) ^ 2 + (1 - gW ε r (at' V r) ^ 2) ^ 2 / (2 * r ^ 2)
      + r ^ 2 * gN ε r (at' V r) * (gR ε r (at' V r) / r ^ 2) ^ 2 / 2
      + gW ε r (at' V r) ^ 2 * gH ε r (at' V r) ^ 2) = _
    rw [← gU_eq, mass]
    field_simp; ring
  · intro r hr
    have hr' := hr.ne'
    convert d_sS hε hV hr using 1
    rw [sig]
    show sS ε V r * (ε ^ 2 * (2 * gW1 ε r (at' V r) ^ 2 / r + r * (gR ε r (at' V r) / r ^ 2) ^ 2)) = _
    field_simp; ring

end sol

/-! ### 平坦な解との近さ -/

/-- 平坦な解からのずれの大きさ -/
structure Near (δ : ℝ) (W h m : ℝ → ℝ) : Prop where
  W : ∀ r, 0 < r → |W r - psW r| ≤ δ * (r * √r * ee r)
  h : ∀ r, 0 < r → |h r - psh r| ≤ δ * (r / (yy r * (1 + r)))
  m : ∀ r, 0 < r → |m r| ≤ δ * (r ^ 2 / (1 + r) ^ 2)

theorem lim_of_bound {f g u : ℝ → ℝ} {l : Filter ℝ} {a : ℝ} (hl : ∀ᶠ r in l, 0 < r)
    (h : ∀ r, 0 < r → |f r - g r| ≤ u r) (hg : Tendsto g l (𝓝 a)) (hu : Tendsto u l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  have h1 : Tendsto (fun r => f r - g r) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [hl] with r hr
    rw [Real.norm_eq_abs]; exact h r hr
  have h2 := h1.add hg
  simpa using h2

/-- 中心と遠方での値 -/
theorem Near.limits {δ : ℝ} {W h m : ℝ → ℝ} (H : Near δ W h m) (hδ : 0 ≤ δ) :
    (Tendsto W (𝓝[>] 0) (𝓝 1) ∧ Tendsto h (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun r => m r / r) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto W atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 1) := by
  have l0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have l1 : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have s0 : Tendsto (fun r : ℝ => √r) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have i0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have i1 : Tendsto (fun r : ℝ => 1 / (1 + r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using tendsto_inv_atTop_zero.comp h1
  have W0 : Tendsto psW (𝓝[>] 0) (𝓝 1) := by
    have h := (psW_contDiff.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ps_centre.1] at h
  have h0 : Tendsto psh (𝓝[>] 0) (𝓝 0) := by
    have h := (psh_contDiff.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ps_centre.2] at h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine lim_of_bound (u := fun r => δ * (r * √r)) l0 (fun r hr => (H.W r hr).trans ?_) W0 ?_
    · refine mul_le_mul_of_nonneg_left ?_ hδ
      exact mul_le_of_le_one_right (by positivity) (ee_le hr)
    · simpa using (i0.mul s0).const_mul δ
  · refine lim_of_bound (u := fun r => δ * √r) l0 (fun r hr => (H.h r hr).trans ?_) h0 ?_
    · refine mul_le_mul_of_nonneg_left ?_ hδ
      have hy := yy_pos hr
      rw [div_le_iff₀ (by positivity)]
      calc r = √r * √r := (mul_self_sqrt hr.le).symm
        _ ≤ √r * (yy r * (1 + r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg r)
            nlinarith [sqrt_le_yy hr]
    · simpa using s0.const_mul δ
  · refine squeeze_zero_norm' (a := fun r => δ * r) ?_ (by simpa using i0.const_mul δ)
    filter_upwards [l0] with r hr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine (H.m r hr).trans ?_
    have e : r ^ 2 / (1 + r) ^ 2 ≤ r * r := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg r, mul_pos hr hr]
    calc δ * (r ^ 2 / (1 + r) ^ 2) ≤ δ * (r * r) := mul_le_mul_of_nonneg_left e hδ
      _ = _ := by ring
  · refine lim_of_bound (u := fun r => δ * (4096 * (1 / (1 + r)))) l1 (fun r hr => (H.W r hr).trans ?_)
      psW_tendsto (by simpa using (i1.const_mul 4096).const_mul δ)
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have h1 := zz8 hr
    have e1 : zz r ^ 8 = (1 + r) ^ 4 := by rw [← zz_sq hr]; ring
    rw [e1] at h1
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    refine le_trans ?_ h1
    have e2 : r * √r * (1 + r) ≤ (1 + r) ^ 4 := by
      calc r * √r * (1 + r) ≤ (1 + r) * (1 + r) * (1 + r) := by
            have := sqrt_le_rho hr
            gcongr; linarith
        _ ≤ (1 + r) ^ 4 := by nlinarith [pow_pos (show 0 < 1 + r by linarith) 3]
    calc r * √r * ee r * (1 + r) = r * √r * (1 + r) * ee r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (ee_pos r).le
  · refine lim_of_bound (u := fun r => δ * (1 / (1 + r))) l1 (fun r hr => (H.h r hr).trans ?_)
      psh_tendsto (by simpa using i1.const_mul δ)
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have hy := yy_pos hr
    have hy2 := yy_ge hr
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-- 中心の近くの粗い評価と、σ の下からの評価 -/
structure Rough (W1 h1 σ : ℝ → ℝ) : Prop where
  ex : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → r < 1 → |W1 r| ≤ C * √r ∧ |h1 r| * √r ≤ C
  low : ∃ σ₀, 0 < σ₀ ∧ ∀ r, 0 < r → σ₀ ≤ σ r

theorem rough_of_good {R ε : ℝ} {V : Fin 5 → ℝ → ℝ} (hε : Adm R ε) (hV : Good R V) :
    Rough (sW1 ε V) (fun r => sR ε V r / r ^ 2) (sS ε V) := by
  constructor
  · obtain ⟨C1, h1, H1⟩ := (cl_gW1 (R := R)).bd
    obtain ⟨C2, h2, H2⟩ := (cl_gR (R := R)).bd
    refine ⟨2 * C1 + C2, by positivity, fun r hr hr1 => ⟨?_, ?_⟩⟩
    · have a1 := (H1 ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1
      have e : wz 1 2 1 r = √r * (1 + r) * ee r := by
        have e1 : zz r ^ (2 : ℤ) = 1 + r := by
          have e2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
          rw [e2, zpow_natCast, zz_sq hr]
        rw [wz, e1, zpow_one, pow_one, xx]
      rw [e] at a1
      have hx := sqrt_nonneg r
      have he := ee_le hr
      have he0 := ee_pos r
      have a2 : √r * (1 + r) * ee r ≤ √r * 2 * 1 := by gcongr; linarith
      calc |sW1 ε V r| ≤ C1 * (√r * (1 + r) * ee r) := a1
        _ ≤ C1 * (√r * 2 * 1) := mul_le_mul_of_nonneg_left a2 h1
        _ ≤ (2 * C1 + C2) * √r := by nlinarith [mul_nonneg h2 hx]
    · have a1 := (H2 ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1
      have hx := xx_pos hr
      have hz := one_le_zz hr
      have a2 : wz 3 (-3) 0 r ≤ xx r ^ 3 := by
        have h := wz_nat (r := r) 3 3 0
        refine (le_of_eq h).trans ?_
        rw [pow_zero, mul_one]
        exact div_le_self (by positivity) (one_le_pow₀ hz)
      have e : r ^ 2 = xx r ^ 4 := by nth_rewrite 1 [← xx_sq hr]; ring
      show |sR ε V r / r ^ 2| * xx r ≤ _
      rw [abs_div, abs_of_pos (pow_pos hr 2), e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc |sR ε V r| * xx r ≤ C2 * wz 3 (-3) 0 r * xx r := mul_le_mul_of_nonneg_right a1 hx.le
        _ ≤ C2 * xx r ^ 3 * xx r := by gcongr
        _ ≤ (2 * C1 + C2) * xx r ^ 4 := by nlinarith [mul_nonneg h1 (pow_pos hx 4).le]
  · obtain ⟨c, hc0, hc⟩ := sig_int hε hV
    refine ⟨exp (-(ε ^ 2 * c)), exp_pos _, fun r hr => exp_le_exp.mpr ?_⟩
    have a1 := (abs_le.mp (hc r hr).2).2
    have a2 : c * (1 / (1 + r)) ≤ c := by
      refine mul_le_of_le_one_right hc0 ?_
      rw [div_le_one (by linarith)]; linarith
    have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) (sq_nonneg ε)
    linarith

/-- 小さい結合で、重力を入れた単極子の動径の方程式の解がある -/
theorem exists_gravitating : ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ K ∧ ∀ ε, 0 < ε → ε < ε₀ →
    ∃ W W1 h h1 m σ : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧ Near (K * ε ^ 2) W h m ∧
      (∀ r, 0 < r → 1 / 2 ≤ 1 - 2 * m r / r) ∧ Tendsto σ atTop (𝓝 1) ∧ Rough W1 h1 σ := by
  obtain ⟨R, ε₀, h0, hfix⟩ := exists_fix
  obtain ⟨C, H⟩ := exists_con R
  have hC := H.C0
  refine ⟨ε₀, 800000000 * C + |R|, h0, by positivity, fun ε he he1 => ?_⟩
  obtain ⟨hε, V, hV, hf⟩ := hfix ε he he1
  have hsm : ∀ i, i ≠ 4 → ∀ r, 0 < r → |V i r| ≤ (800000000 * C + |R|) * ε := by
    intro i hi r hr
    rw [hf i r hr]
    refine (phi_small H hε hV i hi hr).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg R]) he.le
  have hgen : ∀ (w x : ℝ), 0 < w → |x| ≤ (800000000 * C + |R|) * ε →
      |ε * (w * x)| ≤ (800000000 * C + |R|) * ε ^ 2 * w := by
    intro w x hw hx
    rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos hw]
    calc ε * (w * |x|) ≤ ε * (w * ((800000000 * C + |R|) * ε)) := by gcongr
      _ = _ := by ring
  refine ⟨_, _, _, _, _, _, radial_of_fix H hε hV hf, ⟨?_, ?_, ?_⟩, ?_, sS_tendsto hε hV, rough_of_good hε hV⟩
  · intro r hr
    have h1 := hgen _ _ (wz_pos hr 3 0 1) (hsm 0 (by decide) r hr)
    rw [w301 hr] at h1
    have e : sW ε V r - psW r = ε * (r * √r * ee r * V 0 r) := by
      show psW r + ε * (wz 3 0 1 r * V 0 r) - psW r = _
      rw [w301 hr]; ring
    rw [e]; exact h1
  · intro r hr
    have h1 := hgen _ _ (wz_pos hr 1 (-3) 0) (hsm 1 (by decide) r hr)
    rw [w130 hr] at h1
    have e : sH ε V r - psh r = ε * (r / (yy r * (1 + r)) * V 1 r) := by
      show psh r + ε * (wz 1 (-3) 0 r * V 1 r) - psh r = _
      rw [w130 hr]; ring
    rw [e]; exact h1
  · intro r hr
    have h1 : |V 4 r| ≤ 800000000 * C + |R| := by
      linarith [hV.2 4 r hr, le_abs_self R]
    have hw := wz_pos hr 4 (-4) 0
    show |ε ^ 2 * (wz 4 (-4) 0 r * V 4 r)| ≤ _
    rw [← w440 hr, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (pow_pos he 2)]
    calc ε ^ 2 * (wz 4 (-4) 0 r * |V 4 r|) ≤ ε ^ 2 * (wz 4 (-4) 0 r * (800000000 * C + |R|)) := by gcongr
      _ = _ := by ring
  · intro r hr
    rw [sN_eq]; exact gN_ge hε hr (at_bd hV hr)

end CFT.PsMonopole
