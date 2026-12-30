/-
  XI.7-B の補い:重力を入れた動径の方程式の解は、結合 α² = 4πG = ε²、0 < ε < 10⁻¹⁶ のすべてで存在する

  平坦な解では 2W₀²h₀² + (1 − W₀²)²/r² = d/dr[(1 − W₀²)h₀](Bogomolny の方程式)なので、質量の関数の主な部分は
  m̃₀(r) = (1 − W₀²)h₀ ≤ 8r²/(1 + r)² と厳密に押さえられる。だから球の半径は R = 9 でよく、評価の定数は 10⁶
  (con_nine)なので、縮小写像の条件は 8×10¹⁴ε ≤ 1/2 と 72×10¹⁴ε ≤ 1 になる。

  定理:
    * mass_zero:v = 0 での質量の関数は (1 − W₀²)h₀
    * fix_explicit:0 < ε < 10⁻¹⁶ なら、半径 9 の球の中に不動点がちょうど一つある
    * near_of_fix:不動点から作った解の、平坦な解への近さ
    * exists_explicit:0 < ε < 10⁻¹⁶ のすべてで、RadialEYMH の解があり、|W − W₀|、|h − h₀|、|m| は 10¹⁵ε² × 重み 以下、
      N ≥ 1/2、σ → 1 で、中心の滑らかさに使う粗い評価 Rough もみたす

  断り:
    * 静的、電場なし、ゲージ結合 1、Higgs の遠方の値 1、ポテンシャル 0
    * 10⁻¹⁶ は証明の都合で決まる値で、解が存在する範囲の端ではない
    * 一意性は、写像の不動点についてだけ。動径の方程式の解の一意性(同じ球の中)は MonopoleUniqueness。すべての解の中での
      一意性ではない
    * 4 次元の全成分、中心での滑らかさ、直交座標の形は MonopoleExplicitSolution
-/
import CFT.Quantum.MonopoleConstants
import CFT.Quantum.MonopoleGravity

namespace CFT.PsMonopole

open Real Set Filter Topology MeasureTheory

variable {ε r : ℝ}

/-- v = 0 での質量の密度 -/
theorem mass_at_zero (ε : ℝ) (hr : 0 < r) :
    mass ε r (fun _ => 0) = 2 * (psW r ^ 2 * psh r ^ 2) + (1 - psW r ^ 2) ^ 2 / r ^ 2 := by
  have h1 : tW ε r (fun _ => 0) = 0 := mul_zero _
  have h2 : tK ε r (fun _ => 0) = 0 := mul_zero _
  have h3 : tP ε r (fun _ => 0) = 0 := mul_zero _
  have h4 : tQ ε r (fun _ => 0) = 0 := mul_zero _
  have h5 : tM ε r (fun _ => 0) = 0 := mul_zero _
  have hr' := hr.ne'
  simp only [mass, gN, gW1, gR, gU, gW, gH, h1, h2, h3, h4, h5]
  field_simp; ring

/-- その積分は (1 − W²)h -/
theorem mass_zero (hε : Adm 9 ε) (hr : 0 < r) :
    mh ε (fun _ _ => 0) r = (1 - psW r ^ 2) * psh r := by
  have hz : Good 9 (fun _ _ => (0 : ℝ)) := good_zero (by norm_num)
  have hi := (mh_int con_nine hε hz hr).1
  have hd : ∀ x ∈ Ioo 0 r, HasDerivAt (fun x => (1 - psW x ^ 2) * psh x) (mass ε x (at' (fun _ _ => 0) x)) x := by
    intro x hx
    have h := (((psW_deriv x).pow 2).const_sub 1).mul (psh_hasDerivAt hx.1.ne')
    refine h.congr_deriv ?_
    have e : mass ε x (at' (fun _ _ => 0) x) = mass ε x (fun _ => 0) := rfl
    have hx' := hx.1.ne'
    rw [e, mass_at_zero ε hx.1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp; ring
  have hc : ContinuousOn (fun x => (1 - psW x ^ 2) * psh x) (Icc 0 r) :=
    ((continuous_const.sub (psW_contDiff.continuous.pow 2)).mul psh_contDiff.continuous).continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc hd hi
  show ∫ x in (0 : ℝ)..r, mass ε x (at' (fun _ _ => 0) x) = _
  rw [h, ps_centre.1, ps_centre.2]; ring

/-- 半径 9 の球の中に、不動点がちょうど一つある -/
theorem fix_explicit (h0 : 0 < ε) (h1 : ε < 1 / 10 ^ 16) : Adm 9 ε ∧ ∃ V, Good 9 V ∧
    (∀ i r, 0 < r → V i r = phi ε V i r) ∧
      ∀ V', Good 9 V' → (∀ i r, 0 < r → V' i r = phi ε V' i r) → ∀ i r, 0 < r → V' i r = V i r := by
  have hs : ε * 10 ^ 16 < 1 := (lt_div_iff₀ (by norm_num)).mp h1
  have hε : Adm 9 ε := ⟨h0, by linarith, by linarith⟩
  have H := con_nine
  have hz : Good 9 (fun _ _ => (0 : ℝ)) := good_zero (by norm_num)
  have hL : ∀ V V', Good 9 V → Good 9 V' → ∀ D, (∀ i r, 0 < r → |V i r - V' i r| ≤ D) →
      ∀ i r, 0 < r → |phi ε V i r - phi ε V' i r| ≤ 1 / 2 * D := by
    intro V V' hV hV' D hD i r hr
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i r hr)
    refine (phi_lip H hε hV hV' hD0 hD i hr).trans (mul_le_mul_of_nonneg_right ?_ hD0)
    linarith
  refine ⟨hε, ?_⟩
  have hG : ∀ V, Good 9 V → Good 9 (phi ε V) := by
    intro V hV
    refine ⟨phi_cont H hε hV, fun i r hr => ?_⟩
    by_cases hi : i = 4
    · subst hi
      have a1 : |phi ε (fun _ _ => 0) 4 r| ≤ 8 := by
        show |mh ε (fun _ _ => 0) r / wz 4 (-4) 0 r| ≤ _
        refine div_bd (wz_pos hr _ _ _) ?_
        rw [w440 hr, mass_zero hε hr]
        obtain ⟨u0, u1⟩ := Ce.U0_le hr
        have b := (ps_bounds hr).2.2
        rw [abs_of_nonneg (mul_nonneg u0 b.1.le)]
        calc _ ≤ (1 - psW r ^ 2) * 1 := mul_le_mul_of_nonneg_left b.2.le u0
          _ ≤ _ := by rw [mul_one]; exact u1
      have a2 := phi_lip H hε hV hz (D := 9) (by norm_num) (fun i r hr => by simpa using hV.2 i r hr) 4 hr
      have a3 : |phi ε V 4 r| ≤ |phi ε V 4 r - phi ε (fun _ _ => 0) 4 r| + |phi ε (fun _ _ => 0) 4 r| := by
        have h := abs_add (phi ε V 4 r - phi ε (fun _ _ => 0) 4 r) (phi ε (fun _ _ => 0) 4 r)
        rwa [sub_add_cancel] at h
      linarith
    · have a1 := phi_small H hε hV i hi hr
      linarith
  obtain ⟨V, hV, hf⟩ := fix_abs (R := 9) (by norm_num) (phi ε) hG hL
  refine ⟨V, hV, hf, fun V' hV' hf' => ?_⟩
  have key : ∀ n : ℕ, ∀ i r, 0 < r → |V' i r - V i r| ≤ 18 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro i r hr
      rw [pow_zero, mul_one]
      refine (abs_sub _ _).trans ?_
      linarith [hV.2 i r hr, hV'.2 i r hr]
    | succ n ih =>
      intro i r hr
      rw [hf i r hr, hf' i r hr]
      refine (hL V' V hV' hV _ ih i r hr).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  intro i r hr
  have t : Tendsto (fun n : ℕ => (18 : ℝ) * (1 / 2) ^ n) atTop (𝓝 (18 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 18
  rw [mul_zero] at t
  have a := ge_of_tendsto' t fun n => key n i r hr
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm a (abs_nonneg _)))

/-- 不動点から作った解は、平坦な解に 10¹⁵ε² × 重み の近さ -/
theorem near_of_fix (he : 0 < ε) (hε : Adm 9 ε) {V : Fin 5 → ℝ → ℝ} (hV : Good 9 V)
    (hf : ∀ i r, 0 < r → V i r = phi ε V i r) : Near (10 ^ 15 * ε ^ 2) (sW ε V) (sH ε V) (sM ε V) := by
  have H := con_nine
  have hsm : ∀ i, i ≠ 4 → ∀ r, 0 < r → |V i r| ≤ 10 ^ 15 * ε := by
    intro i hi r hr
    rw [hf i r hr]
    refine (phi_small H hε hV i hi hr).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) he.le
  have hgen : ∀ (w x : ℝ), 0 < w → |x| ≤ 10 ^ 15 * ε → |ε * (w * x)| ≤ 10 ^ 15 * ε ^ 2 * w := by
    intro w x hw hx
    rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos hw]
    calc ε * (w * |x|) ≤ ε * (w * (10 ^ 15 * ε)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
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
    have h1 : |V 4 r| ≤ 10 ^ 15 := (hV.2 4 r hr).trans (by norm_num)
    have hw := wz_pos hr 4 (-4) 0
    show |ε ^ 2 * (wz 4 (-4) 0 r * V 4 r)| ≤ _
    rw [← w440 hr, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (pow_pos he 2)]
    calc ε ^ 2 * (wz 4 (-4) 0 r * |V 4 r|) ≤ ε ^ 2 * (wz 4 (-4) 0 r * 10 ^ 15) := by gcongr
      _ = _ := by ring

/-- 0 < ε < 10⁻¹⁶ のすべてで、重力を入れた単極子の動径の方程式の解がある -/
theorem exists_explicit (he : 0 < ε) (he1 : ε < 1 / 10 ^ 16) :
    ∃ W W1 h h1 m σ : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧ Near (10 ^ 15 * ε ^ 2) W h m ∧
      (∀ r, 0 < r → 1 / 2 ≤ 1 - 2 * m r / r) ∧ Tendsto σ atTop (𝓝 1) ∧ Rough W1 h1 σ := by
  obtain ⟨hε, V, hV, hf, -⟩ := fix_explicit he he1
  refine ⟨_, _, _, _, _, _, radial_of_fix con_nine hε hV hf, near_of_fix he hε hV hf, ?_, sS_tendsto hε hV,
    rough_of_good hε hV⟩
  intro r hr
  rw [sN_eq]; exact gN_ge hε hr (at_bd hV hr)

end CFT.PsMonopole
