/-
  3次元実枠関数の連続性における、極に孤立した最小点の場合の
  さらなる切り分け。

  f を非負な枠関数（重み W）、f(北極) ≤ η とし、
  g(x) = f(x) + f(ux)（u は北極のまわりの π/2 回転）とする。
  孤立した最小点の場合とは、極でない北半球の点で g > 3η と
  なる場合である。ここではこの場合を次の小葉に分けて証明する。

  (i)   跳びの定量化：極では g = 2f(北極) ≤ 2η であるのに対し
        極でない北半球の点では g > 3η であり、赤道上では
        g = W − f(北極) であるのに対し、赤道上でない点では
        g < W + f(北極) − 3η、すなわち赤道の値より η より
        大きく下にある。後者は赤道帯に限らず、極でも赤道上
        でもない全ての単位点で成り立つ。子午方向 m(x) が
        北半球の極でない点になり、恒等式
        g(x) + g(m(x)) = W + f(北極) から従うためである。
  (ii)  最小化列の局在：f の値が小さい北半球の極でない点では、
        極回転した相手の値が大きくなければならない。とくに
        f(z) と f(uz) がともに 3η/2 未満になることはない。
        下限への最小化列も構成する。
  (iii) 子午方向の反復と重みの勘定：子午方向を2回適用すると
        g の値は元に戻る（緯度の対合 z ↔ √(1−z²)）。
        極回転の軌道 {x, ux, u²x, u³x} 上の f の和は
        6η より大きく 2(W + f(北極)) − 6η より小さい。
        緯度が 45° の場合はこの和がちょうど W + f(北極) になる。
  (iv)  重みの勘定：下限 β と上限 Σ について
        W ≤ β + 2Σ かつ Σ + 2β ≤ W が成り立つ。
        赤道上には f の値が (W − f(北極))/2 以上の点がある。
  (v)   第2の軸：x 軸のまわりの π/2 回転による極回転和も
        枠関数であり、その軸に直交する大円上では定数になる。

  孤立した最小点の場合そのものの排除はここでは証明しない。
  (i) により、排除すべき場合は「g が極と赤道の両方で
  η 以上の跳びを持つ」場合として正確に切り分けられる。
  残る核心は、この両方の跳びと (ii) の局在を同時に満たす
  枠関数が存在しないことの証明である。
-/
import CFT.Foundations.GleasonPoleReduction

namespace CFT.GleasonIsolated

open CFT.GleasonFrame CFT.GleasonGeom CFT.GleasonBand CFT.GleasonPole

/-! ### 孤立性と近似最小点の η に関する単調性 -/

/-- 孤立性は η を小さくしても保たれる。 -/
theorem isolated_mono {f : Vec → ℝ} {η η' : ℝ} (h : η' ≤ η)
    (hiso : IsolatedPoleMin f η) : IsolatedPoleMin f η' := by
  intro z hz hz2 hzρ
  have hgt := hiso z hz hz2 hzρ
  linarith

/-- 極でない近似最小点の存在は η を大きくしても保たれる。 -/
theorem nonpole_mono {f : Vec → ℝ} {η η' : ℝ} (h : η ≤ η')
    (hnon : NonPoleApproxMin f η) : NonPoleApproxMin f η' := by
  obtain ⟨z, hz, hz2, hzρ, hgz⟩ := hnon
  exact ⟨z, hz, hz2, hzρ, by linarith⟩

/-- 重みが小さい場合、極でない近似最小点が必ず存在する。
    孤立した場合に W + f(北極) > 6η が必要なことの対偶である。 -/
theorem nonpole_of_weight_le {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hW : W + f north ≤ 6 * η) :
    NonPoleApproxMin f η := by
  obtain ⟨z, hz, hz2, hzρ, hgz⟩ := exists_nonpole_gfun_le_half hf
  exact ⟨z, hz, hz2, hzρ, by linarith⟩

/-! ### 子午方向の緯度と反復 -/

/-- 子午方向の第3成分の二乗は元の水平成分の二乗和に等しい。 -/
theorem meridian_two_sq {x : Vec} (hρ : 0 < rhoSq x) :
    (meridianAux x 2) ^ 2 = rhoSq x := by
  rw [meridianAux_two hρ]
  exact Real.sq_sqrt (le_of_lt hρ)

/-- 単位点の子午方向の水平成分の二乗和は、元の第3成分の
    二乗に等しい。緯度の対合 z ↔ √(1−z²) の代数的な形である。 -/
theorem rhoSq_meridian {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) : rhoSq (meridianAux x) = x 2 ^ 2 := by
  have h1 := unit_rhoSq_add (meridianAux_unit hx hρ)
  have h2 := meridian_two_sq hρ
  have h3 := unit_rhoSq_add hx
  linarith

/-- 子午方向を2回適用すると g の値は元に戻る。
    恒等式 g(x) + g(m(x)) = W + f(北極) の反復である。 -/
theorem gfun_meridian_meridian {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {x : Vec}
    (hx : CFT.GleasonFrame.IsUnit x) (hρ : 0 < rhoSq x)
    (hx2 : x 2 ≠ 0) :
    gfun f (meridianAux (meridianAux x)) = gfun f x := by
  have hm : CFT.GleasonFrame.IsUnit (meridianAux x) :=
    meridianAux_unit hx hρ
  have hmρ : 0 < rhoSq (meridianAux x) := by
    rw [rhoSq_meridian hx hρ]
    exact sq_pos_of_ne_zero hx2
  have hid1 := gfun_add_gfun_meridian hf hx hρ
  have hid2 := gfun_add_gfun_meridian hf hm hmρ
  linarith

/-! ### 孤立した場合の跳びの定量化 -/

/-- 孤立した場合、極でも赤道上でもない単位点では
    g(x) < W + f(北極) − 3η である。赤道帯に限らない。
    子午方向 m(x) が北半球の極でない点になるためである。 -/
theorem isolated_gfun_upper_all {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) (hx2 : x 2 ≠ 0) :
    gfun f x < W + f north - 3 * η := by
  have hid := gfun_add_gfun_meridian hf hx hρ
  have hm : CFT.GleasonFrame.IsUnit (meridianAux x) :=
    meridianAux_unit hx hρ
  have hm2 : 0 < meridianAux x 2 := by
    rw [meridianAux_two hρ]
    exact Real.sqrt_pos.mpr hρ
  have hmρ : 0 < rhoSq (meridianAux x) := by
    rw [rhoSq_meridian hx hρ]
    exact sq_pos_of_ne_zero hx2
  have hgt := hiso _ hm hm2 hmρ
  linarith

/-- 孤立した場合、南半球の極でない点でも g > 3η である。
    対蹠対称性による。 -/
theorem isolated_gfun_lower_southern {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hx2 : x 2 < 0) (hρ : 0 < rhoSq x) :
    3 * η < gfun f x := by
  have hneg_unit : CFT.GleasonFrame.IsUnit (-x) := by
    unfold CFT.GleasonFrame.IsUnit at *
    rw [dot_neg_self]
    exact hx
  have hneg2 : 0 < (-x) 2 := by
    simp [Pi.neg_apply]
    linarith
  have hnegρ : 0 < rhoSq (-x) := by
    rw [rhoSq_neg]
    exact hρ
  have hgt := hiso _ hneg_unit hneg2 hnegρ
  rw [gfun_neg_unit hf hx] at hgt
  exact hgt

/-- 孤立した場合、極でも赤道上でもない単位点では
    3η < g(x) < W + f(北極) − 3η である。 -/
theorem isolated_gfun_bounds_all {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) (hx2 : x 2 ≠ 0) :
    3 * η < gfun f x ∧ gfun f x < W + f north - 3 * η := by
  refine ⟨?_, isolated_gfun_upper_all hf hiso hx hρ hx2⟩
  rcases lt_or_gt_of_ne hx2 with hlt | hgt
  · exact isolated_gfun_lower_southern hf hiso hx hlt hρ
  · exact hiso x hx hgt hρ

/-- 赤道での跳び：孤立した場合、赤道上でない単位点での g の値は
    赤道上の値 W − f(北極) より η より大きく下にある。
    ただし f(北極) ≤ η とする。 -/
theorem isolated_equator_jump {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) (hx2 : x 2 ≠ 0) :
    gfun f x + η < W - f north := by
  have hup := isolated_gfun_upper_all hf hiso hx hρ hx2
  linarith

/-- 極での跳び：孤立した場合、極でない北半球の点での g の値は
    極での値より η より大きく上にある。 -/
theorem isolated_pole_jump {f : Vec → ℝ} {η : ℝ} (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2)
    (hzρ : 0 < rhoSq z) :
    gfun f north + η < gfun f z := by
  have hgt := hiso z hz hz2 hzρ
  rw [gfun_north]
  linarith

/-! ### 最小化列の局在 -/

/-- 孤立した場合、f の値が小さい北半球の極でない点では
    極回転した相手の値が大きい。 -/
theorem isolated_partner_gt {f : Vec → ℝ} {η ε : ℝ}
    (hiso : IsolatedPoleMin f η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2)
    (hzρ : 0 < rhoSq z) (hfz : f z < ε) :
    3 * η - ε < f (polarRot z) := by
  have hgt := hiso z hz hz2 hzρ
  unfold gfun at hgt
  linarith

/-- 孤立した場合、北半球の極でない点 z について f(z) と
    f(uz) がともに 3η/2 未満になることはない。
    小さい値の集合とその極回転像は交わらない。 -/
theorem isolated_not_both_small {f : Vec → ℝ} {η : ℝ}
    (hiso : IsolatedPoleMin f η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2)
    (hzρ : 0 < rhoSq z) :
    ¬ (f z < 3 * η / 2 ∧ f (polarRot z) < 3 * η / 2) := by
  rintro ⟨h1, h2⟩
  have hgt := hiso z hz hz2 hzρ
  unfold gfun at hgt
  linarith

/-- 下限への最小化列が存在する。 -/
theorem exists_minimizing_seq {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) :
    ∃ a : ℕ → Vec, ∀ n : ℕ, CFT.GleasonFrame.IsUnit (a n) ∧
      f (a n) < infSphere f + 1 / (n + 1 : ℝ) := by
  have key : ∀ n : ℕ, ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧
      f z < infSphere f + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨z, hz, hfz⟩ := exists_near_sInf hnn hpos
    exact ⟨z, hz, hfz⟩
  choose a ha using key
  exact ⟨a, ha⟩

/-- 孤立した場合、最小化列の北半球の極でない項では
    極回転した相手の値が下から抑えられる。 -/
theorem minimizing_partner_gt {f : Vec → ℝ} {η : ℝ}
    (hnn : ∀ u, 0 ≤ f u) (hiso : IsolatedPoleMin f η)
    {a : ℕ → Vec}
    (ha : ∀ n : ℕ, CFT.GleasonFrame.IsUnit (a n) ∧
      f (a n) < infSphere f + 1 / (n + 1 : ℝ))
    {n : ℕ} (hn2 : 0 < a n 2) (hnρ : 0 < rhoSq (a n)) :
    3 * η - (infSphere f + 1 / (n + 1 : ℝ)) < f (polarRot (a n)) :=
  isolated_partner_gt hiso (ha n).1 hn2 hnρ (ha n).2

/-! ### 極回転の軌道と重みの勘定 -/

theorem polarRot_two_apply (u : Vec) :
    polarRot (polarRot u) = ![-(u 0), -(u 1), u 2] := by
  funext i
  fin_cases i <;> simp [polarRot]

theorem polarRot_four (u : Vec) :
    polarRot (polarRot (polarRot (polarRot u))) = u := by
  funext i
  fin_cases i <;> simp [polarRot]

theorem polarRot_two_coord (u : Vec) : polarRot u 2 = u 2 := by
  simp [polarRot]

theorem rhoSq_polarRot (u : Vec) : rhoSq (polarRot u) = rhoSq u := by
  simp [rhoSq, polarRot]
  ring

/-- 極回転の軌道上の f の和は g(x) + g(u²x) に等しい。 -/
theorem orbit_sum_eq (f : Vec → ℝ) (x : Vec) :
    f x + f (polarRot x) + f (polarRot (polarRot x))
      + f (polarRot (polarRot (polarRot x)))
    = gfun f x + gfun f (polarRot (polarRot x)) := by
  unfold gfun
  ring

/-- 孤立した場合、極回転の軌道上の f の和は
    6η より大きく 2(W + f(北極)) − 6η より小さい。 -/
theorem isolated_orbit_sum_bounds {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hx2 : 0 < x 2) (hρ : 0 < rhoSq x) :
    6 * η < f x + f (polarRot x) + f (polarRot (polarRot x))
        + f (polarRot (polarRot (polarRot x)))
      ∧ f x + f (polarRot x) + f (polarRot (polarRot x))
        + f (polarRot (polarRot (polarRot x)))
        < 2 * (W + f north) - 6 * η := by
  have hu2 : CFT.GleasonFrame.IsUnit (polarRot (polarRot x)) :=
    polarRot_unit (polarRot_unit hx)
  have hu2_coord : 0 < polarRot (polarRot x) 2 := by
    rw [polarRot_two_coord, polarRot_two_coord]
    exact hx2
  have hu2ρ : 0 < rhoSq (polarRot (polarRot x)) := by
    rw [rhoSq_polarRot, rhoSq_polarRot]
    exact hρ
  have hb1 := isolated_gfun_bounds_all hf hiso hx hρ (ne_of_gt hx2)
  have hb2 := isolated_gfun_bounds_all hf hiso hu2 hu2ρ
    (ne_of_gt hu2_coord)
  rw [orbit_sum_eq]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]

/-- 緯度が 45° の場合、極回転の軌道上の f の和は
    ちょうど W + f(北極) になる。枠 {x, u²x, 方位方向} と
    {ux, u³x, 方位方向の極回転} による勘定である。 -/
theorem orbit_sum_latitude_half {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) (hx2 : x 2 ^ 2 = 1 / 2) :
    f x + f (polarRot x) + f (polarRot (polarRot x))
      + f (polarRot (polarRot (polarRot x))) = W + f north := by
  have hρval : rhoSq x = 1 / 2 := by
    have h := unit_rhoSq_add hx
    linarith
  have horth1 : Orth x (polarRot (polarRot x)) := by
    rw [polarRot_two_apply]
    unfold Orth dot rhoSq at *
    simp [Fin.sum_univ_three] at *
    linarith [hρval, hx2]
  have horth2 : Orth (polarRot x)
      (polarRot (polarRot (polarRot x))) := by
    exact polarRot_orth horth1
  have hframe1 := hf x (polarRot (polarRot x)) (azimuth x) hx
    (polarRot_unit (polarRot_unit hx)) (azimuth_unit hρ) horth1
    (orth_q_azimuth hρ)
    (by
      have h := orth_q_azimuth (q := polarRot (polarRot x)) (by
        rw [rhoSq_polarRot, rhoSq_polarRot]
        exact hρ)
      have haz : azimuth (polarRot (polarRot x)) = -azimuth x := by
        rw [polarRot_two_apply]
        funext i
        fin_cases i <;> simp [azimuth, rhoSq] <;> ring
      rw [haz] at h
      unfold Orth at h ⊢
      rw [dot_comm] at h ⊢
      simp [dot_neg_left] at h
      linarith [h])
  have hρu : 0 < rhoSq (polarRot x) := by
    rw [rhoSq_polarRot]
    exact hρ
  have hframe2 := hf (polarRot x)
    (polarRot (polarRot (polarRot x))) (azimuth (polarRot x))
    (polarRot_unit hx)
    (polarRot_unit (polarRot_unit (polarRot_unit hx)))
    (azimuth_unit hρu) horth2 (orth_q_azimuth hρu)
    (by
      have h := orth_q_azimuth
        (q := polarRot (polarRot (polarRot x))) (by
          rw [rhoSq_polarRot, rhoSq_polarRot, rhoSq_polarRot]
          exact hρ)
      have haz : azimuth (polarRot (polarRot (polarRot x)))
          = -azimuth (polarRot x) := by
        have h1 : polarRot (polarRot (polarRot x))
            = ![-(polarRot x 0), -(polarRot x 1), polarRot x 2] :=
          polarRot_two_apply (polarRot x)
        rw [h1]
        funext i
        fin_cases i <;> simp [azimuth, rhoSq, polarRot] <;> ring
      rw [haz] at h
      unfold Orth at h ⊢
      rw [dot_comm] at h ⊢
      simp [dot_neg_left] at h
      linarith [h])
  have haz_eq : azimuth (polarRot x) = polarRot (azimuth x) := by
    funext i
    fin_cases i <;> simp [azimuth, polarRot, rhoSq]
    · ring
    · ring
  have hgeq : gfun f (azimuth x) = W - f north :=
    gfun_equator hf (azimuth_unit hρ) (azimuth_equator x)
  unfold gfun at hgeq
  rw [haz_eq] at hframe2
  linarith [hframe1, hframe2, hgeq]

/-! ### 下限と上限による重みの勘定 -/

/-- 単位球面上の上限。 -/
noncomputable def supSphere (f : Vec → ℝ) : ℝ :=
  sSup (f '' {u | CFT.GleasonFrame.IsUnit u})

theorem f_le_supSphere {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) :
    f z ≤ supSphere f := by
  unfold supSphere
  apply le_csSup
  · exact ⟨W, by
      rintro _ ⟨u, hu, rfl⟩
      exact f_le_weight_unit hf hnn hu⟩
  · exact ⟨z, hz, rfl⟩

theorem supSphere_le_weight {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) :
    supSphere f ≤ W := by
  unfold supSphere
  apply csSup_le
  · exact ⟨f north, north, north_unit, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact f_le_weight_unit hf hnn hu

theorem exists_near_supSphere {f : Vec → ℝ} {W ε : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) (hε : 0 < ε) :
    ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧
      supSphere f - ε < f z := by
  have hbdd : BddAbove (f '' {u | CFT.GleasonFrame.IsUnit u}) :=
    ⟨W, by
      rintro _ ⟨u, hu, rfl⟩
      exact f_le_weight_unit hf hnn hu⟩
  have hne : (f '' {u | CFT.GleasonFrame.IsUnit u}).Nonempty :=
    ⟨f north, north, north_unit, rfl⟩
  have hlt : supSphere f - ε < supSphere f := by linarith
  unfold supSphere at hlt
  rw [lt_csSup_iff hbdd hne] at hlt
  obtain ⟨_, ⟨z, hz, rfl⟩, hzlt⟩ := hlt
  exact ⟨z, hz, hzlt⟩

/-- 任意の単位点は正規直交枠に補完できる。 -/
theorem exists_frame_completion {a : Vec}
    (ha : CFT.GleasonFrame.IsUnit a) :
    ∃ y z : Vec, CFT.GleasonFrame.IsUnit y
      ∧ CFT.GleasonFrame.IsUnit z ∧ Orth a y ∧ Orth a z ∧ Orth y z := by
  by_cases hρ : 0 < rhoSq a
  · exact ⟨azimuth a, meridianAux a, azimuth_unit hρ,
      meridianAux_unit ha hρ, orth_q_azimuth hρ, orth_q_meridianAux a,
      by
        have h := orth_meridianAux_azimuth a
        unfold Orth at h ⊢
        rw [dot_comm]
        exact h⟩
  · have hρ0 : rhoSq a = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg a)
    obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero ha hρ0
    refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [CFT.GleasonFrame.IsUnit, Orth, dot, Fin.sum_univ_three, h0, h1]

/-- 重みの勘定：W ≤ β + 2Σ。ここで β は下限、Σ は上限である。
    下限に近い点を枠に補完し、残りの2点の値を上限で抑える。 -/
theorem weight_le_inf_add_two_sup {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) :
    W ≤ infSphere f + 2 * supSphere f := by
  by_contra hlt
  push_neg at hlt
  set ε := (W - (infSphere f + 2 * supSphere f)) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨a, ha, hfa⟩ := exists_near_sInf hnn hε
  obtain ⟨y, z, hy, hz, hay, haz, hyz⟩ := exists_frame_completion ha
  have hframe := hf a y z ha hy hz hay haz hyz
  have hy' := f_le_supSphere hf hnn hy
  have hz' := f_le_supSphere hf hnn hz
  have hfa' : f a < infSphere f + ε := hfa
  linarith

/-- 重みの勘定：Σ + 2β ≤ W。上限に近い点を枠に補完し、
    残りの2点の値を下限で抑える。 -/
theorem sup_add_two_inf_le_weight {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) :
    supSphere f + 2 * infSphere f ≤ W := by
  by_contra hlt
  push_neg at hlt
  set ε := (supSphere f + 2 * infSphere f - W) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨a, ha, hfa⟩ := exists_near_supSphere hf hnn hε
  obtain ⟨y, z, hy, hz, hay, haz, hyz⟩ := exists_frame_completion ha
  have hframe := hf a y z ha hy hz hay haz hyz
  have hy' := infSphere_le_of_unit hnn hy
  have hz' := infSphere_le_of_unit hnn hz
  linarith

/-- 赤道上には f の値が (W − f(北極))/2 以上の点がある。 -/
theorem exists_equator_f_ge_half {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) :
    ∃ e : Vec, CFT.GleasonFrame.IsUnit e ∧ e 2 = 0 ∧
      (W - f north) / 2 ≤ f e := by
  have hframe := hf north ![1, 0, 0] ![0, 1, 0] north_unit
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, Fin.sum_univ_three])
  by_cases hcase : (W - f north) / 2 ≤ f ![1, 0, 0]
  · exact ⟨![1, 0, 0],
      by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three],
      by simp, hcase⟩
  · refine ⟨![0, 1, 0],
      by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three],
      by simp, ?_⟩
    push_neg at hcase
    linarith

/-! ### 第2の軸のまわりの極回転和 -/

/-- x 軸のまわりの π/2 回転。 -/
def rotX (u : Vec) : Vec := ![u 0, u 2, -(u 1)]

theorem rotX_dot (u v : Vec) : dot (rotX u) (rotX v) = dot u v := by
  simp [dot, rotX, Fin.sum_univ_three]
  ring

theorem rotX_orthMap : IsOrthMap rotX := fun u v => rotX_dot u v

theorem rotX_unit {u : Vec} (hu : CFT.GleasonFrame.IsUnit u) :
    CFT.GleasonFrame.IsUnit (rotX u) :=
  orthMap_unit rotX_orthMap hu

/-- x 軸方向の点。 -/
def east : Vec := ![1, 0, 0]

theorem east_unit : CFT.GleasonFrame.IsUnit east := by
  simp [CFT.GleasonFrame.IsUnit, dot, east, Fin.sum_univ_three]

theorem rotX_east : rotX east = east := by
  funext i
  fin_cases i <;> norm_num [rotX, east]

/-- x 軸のまわりの極回転和。 -/
def gfunX (f : Vec → ℝ) (u : Vec) : ℝ := f u + f (rotX u)

/-- 第2の軸の極回転和も重み 2W の枠関数である。 -/
theorem gfunX_frame {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) : IsFrameFunction (gfunX f) (2 * W) := by
  intro x y z hx hy hz hxy hxz hyz
  have h1 := hf x y z hx hy hz hxy hxz hyz
  have h2 := hf (rotX x) (rotX y) (rotX z) (rotX_unit hx)
    (rotX_unit hy) (rotX_unit hz) (orthMap_orth rotX_orthMap hxy)
    (orthMap_orth rotX_orthMap hxz) (orthMap_orth rotX_orthMap hyz)
  unfold gfunX
  linarith

theorem gfunX_east (f : Vec → ℝ) : gfunX f east = 2 * f east := by
  unfold gfunX
  rw [rotX_east]
  ring

/-- 第2の軸に直交する大円（x₀ = 0）上では極回転和は
    定数 W − f(east) になる。 -/
theorem gfunX_equator {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (hq0 : q 0 = 0) :
    gfunX f q = W - f east := by
  have hframe := hf q (rotX q) east hq (rotX_unit hq) east_unit
    (by simp [Orth, dot, rotX, Fin.sum_univ_three, hq0]; ring)
    (by simp [Orth, dot, east, Fin.sum_univ_three, hq0])
    (by simp [Orth, dot, rotX, east, Fin.sum_univ_three, hq0])
  unfold gfunX
  linarith

/-- 北極での第2の軸の極回転和は f(北極) + f(![0,1,0]) である。
    2つの軸の極回転和を結ぶ勘定の入口である。 -/
theorem gfunX_north (f : Vec → ℝ) :
    gfunX f north = f north + f ![0, 1, 0] := by
  have hrot : rotX north = ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [rotX, north]
  unfold gfunX
  rw [hrot]

end CFT.GleasonIsolated
