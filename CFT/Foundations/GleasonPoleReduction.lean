/-
  3次元実枠関数の連続性における極の選び直しと孤立した最小点。

  f を非負な枠関数（重み W）とする。下限 β = inf f を引いて
  非負性を保ち、直交写像で下限への近似点を北極へ移すことで、
  f(北極) < η という形へ帰着できる。直交写像は Householder
  反射で明示的に与え、枠関数の性質・非負性・振動は保存される。

  g(x) = f(x) + f(ux)（u は北極のまわりの π/2 回転）とし、
  f(北極) ≤ η とする。g の下限への近似点は g(z) < 3η を満たす。
  その近似点が極でない北半球の点であれば、赤道帯の振動の評価が
  使える。そうでない場合（極に孤立した最小点）は、次の形に
  特徴付けられる：北極は g の厳密な大域最小点であり
  （inf g = g(北極) = 2f(北極)）、極でない北半球の点では
  g(z) > 3η、すなわちギャップが η より大きく、さらに
  W + f(北極) > 6η である。最後の不等式は、子午方向との恒等式
  g(x) + g(m(x)) = W + f(北極) から、極でない北半球の点で
  g ≤ (W + f(北極))/2 となるものが常にあることによる。

  孤立した最小点の場合そのものの排除はここでは証明しない。
  それが残る核心である。ここでは帰着と、排除すべき場合の
  正確な切り分けを証明する。
-/
import CFT.Foundations.GleasonBandOscillation

namespace CFT.GleasonPole

open CFT.GleasonFrame CFT.GleasonGeom CFT.GleasonBand

/-! ### 内積の双線形性 -/

theorem dot_add_left (u v w : Vec) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (u v w : Vec) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_left (u v w : Vec) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right (u v w : Vec) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_left (c : ℝ) (u v : Vec) : dot (c • u) v = c * dot u v := by
  simp [dot, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_smul_right (c : ℝ) (u v : Vec) : dot u (c • v) = c * dot u v := by
  simp [dot, Pi.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_self_eq_zero {u : Vec} (h : dot u u = 0) : u = 0 := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by
    unfold dot at h
    simp [Fin.sum_univ_three] at h
    nlinarith [h]
  have h0 : u 0 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), hsum]
  have h1 : u 1 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), hsum]
  have h2 : u 2 = 0 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), hsum]
  funext i
  fin_cases i <;> simp [h0, h1, h2]

/-! ### 直交写像と枠関数の回転不変性 -/

/-- 内積を保つ写像。 -/
def IsOrthMap (R : Vec → Vec) : Prop :=
  ∀ u v : Vec, dot (R u) (R v) = dot u v

theorem orthMap_unit {R : Vec → Vec} (hR : IsOrthMap R) {u : Vec}
    (hu : CFT.GleasonFrame.IsUnit u) : CFT.GleasonFrame.IsUnit (R u) := by
  unfold CFT.GleasonFrame.IsUnit at *
  rw [hR]
  exact hu

theorem orthMap_orth {R : Vec → Vec} (hR : IsOrthMap R) {u v : Vec}
    (h : Orth u v) : Orth (R u) (R v) := by
  unfold Orth at *
  rw [hR]
  exact h

/-- 枠関数は直交写像との合成で枠関数のままである。 -/
theorem frame_comp_orthMap {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {R : Vec → Vec} (hR : IsOrthMap R) :
    IsFrameFunction (fun u => f (R u)) W := by
  intro x y z hx hy hz hxy hxz hyz
  exact hf (R x) (R y) (R z) (orthMap_unit hR hx) (orthMap_unit hR hy)
    (orthMap_unit hR hz) (orthMap_orth hR hxy) (orthMap_orth hR hxz)
    (orthMap_orth hR hyz)

theorem nonneg_comp_orthMap {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u)
    (R : Vec → Vec) : ∀ u, 0 ≤ f (R u) := fun u => hnn (R u)

/-- 直交写像は対蹠点を保つ。 -/
theorem orthMap_neg {R : Vec → Vec} (hR : IsOrthMap R) (u : Vec) :
    R (-u) = -R u := by
  have hnorm : dot (R (-u) + R u) (R (-u) + R u) = 0 := by
    rw [dot_add_left, dot_add_right, dot_add_right, hR, hR, hR, hR]
    simp [dot_neg_left]
    have h1 : dot (-u) u = -dot u u := dot_neg_left u u
    have h2 : dot u (-u) = -dot u u := by
      rw [dot_comm, dot_neg_left]
    have h3 : dot (-u) (-u) = dot u u := dot_neg_self u
    linarith [h1, h2, h3]
  have hzero := dot_self_eq_zero hnorm
  have : R (-u) = -R u := by
    have h := congrFun hzero
    funext i
    have hi := h i
    simp [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith [hi]
  exact this

/-- 直交写像は距離の二乗を保つ。 -/
theorem orthMap_distSq {R : Vec → Vec} (hR : IsOrthMap R) (u v : Vec) :
    dot (R u - R v) (R u - R v) = dot (u - v) (u - v) := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, hR, hR, hR, hR,
    dot_sub_left, dot_sub_right, dot_sub_right]

/-! ### Householder 反射による極の選び直し -/

/-- Householder 反射。 -/
noncomputable def householder (v u : Vec) : Vec :=
  u - (2 * dot u v / dot v v) • v

theorem householder_dot {v : Vec} (hv : dot v v ≠ 0) (u w : Vec) :
    dot (householder v u) (householder v w) = dot u w := by
  unfold householder
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left,
    dot_smul_right, dot_smul_left, dot_smul_right]
  have hvw : dot v w = dot w v := dot_comm v w
  rw [hvw]
  field_simp
  ring

theorem householder_orthMap {v : Vec} (hv : dot v v ≠ 0) :
    IsOrthMap (householder v) :=
  fun u w => householder_dot hv u w

/-- 単位点 a ≠ 北極に対して、北極を a へ移す Householder 反射。 -/
theorem householder_north_eq {a : Vec} (ha : CFT.GleasonFrame.IsUnit a)
    (hne : a ≠ north) : householder (north - a) north = a := by
  have ha2 : a 2 ≠ 1 := by
    intro h2
    apply hne
    have hrho : rhoSq a = 0 := by
      have h := unit_rhoSq_add ha
      rw [h2] at h
      linarith [h]
    obtain ⟨h0, h1, -⟩ := unit_of_rhoSq_eq_zero ha hrho
    funext i
    fin_cases i <;> simp [north, h0, h1, h2]
  have hdot_north : dot north (north - a) = 1 - a 2 := by
    simp [dot, north, Fin.sum_univ_three, Pi.sub_apply]
  have hdot_self : dot (north - a) (north - a) = 2 - 2 * a 2 := by
    rw [dot_sub_left, dot_sub_right, dot_sub_right]
    have hnn' : dot north north = 1 := north_unit
    have haa : dot a a = 1 := ha
    have hna : dot north a = a 2 := by
      simp [dot, north, Fin.sum_univ_three]
    have han : dot a north = a 2 := by
      rw [dot_comm]
      exact hna
    linarith [hnn', haa, hna, han]
  unfold householder
  rw [hdot_north, hdot_self]
  have hcoeff : 2 * (1 - a 2) / (2 - 2 * a 2) = 1 := by
    have hden : (2 - 2 * a 2) ≠ 0 := by
      intro h
      apply ha2
      linarith [h]
    rw [div_eq_one_iff_eq hden]
    ring
  rw [hcoeff]
  funext i
  simp [Pi.sub_apply, Pi.smul_apply]

/-- 任意の単位点 a に対して、北極を a へ移す直交写像が存在する。
    極の選び直しの自由度である。 -/
theorem exists_orthMap_north_eq {a : Vec} (ha : CFT.GleasonFrame.IsUnit a) :
    ∃ R : Vec → Vec, IsOrthMap R ∧ R north = a := by
  by_cases hne : a = north
  · exact ⟨id, fun u v => rfl, hne.symm⟩
  · have hv : dot (north - a) (north - a) ≠ 0 := by
      intro hzero
      have hvec := dot_self_eq_zero hzero
      apply hne
      funext i
      have hi := congrFun hvec i
      simp [Pi.sub_apply] at hi
      fin_cases i <;> simp [north] at hi ⊢ <;> linarith [hi]
    exact ⟨householder (north - a), householder_orthMap hv,
      householder_north_eq ha hne⟩

/-! ### 対蹠対称性と g の対蹠対称性 -/

/-- 単位点では f(−u) = f(u)。 -/
theorem f_neg_unit {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {u : Vec} (hu : CFT.GleasonFrame.IsUnit u) : f (-u) = f u := by
  by_cases hρ : 0 < rhoSq u
  · exact antipodal_of_completion hf hu (azimuth_unit hρ)
      (meridianAux_unit hu hρ) (orth_q_azimuth hρ) (orth_q_meridianAux u)
      (by
        have h := orth_meridianAux_azimuth u
        unfold Orth at h ⊢
        rw [dot_comm]
        exact h)
  · have hρ0 : rhoSq u = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg u)
    obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero hu hρ0
    rcases h2 with h2 | h2
    · have hu_eq : u = north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hu_eq]
      exact f_neg_north hf
    · have hu_eq : u = -north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hu_eq]
      simp [f_neg_north hf]

theorem rhoSq_neg (u : Vec) : rhoSq (-u) = rhoSq u := by
  simp [rhoSq, Pi.neg_apply]

theorem polarRot_neg (u : Vec) : polarRot (-u) = -polarRot u := by
  funext i
  fin_cases i <;> simp [polarRot, Pi.neg_apply]

/-- 単位点では g(−u) = g(u)。近似最小点を北半球へ移せる。 -/
theorem gfun_neg_unit {f : Vec → ℝ} {W : ℝ} (hf : IsFrameFunction f W)
    {u : Vec} (hu : CFT.GleasonFrame.IsUnit u) :
    gfun f (-u) = gfun f u := by
  unfold gfun
  rw [polarRot_neg, f_neg_unit hf hu,
    f_neg_unit hf (polarRot_unit hu)]

/-! ### 下限とシフト -/

/-- 単位球面上の下限。 -/
noncomputable def infSphere (f : Vec → ℝ) : ℝ :=
  sInf (f '' {u | CFT.GleasonFrame.IsUnit u})

theorem infSphere_le_of_unit {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) : infSphere f ≤ f z :=
  le_sInf_image hnn hz

theorem infSphere_nonneg {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) :
    0 ≤ infSphere f := by
  unfold infSphere
  apply le_csInf
  · exact ⟨f north, north, north_unit, rfl⟩
  · rintro _ ⟨u, -, rfl⟩
    exact hnn u

theorem three_infSphere_le_weight {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) :
    3 * infSphere f ≤ W := by
  have h := hf north ![1, 0, 0] ![0, 1, 0] north_unit
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, Fin.sum_univ_three])
  have h1 := infSphere_le_of_unit hnn north_unit
  have h2 := infSphere_le_of_unit hnn
    (show CFT.GleasonFrame.IsUnit ![1, 0, 0] by
      simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
  have h3 := infSphere_le_of_unit hnn
    (show CFT.GleasonFrame.IsUnit ![0, 1, 0] by
      simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
  linarith [h, h1, h2, h3]

/-- 下限を引いて極を選び直した関数。単位球面上では
    f(Ru) − β、球面の外では 0 とする。 -/
noncomputable def poleShift (f : Vec → ℝ) (R : Vec → Vec) (β : ℝ) :
    Vec → ℝ :=
  fun u => if dot u u = 1 then f (R u) - β else 0

theorem poleShift_of_unit {f : Vec → ℝ} {R : Vec → Vec} {β : ℝ}
    {u : Vec} (hu : CFT.GleasonFrame.IsUnit u) :
    poleShift f R β u = f (R u) - β := by
  unfold poleShift
  rw [if_pos (show dot u u = 1 from hu)]

theorem poleShift_of_not_unit {f : Vec → ℝ} {R : Vec → Vec} {β : ℝ}
    {u : Vec} (hu : ¬ CFT.GleasonFrame.IsUnit u) :
    poleShift f R β u = 0 := by
  unfold poleShift
  rw [if_neg (show ¬ dot u u = 1 from hu)]

/-- f(北極) ≤ η への帰着：下限への近似点を北極へ移し、
    下限を引くことで、非負な枠関数 g で g(北極) < η となる
    ものが得られる。元の f の近似点 a と直交写像 R も返す。 -/
theorem exists_pole_reduction {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) (hη : 0 < η) :
    ∃ (g : Vec → ℝ) (W' : ℝ) (a : Vec) (R : Vec → Vec),
      IsFrameFunction g W' ∧ (∀ u, 0 ≤ g u) ∧
      CFT.GleasonFrame.IsUnit a ∧ IsOrthMap R ∧ R north = a ∧
      g north < η ∧ W' = W - 3 * infSphere f ∧
      (∀ u, CFT.GleasonFrame.IsUnit u → g u = f (R u) - infSphere f) ∧
      f a < infSphere f + η := by
  obtain ⟨a, ha, hfa⟩ := exists_near_sInf hnn hη
  have hfa' : f a < infSphere f + η := hfa
  obtain ⟨R, hR, hRnorth⟩ := exists_orthMap_north_eq ha
  refine ⟨poleShift f R (infSphere f), W - 3 * infSphere f, a, R,
    ?_, ?_, ha, hR, hRnorth, ?_, rfl, ?_, hfa'⟩
  · intro x y z hx hy hz hxy hxz hyz
    rw [poleShift_of_unit hx, poleShift_of_unit hy, poleShift_of_unit hz]
    have h := hf (R x) (R y) (R z) (orthMap_unit hR hx)
      (orthMap_unit hR hy) (orthMap_unit hR hz) (orthMap_orth hR hxy)
      (orthMap_orth hR hxz) (orthMap_orth hR hyz)
    linarith [h]
  · intro u
    by_cases hu : CFT.GleasonFrame.IsUnit u
    · rw [poleShift_of_unit hu]
      have hle := infSphere_le_of_unit hnn (orthMap_unit hR hu)
      linarith [hle]
    · rw [poleShift_of_not_unit hu]
  · rw [poleShift_of_unit north_unit, hRnorth]
    linarith [hfa']
  · intro u hu
    exact poleShift_of_unit hu

/-- 極近傍の振動評価は、元の f の近似点 a のまわりの
    振動評価へ戻る。 -/
theorem pole_osc_transfer {f g : Vec → ℝ} {a : Vec} {R : Vec → Vec}
    {β c : ℝ} (hRnorth : R north = a)
    (hg : ∀ u, CFT.GleasonFrame.IsUnit u → g u = f (R u) - β)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q)
    (hosc : |g q - g north| ≤ c) :
    |f (R q) - f a| ≤ c := by
  rw [hg q hq, hg north north_unit, hRnorth] at hosc
  have heq : f (R q) - β - (f a - β) = f (R q) - f a := by ring
  rw [heq] at hosc
  exact hosc

/-! ### 子午方向との恒等式と重みの評価 -/

/-- g(x) + g(m(x)) = W + f(北極)。ここで m(x) は子午方向。 -/
theorem gfun_add_gfun_meridian {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) {x : Vec}
    (hx : CFT.GleasonFrame.IsUnit x) (hρ : 0 < rhoSq x) :
    gfun f x + gfun f (meridianAux x) = W + f north := by
  have hgframe : IsFrameFunction (gfun f) (2 * W) := polar_sum_frame hf
  have hid := hgframe x (azimuth x) (meridianAux x) hx
    (azimuth_unit hρ) (meridianAux_unit hx hρ)
    (orth_q_azimuth hρ) (orth_q_meridianAux x)
    (by
      have h := orth_meridianAux_azimuth x
      unfold Orth at h ⊢
      rw [dot_comm]
      exact h)
  rw [gfun_equator hf (azimuth_unit hρ) (azimuth_equator x)] at hid
  linarith [hid]

/-- 単位点では f(x) ≤ W。 -/
theorem f_le_weight_unit {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x) : f x ≤ W := by
  by_cases hρ : 0 < rhoSq x
  · have h := hf x (azimuth x) (meridianAux x) hx
      (azimuth_unit hρ) (meridianAux_unit hx hρ)
      (orth_q_azimuth hρ) (orth_q_meridianAux x)
      (by
        have h' := orth_meridianAux_azimuth x
        unfold Orth at h' ⊢
        rw [dot_comm]
        exact h')
    have h1 := hnn (azimuth x)
    have h2 := hnn (meridianAux x)
    linarith [h, h1, h2]
  · have hρ0 : rhoSq x = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg x)
    obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero hx hρ0
    rcases h2 with h2 | h2
    · have hx_eq : x = north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hx_eq]
      exact f_north_le_weight hf hnn
    · have hx_eq : x = -north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hx_eq, f_neg_north hf]
      exact f_north_le_weight hf hnn

/-- 重みが小さい場合、f の振動は全体で重み以下である。 -/
theorem f_osc_le_weight {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    {x y : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hy : CFT.GleasonFrame.IsUnit y) :
    |f x - f y| ≤ W := by
  have h1 := f_le_weight_unit hf hnn hx
  have h2 := f_le_weight_unit hf hnn hy
  have h3 := hnn x
  have h4 := hnn y
  rw [abs_sub_le_iff]
  constructor <;> linarith [h1, h2, h3, h4]

/-- 極でない北半球の点で g ≤ (W + f(北極))/2 となるものが
    常に存在する。子午方向との恒等式による。 -/
theorem exists_nonpole_gfun_le_half {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) :
    ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧ 0 < z 2 ∧
      0 < rhoSq z ∧ gfun f z ≤ (W + f north) / 2 := by
  set w : Vec := pointOfPlane (1, 0) with hwdef
  have hw : CFT.GleasonFrame.IsUnit w := pointOfPlane_unit (1, 0)
  have hw2 : 0 < w 2 := pointOfPlane_two_pos (1, 0)
  have hwρ : rhoSq w = 1 / 2 := by
    rw [hwdef, pointOfPlane_rhoSq]
    norm_num [normSq2]
  have hwρpos : 0 < rhoSq w := by rw [hwρ]; norm_num
  have hid := gfun_add_gfun_meridian hf hw hwρpos
  set m : Vec := meridianAux w with hmdef
  have hm : CFT.GleasonFrame.IsUnit m := meridianAux_unit hw hwρpos
  have hm2 : 0 < m 2 := by
    rw [hmdef, meridianAux_two hwρpos]
    exact Real.sqrt_pos.mpr hwρpos
  have hmρ : 0 < rhoSq m := by
    have h1 := unit_rhoSq_add hm
    have h2 : m 2 ^ 2 = 1 / 2 := by
      rw [hmdef, meridianAux_two hwρpos, hwρ]
      exact Real.sq_sqrt (by norm_num)
    linarith [h1, h2]
  by_cases hcase : gfun f w ≤ (W + f north) / 2
  · exact ⟨w, hw, hw2, hwρpos, hcase⟩
  · refine ⟨m, hm, hm2, hmρ, ?_⟩
    push_neg at hcase
    linarith [hid, hcase]

/-! ### 近似最小点の二分法と孤立した最小点の特徴付け -/

/-- 極でない北半球の近似最小点の存在。 -/
def NonPoleApproxMin (f : Vec → ℝ) (η : ℝ) : Prop :=
  ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧ 0 < z 2 ∧
    0 < rhoSq z ∧ gfun f z ≤ 3 * η

/-- 極に孤立した最小点：極でない北半球の点では g > 3η。 -/
def IsolatedPoleMin (f : Vec → ℝ) (η : ℝ) : Prop :=
  ∀ z : Vec, CFT.GleasonFrame.IsUnit z → 0 < z 2 →
    0 < rhoSq z → 3 * η < gfun f z

theorem nonpole_or_isolated (f : Vec → ℝ) (η : ℝ) :
    NonPoleApproxMin f η ∨ IsolatedPoleMin f η := by
  by_cases h : NonPoleApproxMin f η
  · exact Or.inl h
  · right
    intro z hz hz2 hzρ
    by_contra hle
    push_neg at hle
    exact h ⟨z, hz, hz2, hzρ, hle⟩

/-- g の下限が g(北極) より厳密に小さければ、極でない
    北半球の近似最小点が存在する。赤道上の近似点の場合は
    重みが小さくなり、子午方向との恒等式から従う。 -/
theorem exists_nonpole_of_inf_lt {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : 0 < η) (hfn : f north ≤ η)
    (hlt : infSphere (gfun f) < 2 * f north) :
    NonPoleApproxMin f η := by
  set βg := infSphere (gfun f) with hβgdef
  have hβg_le : βg ≤ 2 * f north := by
    have h := infSphere_le_of_unit (gfun_nonneg hnn) north_unit
    rw [gfun_north] at h
    exact h
  set δ : ℝ := min η (2 * f north - βg) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min hη (by linarith [hlt])
  obtain ⟨z, hz, hgz⟩ := exists_near_sInf (gfun_nonneg hnn) hδpos
  have hgz' : gfun f z < βg + δ := hgz
  have hgz3 : gfun f z < 3 * η := by
    have hδle : δ ≤ η := min_le_left _ _
    linarith [hgz', hβg_le, hfn, hδle]
  have hgz_north : gfun f z < 2 * f north := by
    have hδle : δ ≤ 2 * f north - βg := min_le_right _ _
    linarith [hgz', hδle]
  by_cases hρ : 0 < rhoSq z
  · rcases lt_trichotomy (z 2) 0 with hz2 | hz2 | hz2
    · refine ⟨-z, ?_, ?_, ?_, ?_⟩
      · unfold CFT.GleasonFrame.IsUnit at *
        rw [dot_neg_self]
        exact hz
      · simp [Pi.neg_apply]
        linarith [hz2]
      · rw [rhoSq_neg]
        exact hρ
      · rw [gfun_neg_unit hf hz]
        linarith [hgz3]
    · -- 赤道上の近似点：重みが小さい
      have hW : W < 3 * f north := by
        have hgeq : gfun f z = W - f north :=
          gfun_equator hf hz hz2
        linarith [hgz_north, hgeq]
      obtain ⟨w, hw, hw2, hwρ, hgw⟩ := exists_nonpole_gfun_le_half hf
      refine ⟨w, hw, hw2, hwρ, ?_⟩
      linarith [hgw, hW, hfn]
    · exact ⟨z, hz, hz2, hρ, le_of_lt hgz3⟩
  · -- 極では g(z) = 2f(北極) となり矛盾する
    exfalso
    have hρ0 : rhoSq z = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg z)
    obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero hz hρ0
    rcases h2 with h2 | h2
    · have hz_eq : z = north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hz_eq, gfun_north] at hgz_north
      exact lt_irrefl _ hgz_north
    · have hz_eq : z = -north := by
        funext i
        fin_cases i <;> simp [north, h0, h1, h2]
      rw [hz_eq, gfun_neg_unit hf north_unit, gfun_north] at hgz_north
      exact lt_irrefl _ hgz_north

/-- 孤立した最小点の場合、北極は g の厳密な大域最小点である。 -/
theorem isolated_inf_eq {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : 0 < η) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η) :
    infSphere (gfun f) = 2 * f north := by
  have hle : infSphere (gfun f) ≤ 2 * f north := by
    have h := infSphere_le_of_unit (gfun_nonneg hnn) north_unit
    rw [gfun_north] at h
    exact h
  apply le_antisymm hle
  by_contra hlt
  push_neg at hlt
  obtain ⟨z, hz, hz2, hzρ, hgz⟩ :=
    exists_nonpole_of_inf_lt hf hnn hη hfn hlt
  have hgt := hiso z hz hz2 hzρ
  linarith [hgz, hgt]

/-- 孤立した最小点の場合、任意の単位点で g(x) ≥ 2f(北極)。 -/
theorem isolated_gfun_ge {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : 0 < η) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x) :
    2 * f north ≤ gfun f x := by
  have h := infSphere_le_of_unit (gfun_nonneg hnn) hx
  rw [isolated_inf_eq hf hnn hη hfn hiso] at h
  exact h

/-- 孤立した最小点の場合、ギャップは η より大きい。 -/
theorem isolated_gap {f : Vec → ℝ} {η : ℝ} (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz2 : 0 < z 2)
    (hzρ : 0 < rhoSq z) :
    η < gfun f z - gfun f north := by
  have hgt := hiso z hz hz2 hzρ
  rw [gfun_north]
  linarith [hgt, hfn]

/-- 孤立した最小点の場合、W + f(北極) > 6η である。
    子午方向との恒等式による下界である。 -/
theorem isolated_weight_gt {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η) :
    6 * η < W + f north := by
  by_contra hle
  push_neg at hle
  obtain ⟨z, hz, hz2, hzρ, hgz⟩ := exists_nonpole_gfun_le_half hf
  have hgt := hiso z hz hz2 hzρ
  linarith [hgz, hgt, hle]

/-- 孤立した最小点の場合、赤道帯の点（赤道上を除く）では
    g(x) < W + f(北極) − 3η という厳密な上界が成り立つ。 -/
theorem isolated_band_upper_strict {f : Vec → ℝ} {W η δ : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    (hδ : δ ≤ 1 / 2)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hxband : |x 2| < δ) (hx2 : x 2 ≠ 0) :
    gfun f x < W + f north - 3 * η := by
  have hδpos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hxband
  have hx2sq : x 2 ^ 2 < 1 / 4 := by
    nlinarith [hxband, hδ, hδpos, abs_nonneg (x 2), sq_abs (x 2)]
  have hρx : 0 < rhoSq x := by
    have h := unit_rhoSq_add hx
    nlinarith [h, hx2sq]
  have hid := gfun_add_gfun_meridian hf hx hρx
  set m : Vec := meridianAux x with hmdef
  have hm : CFT.GleasonFrame.IsUnit m := meridianAux_unit hx hρx
  have hm2 : 0 < m 2 := by
    rw [hmdef, meridianAux_two hρx]
    exact Real.sqrt_pos.mpr hρx
  have hmρ : 0 < rhoSq m := by
    have h1 := unit_rhoSq_add hm
    have h2 : m 2 ^ 2 = rhoSq x := by
      rw [hmdef, meridianAux_two hρx]
      exact Real.sq_sqrt (le_of_lt hρx)
    have h3 := unit_rhoSq_add hx
    nlinarith [h1, h2, h3, sq_pos_of_ne_zero hx2]
  have hgt := hiso m hm hm2 hmρ
  linarith [hid, hgt]

/-! ### 帰着と二分法の組立て -/

/-- 帰着後の関数については、極でない近似最小点が存在して
    極近傍の振動評価が元の f へ戻るか、孤立した最小点の
    場合（厳密な大域最小・ギャップ・重みの下界つき）である。 -/
theorem pole_reduction_dichotomy {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u) (hη : 0 < η) :
    ∃ (g : Vec → ℝ) (W' : ℝ) (a : Vec) (R : Vec → Vec),
      IsFrameFunction g W' ∧ (∀ u, 0 ≤ g u) ∧
      CFT.GleasonFrame.IsUnit a ∧ IsOrthMap R ∧ R north = a ∧
      g north < η ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ q : Vec,
          CFT.GleasonFrame.IsUnit q → 0 < q 2 →
          Real.sqrt (rhoSq q) < δ → |f (R q) - f a| ≤ 25 * η) ∨
        (IsolatedPoleMin g η ∧ infSphere (gfun g) = 2 * g north ∧
          6 * η < W' + g north)) := by
  obtain ⟨g, W', a, R, hgframe, hgnn, ha, hR, hRnorth, hgnorth,
    hW', hg_eq, -⟩ := exists_pole_reduction hf hnn hη
  refine ⟨g, W', a, R, hgframe, hgnn, ha, hR, hRnorth, hgnorth, ?_⟩
  rcases nonpole_or_isolated g η with hnon | hiso
  · left
    obtain ⟨z, hz, hz2, hzρ, hgz⟩ := hnon
    -- 帯幅 δ の選択：δ ≤ 1/2 かつ 1024δ² < |Z|²
    have hZpos : 0 < normSq2 (z 0 / z 2, z 1 / z 2) := by
      apply normSq2_pos_of_ne
      intro hZ0
      have hz0 : z 0 = 0 := by
        have h := congrArg Prod.fst hZ0
        simp at h
        exact h.resolve_right (ne_of_gt hz2)
      have hz1 : z 1 = 0 := by
        have h := congrArg Prod.snd hZ0
        simp at h
        exact h.resolve_right (ne_of_gt hz2)
      unfold rhoSq at hzρ
      rw [hz0, hz1] at hzρ
      simp at hzρ
    set t : ℝ := min (1 / 2) (Real.sqrt (normSq2 (z 0 / z 2, z 1 / z 2)) / 32)
      with htdef
    have htpos : 0 < t := by
      rw [htdef]
      apply lt_min (by norm_num)
      positivity
    refine ⟨t / 2, by linarith [htpos], ?_⟩
    intro q hq hq2 hδq
    have hδle : t / 2 ≤ 1 / 2 := by
      have h1 : t ≤ 1 / 2 := min_le_left _ _
      linarith [h1]
    have hδZ : 1024 * (t / 2) ^ 2
        < normSq2 (z 0 / z 2, z 1 / z 2) := by
      have h1 : t ≤ Real.sqrt (normSq2 (z 0 / z 2, z 1 / z 2)) / 32 :=
        min_le_right _ _
      have h2 : t ^ 2 ≤ normSq2 (z 0 / z 2, z 1 / z 2) / 1024 := by
        have hsqrt : Real.sqrt (normSq2 (z 0 / z 2, z 1 / z 2)) ^ 2
            = normSq2 (z 0 / z 2, z 1 / z 2) :=
          Real.sq_sqrt (le_of_lt hZpos)
        nlinarith [h1, htpos, hsqrt,
          Real.sqrt_nonneg (normSq2 (z 0 / z 2, z 1 / z 2))]
      nlinarith [h2, hZpos]
    by_cases hρq : 0 < rhoSq q
    · have hosc := f_pole_osc_of_band hgframe hgnn (le_of_lt hgnorth)
        (le_of_lt hη) hz hz2 hzρ hgz hδle (by linarith [htpos]) hδZ
        hq hρq hδq
      exact pole_osc_transfer hRnorth hg_eq hq hosc
    · -- q が極の場合：q = 北極（q₂ > 0 のため）
      have hρ0 : rhoSq q = 0 :=
        le_antisymm (le_of_not_gt hρq) (rhoSq_nonneg q)
      obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero hq hρ0
      have hq_eq : q = north := by
        rcases h2 with h2 | h2
        · funext i
          fin_cases i <;> simp [north, h0, h1, h2]
        · linarith [hq2, h2]
      rw [hq_eq, hRnorth]
      simp [abs_of_nonneg, le_of_lt hη]
  · right
    exact ⟨hiso,
      isolated_inf_eq hgframe hgnn hη (le_of_lt hgnorth) hiso,
      isolated_weight_gt hgframe hiso⟩

end CFT.GleasonPole
