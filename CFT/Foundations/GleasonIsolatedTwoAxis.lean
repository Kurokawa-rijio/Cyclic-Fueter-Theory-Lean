/-
  3次元実枠関数の連続性における、極に孤立した最小点の場合の
  さらなる小分け：最小化列の局在、極回転の軌道平均、第2の軸、
  スケール反復。

  f を非負な枠関数（重み W）、f(北極) ≤ η、η > 0 とし、
  g(x) = f(x) + f(ux)（u は北極のまわりの π/2 回転）とする。
  孤立した最小点の場合（極でない北半球の点で g > 3η）を
  次の小葉に分けて証明する。

  (i)   g の最小化列の局在：孤立した場合、g(x) ≤ 3η となる
        単位点は北極と南極のみである。赤道上の値は
        W − f(北極) > 3η であり、極でも赤道上でもない点では
        3η < g(x) であるためである。したがって g の下限への
        最小化列は、十分先では極そのものに一致する。
  (ii)  軌道平均：F(x) = (f(x) + f(ux) + f(u²x) + f(u³x))/4 は
        重み W の枠関数であり、極回転で不変である。北極では
        F = f(北極)、赤道上では F = (W − f(北極))/2、緯度45°
        では F = (W + f(北極))/4 である。孤立した場合、
        極でない北半球の点では F > 3η/2 であり、北極の値から
        η/2 より大きく跳ぶ。軌道平均を取っても跳びは消えない。
  (iii) 第2の軸：x 軸方向の点 east についても、極でない
        近似最小点の存在と孤立の二分法が成り立つ。2つの軸の
        極回転和は gfunX f 北極 − g f east = f(北極) − f(east)
        で結ばれ、赤道上には f の値が (W − f(北極))/2 以下の
        点が存在する。
  (iv)  スケール反復：孤立がすべての η > 0 で成り立つことは
        ない。したがって、極でない近似最小点が任意に小さい
        スケールで存在するか、ある正のスケールで孤立するかの
        どちらかである。

  孤立した最小点の場合そのものの排除はここでは証明しない。
  (i)–(iv) により、排除すべき場合は「固定した正のスケールで
  g・軌道平均の両方が極と赤道で跳び、g の最小化列が極に
  局在する」場合として切り分けられる。残る核心は、この
  同時条件と枠条件の矛盾を導くことである。
-/
import CFT.Foundations.GleasonIsolatedJump

namespace CFT.GleasonTwoAxis

open CFT.GleasonFrame CFT.GleasonGeom CFT.GleasonBand CFT.GleasonPole
  CFT.GleasonIsolated

/-! ### g の小さい点の局在 -/

/-- 孤立した場合、g(x) ≤ 3η となる単位点は北極か南極である。
    赤道上の値 W − f(北極) は重みの下界 W + f(北極) > 6η と
    f(北極) ≤ η から 3η より大きく、極でも赤道上でもない点では
    3η < g(x) である。 -/
theorem isolated_gfun_le_pole {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hη : 0 < η) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hgx : gfun f x ≤ 3 * η) :
    x = north ∨ x = -north := by
  by_cases hρ : 0 < rhoSq x
  · by_cases hx2 : x 2 = 0
    · exfalso
      have hgeq : gfun f x = W - f north := gfun_equator hf hx hx2
      have hW := isolated_weight_gt hf hiso
      linarith
    · exfalso
      have hb := isolated_gfun_bounds_all hf hiso hx hρ hx2
      linarith [hb.1]
  · have hρ0 : rhoSq x = 0 :=
      le_antisymm (le_of_not_gt hρ) (rhoSq_nonneg x)
    obtain ⟨h0, h1, h2⟩ := unit_of_rhoSq_eq_zero hx hρ0
    rcases h2 with h2 | h2
    · left
      funext i
      fin_cases i <;> simp [north, h0, h1, h2]
    · right
      funext i
      fin_cases i <;> simp [north, h0, h1, h2]

/-- 孤立した場合、g の下限への最小化列は十分先では極に一致する。
    下限は 2f(北極) であり、1/(n+1) < η の範囲では
    g(a n) < 2f(北極) + η ≤ 3η となるためである。 -/
theorem isolated_minimizing_seq_eventually_pole {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hnn : ∀ u, 0 ≤ f u)
    (hη : 0 < η) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η) :
    ∃ a : ℕ → Vec, (∀ n : ℕ, CFT.GleasonFrame.IsUnit (a n) ∧
        gfun f (a n) < infSphere (gfun f) + 1 / (n + 1 : ℝ)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n = north ∨ a n = -north := by
  obtain ⟨a, ha⟩ := exists_minimizing_seq (gfun_nonneg hnn)
  refine ⟨a, ha, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hn 1
  have h2 : (1 : ℝ) / (N + 1 : ℝ) < η := hN
  have hinf : infSphere (gfun f) = 2 * f north :=
    isolated_inf_eq hf hnn hη hfn hiso
  have hgx : gfun f (a n) ≤ 3 * η := by
    have h := (ha n).2
    rw [hinf] at h
    linarith
  exact isolated_gfun_le_pole hf hη hfn hiso (ha n).1 hgx

/-! ### 極回転の軌道平均 -/

/-- 極回転の軌道 {x, ux, u²x, u³x} 上の f の平均。 -/
noncomputable def orbitAvg (f : Vec → ℝ) (x : Vec) : ℝ :=
  (f x + f (polarRot x) + f (polarRot (polarRot x))
    + f (polarRot (polarRot (polarRot x)))) / 4

theorem orbitAvg_eq_gfun (f : Vec → ℝ) (x : Vec) :
    orbitAvg f x
      = (gfun f x + gfun f (polarRot (polarRot x))) / 4 := by
  unfold orbitAvg gfun
  ring

/-- 軌道平均は極回転で不変である。 -/
theorem orbitAvg_polarRot (f : Vec → ℝ) (x : Vec) :
    orbitAvg f (polarRot x) = orbitAvg f x := by
  unfold orbitAvg
  rw [polarRot_four]
  ring

theorem orbitAvg_nonneg {f : Vec → ℝ} (hnn : ∀ u, 0 ≤ f u) (x : Vec) :
    0 ≤ orbitAvg f x := by
  unfold orbitAvg
  apply div_nonneg _ (by norm_num)
  exact add_nonneg (add_nonneg (add_nonneg (hnn x) (hnn _)) (hnn _)) (hnn _)

/-- 軌道平均は重み W の枠関数である。4つの回転した枠の
    勘定の平均である。 -/
theorem orbitAvg_frame {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) : IsFrameFunction (orbitAvg f) W := by
  intro x y z hx hy hz hxy hxz hyz
  have h1 := hf x y z hx hy hz hxy hxz hyz
  have h2 := hf (polarRot x) (polarRot y) (polarRot z)
    (polarRot_unit hx) (polarRot_unit hy) (polarRot_unit hz)
    (polarRot_orth hxy) (polarRot_orth hxz) (polarRot_orth hyz)
  have h3 := hf (polarRot (polarRot x)) (polarRot (polarRot y))
    (polarRot (polarRot z))
    (polarRot_unit (polarRot_unit hx))
    (polarRot_unit (polarRot_unit hy))
    (polarRot_unit (polarRot_unit hz))
    (polarRot_orth (polarRot_orth hxy))
    (polarRot_orth (polarRot_orth hxz))
    (polarRot_orth (polarRot_orth hyz))
  have h4 := hf (polarRot (polarRot (polarRot x)))
    (polarRot (polarRot (polarRot y)))
    (polarRot (polarRot (polarRot z)))
    (polarRot_unit (polarRot_unit (polarRot_unit hx)))
    (polarRot_unit (polarRot_unit (polarRot_unit hy)))
    (polarRot_unit (polarRot_unit (polarRot_unit hz)))
    (polarRot_orth (polarRot_orth (polarRot_orth hxy)))
    (polarRot_orth (polarRot_orth (polarRot_orth hxz)))
    (polarRot_orth (polarRot_orth (polarRot_orth hyz)))
  unfold orbitAvg
  linarith

/-- 北極での軌道平均は f(北極) に等しい。 -/
theorem orbitAvg_north (f : Vec → ℝ) :
    orbitAvg f north = f north := by
  have hrot : polarRot north = north := by
    funext i
    fin_cases i <;> simp [polarRot, north]
  unfold orbitAvg
  simp only [hrot]
  ring

/-- 赤道上での軌道平均は (W − f(北極))/2 に等しい。 -/
theorem orbitAvg_equator {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (hq2 : q 2 = 0) :
    orbitAvg f q = (W - f north) / 2 := by
  have h1 : gfun f q = W - f north := gfun_equator hf hq hq2
  have h2 : gfun f (polarRot (polarRot q)) = W - f north := by
    apply gfun_equator hf
      (polarRot_unit (polarRot_unit hq))
    rw [polarRot_two_coord, polarRot_two_coord]
    exact hq2
  rw [orbitAvg_eq_gfun, h1, h2]
  ring

/-- 緯度45°での軌道平均は (W + f(北極))/4 に等しい。 -/
theorem orbitAvg_latitude_half {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hρ : 0 < rhoSq x) (hx2 : x 2 ^ 2 = 1 / 2) :
    orbitAvg f x = (W + f north) / 4 := by
  unfold orbitAvg
  rw [orbit_sum_latitude_half hf hx hρ hx2]

/-- 孤立した場合、極でない北半球の点では軌道平均は 3η/2 より
    大きい。軌道平均を取っても極での跳びは消えない。 -/
theorem isolated_orbitAvg_gt {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hx2 : 0 < x 2) (hρ : 0 < rhoSq x) :
    3 * η / 2 < orbitAvg f x := by
  have hb := isolated_orbit_sum_bounds hf hiso hx hx2 hρ
  unfold orbitAvg
  linarith [hb.1]

/-- 孤立した場合、軌道平均の北極での跳びは η/2 より大きい。 -/
theorem isolated_orbitAvg_jump {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hx2 : 0 < x 2) (hρ : 0 < rhoSq x) :
    orbitAvg f north + η / 2 < orbitAvg f x := by
  rw [orbitAvg_north]
  have h := isolated_orbitAvg_gt hf hiso hx hx2 hρ
  linarith

/-- 孤立した場合、軌道平均の赤道での跳びも η/2 より大きい。
    赤道上でない北半球の点での値は赤道上の値より下にある。 -/
theorem isolated_orbitAvg_equator_jump {f : Vec → ℝ} {W η : ℝ}
    (hf : IsFrameFunction f W) (hfn : f north ≤ η)
    (hiso : IsolatedPoleMin f η)
    {x : Vec} (hx : CFT.GleasonFrame.IsUnit x)
    (hx2 : 0 < x 2) (hρ : 0 < rhoSq x)
    {q : Vec} (hq : CFT.GleasonFrame.IsUnit q) (hq2 : q 2 = 0) :
    orbitAvg f x + η / 2 < orbitAvg f q := by
  rw [orbitAvg_equator hf hq hq2]
  have hb := isolated_orbit_sum_bounds hf hiso hx hx2 hρ
  unfold orbitAvg
  linarith [hb.2, hfn]

/-! ### 第2の軸の二分法と二軸の勘定 -/

/-- x 軸に直交する方向の成分の二乗和。 -/
def rhoSqX (q : Vec) : ℝ := q 1 ^ 2 + q 2 ^ 2

/-- 第2の軸（x 軸）についての、軸上でない近似最小点の存在。 -/
def NonPoleApproxMinX (f : Vec → ℝ) (η : ℝ) : Prop :=
  ∃ z : Vec, CFT.GleasonFrame.IsUnit z ∧ 0 < z 0 ∧
    0 < rhoSqX z ∧ gfunX f z ≤ 3 * η

/-- 第2の軸についての孤立：軸上でない x₀ > 0 の点では
    gfunX > 3η。 -/
def IsolatedPoleMinX (f : Vec → ℝ) (η : ℝ) : Prop :=
  ∀ z : Vec, CFT.GleasonFrame.IsUnit z → 0 < z 0 →
    0 < rhoSqX z → 3 * η < gfunX f z

theorem nonpoleX_or_isolatedX (f : Vec → ℝ) (η : ℝ) :
    NonPoleApproxMinX f η ∨ IsolatedPoleMinX f η := by
  by_cases h : NonPoleApproxMinX f η
  · exact Or.inl h
  · right
    intro z hz hz0 hzρ
    by_contra hle
    push_neg at hle
    exact h ⟨z, hz, hz0, hzρ, hle⟩

/-- 第2の軸で孤立した場合、軸方向の点での跳びは η より大きい。 -/
theorem isolatedX_pole_jump {f : Vec → ℝ} {η : ℝ}
    (hfe : f east ≤ η) (hiso : IsolatedPoleMinX f η)
    {z : Vec} (hz : CFT.GleasonFrame.IsUnit z) (hz0 : 0 < z 0)
    (hzρ : 0 < rhoSqX z) :
    gfunX f east + η < gfunX f z := by
  have hgt := hiso z hz hz0 hzρ
  rw [gfunX_east]
  linarith

/-- 2つの軸の極回転和を結ぶ勘定：
    gfunX f 北極 − g f east = f(北極) − f(east)。 -/
theorem two_axis_accounting (f : Vec → ℝ) :
    gfunX f north - gfun f east = f north - f east := by
  have h1 : gfunX f north = f north + f ![0, 1, 0] := gfunX_north f
  have h2 : polarRot east = ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [polarRot, east]
  unfold gfun at *
  rw [h1, h2]
  ring

/-- 枠 {北極, east, ![0,1,0]} の勘定。 -/
theorem frame_north_east {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) :
    f north + f east + f ![0, 1, 0] = W := by
  apply hf north east ![0, 1, 0] north_unit east_unit
    (by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three])
    (by simp [Orth, dot, north, east, Fin.sum_univ_three])
    (by simp [Orth, dot, north, Fin.sum_univ_three])
    (by simp [Orth, dot, east, Fin.sum_univ_three])

/-- 赤道上には f の値が (W − f(北極))/2 以下の点が存在する。
    第2の軸の選び直しの入口である。 -/
theorem exists_equator_f_le_half {f : Vec → ℝ} {W : ℝ}
    (hf : IsFrameFunction f W) :
    ∃ e : Vec, CFT.GleasonFrame.IsUnit e ∧ e 2 = 0 ∧
      f e ≤ (W - f north) / 2 := by
  have hframe := frame_north_east hf
  by_cases hcase : f east ≤ (W - f north) / 2
  · exact ⟨east, east_unit, by simp [east], hcase⟩
  · refine ⟨![0, 1, 0],
      by simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three],
      by simp, ?_⟩
    push_neg at hcase
    linarith

/-! ### スケール反復 -/

/-- 孤立がすべての正のスケールで成り立つことはない。
    極でない北半球の点での g の値は有限であるためである。 -/
theorem not_isolated_all_scales (f : Vec → ℝ) :
    ¬ ∀ η : ℝ, 0 < η → IsolatedPoleMin f η := by
  intro hall
  set z : Vec := ![3 / 5, 0, 4 / 5] with hzdef
  have hz : CFT.GleasonFrame.IsUnit z := by
    simp [CFT.GleasonFrame.IsUnit, dot, Fin.sum_univ_three, hzdef]
    norm_num
  have hz2 : 0 < z 2 := by
    simp [hzdef]
  have hzρ : 0 < rhoSq z := by
    simp [rhoSq, hzdef]
  have hgt := hall (gfun f z / 3 + 1) (by
    by_cases hg : 0 ≤ gfun f z
    · linarith
    · push_neg at hg
      have hgt0 := hall 1 one_pos z hz hz2 hzρ
      linarith) z hz hz2 hzρ
  linarith

/-- スケールの二分法：極でない近似最小点が任意に小さい
    スケールで存在するか、ある正のスケールで孤立する。 -/
theorem scale_dichotomy (f : Vec → ℝ) :
    (∀ ε : ℝ, 0 < ε → NonPoleApproxMin f ε) ∨
      (∃ η : ℝ, 0 < η ∧ IsolatedPoleMin f η) := by
  by_cases h : ∃ η : ℝ, 0 < η ∧ IsolatedPoleMin f η
  · exact Or.inr h
  · left
    intro ε hε
    rcases nonpole_or_isolated f ε with hnon | hiso
    · exact hnon
    · exfalso
      exact h ⟨ε, hε, hiso⟩

/-- 孤立するスケールの集合は下に閉じている：η で孤立すれば
    それより小さい正のスケールでも孤立する。 -/
theorem isolated_scales_downward {f : Vec → ℝ} {η η' : ℝ}
    (h : η' ≤ η) (hiso : IsolatedPoleMin f η) :
    IsolatedPoleMin f η' :=
  isolated_mono h hiso

/-- 極でない近似最小点が存在するスケールの集合は上に閉じている。 -/
theorem nonpole_scales_upward {f : Vec → ℝ} {η η' : ℝ}
    (h : η ≤ η') (hnon : NonPoleApproxMin f η) :
    NonPoleApproxMin f η' :=
  nonpole_mono h hnon

end CFT.GleasonTwoAxis
