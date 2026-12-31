/-
  首と帽子の滑らかなつなぎ目、5 段目:厳密な首と厳密な帽子を C^∞ につなぐ初期データ

  首の半径 1、時間対称、電場なし、G = 1。exists_start の解 ξ、exists_shoot の λ と Z を使って
    r = 1 − e²ξ、 W = −e·w、 Λ = e(s ≤ 1)、 Λ = e ξ'√(r/Z)(s > 1)
  とおく(切り口に沿った長さは dl = Λ ds)。

  定理 exists_smooth_junction:ある m ≥ 1 と e₁ > 0 があり、0 < e < e₁ のどの e にも、s < m + 3/2 で
    * Λ、r、W は C^∞、Λ > 0、r ≥ 1/2
    * 切り口の拘束 Constr をみたす
    * s ≤ 0 では厳密な首:Λ = e、r = 1、W = 0
    * 1 + m ≤ s では厳密な帽子:r = cos θ、W = −sin θ、dθ = Λ ds(0 < θ < π/2)

  断り:
    * この定理の主張の中で、e は首の上の目盛り(Λ = e)としてしか現れない。つなぎ目の長さが e とともに
      小さくなることは主張に入っていない(長さの評価を入れた定理は SmoothJunctionWidth の exists_thin_junction)
    * 帽子の部分は、赤道のすぐ外の細い帯 1 + m ≤ s < m + 3/2 だけ。極まで延ばして閉じることは示していない
    * 時間対称で電場なしなので、運動量拘束と Gauss の法則は両辺 0(定理には入れていない)。時間発展は扱わない
-/
import CFT.Junction.SmoothJunctionShoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace CFT.SmoothJunction

open Set Filter Topology MeasureTheory

/-! ### 補題 -/

theorem st'_zero {s : ℝ} (h : s ≤ 0 ∨ 1 ≤ s) : deriv st s = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [st_zero h]; exact st_nonneg y
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [st_one h]; exact st_le y

theorem ch'_start {m s : ℝ} (hm : 0 < m) (h : s ≤ 1) : ch' m s = 0 := by
  unfold ch'; rw [st'_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)), zero_div]
theorem ch'_end {m s : ℝ} (hm : 0 < m) (h : 1 + m ≤ s) : ch' m s = 0 := by
  unfold ch'; rw [st'_zero (Or.inr ((one_le_div hm).mpr (by linarith))), zero_div]

/-- 開集合の上で微分が C^n なら C^{n+1} -/
theorem cdo_succ {O : Set ℝ} (hO : IsOpen O) {n : ℕ} {f f' : ℝ → ℝ} (hf : ∀ s ∈ O, HasDerivAt f (f' s) s)
    (hn : ContDiffOn ℝ n f' O) : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f O := by
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : WithTop ℕ∞)) hO).mpr
    ⟨fun s hs => (hf s hs).differentiableAt.differentiableWithinAt, fun k => absurd k (WithTop.natCast_ne_top n),
      hn.congr fun s hs => (hf s hs).deriv⟩

/-- 開集合の上で f' = af + b、a と b が C^∞ なら f も C^∞ -/
theorem cdo_linear {O : Set ℝ} (hO : IsOpen O) {f a b : ℝ → ℝ} (hf : ∀ s ∈ O, HasDerivAt f (a s * f s + b s) s)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a O) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b O) : ContDiffOn ℝ (⊤ : ℕ∞) f O := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.mpr fun s hs => (hf s hs).continuousAt.continuousWithinAt
  | succ n ih => exact cdo_succ hO hf (((contDiffOn_infty.mp ha n).mul ih).add (contDiffOn_infty.mp hb n))

/-- 二つの開集合で覆う -/
theorem cdo_cover {A B C : Set ℝ} (hA : IsOpen A) (hB : IsOpen B) (h : ∀ s ∈ C, s ∈ A ∨ s ∈ B) {f : ℝ → ℝ}
    (fA : ContDiffOn ℝ (⊤ : ℕ∞) f A) (fB : ContDiffOn ℝ (⊤ : ℕ∞) f B) : ContDiffOn ℝ (⊤ : ℕ∞) f C := by
  intro s hs
  rcases h s hs with k | k
  · exact (fA.contDiffAt (hA.mem_nhds k)).contDiffWithinAt
  · exact (fB.contDiffAt (hB.mem_nhds k)).contDiffWithinAt

/-- 拘束は、近くで等しい関数にとりかえてよい -/
theorem constr_congr {l x : ℝ} {L L' r r' W W' : ℝ → ℝ} (hL : L =ᶠ[𝓝 x] L') (hr : r =ᶠ[𝓝 x] r') (hW : W =ᶠ[𝓝 x] W')
    (h : Constr l L r W x) : Constr l L' r' W' x := by
  have hd : (fun y => deriv r y / L y) =ᶠ[𝓝 x] fun y => deriv r' y / L' y := by
    filter_upwards [hr.eventuallyEq_nhds, hL] with y a b
    rw [a.deriv_eq, b]
  unfold Constr at *
  rw [← hd.deriv_eq, ← hr.deriv_eq, ← hW.deriv_eq, ← hr.self_of_nhds, ← hL.self_of_nhds, ← hW.self_of_nhds]
  exact h

/-! ### つないだ関数 -/

/-- 面積半径 r -/
noncomputable def rJ (g : ℝ → ℝ → ℝ) (e s : ℝ) : ℝ := 1 - e ^ 2 * I2 g e s

/-- ゲージ場 W -/
noncomputable def WJ (m : ℝ) (g : ℝ → ℝ → ℝ) (e k s : ℝ) : ℝ := -(e * wE m g e k s)

/-- s > 1 での長さの目盛り -/
noncomputable def LG (m : ℝ) (g : ℝ → ℝ → ℝ) (e k s : ℝ) : ℝ := e * (I1 g e s * √(rJ g e s / ZZ m g (e, k) s))

/-- 長さの目盛り Λ -/
noncomputable def LJ (m : ℝ) (g : ℝ → ℝ → ℝ) (e k s : ℝ) : ℝ := if s ≤ 1 then e else LG m g e k s

/-- 帽子の角 θ -/
noncomputable def thJ (g : ℝ → ℝ → ℝ) (e s : ℝ) : ℝ := Real.arcsin (e * qE g e s)

/-- exists_shoot でとった解 -/
structure Glue (m e1 : ℝ) (g : ℝ → ℝ → ℝ) (e k : ℝ) : Prop where
  hm : 0 < m
  H : IsStart (m + 2) e1 g
  e0 : 0 < e
  he : |e| ≤ e1
  hZ : ZZ m g (e, k) (1 + m) = Zt g e (1 + m)
  pos : ∀ s ∈ Icc (1 / 2) (m + 3 / 2), 0 < ZZ m g (e, k) s

namespace Glue

variable {m e1 : ℝ} {g : ℝ → ℝ → ℝ} {e k : ℝ} (G : Glue m e1 g e k)
include G

theorem r_ge {s : ℝ} (h : s ≤ m + 2) : 1 / 2 ≤ rJ g e s := (G.H.2.2.2.2 e G.he s h).1

theorem rE_eq {s : ℝ} (h : s ≤ m + 2) : rE g e s = rJ g e s := rr_eq (by have := G.r_ge h; unfold rJ at this; linarith)

theorem r_hasDeriv (s : ℝ) : HasDerivAt (rJ g e) (-(e ^ 2 * I1 g e s)) s :=
  ((I2_hasDeriv G.H.1 e s).const_mul (e ^ 2)).const_sub 1

theorem q_sq {s : ℝ} (h0 : 0 < s) (h : s ≤ m + 2) : qE g e s ^ 2 = I2 g e s * (1 + rJ g e s) := by
  have := G.r_ge h
  unfold qE
  rw [Real.sq_sqrt (mul_nonneg (G.H.x_pos e h0).le (by linarith [rE_pos (g := g) e s])), G.rE_eq h]

theorem near {s : ℝ} (h : s < m + 2) : ∀ᶠ y in 𝓝 s, y ≤ m + 2 := by
  filter_upwards [gt_mem_nhds h] with y hy using le_of_lt hy

theorem q_hasDeriv {s : ℝ} (h0 : 0 < s) (h : s < m + 2) : HasDerivAt (qE g e) (qE' g e s) s := by
  have q0 := G.H.q_pos e h0
  have ev : qE g e =ᶠ[𝓝 s] fun y => √(I2 g e y * (1 + rJ g e y)) := by
    filter_upwards [G.near h] with y hy
    unfold qE; rw [G.rE_eq hy]
  have e1 : √(I2 g e s * (1 + rJ g e s)) = qE g e s := ev.self_of_nhds.symm
  have p : I2 g e s * (1 + rJ g e s) ≠ 0 := by rw [← G.q_sq h0 h.le]; exact (pow_pos q0 2).ne'
  have d := (((I2_hasDeriv G.H.1 e s).mul ((G.r_hasDeriv s).const_add 1)).sqrt p).congr_of_eventuallyEq ev
  refine d.congr_deriv ?_
  rw [e1]
  unfold qE'
  rw [G.rE_eq h.le, div_eq_div_iff (by positivity) q0.ne']
  have : e ^ 2 * I2 g e s = 1 - rJ g e s := by unfold rJ; ring
  linear_combination (-(I1 g e s) * qE g e s) * this

theorem w_hasDeriv {s : ℝ} (h0 : 0 < s) (h : s < m + 2) : HasDerivAt (wE m g e k) (wE' m g e k s) s :=
  ww_hasDeriv (q' := qE' g e) (G.q_hasDeriv h0 h)

theorem Z_hasDeriv {s : ℝ} (h : s ∈ Icc (1 / 2) (m + 3 / 2)) :
    HasDerivAt (ZZ m g (e, k)) (aE m g e k s * ZZ m g (e, k) s + bE m g e k s) s := G.H.ZZ_hasDeriv (e, k) h

/-- 一次の式の解の一意性(基点 t、区間 [c, d]) -/
theorem uniq {c d t : ℝ} (hc : 1 / 2 ≤ c) (hd : d ≤ m + 3 / 2) (ht : t ∈ Icc c d) {u : ℝ → ℝ}
    (hu : ∀ s ∈ Icc c d, HasDerivAt u (aE m g e k s * u s + bE m g e k s) s) (h1 : ZZ m g (e, k) t = u t) :
    ∀ s ∈ Icc c d, ZZ m g (e, k) s = u s := by
  have key : ∀ f : ℝ → ℝ, (∀ s ∈ Icc c d, HasDerivAt f (aE m g e k s * f s + bE m g e k s) s) → f t = u t →
      ∀ s ∈ Icc c d, f s = linY (aC m g) (bC m g) t (u t) (e, k) s := by
    intro f hf h
    refine linY_unique t (u t) (G.H.aC_continuous (e, k)) (G.H.bC_continuous (e, k)) ht (fun s hs => ?_) h
    rw [show aC m g (e, k) s = aE m g e k s by unfold aC; rw [cl_eq ⟨hc.trans hs.1, hs.2.trans hd⟩],
      show bC m g (e, k) s = bE m g e k s by unfold bC; rw [cl_eq ⟨hc.trans hs.1, hs.2.trans hd⟩]]
    exact hf s hs
  intro s hs
  rw [key _ (fun s hs => G.Z_hasDeriv ⟨hc.trans hs.1, hs.2.trans hd⟩) h1 s hs, key u hu rfl s hs]

/-- s ≤ 1 では、Z は出発の解の値 rξ'² -/
theorem Z_start {s : ℝ} (hs : s ∈ Icc (1 / 2) 1) : ZZ m g (e, k) s = rJ g e s * I1 g e s ^ 2 := by
  have hm := G.hm
  refine G.uniq (c := 1 / 2) (d := 1) (t := 1) le_rfl (by linarith) ⟨by norm_num, le_rfl⟩
    (u := fun s => rJ g e s * I1 g e s ^ 2) (fun s hs => ?_) ?_ s hs
  · have T : s ≤ m + 2 := by linarith [hs.2]
    have v0 := G.H.v_pos e (show 0 < s by linarith [hs.1])
    have r0 : 0 < rJ g e s := by linarith [G.r_ge T]
    refine ((G.r_hasDeriv s).mul ((I1_hasDeriv G.H.1 e s).pow 2)).congr_deriv ?_
    have w : wE m g e k s = om s := ww_start hm hs.2
    have w' : wE' m g e k s = st s := by simp [wE', ww', ch_start hm hs.2, ch'_start hm hs.2]
    have eq := (G.H.2.2.2.2 e G.he s T).2
    change rJ g e s * g e s = st s ^ 2 + e ^ 2 * I1 g e s ^ 2 / 2 + ((1 - e ^ 2 * om s ^ 2) ^ 2 / rJ g e s ^ 2 - 1) / 2 at eq
    have hx : e ^ 2 * I2 g e s = 1 - rJ g e s := by unfold rJ; ring
    have A : aE m g e k s * (rJ g e s * I1 g e s ^ 2) = 2 * st s ^ 2 * I1 g e s := by
      unfold aE; rw [w', G.rE_eq T]
      have := r0.ne'
      have := v0.ne'
      field_simp; ring
    have B : bE m g e k s = I1 g e s * ((1 - e ^ 2 * om s ^ 2) ^ 2 / rJ g e s ^ 2 - 1) := by
      unfold bE; rw [w, G.rE_eq T]
      have n : e ^ 2 * I1 g e s * (om s ^ 2 - I2 g e s) * (rJ g e s + 1 - e ^ 2 * om s ^ 2)
          = I1 g e s * (rJ g e s ^ 2 - (1 - e ^ 2 * om s ^ 2) ^ 2) := by
        linear_combination (-(I1 g e s) * (rJ g e s + 1 - e ^ 2 * om s ^ 2)) * hx
      rw [n]
      have := r0.ne'
      field_simp; ring
    rw [A, B]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (2 * I1 g e s) * eq
  · rw [G.H.ZZ_one]; unfold Z1; rw [G.rE_eq (by linarith)]

/-- s ≥ 1 + m では、Z は帽子の値 rq² -/
theorem Z_end {s : ℝ} (hs : s ∈ Icc (1 + m) (m + 3 / 2)) : ZZ m g (e, k) s = rJ g e s * qE g e s ^ 2 := by
  have hm := G.hm
  have h := G.uniq (c := 1 + m) (d := m + 3 / 2) (t := 1 + m) (by linarith) le_rfl ⟨le_rfl, by linarith⟩
    (u := fun s => rJ g e s * (I2 g e s * (1 + rJ g e s))) (fun s hs => ?_)
    (by rw [G.hZ]; unfold Zt; rw [G.rE_eq (by linarith)]) s hs
  · rw [h, G.q_sq (by linarith [hs.1]) (by linarith [hs.2])]
  · have T : s ≤ m + 2 := by linarith [hs.2]
    have s0 : 0 < s := by linarith [hs.1]
    have v0 := (G.H.v_pos e s0).ne'
    have x0 := (G.H.x_pos e s0).ne'
    have r1 := G.r_ge T
    have r0 : rJ g e s ≠ 0 := by intro h; linarith
    have r2 : 1 + rJ g e s ≠ 0 := by intro h; linarith
    refine ((G.r_hasDeriv s).mul ((I2_hasDeriv G.H.1 e s).mul ((G.r_hasDeriv s).const_add 1))).congr_deriv ?_
    have w : wE m g e k s = qE g e s := ww_end hm hs.1
    have w' : wE' m g e k s = qE' g e s := by simp [wE', ww', ch_end hm hs.1, ch'_end hm hs.1]
    have hx : e ^ 2 * I2 g e s = 1 - rJ g e s := by unfold rJ; ring
    have A : aE m g e k s * (rJ g e s * (I2 g e s * (1 + rJ g e s))) = 2 * I1 g e s * rJ g e s ^ 2 := by
      unfold aE; rw [w']; unfold qE'; rw [G.rE_eq T, div_pow, G.q_sq s0 T]
      field_simp; ring
    have B : bE m g e k s = -(I1 g e s * (1 - rJ g e s ^ 2)) := by
      unfold bE; rw [w, G.rE_eq T, G.q_sq s0 T]
      have n : e ^ 2 * I1 g e s * (I2 g e s * (1 + rJ g e s) - I2 g e s) *
          (rJ g e s + 1 - e ^ 2 * (I2 g e s * (1 + rJ g e s))) = I1 g e s * (1 - rJ g e s ^ 2) * rJ g e s ^ 2 := by
        have : e ^ 2 * I1 g e s * (I2 g e s * (1 + rJ g e s) - I2 g e s) *
          (rJ g e s + 1 - e ^ 2 * (I2 g e s * (1 + rJ g e s)))
            = I1 g e s * (e ^ 2 * I2 g e s) * rJ g e s * (rJ g e s + 1 - (e ^ 2 * I2 g e s) * (1 + rJ g e s)) := by ring
        rw [this, hx]; ring
      rw [n, mul_div_assoc, div_self (pow_ne_zero 2 r0), mul_one]
    rw [A, B]
    linear_combination (-(I1 g e s) * (1 + rJ g e s) - I1 g e s * rJ g e s) * hx

/-! ### 長さの目盛り -/

theorem LG_pos {s : ℝ} (hs : s ∈ Icc (1 / 2) (m + 3 / 2)) : 0 < LG m g e k s := by
  have r0 : 0 < rJ g e s := by linarith [G.r_ge (show s ≤ m + 2 by linarith [hs.2])]
  exact mul_pos G.e0 (mul_pos (G.H.v_pos e (by linarith [hs.1])) (Real.sqrt_pos.mpr (div_pos r0 (G.pos s hs))))

/-- 重なり 1/2 ≤ s ≤ 1 では Λ = e -/
theorem LG_start {s : ℝ} (hs : s ∈ Icc (1 / 2) 1) : LG m g e k s = e := by
  have hm := G.hm
  have r0 : 0 < rJ g e s := by linarith [G.r_ge (show s ≤ m + 2 by linarith [hs.2])]
  have v0 := G.H.v_pos e (show 0 < s by linarith [hs.1])
  unfold LG
  rw [G.Z_start hs, show rJ g e s / (rJ g e s * I1 g e s ^ 2) = ((I1 g e s)⁻¹) ^ 2 by
    have := r0.ne'; have := v0.ne'; field_simp, Real.sqrt_sq (inv_pos.mpr v0).le, mul_inv_cancel₀ v0.ne', mul_one]

theorem LG_end {s : ℝ} (hs : s ∈ Icc (1 + m) (m + 3 / 2)) : LG m g e k s = e * I1 g e s / qE g e s := by
  have hm := G.hm
  have r0 : 0 < rJ g e s := by linarith [G.r_ge (show s ≤ m + 2 by linarith [hs.2])]
  have q0 := G.H.q_pos e (show 0 < s by linarith [hs.1])
  unfold LG
  rw [G.Z_end hs, show rJ g e s / (rJ g e s * qE g e s ^ 2) = ((qE g e s)⁻¹) ^ 2 by
    have := r0.ne'; have := q0.ne'; field_simp, Real.sqrt_sq (inv_pos.mpr q0).le]
  ring

theorem LJ_eq {s : ℝ} (h : 1 / 2 ≤ s) : LJ m g e k s = LG m g e k s := by
  unfold LJ
  split_ifs with k
  · exact (G.LG_start ⟨h, k⟩).symm
  · rfl

theorem LJ_pos {s : ℝ} (hs : s ≤ m + 3 / 2) : 0 < LJ m g e k s := by
  by_cases h : s ≤ 1
  · unfold LJ; rw [if_pos h]; exact G.e0
  · have h' : 1 / 2 ≤ s := by linarith
    rw [G.LJ_eq h']; exact G.LG_pos ⟨h', hs⟩

/-! ### 拘束 -/

theorem constr {s : ℝ} (hs : s < m + 3 / 2) : Constr 1 (LJ m g e k) (rJ g e) (WJ m g e k) s := by
  have hm := G.hm
  rcases lt_or_le s 1 with h | h
  · obtain ⟨a, b⟩ := G.H.2.2.2.2 e G.he s (by linarith)
    refine constr_congr ?_ (EventuallyEq.refl _ _) ?_ (start_constr G.H.1 G.e0.ne' a b)
    · filter_upwards [gt_mem_nhds h] with y hy
      unfold LJ; rw [if_pos (le_of_lt hy)]
    · filter_upwards [gt_mem_nhds h] with y hy
      show -(e * om y) = -(e * ww m (qE g e) k y)
      rw [ww_start hm (le_of_lt hy)]
  · have T : s ≤ m + 2 := by linarith
    have s0 : 0 < s := by linarith
    have J : s ∈ Icc (1 / 2) (m + 3 / 2) := ⟨by linarith, hs.le⟩
    have e2 : 0 < e ^ 2 := pow_pos G.e0 2
    have v0 := G.H.v_pos e s0
    have r0 : 0 < rJ g e s := by linarith [G.r_ge T]
    have z0 := G.pos s J
    have hY : HasDerivAt (fun y => e ^ 2 * ZZ m g (e, k) y)
        (-(2 * 1 ^ 2 * (-(e * wE' m g e k s)) ^ 2 / (rJ g e s * -(e ^ 2 * I1 g e s))) * (e ^ 2 * ZZ m g (e, k) s)
          + -(e ^ 2 * I1 g e s) * (1 - 1 ^ 2 * (1 - WJ m g e k s ^ 2) ^ 2 / rJ g e s ^ 2)) s := by
      refine ((G.Z_hasDeriv J).const_mul (e ^ 2)).congr_deriv ?_
      have hx : e ^ 2 * I2 g e s = 1 - rJ g e s := by unfold rJ; ring
      have A : aE m g e k s = -(2 * 1 ^ 2 * (-(e * wE' m g e k s)) ^ 2 / (rJ g e s * -(e ^ 2 * I1 g e s))) := by
        unfold aE; rw [G.rE_eq T]
        have := r0.ne'; have := v0.ne'; have := G.e0.ne'
        field_simp; ring
      have B : bE m g e k s = -(I1 g e s) * (1 - 1 ^ 2 * (1 - WJ m g e k s ^ 2) ^ 2 / rJ g e s ^ 2) := by
        unfold bE WJ; rw [G.rE_eq T]
        have n : e ^ 2 * I1 g e s * (wE m g e k s ^ 2 - I2 g e s) * (rJ g e s + 1 - e ^ 2 * wE m g e k s ^ 2)
            = I1 g e s * (rJ g e s ^ 2 - (1 - e ^ 2 * wE m g e k s ^ 2) ^ 2) := by
          linear_combination (-(I1 g e s) * (rJ g e s + 1 - e ^ 2 * wE m g e k s ^ 2)) * hx
        rw [n, one_pow, one_mul, mul_div_assoc, sub_div, div_self (pow_ne_zero 2 r0.ne')]
        ring
      rw [← A, B]; ring
    have c := constr_of_linear (l := 1) (r := rJ g e) (r1 := fun y => -(e ^ 2 * I1 g e y)) (W := WJ m g e k)
      (Y := fun y => e ^ 2 * ZZ m g (e, k) y) (W1 := -(e * wE' m g e k s)) (x := s)
      (Eventually.of_forall G.r_hasDeriv) (by have := mul_pos e2 v0; simpa using this) r0 (mul_pos e2 z0)
      ((I1_hasDeriv G.H.1 e s).continuousAt.const_mul (e ^ 2) |>.neg)
      (((G.w_hasDeriv s0 (by linarith)).const_mul e).neg) hY
    refine constr_congr ?_ (EventuallyEq.refl _ _) (EventuallyEq.refl _ _) c
    filter_upwards [lt_mem_nhds (show 1 / 2 < s by linarith), gt_mem_nhds hs] with y h1 h2
    have r0 : 0 < rJ g e y := by linarith [G.r_ge (show y ≤ m + 2 by linarith)]
    have z0 := G.pos y ⟨h1.le, h2.le⟩
    rw [G.LJ_eq h1.le]
    show - -(e ^ 2 * I1 g e y) / √(e ^ 2 * ZZ m g (e, k) y / rJ g e y) = e * (I1 g e y * √(rJ g e y / ZZ m g (e, k) y))
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq G.e0.le,
      show rJ g e y / ZZ m g (e, k) y = (ZZ m g (e, k) y / rJ g e y)⁻¹ by rw [inv_div], Real.sqrt_inv]
    have := (Real.sqrt_pos.mpr (div_pos z0 r0)).ne'
    have := G.e0.ne'
    generalize √(ZZ m g (e, k) y / rJ g e y) = z at *
    field_simp; ring

/-! ### 滑らかさ -/

theorem r_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (rJ g e) (Iio (m + 2)) :=
  contDiffOn_const.sub (contDiffOn_const.mul (start_smooth G.H.1 (G.H.2.2.2.2 e G.he)).1)

theorem v_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (I1 g e) (Iio (m + 2)) := (start_smooth G.H.1 (G.H.2.2.2.2 e G.he)).2

theorem q_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (qE g e) (Ioo 0 (m + 2)) := by
  have sub : Ioo 0 (m + 2) ⊆ Iio (m + 2) := fun s hs => hs.2
  have a : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => I2 g e s * (1 + rJ g e s)) (Ioo 0 (m + 2)) :=
    ((start_smooth G.H.1 (G.H.2.2.2.2 e G.he)).1.mono sub).mul (contDiffOn_const.add (G.r_smooth.mono sub))
  refine (a.sqrt fun s hs => ?_).congr fun s hs => ?_
  · rw [← G.q_sq hs.1 hs.2.le]; exact (pow_pos (G.H.q_pos e hs.1) 2).ne'
  · unfold qE; rw [G.rE_eq hs.2.le]

theorem ch_smooth : ContDiff ℝ (⊤ : ℕ∞) (ch m) := st_contDiff.comp ((contDiff_id.sub contDiff_const).div_const m)

theorem ch'_smooth : ContDiff ℝ (⊤ : ℕ∞) (ch' m) :=
  ((contDiff_infty_iff_deriv.mp st_contDiff).2.comp ((contDiff_id.sub contDiff_const).div_const m)).div_const m

theorem w_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (wE m g e k) (Ioo 0 (m + 2)) := by
  have c := G.ch_smooth.contDiffOn (s := Ioo 0 (m + 2))
  exact (((contDiffOn_const.sub c).mul om_contDiff.contDiffOn).add (c.mul G.q_smooth)).add
    (contDiffOn_const.mul (c.mul (contDiffOn_const.sub c)))

theorem w'_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (wE' m g e k) (Ioo 0 (m + 2)) := by
  have sub : Ioo 0 (m + 2) ⊆ Iio (m + 2) := fun s hs => hs.2
  have c := G.ch_smooth.contDiffOn (s := Ioo 0 (m + 2))
  have c' := G.ch'_smooth.contDiffOn (s := Ioo 0 (m + 2))
  have q' : ContDiffOn ℝ (⊤ : ℕ∞) (qE' g e) (Ioo 0 (m + 2)) :=
    (((G.v_smooth.mono sub).mul (G.r_smooth.mono sub)).div G.q_smooth fun s hs => (G.H.q_pos e hs.1).ne').congr
      fun s hs => by unfold qE'; rw [G.rE_eq hs.2.le]; rfl
  exact ((((contDiffOn_const.sub c).mul st_contDiff.contDiffOn).add (c.mul q')).sub
    (c'.mul (om_contDiff.contDiffOn.sub G.q_smooth))).add
      (contDiffOn_const.mul (c'.mul (contDiffOn_const.sub (contDiffOn_const.mul c))))

theorem Z_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (ZZ m g (e, k)) (Ioo (1 / 2) (m + 3 / 2)) := by
  have s1 : Ioo (1 / 2) (m + 3 / 2) ⊆ Ioo 0 (m + 2) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have s2 : Ioo (1 / 2) (m + 3 / 2) ⊆ Iio (m + 2) := fun s hs => (s1 hs).2
  have r := G.r_smooth.mono s2
  have v := G.v_smooth.mono s2
  have x := (start_smooth G.H.1 (G.H.2.2.2.2 e G.he)).1.mono s2
  have w := G.w_smooth.mono s1
  have w' := G.w'_smooth.mono s1
  have r0 : ∀ s ∈ Ioo (1 / 2) (m + 3 / 2), rJ g e s ≠ 0 := fun s hs h => by linarith [G.r_ge (s2 hs).le]
  have v0 : ∀ s ∈ Ioo (1 / 2) (m + 3 / 2), I1 g e s ≠ 0 := fun s hs => (G.H.v_pos e (s1 hs).1).ne'
  refine cdo_linear isOpen_Ioo (a := aE m g e k) (b := bE m g e k)
    (fun s hs => G.Z_hasDeriv ⟨hs.1.le, hs.2.le⟩) ?_ ?_
  · have a : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => 2 * wE' m g e k s ^ 2 / (rJ g e s * I1 g e s)) (Ioo (1 / 2) (m + 3 / 2)) :=
      (contDiffOn_const.mul (w'.pow 2)).div (r.mul v) fun s hs => mul_ne_zero (r0 s hs) (v0 s hs)
    refine a.congr fun s hs => ?_
    unfold aE; rw [G.rE_eq (s2 hs).le]
  · have b : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => -(e ^ 2 * I1 g e s * (wE m g e k s ^ 2 - I2 g e s) *
        (rJ g e s + 1 - e ^ 2 * wE m g e k s ^ 2) / rJ g e s ^ 2)) (Ioo (1 / 2) (m + 3 / 2)) :=
      ((((contDiffOn_const.mul v).mul ((w.pow 2).sub x)).mul
        ((r.add contDiffOn_const).sub (contDiffOn_const.mul (w.pow 2)))).div (r.pow 2)
          fun s hs => pow_ne_zero 2 (r0 s hs)).neg
    refine b.congr fun s hs => ?_
    unfold bE; rw [G.rE_eq (s2 hs).le]

theorem cover : ∀ s ∈ Iio (m + 3 / 2), s ∈ Iio (1 : ℝ) ∨ s ∈ Ioo (1 / 2) (m + 3 / 2) := by
  intro s hs
  rcases lt_or_le s 1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith, hs⟩

theorem W_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (WJ m g e k) (Iio (m + 3 / 2)) := by
  refine cdo_cover isOpen_Iio isOpen_Ioo G.cover ?_ ?_
  · refine (contDiffOn_const.mul om_contDiff.contDiffOn).neg.congr (f := fun s => -(e * om s)) fun s hs => ?_
    show -(e * ww m (qE g e) k s) = _
    rw [ww_start G.hm (le_of_lt hs)]
  · exact (contDiffOn_const.mul (G.w_smooth.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).neg

theorem L_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (LJ m g e k) (Iio (m + 3 / 2)) := by
  refine cdo_cover isOpen_Iio isOpen_Ioo G.cover ?_ ?_
  · refine (contDiffOn_const (c := e)).congr fun s hs => ?_
    unfold LJ; rw [if_pos (le_of_lt hs)]
  · have s2 : Ioo (1 / 2) (m + 3 / 2) ⊆ Iio (m + 2) := fun s hs => by
      show s < m + 2
      linarith [hs.2]
    have z0 : ∀ s ∈ Ioo (1 / 2) (m + 3 / 2), 0 < ZZ m g (e, k) s := fun s hs => G.pos s ⟨hs.1.le, hs.2.le⟩
    have a : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => rJ g e s / ZZ m g (e, k) s) (Ioo (1 / 2) (m + 3 / 2)) :=
      (G.r_smooth.mono s2).div G.Z_smooth fun s hs => (z0 s hs).ne'
    refine (contDiffOn_const.mul ((G.v_smooth.mono s2).mul (a.sqrt fun s hs => ?_))).congr fun s hs => G.LJ_eq hs.1.le
    exact (div_pos (by linarith [G.r_ge (le_of_lt (s2 hs))]) (z0 s hs)).ne'

/-! ### 両端 -/

theorem neck {s : ℝ} (h : s ≤ 0) : LJ m g e k s = e ∧ rJ g e s = 1 ∧ WJ m g e k s = 0 := by
  refine ⟨by unfold LJ; rw [if_pos (by linarith)], ?_, ?_⟩
  · unfold rJ; rw [I2_zero (G.H.2.2.1 e) h]; ring
  · show -(e * ww m (qE g e) k s) = 0
    rw [ww_start G.hm (by linarith), om_zero h]; ring

theorem cap {s : ℝ} (hs : s ∈ Ico (1 + m) (m + 3 / 2)) :
    0 < thJ g e s ∧ thJ g e s < Real.pi / 2 ∧ HasDerivAt (thJ g e) (LJ m g e k s) s ∧
      rJ g e s = Real.cos (thJ g e s) ∧ WJ m g e k s = -Real.sin (thJ g e s) := by
  have hm := G.hm
  have T : s ≤ m + 2 := by linarith [hs.2]
  have s0 : 0 < s := by linarith [hs.1]
  have r0 : 0 < rJ g e s := by linarith [G.r_ge T]
  have q0 := G.H.q_pos e s0
  have y0 : 0 < e * qE g e s := mul_pos G.e0 q0
  have one : 1 - (e * qE g e s) ^ 2 = rJ g e s ^ 2 := by
    rw [mul_pow, G.q_sq s0 T]
    have hx : e ^ 2 * I2 g e s = 1 - rJ g e s := by unfold rJ; ring
    linear_combination (-(1 + rJ g e s)) * hx
  have y1 : e * qE g e s < 1 := by nlinarith [pow_pos r0 2]
  have sn : Real.sin (thJ g e s) = e * qE g e s := Real.sin_arcsin (by linarith) y1.le
  refine ⟨Real.arcsin_pos.mpr y0, Real.arcsin_lt_pi_div_two.mpr y1, ?_, ?_, ?_⟩
  · have d := (Real.hasDerivAt_arcsin (by linarith) y1.ne).comp s ((G.q_hasDeriv s0 (by linarith [hs.2])).const_mul e)
    refine d.congr_deriv ?_
    rw [one, Real.sqrt_sq r0.le, G.LJ_eq (by linarith [hs.1]), G.LG_end ⟨hs.1, hs.2.le⟩]
    unfold qE'
    rw [G.rE_eq T]
    have := r0.ne'; have := q0.ne'
    field_simp; ring
  · show _ = Real.cos (Real.arcsin (e * qE g e s))
    rw [Real.cos_arcsin, one, Real.sqrt_sq r0.le]
  · rw [sn]
    show -(e * ww m (qE g e) k s) = _
    rw [ww_end hm hs.1]

end Glue

/-- 厳密な首と厳密な帽子を C^∞ につなぎ、拘束を厳密にみたす初期データがある(つなぎ目の幅の評価は含まない) -/
theorem exists_smooth_junction : ∃ m e1 : ℝ, 1 ≤ m ∧ 0 < e1 ∧ ∀ e, 0 < e → e < e1 → ∃ L r W θ : ℝ → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) L (Iio (m + 3 / 2)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) r (Iio (m + 3 / 2)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) W (Iio (m + 3 / 2)) ∧
    (∀ s < m + 3 / 2, 0 < L s ∧ 1 / 2 ≤ r s ∧ Constr 1 L r W s) ∧
    (∀ s ≤ 0, L s = e ∧ r s = 1 ∧ W s = 0) ∧
    ∀ s ∈ Ico (1 + m) (m + 3 / 2), 0 < θ s ∧ θ s < Real.pi / 2 ∧ HasDerivAt θ (L s) s ∧
      r s = Real.cos (θ s) ∧ W s = -Real.sin (θ s) := by
  obtain ⟨m, L, c, e1, hm, -, c0, e1p, g, H, h⟩ := exists_shoot
  refine ⟨m, e1, hm, e1p, fun e e0 he => ?_⟩
  have ae : |e| < e1 := by rwa [abs_of_pos e0]
  obtain ⟨k, -, -, hZ, hc⟩ := h e ae
  have G : Glue m e1 g e k := ⟨by linarith, H, e0, ae.le, hZ, fun s hs => c0.trans_le (hc s hs)⟩
  exact ⟨LJ m g e k, rJ g e, WJ m g e k, thJ g e, G.L_smooth,
    G.r_smooth.mono fun s hs => by show s < m + 2; linarith [show s < m + 3 / 2 from hs], G.W_smooth,
    fun s hs => ⟨G.LJ_pos hs.le, G.r_ge (by linarith), G.constr hs⟩, fun s hs => G.neck hs, fun s hs => G.cap hs⟩

end CFT.SmoothJunction
