/-
  XI.7-B の重力の部分、4 段目:小さい結合での不動点の存在

  MonopoleSource の v₀ … v₄ を r > 0 の有界な連続関数 V₀ … V₄ とし、写像
    P̂ = opP(src1, src2)、Q̂ = opQ(src1, src2)、
    p̃ = ε P̂、q̃ = 2ε Q̂、w̃ = ε opW(f, g)、k̃ = ε opK(f, g)、m̃ = ∫_0^r mass
    f = P̂ − w̃k̃、g = (2Q̂ − w̃²)/r²(右辺の w̃、k̃ は元の V から作る)
  を考える(phi)。各成分は重みで割って V の成分に戻す。

  定理:
    * fix_abs:半径 R の球を自分に移し、差を半分にする写像は不動点をもつ(縮小写像の原理)
    * phi_lip:差は 8×10⁸ C ε |V − V'| 以下(C は Con の定数で、R だけによる)
    * exists_fix:ε₀ > 0 があって、0 < ε < ε₀ なら ε ≤ 1、εR ≤ 1 で、r > 0 で連続な不動点 V がある。
      V の大きさは ε によらない R 以下

  断り:ε₀ はとても小さい数で、最良の範囲ではない。球の中での一意性と、原点での滑らかさは述べていない。
  不動点が重力入りの方程式の解であることは次の段。
-/
import CFT.Quantum.MonopoleSource
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Basic

namespace CFT.PsMonopole

open Real Set MeasureTheory

/-! ### 縮小写像の原理 -/

/-- r > 0 で連続、大きさ R 以下 -/
def Good (R : ℝ) (V : Fin 5 → ℝ → ℝ) : Prop :=
  (∀ i, ContinuousOn (V i) (Ioi 0)) ∧ ∀ i r, 0 < r → |V i r| ≤ R

open BoundedContinuousFunction in
/-- 有界連続関数にする -/
noncomputable def toB {R : ℝ} {V : Fin 5 → ℝ → ℝ} (hV : Good R V) (i : Fin 5) : Ioi (0 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ioi (0 : ℝ) => V i x)
    (continuousOn_iff_continuous_restrict.mp (hV.1 i)) R (fun x => hV.2 i x x.2)

/-- r > 0 の外では 0 とする -/
noncomputable def ext0 (v : Fin 5 → BoundedContinuousFunction (Ioi (0 : ℝ)) ℝ) (i : Fin 5) (r : ℝ) : ℝ :=
  if h : 0 < r then v i ⟨r, h⟩ else 0

theorem ext0_pos (v : Fin 5 → BoundedContinuousFunction (Ioi (0 : ℝ)) ℝ) (i : Fin 5) {r : ℝ} (h : 0 < r) :
    ext0 v i r = v i ⟨r, h⟩ := dif_pos h

theorem ext0_good {R : ℝ} {v : Fin 5 → BoundedContinuousFunction (Ioi (0 : ℝ)) ℝ} (hv : ‖v‖ ≤ R) :
    Good R (ext0 v) := by
  constructor
  · intro i
    rw [continuousOn_iff_continuous_restrict]
    refine (v i).continuous.congr fun x => ?_
    rw [restrict_apply, ext0_pos v i x.2]
  · intro i r hr
    rw [ext0_pos v i hr, ← Real.norm_eq_abs]
    exact ((v i).norm_coe_le_norm _).trans ((norm_le_pi_norm v i).trans hv)

/-- 縮小写像の原理(r > 0 の連続関数 5 個の組) -/
theorem fix_abs {R : ℝ} (hR : 0 ≤ R) (Φ : (Fin 5 → ℝ → ℝ) → Fin 5 → ℝ → ℝ)
    (hg : ∀ V, Good R V → Good R (Φ V))
    (hL : ∀ V V', Good R V → Good R V' → ∀ D, (∀ i r, 0 < r → |V i r - V' i r| ≤ D) →
      ∀ i r, 0 < r → |Φ V i r - Φ V' i r| ≤ 1 / 2 * D) :
    ∃ V, Good R V ∧ ∀ i r, 0 < r → V i r = Φ V i r := by
  let E := Fin 5 → BoundedContinuousFunction (Ioi (0 : ℝ)) ℝ
  let S := Metric.closedBall (0 : E) R
  have hS : ∀ v : S, ‖(v : E)‖ ≤ R := fun v => mem_closedBall_zero_iff.mp v.2
  haveI : CompleteSpace S := Metric.isClosed_ball.completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hR⟩⟩
  let T : S → S := fun v => ⟨toB (hg _ (ext0_good (hS v))), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [BoundedContinuousFunction.norm_le hR]
    intro x
    exact (hg _ (ext0_good (hS v))).2 i x x.2⟩
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    have hD : (0 : ℝ) ≤ ((1 / 2 : NNReal) : ℝ) * dist v v' := by positivity
    rw [Subtype.dist_eq (T v) (T v'), dist_pi_le_iff hD]
    intro i
    rw [BoundedContinuousFunction.dist_le hD]
    intro x
    have h := hL _ _ (ext0_good (hS v)) (ext0_good (hS v')) (dist v v') (fun j r hr => ?_) i x x.2
    · rw [Real.dist_eq]
      refine h.trans (le_of_eq ?_)
      norm_num
    · rw [ext0_pos _ j hr, ext0_pos _ j hr, ← Real.dist_eq, Subtype.dist_eq]
      exact ((BoundedContinuousFunction.dist_coe_le_dist _).trans (dist_le_pi_dist (v : E) (v' : E) j))
  have hf := hT.fixedPoint_isFixedPt
  set v := ContractingWith.fixedPoint T hT
  refine ⟨ext0 v, ext0_good (hS v), fun i r hr => ?_⟩
  have h1 : ((T v : S) : E) i ⟨r, hr⟩ = (v : E) i ⟨r, hr⟩ := by rw [hf]
  rw [ext0_pos _ i hr, ← h1]
  rfl

/-! ### 重みの読みかえ -/

variable {r : ℝ}

theorem yy_eq (hr : 0 < r) : yy r = xx r * zz r := by rw [yy, xx, zz, sqrt_mul hr.le]

theorem wz_nat (a b c : ℕ) : wz a (-(b : ℤ)) c r = xx r ^ a / zz r ^ b * ee r ^ c := by
  rw [wz, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv]

theorem w101 : wz 1 0 1 r = √r * ee r := by
  have h := wz_nat (r := r) 1 0 1
  simpa [xx] using h

theorem w370 (hr : 0 < r) : wz 3 (-7) 0 r = r ^ 2 / (yy r * (1 + r) ^ 3) := by
  have h := wz_nat (r := r) 3 7 0
  have hx := (xx_pos hr).ne'
  have hz := (zz_pos hr).ne'
  have e : r ^ 2 / (yy r * (1 + r) ^ 3) = (xx r ^ 2) ^ 2 / (xx r * zz r * (zz r ^ 2) ^ 3) := by
    rw [xx_sq hr, zz_sq hr, yy_eq hr]
  rw [e]
  refine h.trans ?_
  field_simp; ring

theorem w201 (hr : 0 < r) : wz 2 0 1 r = r * ee r := by
  have h := wz_nat (r := r) 2 0 1
  refine h.trans ?_
  rw [xx_sq hr]; simp

theorem w040 (hr : 0 < r) : wz 0 (-4) 0 r = 1 / (1 + r) ^ 2 := by
  have h := wz_nat (r := r) 0 4 0
  refine h.trans ?_
  rw [← zz_sq hr, ← pow_mul]; simp

theorem w301 (hr : 0 < r) : wz 3 0 1 r = r * √r * ee r := by
  have h := wz_nat (r := r) 3 0 1
  refine h.trans ?_
  have e : xx r ^ 3 = r * √r := by
    rw [pow_succ, xx_sq hr, xx]
  rw [e]; simp

theorem w130 (hr : 0 < r) : wz 1 (-3) 0 r = r / (yy r * (1 + r)) := by
  have h := wz_nat (r := r) 1 3 0
  have hx := (xx_pos hr).ne'
  have hz := (zz_pos hr).ne'
  have e : r / (yy r * (1 + r)) = xx r ^ 2 / (xx r * zz r * zz r ^ 2) := by
    rw [xx_sq hr, zz_sq hr, yy_eq hr]
  rw [e]
  refine h.trans ?_
  field_simp; ring

theorem w440 (hr : 0 < r) : wz 4 (-4) 0 r = r ^ 2 / (1 + r) ^ 2 := by
  simpa using wz_even hr 2 2 0

theorem w260 (hr : 0 < r) : wz 2 (-6) 0 r = r / (1 + r) ^ 3 := by
  simpa using wz_even hr 1 3 0

/-! ### 積分の式の線形性 -/

variable {M M' : ℝ} {s t s' t' f g f' g' : ℝ → ℝ}

theorem opA_sub (H : SrcA M s t) (H' : SrcA M' s' t') (hr : 0 < r) :
    opP s t r - opP s' t' r = opP (fun x => s x - s' x) (fun x => t x - t' x) r ∧
    opQ s t r - opQ s' t' r = opQ (fun x => s x - s' x) (fun x => t x - t' x) r := by
  have ha : aA (fun x => s x - s' x) (fun x => t x - t' x) r = aA s t r - aA s' t' r := by
    have h := integral_sub (H.tail hr).1 (H'.tail hr).1
    unfold aA
    rw [neg_sub_neg, ← neg_sub, ← h]
    congr 1; congr 1; funext x; ring
  have hb : bA (fun x => s x - s' x) (fun x => t x - t' x) r = bA s t r - bA s' t' r := by
    have h := intervalIntegral.integral_sub (H.head hr).1 (H'.head hr).1
    unfold bA
    rw [← h]
    congr 1; funext x; ring
  unfold opP opQ
  rw [ha, hb]
  constructor <;> ring

theorem opL_sub (H : SrcL M f g) (H' : SrcL M' f' g') (hr : 0 < r) :
    opW f g r - opW f' g' r = opW (fun x => f x - f' x) (fun x => g x - g' x) r ∧
    opK f g r - opK f' g' r = opK (fun x => f x - f' x) (fun x => g x - g' x) r := by
  have ha : aL (fun x => f x - f' x) (fun x => g x - g' x) r = aL f g r - aL f' g' r := by
    have h := integral_sub (H.tail hr).1 (H'.tail hr).1
    unfold aL
    rw [neg_sub_neg, ← neg_sub, ← h]
    congr 1; congr 1; funext x; ring
  have hb : bL (fun x => f x - f' x) (fun x => g x - g' x) r = bL f g r - bL f' g' r := by
    have h := intervalIntegral.integral_sub (H.head hr).1 (H'.head hr).1
    unfold bL
    rw [← h]
    congr 1; funext x; ring
  unfold opW opK
  rw [ha, hb]
  constructor <;> ring

/-! ### 写像 -/

/-- V の r での値 -/
def at' (V : Fin 5 → ℝ → ℝ) (r : ℝ) : Fin 5 → ℝ := fun i => V i r

/-- 源 1 -/
noncomputable def S1 (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := src1 ε r (at' V r)
/-- 源 2 -/
noncomputable def S2 (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := src2 ε r (at' V r)
/-- P̂ -/
noncomputable def Ph (ε : ℝ) (V : Fin 5 → ℝ → ℝ) : ℝ → ℝ := opP (S1 ε V) (S2 ε V)
/-- Q̂ -/
noncomputable def Qh (ε : ℝ) (V : Fin 5 → ℝ → ℝ) : ℝ → ℝ := opQ (S1 ε V) (S2 ε V)
/-- f = P̂ − w̃k̃ -/
noncomputable def ff (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ :=
  Ph ε V r - tW ε r (at' V r) * tK ε r (at' V r)
/-- g = (2Q̂ − w̃²)/r² -/
noncomputable def gg (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Qh ε V r / r ^ 2 - tW ε r (at' V r) * tW ε r (at' V r) * (1 / r ^ 2)
/-- m̃ = ∫_0^r mass -/
noncomputable def mh (ε : ℝ) (V : Fin 5 → ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, mass ε x (at' V x)

/-- 写像 -/
noncomputable def phi (ε : ℝ) (V : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  ![fun r => ε * opW (ff ε V) (gg ε V) r / wz 3 0 1 r,
    fun r => ε * opK (ff ε V) (gg ε V) r / wz 1 (-3) 0 r,
    fun r => ε * Ph ε V r / wz 2 0 1 r,
    fun r => ε * (2 * Qh ε V r) / wz 4 (-4) 0 r,
    fun r => mh ε V r / wz 4 (-4) 0 r]

/-- 評価の定数(R だけによる)をまとめたもの -/
structure Con (R C : ℝ) : Prop where
  C0 : 0 ≤ C
  s1 : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) →
    (∀ i, |v i - v' i| ≤ D) → |src1 ε r v| ≤ C * (√r * ee r) ∧
      |src1 ε r v - src1 ε r v'| ≤ C * D * (√r * ee r)
  s2 : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) →
    (∀ i, |v i - v' i| ≤ D) → |src2 ε r v| ≤ C * (r ^ 2 / (yy r * (1 + r) ^ 3)) ∧
      |src2 ε r v - src2 ε r v'| ≤ C * D * (r ^ 2 / (yy r * (1 + r) ^ 3))
  wk : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) →
    (∀ i, |v i - v' i| ≤ D) → |tW ε r v * tK ε r v| ≤ C * (r * ee r) ∧
      |tW ε r v * tK ε r v - tW ε r v' * tK ε r v'| ≤ C * D * (r * ee r)
  ww : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) →
    (∀ i, |v i - v' i| ≤ D) → |tW ε r v * tW ε r v * (1 / r ^ 2)| ≤ C * (1 / (1 + r) ^ 2) ∧
      |tW ε r v * tW ε r v * (1 / r ^ 2) - tW ε r v' * tW ε r v' * (1 / r ^ 2)| ≤ C * D * (1 / (1 + r) ^ 2)
  ms : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) →
    (∀ i, |v i - v' i| ≤ D) → |mass ε r v| ≤ C * (r / (1 + r) ^ 3) ∧
      |mass ε r v - mass ε r v'| ≤ C * ε * D * (r / (1 + r) ^ 3)

theorem cl_wk (R : ℝ) : Cl R 0 2 0 1 (fun ε r v => tW ε r v * tK ε r v) :=
  (cl_tW.mul cl_tK).mono (by omega) (by omega) (by omega)

theorem cl_ww (R : ℝ) : Cl R 0 0 (-4) 0 (fun ε r v => tW ε r v * tW ε r v * (1 / r ^ 2)) :=
  ((cl_tW.mul cl_tW).mul (Cl.rinv 2)).mono (by omega) (by omega) (by omega)

/-- 定数は存在する -/
theorem exists_con (R : ℝ) : ∃ C, Con R C := by
  obtain ⟨C1, h1, H1⟩ := (cl_src1 (R := R)).bd
  obtain ⟨C2, h2, H2⟩ := (cl_src2 (R := R)).bd
  obtain ⟨C3, h3, H3⟩ := (cl_wk R).bd
  obtain ⟨C4, h4, H4⟩ := (cl_ww R).bd
  obtain ⟨C5, h5, H5⟩ := (cl_mass (R := R)).bd
  have key : ∀ {c ω x D : ℝ}, 0 ≤ c → c ≤ C1 + C2 + C3 + C4 + C5 → 0 ≤ ω → 0 ≤ D →
      x ≤ c * (ω * D) → x ≤ (C1 + C2 + C3 + C4 + C5) * D * ω := by
    intro c ω x D hc hcc hω hD hx
    calc x ≤ c * (ω * D) := hx
      _ ≤ (C1 + C2 + C3 + C4 + C5) * (ω * D) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = _ := by ring
  refine ⟨C1 + C2 + C3 + C4 + C5, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε r v v' D hε hr hv hv' hD
    obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
    have hw := (wz_pos hr 1 0 1).le
    rw [pow_zero, one_mul] at a2
    rw [w101] at a1 a2 hw
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
      key h1 (by linarith) hw (D_nonneg hD) a2⟩
  · intro ε r v v' D hε hr hv hv' hD
    obtain ⟨a1, a2⟩ := H2 ε r v v' D hε hr hv hv' hD
    have hw := (wz_pos hr 3 (-7) 0).le
    rw [pow_zero, one_mul] at a2
    rw [w370 hr] at a1 a2 hw
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
      key h2 (by linarith) hw (D_nonneg hD) a2⟩
  · intro ε r v v' D hε hr hv hv' hD
    obtain ⟨a1, a2⟩ := H3 ε r v v' D hε hr hv hv' hD
    have hw := (wz_pos hr 2 0 1).le
    rw [pow_zero, one_mul] at a2
    rw [w201 hr] at a1 a2 hw
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
      key h3 (by linarith) hw (D_nonneg hD) a2⟩
  · intro ε r v v' D hε hr hv hv' hD
    obtain ⟨a1, a2⟩ := H4 ε r v v' D hε hr hv hv' hD
    have hw := (wz_pos hr 0 (-4) 0).le
    rw [pow_zero, one_mul] at a2
    rw [w040 hr] at a1 a2 hw
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
      key h4 (by linarith) hw (D_nonneg hD) a2⟩
  · intro ε r v v' D hε hr hv hv' hD
    obtain ⟨a1, a2⟩ := H5 ε r v v' D hε hr hv hv' hD
    have hw := (wz_pos hr 2 (-6) 0).le
    have hD0 := D_nonneg hD
    have hε0 := hε.pos
    rw [pow_one] at a2
    rw [w260 hr] at a1 a2 hw
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (by linarith) hw), a2.trans ?_⟩
    calc C5 * (ε * (r / (1 + r) ^ 3) * D)
        ≤ (C1 + C2 + C3 + C4 + C5) * (ε * (r / (1 + r) ^ 3) * D) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

/-! ### 写像の評価 -/

section est
variable {R C ε D : ℝ} {V V' : Fin 5 → ℝ → ℝ}

theorem at_bd (hV : Good R V) (hr : 0 < r) (i : Fin 5) : |at' V r i| ≤ R := hV.2 i r hr

theorem srcA (H : Con R C) (hε : Adm R ε) (hV : Good R V) : SrcA C (S1 ε V) (S2 ε V) where
  M0 := H.C0
  cs := cl_src1.cont ε V hε hV.1 hV.2
  ct := cl_src2.cont ε V hε hV.1 hV.2
  bs := fun r hr => (H.s1 ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1
  bt := fun r hr => (H.s2 ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1

theorem srcA_sub (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hV' : Good R V') (hD0 : 0 ≤ D)
    (hD : ∀ i r, 0 < r → |V i r - V' i r| ≤ D) :
    SrcA (C * D) (fun x => S1 ε V x - S1 ε V' x) (fun x => S2 ε V x - S2 ε V' x) where
  M0 := mul_nonneg H.C0 hD0
  cs := (srcA H hε hV).cs.sub (srcA H hε hV').cs
  ct := (srcA H hε hV).ct.sub (srcA H hε hV').ct
  bs := fun r hr => (H.s1 ε r _ _ D hε hr (at_bd hV hr) (at_bd hV' hr) (fun i => hD i r hr)).2
  bt := fun r hr => (H.s2 ε r _ _ D hε hr (at_bd hV hr) (at_bd hV' hr) (fun i => hD i r hr)).2

theorem Ph_cont (H : Con R C) (hε : Adm R ε) (hV : Good R V) : ContinuousOn (Ph ε V) (Ioi 0) :=
  fun _ hx => (solA (srcA H hε hV) hx).1.continuousAt.continuousWithinAt

theorem Qh_cont (H : Con R C) (hε : Adm R ε) (hV : Good R V) : ContinuousOn (Qh ε V) (Ioi 0) :=
  fun _ hx => (solA (srcA H hε hV) hx).2.continuousAt.continuousWithinAt

theorem ff_cont (H : Con R C) (hε : Adm R ε) (hV : Good R V) : ContinuousOn (ff ε V) (Ioi 0) :=
  (Ph_cont H hε hV).sub ((cl_wk R).cont ε V hε hV.1 hV.2)

theorem gg_cont (H : Con R C) (hε : Adm R ε) (hV : Good R V) : ContinuousOn (gg ε V) (Ioi 0) :=
  ((continuousOn_const.mul (Qh_cont H hε hV)).div (continuousOn_id.pow 2)
    fun _ hx => pow_ne_zero 2 (ne_of_gt hx)).sub ((cl_ww R).cont ε V hε hV.1 hV.2)

/-- 2Q/r² の評価 -/
theorem two_Q {M q : ℝ} (hr : 0 < r) (h : |q| ≤ 600000 * M * (r ^ 2 / (1 + r) ^ 2)) :
    |2 * q / r ^ 2| ≤ 1200000 * M * (1 / (1 + r) ^ 2) := by
  rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hr 2), div_le_iff₀ (pow_pos hr 2)]
  calc 2 * |q| ≤ 2 * (600000 * M * (r ^ 2 / (1 + r) ^ 2)) := by linarith
    _ = _ := by ring

theorem srcL_of {M : ℝ} (hM : 0 ≤ M) {f g P Q a b : ℝ → ℝ} (cf : ContinuousOn f (Ioi 0))
    (cg : ContinuousOn g (Ioi 0)) (ef : ∀ r, f r = P r - a r) (eg : ∀ r, g r = 2 * Q r / r ^ 2 - b r)
    (hP : ∀ r, 0 < r → |P r| ≤ 600000 * M * (r * ee r))
    (hQ : ∀ r, 0 < r → |Q r| ≤ 600000 * M * (r ^ 2 / (1 + r) ^ 2))
    (ha : ∀ r, 0 < r → |a r| ≤ M * (r * ee r))
    (hb : ∀ r, 0 < r → |b r| ≤ M * (1 / (1 + r) ^ 2)) : SrcL (2000000 * M) f g where
  M0 := by positivity
  cf := cf
  cg := cg
  bf := fun r hr => by
    have h0 : 0 ≤ M * (r * ee r) := mul_nonneg hM (mul_pos hr (ee_pos r)).le
    rw [ef]
    refine (abs_sub _ _).trans ?_
    linarith [hP r hr, ha r hr]
  bg := fun r hr => by
    have h0 : 0 ≤ M * (1 / (1 + r) ^ 2) := by positivity
    rw [eg]
    refine (abs_sub _ _).trans ?_
    linarith [two_Q hr (hQ r hr), hb r hr]

theorem srcL (H : Con R C) (hε : Adm R ε) (hV : Good R V) : SrcL (2000000 * C) (ff ε V) (gg ε V) :=
  srcL_of (P := Ph ε V) (Q := Qh ε V) (a := fun r => tW ε r (at' V r) * tK ε r (at' V r))
    (b := fun r => tW ε r (at' V r) * tW ε r (at' V r) * (1 / r ^ 2)) H.C0
    (ff_cont H hε hV) (gg_cont H hε hV) (fun _ => rfl) (fun _ => rfl)
    (fun _ hr => bdP (srcA H hε hV) hr) (fun _ hr => bdQ (srcA H hε hV) hr)
    (fun r hr => (H.wk ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1)
    (fun r hr => (H.ww ε r _ _ 0 hε hr (at_bd hV hr) (at_bd hV hr) (by simp)).1)

theorem Ph_lip (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hV' : Good R V') (hD0 : 0 ≤ D)
    (hD : ∀ i r, 0 < r → |V i r - V' i r| ≤ D) (hr : 0 < r) :
    |Ph ε V r - Ph ε V' r| ≤ 600000 * (C * D) * (r * ee r) ∧
    |Qh ε V r - Qh ε V' r| ≤ 600000 * (C * D) * (r ^ 2 / (1 + r) ^ 2) := by
  have h := opA_sub (srcA H hε hV) (srcA H hε hV') hr
  have h2 := srcA_sub H hε hV hV' hD0 hD
  unfold Ph Qh
  rw [h.1, h.2]
  exact ⟨bdP h2 hr, bdQ h2 hr⟩

theorem srcL_sub (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hV' : Good R V') (hD0 : 0 ≤ D)
    (hD : ∀ i r, 0 < r → |V i r - V' i r| ≤ D) :
    SrcL (2000000 * (C * D)) (fun x => ff ε V x - ff ε V' x) (fun x => gg ε V x - gg ε V' x) :=
  srcL_of (P := fun r => Ph ε V r - Ph ε V' r) (Q := fun r => Qh ε V r - Qh ε V' r)
    (a := fun r => tW ε r (at' V r) * tK ε r (at' V r) - tW ε r (at' V' r) * tK ε r (at' V' r))
    (b := fun r => tW ε r (at' V r) * tW ε r (at' V r) * (1 / r ^ 2)
      - tW ε r (at' V' r) * tW ε r (at' V' r) * (1 / r ^ 2)) (mul_nonneg H.C0 hD0)
    ((ff_cont H hε hV).sub (ff_cont H hε hV')) ((gg_cont H hε hV).sub (gg_cont H hε hV'))
    (fun _ => by unfold ff; ring) (fun _ => by unfold gg; ring)
    (fun _ hr => (Ph_lip H hε hV hV' hD0 hD hr).1) (fun _ hr => (Ph_lip H hε hV hV' hD0 hD hr).2)
    (fun r hr => (H.wk ε r _ _ D hε hr (at_bd hV hr) (at_bd hV' hr) (fun i => hD i r hr)).2)
    (fun r hr => (H.ww ε r _ _ D hε hr (at_bd hV hr) (at_bd hV' hr) (fun i => hD i r hr)).2)

/-- r²/ρ² の微分 -/
theorem sq_deriv (hr : 0 ≤ r) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x) ^ 2) (2 * r / (1 + r) ^ 3) r := by
  have h0 : (1 + r) ≠ 0 := by linarith
  have h := (hasDerivAt_pow 2 r).div (((hasDerivAt_id' r).const_add 1).pow 2) (pow_ne_zero 2 h0)
  convert h using 1
  push_cast; field_simp; ring

/-- φ が r > 0 で連続で |φ| ≤ c r/ρ³ なら、[0, r] で可積分で |∫_0^r φ| ≤ c r²/ρ² -/
theorem mass_int {φ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hφ : ContinuousOn φ (Ioi 0))
    (hb : ∀ x, 0 < x → |φ x| ≤ c * (x / (1 + x) ^ 3)) (hr : 0 < r) :
    IntervalIntegrable φ volume 0 r ∧ |∫ x in (0 : ℝ)..r, φ x| ≤ c * (r ^ 2 / (1 + r) ^ 2) :=
  head_int (ψ := fun x => c * (2 * x / (1 + x) ^ 3)) (Ψ := fun x => c * (x ^ 2 / (1 + x) ^ 2)) hφ
    (fun x hx => ((sq_deriv hx).const_mul c).continuousAt.continuousWithinAt)
    (fun x hx => (sq_deriv hx.le).const_mul c)
    (fun x hx => (hb x hx).trans (mul_le_mul_of_nonneg_left (by gcongr; linarith) hc)) (by simp) hr

theorem ms_cont (hε : Adm R ε) (hV : Good R V) : ContinuousOn (fun x => mass ε x (at' V x)) (Ioi 0) :=
  cl_mass.cont ε V hε hV.1 hV.2

theorem mh_int (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hr : 0 < r) :
    IntervalIntegrable (fun x => mass ε x (at' V x)) volume 0 r ∧
      |mh ε V r| ≤ C * (r ^ 2 / (1 + r) ^ 2) :=
  mass_int H.C0 (ms_cont hε hV)
    (fun x hx => (H.ms ε x _ _ 0 hε hx (at_bd hV hx) (at_bd hV hx) (by simp)).1) hr

theorem mh_deriv (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hr : 0 < r) :
    HasDerivAt (mh ε V) (mass ε r (at' V r)) r :=
  head_deriv (ms_cont hε hV) (fun _ hx => (mh_int H hε hV hx).1) hr

theorem mh_lip (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hV' : Good R V') (hD0 : 0 ≤ D)
    (hD : ∀ i r, 0 < r → |V i r - V' i r| ≤ D) (hr : 0 < r) :
    |mh ε V r - mh ε V' r| ≤ C * ε * D * (r ^ 2 / (1 + r) ^ 2) := by
  have h := intervalIntegral.integral_sub (mh_int H hε hV hr).1 (mh_int H hε hV' hr).1
  unfold mh
  rw [← h]
  have hc := H.C0
  have h0 := hε.pos
  exact (mass_int (by positivity) ((ms_cont hε hV).sub (ms_cont hε hV'))
    (fun x hx => (H.ms ε x _ _ D hε hx (at_bd hV hx) (at_bd hV' hx) (fun i => hD i x hx)).2) hr).2

theorem div_bd {x c w : ℝ} (hw : 0 < w) (h : |x| ≤ c * w) : |x / w| ≤ c := by
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact h

theorem eps_bd {x c w : ℝ} (hε : 0 < ε) (h : |x| ≤ c * w) : |ε * x| ≤ ε * c * w := by
  rw [abs_mul, abs_of_pos hε, mul_assoc]; exact mul_le_mul_of_nonneg_left h hε.le

theorem phi_cont (H : Con R C) (hε : Adm R ε) (hV : Good R V) (i : Fin 5) :
    ContinuousOn (phi ε V i) (Ioi 0) := by
  have hw : ∀ (a b : ℤ) (c : ℕ), ContinuousOn (wz a b c) (Ioi 0) := fun a b c =>
    (Cl.wt (R := R) (n := 0) a b c).cont ε V hε hV.1 hV.2
  have hn : ∀ (a b : ℤ) (c : ℕ), ∀ x ∈ Ioi (0 : ℝ), wz a b c x ≠ 0 := fun a b c x hx =>
    (wz_pos hx a b c).ne'
  have cW : ContinuousOn (opW (ff ε V) (gg ε V)) (Ioi 0) := fun _ hx =>
    (solL (srcL H hε hV) hx).1.continuousAt.continuousWithinAt
  have cK : ContinuousOn (opK (ff ε V) (gg ε V)) (Ioi 0) := fun _ hx =>
    (solL (srcL H hε hV) hx).2.continuousAt.continuousWithinAt
  have cM : ContinuousOn (mh ε V) (Ioi 0) := fun _ hx =>
    (mh_deriv H hε hV hx).continuousAt.continuousWithinAt
  fin_cases i
  · exact (continuousOn_const.mul cW).div (hw 3 0 1) (hn 3 0 1)
  · exact (continuousOn_const.mul cK).div (hw 1 (-3) 0) (hn 1 (-3) 0)
  · exact (continuousOn_const.mul (Ph_cont H hε hV)).div (hw 2 0 1) (hn 2 0 1)
  · exact (continuousOn_const.mul (continuousOn_const.mul (Qh_cont H hε hV))).div (hw 4 (-4) 0) (hn 4 (-4) 0)
  · exact cM.div (hw 4 (-4) 0) (hn 4 (-4) 0)

/-- 差の評価:写像の Lipschitz 定数は 8×10⁸ C ε -/
theorem phi_lip (H : Con R C) (hε : Adm R ε) (hV : Good R V) (hV' : Good R V') (hD0 : 0 ≤ D)
    (hD : ∀ i r, 0 < r → |V i r - V' i r| ≤ D) (i : Fin 5) (hr : 0 < r) :
    |phi ε V i r - phi ε V' i r| ≤ 800000000 * C * ε * D := by
  have h0 := hε.pos
  have hc := H.C0
  have hCD : 0 ≤ C * ε * D := by positivity
  have hL := srcL_sub H hε hV hV' hD0 hD
  have hs := opL_sub (srcL H hε hV) (srcL H hε hV') hr
  have hP := Ph_lip H hε hV hV' hD0 hD hr
  fin_cases i
  · show |ε * opW (ff ε V) (gg ε V) r / wz 3 0 1 r - ε * opW (ff ε V') (gg ε V') r / wz 3 0 1 r| ≤ _
    rw [← sub_div, ← mul_sub, hs.1]
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 400 * (2000000 * (C * D))) h0 ?_)).trans (le_of_eq ?_)
    · rw [w301 hr]; exact bdW hL hr
    · ring
  · show |ε * opK (ff ε V) (gg ε V) r / wz 1 (-3) 0 r - ε * opK (ff ε V') (gg ε V') r / wz 1 (-3) 0 r| ≤ _
    rw [← sub_div, ← mul_sub, hs.2]
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 400 * (2000000 * (C * D))) h0 ?_)).trans (le_of_eq ?_)
    · rw [w130 hr]; exact bdK hL hr
    · ring
  · show |ε * Ph ε V r / wz 2 0 1 r - ε * Ph ε V' r / wz 2 0 1 r| ≤ _
    rw [← sub_div, ← mul_sub]
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 600000 * (C * D)) h0 ?_)).trans ?_
    · rw [w201 hr]; exact hP.1
    · linarith
  · show |ε * (2 * Qh ε V r) / wz 4 (-4) 0 r - ε * (2 * Qh ε V' r) / wz 4 (-4) 0 r| ≤ _
    rw [← sub_div, ← mul_sub, ← mul_sub]
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 1200000 * (C * D)) h0 ?_)).trans ?_
    · rw [w440 hr, abs_mul, abs_two]
      linarith [hP.2]
    · linarith
  · show |mh ε V r / wz 4 (-4) 0 r - mh ε V' r / wz 4 (-4) 0 r| ≤ _
    rw [← sub_div]
    refine (div_bd (c := C * ε * D) (wz_pos hr _ _ _) ?_).trans ?_
    · rw [w440 hr]; exact mh_lip H hε hV hV' hD0 hD hr
    · linarith

/-- はじめの 4 成分は O(ε) -/
theorem phi_small (H : Con R C) (hε : Adm R ε) (hV : Good R V) (i : Fin 5) (hi : i ≠ 4) (hr : 0 < r) :
    |phi ε V i r| ≤ 800000000 * C * ε := by
  have h0 := hε.pos
  have hc := H.C0
  have hCD : 0 ≤ C * ε := by positivity
  have hL := srcL H hε hV
  have hA := srcA H hε hV
  fin_cases i
  · show |ε * opW (ff ε V) (gg ε V) r / wz 3 0 1 r| ≤ _
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 400 * (2000000 * C)) h0 ?_)).trans (le_of_eq (by ring))
    rw [w301 hr]; exact bdW hL hr
  · show |ε * opK (ff ε V) (gg ε V) r / wz 1 (-3) 0 r| ≤ _
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 400 * (2000000 * C)) h0 ?_)).trans (le_of_eq (by ring))
    rw [w130 hr]; exact bdK hL hr
  · show |ε * Ph ε V r / wz 2 0 1 r| ≤ _
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 600000 * C) h0 ?_)).trans (by linarith)
    rw [w201 hr]; exact bdP hA hr
  · show |ε * (2 * Qh ε V r) / wz 4 (-4) 0 r| ≤ _
    refine (div_bd (wz_pos hr _ _ _) (eps_bd (c := 1200000 * C) h0 ?_)).trans (by linarith)
    rw [w440 hr, abs_mul, abs_two]
    have h := bdQ hA hr
    unfold Qh
    linarith
  · exact absurd rfl hi

theorem good_zero (hR : 0 ≤ R) : Good R (fun _ _ => 0) :=
  ⟨fun _ => continuousOn_const, fun _ _ _ => by simpa using hR⟩

end est

/-- 小さい結合での不動点の存在 -/
theorem exists_fix : ∃ R ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
    Adm R ε ∧ ∃ V, Good R V ∧ ∀ i r, 0 < r → V i r = phi ε V i r := by
  obtain ⟨C0, H0⟩ := exists_con 0
  obtain ⟨C, H⟩ := exists_con (C0 + 1)
  have hC0 := H0.C0
  have hC := H.C0
  set K := 800000000 * C with hK
  have hK0 : 0 ≤ K := by positivity
  set L := 1 + 2 * K + K * (C0 + 1) + (C0 + 1) with hL
  have hKR : 0 ≤ K * (C0 + 1) := by positivity
  have hL0 : 0 < L := by positivity
  refine ⟨C0 + 1, 1 / L, by positivity, fun ε h0 h1 => ?_⟩
  have h2 : ε * L < 1 := (lt_div_iff₀ hL0).mp h1
  have e1 : ε * L = ε + 2 * (K * ε) + K * ε * (C0 + 1) + ε * (C0 + 1) := by rw [hL]; ring
  have p1 : 0 ≤ K * ε := by positivity
  have p2 : 0 ≤ K * ε * (C0 + 1) := by positivity
  have p3 : 0 ≤ ε * (C0 + 1) := by positivity
  have hε : Adm (C0 + 1) ε := ⟨h0, by linarith, by linarith⟩
  have hε' : Adm 0 ε := ⟨h0, by linarith, by simp⟩
  refine ⟨hε, fix_abs (by linarith) (phi ε) (fun V hV => ⟨phi_cont H hε hV, fun i r hr => ?_⟩)
    (fun V V' hV hV' D hD i r hr => ?_)⟩
  · by_cases hi : i = 4
    · subst hi
      have hz : Good (C0 + 1) (fun _ _ => (0 : ℝ)) := good_zero (by linarith)
      have a1 : |phi ε (fun _ _ => 0) 4 r| ≤ C0 := by
        show |mh ε (fun _ _ => 0) r / wz 4 (-4) 0 r| ≤ _
        refine div_bd (wz_pos hr _ _ _) ?_
        rw [w440 hr]
        exact (mh_int H0 hε' (good_zero le_rfl) hr).2
      have a2 := phi_lip H hε hV hz (D := C0 + 1) (by linarith)
        (fun i r hr => by simpa using hV.2 i r hr) 4 hr
      have a3 : |phi ε V 4 r| ≤ |phi ε V 4 r - phi ε (fun _ _ => 0) 4 r| + |phi ε (fun _ _ => 0) 4 r| := by
        have h := abs_add (phi ε V 4 r - phi ε (fun _ _ => 0) 4 r) (phi ε (fun _ _ => 0) 4 r)
        rwa [sub_add_cancel] at h
      rw [← hK] at a2
      linarith
    · have a1 := phi_small H hε hV i hi hr
      rw [← hK] at a1
      linarith
  · have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i r hr)
    have a1 := phi_lip H hε hV hV' hD0 hD i hr
    rw [← hK] at a1
    refine a1.trans ?_
    have a2 : K * ε ≤ 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right a2 hD0

end CFT.PsMonopole
