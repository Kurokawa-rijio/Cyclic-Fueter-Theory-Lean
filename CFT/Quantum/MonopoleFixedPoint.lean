/-
  XI.7-B の重力の部分、4 段目:小さい結合での不動点の存在

  MonopoleSource の v₀ … v₄ を r > 0 の有界な連続関数 V₀ … V₄ とし、写像
    P̂ = opP(src1, src2)、Q̂ = opQ(src1, src2)、
    p̃ = ε P̂、q̃ = 2ε Q̂、w̃ = ε opW(f, g)、k̃ = ε opK(f, g)、m̃ = ∫_0^r mass
    f = P̂ − w̃k̃、g = (2Q̂ − w̃²)/r²(右辺の w̃、k̃ は元の V から作る)
  を考える(phi)。各成分は重みで割って V の成分に戻す。

  定理:
    * fix_abs:半径 R の球を自分に移し、差を半分にする写像は不動点をもつ(縮小写像の原理)
    * phi_lip:差は C ε |V − V'| 以下(C は R だけによる)
    * exists_fix:ε₀ > 0 があって、0 < ε < ε₀ なら不動点 V がある。V の大きさは ε によらない R 以下

  断り:不動点が重力入りの方程式の解であることは次の段。
-/
import CFT.Quantum.MonopoleSource
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded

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

end CFT.PsMonopole
