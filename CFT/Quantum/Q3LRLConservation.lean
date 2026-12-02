/-
Q3:水素原子 ― Fock の立体射影、第6段(古典 LRL ベクトルの保存の代数核)

命題帳 Q3 の残りだった「古典 LRL 保存との接続」を、時間微分を
含まない代数恒等式の形で Lean で形式化する。ケプラー問題(単位質量、
中心力ポテンシャル −k/r)で、位置 r、速度 v、角運動量 L = r × v、
LRL ベクトル A = v × L − k r̂ (r̂ = r/|r|) と置く。dA/dt の二つの
項は、加速度 a = −(k/|r|³) r のもとで

  a × L = k · d(r̂)/dt,  d(r̂)/dt = v/|r| − (r·v) r/|r|³

と打ち消し合う。これが古典 LRL 保存の代数核である。また大きさの
恒等式 |A|² = k² + 2E|L|² (E = |v|²/2 − k/|r|) も証明する。
円軌道では A = 0、離心率 e = 3/4 の例では |A| = 3/4 = e·k。

* BAC-CAB 恒等式 a × (r × v) = (a·v) r − (a·r) v と Lagrange 恒等式
  |r × v|² = |r|²|v|² − (r·v)² が核。
* 時間微分そのもの(HasDerivAt による dA/dt = 0 の定式化)は本段の
  範囲外。d(r̂)/dt の式は、ṙ = v と d(1/|r|)/dt = −(r·v)/|r|³ から
  の代数形 `unitVecDeriv` として置いた。
* 量子側との橋:第1段の量子 LRL A'(行列模型)の ħ → 0 での古典極限
  としての A への対応(Weyl 対称化)は未形式化。記録のみ。

sympy による照合(2026-11-24):BAC-CAB は成分で 0、a × L − k·r̂dot
は k·v·(r·r − s²)/s³ (s² = r·r で 0)、大きさの恒等式は
(|A|² − k² − 2E|L|²)·s² = k²(r·r − s²) (s² = r·r で 0)。
具体例:円軌道 r=(1,0,0), v=(0,1,0), k=1 で A=0、|A|²=0;
e=3/4 の例 r=(1,0,0), v=(0,1/2,0), k=1 で A=(−3/4,0,0)、
|A|²=9/16、k²+2E|L|²=1+2(−7/8)(1/4)=9/16。

残る部分(未形式化、正直に記録):(i) 多様体レベルの Laplace–Beltrami
  の定義と ambient 表示の同一視の Lean での証明。(ii) 時間微分を
  含む dA/dt = 0 そのものの定式化。(iii) 量子 LRL A' から古典 A への
  対称化極限。
-/
import CFT.Quantum.Q3RotationInvariance

namespace CFT.Q3

/-- 3 次元ベクトルの内積(成分表示). -/
def dot3 (v w : Fin 3 → ℝ) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

/-- 3 次元ベクトルの外積(成分表示). -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- ケプラー加速度 a = −(k/s³) r (s = |r|). -/
noncomputable def keplerAccel (k s : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(k / s ^ 3)) • r

/-- 単位ベクトル r̂ = r/s の時間微分の代数形(ṙ = v のとき).
    d(r̂)/dt = v/s − (r·v) r/s³. -/
noncomputable def unitVecDeriv (r v : Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  (1 / s) • v - (dot3 r v / s ^ 3) • r

/-- 古典 LRL ベクトル A = v × L − k r̂ (L = r × v, r̂ = r/s). -/
noncomputable def lrlVec (k s : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 v (cross3 r v) - (k / s) • r

/-- ケプラーエネルギー E = |v|²/2 − k/s. -/
noncomputable def keplerEnergy (k s : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  dot3 v v / 2 - k / s

theorem dot3_comm (v w : Fin 3 → ℝ) : dot3 v w = dot3 w v := by
  simp [dot3]; ring

theorem dot3_smul_left (a : ℝ) (u w : Fin 3 → ℝ) :
    dot3 (a • u) w = a * dot3 u w := by
  simp [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_smul_right (a : ℝ) (u w : Fin 3 → ℝ) :
    dot3 u (a • w) = a * dot3 u w := by
  simp [dot3, Pi.smul_apply, smul_eq_mul]; ring

theorem dot3_sub_left (u w x : Fin 3 → ℝ) :
    dot3 (u - w) x = dot3 u x - dot3 w x := by
  simp [dot3, Pi.sub_apply]; ring

theorem dot3_sub_right (u w x : Fin 3 → ℝ) :
    dot3 u (w - x) = dot3 u w - dot3 u x := by
  simp [dot3, Pi.sub_apply]; ring

/-- 差の内積の展開. -/
theorem dot3_sub_self (u w : Fin 3 → ℝ) :
    dot3 (u - w) (u - w) = dot3 u u - 2 * dot3 u w + dot3 w w := by
  rw [dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_comm w u]; ring

theorem cross3_self (r : Fin 3 → ℝ) : cross3 r r = 0 := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem cross3_dot_left (r v : Fin 3 → ℝ) : dot3 r (cross3 r v) = 0 := by
  simp [dot3, cross3]; ring

theorem cross3_dot_right (r v : Fin 3 → ℝ) : dot3 v (cross3 r v) = 0 := by
  simp [dot3, cross3]; ring

/-- BAC-CAB 恒等式. -/
theorem bac_cab (a r v : Fin 3 → ℝ) :
    cross3 a (cross3 r v) = (dot3 a v) • r - (dot3 a r) • v := by
  funext i
  fin_cases i <;>
    simp [cross3, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Lagrange 恒等式. -/
theorem lagrange (r v : Fin 3 → ℝ) :
    dot3 (cross3 r v) (cross3 r v) = dot3 r r * dot3 v v - (dot3 r v) ^ 2 := by
  simp [dot3, cross3]; ring

/-- v × L の BAC-CAB 形. -/
theorem cross3_v_cross (r v : Fin 3 → ℝ) :
    cross3 v (cross3 r v) = (dot3 v v) • r - (dot3 v r) • v := bac_cab v r v

/-- |v × L|² = |v|²|L|². -/
theorem cross3_v_cross_normSq (r v : Fin 3 → ℝ) :
    dot3 (cross3 v (cross3 r v)) (cross3 v (cross3 r v))
      = dot3 v v * dot3 (cross3 r v) (cross3 r v) := by
  rw [cross3_v_cross]
  simp only [dot3_sub_left, dot3_sub_right, dot3_smul_left, dot3_smul_right,
    dot3_comm v r, lagrange]
  ring

/-- (v × L)·r = |L|². -/
theorem cross3_v_cross_dot_r (r v : Fin 3 → ℝ) :
    dot3 (cross3 v (cross3 r v)) r = dot3 (cross3 r v) (cross3 r v) := by
  rw [cross3_v_cross]
  simp only [dot3_sub_left, dot3_smul_left, dot3_comm v r, lagrange]
  ring

/-- dA/dt の二項の打ち消し:ケプラー加速度のもとで a × L = k·d(r̂)/dt. -/
theorem lrl_deriv_cancel (r v : Fin 3 → ℝ) (k s : ℝ) (hs0 : s ≠ 0)
    (hs : s ^ 2 = dot3 r r) :
    cross3 (keplerAccel k s r) (cross3 r v) = k • unitVecDeriv r v s := by
  have h1 : dot3 (keplerAccel k s r) v = -(k / s ^ 3) * dot3 r v := by
    simp only [keplerAccel, dot3_smul_left]
  have h2 : dot3 (keplerAccel k s r) r = -(k / s) := by
    simp only [keplerAccel, dot3_smul_left, ← hs]
    field_simp
    ring
  rw [bac_cab, h1, h2]
  funext i
  simp [unitVecDeriv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- dA/dt = 0 の代数形. -/
theorem lrl_deriv_eq_zero (r v : Fin 3 → ℝ) (k s : ℝ) (hs0 : s ≠ 0)
    (hs : s ^ 2 = dot3 r r) :
    cross3 (keplerAccel k s r) (cross3 r v) - k • unitVecDeriv r v s = 0 := by
  rw [lrl_deriv_cancel r v k s hs0 hs, sub_self]

/-- LRL ベクトルの大きさ:|A|² = k² + 2E|L|². -/
theorem lrl_normSq (r v : Fin 3 → ℝ) (k s : ℝ) (hs0 : s ≠ 0)
    (hs : s ^ 2 = dot3 r r) :
    dot3 (lrlVec k s r v) (lrlVec k s r v)
      = k ^ 2 + 2 * keplerEnergy k s v * dot3 (cross3 r v) (cross3 r v) := by
  have hkk : dot3 ((k / s) • r) ((k / s) • r) = k ^ 2 := by
    rw [dot3_smul_left, dot3_smul_right, ← hs]
    field_simp
    ring
  have hdot : dot3 (cross3 v (cross3 r v)) ((k / s) • r)
      = (k / s) * dot3 (cross3 r v) (cross3 r v) := by
    rw [dot3_smul_right, cross3_v_cross_dot_r]
  calc dot3 (lrlVec k s r v) (lrlVec k s r v)
      = dot3 (cross3 v (cross3 r v)) (cross3 v (cross3 r v))
        - 2 * dot3 (cross3 v (cross3 r v)) ((k / s) • r)
        + dot3 ((k / s) • r) ((k / s) • r) := by
        simp only [lrlVec, dot3_sub_self]
    _ = dot3 v v * dot3 (cross3 r v) (cross3 r v)
        - 2 * ((k / s) * dot3 (cross3 r v) (cross3 r v)) + k ^ 2 := by
        rw [cross3_v_cross_normSq, hdot, hkk]
    _ = k ^ 2 + 2 * keplerEnergy k s v * dot3 (cross3 r v) (cross3 r v) := by
        simp only [keplerEnergy]; ring

/-- 円軌道では LRL ベクトルは 0(離心率 0). -/
theorem lrl_circular : lrlVec 1 1 ![1, 0, 0] ![0, 1, 0] = 0 := by
  funext i; fin_cases i <;> simp [lrlVec, cross3, dot3] <;> norm_num

/-- 離心率 e = 3/4 の例:A = (−3/4, 0, 0). -/
theorem lrl_eccentric :
    lrlVec 1 1 ![1, 0, 0] ![0, 1 / 2, 0] = ![-3 / 4, 0, 0] := by
  funext i; fin_cases i <;> simp [lrlVec, cross3, dot3] <;> norm_num

/-- e = 3/4 の例:|A|² = 9/16. -/
theorem lrl_eccentric_normSq :
    dot3 (lrlVec 1 1 ![1, 0, 0] ![0, 1 / 2, 0])
        (lrlVec 1 1 ![1, 0, 0] ![0, 1 / 2, 0]) = 9 / 16 := by
  rw [lrl_eccentric]; simp [dot3]; norm_num

/-- e = 3/4 の例での大きさの恒等式の数値確認:
    k² + 2E|L|² = 1 + 2·(−7/8)·(1/4) = 9/16. -/
theorem lrl_eccentric_mag_check :
    (1 : ℝ) ^ 2 + 2 * keplerEnergy 1 1 ![0, 1 / 2, 0]
        * dot3 (cross3 ![1, 0, 0] ![0, 1 / 2, 0])
          (cross3 ![1, 0, 0] ![0, 1 / 2, 0]) = 9 / 16 := by
  simp [keplerEnergy, cross3, dot3]; norm_num

end CFT.Q3
