/-
  鍵 C の準備（XV.24）：回転する首の形の計量
    ds² = S(θ)(−ρ²dt² + dρ²/ρ² + dθ²) + G(θ)(dφ + kρ dt)²
  の Christoffel 記号と Ricci テンソルを、一般の S(θ)、G(θ) で計算する（座標は (t, ρ, θ, φ)）。

  * `neckG`・`neckGi`：計量の場とその逆行列の場（`neckGi_inv`）。
  * `neck_ricF`：実際の偏微分から作った Ricci テンソルの 16 成分は表 `neckRic`。
    零でないのは tt, tφ, ρρ, θθ, φφ だけ。
  表の中の p、Si、Gi は 1/ρ、1/S、1/G の値、S1, S2, G1, G2 は θ の微分の値。
-/
import CFT.Quantum.NullSplitFieldJet
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace CFT.RotatingNeck

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.NullSplit

/-- tφ のブロックと対角成分だけの対称行列（定義） -/
def sblk (a b c d e : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![a, 0, 0, b], ![0, c, 0, 0], ![0, 0, d, 0], ![b, 0, 0, e]]

theorem sblk_00 (a b c d e : ℝ) : sblk a b c d e 0 0 = a := rfl
theorem sblk_01 (a b c d e : ℝ) : sblk a b c d e 0 1 = 0 := rfl
theorem sblk_02 (a b c d e : ℝ) : sblk a b c d e 0 2 = 0 := rfl
theorem sblk_03 (a b c d e : ℝ) : sblk a b c d e 0 3 = b := rfl
theorem sblk_10 (a b c d e : ℝ) : sblk a b c d e 1 0 = 0 := rfl
theorem sblk_11 (a b c d e : ℝ) : sblk a b c d e 1 1 = c := rfl
theorem sblk_12 (a b c d e : ℝ) : sblk a b c d e 1 2 = 0 := rfl
theorem sblk_13 (a b c d e : ℝ) : sblk a b c d e 1 3 = 0 := rfl
theorem sblk_20 (a b c d e : ℝ) : sblk a b c d e 2 0 = 0 := rfl
theorem sblk_21 (a b c d e : ℝ) : sblk a b c d e 2 1 = 0 := rfl
theorem sblk_22 (a b c d e : ℝ) : sblk a b c d e 2 2 = d := rfl
theorem sblk_23 (a b c d e : ℝ) : sblk a b c d e 2 3 = 0 := rfl
theorem sblk_30 (a b c d e : ℝ) : sblk a b c d e 3 0 = b := rfl
theorem sblk_31 (a b c d e : ℝ) : sblk a b c d e 3 1 = 0 := rfl
theorem sblk_32 (a b c d e : ℝ) : sblk a b c d e 3 2 = 0 := rfl
theorem sblk_33 (a b c d e : ℝ) : sblk a b c d e 3 3 = e := rfl

/-- 補題（軽）：`sblk` は対称 -/
theorem sblk_symm (a b c d e : ℝ) (i j : Fin 4) : sblk a b c d e i j = sblk a b c d e j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- 補題（軽）：成分が等しければ `sblk` も等しい -/
theorem sblk_congr {a b c d e a' b' c' d' e' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (he : e = e') (i j : Fin 4) :
    sblk a b c d e i j = sblk a' b' c' d' e' i j := by
  rw [ha, hb, hc, hd, he]

/-- 補題（軽）：`sblk` の場の偏微分は成分ごと -/
theorem pd_sblk (n : Fin 4) (a b c d e : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    pd n (fun y => sblk (a y) (b y) (c y) (d y) (e y) i j) x
      = sblk (pd n a x) (pd n b x) (pd n c x) (pd n d x) (pd n e x) i j := by
  have z : pd n (fun _ => (0 : ℝ)) x = 0 := pd_const n 0 x
  fin_cases i <;> fin_cases j
  exacts [rfl, z, z, rfl, z, rfl, z, z, z, z, rfl, z, rfl, z, z, rfl]

/-! ### 一点での値の計算 -/

/-- Christoffel 記号 Γ^a_bc の表（定義） -/
noncomputable def neckGam (r p S Si S1 G Gi G1 k : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, -G*Si*k^2*p/2 + p, S1*Si/2, 0], ![-G*Si*k^2*p/2 + p, 0, 0, -G*Si*k*p^2/2], ![S1*Si/2, 0, 0, 0], ![0, -G*Si*k*p^2/2, 0, 0]],
    ![![-G*Si*k^2*r^3 + r^3, 0, 0, -G*Si*k*r^2/2], ![0, -p, S1*Si/2, 0], ![0, S1*Si/2, 0, 0], ![-G*Si*k*r^2/2, 0, 0, 0]],
    ![![-G1*Si*k^2*r^2/2 + S1*Si*r^2/2, 0, 0, -G1*Si*k*r/2], ![0, -S1*Si*p^2/2, 0, 0], ![0, 0, S1*Si/2, 0], ![-G1*Si*k*r/2, 0, 0, -G1*Si/2]],
    ![![0, G*Si*k^3/2 - k/2, G1*Gi*k*r/2 - S1*Si*k*r/2, 0], ![G*Si*k^3/2 - k/2, 0, 0, G*Si*k^2*p/2], ![G1*Gi*k*r/2 - S1*Si*k*r/2, 0, 0, G1*Gi/2], ![0, G*Si*k^2*p/2, G1*Gi/2, 0]]]

theorem neckGam_000 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 0 0 = 0 := rfl
theorem neckGam_001 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 0 1 = -G*Si*k^2*p/2 + p := rfl
theorem neckGam_002 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 0 2 = S1*Si/2 := rfl
theorem neckGam_003 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 0 3 = 0 := rfl
theorem neckGam_010 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 1 0 = -G*Si*k^2*p/2 + p := rfl
theorem neckGam_011 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 1 1 = 0 := rfl
theorem neckGam_012 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 1 2 = 0 := rfl
theorem neckGam_013 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 1 3 = -G*Si*k*p^2/2 := rfl
theorem neckGam_020 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 2 0 = S1*Si/2 := rfl
theorem neckGam_021 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 2 1 = 0 := rfl
theorem neckGam_022 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 2 2 = 0 := rfl
theorem neckGam_023 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 2 3 = 0 := rfl
theorem neckGam_030 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 3 0 = 0 := rfl
theorem neckGam_031 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 3 1 = -G*Si*k*p^2/2 := rfl
theorem neckGam_032 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 3 2 = 0 := rfl
theorem neckGam_033 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 0 3 3 = 0 := rfl
theorem neckGam_100 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 0 0 = -G*Si*k^2*r^3 + r^3 := rfl
theorem neckGam_101 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 0 1 = 0 := rfl
theorem neckGam_102 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 0 2 = 0 := rfl
theorem neckGam_103 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 0 3 = -G*Si*k*r^2/2 := rfl
theorem neckGam_110 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 1 0 = 0 := rfl
theorem neckGam_111 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 1 1 = -p := rfl
theorem neckGam_112 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 1 2 = S1*Si/2 := rfl
theorem neckGam_113 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 1 3 = 0 := rfl
theorem neckGam_120 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 2 0 = 0 := rfl
theorem neckGam_121 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 2 1 = S1*Si/2 := rfl
theorem neckGam_122 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 2 2 = 0 := rfl
theorem neckGam_123 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 2 3 = 0 := rfl
theorem neckGam_130 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 3 0 = -G*Si*k*r^2/2 := rfl
theorem neckGam_131 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 3 1 = 0 := rfl
theorem neckGam_132 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 3 2 = 0 := rfl
theorem neckGam_133 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 1 3 3 = 0 := rfl
theorem neckGam_200 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 0 0 = -G1*Si*k^2*r^2/2 + S1*Si*r^2/2 := rfl
theorem neckGam_201 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 0 1 = 0 := rfl
theorem neckGam_202 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 0 2 = 0 := rfl
theorem neckGam_203 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 0 3 = -G1*Si*k*r/2 := rfl
theorem neckGam_210 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 1 0 = 0 := rfl
theorem neckGam_211 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 1 1 = -S1*Si*p^2/2 := rfl
theorem neckGam_212 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 1 2 = 0 := rfl
theorem neckGam_213 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 1 3 = 0 := rfl
theorem neckGam_220 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 2 0 = 0 := rfl
theorem neckGam_221 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 2 1 = 0 := rfl
theorem neckGam_222 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 2 2 = S1*Si/2 := rfl
theorem neckGam_223 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 2 3 = 0 := rfl
theorem neckGam_230 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 3 0 = -G1*Si*k*r/2 := rfl
theorem neckGam_231 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 3 1 = 0 := rfl
theorem neckGam_232 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 3 2 = 0 := rfl
theorem neckGam_233 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 2 3 3 = -G1*Si/2 := rfl
theorem neckGam_300 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 0 0 = 0 := rfl
theorem neckGam_301 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 0 1 = G*Si*k^3/2 - k/2 := rfl
theorem neckGam_302 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 0 2 = G1*Gi*k*r/2 - S1*Si*k*r/2 := rfl
theorem neckGam_303 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 0 3 = 0 := rfl
theorem neckGam_310 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 1 0 = G*Si*k^3/2 - k/2 := rfl
theorem neckGam_311 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 1 1 = 0 := rfl
theorem neckGam_312 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 1 2 = 0 := rfl
theorem neckGam_313 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 1 3 = G*Si*k^2*p/2 := rfl
theorem neckGam_320 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 2 0 = G1*Gi*k*r/2 - S1*Si*k*r/2 := rfl
theorem neckGam_321 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 2 1 = 0 := rfl
theorem neckGam_322 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 2 2 = 0 := rfl
theorem neckGam_323 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 2 3 = G1*Gi/2 := rfl
theorem neckGam_330 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 3 0 = 0 := rfl
theorem neckGam_331 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 3 1 = G*Si*k^2*p/2 := rfl
theorem neckGam_332 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 3 2 = G1*Gi/2 := rfl
theorem neckGam_333 (r p S Si S1 G Gi G1 k : ℝ) :
    neckGam r p S Si S1 G Gi G1 k 3 3 3 = 0 := rfl

/-- Ricci テンソルの表（定義） -/
noncomputable def neckRic (r p S Si S1 S2 G Gi G1 G2 k : ℝ) : Fin 4 → Fin 4 → ℝ :=
  sblk (-r^2*(2*G^2*Si^2*k^4 + 2*G*Si*k^2 - G1^2*Gi*Si*k^2 - G1*Gi*S1*Si + G1*S1*Si^2*k^2 + 2*G2*Si*k^2 + S1^2*Si^2 - 2*S2*Si - 4)/4)
    (-Si*k*r*(2*G^2*Si*k^2 - G1^2*Gi + G1*S1*Si + 2*G2)/4)
    (p^2*(2*G*Si*k^2 - G1*Gi*S1*Si + S1^2*Si^2 - 2*S2*Si - 4)/4)
    ((G1^2*Gi^2 + G1*Gi*S1*Si - 2*G2*Gi + 4*S1^2*Si^2 - 4*S2*Si)/4)
    (-Si*(2*G^2*Si*k^2 - G1^2*Gi + G1*S1*Si + 2*G2)/4)

/-- 計算（重）：jet の値から、Christoffel 記号は表 `neckGam`。一点での値の恒等式。
    仮定：r p = S Si = G Gi = 1 -/
theorem neck_chr2 (J : CFT.Classical.MetricJet 4) (r p S Si S1 S2 G Gi G1 G2 k : ℝ)
    (hr : r * p = 1) (hS : S * Si = 1) (hG : G * Gi = 1)
    (h1 : ∀ a b, J.ginv a b = sblk (-Si*p^2) (Si*k*p) (Si*r^2) (Si) (Gi - Si*k^2) a b)
    (hg0 : ∀ a b, J.dg 0 a b = 0) (hg3 : ∀ a b, J.dg 3 a b = 0)
    (hg1 : ∀ a b, J.dg 1 a b = sblk (2*r*(G*k^2 - S)) (G*k) (-2*S*p^3) (0) (0) a b)
    (hg2 : ∀ a b, J.dg 2 a b = sblk (G1*k^2*r^2 - S1*r^2) (G1*k*r) (S1*p^2) (S1) (G1) a b) :
    J.chr2 = neckGam r p S Si S1 G Gi G1 k := by
  have c000 : J.chr2 0 0 0 = neckGam r p S Si S1 G Gi G1 k 0 0 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_000, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c001 : J.chr2 0 0 1 = neckGam r p S Si S1 G Gi G1 k 0 0 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_001, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G*Si*k^2*p + S*Si*p) * hr + (p) * hS
  have c002 : J.chr2 0 0 2 = neckGam r p S Si S1 G Gi G1 k 0 0 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_002, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G1*Si*k^2*p*r/2 + S1*Si*p*r/2 + S1*Si/2) * hr
  have c003 : J.chr2 0 0 3 = neckGam r p S Si S1 G Gi G1 k 0 0 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_003, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c010 : J.chr2 0 1 0 = neckGam r p S Si S1 G Gi G1 k 0 1 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_010, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G*Si*k^2*p + S*Si*p) * hr + (p) * hS
  have c011 : J.chr2 0 1 1 = neckGam r p S Si S1 G Gi G1 k 0 1 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_011, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c012 : J.chr2 0 1 2 = neckGam r p S Si S1 G Gi G1 k 0 1 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_012, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c013 : J.chr2 0 1 3 = neckGam r p S Si S1 G Gi G1 k 0 1 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_013, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c020 : J.chr2 0 2 0 = neckGam r p S Si S1 G Gi G1 k 0 2 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_020, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G1*Si*k^2*p*r/2 + S1*Si*p*r/2 + S1*Si/2) * hr
  have c021 : J.chr2 0 2 1 = neckGam r p S Si S1 G Gi G1 k 0 2 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_021, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c022 : J.chr2 0 2 2 = neckGam r p S Si S1 G Gi G1 k 0 2 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_022, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c023 : J.chr2 0 2 3 = neckGam r p S Si S1 G Gi G1 k 0 2 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_023, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G1*Si*k*p/2) * hr
  have c030 : J.chr2 0 3 0 = neckGam r p S Si S1 G Gi G1 k 0 3 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_030, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c031 : J.chr2 0 3 1 = neckGam r p S Si S1 G Gi G1 k 0 3 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_031, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c032 : J.chr2 0 3 2 = neckGam r p S Si S1 G Gi G1 k 0 3 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_032, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-G1*Si*k*p/2) * hr
  have c033 : J.chr2 0 3 3 = neckGam r p S Si S1 G Gi G1 k 0 3 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_033, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c100 : J.chr2 1 0 0 = neckGam r p S Si S1 G Gi G1 k 1 0 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_100, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (r^3) * hS
  have c101 : J.chr2 1 0 1 = neckGam r p S Si S1 G Gi G1 k 1 0 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_101, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c102 : J.chr2 1 0 2 = neckGam r p S Si S1 G Gi G1 k 1 0 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_102, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c103 : J.chr2 1 0 3 = neckGam r p S Si S1 G Gi G1 k 1 0 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_103, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c110 : J.chr2 1 1 0 = neckGam r p S Si S1 G Gi G1 k 1 1 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_110, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c111 : J.chr2 1 1 1 = neckGam r p S Si S1 G Gi G1 k 1 1 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_111, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (-S*Si*p^2*r - S*Si*p) * hr + (-p) * hS
  have c112 : J.chr2 1 1 2 = neckGam r p S Si S1 G Gi G1 k 1 1 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_112, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (S1*Si*p*r/2 + S1*Si/2) * hr
  have c113 : J.chr2 1 1 3 = neckGam r p S Si S1 G Gi G1 k 1 1 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_113, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c120 : J.chr2 1 2 0 = neckGam r p S Si S1 G Gi G1 k 1 2 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_120, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c121 : J.chr2 1 2 1 = neckGam r p S Si S1 G Gi G1 k 1 2 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_121, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (S1*Si*p*r/2 + S1*Si/2) * hr
  have c122 : J.chr2 1 2 2 = neckGam r p S Si S1 G Gi G1 k 1 2 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_122, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c123 : J.chr2 1 2 3 = neckGam r p S Si S1 G Gi G1 k 1 2 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_123, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c130 : J.chr2 1 3 0 = neckGam r p S Si S1 G Gi G1 k 1 3 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_130, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c131 : J.chr2 1 3 1 = neckGam r p S Si S1 G Gi G1 k 1 3 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_131, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c132 : J.chr2 1 3 2 = neckGam r p S Si S1 G Gi G1 k 1 3 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_132, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c133 : J.chr2 1 3 3 = neckGam r p S Si S1 G Gi G1 k 1 3 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_133, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c200 : J.chr2 2 0 0 = neckGam r p S Si S1 G Gi G1 k 2 0 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_200, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c201 : J.chr2 2 0 1 = neckGam r p S Si S1 G Gi G1 k 2 0 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_201, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c202 : J.chr2 2 0 2 = neckGam r p S Si S1 G Gi G1 k 2 0 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_202, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c203 : J.chr2 2 0 3 = neckGam r p S Si S1 G Gi G1 k 2 0 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_203, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c210 : J.chr2 2 1 0 = neckGam r p S Si S1 G Gi G1 k 2 1 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_210, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c211 : J.chr2 2 1 1 = neckGam r p S Si S1 G Gi G1 k 2 1 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_211, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c212 : J.chr2 2 1 2 = neckGam r p S Si S1 G Gi G1 k 2 1 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_212, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c213 : J.chr2 2 1 3 = neckGam r p S Si S1 G Gi G1 k 2 1 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_213, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c220 : J.chr2 2 2 0 = neckGam r p S Si S1 G Gi G1 k 2 2 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_220, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c221 : J.chr2 2 2 1 = neckGam r p S Si S1 G Gi G1 k 2 2 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_221, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c222 : J.chr2 2 2 2 = neckGam r p S Si S1 G Gi G1 k 2 2 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_222, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c223 : J.chr2 2 2 3 = neckGam r p S Si S1 G Gi G1 k 2 2 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_223, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c230 : J.chr2 2 3 0 = neckGam r p S Si S1 G Gi G1 k 2 3 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_230, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c231 : J.chr2 2 3 1 = neckGam r p S Si S1 G Gi G1 k 2 3 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_231, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c232 : J.chr2 2 3 2 = neckGam r p S Si S1 G Gi G1 k 2 3 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_232, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c233 : J.chr2 2 3 3 = neckGam r p S Si S1 G Gi G1 k 2 3 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_233, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c300 : J.chr2 3 0 0 = neckGam r p S Si S1 G Gi G1 k 3 0 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_300, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c301 : J.chr2 3 0 1 = neckGam r p S Si S1 G Gi G1 k 3 0 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_301, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G*Si*k^3 - S*Si*k) * hr + (-k) * hS + (k/2) * hG
  have c302 : J.chr2 3 0 2 = neckGam r p S Si S1 G Gi G1 k 3 0 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_302, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G1*Si*k^3*r/2 - S1*Si*k*r/2) * hr
  have c303 : J.chr2 3 0 3 = neckGam r p S Si S1 G Gi G1 k 3 0 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_303, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c310 : J.chr2 3 1 0 = neckGam r p S Si S1 G Gi G1 k 3 1 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_310, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G*Si*k^3 - S*Si*k) * hr + (-k) * hS + (k/2) * hG
  have c311 : J.chr2 3 1 1 = neckGam r p S Si S1 G Gi G1 k 3 1 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_311, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c312 : J.chr2 3 1 2 = neckGam r p S Si S1 G Gi G1 k 3 1 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_312, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c313 : J.chr2 3 1 3 = neckGam r p S Si S1 G Gi G1 k 3 1 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_313, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c320 : J.chr2 3 2 0 = neckGam r p S Si S1 G Gi G1 k 3 2 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_320, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G1*Si*k^3*r/2 - S1*Si*k*r/2) * hr
  have c321 : J.chr2 3 2 1 = neckGam r p S Si S1 G Gi G1 k 3 2 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_321, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c322 : J.chr2 3 2 2 = neckGam r p S Si S1 G Gi G1 k 3 2 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_322, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c323 : J.chr2 3 2 3 = neckGam r p S Si S1 G Gi G1 k 3 2 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_323, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G1*Si*k^2/2) * hr
  have c330 : J.chr2 3 3 0 = neckGam r p S Si S1 G Gi G1 k 3 3 0 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_330, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c331 : J.chr2 3 3 1 = neckGam r p S Si S1 G Gi G1 k 3 3 1 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_331, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  have c332 : J.chr2 3 3 2 = neckGam r p S Si S1 G Gi G1 k 3 3 2 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_332, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (G1*Si*k^2/2) * hr
  have c333 : J.chr2 3 3 3 = neckGam r p S Si S1 G Gi G1 k 3 3 3 := by
    simp only [CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1, h1, hg0, hg1, hg2, hg3,
      Fin.sum_univ_four, neckGam_333, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33]
    linear_combination (0 : ℝ)
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c
  exacts [c000, c001, c002, c003, c010, c011, c012, c013, c020, c021, c022, c023, c030, c031, c032, c033, c100, c101, c102, c103, c110, c111, c112, c113, c120, c121, c122, c123, c130, c131, c132, c133, c200, c201, c202, c203, c210, c211, c212, c213, c220, c221, c222, c223, c230, c231, c232, c233, c300, c301, c302, c303, c310, c311, c312, c313, c320, c321, c322, c323, c330, c331, c332, c333]

/-- 計算（重）：jet の値から、Ricci テンソルの 16 成分は表 `neckRic`。一点での値の恒等式。
    仮定：r p = S Si = G Gi = 1 -/
theorem neck_ricci (J : CFT.Classical.MetricJet 4) (r p S Si S1 S2 G Gi G1 G2 k : ℝ)
    (hr : r * p = 1) (hS : S * Si = 1) (hG : G * Gi = 1)
    (h1 : ∀ a b, J.ginv a b = sblk (-Si*p^2) (Si*k*p) (Si*r^2) (Si) (Gi - Si*k^2) a b)
    (hi0 : ∀ a b, J.dginv 0 a b = 0) (hi3 : ∀ a b, J.dginv 3 a b = 0)
    (hi1 : ∀ a b, J.dginv 1 a b = sblk (2*Si*p^3) (-Si*k*p^2) (2*Si*r) (0) (0) a b)
    (hi2 : ∀ a b, J.dginv 2 a b = sblk (S1*Si^2*p^2) (-S1*Si^2*k*p) (-S1*Si^2*r^2) (-S1*Si^2) (-G1*Gi^2 + S1*Si^2*k^2) a b)
    (hg0 : ∀ a b, J.dg 0 a b = 0) (hg3 : ∀ a b, J.dg 3 a b = 0)
    (hg1 : ∀ a b, J.dg 1 a b = sblk (2*r*(G*k^2 - S)) (G*k) (-2*S*p^3) (0) (0) a b)
    (hg2 : ∀ a b, J.dg 2 a b = sblk (G1*k^2*r^2 - S1*r^2) (G1*k*r) (S1*p^2) (S1) (G1) a b)
    (hd0 : ∀ c a b, J.ddg 0 c a b = 0) (hd3 : ∀ c a b, J.ddg 3 c a b = 0)
    (hc0 : ∀ e a b, J.ddg e 0 a b = 0) (hc3 : ∀ e a b, J.ddg e 3 a b = 0)
    (h11 : ∀ a b, J.ddg 1 1 a b = sblk (2*G*k^2 - 2*S) (0) (6*S*p^4) (0) (0) a b)
    (h12 : ∀ a b, J.ddg 1 2 a b = sblk (2*G1*k^2*r - 2*S1*r) (G1*k) (-2*S1*p^3) (0) (0) a b)
    (h21 : ∀ a b, J.ddg 2 1 a b = sblk (2*G1*k^2*r - 2*S1*r) (G1*k) (-2*S1*p^3) (0) (0) a b)
    (h22 : ∀ a b, J.ddg 2 2 a b = sblk (G2*k^2*r^2 - S2*r^2) (G2*k*r) (S2*p^2) (S2) (G2) a b) :
    ricciOf J.chr2 J.dchr2 = neckRic r p S Si S1 S2 G Gi G1 G2 k := by
  have hΓ := neck_chr2 J r p S Si S1 S2 G Gi G1 G2 k hr hS hG h1 hg0 hg3 hg1 hg2
  have r00 : ricciOf J.chr2 J.dchr2 0 0 = neckRic r p S Si S1 S2 G Gi G1 G2 k 0 0 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-G^2*Si^2*k^4*r^2 + 3*G*Si*k^2*r^2 - 2*r^2) * hr + (3*r^2) * hS
  have r01 : ricciOf J.chr2 J.dchr2 0 1 = neckRic r p S Si S1 S2 G Gi G1 G2 k 0 1 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r02 : ricciOf J.chr2 J.dchr2 0 2 = neckRic r p S Si S1 S2 G Gi G1 G2 k 0 2 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r03 : ricciOf J.chr2 J.dchr2 0 3 = neckRic r p S Si S1 S2 G Gi G1 G2 k 0 3 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-G^2*Si^2*k^3*p*r^2/2 - G^2*Si^2*k^3*r/2 + G*Si*k*p*r^2/2 + G*Si*k*r) * hr
  have r10 : ricciOf J.chr2 J.dchr2 1 0 = neckRic r p S Si S1 S2 G Gi G1 G2 k 1 0 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r11 : ricciOf J.chr2 J.dchr2 1 1 = neckRic r p S Si S1 S2 G Gi G1 G2 k 1 1 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-2*G*Si*k^2*p^2 + 2*S*Si*p^2) * hr + (p^2) * hS
  have r12 : ricciOf J.chr2 J.dchr2 1 2 = neckRic r p S Si S1 S2 G Gi G1 G2 k 1 2 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (G*G1*Gi*Si*k^2*p/4 - 5*G*S1*Si^2*k^2*p/4 + G1*Si*k^2*p - S*S1*Si^2*p^2*r) * hr
  have r13 : ricciOf J.chr2 J.dchr2 1 3 = neckRic r p S Si S1 S2 G Gi G1 G2 k 1 3 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r20 : ricciOf J.chr2 J.dchr2 2 0 = neckRic r p S Si S1 S2 G Gi G1 G2 k 2 0 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r21 : ricciOf J.chr2 J.dchr2 2 1 = neckRic r p S Si S1 S2 G Gi G1 G2 k 2 1 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (G*G1*Gi*Si*k^2*p/4 - G*S1*Si^2*k^2*p/4 - G1*Si*k^2*p^2*r + G1*Si*k^2*p + S1*Si*p^2*r) * hr
  have r22 : ricciOf J.chr2 J.dchr2 2 2 = neckRic r p S Si S1 S2 G Gi G1 G2 k 2 2 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-G1*S1*Si^2*k^2*p*r/2 + G1*S1*Si^2*k^2/2 + G2*Si*k^2*p*r/2 - G2*Si*k^2/2 + S1^2*Si^2*p*r + S1^2*Si^2 - S2*Si*p*r - S2*Si) * hr
  have r23 : ricciOf J.chr2 J.dchr2 2 3 = neckRic r p S Si S1 S2 G Gi G1 G2 k 2 3 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r30 : ricciOf J.chr2 J.dchr2 3 0 = neckRic r p S Si S1 S2 G Gi G1 G2 k 3 0 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-G^2*Si^2*k^3*p*r^2/2 - G^2*Si^2*k^3*r/2 + G*Si*k*p*r^2/2 + G*Si*k*r) * hr
  have r31 : ricciOf J.chr2 J.dchr2 3 1 = neckRic r p S Si S1 S2 G Gi G1 G2 k 3 1 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r32 : ricciOf J.chr2 J.dchr2 3 2 = neckRic r p S Si S1 S2 G Gi G1 G2 k 3 2 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have r33 : ricciOf J.chr2 J.dchr2 3 3 = neckRic r p S Si S1 S2 G Gi G1 G2 k 3 3 := by
    rw [hΓ]
    simp only [ricciOf, CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.chr1,
      CFT.Classical.MetricJet.dchr1, h1, hi0, hi1, hi2, hi3, hg0, hg1, hg2, hg3, hd0, hd3, hc0, hc3,
      h11, h12, h21, h22, Fin.sum_univ_four, neckRic, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, neckGam_000, neckGam_001, neckGam_002, neckGam_003, neckGam_010, neckGam_011, neckGam_012, neckGam_013, neckGam_020, neckGam_021, neckGam_022, neckGam_023, neckGam_030, neckGam_031, neckGam_032, neckGam_033, neckGam_100, neckGam_101, neckGam_102, neckGam_103, neckGam_110, neckGam_111, neckGam_112, neckGam_113, neckGam_120, neckGam_121, neckGam_122, neckGam_123, neckGam_130, neckGam_131, neckGam_132, neckGam_133, neckGam_200, neckGam_201, neckGam_202, neckGam_203, neckGam_210, neckGam_211, neckGam_212, neckGam_213, neckGam_220, neckGam_221, neckGam_222, neckGam_223, neckGam_230, neckGam_231, neckGam_232, neckGam_233, neckGam_300, neckGam_301, neckGam_302, neckGam_303, neckGam_310, neckGam_311, neckGam_312, neckGam_313, neckGam_320, neckGam_321, neckGam_322, neckGam_323, neckGam_330, neckGam_331, neckGam_332, neckGam_333, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-G^2*Si^2*k^2*p*r/2 - G^2*Si^2*k^2/2) * hr
  funext a b
  fin_cases a <;> fin_cases b
  exacts [r00, r01, r02, r03, r10, r11, r12, r13, r20, r21, r22, r23, r30, r31, r32, r33]

/-! ### 計量の場 -/

/-- 回転する首の形の計量の場（定義）：
    S(θ)(−ρ²dt² + dρ²/ρ² + dθ²) + G(θ)(dφ + kρ dt)² の成分。座標は y = (t, ρ, θ, φ) -/
noncomputable def neckG (S G : ℝ → ℝ) (k : ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  sblk ((k ^ 2 * G (y 2) - S (y 2)) * y 1 ^ 2) (k * G (y 2) * y 1) (S (y 2) * (y 1)⁻¹ ^ 2)
    (S (y 2)) (G (y 2))

/-- その逆行列の場（定義） -/
noncomputable def neckGi (S G : ℝ → ℝ) (k : ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  sblk (-(S (y 2))⁻¹ * (y 1)⁻¹ ^ 2) (k * (S (y 2))⁻¹ * (y 1)⁻¹) ((S (y 2))⁻¹ * y 1 ^ 2)
    ((S (y 2))⁻¹) ((G (y 2))⁻¹ - k ^ 2 * (S (y 2))⁻¹)

/-- 補題（軽）：`neckG` は対称 -/
theorem neckG_symm (S G : ℝ → ℝ) (k : ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    neckG S G k y a b = neckG S G k y b a := sblk_symm _ _ _ _ _ a b

/-- 補題（中）：`neckGi` は `neckG` の逆行列。仮定：ρ, S, G ≠ 0 -/
theorem neckGi_inv (S G : ℝ → ℝ) (k : ℝ) (y : Fin 4 → ℝ) (hr : y 1 ≠ 0) (hS : S (y 2) ≠ 0)
    (hG : G (y 2) ≠ 0) (i j : Fin 4) :
    ∑ n, neckG S G k y i n * neckGi S G k y n j = if i = j then 1 else 0 := by
  have h1 : y 1 * (y 1)⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : S (y 2) * (S (y 2))⁻¹ = 1 := mul_inv_cancel₀ hS
  have h3 : G (y 2) * (G (y 2))⁻¹ = 1 := mul_inv_cancel₀ hG
  unfold neckG neckGi
  rw [Fin.sum_univ_four]
  generalize (y 1)⁻¹ = p at h1 ⊢
  generalize y 1 = r at h1 ⊢
  generalize (S (y 2))⁻¹ = Si at h2 ⊢
  generalize S (y 2) = A at h2 ⊢
  generalize (G (y 2))⁻¹ = Gi at h3 ⊢
  generalize G (y 2) = B at h3 ⊢
  fin_cases i <;> fin_cases j
  · show ((k ^ 2 * B - A) * r ^ 2) * (-Si * p ^ 2) + 0 * 0 + 0 * 0 + (k * B * r) * (k * Si * p) = (1 : ℝ)
    linear_combination (A*Si*p*r + A*Si - B*Si*k^2*p*r) * h1 + (1) * h2
  · show ((k ^ 2 * B - A) * r ^ 2) * 0 + 0 * (Si * r ^ 2) + 0 * 0 + (k * B * r) * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show ((k ^ 2 * B - A) * r ^ 2) * 0 + 0 * 0 + 0 * Si + (k * B * r) * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show ((k ^ 2 * B - A) * r ^ 2) * (k * Si * p) + 0 * 0 + 0 * 0 + (k * B * r) * (Gi - k ^ 2 * Si) = (0 : ℝ)
    linear_combination (-A*Si*k*r + B*Si*k^3*r) * h1 + (-k*r) * h2 + (k*r) * h3
  · show 0 * (-Si * p ^ 2) + (A * p ^ 2) * 0 + 0 * 0 + 0 * (k * Si * p) = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show 0 * 0 + (A * p ^ 2) * (Si * r ^ 2) + 0 * 0 + 0 * 0 = (1 : ℝ)
    linear_combination (A*Si*p*r + A*Si) * h1 + (1) * h2
  · show 0 * 0 + (A * p ^ 2) * 0 + 0 * Si + 0 * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show 0 * (k * Si * p) + (A * p ^ 2) * 0 + 0 * 0 + 0 * (Gi - k ^ 2 * Si) = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show 0 * (-Si * p ^ 2) + 0 * 0 + A * 0 + 0 * (k * Si * p) = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show 0 * 0 + 0 * (Si * r ^ 2) + A * 0 + 0 * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show 0 * 0 + 0 * 0 + A * Si + 0 * 0 = (1 : ℝ)
    linear_combination (1) * h2
  · show 0 * (k * Si * p) + 0 * 0 + A * 0 + 0 * (Gi - k ^ 2 * Si) = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show (k * B * r) * (-Si * p ^ 2) + 0 * 0 + 0 * 0 + B * (k * Si * p) = (0 : ℝ)
    linear_combination (-B*Si*k*p) * h1
  · show (k * B * r) * 0 + 0 * (Si * r ^ 2) + 0 * 0 + B * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show (k * B * r) * 0 + 0 * 0 + 0 * Si + B * 0 = (0 : ℝ)
    linear_combination (0 : ℝ)
  · show (k * B * r) * (k * Si * p) + 0 * 0 + 0 * 0 + B * (Gi - k ^ 2 * Si) = (1 : ℝ)
    linear_combination (B*Si*k^2) * h1 + (1) * h3

/-- 補題（軽）：1/ρⁿ の微分（ρ = 0 でも成り立つ） -/
theorem deriv_inv_pow (n : ℕ) (x : ℝ) :
    deriv (fun ρ : ℝ => ρ⁻¹ ^ n) x = -(n : ℝ) * x⁻¹ ^ (n + 1) := by
  have h := deriv_zpow (-(n : ℤ)) x
  have e : ∀ (m : ℕ) (z : ℝ), z ^ (-(m : ℤ)) = z⁻¹ ^ m := fun m z => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have e1 : (fun ρ : ℝ => ρ ^ (-(n : ℤ))) = fun ρ => ρ⁻¹ ^ n := funext fun ρ => e n ρ
  have e2 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e] at h
  rw [h]
  push_cast
  ring

/-- 補題（軽）：変数分離した関数 U(θ)R(ρ) の偏微分。t, φ の微分は 0 -/
theorem pd_sep0 (U R : ℝ → ℝ) (x : Fin 4 → ℝ) : pd 0 (fun y => U (y 2) * R (y 1)) x = 0 := by
  have h : (fun τ => U (Function.update x 0 τ 2) * R (Function.update x 0 τ 1))
      = fun _ => U (x 2) * R (x 1) := by
    funext τ
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  unfold pd
  rw [h]
  exact deriv_const _ _

/-- 補題（軽）：変数分離した関数の φ 微分は 0 -/
theorem pd_sep3 (U R : ℝ → ℝ) (x : Fin 4 → ℝ) : pd 3 (fun y => U (y 2) * R (y 1)) x = 0 := by
  have h : (fun τ => U (Function.update x 3 τ 2) * R (Function.update x 3 τ 1))
      = fun _ => U (x 2) * R (x 1) := by
    funext τ
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  unfold pd
  rw [h]
  exact deriv_const _ _

/-- 補題（軽）：変数分離した関数の ρ 微分 -/
theorem pd_sep1 (U R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pd 1 (fun y => U (y 2) * R (y 1)) x = U (x 2) * deriv R (x 1) := by
  have h : (fun τ => U (Function.update x 1 τ 2) * R (Function.update x 1 τ 1))
      = fun τ => U (x 2) * R τ := by
    funext τ
    rw [Function.update_of_ne (by decide), Function.update_self]
  unfold pd
  rw [h]
  exact deriv_const_mul_field _

/-- 補題（軽）：変数分離した関数の θ 微分 -/
theorem pd_sep2 (U R : ℝ → ℝ) (x : Fin 4 → ℝ) :
    pd 2 (fun y => U (y 2) * R (y 1)) x = deriv U (x 2) * R (x 1) := by
  have h : (fun τ => U (Function.update x 2 τ 2) * R (Function.update x 2 τ 1))
      = fun τ => U τ * R (x 1) := by
    funext τ
    rw [Function.update_self, Function.update_of_ne (by decide)]
  unfold pd
  rw [h]
  exact deriv_mul_const_field _

/-- 変数分離した 5 成分の行列の場（定義） -/
def sepF (Ua Ub Uc Ud Ue Ra Rb Rc Rd Re : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  sblk (Ua (y 2) * Ra (y 1)) (Ub (y 2) * Rb (y 1)) (Uc (y 2) * Rc (y 1)) (Ud (y 2) * Rd (y 1))
    (Ue (y 2) * Re (y 1))

/-- 補題（軽）：`sepF` の偏微分は、ρ・θ の微分でまた `sepF`、t・φ の微分で 0 -/
theorem pd_sepF (Ua Ub Uc Ud Ue Ra Rb Rc Rd Re : ℝ → ℝ) (i j : Fin 4) :
    pd 0 (fun y => sepF Ua Ub Uc Ud Ue Ra Rb Rc Rd Re y i j) = (fun _ => 0) ∧
    pd 3 (fun y => sepF Ua Ub Uc Ud Ue Ra Rb Rc Rd Re y i j) = (fun _ => 0) ∧
    pd 1 (fun y => sepF Ua Ub Uc Ud Ue Ra Rb Rc Rd Re y i j)
      = (fun y => sepF Ua Ub Uc Ud Ue (deriv Ra) (deriv Rb) (deriv Rc) (deriv Rd) (deriv Re) y i j) ∧
    pd 2 (fun y => sepF Ua Ub Uc Ud Ue Ra Rb Rc Rd Re y i j)
      = (fun y => sepF (deriv Ua) (deriv Ub) (deriv Uc) (deriv Ud) (deriv Ue) Ra Rb Rc Rd Re y i j) := by
  have z : ∀ i j, sblk 0 0 0 0 0 i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · refine (pd_sblk 0 _ _ _ _ _ x i j).trans ?_
    rw [pd_sep0, pd_sep0, pd_sep0, pd_sep0, pd_sep0, z]
  · refine (pd_sblk 3 _ _ _ _ _ x i j).trans ?_
    rw [pd_sep3, pd_sep3, pd_sep3, pd_sep3, pd_sep3, z]
  · refine (pd_sblk 1 _ _ _ _ _ x i j).trans ?_
    rw [pd_sep1, pd_sep1, pd_sep1, pd_sep1, pd_sep1]
    rfl
  · refine (pd_sblk 2 _ _ _ _ _ x i j).trans ?_
    rw [pd_sep2, pd_sep2, pd_sep2, pd_sep2, pd_sep2]
    rfl

/-- 計算（重）：回転する首の形の計量の場の Ricci テンソルの 16 成分は表 `neckRic`。
    偏微分は実際の微分。S1, S2, G1, G2 は S, G の 1 階・2 階の導関数。
    仮定：S, G は 2 階微分可能、点 x で ρ, S, G ≠ 0 -/
theorem neck_ricF (S S1 S2 G G1 G2 : ℝ → ℝ) (k : ℝ) (x : Fin 4 → ℝ)
    (hS1 : ∀ y, HasDerivAt S (S1 y) y) (hS2 : ∀ y, HasDerivAt S1 (S2 y) y)
    (hG1 : ∀ y, HasDerivAt G (G1 y) y) (hG2 : ∀ y, HasDerivAt G1 (G2 y) y)
    (hr : x 1 ≠ 0) (hS : S (x 2) ≠ 0) (hG : G (x 2) ≠ 0) :
    ricF (neckG S G k) (neckGi S G k) (neckG_symm S G k) x
      = neckRic (x 1) (x 1)⁻¹ (S (x 2)) (S (x 2))⁻¹ (S1 (x 2)) (S2 (x 2)) (G (x 2)) (G (x 2))⁻¹
          (G1 (x 2)) (G2 (x 2)) k := by
  -- ρ の関数の微分
  have r1 : deriv (fun ρ : ℝ => ρ) = fun _ => 1 := funext fun y => (hasDerivAt_id' y).deriv
  have r2 : deriv (fun ρ : ℝ => ρ ^ 2) = fun ρ => 2 * ρ := funext fun y => by
    rw [((hasDerivAt_id' y).pow 2).deriv]; push_cast; ring1
  have r22 : deriv (fun ρ : ℝ => 2 * ρ) = fun _ => 2 := funext fun y => by
    rw [((hasDerivAt_id' y).const_mul 2).deriv]; ring1
  have rm1 : ∀ y : ℝ, deriv (fun ρ : ℝ => ρ⁻¹) y = -y⁻¹ ^ 2 := fun y => by
    rw [deriv_inv, inv_pow]
  have rm2 : deriv (fun ρ : ℝ => ρ⁻¹ ^ 2) = fun ρ => -2 * ρ⁻¹ ^ 3 := funext fun y => by
    rw [deriv_inv_pow]; push_cast; ring1
  have rm22 : ∀ y : ℝ, deriv (fun ρ : ℝ => -2 * ρ⁻¹ ^ 3) y = 6 * y⁻¹ ^ 4 := fun y => by
    rw [deriv_const_mul_field, deriv_inv_pow]; push_cast; ring1
  have r0 : ∀ c : ℝ, deriv (fun _ : ℝ => c) = fun _ => 0 := fun c => funext fun y => deriv_const y c
  -- θ の関数の微分
  have uC : deriv S = S1 := funext fun y => (hS1 y).deriv
  have uE : deriv G = G1 := funext fun y => (hG1 y).deriv
  have uC2 : deriv S1 = S2 := funext fun y => (hS2 y).deriv
  have uE2 : deriv G1 = G2 := funext fun y => (hG2 y).deriv
  have uA : deriv (fun θ => k ^ 2 * G θ - S θ) = fun θ => k ^ 2 * G1 θ - S1 θ :=
    funext fun y => (((hG1 y).const_mul (k ^ 2)).sub (hS1 y)).deriv
  have uA2 : deriv (fun θ => k ^ 2 * G1 θ - S1 θ) = fun θ => k ^ 2 * G2 θ - S2 θ :=
    funext fun y => (((hG2 y).const_mul (k ^ 2)).sub (hS2 y)).deriv
  have uB : deriv (fun θ => k * G θ) = fun θ => k * G1 θ :=
    funext fun y => ((hG1 y).const_mul k).deriv
  have uB2 : deriv (fun θ => k * G1 θ) = fun θ => k * G2 θ :=
    funext fun y => ((hG2 y).const_mul k).deriv
  have iS : HasDerivAt (fun θ => (S θ)⁻¹) (-S1 (x 2) * (S (x 2))⁻¹ ^ 2) (x 2) :=
    ((hS1 (x 2)).inv hS).congr_deriv (by rw [div_eq_mul_inv, inv_pow])
  have iG : HasDerivAt (fun θ => (G θ)⁻¹) (-G1 (x 2) * (G (x 2))⁻¹ ^ 2) (x 2) :=
    ((hG1 (x 2)).inv hG).congr_deriv (by rw [div_eq_mul_inv, inv_pow])
  have vA : deriv (fun θ => -(S θ)⁻¹) (x 2) = S1 (x 2) * (S (x 2))⁻¹ ^ 2 := by
    rw [iS.neg.deriv]; ring1
  have vB : deriv (fun θ => k * (S θ)⁻¹) (x 2) = -(k * S1 (x 2) * (S (x 2))⁻¹ ^ 2) := by
    rw [(iS.const_mul k).deriv]; ring1
  have vC := iS.deriv
  have vE : deriv (fun θ => (G θ)⁻¹ - k ^ 2 * (S θ)⁻¹) (x 2)
      = -G1 (x 2) * (G (x 2))⁻¹ ^ 2 + k ^ 2 * S1 (x 2) * (S (x 2))⁻¹ ^ 2 := by
    rw [(iG.sub (iS.const_mul (k ^ 2))).deriv]; ring1
  have fG : ∀ a b, (fun y => neckG S G k y a b)
      = fun y => sepF (fun θ => k ^ 2 * G θ - S θ) (fun θ => k * G θ) S S G
          (fun ρ => ρ ^ 2) (fun ρ => ρ) (fun ρ => ρ⁻¹ ^ 2) (fun _ => 1) (fun _ => 1) y a b := by
    intro a b
    funext y
    exact sblk_congr rfl rfl rfl (mul_one _).symm (mul_one _).symm a b
  have fGi : ∀ a b, (fun y => neckGi S G k y a b)
      = fun y => sepF (fun θ => -(S θ)⁻¹) (fun θ => k * (S θ)⁻¹) (fun θ => (S θ)⁻¹) (fun θ => (S θ)⁻¹)
          (fun θ => (G θ)⁻¹ - k ^ 2 * (S θ)⁻¹)
          (fun ρ => ρ⁻¹ ^ 2) (fun ρ => ρ⁻¹) (fun ρ => ρ ^ 2) (fun _ => 1) (fun _ => 1) y a b := by
    intro a b
    funext y
    exact sblk_congr rfl rfl rfl (mul_one _).symm (mul_one _).symm a b
  -- g の 1 階微分
  have d0 : ∀ a b, pd 0 (fun y => neckG S G k y a b) = fun _ => 0 := fun a b => by
    rw [fG]; exact (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).1
  have d3 : ∀ a b, pd 3 (fun y => neckG S G k y a b) = fun _ => 0 := fun a b => by
    rw [fG]; exact (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.1
  have d1 : ∀ a b, pd 1 (fun y => neckG S G k y a b)
      = fun y => sepF (fun θ => k ^ 2 * G θ - S θ) (fun θ => k * G θ) S S G
          (fun ρ => 2 * ρ) (fun _ => 1) (fun ρ => -2 * ρ⁻¹ ^ 3) (fun _ => 0) (fun _ => 0) y a b :=
    fun a b => by
      rw [fG, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.1, r2, r1, rm2, r0]
  have d2 : ∀ a b, pd 2 (fun y => neckG S G k y a b)
      = fun y => sepF (fun θ => k ^ 2 * G1 θ - S1 θ) (fun θ => k * G1 θ) S1 S1 G1
          (fun ρ => ρ ^ 2) (fun ρ => ρ) (fun ρ => ρ⁻¹ ^ 2) (fun _ => 1) (fun _ => 1) y a b :=
    fun a b => by
      rw [fG, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.2, uA, uB, uC, uE]
  have pz : ∀ e, pd e (fun _ => (0 : ℝ)) x = 0 := fun e => pd_const e 0 x
  have hrr : x 1 * (x 1)⁻¹ = 1 := mul_inv_cancel₀ hr
  refine neck_ricci (fieldJet (neckG S G k) (neckGi S G k) (neckG_symm S G k) x)
    (x 1) (x 1)⁻¹ (S (x 2)) (S (x 2))⁻¹ (S1 (x 2)) (S2 (x 2)) (G (x 2)) (G (x 2))⁻¹
    (G1 (x 2)) (G2 (x 2)) k hrr (mul_inv_cancel₀ hS) (mul_inv_cancel₀ hG)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b
    exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) a b
  · intro a b
    show pd 0 (fun y => neckGi S G k y a b) x = 0
    rw [fGi, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).1]
  · intro a b
    show pd 3 (fun y => neckGi S G k y a b) x = 0
    rw [fGi, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.1]
  · intro a b
    show pd 1 (fun y => neckGi S G k y a b) x = _
    rw [fGi, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.1]
    refine sblk_congr ?_ ?_ ?_ ?_ ?_ a b
    · show -(S (x 2))⁻¹ * deriv (fun ρ : ℝ => ρ⁻¹ ^ 2) (x 1) = _
      rw [rm2]; ring1
    · show k * (S (x 2))⁻¹ * deriv (fun ρ : ℝ => ρ⁻¹) (x 1) = _
      rw [rm1]; ring1
    · show (S (x 2))⁻¹ * deriv (fun ρ : ℝ => ρ ^ 2) (x 1) = _
      rw [r2]; ring1
    · show (S (x 2))⁻¹ * deriv (fun _ : ℝ => (1 : ℝ)) (x 1) = _
      rw [r0]; ring1
    · show ((G (x 2))⁻¹ - k ^ 2 * (S (x 2))⁻¹) * deriv (fun _ : ℝ => (1 : ℝ)) (x 1) = _
      rw [r0]; ring1
  · intro a b
    show pd 2 (fun y => neckGi S G k y a b) x = _
    rw [fGi, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.2]
    refine sblk_congr ?_ ?_ ?_ ?_ ?_ a b
    · show deriv (fun θ => -(S θ)⁻¹) (x 2) * (x 1)⁻¹ ^ 2 = _
      rw [vA]; ring1
    · show deriv (fun θ => k * (S θ)⁻¹) (x 2) * (x 1)⁻¹ = _
      rw [vB]; ring1
    · show deriv (fun θ => (S θ)⁻¹) (x 2) * x 1 ^ 2 = _
      rw [vC]; ring1
    · show deriv (fun θ => (S θ)⁻¹) (x 2) * 1 = _
      rw [vC]; ring1
    · show deriv (fun θ => (G θ)⁻¹ - k ^ 2 * (S θ)⁻¹) (x 2) * 1 = _
      rw [vE]; ring1
  · intro a b
    show pd 0 (fun y => neckG S G k y a b) x = 0
    rw [d0]
  · intro a b
    show pd 3 (fun y => neckG S G k y a b) x = 0
    rw [d3]
  · intro a b
    show pd 1 (fun y => neckG S G k y a b) x = _
    rw [d1]
    exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) a b
  · intro a b
    show pd 2 (fun y => neckG S G k y a b) x = _
    rw [d2]
    exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) a b
  -- 2 階微分
  · intro c a b
    show pd 0 (pd c (fun y => neckG S G k y a b)) x = 0
    fin_cases c
    · show pd 0 (pd 0 (fun y => neckG S G k y a b)) x = 0
      rw [d0]; exact pz 0
    · show pd 0 (pd 1 (fun y => neckG S G k y a b)) x = 0
      rw [d1, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).1]
    · show pd 0 (pd 2 (fun y => neckG S G k y a b)) x = 0
      rw [d2, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).1]
    · show pd 0 (pd 3 (fun y => neckG S G k y a b)) x = 0
      rw [d3]; exact pz 0
  · intro c a b
    fin_cases c
    · show pd 3 (pd 0 (fun y => neckG S G k y a b)) x = 0
      rw [d0]; exact pz 3
    · show pd 3 (pd 1 (fun y => neckG S G k y a b)) x = 0
      rw [d1, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.1]
    · show pd 3 (pd 2 (fun y => neckG S G k y a b)) x = 0
      rw [d2, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.1]
    · show pd 3 (pd 3 (fun y => neckG S G k y a b)) x = 0
      rw [d3]; exact pz 3
  · intro e a b
    show pd e (pd 0 (fun y => neckG S G k y a b)) x = 0
    rw [d0]; exact pz e
  · intro e a b
    show pd e (pd 3 (fun y => neckG S G k y a b)) x = 0
    rw [d3]; exact pz e
  · intro a b
    show pd 1 (pd 1 (fun y => neckG S G k y a b)) x = _
    rw [d1, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.1]
    refine sblk_congr ?_ ?_ ?_ ?_ ?_ a b
    · show (k ^ 2 * G (x 2) - S (x 2)) * deriv (fun ρ : ℝ => 2 * ρ) (x 1) = _
      rw [r22]; ring1
    · show k * G (x 2) * deriv (fun _ : ℝ => (1 : ℝ)) (x 1) = _
      rw [r0]; ring1
    · show S (x 2) * deriv (fun ρ : ℝ => -2 * ρ⁻¹ ^ 3) (x 1) = _
      rw [rm22]; ring1
    · show S (x 2) * deriv (fun _ : ℝ => (0 : ℝ)) (x 1) = _
      rw [r0]; ring1
    · show G (x 2) * deriv (fun _ : ℝ => (0 : ℝ)) (x 1) = _
      rw [r0]; ring1
  · intro a b
    show pd 1 (pd 2 (fun y => neckG S G k y a b)) x = _
    rw [d2, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.1]
    refine sblk_congr ?_ ?_ ?_ ?_ ?_ a b
    · show (k ^ 2 * G1 (x 2) - S1 (x 2)) * deriv (fun ρ : ℝ => ρ ^ 2) (x 1) = _
      rw [r2]; ring1
    · show k * G1 (x 2) * deriv (fun ρ : ℝ => ρ) (x 1) = _
      rw [r1]; ring1
    · show S1 (x 2) * deriv (fun ρ : ℝ => ρ⁻¹ ^ 2) (x 1) = _
      rw [rm2]; ring1
    · show S1 (x 2) * deriv (fun _ : ℝ => (1 : ℝ)) (x 1) = _
      rw [r0]; ring1
    · show G1 (x 2) * deriv (fun _ : ℝ => (1 : ℝ)) (x 1) = _
      rw [r0]; ring1
  · intro a b
    show pd 2 (pd 1 (fun y => neckG S G k y a b)) x = _
    rw [d1, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.2, uA, uB, uC, uE]
    exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) a b
  · intro a b
    show pd 2 (pd 2 (fun y => neckG S G k y a b)) x = _
    rw [d2, (pd_sepF _ _ _ _ _ _ _ _ _ _ a b).2.2.2, uA2, uB2, uC2, uE2]
    exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) a b

end CFT.RotatingNeck
