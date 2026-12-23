/-
  鍵 A（XV.24）：二重に光的な座標での計量の 2+2 分解。

  座標 (u, v, x¹, x²)、対称な 4×4 行列 g とその逆行列 gi が
    gi^{uu} = gi^{vv} = 0、gi^{uv} < 0、断面のブロック g_AB が正定値
  をみたすとき、与えた正定値の基準 γ_AB に対して f, r > 0, b_u, b_v, q が **ただ一通り** に決まり
    g = −2e^f du dv + r² q_AB (dx^A + b_u^A du + b_v^A dv)(dx^B + b_u^B du + b_v^B dv)、
    q は対称・正定値、det q = det γ
  となる（`split_existsUnique`）。逆に、この形の行列は逆行列をもち、gi^{uu} = gi^{vv} = 0、
  gi^{uv} = −e^{−f}、断面のブロックは正定値（`split_iff`）。
  γ = diag(1, m²)（m = 1 は平面、m = sin θ は球面の基準）のとき、q は楕円率 β ≥ 0 と向き θ で
    q = [[cosh 2β + sinh 2β cos 2θ, m sinh 2β sin 2θ], [同, m²(cosh 2β − sinh 2β cos 2θ)]]
  と書ける（`split_shape`）。

  行列は一点での値。計量の場には点ごとに使う（一意性により、分解は計量から定まる関数になる）。
-/
import CFT.Spherical.XV24ShapePolarizationAssembly
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CFT.NullSplit

set_option maxHeartbeats 3000000

open Real

/-- 2 次の対称・正定値（定義）：h_01 = h_10 で、2 次形式が零でないベクトルで正 -/
def Pos2 (h : Fin 2 → Fin 2 → ℝ) : Prop :=
  h 0 1 = h 1 0 ∧ ∀ y z : ℝ, (y ≠ 0 ∨ z ≠ 0) →
    0 < h 0 0 * y ^ 2 + 2 * h 0 1 * y * z + h 1 1 * z ^ 2

/-- 2 次の行列式（定義） -/
def det2 (h : Fin 2 → Fin 2 → ℝ) : ℝ := h 0 0 * h 1 1 - h 0 1 * h 1 0

/-- 補題（軽）：対称・正定値 ⇔ 対称で h_00 > 0、det > 0 -/
theorem pos2_iff (h : Fin 2 → Fin 2 → ℝ) :
    Pos2 h ↔ h 0 1 = h 1 0 ∧ 0 < h 0 0 ∧ 0 < det2 h := by
  unfold Pos2 det2
  constructor
  · rintro ⟨hs, H⟩
    have h0 : 0 < h 0 0 := by
      have := H 1 0 (Or.inl one_ne_zero)
      linarith
    refine ⟨hs, h0, ?_⟩
    have h1 := H (-h 0 1) (h 0 0) (Or.inr h0.ne')
    have e : h 0 0 * (-h 0 1) ^ 2 + 2 * h 0 1 * (-h 0 1) * h 0 0 + h 1 1 * h 0 0 ^ 2
        = h 0 0 * (h 0 0 * h 1 1 - h 0 1 * h 1 0) := by
      rw [← hs]; ring1
    rw [e] at h1
    exact (mul_pos_iff_of_pos_left h0).1 h1
  · rintro ⟨hs, h0, hD⟩
    refine ⟨hs, fun y z hyz => ?_⟩
    rw [← hs] at hD
    have e : h 0 0 * (h 0 0 * y ^ 2 + 2 * h 0 1 * y * z + h 1 1 * z ^ 2)
        = (h 0 0 * y + h 0 1 * z) ^ 2 + (h 0 0 * h 1 1 - h 0 1 * h 0 1) * z ^ 2 := by ring1
    refine (mul_pos_iff_of_pos_left h0).1 ?_
    rw [e]
    by_cases hz : z = 0
    · have hy : y ≠ 0 := hyz.resolve_right (fun h => h hz)
      have e2 : (h 0 0 * y + h 0 1 * z) ^ 2 + (h 0 0 * h 1 1 - h 0 1 * h 0 1) * z ^ 2
          = (h 0 0 * y) ^ 2 := by rw [hz]; ring1
      rw [e2]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (mul_ne_zero h0.ne' hy)).symm
    · have h2 : 0 < z ^ 2 := by positivity
      have h3 := mul_pos hD h2
      have h4 := sq_nonneg (h 0 0 * y + h 0 1 * z)
      linarith

/-- du、dv、dx^A + b_u^A du + b_v^A dv の成分（定義） -/
def cu : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- dv の成分（定義） -/
def cv : Fin 4 → ℝ := ![0, 1, 0, 0]
/-- dx¹ + b_u¹ du + b_v¹ dv の成分（定義） -/
def c1 (bu bv : Fin 2 → ℝ) : Fin 4 → ℝ := ![bu 0, bv 0, 1, 0]
/-- dx² + b_u² du + b_v² dv の成分（定義） -/
def c2 (bu bv : Fin 2 → ℝ) : Fin 4 → ℝ := ![bu 1, bv 1, 0, 1]

/-- 2+2 の形の計量（定義）：
    −2e^f du dv + r² q_AB (dx^A + b_u^A du + b_v^A dv)(dx^B + b_u^B du + b_v^B dv) の成分 -/
noncomputable def splitMetric (f r : ℝ) (bu bv : Fin 2 → ℝ) (q : Fin 2 → Fin 2 → ℝ)
    (i j : Fin 4) : ℝ :=
  -exp f * (cu i * cv j + cv i * cu j)
    + r ^ 2 * (q 0 0 * c1 bu bv i * c1 bu bv j + q 0 1 * c1 bu bv i * c2 bu bv j
      + q 1 0 * c2 bu bv i * c1 bu bv j + q 1 1 * c2 bu bv i * c2 bu bv j)

/-- 断面のブロック g_AB（定義） -/
def block (g : Fin 4 → Fin 4 → ℝ) : Fin 2 → Fin 2 → ℝ := ![![g 2 2, g 2 3], ![g 3 2, g 3 3]]

/-- 補題（中）：対称な g と対称な q について、g が 2+2 の形であることを 10 成分で書く -/
theorem eq_split_iff (g : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, g i j = g j i)
    (f r : ℝ) (bu bv : Fin 2 → ℝ) (q : Fin 2 → Fin 2 → ℝ) (hq : q 0 1 = q 1 0) :
    g = splitMetric f r bu bv q ↔
      (g 2 2 = r ^ 2 * q 0 0 ∧ g 2 3 = r ^ 2 * q 0 1 ∧ g 3 3 = r ^ 2 * q 1 1) ∧
      (g 0 2 = r ^ 2 * (q 0 0 * bu 0 + q 0 1 * bu 1) ∧
        g 0 3 = r ^ 2 * (q 0 1 * bu 0 + q 1 1 * bu 1)) ∧
      (g 1 2 = r ^ 2 * (q 0 0 * bv 0 + q 0 1 * bv 1) ∧
        g 1 3 = r ^ 2 * (q 0 1 * bv 0 + q 1 1 * bv 1)) ∧
      g 0 0 = r ^ 2 * (q 0 0 * bu 0 ^ 2 + 2 * q 0 1 * bu 0 * bu 1 + q 1 1 * bu 1 ^ 2) ∧
      g 1 1 = r ^ 2 * (q 0 0 * bv 0 ^ 2 + 2 * q 0 1 * bv 0 * bv 1 + q 1 1 * bv 1 ^ 2) ∧
      g 0 1 = -exp f + r ^ 2 * (q 0 0 * bu 0 * bv 0 + q 0 1 * (bu 0 * bv 1 + bu 1 * bv 0)
        + q 1 1 * bu 1 * bv 1) := by
  have e22 : splitMetric f r bu bv q 2 2 = r ^ 2 * q 0 0 := by
    show -exp f * (0 * 0 + 0 * 0) + r ^ 2 * (q 0 0 * 1 * 1 + q 0 1 * 1 * 0 + q 1 0 * 0 * 1
      + q 1 1 * 0 * 0) = _
    ring1
  have e23 : splitMetric f r bu bv q 2 3 = r ^ 2 * q 0 1 := by
    show -exp f * (0 * 0 + 0 * 0) + r ^ 2 * (q 0 0 * 1 * 0 + q 0 1 * 1 * 1 + q 1 0 * 0 * 0
      + q 1 1 * 0 * 1) = _
    ring1
  have e33 : splitMetric f r bu bv q 3 3 = r ^ 2 * q 1 1 := by
    show -exp f * (0 * 0 + 0 * 0) + r ^ 2 * (q 0 0 * 0 * 0 + q 0 1 * 0 * 1 + q 1 0 * 1 * 0
      + q 1 1 * 1 * 1) = _
    ring1
  have e02 : splitMetric f r bu bv q 0 2 = r ^ 2 * (q 0 0 * bu 0 + q 0 1 * bu 1) := by
    show -exp f * (1 * 0 + 0 * 0) + r ^ 2 * (q 0 0 * bu 0 * 1 + q 0 1 * bu 0 * 0
      + q 1 0 * bu 1 * 1 + q 1 1 * bu 1 * 0) = _
    rw [← hq]; ring1
  have e03 : splitMetric f r bu bv q 0 3 = r ^ 2 * (q 0 1 * bu 0 + q 1 1 * bu 1) := by
    show -exp f * (1 * 0 + 0 * 0) + r ^ 2 * (q 0 0 * bu 0 * 0 + q 0 1 * bu 0 * 1
      + q 1 0 * bu 1 * 0 + q 1 1 * bu 1 * 1) = _
    ring1
  have e12 : splitMetric f r bu bv q 1 2 = r ^ 2 * (q 0 0 * bv 0 + q 0 1 * bv 1) := by
    show -exp f * (0 * 0 + 1 * 0) + r ^ 2 * (q 0 0 * bv 0 * 1 + q 0 1 * bv 0 * 0
      + q 1 0 * bv 1 * 1 + q 1 1 * bv 1 * 0) = _
    rw [← hq]; ring1
  have e13 : splitMetric f r bu bv q 1 3 = r ^ 2 * (q 0 1 * bv 0 + q 1 1 * bv 1) := by
    show -exp f * (0 * 0 + 1 * 0) + r ^ 2 * (q 0 0 * bv 0 * 0 + q 0 1 * bv 0 * 1
      + q 1 0 * bv 1 * 0 + q 1 1 * bv 1 * 1) = _
    ring1
  have e00 : splitMetric f r bu bv q 0 0
      = r ^ 2 * (q 0 0 * bu 0 ^ 2 + 2 * q 0 1 * bu 0 * bu 1 + q 1 1 * bu 1 ^ 2) := by
    show -exp f * (1 * 0 + 0 * 1) + r ^ 2 * (q 0 0 * bu 0 * bu 0 + q 0 1 * bu 0 * bu 1
      + q 1 0 * bu 1 * bu 0 + q 1 1 * bu 1 * bu 1) = _
    rw [← hq]; ring1
  have e11 : splitMetric f r bu bv q 1 1
      = r ^ 2 * (q 0 0 * bv 0 ^ 2 + 2 * q 0 1 * bv 0 * bv 1 + q 1 1 * bv 1 ^ 2) := by
    show -exp f * (0 * 1 + 1 * 0) + r ^ 2 * (q 0 0 * bv 0 * bv 0 + q 0 1 * bv 0 * bv 1
      + q 1 0 * bv 1 * bv 0 + q 1 1 * bv 1 * bv 1) = _
    rw [← hq]; ring1
  have e01 : splitMetric f r bu bv q 0 1
      = -exp f + r ^ 2 * (q 0 0 * bu 0 * bv 0 + q 0 1 * (bu 0 * bv 1 + bu 1 * bv 0)
        + q 1 1 * bu 1 * bv 1) := by
    show -exp f * (1 * 1 + 0 * 0) + r ^ 2 * (q 0 0 * bu 0 * bv 0 + q 0 1 * bu 0 * bv 1
      + q 1 0 * bu 1 * bv 0 + q 1 1 * bu 1 * bv 1) = _
    rw [← hq]; ring1
  constructor
  · intro H
    rw [← e22, ← e23, ← e33, ← e02, ← e03, ← e12, ← e13, ← e00, ← e11, ← e01, ← H]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨h22, h23, h33⟩, ⟨h02, h03⟩, ⟨h12, h13⟩, h00, h11, h01⟩
    have hS : ∀ i j, splitMetric f r bu bv q i j = splitMetric f r bu bv q j i := by
      intro i j
      unfold splitMetric
      rw [← hq]; ring1
    have a22 := h22.trans e22.symm
    have a23 := h23.trans e23.symm
    have a33 := h33.trans e33.symm
    have a02 := h02.trans e02.symm
    have a03 := h03.trans e03.symm
    have a12 := h12.trans e12.symm
    have a13 := h13.trans e13.symm
    have a00 := h00.trans e00.symm
    have a11 := h11.trans e11.symm
    have a01 := h01.trans e01.symm
    have sw : ∀ i j, g i j = splitMetric f r bu bv q i j → g j i = splitMetric f r bu bv q j i :=
      fun i j h => (hs j i).trans (h.trans (hS i j))
    funext i j
    fin_cases i <;> fin_cases j
    exacts [a00, a01, a02, a03, sw _ _ a01, a11, a12, a13, sw _ _ a02, sw _ _ a12, a22, a23,
      sw _ _ a03, sw _ _ a13, sw _ _ a23, a33]

/-- 分解のデータ (f, r, b_u, b_v, q) が g の 2+2 分解であること（定義）：
    r > 0、q は対称・正定値、det q = det γ、g = `splitMetric` -/
def IsSplit (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ)
    (d : ℝ × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) : Prop :=
  0 < d.2.1 ∧ Pos2 d.2.2.2.2 ∧ det2 d.2.2.2.2 = det2 γ ∧
    g = splitMetric d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2

/-- 逆行列であること（定義）：Σ_k g_ik gi^kj = δ_ij -/
def IsInv (g gi : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j, ∑ k, g i k * gi k j = if i = j then 1 else 0

/-- u, v が光的で、断面が空間的な計量（定義）：対称、逆行列 gi をもち gi^{uu} = gi^{vv} = 0、
    gi^{uv} < 0、断面のブロックは正定値 -/
def DoubleNull (g : Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ i j, g i j = g j i) ∧ Pos2 (block g) ∧
    ∃ gi, IsInv g gi ∧ gi 0 0 = 0 ∧ gi 1 1 = 0 ∧ gi 0 1 < 0

/-- 補題（軽）：2 元 1 次方程式の解（対称な係数）。仮定：a d − b² ≠ 0 -/
theorem solve2 (a b d x y : ℝ) (hD : a * d - b ^ 2 ≠ 0) :
    ∃ s t : ℝ, a * s + b * t = x ∧ b * s + d * t = y := by
  refine ⟨(d * x - b * y) / (a * d - b ^ 2), (a * y - b * x) / (a * d - b ^ 2), ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD]; ring1
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD]; ring1

/-- 補題（軽）：係数の行列式が 0 でなければ、右辺 0 の解は 0 だけ -/
theorem zero2 (a b d s t : ℝ) (hD : a * d - b * b ≠ 0) (h1 : a * s + b * t = 0)
    (h2 : b * s + d * t = 0) : s = 0 ∧ t = 0 := by
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination d * h1 - b * h2
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination a * h2 - b * h1

/-- 2+2 分解の存在（定理・中）：`DoubleNull` な計量は 2+2 の形に書ける。
    b は断面のブロックで g_{aA} を割ったもの、−e^f = 1/gi^{uv}、r⁴ = det g_AB/det γ、q = g_AB/r²。
    仮定：γ は正定値 -/
theorem split_exists (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ) (hγ : Pos2 γ)
    (H : DoubleNull g) : ∃ d, IsSplit g γ d := by
  obtain ⟨hs, hpos, gi, hinv, hi0, hi1, hi01⟩ := H
  obtain ⟨_, hp0, hpD⟩ := (pos2_iff _).1 hpos
  obtain ⟨_, _, hγD⟩ := (pos2_iff _).1 hγ
  have hp0' : 0 < g 2 2 := hp0
  have hpD' : 0 < g 2 2 * g 3 3 - g 2 3 * g 3 2 := hpD
  rw [hs 3 2] at hpD'
  have hD : g 2 2 * g 3 3 - g 2 3 ^ 2 ≠ 0 := by
    have : g 2 2 * g 3 3 - g 2 3 ^ 2 = g 2 2 * g 3 3 - g 2 3 * g 2 3 := by ring1
    rw [this]; exact hpD'.ne'
  obtain ⟨u0, u1, eu0, eu1⟩ := solve2 (g 2 2) (g 2 3) (g 3 3) (g 0 2) (g 0 3) hD
  obtain ⟨v0, v1, ev0, ev1⟩ := solve2 (g 2 2) (g 2 3) (g 3 3) (g 1 2) (g 1 3) hD
  have R : ∀ i j, g i 0 * gi 0 j + g i 1 * gi 1 j + g i 2 * gi 2 j + g i 3 * gi 3 j
      = if i = j then 1 else 0 := fun i j => by
    have := hinv i j
    rwa [Fin.sum_univ_four] at this
  have a0 : g 0 0 * gi 0 1 + g 0 1 * gi 1 1 + g 0 2 * gi 2 1 + g 0 3 * gi 3 1 = 0 :=
    (R 0 1).trans (if_neg (by decide))
  have a1 : g 1 0 * gi 0 1 + g 1 1 * gi 1 1 + g 1 2 * gi 2 1 + g 1 3 * gi 3 1 = 1 :=
    (R 1 1).trans (if_pos rfl)
  have a2 : g 2 0 * gi 0 1 + g 2 1 * gi 1 1 + g 2 2 * gi 2 1 + g 2 3 * gi 3 1 = 0 :=
    (R 2 1).trans (if_neg (by decide))
  have a3 : g 3 0 * gi 0 1 + g 3 1 * gi 1 1 + g 3 2 * gi 2 1 + g 3 3 * gi 3 1 = 0 :=
    (R 3 1).trans (if_neg (by decide))
  have b0 : g 0 0 * gi 0 0 + g 0 1 * gi 1 0 + g 0 2 * gi 2 0 + g 0 3 * gi 3 0 = 1 :=
    (R 0 0).trans (if_pos rfl)
  have b1 : g 1 0 * gi 0 0 + g 1 1 * gi 1 0 + g 1 2 * gi 2 0 + g 1 3 * gi 3 0 = 0 :=
    (R 1 0).trans (if_neg (by decide))
  have b2 : g 2 0 * gi 0 0 + g 2 1 * gi 1 0 + g 2 2 * gi 2 0 + g 2 3 * gi 3 0 = 0 :=
    (R 2 0).trans (if_neg (by decide))
  have b3 : g 3 0 * gi 0 0 + g 3 1 * gi 1 0 + g 3 2 * gi 2 0 + g 3 3 * gi 3 0 = 0 :=
    (R 3 0).trans (if_neg (by decide))
  rw [hi1] at a0
  rw [hs 1 0, hi1] at a1
  rw [hs 2 0, hs 2 1, hi1] at a2
  rw [hs 3 0, hs 3 1, hs 3 2, hi1] at a3
  rw [hi0] at b0
  rw [hs 1 0, hi0] at b1
  rw [hs 2 0, hs 2 1, hi0] at b2
  rw [hs 3 0, hs 3 1, hs 3 2, hi0] at b3
  have hw' : gi 1 0 ≠ 0 := by
    intro h
    have e : (g 0 1 - (u0 * g 1 2 + u1 * g 1 3)) * gi 1 0 = 1 := by
      linear_combination b0 - u0 * b2 - u1 * b3 + gi 2 0 * eu0 + gi 3 0 * eu1
    rw [h, mul_zero] at e
    exact zero_ne_one e
  have k00 : g 0 0 = u0 * g 0 2 + u1 * g 0 3 := by
    refine mul_right_cancel₀ hi01.ne ?_
    linear_combination a0 - u0 * a2 - u1 * a3 + gi 2 1 * eu0 + gi 3 1 * eu1
  have k11 : g 1 1 = v0 * g 1 2 + v1 * g 1 3 := by
    refine mul_right_cancel₀ hw' ?_
    linear_combination b1 - v0 * b2 - v1 * b3 + gi 2 0 * ev0 + gi 3 0 * ev1
  have k01 : (g 0 1 - (v0 * g 0 2 + v1 * g 0 3)) * gi 0 1 = 1 := by
    linear_combination a1 - v0 * a2 - v1 * a3 + gi 2 1 * ev0 + gi 3 1 * ev1
  have hK : 0 < -(g 0 1 - (v0 * g 0 2 + v1 * g 0 3)) := by
    by_contra h
    have h0 : 0 ≤ g 0 1 - (v0 * g 0 2 + v1 * g 0 3) := by linarith [not_lt.1 h]
    have h1 := mul_nonpos_iff.2 (Or.inl ⟨h0, hi01.le⟩)
    rw [k01] at h1
    linarith
  -- 半径
  have hq0 : 0 < (g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ := div_pos hpD' hγD
  have hsq : 0 < √((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ) := sqrt_pos.2 hq0
  have hr : 0 < √(√((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ)) := sqrt_pos.2 hsq
  have hr2 : √(√((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ)) ^ 2
      = √((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ) := sq_sqrt hsq.le
  have hs2 : √((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ) ^ 2 * det2 γ
      = g 2 2 * g 3 3 - g 2 3 * g 2 3 := by
    rw [sq_sqrt hq0.le, div_mul_cancel₀ _ hγD.ne']
  generalize √(√((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ)) = r at hr hr2
  generalize √((g 2 2 * g 3 3 - g 2 3 * g 2 3) / det2 γ) = s at hsq hr2 hs2
  have hs0 := hsq.ne'
  have q0 : s * (g 2 2 / s) = g 2 2 := mul_div_cancel₀ _ hs0
  have q1 : s * (g 2 3 / s) = g 2 3 := mul_div_cancel₀ _ hs0
  have q3 : s * (g 3 3 / s) = g 3 3 := mul_div_cancel₀ _ hs0
  have hdet : g 2 2 / s * (g 3 3 / s) - g 2 3 / s * (g 2 3 / s) = det2 γ := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hs0) ?_
    generalize g 2 2 / s = A at q0 ⊢
    generalize g 2 3 / s = B at q1 ⊢
    generalize g 3 3 / s = E at q3 ⊢
    linear_combination (s * A) * q3 + g 3 3 * q0 - (s * B + g 2 3) * q1 - hs2
  refine ⟨(log (-(g 0 1 - (v0 * g 0 2 + v1 * g 0 3))), r, ![u0, u1], ![v0, v1],
    ![![g 2 2 / s, g 2 3 / s], ![g 2 3 / s, g 3 3 / s]]), hr, ?_, hdet, ?_⟩
  · refine (pos2_iff _).2 ⟨rfl, div_pos hp0' hsq, ?_⟩
    show 0 < g 2 2 / s * (g 3 3 / s) - g 2 3 / s * (g 2 3 / s)
    rw [hdet]; exact hγD
  · show g = splitMetric (log (-(g 0 1 - (v0 * g 0 2 + v1 * g 0 3)))) r ![u0, u1] ![v0, v1]
      ![![g 2 2 / s, g 2 3 / s], ![g 2 3 / s, g 3 3 / s]]
    refine (eq_split_iff g hs _ _ _ _ _ rfl).2 ?_
    rw [exp_log hK, hr2]
    show (g 2 2 = s * (g 2 2 / s) ∧ g 2 3 = s * (g 2 3 / s) ∧ g 3 3 = s * (g 3 3 / s)) ∧
      (g 0 2 = s * (g 2 2 / s * u0 + g 2 3 / s * u1) ∧
        g 0 3 = s * (g 2 3 / s * u0 + g 3 3 / s * u1)) ∧
      (g 1 2 = s * (g 2 2 / s * v0 + g 2 3 / s * v1) ∧
        g 1 3 = s * (g 2 3 / s * v0 + g 3 3 / s * v1)) ∧
      g 0 0 = s * (g 2 2 / s * u0 ^ 2 + 2 * (g 2 3 / s) * u0 * u1 + g 3 3 / s * u1 ^ 2) ∧
      g 1 1 = s * (g 2 2 / s * v0 ^ 2 + 2 * (g 2 3 / s) * v0 * v1 + g 3 3 / s * v1 ^ 2) ∧
      g 0 1 = - -(g 0 1 - (v0 * g 0 2 + v1 * g 0 3))
        + s * (g 2 2 / s * u0 * v0 + g 2 3 / s * (u0 * v1 + u1 * v0) + g 3 3 / s * u1 * v1)
    generalize g 2 2 / s = A at q0 ⊢
    generalize g 2 3 / s = B at q1 ⊢
    generalize g 3 3 / s = E at q3 ⊢
    refine ⟨⟨q0.symm, q1.symm, q3.symm⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination -eu0 - u0 * q0 - u1 * q1
    · linear_combination -eu1 - u0 * q1 - u1 * q3
    · linear_combination -ev0 - v0 * q0 - v1 * q1
    · linear_combination -ev1 - v0 * q1 - v1 * q3
    · linear_combination k00 - u0 * eu0 - u1 * eu1 - u0 ^ 2 * q0 - 2 * u0 * u1 * q1 - u1 ^ 2 * q3
    · linear_combination k11 - v0 * ev0 - v1 * ev1 - v0 ^ 2 * q0 - 2 * v0 * v1 * q1 - v1 ^ 2 * q3
    · linear_combination -v0 * eu0 - v1 * eu1 - u0 * v0 * q0 - (u0 * v1 + u1 * v0) * q1
        - u1 * v1 * q3

/-- 2+2 分解の一意性（定理・中）：同じ計量・同じ γ の分解は一致する。仮定：γ は正定値 -/
theorem split_unique (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ) (hγ : Pos2 γ)
    (hs : ∀ i j, g i j = g j i) (d d' : ℝ × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ))
    (h : IsSplit g γ d) (h' : IsSplit g γ d') : d = d' := by
  obtain ⟨f, r, bu, bv, q⟩ := d
  obtain ⟨f', r', bu', bv', q'⟩ := d'
  have hr : 0 < r := h.1
  have hq : Pos2 q := h.2.1
  have hqd : det2 q = det2 γ := h.2.2.1
  have hg : g = splitMetric f r bu bv q := h.2.2.2
  have hr' : 0 < r' := h'.1
  have hq' : Pos2 q' := h'.2.1
  have hqd' : det2 q' = det2 γ := h'.2.2.1
  have hg' : g = splitMetric f' r' bu' bv' q' := h'.2.2.2
  clear h h'
  obtain ⟨_, _, hγD⟩ := (pos2_iff _).1 hγ
  have hqs := hq.1
  have hqs' := hq'.1
  obtain ⟨⟨a22, a23, a33⟩, ⟨a02, a03⟩, ⟨a12, a13⟩, _, _, a01⟩ :=
    (eq_split_iff g hs f r bu bv q hqs).1 hg
  obtain ⟨⟨c22, c23, c33⟩, ⟨c02, c03⟩, ⟨c12, c13⟩, _, _, c01⟩ :=
    (eq_split_iff g hs f' r' bu' bv' q' hqs').1 hg'
  have hd : q 0 0 * q 1 1 - q 0 1 * q 0 1 = det2 γ := by rw [← hqd]; unfold det2; rw [← hqs]
  have hd' : q' 0 0 * q' 1 1 - q' 0 1 * q' 0 1 = det2 γ := by
    rw [← hqd']; unfold det2; rw [← hqs']
  have hr4 : (r ^ 2 - r' ^ 2) * (r ^ 2 + r' ^ 2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hγD.ne'
    have e1 : r ^ 2 * q 0 0 = r' ^ 2 * q' 0 0 := a22.symm.trans c22
    have e2 : r ^ 2 * q 0 1 = r' ^ 2 * q' 0 1 := a23.symm.trans c23
    have e3 : r ^ 2 * q 1 1 = r' ^ 2 * q' 1 1 := a33.symm.trans c33
    linear_combination (-(r ^ 4)) * hd + r' ^ 4 * hd' + r ^ 2 * q 1 1 * e1 + r' ^ 2 * q' 0 0 * e3
      - r ^ 2 * q 0 1 * e2 - r' ^ 2 * q' 0 1 * e2
  have hr2 : r ^ 2 = r' ^ 2 :=
    sub_eq_zero.1 ((mul_eq_zero.1 hr4).resolve_right (by positivity))
  have hrr : r = r' := by
    have : (r - r') * (r + r') = 0 := by linear_combination hr2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))
  subst hrr
  have hr0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have e00 : q 0 0 = q' 0 0 := mul_left_cancel₀ hr0 (a22.symm.trans c22)
  have e01 : q 0 1 = q' 0 1 := mul_left_cancel₀ hr0 (a23.symm.trans c23)
  have e11 : q 1 1 = q' 1 1 := mul_left_cancel₀ hr0 (a33.symm.trans c33)
  have e10 : q 1 0 = q' 1 0 := by rw [← hqs, ← hqs', e01]
  have hqq : q = q' := by
    funext i j
    fin_cases i <;> fin_cases j
    exacts [e00, e01, e10, e11]
  subst hqq
  have hD : q 0 0 * q 1 1 - q 0 1 * q 0 1 ≠ 0 := by rw [hd]; exact hγD.ne'
  have z1 := zero2 _ _ _ (bu 0 - bu' 0) (bu 1 - bu' 1) hD
    (mul_left_cancel₀ hr0 (by linear_combination c02 - a02))
    (mul_left_cancel₀ hr0 (by linear_combination c03 - a03))
  have z2 := zero2 _ _ _ (bv 0 - bv' 0) (bv 1 - bv' 1) hD
    (mul_left_cancel₀ hr0 (by linear_combination c12 - a12))
    (mul_left_cancel₀ hr0 (by linear_combination c13 - a13))
  have hbu : bu = bu' := by
    funext i
    fin_cases i
    exacts [sub_eq_zero.1 z1.1, sub_eq_zero.1 z1.2]
  have hbv : bv = bv' := by
    funext i
    fin_cases i
    exacts [sub_eq_zero.1 z2.1, sub_eq_zero.1 z2.2]
  subst hbu
  subst hbv
  have hf : f = f' := exp_injective (by linear_combination a01 - c01)
  rw [hf]

/-- 鍵 A（定理・重）：u, v が光的で断面が空間的な計量は、正定値の基準 γ に対して
    g = −2e^f du dv + r² q_AB(…)(…)、r > 0、q は対称・正定値、det q = det γ と
    ただ一通りに書ける。仮定：γ は正定値、g は `DoubleNull` -/
theorem split_existsUnique (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ) (hγ : Pos2 γ)
    (H : DoubleNull g) : ∃! d, IsSplit g γ d := by
  obtain ⟨d, hd⟩ := split_exists g γ hγ H
  exact ⟨d, hd, fun d' hd' => split_unique g γ hγ H.1 d' d hd' hd⟩

/-- 補題（中）：2+2 の形の行列の逆行列の表。w = e^{−f}、(P, M, T) は断面のブロックの逆行列 -/
theorem split_inv_table (G : Fin 4 → Fin 4 → ℝ) (f r w P M T : ℝ) (bu bv : Fin 2 → ℝ)
    (q : Fin 2 → Fin 2 → ℝ) (hEw : exp f * w = 1)
    (i1 : r ^ 2 * q 0 0 * P + r ^ 2 * q 0 1 * M = 1) (i2 : r ^ 2 * q 0 0 * M + r ^ 2 * q 0 1 * T = 0)
    (i3 : r ^ 2 * q 0 1 * P + r ^ 2 * q 1 1 * M = 0) (i4 : r ^ 2 * q 0 1 * M + r ^ 2 * q 1 1 * T = 1)
    (hS : ∀ i j, G i j = G j i)
    (a22 : G 2 2 = r ^ 2 * q 0 0) (a23 : G 2 3 = r ^ 2 * q 0 1) (a33 : G 3 3 = r ^ 2 * q 1 1)
    (a02 : G 0 2 = r ^ 2 * (q 0 0 * bu 0 + q 0 1 * bu 1))
    (a03 : G 0 3 = r ^ 2 * (q 0 1 * bu 0 + q 1 1 * bu 1))
    (a12 : G 1 2 = r ^ 2 * (q 0 0 * bv 0 + q 0 1 * bv 1))
    (a13 : G 1 3 = r ^ 2 * (q 0 1 * bv 0 + q 1 1 * bv 1))
    (a00 : G 0 0 = r ^ 2 * (q 0 0 * bu 0 ^ 2 + 2 * q 0 1 * bu 0 * bu 1 + q 1 1 * bu 1 ^ 2))
    (a11 : G 1 1 = r ^ 2 * (q 0 0 * bv 0 ^ 2 + 2 * q 0 1 * bv 0 * bv 1 + q 1 1 * bv 1 ^ 2))
    (a01 : G 0 1 = -exp f + r ^ 2 * (q 0 0 * bu 0 * bv 0 + q 0 1 * (bu 0 * bv 1 + bu 1 * bv 0)
        + q 1 1 * bu 1 * bv 1)) :
    IsInv G
      ![![0, -w, w * bv 0, w * bv 1], ![-w, 0, w * bu 0, w * bu 1],
        ![w * bv 0, w * bu 0, P - 2 * w * bu 0 * bv 0, M - w * (bu 0 * bv 1 + bv 0 * bu 1)],
        ![w * bv 1, w * bu 1, M - w * (bu 0 * bv 1 + bv 0 * bu 1), T - 2 * w * bu 1 * bv 1]] := by
  have a10 := (hS 1 0).trans a01
  have a20 := (hS 2 0).trans a02
  have a30 := (hS 3 0).trans a03
  have a21 := (hS 2 1).trans a12
  have a31 := (hS 3 1).trans a13
  have a32 := (hS 3 2).trans a23
  intro i j
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j
  · show G 0 0 * 0 + G 0 1 * -w + G 0 2 * (w * bv 0) + G 0 3 * (w * bv 1) = 1
    rw [a00, a01, a02, a03]; linear_combination hEw
  · show G 0 0 * -w + G 0 1 * 0 + G 0 2 * (w * bu 0) + G 0 3 * (w * bu 1) = 0
    rw [a00, a01, a02, a03]; ring1
  · show G 0 0 * (w * bv 0) + G 0 1 * (w * bu 0) + G 0 2 * (P - 2 * w * bu 0 * bv 0)
      + G 0 3 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1)) = 0
    rw [a00, a01, a02, a03]
    linear_combination -bu 0 * hEw + bu 0 * i1 + bu 1 * i3
  · show G 0 0 * (w * bv 1) + G 0 1 * (w * bu 1) + G 0 2 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1))
      + G 0 3 * (T - 2 * w * bu 1 * bv 1) = 0
    rw [a00, a01, a02, a03]
    linear_combination -bu 1 * hEw + bu 0 * i2 + bu 1 * i4
  · show G 1 0 * 0 + G 1 1 * -w + G 1 2 * (w * bv 0) + G 1 3 * (w * bv 1) = 0
    rw [a10, a11, a12, a13]; ring1
  · show G 1 0 * -w + G 1 1 * 0 + G 1 2 * (w * bu 0) + G 1 3 * (w * bu 1) = 1
    rw [a10, a11, a12, a13]; linear_combination hEw
  · show G 1 0 * (w * bv 0) + G 1 1 * (w * bu 0) + G 1 2 * (P - 2 * w * bu 0 * bv 0)
      + G 1 3 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1)) = 0
    rw [a10, a11, a12, a13]
    linear_combination -bv 0 * hEw + bv 0 * i1 + bv 1 * i3
  · show G 1 0 * (w * bv 1) + G 1 1 * (w * bu 1) + G 1 2 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1))
      + G 1 3 * (T - 2 * w * bu 1 * bv 1) = 0
    rw [a10, a11, a12, a13]
    linear_combination -bv 1 * hEw + bv 0 * i2 + bv 1 * i4
  · show G 2 0 * 0 + G 2 1 * -w + G 2 2 * (w * bv 0) + G 2 3 * (w * bv 1) = 0
    rw [a20, a21, a22, a23]; ring1
  · show G 2 0 * -w + G 2 1 * 0 + G 2 2 * (w * bu 0) + G 2 3 * (w * bu 1) = 0
    rw [a20, a21, a22, a23]; ring1
  · show G 2 0 * (w * bv 0) + G 2 1 * (w * bu 0) + G 2 2 * (P - 2 * w * bu 0 * bv 0)
      + G 2 3 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1)) = 1
    rw [a20, a21, a22, a23]; linear_combination i1
  · show G 2 0 * (w * bv 1) + G 2 1 * (w * bu 1) + G 2 2 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1))
      + G 2 3 * (T - 2 * w * bu 1 * bv 1) = 0
    rw [a20, a21, a22, a23]; linear_combination i2
  · show G 3 0 * 0 + G 3 1 * -w + G 3 2 * (w * bv 0) + G 3 3 * (w * bv 1) = 0
    rw [a30, a31, a32, a33]; ring1
  · show G 3 0 * -w + G 3 1 * 0 + G 3 2 * (w * bu 0) + G 3 3 * (w * bu 1) = 0
    rw [a30, a31, a32, a33]; ring1
  · show G 3 0 * (w * bv 0) + G 3 1 * (w * bu 0) + G 3 2 * (P - 2 * w * bu 0 * bv 0)
      + G 3 3 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1)) = 0
    rw [a30, a31, a32, a33]; linear_combination i3
  · show G 3 0 * (w * bv 1) + G 3 1 * (w * bu 1) + G 3 2 * (M - w * (bu 0 * bv 1 + bv 0 * bu 1))
      + G 3 3 * (T - 2 * w * bu 1 * bv 1) = 1
    rw [a30, a31, a32, a33]; linear_combination i4

/-- 逆向き（定理・中）：2+2 の形の行列は対称で断面のブロックは正定値、逆行列があり、
    どの逆行列でも gi^{uu} = gi^{vv} = 0、gi^{uv} = −e^{−f}。仮定：r > 0、q は正定値 -/
theorem split_doubleNull (f r : ℝ) (bu bv : Fin 2 → ℝ) (q : Fin 2 → Fin 2 → ℝ)
    (hr : 0 < r) (hq : Pos2 q) :
    DoubleNull (splitMetric f r bu bv q) ∧
      ∀ gi, IsInv (splitMetric f r bu bv q) gi →
        gi 0 0 = 0 ∧ gi 1 1 = 0 ∧ gi 0 1 = -exp (-f) := by
  have hS : ∀ i j, splitMetric f r bu bv q i j = splitMetric f r bu bv q j i := by
    intro i j
    unfold splitMetric
    rw [← hq.1]; ring1
  obtain ⟨hqs, hq0, hqD⟩ := (pos2_iff _).1 hq
  have hqD' : 0 < q 0 0 * q 1 1 - q 0 1 * q 0 1 := by
    have : det2 q = q 0 0 * q 1 1 - q 0 1 * q 0 1 := by unfold det2; rw [← hqs]
    rwa [this] at hqD
  obtain ⟨⟨a22, a23, a33⟩, ⟨a02, a03⟩, ⟨a12, a13⟩, a00, a11, a01⟩ :=
    (eq_split_iff _ hS f r bu bv q hqs).1 rfl
  have hr2 : 0 < r ^ 2 := by positivity
  have hE : exp f * exp (-f) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hE0 := (exp_pos f).ne'
  have a10 := (hS 1 0).trans a01
  have a20 := (hS 2 0).trans a02
  have a30 := (hS 3 0).trans a03
  have a21 := (hS 2 1).trans a12
  have a31 := (hS 3 1).trans a13
  have a32 := (hS 3 2).trans a23
  have huniq : ∀ gi, IsInv (splitMetric f r bu bv q) gi →
      gi 0 0 = 0 ∧ gi 1 1 = 0 ∧ gi 0 1 = -exp (-f) := by
    intro gi hinv
    have R : ∀ i j, splitMetric f r bu bv q i 0 * gi 0 j + splitMetric f r bu bv q i 1 * gi 1 j
        + splitMetric f r bu bv q i 2 * gi 2 j + splitMetric f r bu bv q i 3 * gi 3 j
        = if i = j then 1 else 0 := fun i j => by
      have := hinv i j
      rwa [Fin.sum_univ_four] at this
    have b0 := (R 0 1).trans (if_neg (by decide))
    have b1 := (R 1 1).trans (if_pos rfl)
    have b2 := (R 2 1).trans (if_neg (by decide))
    have b3 := (R 3 1).trans (if_neg (by decide))
    have d1 := (R 1 0).trans (if_neg (by decide))
    have d2 := (R 2 0).trans (if_neg (by decide))
    have d3 := (R 3 0).trans (if_neg (by decide))
    rw [a00, a01, a02, a03] at b0
    rw [a10, a11, a12, a13] at b1 d1
    rw [a20, a21, a22, a23] at b2 d2
    rw [a30, a31, a32, a33] at b3 d3
    have X := zero2 _ _ _ (bu 0 * gi 0 0 + bv 0 * gi 1 0 + gi 2 0)
      (bu 1 * gi 0 0 + bv 1 * gi 1 0 + gi 3 0) hqD'.ne'
      (mul_left_cancel₀ hr2.ne' (by linear_combination d2))
      (mul_left_cancel₀ hr2.ne' (by linear_combination d3))
    have Y := zero2 _ _ _ (bu 0 * gi 0 1 + bv 0 * gi 1 1 + gi 2 1)
      (bu 1 * gi 0 1 + bv 1 * gi 1 1 + gi 3 1) hqD'.ne'
      (mul_left_cancel₀ hr2.ne' (by linear_combination b2))
      (mul_left_cancel₀ hr2.ne' (by linear_combination b3))
    refine ⟨mul_left_cancel₀ hE0 ?_, mul_left_cancel₀ hE0 ?_, mul_left_cancel₀ hE0 ?_⟩
    · linear_combination -d1 + r ^ 2 * (q 0 0 * bv 0 + q 0 1 * bv 1) * X.1
        + r ^ 2 * (q 0 1 * bv 0 + q 1 1 * bv 1) * X.2
    · linear_combination -b0 + r ^ 2 * (q 0 0 * bu 0 + q 0 1 * bu 1) * Y.1
        + r ^ 2 * (q 0 1 * bu 0 + q 1 1 * bu 1) * Y.2
    · linear_combination -b1 + r ^ 2 * (q 0 0 * bv 0 + q 0 1 * bv 1) * Y.1
        + r ^ 2 * (q 0 1 * bv 0 + q 1 1 * bv 1) * Y.2 + hE
  have hblock : Pos2 (block (splitMetric f r bu bv q)) := by
    refine (pos2_iff _).2 ⟨a23.trans a32.symm, ?_, ?_⟩
    · show 0 < splitMetric f r bu bv q 2 2
      rw [a22]; exact mul_pos hr2 hq0
    · show 0 < splitMetric f r bu bv q 2 2 * splitMetric f r bu bv q 3 3
        - splitMetric f r bu bv q 2 3 * splitMetric f r bu bv q 3 2
      rw [a22, a33, a23, a32]
      have := mul_pos (mul_pos hr2 hr2) hqD'
      linarith
  have hDr : r ^ 2 * (q 0 0 * q 1 1 - q 0 1 * q 0 1) ≠ 0 := (mul_pos hr2 hqD').ne'
  obtain ⟨P, hP⟩ : ∃ P, P = q 1 1 / (r ^ 2 * (q 0 0 * q 1 1 - q 0 1 * q 0 1)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = -q 0 1 / (r ^ 2 * (q 0 0 * q 1 1 - q 0 1 * q 0 1)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = q 0 0 / (r ^ 2 * (q 0 0 * q 1 1 - q 0 1 * q 0 1)) := ⟨_, rfl⟩
  have hP' := (eq_div_iff hDr).1 hP
  have hM' := (eq_div_iff hDr).1 hM
  have hT' := (eq_div_iff hDr).1 hT
  have i1 : r ^ 2 * q 0 0 * P + r ^ 2 * q 0 1 * M = 1 := mul_right_cancel₀ hDr (by
    linear_combination r ^ 2 * q 0 0 * hP' + r ^ 2 * q 0 1 * hM')
  have i2 : r ^ 2 * q 0 0 * M + r ^ 2 * q 0 1 * T = 0 := mul_right_cancel₀ hDr (by
    linear_combination r ^ 2 * q 0 0 * hM' + r ^ 2 * q 0 1 * hT')
  have i3 : r ^ 2 * q 0 1 * P + r ^ 2 * q 1 1 * M = 0 := mul_right_cancel₀ hDr (by
    linear_combination r ^ 2 * q 0 1 * hP' + r ^ 2 * q 1 1 * hM')
  have i4 : r ^ 2 * q 0 1 * M + r ^ 2 * q 1 1 * T = 1 := mul_right_cancel₀ hDr (by
    linear_combination r ^ 2 * q 0 1 * hM' + r ^ 2 * q 1 1 * hT')
  obtain ⟨w, hw⟩ : ∃ w, w = exp (-f) := ⟨_, rfl⟩
  have hEw : exp f * w = 1 := by rw [hw]; exact hE
  have hinv := split_inv_table (splitMetric f r bu bv q) f r w P M T bu bv q hEw i1 i2 i3 i4 hS
    a22 a23 a33 a02 a03 a12 a13 a00 a11 a01
  obtain ⟨k0, k1, k01⟩ := huniq _ hinv
  exact ⟨⟨hS, hblock, _, hinv, k0, k1, by rw [k01]; exact neg_neg_of_pos (exp_pos _)⟩, huniq⟩

/-- 特徴づけ（定理）：2+2 の形に書ける ⇔ u, v が光的で断面が空間的（`DoubleNull`）。
    仮定：γ は正定値 -/
theorem split_iff (g : Fin 4 → Fin 4 → ℝ) (γ : Fin 2 → Fin 2 → ℝ) (hγ : Pos2 γ) :
    (∃ d, IsSplit g γ d) ↔ DoubleNull g := by
  constructor
  · rintro ⟨⟨f, r, bu, bv, q⟩, hr, hq, _, hg⟩
    have h1 := (split_doubleNull f r bu bv q hr hq).1
    have hg' : g = splitMetric f r bu bv q := hg
    rwa [hg']
  · exact split_exists g γ hγ

/-- 断面の形の表示（定理・軽）：γ = diag(1, m²) で det q = det γ の対称・正定値の q は、
    楕円率 β ≥ 0 と向き θ で書ける（`xv24_shape_parametrization` を使う）。仮定：m ≠ 0 -/
theorem split_shape (m : ℝ) (hm : m ≠ 0) (q : Fin 2 → Fin 2 → ℝ) (hq : Pos2 q)
    (hd : det2 q = det2 ![![1, 0], ![0, m ^ 2]]) :
    ∃ β θ : ℝ, 0 ≤ β ∧ q 0 0 = cosh (2 * β) + sinh (2 * β) * cos (2 * θ) ∧
      q 1 1 = m ^ 2 * (cosh (2 * β) - sinh (2 * β) * cos (2 * θ)) ∧
      q 0 1 = m * (sinh (2 * β) * sin (2 * θ)) ∧ q 1 0 = m * (sinh (2 * β) * sin (2 * θ)) := by
  obtain ⟨hs, h0, hD⟩ := (pos2_iff _).1 hq
  have hd' : q 0 0 * q 1 1 - q 0 1 * q 1 0 = 1 * m ^ 2 - 0 * 0 := hd
  rw [← hs] at hd'
  have hm2 : 0 < m ^ 2 := by positivity
  have c1 : m ^ 2 * (q 1 1 / m ^ 2) = q 1 1 := mul_div_cancel₀ _ hm2.ne'
  have c2 : m * (q 0 1 / m) = q 0 1 := mul_div_cancel₀ _ hm
  have h1 : 0 < q 1 1 := by
    have h2 := sq_nonneg (q 0 1)
    have : 0 < q 0 0 * q 1 1 := by
      have e : q 0 0 * q 1 1 = m ^ 2 + q 0 1 ^ 2 := by linear_combination hd'
      rw [e]; positivity
    exact (mul_pos_iff_of_pos_left h0).1 this
  have hdet : q 0 0 * (q 1 1 / m ^ 2) - (q 0 1 / m) ^ 2 = 1 := by
    refine mul_left_cancel₀ hm2.ne' ?_
    generalize q 1 1 / m ^ 2 = A at c1
    generalize q 0 1 / m = B at c2
    linear_combination hd' + q 0 0 * c1 - (m * B + q 0 1) * c2
  obtain ⟨β, θ, hβ, e1, e2, e3⟩ :=
    CFT.XV24Assembly.xv24_shape_parametrization _ _ _ h0 (div_pos h1 hm2) hdet
  refine ⟨β, θ, hβ, e1, ?_, ?_, ?_⟩
  · rw [← e2, c1]
  · rw [← e3, c2]
  · rw [← e3, c2, hs]

end CFT.NullSplit
