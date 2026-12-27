/-
  IX.14 の段 4′：首と永遠のブラックホールを、一つの曲面 −Y₁² − Y₂² + Y₃² = −1 の中で見る（長さの単位 ℓ）。

  * `neck_embed`：Y₁ = sin t、Y₂ = cos t cosh z、Y₃ = cos t sinh z はこの曲面の上にあり、−dY₁² − dY₂² + dY₃² = −dt² + cos²t dz²。
    対称な dilaton B cos t cosh z は B·Y₂。
  * `neck_cover`：0 < cos t（|t| < π/2）の首の座標は、曲面の |Y₁| < 1、Y₂ > 0 の部分をちょうど一度ずつ覆う。
  * `exterior_embed`・`interior_embed`：Y₂ = X、X > 1 の二つの外側 Y₃ = ±√(X² − 1)cosh η、Y₁ = √(X² − 1)sinh η と、
    |X| < 1 の二つの内側 Y₁ = ±√(1 − X²)cosh η、Y₃ = √(1 − X²)sinh η で、計量はどれも −(X² − 1)dη² + dX²/(X² − 1)。
  * `regions`：Y₂ > −1 の点は、左右の外側、未来と過去の内側、地平線 Y₁² = Y₃²（このとき Y₂ = 1）のどれか一つに入る。
    四つの領域は分岐面 Y₁ = Y₃ = 0、Y₂ = 1（首の中心 t = z = 0）で出会う。
  * `neck_meets_all`：首の座標の範囲は、分岐面と四つの領域のすべての点を含む。
  範囲：首の座標が覆うのは曲面の一部で、外側の全体ではない。「永遠のブラックホール」は、この四つの領域をもつ形という意味。
  B > 0 のとき、dilaton は外側で地平線の値 B より大きい。半径は ℓ = 1、2 次元の部分だけ。見出しは `LongNeckHeadline`。
-/
import CFT.Quantum.NeckBlackHole

namespace CFT.NeckBH

open Real Filter Topology

/-- 曲面 −Y₁² − Y₂² + Y₃² = −1（定義） -/
def OnH (Y1 Y2 Y3 : ℝ) : Prop := -Y1 ^ 2 - Y2 ^ 2 + Y3 ^ 2 = -1

/-- 首の埋め込み。曲線 (t(s), z(s)) の速さで計量を比べる -/
theorem neck_embed {t z : ℝ → ℝ} {t1 z1 s : ℝ} (ht : HasDerivAt t t1 s) (hz : HasDerivAt z z1 s) :
    OnH (sin (t s)) (cos (t s) * cosh (z s)) (cos (t s) * sinh (z s)) ∧
    ∃ a b c : ℝ, HasDerivAt (fun v => sin (t v)) a s ∧ HasDerivAt (fun v => cos (t v) * cosh (z v)) b s ∧
      HasDerivAt (fun v => cos (t v) * sinh (z v)) c s ∧ -a ^ 2 - b ^ 2 + c ^ 2 = -t1 ^ 2 + cos (t s) ^ 2 * z1 ^ 2 := by
  have cs := Real.cosh_sq (z s)
  have sc := Real.sin_sq_add_cos_sq (t s)
  refine ⟨?_, _, _, _, ht.sin, ht.cos.mul hz.cosh, ht.cos.mul hz.sinh, ?_⟩
  · unfold OnH
    linear_combination (-(cos (t s)) ^ 2) * cs - sc
  · linear_combination (-(sin (t s) ^ 2 * t1 ^ 2) + cos (t s) ^ 2 * z1 ^ 2) * cs - t1 ^ 2 * sc

/-- 首の座標は |Y₁| < 1、Y₂ > 0 をちょうど一度ずつ覆う -/
theorem neck_cover {Y1 Y2 Y3 : ℝ} (h : OnH Y1 Y2 Y3) (h1 : |Y1| < 1) (h2 : 0 < Y2) :
    ∃! p : ℝ × ℝ, (-(π / 2) < p.1 ∧ p.1 < π / 2) ∧ sin p.1 = Y1 ∧ cos p.1 * cosh p.2 = Y2 ∧ cos p.1 * sinh p.2 = Y3 := by
  obtain ⟨a, b⟩ := abs_lt.mp h1
  have r : 0 < 1 - Y1 ^ 2 := by nlinarith
  have c : cos (arcsin Y1) = √(1 - Y1 ^ 2) := Real.cos_arcsin Y1
  have cp : 0 < √(1 - Y1 ^ 2) := Real.sqrt_pos.mpr r
  have cq : √(1 - Y1 ^ 2) ^ 2 = 1 - Y1 ^ 2 := Real.sq_sqrt r.le
  have k : 1 + (Y3 / √(1 - Y1 ^ 2)) ^ 2 = (Y2 / √(1 - Y1 ^ 2)) ^ 2 := by
    unfold OnH at h
    rw [div_pow, div_pow, cq]
    field_simp
    linear_combination h
  refine ⟨(arcsin Y1, arsinh (Y3 / √(1 - Y1 ^ 2))), ⟨⟨Real.neg_pi_div_two_lt_arcsin.mpr a, Real.arcsin_lt_pi_div_two.mpr b⟩, Real.sin_arcsin a.le b.le, ?_, ?_⟩, ?_⟩
  · show cos (arcsin Y1) * cosh (arsinh (Y3 / √(1 - Y1 ^ 2))) = Y2
    rw [c, Real.cosh_arsinh, k, Real.sqrt_sq (div_pos h2 cp).le, mul_div_cancel₀ _ cp.ne']
  · show cos (arcsin Y1) * sinh (arsinh (Y3 / √(1 - Y1 ^ 2))) = Y3
    rw [c, Real.sinh_arsinh, mul_div_cancel₀ _ cp.ne']
  · rintro ⟨t, z⟩ ⟨⟨t1, t2⟩, e1, -, e3⟩
    have ht : t = arcsin Y1 := by
      have e1' : sin t = Y1 := e1
      rw [← e1', Real.arcsin_sin t1.le t2.le]
    have hz : z = arsinh (Y3 / √(1 - Y1 ^ 2)) := by
      have e3' : cos t * sinh z = Y3 := e3
      rw [ht, c] at e3'
      rw [← e3', mul_div_cancel_left₀ _ cp.ne', Real.arsinh_sinh]
    rw [ht, hz]

/-- 二つの外側（s = 1、−1） -/
theorem exterior_embed {X η : ℝ → ℝ} {X1 η1 s : ℝ} (e : ℝ) (he : e ^ 2 = 1) (hX : HasDerivAt X X1 s) (hη : HasDerivAt η η1 s) (h : 1 < X s) :
    OnH (√(X s ^ 2 - 1) * sinh (η s)) (X s) (e * (√(X s ^ 2 - 1) * cosh (η s))) ∧
    ∃ a c : ℝ, HasDerivAt (fun v => √(X v ^ 2 - 1) * sinh (η v)) a s ∧ HasDerivAt (fun v => e * (√(X v ^ 2 - 1) * cosh (η v))) c s ∧
      -a ^ 2 - X1 ^ 2 + c ^ 2 = -(X s ^ 2 - 1) * η1 ^ 2 + X1 ^ 2 / (X s ^ 2 - 1) := by
  have p : 0 < X s ^ 2 - 1 := by nlinarith
  have q : √(X s ^ 2 - 1) ^ 2 = X s ^ 2 - 1 := Real.sq_sqrt p.le
  have q0 : √(X s ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr p).ne'
  have cs := Real.cosh_sq (η s)
  have d : HasDerivAt (fun v => √(X v ^ 2 - 1)) (X s * X1 / √(X s ^ 2 - 1)) s := by
    refine (((hX.pow 2).sub_const 1).sqrt p.ne').congr_deriv ?_
    push_cast
    field_simp
    ring
  refine ⟨?_, _, _, d.mul hη.sinh, (d.mul hη.cosh).const_mul e, ?_⟩
  · unfold OnH
    linear_combination (√(X s ^ 2 - 1) ^ 2 * cosh (η s) ^ 2) * he + √(X s ^ 2 - 1) ^ 2 * cs + q
  · have w : (X s * X1 / √(X s ^ 2 - 1)) ^ 2 - X1 ^ 2 = X1 ^ 2 / (X s ^ 2 - 1) := by
      rw [div_pow, q]
      have := p.ne'
      field_simp
      ring
    linear_combination ((X s * X1 / √(X s ^ 2 - 1) * cosh (η s) + √(X s ^ 2 - 1) * (sinh (η s) * η1)) ^ 2) * he
      + ((X s * X1 / √(X s ^ 2 - 1)) ^ 2 - √(X s ^ 2 - 1) ^ 2 * η1 ^ 2) * cs + w - η1 ^ 2 * q

/-- 二つの内側（e = 1、−1） -/
theorem interior_embed {X η : ℝ → ℝ} {X1 η1 s : ℝ} (e : ℝ) (he : e ^ 2 = 1) (hX : HasDerivAt X X1 s) (hη : HasDerivAt η η1 s) (h : |X s| < 1) :
    OnH (e * (√(1 - X s ^ 2) * cosh (η s))) (X s) (√(1 - X s ^ 2) * sinh (η s)) ∧
    ∃ a c : ℝ, HasDerivAt (fun v => e * (√(1 - X v ^ 2) * cosh (η v))) a s ∧ HasDerivAt (fun v => √(1 - X v ^ 2) * sinh (η v)) c s ∧
      -a ^ 2 - X1 ^ 2 + c ^ 2 = -(X s ^ 2 - 1) * η1 ^ 2 + X1 ^ 2 / (X s ^ 2 - 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have p : 0 < 1 - X s ^ 2 := by nlinarith
  have q : √(1 - X s ^ 2) ^ 2 = 1 - X s ^ 2 := Real.sq_sqrt p.le
  have q0 : √(1 - X s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr p).ne'
  have cs := Real.cosh_sq (η s)
  have d : HasDerivAt (fun v => √(1 - X v ^ 2)) (-(X s * X1) / √(1 - X s ^ 2)) s := by
    refine (((hX.pow 2).const_sub 1).sqrt p.ne').congr_deriv ?_
    push_cast
    field_simp
    ring
  refine ⟨?_, _, _, (d.mul hη.cosh).const_mul e, d.mul hη.sinh, ?_⟩
  · unfold OnH
    linear_combination (-(√(1 - X s ^ 2) ^ 2 * cosh (η s) ^ 2)) * he - √(1 - X s ^ 2) ^ 2 * cs - q
  · have w : (-(X s * X1) / √(1 - X s ^ 2)) ^ 2 + X1 ^ 2 = -(X1 ^ 2 / (X s ^ 2 - 1)) := by
      rw [div_pow, q]
      have := p.ne'
      have p2 : X s ^ 2 - 1 ≠ 0 := by linarith
      field_simp
      ring
    linear_combination (-((-(X s * X1) / √(1 - X s ^ 2) * cosh (η s) + √(1 - X s ^ 2) * (sinh (η s) * η1)) ^ 2)) * he
      + (-((-(X s * X1) / √(1 - X s ^ 2)) ^ 2) + √(1 - X s ^ 2) ^ 2 * η1 ^ 2) * cs - w + η1 ^ 2 * q

/-- 四つの領域と地平線 -/
theorem regions {Y1 Y2 Y3 : ℝ} (h : OnH Y1 Y2 Y3) (h2 : -1 < Y2) :
    (1 < Y2 ∧ 0 < Y3 ∧ ∃ η, Y1 = √(Y2 ^ 2 - 1) * sinh η ∧ Y3 = √(Y2 ^ 2 - 1) * cosh η) ∨
    (1 < Y2 ∧ Y3 < 0 ∧ ∃ η, Y1 = √(Y2 ^ 2 - 1) * sinh η ∧ Y3 = -(√(Y2 ^ 2 - 1) * cosh η)) ∨
    (|Y2| < 1 ∧ 0 < Y1 ∧ ∃ η, Y1 = √(1 - Y2 ^ 2) * cosh η ∧ Y3 = √(1 - Y2 ^ 2) * sinh η) ∨
    (|Y2| < 1 ∧ Y1 < 0 ∧ ∃ η, Y1 = -(√(1 - Y2 ^ 2) * cosh η) ∧ Y3 = √(1 - Y2 ^ 2) * sinh η) ∨
    (Y2 = 1 ∧ Y1 ^ 2 = Y3 ^ 2) := by
  unfold OnH at h
  have key : ∀ {R a b : ℝ}, 0 < R → b ^ 2 = R ^ 2 + a ^ 2 → 0 < b → a = R * sinh (arsinh (a / R)) ∧ b = R * cosh (arsinh (a / R)) := by
    intro R a b hR e hb
    have q : 1 + (a / R) ^ 2 = (b / R) ^ 2 := by
      have := hR.ne'
      field_simp
      linear_combination -e
    rw [Real.sinh_arsinh, Real.cosh_arsinh, q, Real.sqrt_sq (div_pos hb hR).le, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne']
    exact ⟨rfl, rfl⟩
  rcases lt_trichotomy Y2 1 with lt | eq | gt
  · have a : |Y2| < 1 := abs_lt.mpr ⟨h2, lt⟩
    have p : 0 < 1 - Y2 ^ 2 := by nlinarith
    have R := Real.sqrt_pos.mpr p
    have q := Real.sq_sqrt p.le
    have n : Y1 ≠ 0 := fun h0 => by rw [h0] at h; nlinarith [sq_nonneg Y3]
    rcases lt_or_gt_of_ne n with neg | pos
    · obtain ⟨e1, e2⟩ := key (a := Y3) (b := -Y1) R (by rw [q]; linear_combination -h) (by linarith)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, neg, _, by linarith, e1⟩)))
    · obtain ⟨e1, e2⟩ := key (a := Y3) (b := Y1) R (by rw [q]; linear_combination -h) pos
      exact Or.inr (Or.inr (Or.inl ⟨a, pos, _, e2, e1⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨eq, ?_⟩)))
    rw [eq] at h
    linear_combination -h
  · have p : 0 < Y2 ^ 2 - 1 := by nlinarith
    have R := Real.sqrt_pos.mpr p
    have q := Real.sq_sqrt p.le
    have n : Y3 ≠ 0 := fun h0 => by rw [h0] at h; nlinarith [sq_nonneg Y1]
    rcases lt_or_gt_of_ne n with neg | pos
    · obtain ⟨e1, e2⟩ := key (a := Y1) (b := -Y3) R (by rw [q]; linear_combination h) (by linarith)
      exact Or.inr (Or.inl ⟨gt, neg, _, e1, by linarith⟩)
    · obtain ⟨e1, e2⟩ := key (a := Y1) (b := Y3) R (by rw [q]; linear_combination h) pos
      exact Or.inl ⟨gt, pos, _, e1, e2⟩

/-- 首の座標の中に、分岐面と四つの領域の点がある（t = z = 0、(0, ±1)、(±1, 0)） -/
theorem neck_meets_all :
    (sin 0 = 0 ∧ cos 0 * cosh 0 = 1 ∧ cos 0 * sinh 0 = 0) ∧
    (1 < cos 0 * cosh 1 ∧ 0 < cos 0 * sinh 1) ∧ (1 < cos 0 * cosh (-1) ∧ cos 0 * sinh (-1) < 0) ∧
    (|cos 1 * cosh 0| < 1 ∧ 0 < sin 1) ∧ (|cos (-1) * cosh 0| < 1 ∧ sin (-1) < 0) := by
  have s1 : 0 < sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have c1 : 1 < cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have p := Real.two_le_pi
  have t1 : 0 < sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
  have a : |cos 1| < 1 := by
    have := Real.sin_sq_add_cos_sq 1
    exact abs_lt_one_iff_mul_self_lt_one.mpr (by nlinarith)
  refine ⟨by simp, ⟨by simpa using c1, by simpa using s1⟩, ⟨by simpa using c1, by simpa using s1⟩, ⟨by simpa using a, t1⟩, ⟨by simpa using a, by simpa using t1⟩⟩

end CFT.NeckBH
