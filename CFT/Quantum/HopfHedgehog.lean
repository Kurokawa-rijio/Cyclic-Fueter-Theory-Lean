/-
  IX.34 の 6 段目:はりねずみ n̂ = x̂ の次数 1、SU(2)/U(1) = S²、次数と磁荷

    * gen_bij:gen は、開いた正方形 0 < x, y < 1 から S²∖{i} への 1 対 1 の対応。縁では i(gen_isSq.out)、
      全体で連続(gen_isSq.cont)なので、正方形の縁を 1 点につぶしたものは S² と読める
    * mapDeg:基点 i を保つ連続な f : S² → S² の次数を、f∘gen の次数と定める
    * hedgehog_deg:はりねずみ(恒等写像 n̂ = x̂)の次数は 1(degLoop_gen の言いかえ。S² を 1 回覆うことは
      gen_bij と gen_integral)
    * gen_integral:(1/4π)∫∫ n̂·(∂_x n̂ × ∂_y n̂) = 1(n̂ = gen の滑らかな式)
    * hopf_surj, hopf_fiber:h(q) = q i q⁻¹ は S³ から S² の上への写像で、h(q) = h(q') ⇔ q' = q e^{−iθ}。
      S³ = SU(2) と見れば、集合として SU(2)/U(1) = S²
    * cov_const, curv_eq:A_v = −(1/2) g ∂_v g は g を共変的に一定に保ち(∂_v g + [A_v, g] = 0)、曲率は
      F_xy = −(1/2) (g·(∂_x g × ∂_y g)) g
    * degLoop_integral, degLoop_flux:π₂(S²) の類の次数を、積分と磁束で書いたもの(C² 級のとき)
    * flux_eq:∫∫ ⟨g, F_xy⟩ dy dx = −2πk(k は次数)
    * gen_flux:はりねずみの磁束は −2π

  磁荷の読み方:su(2) の生成元を g/2 の向きにとると、F_xy の成分は 2⟨g, F_xy⟩ で、全体の磁束は −4πk。
  単位の磁荷を 4π とすれば、磁荷は −k(符号は A の符号の約束による)。

  断り:
    * mapDeg は基点を保つ写像に対して定めた。基点を保たない写像の自由なホモトピーは扱わない。合成での積も述べていない
    * 正方形の縁を 1 点につぶす同一視には gen を使う(向きを逆にした同一視では次数の符号が変わる)。
      商空間との同相(縁をつぶした正方形、SU(2)/U(1))は、定理としては述べていない
    * 磁束は、正方形に引き戻した g と、A_v = −(1/2) g ∂_v g についてのもの(g を一定に保つ接続は、ほかに
      A_v + a_v g の自由度がある)。3 次元の場としての単極子の解、Yang–Mills 方程式は扱わない
    * 積分と磁束の式は、g が ℝ² 全体で C² 級で S² に値をとる式で書けるとき。どの類にもそのような代表があることは
      述べていない
-/
import CFT.Quantum.PiTwoSphere
import CFT.Quantum.HopfDegreeIntegral

namespace CFT.HopfDeg

open Quaternion Set MeasureTheory
open scoped RealInnerProductSpace Topology unitInterval Topology.Homotopy

/-! ### gen は正方形の縁を 1 点につぶす -/

/-- gen の滑らかな式(平面全体) -/
noncomputable def genS (z : ℝ × ℝ) : ℍ[ℝ] := gp z.1 z.2 * qi * star (gp z.1 z.2)

theorem inv_eq_star {q : ℍ[ℝ]} (h : ‖q‖ = 1) : q⁻¹ = star q := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]; simp

/-- 右から e^{−iθ} をかけても、q i q⁻¹ は変わらない -/
theorem conj_em (a : ℍ[ℝ]) (θ : ℝ) : a * em θ * qi * (a * em θ)⁻¹ = a * qi * a⁻¹ := by
  have h0 := ne_zero_of_norm (em_norm θ)
  calc a * em θ * qi * (a * em θ)⁻¹ = a * (em θ * qi) * ((em θ)⁻¹ * a⁻¹) := by
        rw [mul_inv_rev, mul_assoc a]
    _ = a * qi * (em θ * (em θ)⁻¹) * a⁻¹ := by rw [em_comm]; simp only [mul_assoc]
    _ = a * qi * a⁻¹ := by rw [mul_inv_cancel₀ h0, mul_one]

theorem genS_comp (x y : ℝ) : genS (x, y) = ⟨0,
    1 - 2 * (Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) ^ 2,
    2 * Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * y) * Real.sin (Real.pi * y),
    2 * Real.cos (Real.pi * x) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)⟩ := by
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * x)
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * y)
  unfold genS gp qi
  ext
  · simp; ring
  · simp
    linear_combination h1 + Real.sin (Real.pi * x) ^ 2 * h2
  · simp; ring
  · simp; ring

/-- 正方形の上で gen = genS -/
theorem gen_eq (x y : ℝ) : gen x y = genS (pj x, pj y) := by
  have h : gq x y * qi * (gq x y)⁻¹ = gp (pj x) (pj y) * qi * star (gp (pj x) (pj y)) := by
    rw [gq, conj_em, inv_eq_star (gp_norm _ _)]
  exact h

theorem genS_sphere (z : ℝ × ℝ) : IsS2 (genS z) := by
  have h := conj_sphere (gp_norm z.1 z.2)
  rwa [inv_eq_star (gp_norm _ _)] at h

theorem genS_contDiff : ContDiff ℝ 2 genS := by
  have c1 : ContDiff ℝ 2 fun z : ℝ × ℝ => Real.pi * z.1 := contDiff_const.mul contDiff_fst
  have c2 : ContDiff ℝ 2 fun z : ℝ × ℝ => Real.pi * z.2 := contDiff_const.mul contDiff_snd
  have h : ContDiff ℝ 2 fun z : ℝ × ℝ => gp z.1 z.2 := by
    have e : (fun z : ℝ × ℝ => gp z.1 z.2) = fun z => Real.cos (Real.pi * z.1) • (1 : ℍ[ℝ])
        + (-(Real.sin (Real.pi * z.1) * Real.cos (Real.pi * z.2))) • qi
        + (-(Real.sin (Real.pi * z.1) * Real.sin (Real.pi * z.2))) • qj := by
      funext z; unfold gp qi qj; ext <;> simp
    rw [e]
    exact ((c1.cos.smul contDiff_const).add ((c1.sin.mul c2.cos).neg.smul contDiff_const)).add
      ((c1.sin.mul c2.sin).neg.smul contDiff_const)
  have hs : ContDiff ℝ 2 fun z : ℝ × ℝ => star (gp z.1 z.2) := by
    have e : (fun z : ℝ × ℝ => star (gp z.1 z.2)) = fun z => Real.cos (Real.pi * z.1) • (1 : ℍ[ℝ])
        + (Real.sin (Real.pi * z.1) * Real.cos (Real.pi * z.2)) • qi
        + (Real.sin (Real.pi * z.1) * Real.sin (Real.pi * z.2)) • qj := by
      funext z; unfold gp qi qj; ext <;> simp
    rw [e]
    exact ((c1.cos.smul contDiff_const).add ((c1.sin.mul c2.cos).smul contDiff_const)).add
      ((c1.sin.mul c2.sin).smul contDiff_const)
  exact (h.mul contDiff_const).mul hs

/-- 0 と π の間で cot は 1 対 1 -/
theorem angle_inj {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi)
    (h : Real.cos a * Real.sin b = Real.cos b * Real.sin a) : a = b := by
  have h1 : Real.sin (b - a) = 0 := by rw [Real.sin_sub]; linarith
  have h2 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])).mp h1
  linarith

theorem pi_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Real.pi * x ∈ Ioo 0 Real.pi := by
  have := Real.pi_pos
  exact ⟨mul_pos this hx.1, by nlinarith [hx.2]⟩

theorem genS_inj {z w : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (h : genS z = genS w) : z = w := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := w
  have S := Real.sin_pos_of_mem_Ioo (pi_mem hz.1)
  have s := Real.sin_pos_of_mem_Ioo (pi_mem hz.2)
  have S' := Real.sin_pos_of_mem_Ioo (pi_mem hw.1)
  have s' := Real.sin_pos_of_mem_Ioo (pi_mem hw.2)
  rw [genS_comp, genS_comp] at h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only at h1 h2 h3 S s S' s'
  generalize hSx : Real.sin (Real.pi * x) = a at *
  generalize hSy : Real.sin (Real.pi * y) = b at *
  generalize hSx' : Real.sin (Real.pi * x') = a' at *
  generalize hSy' : Real.sin (Real.pi * y') = b' at *
  have hab : a * b = a' * b' := by
    have h4 : (a * b) ^ 2 = (a' * b') ^ 2 := by linarith
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h4
  have ey : Real.pi * y = Real.pi * y' := by
    refine angle_inj (pi_mem hz.2) (pi_mem hw.2) ?_
    rw [hSy, hSy']
    have h5 : (a * b) ^ 2 * (Real.cos (Real.pi * y) * b') = (a * b) ^ 2 * (Real.cos (Real.pi * y') * b) := by
      calc (a * b) ^ 2 * (Real.cos (Real.pi * y) * b')
          = (2 * a ^ 2 * Real.cos (Real.pi * y) * b) * (b * b') / 2 := by ring
        _ = (2 * a' ^ 2 * Real.cos (Real.pi * y') * b') * (b * b') / 2 := by rw [h2]
        _ = (a' * b') ^ 2 * (Real.cos (Real.pi * y') * b) := by ring
        _ = _ := by rw [← hab]
    exact mul_left_cancel₀ (by positivity) h5
  have hy : y = y' := mul_left_cancel₀ Real.pi_ne_zero ey
  have hb : b = b' := by rw [← hSy, ← hSy', ey]
  have ha : a = a' := by rw [← hb] at hab; exact mul_right_cancel₀ s.ne' hab
  have ex : Real.pi * x = Real.pi * x' := by
    refine angle_inj (pi_mem hz.1) (pi_mem hw.1) ?_
    rw [hSx, hSx', ← ha]
    rw [← ha, ← hb] at h3
    have h6 : 2 * a * b * Real.cos (Real.pi * x) = 2 * a * b * Real.cos (Real.pi * x') := by linarith
    rw [mul_left_cancel₀ (by positivity) h6]
  exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero ex) hy

theorem genS_ne {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : genS z ≠ qi := by
  obtain ⟨x, y⟩ := z
  have S := Real.sin_pos_of_mem_Ioo (pi_mem hz.1)
  have s := Real.sin_pos_of_mem_Ioo (pi_mem hz.2)
  intro h
  rw [genS_comp] at h
  have h1 := congrArg QuaternionAlgebra.imI h
  simp only [qi] at h1 S s
  have : 0 < (Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) ^ 2 := by positivity
  linarith

/-- cos と sin の値から (0, 1) の点を作る -/
theorem exists_angle01 {c s : ℝ} (hs : 0 < s) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, Real.cos (Real.pi * x) = c ∧ Real.sin (Real.pi * x) = s := by
  have hp := Real.pi_pos
  have h1 : -1 < c := by nlinarith
  have h2 : c < 1 := by nlinarith
  refine ⟨Real.arccos c / Real.pi, ⟨div_pos (Real.arccos_pos.mpr h2) hp, ?_⟩, ?_, ?_⟩
  · rw [div_lt_one hp]
    refine lt_of_le_of_ne (Real.arccos_le_pi c) fun h3 => ?_
    exact absurd (Real.arccos_eq_pi.mp h3) (not_le.mpr h1)
  · rw [mul_div_cancel₀ _ hp.ne', Real.cos_arccos h1.le h2.le]
  · rw [mul_div_cancel₀ _ hp.ne', Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith,
      Real.sqrt_sq hs.le]

theorem genS_surj {v : ℍ[ℝ]} (hv : IsS2 v) (hne : v ≠ qi) :
    ∃ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, genS z = v := by
  obtain ⟨h0, h1⟩ := (sphere_iff v).mp hv
  have hn := Quaternion.normSq_eq_norm_mul_self v
  rw [Quaternion.normSq_def', h0, h1] at hn
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only at h0 hn
  subst h0
  have hA : 0 < 1 - v1 := by
    by_contra hc
    push_neg at hc
    have h3 : v1 = 1 := by nlinarith [sq_nonneg v2, sq_nonneg v3]
    subst h3
    have h4 : v2 = 0 := by nlinarith [sq_nonneg v2, sq_nonneg v3]
    have h5 : v3 = 0 := by nlinarith [sq_nonneg v2, sq_nonneg v3]
    subst h4; subst h5
    exact hne rfl
  -- r² = v2² + (1 − v1)²、m² = 2(1 − v1) = v3² + r²
  have hr2 : 0 < v2 ^ 2 + (1 - v1) ^ 2 := by positivity
  have hr := Real.sqrt_pos.mpr hr2
  have hrs := Real.sq_sqrt hr2.le
  have hm := Real.sqrt_pos.mpr (show 0 < 2 * (1 - v1) by linarith)
  have hms := Real.sq_sqrt (show 0 ≤ 2 * (1 - v1) by linarith)
  set r := Real.sqrt (v2 ^ 2 + (1 - v1) ^ 2)
  set m := Real.sqrt (2 * (1 - v1))
  have hmr : m ^ 2 = v3 ^ 2 + r ^ 2 := by rw [hms, hrs]; linarith
  obtain ⟨y, hy, cy, sy⟩ := exists_angle01 (c := v2 / r) (s := (1 - v1) / r) (by positivity) (by
    rw [div_pow, div_pow, ← add_div, hrs, div_self hr2.ne'])
  obtain ⟨x, hx, cx, sx⟩ := exists_angle01 (c := v3 / m) (s := r / m) (by positivity) (by
    rw [div_pow, div_pow, ← add_div, ← hmr, div_self (by positivity)])
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [genS_comp, cx, sx, cy, sy]
  ext
  · rfl
  · show 1 - 2 * (r / m * ((1 - v1) / r)) ^ 2 = v1
    have e : r / m * ((1 - v1) / r) = (1 - v1) / m := by field_simp; ring
    rw [e, div_pow, hms]; field_simp; ring
  · show 2 * (r / m) ^ 2 * (v2 / r) * ((1 - v1) / r) = v2
    have e : 2 * (r / m) ^ 2 * (v2 / r) * ((1 - v1) / r) = 2 * v2 * (1 - v1) / m ^ 2 := by field_simp; ring
    rw [e, hms]; field_simp; ring
  · show 2 * (v3 / m) * (r / m) * ((1 - v1) / r) = v3
    have e : 2 * (v3 / m) * (r / m) * ((1 - v1) / r) = 2 * v3 * (1 - v1) / m ^ 2 := by field_simp; ring
    rw [e, hms]; field_simp; ring

/-- **正方形の縁を 1 点につぶすと S²** -/
theorem gen_bij : BijOn (fun z : ℝ × ℝ => gen z.1 z.2) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    {v | IsS2 v ∧ v ≠ qi} := by
  have e : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, gen z.1 z.2 = genS z := fun z hz => by
    rw [gen_eq, pj_of_mem (Ioo_subset_Icc_self hz.1), pj_of_mem (Ioo_subset_Icc_self hz.2)]
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun v hv => ?_⟩
  · show IsS2 (gen z.1 z.2) ∧ gen z.1 z.2 ≠ qi
    rw [e z hz]; exact ⟨genS_sphere z, genS_ne hz⟩
  · refine genS_inj hz hw ?_
    rw [← e z hz, ← e w hw]; exact h
  · obtain ⟨z, hz, h⟩ := genS_surj hv.1 hv.2
    exact ⟨z, hz, (e z hz).trans h⟩

/-! ### S² から S² への写像の次数と、はりねずみ -/

/-- 縁つき写像に f を続けたもの -/
def compLoop (f : C(S2, S2)) (hf : f bp = bp) (p : Ω^ (Fin 2) S2 bp) : Ω^ (Fin 2) S2 bp :=
  ⟨f.comp p.1, fun t ht => (congrArg f (p.2 t ht)).trans hf⟩

/-- 基点を保つ f : S² → S² の次数 -/
noncomputable def mapDeg (f : C(S2, S2)) (hf : f bp = bp) : ℤ := degLoop (compLoop f hf genLoop)

/-- **はりねずみ n̂ = x̂ の次数は 1** -/
theorem hedgehog_deg : mapDeg (ContinuousMap.id S2) rfl = 1 := degLoop_gen

/-- **はりねずみの次数の積分は 1** -/
theorem gen_integral :
    1 / (4 * Real.pi) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens genS (x, y) = 1 := by
  have hp := Real.pi_pos
  obtain ⟨k, hk, h⟩ := degree_integral genS_contDiff genS_sphere fun t ht => by
    have e : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → genS (x, y) = gen x y := by
      intro x y hx hy
      rw [gen_eq, pj_of_mem hx, pj_of_mem hy]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(e _ _ h0 ht).trans (gen_isSq.out _ _ (Or.inl le_rfl)),
      (e _ _ h1 ht).trans (gen_isSq.out _ _ (Or.inr (Or.inl le_rfl))),
      (e _ _ ht h0).trans (gen_isSq.out _ _ (Or.inr (Or.inr (Or.inl le_rfl)))),
      (e _ _ ht h1).trans (gen_isSq.out _ _ (Or.inr (Or.inr (Or.inr le_rfl))))⟩
  have e : (fun x y => genS (pj x, pj y)) = gen := by funext x y; exact (gen_eq x y).symm
  rw [e] at hk
  have hk1 := deg_unique gen_isSq hk gen_deg
  rw [h, hk1]; push_cast; field_simp

/-! ### SU(2)/U(1) = S² -/

/-- ホップ写像 -/
noncomputable def hopf (q : ℍ[ℝ]) : ℍ[ℝ] := q * qi * q⁻¹

/-- ホップ写像は S² の上への写像 -/
theorem hopf_surj {v : ℍ[ℝ]} (hv : IsS2 v) : ∃ q, ‖q‖ = 1 ∧ hopf q = v := by
  by_cases h : v = qi
  · exact ⟨1, norm_one, by rw [hopf, one_mul, inv_one, mul_one, h]⟩
  · obtain ⟨z, -, hz⟩ := genS_surj hv h
    exact ⟨gp z.1 z.2, gp_norm _ _, by rw [hopf, inv_eq_star (gp_norm _ _)]; exact hz⟩

/-- ホップ写像のファイバーは U(1) の剰余類 -/
theorem hopf_fiber {q q' : ℍ[ℝ]} (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) :
    hopf q = hopf q' ↔ ∃ θ : ℝ, q' = q * em θ := by
  have h0 := ne_zero_of_norm hq
  have h0' := ne_zero_of_norm hq'
  constructor
  · intro h
    have hc : q⁻¹ * q' * qi = qi * (q⁻¹ * q') := by
      have h1 : q' * qi = q * qi * q⁻¹ * q' := by
        have h2 : hopf q' * q' = q' * qi := by
          rw [hopf, mul_assoc, inv_mul_cancel₀ h0', mul_one]
        rw [← h2, ← h]; rfl
      rw [mul_assoc, h1]
      calc q⁻¹ * (q * qi * q⁻¹ * q') = (q⁻¹ * q) * qi * (q⁻¹ * q') := by simp only [mul_assoc]
        _ = _ := by rw [inv_mul_cancel₀ h0, one_mul]
    have hn : ‖q⁻¹ * q'‖ = 1 := by rw [norm_mul, norm_inv, hq, hq', inv_one, one_mul]
    have h3 := Complex.abs_mul_exp_arg_mul_I (toC (q⁻¹ * q'))
    rw [← Complex.norm_eq_abs, toC_norm hc hn, Complex.ofReal_one, one_mul] at h3
    refine ⟨Complex.arg (toC (q⁻¹ * q')), ?_⟩
    rw [← eq_em_of_toC hc h3.symm, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · rintro ⟨θ, rfl⟩
    exact (conj_em q θ).symm

/-! ### 次数と磁荷 -/

section flux

variable {g : ℝ × ℝ → ℍ[ℝ]}

/-- g を共変的に一定に保つ接続 A_v = −(1/2) g ∂_v g -/
noncomputable def conA (g : ℝ × ℝ → ℍ[ℝ]) (v z : ℝ × ℝ) : ℍ[ℝ] :=
  (-(1 / 2) : ℝ) • (g z * fderiv ℝ g z v)

/-- 曲率 F_xy = ∂_x A_y − ∂_y A_x + [A_x, A_y] -/
noncomputable def curvA (g : ℝ × ℝ → ℍ[ℝ]) (z : ℝ × ℝ) : ℍ[ℝ] :=
  fderiv ℝ (conA g (0, 1)) z (1, 0) - fderiv ℝ (conA g (1, 0)) z (0, 1)
    + (conA g (1, 0) z * conA g (0, 1) z - conA g (0, 1) z * conA g (1, 0) z)

theorem deriv_anti (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z)) (z v : ℝ × ℝ) :
    fderiv ℝ g z v * g z + g z * fderiv ℝ g z v = 0 := by
  have dg : DifferentiableAt ℝ g z := hg.contDiffAt.differentiableAt (by norm_num)
  have h : HasFDerivAt (fun w => g w * g w) _ z := dg.hasFDerivAt.mul' dg.hasFDerivAt
  have h1 : (fun w => g w * g w) = fun _ => (-1 : ℍ[ℝ]) := funext fun w => hS w
  rw [h1] at h
  have h2 := congrArg (fun L => L v) (h.unique (hasFDerivAt_const _ _))
  simp at h2
  rw [add_comm]; exact h2

/-- g は共変的に一定 -/
theorem cov_const (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z)) (z v : ℝ × ℝ) :
    fderiv ℝ g z v + (conA g v z * g z - g z * conA g v z) = 0 := by
  have h := deriv_anti hg hS z v
  have h1 : g z * g z = -1 := hS z
  have e1 : g z * fderiv ℝ g z v * g z = fderiv ℝ g z v := by
    have h2 : fderiv ℝ g z v * g z = -(g z * fderiv ℝ g z v) := eq_neg_of_add_eq_zero_left h
    rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1]; simp
  have e2 : g z * (g z * fderiv ℝ g z v) = -fderiv ℝ g z v := by rw [← mul_assoc, h1]; simp
  unfold conA
  rw [smul_mul_assoc, mul_smul_comm, e1, e2]
  module

/-- g に直交する純虚の a, b の交換子は g の向き -/
theorem comm_eq {u a b : ℍ[ℝ]} (hu : u * u = -1) (ha : a * u + u * a = 0) (hb : b * u + u * b = 0)
    (ha0 : a.re = 0) (hb0 : b.re = 0) : a * b - b * a = (2 * triple u a b) • u := by
  obtain ⟨h0, h1⟩ := (sphere_iff u).mp hu
  have hn := Quaternion.normSq_eq_norm_mul_self u
  rw [Quaternion.normSq_def', h0, h1] at hn
  have oa : a.imI * u.imI + a.imJ * u.imJ + a.imK * u.imK = 0 := by
    have := congrArg QuaternionAlgebra.re ha
    simp [ha0, h0] at this; linarith
  have ob : b.imI * u.imI + b.imJ * u.imJ + b.imK * u.imK = 0 := by
    have := congrArg QuaternionAlgebra.re hb
    simp [hb0, h0] at this; linarith
  unfold triple
  ext
  · simp [ha0, hb0, h0]; ring
  · simp [ha0, hb0]
    linear_combination (-2 * (a.imJ * b.imK - a.imK * b.imJ)) * hn
      + 2 * (u.imK * a.imJ - u.imJ * a.imK) * ob - 2 * (u.imK * b.imJ - u.imJ * b.imK) * oa
  · simp [ha0, hb0]
    linear_combination (-2 * (a.imK * b.imI - a.imI * b.imK)) * hn
      + 2 * (u.imI * a.imK - u.imK * a.imI) * ob - 2 * (u.imI * b.imK - u.imK * b.imI) * oa
  · simp [ha0, hb0]
    linear_combination (-2 * (a.imI * b.imJ - a.imJ * b.imI)) * hn
      + 2 * (u.imJ * a.imI - u.imI * a.imJ) * ob - 2 * (u.imJ * b.imI - u.imI * b.imJ) * oa

/-- **曲率は g の向きで、大きさは −(1/2) g·(∂_x g × ∂_y g)** -/
theorem curv_eq (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z)) (z : ℝ × ℝ) :
    curvA g z = (-(1 / 2) * dens g z) • g z := by
  have dg : DifferentiableAt ℝ g z := hg.contDiffAt.differentiableAt (by norm_num)
  have dF : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).contDiffAt).differentiableAt (by norm_num)
  have e2 : ∀ v w, fderiv ℝ (conA g v) z w = (-(1 / 2) : ℝ) •
      (fderiv ℝ g z w * fderiv ℝ g z v + g z * fderiv ℝ (fderiv ℝ g) z w v) := by
    intro v w
    have h : HasFDerivAt (fun x => fderiv ℝ g x v) _ z :=
      dF.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have h1 : HasFDerivAt (conA g v) _ z := (dg.hasFDerivAt.mul' h).const_smul (-(1 / 2) : ℝ)
    rw [h1.fderiv]; simp [add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ g) z (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ g) z (0, 1) (1, 0) :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hre : ∀ v, (fderiv ℝ g z v).re = 0 := by
    intro v
    have h1 : (fun w => ⟪(1 : ℍ[ℝ]), g w⟫) = fun _ => (0 : ℝ) := by
      funext w
      rw [inner_eq, ((sphere_iff (g w)).mp (hS w)).1]; simp
    have h2 := fderiv_inner_apply ℝ (differentiableAt_const (1 : ℍ[ℝ])) dg v
    rw [h1] at h2
    simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, inner_zero_left,
      add_zero] at h2
    rw [inner_eq] at h2
    simpa using h2.symm
  set a := fderiv ℝ g z (1, 0) with ha
  set b := fderiv ℝ g z (0, 1) with hb
  have pa := deriv_anti hg hS z (1, 0)
  have pb := deriv_anti hg hS z (0, 1)
  rw [← ha] at pa
  rw [← hb] at pb
  have hu : g z * g z = -1 := hS z
  have hc := comm_eq hu pa pb (hre _) (hre _)
  have s1 : ∀ {p q : ℍ[ℝ]}, p * g z + g z * p = 0 → g z * p * (g z * q) = p * q := by
    intro p q h
    have h2 : p * g z = -(g z * p) := eq_neg_of_add_eq_zero_left h
    calc g z * p * (g z * q) = g z * (p * g z) * q := by simp only [mul_assoc]
      _ = -(g z * g z) * p * q := by rw [h2, mul_neg, ← mul_assoc]; simp only [neg_mul]
      _ = p * q := by rw [hu]; simp
  unfold curvA
  rw [e2, e2, hsymm]
  unfold conA
  rw [smul_mul_smul_comm, smul_mul_smul_comm, s1 pa, s1 pb]
  have hf : (-(1 / 2) : ℝ) • (a * b + g z * fderiv ℝ (fderiv ℝ g) z (0, 1) (1, 0))
      - (-(1 / 2) : ℝ) • (b * a + g z * fderiv ℝ (fderiv ℝ g) z (0, 1) (1, 0))
      + ((-(1 / 2) * -(1 / 2) : ℝ) • (a * b) - (-(1 / 2) * -(1 / 2) : ℝ) • (b * a))
      = (-(1 / 4) : ℝ) • (a * b - b * a) := by module
  rw [hf, hc, smul_smul]
  congr 1
  show -(1 / 4) * (2 * triple (g z) a b) = -(1 / 2) * triple (g z) a b
  ring

/-- **磁束は −2πk**(k は次数) -/
theorem flux_eq (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = qi ∧ g (1, t) = qi ∧ g (t, 0) = qi ∧ g (t, 1) = qi) :
    ∃ k : ℤ, Deg (fun x y => g (pj x, pj y)) k
      ∧ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ⟪g (x, y), curvA g (x, y)⟫ = -(2 * Real.pi * k) := by
  obtain ⟨k, hk, h⟩ := degree_integral hg hS hb
  refine ⟨k, hk, ?_⟩
  have e : ∀ x y : ℝ, ⟪g (x, y), curvA g (x, y)⟫ = -(1 / 2) * dens g (x, y) := by
    intro x y
    rw [curv_eq hg hS, real_inner_smul_right, real_inner_self_eq_norm_sq, (hS _).norm]; ring
  simp only [e, intervalIntegral.integral_const_mul]
  rw [h]; ring

/-- C² 級の式で書ける縁つき写像では、次数は積分に等しい -/
theorem degLoop_integral (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z)) (p : Ω^ (Fin 2) S2 bp)
    (hp : ∀ t : Fin 2 → I, (p t).1 = g ((t 0 : ℝ), (t 1 : ℝ))) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, dens g (x, y) = 4 * Real.pi * degLoop p := by
  have e : toSq p = fun x y => g (pj x, pj y) := by
    funext x y; exact hp (sqPt x y)
  have hb : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → Out x y → g (x, y) = qi := by
    intro x y hx hy ho
    have h := (toSq_isSq p).out x y ho
    rw [e] at h
    have h' : g (pj x, pj y) = qi := h
    rwa [pj_of_mem hx, pj_of_mem hy] at h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨k, hk, h⟩ := degree_integral hg hS fun t ht =>
    ⟨hb _ _ h0 ht (Or.inl le_rfl), hb _ _ h1 ht (Or.inr (Or.inl le_rfl)),
      hb _ _ ht h0 (Or.inr (Or.inr (Or.inl le_rfl))), hb _ _ ht h1 (Or.inr (Or.inr (Or.inr le_rfl)))⟩
  rw [h, degLoop_eq (by rw [e]; exact hk)]

/-- C² 級の式で書ける縁つき写像では、磁束は −2π × 次数 -/
theorem degLoop_flux (hg : ContDiff ℝ 2 g) (hS : ∀ z, IsS2 (g z)) (p : Ω^ (Fin 2) S2 bp)
    (hp : ∀ t : Fin 2 → I, (p t).1 = g ((t 0 : ℝ), (t 1 : ℝ))) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ⟪g (x, y), curvA g (x, y)⟫
      = -(2 * Real.pi * degLoop p) := by
  have e : ∀ x y : ℝ, ⟪g (x, y), curvA g (x, y)⟫ = -(1 / 2) * dens g (x, y) := by
    intro x y
    rw [curv_eq hg hS, real_inner_smul_right, real_inner_self_eq_norm_sq, (hS _).norm]; ring
  simp only [e, intervalIntegral.integral_const_mul]
  rw [degLoop_integral hg hS p hp]; ring

/-- **はりねずみの磁束は −2π** -/
theorem gen_flux :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ⟪genS (x, y), curvA genS (x, y)⟫ = -(2 * Real.pi) := by
  rw [degLoop_flux genS_contDiff genS_sphere genLoop fun t => ?_, degLoop_gen]
  · push_cast; ring
  · show gen (t 0) (t 1) = _
    rw [gen_eq, pj_of_mem (t 0).2, pj_of_mem (t 1).2]

end flux

end CFT.HopfDeg -- IX.34
