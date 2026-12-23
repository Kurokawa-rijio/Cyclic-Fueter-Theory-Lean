/-
  断面の形の表示の完全性と、丸さ・ずれ・拘束・回転する首の組立て

  面積を変えない断面の形は、対称で正定値、行列式が 1 の
  2 次行列として与える。そのような行列はすべて楕円率 β ≥ 0 と
  向き θ で
    [[cosh 2β + sinh 2β cos 2θ, sinh 2β sin 2θ],
     [sinh 2β sin 2θ, cosh 2β − sinh 2β cos 2θ]]
  と書けることを示し、行列式・ずれ・跡の公式とつなぐ。
  形が丸いことと β = 0 の同値、ずれが消える条件、拘束における
  形とゲージ場の変化の符号と等号条件、丸くない回転する首の
  面積が下限より真に大きいことも取り出す。

  ここでは、2+2 分解そのもの、Raychaudhuri の式から拘束の形が
  出ること、回転する首の存在、軸対称でない断面に対する剛性は
  扱わない。それらは仮定として残るか、この組立ての外にある。
-/
import CFT.Spherical.ClaimAssemblyXV19To28
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

open Real

namespace CFT.XV24Assembly

/-- 種類：組立て定理（面積を変えない形の表示の完全性）。
    強さ：対称行列 `[[p, s], [s, t]]` が `p > 0`、`t > 0`、
    `pt − s² = 1` をみたす範囲の主張である。2+2 分解から
    断面の形がこのような行列になることは含まない。
    仮定：`0 < p`、`0 < t`、`p * t - s ^ 2 = 1`。
    結論：`β ≥ 0` と `θ` が存在して、三つの成分が楕円率と
    向きの式に一致する -/
theorem xv24_shape_parametrization (p t s : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hdet : p * t - s ^ 2 = 1) :
    ∃ β θ : ℝ, 0 ≤ β
      ∧ p = cosh (2 * β) + sinh (2 * β) * cos (2 * θ)
      ∧ t = cosh (2 * β) - sinh (2 * β) * cos (2 * θ)
      ∧ s = sinh (2 * β) * sin (2 * θ) := by
  set C := (p + t) / 2 with hCdef
  set D := (p - t) / 2 with hDdef
  have hCpos : 0 < C := by rw [hCdef]; linarith
  have hCD : C ^ 2 - D ^ 2 = 1 + s ^ 2 := by
    rw [hCdef, hDdef]
    linear_combination hdet
  have hC1 : 1 ≤ C := by
    have hsq : (1 : ℝ) ^ 2 ≤ C ^ 2 := by
      nlinarith [hCD, sq_nonneg D, sq_nonneg s]
    exact le_of_pow_le_pow_left₀ (by norm_num) hCpos.le hsq
  set u := Real.sqrt (C ^ 2 - 1) with hudef
  have hu2 : u ^ 2 = D ^ 2 + s ^ 2 := by
    rw [hudef, Real.sq_sqrt (by nlinarith [hC1, hCpos])]
    linarith [hCD]
  have hunonneg : 0 ≤ u := Real.sqrt_nonneg _
  -- 楕円率 β は cosh 2β = C、sinh 2β = u で決める
  set β := Real.log (C + u) / 2 with hβdef
  have hCu : 0 < C + u := by linarith
  have hβnonneg : 0 ≤ β := by
    rw [hβdef]
    have h1 : (1 : ℝ) ≤ C + u := by linarith
    have h2 : 0 ≤ Real.log (C + u) := Real.log_nonneg h1
    linarith
  have hexp : Real.exp (2 * β) = C + u := by
    rw [hβdef]
    have h : 2 * (Real.log (C + u) / 2) = Real.log (C + u) := by ring
    rw [h, Real.exp_log hCu]
  have hprod : (C + u) * (C - u) = 1 := by
    have h : (C + u) * (C - u) = C ^ 2 - u ^ 2 := by ring
    rw [h, hu2]
    linarith [hCD]
  have hexpneg : Real.exp (-(2 * β)) = C - u := by
    rw [Real.exp_neg, hexp]
    exact inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
  have hcosh : cosh (2 * β) = C := by
    rw [Real.cosh_eq, hexp, hexpneg]
    ring
  have hsinh : sinh (2 * β) = u := by
    rw [Real.sinh_eq, hexp, hexpneg]
    ring
  -- 向き θ は cos 2θ = D / u、sin 2θ = s / u で決める
  obtain ⟨φ, hcosφ, hsinφ⟩ :
      ∃ φ : ℝ, u * cos φ = D ∧ u * sin φ = s := by
    rcases eq_or_lt_of_le hunonneg with hu0 | hu0
    · have hD0 : D = 0 := by
        have h : D ^ 2 = 0 := by
          nlinarith [hu2, hu0, sq_nonneg s]
        exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
      have hs0 : s = 0 := by
        have h : s ^ 2 = 0 := by
          nlinarith [hu2, hu0, sq_nonneg D]
        exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
      exact ⟨0, by rw [← hu0, hD0]; ring, by rw [← hu0, hs0]; ring⟩
    · have hx2 : (D / u) ^ 2 ≤ 1 := by
        rw [div_pow]
        exact div_le_one_of_le₀ (by nlinarith [hu2, sq_nonneg s])
          (sq_nonneg u)
      have hxabs : |D / u| ≤ 1 := by
        have h := abs_le_of_sq_le_sq (a := D / u) (b := 1)
          (by simpa using hx2) (by norm_num)
        exact h
      obtain ⟨hx1, hx2'⟩ := abs_le.mp hxabs
      have hsin : sin (arccos (D / u)) = |s / u| := by
        rw [Real.sin_arccos]
        have h : 1 - (D / u) ^ 2 = (s / u) ^ 2 := by
          have hnum : u ^ 2 - D ^ 2 = s ^ 2 := by linarith [hu2]
          calc 1 - (D / u) ^ 2 = (u ^ 2 - D ^ 2) / u ^ 2 := by
                field_simp
            _ = (s / u) ^ 2 := by rw [hnum, div_pow]
        rw [h, Real.sqrt_sq_eq_abs]
      rcases le_or_lt 0 s with hs | hs
      · refine ⟨arccos (D / u), ?_, ?_⟩
        · rw [Real.cos_arccos hx1 hx2']
          exact mul_div_cancel₀ D (ne_of_gt hu0)
        · rw [hsin, abs_of_nonneg (div_nonneg hs hu0.le)]
          exact mul_div_cancel₀ s (ne_of_gt hu0)
      · refine ⟨-arccos (D / u), ?_, ?_⟩
        · rw [Real.cos_neg, Real.cos_arccos hx1 hx2']
          exact mul_div_cancel₀ D (ne_of_gt hu0)
        · rw [Real.sin_neg, hsin,
            abs_of_neg (div_neg_of_neg_of_pos hs hu0), neg_neg]
          exact mul_div_cancel₀ s (ne_of_gt hu0)
  refine ⟨β, φ / 2, hβnonneg, ?_, ?_, ?_⟩
  · have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2, hcosh, hsinh]
    have hp' : p = C + D := by rw [hCdef, hDdef]; ring
    rw [hp', ← hcosφ]
  · have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2, hcosh, hsinh]
    have ht' : t = C - D := by rw [hCdef, hDdef]; ring
    rw [ht', ← hcosφ]
  · have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2, hsinh, ← hsinφ]

/-- 種類：組立て定理（表示の完全性と行列式・ずれ・跡）。
    強さ：面積を変えない形の行列に対する主張である。
    2+2 分解そのものは含まない。
    仮定：`0 < p`、`0 < t`、`p * t - s ^ 2 = 1`。
    結論：`β ≥ 0` と `θ` が存在して成分が楕円率と向きの式に
    一致し、その式の行列式は `1`、ずれの 2 乗の式は
    `bd² + sinh²(2β) td²`、逆行列と変化率の積の跡の式は
    `0` になる -/
theorem xv24_shape_parametrization_shear_trace (p t s bd td : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hdet : p * t - s ^ 2 = 1) :
    ∃ β θ : ℝ, 0 ≤ β
      ∧ p = cosh (2 * β) + sinh (2 * β) * cos (2 * θ)
      ∧ t = cosh (2 * β) - sinh (2 * β) * cos (2 * θ)
      ∧ s = sinh (2 * β) * sin (2 * θ)
      ∧ (cosh (2 * β) + sinh (2 * β) * cos (2 * θ))
          * (cosh (2 * β) - sinh (2 * β) * cos (2 * θ))
          - (sinh (2 * β) * sin (2 * θ)) ^ 2 = 1
      ∧ -((2 * bd * (sinh (2 * β) + cosh (2 * β) * cos (2 * θ))
              - 2 * td * sinh (2 * β) * sin (2 * θ))
            * (2 * bd * (sinh (2 * β) - cosh (2 * β) * cos (2 * θ))
              + 2 * td * sinh (2 * β) * sin (2 * θ))
            - (2 * bd * cosh (2 * β) * sin (2 * θ)
              + 2 * td * sinh (2 * β) * cos (2 * θ)) ^ 2) / 4
          = bd ^ 2 + sinh (2 * β) ^ 2 * td ^ 2
      ∧ (cosh (2 * β) - sinh (2 * β) * cos (2 * θ))
            * (2 * bd * (sinh (2 * β) + cosh (2 * β) * cos (2 * θ))
              - 2 * td * sinh (2 * β) * sin (2 * θ))
          + (cosh (2 * β) + sinh (2 * β) * cos (2 * θ))
            * (2 * bd * (sinh (2 * β) - cosh (2 * β) * cos (2 * θ))
              + 2 * td * sinh (2 * β) * sin (2 * θ))
          - 2 * (sinh (2 * β) * sin (2 * θ))
            * (2 * bd * cosh (2 * β) * sin (2 * θ)
              + 2 * td * sinh (2 * β) * cos (2 * θ)) = 0 := by
  obtain ⟨β, θ, hβ, hp', ht', hs'⟩ :=
    xv24_shape_parametrization p t s hp ht hdet
  obtain ⟨hdet', hshear⟩ :=
    CFT.ClaimAssemblyXV19.xv24_shape_unimodular_shear β θ bd td
  exact ⟨β, θ, hβ, hp', ht', hs', hdet', hshear,
    CFT.ClaimAssemblyXV19.xv24_shape_trace_free β θ bd td⟩

/-- 種類：小命題（丸い形と楕円率が消えることの同値）。
    強さ：楕円率と向きの式で書かれた形の行列に対する主張である。
    仮定：なし。`β`、`θ` は実数である。
    結論：三つの成分が単位行列に一致するのは `β = 0` のときに
    限られる -/
theorem xv24_round_iff_beta_eq_zero (β θ : ℝ) :
    (cosh (2 * β) + sinh (2 * β) * cos (2 * θ) = 1
      ∧ cosh (2 * β) - sinh (2 * β) * cos (2 * θ) = 1
      ∧ sinh (2 * β) * sin (2 * θ) = 0) ↔ β = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := h
    have hcosh : cosh (2 * β) = 1 := by linarith
    have hsinh2 : sinh (2 * β) ^ 2 = 0 := by
      have h3 := Real.cosh_sq_sub_sinh_sq (2 * β)
      rw [hcosh] at h3
      linarith
    have hsinh : sinh (2 * β) = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsinh2
    have h4 : 2 * β = 0 := Real.sinh_eq_zero.mp hsinh
    linarith
  · intro h
    rw [h]
    simp

/-- 種類：小命題（ずれが消える条件）。
    強さ：ずれの 2 乗の式 `bd² + sinh²(2β) td²` に対する
    主張である。
    仮定：なし。`β`、`bd`、`td` は実数である。
    結論：ずれの 2 乗が消えるのは、楕円率の変化率が消え、
    かつ形が丸いか向きの変化率が消えるときに限られる -/
theorem xv24_shear_eq_zero_iff (β bd td : ℝ) :
    bd ^ 2 + sinh (2 * β) ^ 2 * td ^ 2 = 0
      ↔ bd = 0 ∧ (β = 0 ∨ td = 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg bd)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp h
    have hbd : bd = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    refine ⟨hbd, ?_⟩
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      have hsinh : sinh (2 * β) = 0 :=
        (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h3
      have h4 : 2 * β = 0 := Real.sinh_eq_zero.mp hsinh
      linarith
    · right
      exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h3
  · intro h
    obtain ⟨hbd, hβ | htd⟩ := h
    · rw [hbd, hβ]
      simp
    · rw [hbd, htd]
      ring

/-- 種類：組立て定理（拘束における符号と等号条件）。
    強さ：拘束の式が形の変化とゲージ場の変化の 2 乗の和を
    含む形で与えられた上での主張である。Raychaudhuri の式から
    拘束のこの形が出ることは含まない。
    仮定：`0 < r`、`ℓ ≠ 0`、拘束
    `r_uu − ω_u r_u + (r(β_u² + sinh²(2β)θ_u²) + 2ℓ²W_u²/r) = 0`。
    結論：`r_uu − ω_u r_u ≤ 0` であり、等号は形とゲージ場の
    変化がともに消えるときに限られる -/
theorem xv24_focusing_sign_and_equality (r ru ruu w β bu tu Wu l : ℝ)
    (hr : 0 < r) (hl : l ≠ 0)
    (hC : ruu - w * ru
      + (r * (bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2)
        + 2 * l ^ 2 * Wu ^ 2 / r) = 0) :
    ruu - w * ru ≤ 0
      ∧ (ruu - w * ru = 0 ↔ bu = 0 ∧ sinh (2 * β) * tu = 0 ∧ Wu = 0) := by
  refine ⟨CFT.GEN.gen_focusing r ru ruu w (sinh (2 * β)) bu tu Wu l hr hC,
    ⟨fun heq => CFT.ClaimAssemblyXV19.xv24_focusing_equality
      r ru ruu w β bu tu Wu l hr hl hC heq, ?_⟩⟩
  intro h
  obtain ⟨hbu, htu, hWu⟩ := h
  have hshape : bu ^ 2 + sinh (2 * β) ^ 2 * tu ^ 2 = 0 := by
    rw [hbu]
    have h2 : (sinh (2 * β) * tu) ^ 2 = 0 := by rw [htu]; ring
    rw [mul_pow] at h2
    linarith [h2]
  rw [hshape, hWu] at hC
  simpa using hC

/-- 種類：組立て定理（丸くない回転する首の面積）。
    強さ：面積の公式 `4π(M² + a²)` と極限条件 `M² = a² + Q²`
    が与えられた上での主張である。回転する首の存在、軸対称で
    ない断面に対する剛性は含まない。
    仮定：`M² = a² + Q²`。
    結論：面積は `4πQ²` 以上で、等号は `a = 0` のときに限られ、
    `a ≠ 0` なら面積は下限より真に大きい -/
theorem xv24_kn_area_minimum_and_strict (a Q M : ℝ)
    (h : M ^ 2 = a ^ 2 + Q ^ 2) :
    4 * π * Q ^ 2 ≤ 4 * π * (M ^ 2 + a ^ 2)
      ∧ (4 * π * (M ^ 2 + a ^ 2) = 4 * π * Q ^ 2 ↔ a = 0)
      ∧ (a ≠ 0 → 4 * π * Q ^ 2 < 4 * π * (M ^ 2 + a ^ 2)) := by
  obtain ⟨hle, heq⟩ :=
    CFT.ClaimAssemblyXV19.xv24_kn_area_minimum a Q M h
  refine ⟨hle, heq, fun ha => ?_⟩
  exact lt_of_le_of_ne hle (fun h' => ha (heq.mp h'.symm))

end CFT.XV24Assembly
