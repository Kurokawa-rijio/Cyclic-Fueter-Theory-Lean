/-
  命題帳 QG3b：一様でない場合（球対称）の実条件 Ā = 2Γ(E) − A と「共役 = パリティ × ゲージ」

  球対称な SU(2) 接続を、ハリネズミ・ゲージで三つの成分 (w₁, w₂, a) で表す：
      A_i^a = (1 − w₁) ε_{aij} x_j/χ² + w₂ (δ_{ai}χ² − x_a x_i)/χ³ + a x_a x_i/χ²       （χ = |x|）
  （回転と色の回転を同時に行って不変な su(2) 値 1 形式の一般形。点 x₀ = (0, 0, χ) を固定する回転の
  生成子と可換な 3×3 行列が 3 次元であることから、構造はこの三つに限る（数値で確認）。成分は複素化してよい。）次の三つは数値で確かめた入力で、この段では Lean で導いていない：
  * パリティ x ↦ −x（引き戻し A′_i(x) = −A_i(−x)）は (w₁, w₂, a) ↦ (w₁, −w₂, −a)。
    ε の項は x について奇、残り二つは偶なので符号が分かれる（数値照合で誤差 5e-16）。
  * 一定の角 α のハリネズミ・ゲージ変換 g = exp(α x̂·τ) は (w₁, w₂) を角 α で回し、a は変えない
    （α が χ によると a は α′ だけずれる。数値照合で誤差 5e-10）。
  * 計量 dχ² + R(χ)²dΩ² のハリネズミ三脚場のスピン接続（Γ^a = −½ε^{abc}ω_{bc}）は
    (w₁, w₂, a) = (R′, 0, 0)。パリティで偶の成分だけをもつ（数値照合。`spin_is_witten` の W = r′ と同じ）。
    外曲率 K（球対称なら対角）は三脚場と同じ形で、成分は (0, K_T R, K_χ)。パリティで奇の成分だけをもつ。

  この段で示すこと（成分の代数）
  * パリティの像と、Γ を中心にした折り返し A ↦ 2Γ − A は、w₁ = R′ のときに限り一致する（`parity_eq_reflect_iff`）。
  * 自己双対接続 A = Γ + iK（R′, K_T, K_χ は実）では、複素共役 Ā・パリティの像・折り返し 2Γ − A の三つが
    一様でなくても常に一致する（`selfDual_conj_eq_parity`）。すなわち重力の実条件は球対称なら一般にパリティそのもの
    （ゲージは要らない）。
  * 磁気の成分が R′ からずれた接続（YM 場で W ≠ r′）では、パリティの像と 2Γ − A は磁気の成分で
    ちょうど 2(W − R′) だけ食い違う（`reflect_sub_parity`）。R′ ≠ 0 なら一定の角のゲージを足しても
    食い違いは消せず、一致するのは α ≡ 0 かつ W = R′ のときだけ（`gauge_parity_eq_reflect`）。
    したがって「共役 = パリティ × ゲージ」は、球対称の範囲では W = r′（YM 場 = スピン接続の実部）と同値。
  * 一様な場合は四元数だけで閉じる：パリティは q ↦ q̄、c ↦ 2 − c は共役とゲージ h = q の合成
    （`CFT.GeoRe.parity_gauge`）。
  * 一様な場合（QG3）：A(c) = (R′, (c − 1)R, c − 1) では P(A(c)) = A(2 − c)（`uniform_parity`）で、
    実条件 Ā = 2Γ − A ⇔ Re c = 1（`uniform_reality_iff`）。QG3 の c̄ = 2 − c はこの特別な場合。
  範囲：球対称な成分の代数だけ。R′ = 0（首）では、一定の角 α ≠ 0 のゲージで一致する別の族が残る
  （例：α = π で w₂ = 0）。その物理的な意味はこの段では扱わない。
-/
import Mathlib

namespace CFT.QG3b

open Complex

/-- 球対称な接続の成分 (w₁, w₂, a)（複素化） -/
@[ext]
structure Slots where
  w1 : ℂ
  w2 : ℂ
  a : ℂ

/-- パリティ x ↦ −x の作用 -/
noncomputable def parity (s : Slots) : Slots := ⟨s.w1, -s.w2, -s.a⟩

/-- Γ = (R′, 0, 0) を中心にした折り返し A ↦ 2Γ − A -/
noncomputable def reflect (rp : ℝ) (s : Slots) : Slots := ⟨2 * (rp : ℂ) - s.w1, -s.w2, -s.a⟩

/-- 成分ごとの複素共役（複素化の共役） -/
noncomputable def conjS (s : Slots) : Slots := ⟨(starRingEnd ℂ) s.w1, (starRingEnd ℂ) s.w2, (starRingEnd ℂ) s.a⟩

/-- 一定の角 α のゲージ変換：(w₁, w₂) を回し、a は変えない -/
noncomputable def gauge (α : ℝ) (s : Slots) : Slots :=
  ⟨(Real.cos α : ℂ) * s.w1 + (Real.sin α : ℂ) * s.w2,
   -(Real.sin α : ℂ) * s.w1 + (Real.cos α : ℂ) * s.w2, s.a⟩

/-- 自己双対接続 A = Γ + iK の成分（R′・K_T R・K_χ は実） -/
noncomputable def selfDual (rp k2 ka : ℝ) : Slots := ⟨(rp : ℂ), I * (k2 : ℂ), I * (ka : ℂ)⟩

/-- 【QG3b】パリティの像と折り返しが一致する ⇔ w₁ = R′ -/
theorem parity_eq_reflect_iff (rp : ℝ) (s : Slots) :
    parity s = reflect rp s ↔ s.w1 = rp := by
  constructor
  · intro h
    have h1 := congrArg Slots.w1 h
    simp only [parity, reflect] at h1
    linear_combination (1 / 2 : ℂ) * h1
  · intro h
    ext
    · simp only [parity, reflect]
      rw [h]
      ring
    · rfl
    · rfl

/-- 【QG3b】食い違いは磁気の成分だけで、ちょうど 2(W − R′) -/
theorem reflect_sub_parity (rp : ℝ) (s : Slots) :
    (parity s).w1 - (reflect rp s).w1 = 2 * (s.w1 - rp) ∧
      (parity s).w2 = (reflect rp s).w2 ∧ (parity s).a = (reflect rp s).a := by
  refine ⟨?_, rfl, rfl⟩
  simp only [parity, reflect]
  ring

/-- 【QG3b】自己双対接続 A = Γ + iK では、共役・パリティ・折り返しの三つが一致する（一様でなくてよい） -/
theorem selfDual_conj_eq_parity (rp k2 ka : ℝ) :
    conjS (selfDual rp k2 ka) = reflect rp (selfDual rp k2 ka) ∧
      parity (selfDual rp k2 ka) = reflect rp (selfDual rp k2 ka) := by
  refine ⟨?_, ?_⟩
  · ext
    · simp only [conjS, reflect, selfDual, Complex.conj_ofReal]
      ring
    · simp only [conjS, reflect, selfDual, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    · simp only [conjS, reflect, selfDual, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
  · exact (parity_eq_reflect_iff rp _).mpr rfl

/-- 【QG3b】R′ ≠ 0 なら、一定の角のゲージを足しても、パリティ × ゲージ = 折り返しは α ≡ 0 かつ w₁ = R′ のときだけ -/
theorem gauge_parity_eq_reflect (rp α : ℝ) (hrp : rp ≠ 0) (s : Slots)
    (h : gauge α (parity s) = reflect rp s) :
    Real.cos α = 1 ∧ Real.sin α = 0 ∧ s.w1 = rp := by
  have E1 := congrArg Slots.w1 h
  have E2 := congrArg Slots.w2 h
  simp only [gauge, parity, reflect] at E1 E2
  have hsc : (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq,
      Complex.ofReal_one]
  have hs : (Real.sin α : ℂ) * rp = 0 := by
    linear_combination (-1 / 2 * (Real.sin α : ℂ)) * E1 + (-1 / 2 * (1 + (Real.cos α : ℂ))) * E2
      + (-1 / 2 * s.w2) * hsc
  have hc : (1 - (Real.cos α : ℂ)) * rp = 0 := by
    linear_combination (-1 / 2 * (1 - (Real.cos α : ℂ))) * E1 + (-1 / 2 * (Real.sin α : ℂ)) * E2
      + (-1 / 2 * s.w1) * hsc
  have hrp' : (rp : ℂ) ≠ 0 := by exact_mod_cast hrp
  have hs0 : (Real.sin α : ℂ) = 0 := (mul_eq_zero.mp hs).resolve_right hrp'
  have hc1 : (Real.cos α : ℂ) = 1 := by
    have := (mul_eq_zero.mp hc).resolve_right hrp'
    linear_combination -this
  refine ⟨by exact_mod_cast hc1, by exact_mod_cast hs0, ?_⟩
  rw [hs0, hc1] at E1
  linear_combination (1 / 2 : ℂ) * E1

/-- 一様な族 A(c) = Γ + (c − 1)·(0, R, 1) -/
noncomputable def uniformA (rp r : ℝ) (c : ℂ) : Slots := ⟨(rp : ℂ), (c - 1) * (r : ℂ), c - 1⟩

/-- 【QG3b】一様な場合：パリティは c ↦ 2 − c -/
theorem uniform_parity (rp r : ℝ) (c : ℂ) : parity (uniformA rp r c) = uniformA rp r (2 - c) := by
  ext
  · rfl
  · simp only [parity, uniformA]
    ring
  · simp only [parity, uniformA]
    ring

/-- 【QG3b】一様な場合：実条件 Ā = 2Γ − A ⇔ Re c = 1（QG3 の c̄ = 2 − c） -/
theorem uniform_reality_iff (rp r : ℝ) (c : ℂ) :
    conjS (uniformA rp r c) = reflect rp (uniformA rp r c) ↔ c.re = 1 := by
  constructor
  · intro h
    have ha := congrArg (fun s => (Slots.a s).re) h
    simp only [conjS, reflect, uniformA, map_sub, map_one, Complex.sub_re, Complex.neg_re,
      Complex.conj_re, Complex.one_re] at ha
    linarith
  · intro hre
    have key : (starRingEnd ℂ) (c - 1) = -(c - 1) := by
      apply Complex.ext
      · simp only [map_sub, map_one, Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.one_re]
        rw [hre]
        ring
      · simp only [map_sub, map_one, Complex.sub_im, Complex.neg_im, Complex.conj_im, Complex.one_im]
        ring
    ext
    · simp only [conjS, reflect, uniformA, Complex.conj_ofReal]
      ring
    · simp only [conjS, reflect, uniformA, map_mul, Complex.conj_ofReal, key]
      ring
    · simp only [conjS, reflect, uniformA]
      exact key

end CFT.QG3b
