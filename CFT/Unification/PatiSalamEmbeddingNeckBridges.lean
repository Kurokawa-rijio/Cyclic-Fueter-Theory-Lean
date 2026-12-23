/-
  楕円体変形の可換子の特徴付けと電荷の決定、標準埋め込みにおける
  α′ 項を含む場の方程式と α′ 項のない方程式の同値、首の
  W モードのスケーリング次元の一般パラメータでの分類

  * diag(ρ, ρ, ρ, ρ, 1, …, 1)（ρ ≠ 1）と可換であることは、
    R⁴ 側と R⁶ 側をまたぐ成分がすべて 0 であることと同値である。
    電荷 Q = T₃L + a·T₃R + b·(B − L) については、ν_L の中性だけ
    では b = 1/2 しか決まらず a は自由であり、ν^c の中性だけでは
    b = a しか決まらない。二つの中性条件を合わせると a = 1、
    b = 1/2 が一意に決まり、16 個の重みの電荷の表は一世代の表に
    一致する。
  * Euclid の断面のスピン接続 Ω ∈ so(4) を標準埋め込み
    A = ι(Ω) でゲージ場に入れると、計量・ディラトン・H の
    Bianchi 恒等式の方程式に現れる α′ 項は恒等的に消え、
    H の項を含むゲージ場の方程式は Ω 自身の方程式と同値になる。
    したがって α′ 項を含む四つの方程式の系は、α′ 項のない
    三つの方程式と Ω のゲージ方程式の連言と同値である。
    埋め込んだ接続も反対称性を保つ。
  * 無次元質量 μ に対して、実のスケーリング次元
    α(α − 1) = μ が存在するのは μ ≥ −1/4 のときに限る。
    μ = −1/4 − s² の形では複素の次元は Δ = 1/2 ± is の二つに
    限る。首の W モードでは、線形化した方程式を AdS₂ の質量の
    形に読む同定のもとで μ = −1 となり、次元は
    Δ = 1/2 ± i√3/2 で、実部は 1/2、二つは相異なる。
-/
import CFT.Unification.ClaimAssemblyVIIVIII
import CFT.Unification.SO10ChargeUniqueness
import CFT.Unification.EYMInitialData

namespace CFT.PatiSalamEmbeddingNeck

/-! ### 楕円体変形の可換子と一世代の電荷 -/

/-- 種類：組立て定理（楕円体変形と可換な行列の特徴付け）。
    強さ：10 × 10 行列に対する代数的な主張。可換な直交行列の群が
    SO(4) × SO(6) であること、SO(6) ≅ SU(4) および
    SO(4) ≅ SU(2) × SU(2) の同定は入力とする。
    仮定：ρ ≠ 1。
    結論：X が diag(ρ, ρ, ρ, ρ, 1, …, 1) と可換であるのは、
    添字が 4 未満と 4 以上に分かれる成分 X i j がすべて 0 で
    あるときに限る。 -/
theorem vii8_commute_iff_cross_block_zero (ρ : ℝ) (hρ : ρ ≠ 1)
    (X : Matrix (Fin 10) (Fin 10) ℝ) :
    Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1) * X
        = X * Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1)
      ↔ ∀ i j : Fin 10,
          (i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) → X i j = 0 := by
  constructor
  · intro h
    exact CFT.AssemblyVIIVIII.ellipsoid_cross_block_zero ρ hρ X h
  · intro h
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    show (if i.val < 4 then ρ else 1) * X i j
        = X i j * (if j.val < 4 then ρ else 1)
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [if_pos hi, if_pos hj]; ring
    · rw [h i j (Or.inl ⟨hi, le_of_not_lt hj⟩)]; simp
    · rw [h i j (Or.inr ⟨le_of_not_lt hi, hj⟩)]; simp
    · rw [if_neg hi, if_neg hj]; ring

/-- 種類：必要性の定理（一つの中性条件では電荷の係数は決まらない）。
    強さ：Q = T₃L + a·T₃R + b·(B − L) という形の電荷に対する
    代数的な主張。ν_L と ν^c が中性であること自体は物理の入力
    とする。
    仮定：なし（a は任意の有理数）。
    結論：b = 1/2 なら a の値によらず Q a b ν_L = 0 であり、
    b = a/2 なら a の値によらず Q a b ν^c = 0 である。すなわち
    どちらの
    中性条件も単独では係数 a を決めない。 -/
theorem vii8_one_neutrality_not_enough :
    (∀ a : ℚ, CFT.Charge.Q a (1 / 2) CFT.Charge.nuL = 0)
      ∧ ∀ a : ℚ, CFT.Charge.Q a (a / 2) CFT.Charge.nuc = 0 := by
  constructor <;> intro a <;>
    simp [CFT.Charge.Q, CFT.Charge.T3L, CFT.Charge.T3R, CFT.Charge.BL,
      CFT.Charge.nuL, CFT.Charge.nuc] <;> ring

/-- 種類：組立て定理（対称性の破れの形と一世代の電荷の決定）。
    強さ：物理的な電荷が Q = T₃L + a·T₃R + b·(B − L) の形で
    書けること、ν_L と ν^c の中性、16 個の重みが一世代の粒子に
    対応することの同定は入力とする。その入力のもとで、係数の
    一意性と電荷の表までを示す。
    仮定：ρ ≠ 1、X が diag(ρ, ρ, ρ, ρ, 1, …, 1) と可換である
    こと、Qphys が上記の形の電荷に等しいこと、二つの中性条件。
    結論：X のまたぐ成分はすべて 0、a = 1、b = 1/2、すべての
    重み e で 6·Qphys e = 3e₃ − (e₀ + e₁ + e₂)、16 個の重みの
    電荷の表は一世代の表と並べ替えを除いて一致する。 -/
theorem vii8_pati_salam_generation_assembly (ρ : ℝ) (hρ : ρ ≠ 1)
    (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX : Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1) * X
      = X * Matrix.diagonal (fun i : Fin 10 => if i.val < 4 then ρ else 1))
    (a b : ℚ) (Qphys : (Fin 5 → ℚ) → ℚ)
    (hQ : ∀ e, Qphys e = CFT.Charge.Q a b e)
    (hneut : CFT.Charge.Q a b CFT.Charge.nuL = 0
      ∧ CFT.Charge.Q a b CFT.Charge.nuc = 0) :
    (∀ i j : Fin 10,
        (i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) → X i j = 0)
      ∧ a = 1 ∧ b = 1 / 2
      ∧ (∀ e, 6 * Qphys e = 3 * e 3 - (e 0 + e 1 + e 2))
      ∧ (CFT.SO10.signs.map CFT.SO10.charges).Perm CFT.SO10.oneGeneration := by
  obtain ⟨hab, hb⟩ := (CFT.Charge.charge_unique a b).mp hneut
  obtain ⟨hformula, hperm⟩ := CFT.Charge.generation_from_neutrality a b hneut
  refine ⟨(vii8_commute_iff_cross_block_zero ρ hρ X).mp hX, hab, hb, ?_, hperm⟩
  intro e
  rw [hQ e]
  exact hformula e

/-! ### 標準埋め込みと α′ 項を含む場の方程式 -/

section Embedding

variable {R : Type*} [CommRing R] [Algebra ℚ R]
  (d : Fin 4 → Derivation ℚ R R)
variable {m : Type*} [Fintype m] [DecidableEq m]

set_option linter.unusedSectionVars false

open Matrix

/-- 種類：組立て定理（標準埋め込みにおける α′ 項を含む方程式系と
    α′ 項のない方程式系の同値）。
    強さ：四つの場の方程式が、α′ 項のない部分 G0・D0・H0 と
    係数 cα を持つ α′ 項の和の形に書けること、埋め込む接続が
    Euclid の断面のスピン接続 Ω ∈ so(4) であること、Ω の
    ゲージ方程式が低次の方程式から従うことは入力とする。
    ヘテロティック作用の形そのものの導出は含めない。
    仮定：Ω の各成分が反対称であること。
    結論：α′ 項を含む計量・ディラトン・H の Bianchi・ゲージ場の
    四つの方程式がすべて成り立つのは、G0 = 0、D0 = 0、H0 = 0 と
    Ω 自身のゲージ方程式が成り立ち、埋め込んだ接続 ι(Ω) も
    反対称であるときに限る。 -/
theorem viii2_standard_embedding_eom_iff
    (g gi : Fin 4 → Fin 4 → R)
    (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R)
    (h : Fin 4 → Fin 4 → Fin 4 → R) (cα : R)
    (Ω : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (hΩ : ∀ a, (Ω a)ᵀ = -Ω a)
    (G0 : Fin 4 → Fin 4 → R) (D0 : R)
    (H0 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → R) :
    ((∀ μ ν, G0 μ ν
        + cα * (CFT.EmbeddingEOM.stress d g gi
            (fun a => CFT.Embedding.iota (m := m) (Ω a)) μ ν
          - CFT.EmbeddingEOM.stress d g gi Ω μ ν) = 0)
      ∧ (D0 + cα * (CFT.Embedding.sqDensity d gi
            (fun a => CFT.Embedding.iota (m := m) (Ω a))
          - CFT.Embedding.sqDensity d gi Ω) = 0)
      ∧ (∀ μ ν ρ σ, H0 μ ν ρ σ
          + cα * ((CFT.Embedding.curv d
                (fun a => CFT.Embedding.iota (m := m) (Ω a)) μ ν
              * CFT.Embedding.curv d
                (fun a => CFT.Embedding.iota (m := m) (Ω a)) ρ σ).trace
            - (CFT.Embedding.curv d Ω μ ν
              * CFT.Embedding.curv d Ω ρ σ).trace) = 0)
      ∧ ∀ ν, CFT.FixGauge.ymOpH d w h
          (fun a => CFT.Embedding.iota (m := m) (Ω a)) ν = 0)
    ↔ ((∀ μ ν, G0 μ ν = 0) ∧ D0 = 0
      ∧ (∀ μ ν ρ σ, H0 μ ν ρ σ = 0)
      ∧ (∀ ν, CFT.FixGauge.ymOpH d w h Ω ν = 0)
      ∧ ∀ a, (CFT.Embedding.iota (m := m) (Ω a))ᵀ
          = -CFT.Embedding.iota (m := m) (Ω a)) := by
  obtain ⟨hmetric, hdil, hbianchi, -⟩ :=
    CFT.EmbeddingEOM.all_alpha_terms_vanish (m := m) d g gi w cα Ω
  have hgauge : ∀ ν, CFT.FixGauge.ymOpH d w h
        (fun a => CFT.Embedding.iota (m := m) (Ω a)) ν = 0
      ↔ CFT.FixGauge.ymOpH d w h Ω ν = 0 :=
    fun ν => CFT.FixGauge.ymH_embed_iff (m := m) d w h Ω ν
  have hanti : ∀ a, (CFT.Embedding.iota (m := m) (Ω a))ᵀ
      = -CFT.Embedding.iota (m := m) (Ω a) :=
    fun a => CFT.FixGauge.iota_antisymm (m := m) (Ω a) (hΩ a)
  constructor
  · rintro ⟨hG, hD, hH, hA⟩
    refine ⟨fun μ ν => by simpa [hmetric μ ν] using hG μ ν,
      by simpa [hdil] using hD,
      fun μ ν ρ σ => by simpa [hbianchi μ ν ρ σ] using hH μ ν ρ σ,
      fun ν => (hgauge ν).mp (hA ν), hanti⟩
  · rintro ⟨hG, hD, hH, hA, -⟩
    refine ⟨fun μ ν => by simpa [hmetric μ ν] using hG μ ν,
      by simpa [hdil] using hD,
      fun μ ν ρ σ => by simpa [hbianchi μ ν ρ σ] using hH μ ν ρ σ,
      fun ν => (hgauge ν).mpr (hA ν)⟩

end Embedding

/-! ### 首の W モードのスケーリング次元 -/

/-- 種類：分類定理（実のスケーリング次元が存在する無次元質量の範囲）。
    強さ：関係 α(α − 1) = μ に対する代数的な主張。μ が AdS₂ の
    無次元質量 m²ℓ² であることの同定は入力とする。
    仮定：なし（μ は任意の実数）。
    結論：実数 α で α(α − 1) = μ をみたすものが存在するのは
    −1/4 ≤ μ のときに限る。すなわち BF 限界 −1/4 が実の次元の
    存在の境界である。 -/
theorem ix15_real_dimension_iff (μ : ℝ) :
    (∃ α : ℝ, α * (α - 1) = μ) ↔ -(1 / 4 : ℝ) ≤ μ := by
  constructor
  · rintro ⟨α, hα⟩
    have hsq : 0 ≤ (α - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  · intro hμ
    refine ⟨1 / 2 + Real.sqrt (μ + 1 / 4), ?_⟩
    have hsqrt : (Real.sqrt (μ + 1 / 4)) ^ 2 = μ + 1 / 4 :=
      Real.sq_sqrt (by linarith)
    nlinarith [hsqrt]

/-- 種類：分類定理（BF 限界を下回る無次元質量の複素の次元の完全な列挙）。
    強さ：関係 Δ(Δ − 1) = −1/4 − s² に対する代数的な主張。
    −1/4 − s² が無次元質量であることの同定は入力とする。
    仮定：なし（s は任意の実数、Δ は任意の複素数）。
    結論：Δ(Δ − 1) = −1/4 − s² であるのは Δ = 1/2 + is または
    Δ = 1/2 − is のときに限る。 -/
theorem ix15_complex_dimension_classification (s : ℝ) (Δ : ℂ) :
    Δ * (Δ - 1) = ((-1 / 4 - s ^ 2 : ℝ) : ℂ)
      ↔ Δ = 1 / 2 + Complex.I * (s : ℂ)
        ∨ Δ = 1 / 2 - Complex.I * (s : ℂ) := by
  have key : Δ * (Δ - 1) = ((-1 / 4 - s ^ 2 : ℝ) : ℂ)
      ↔ (Δ - 1 / 2) ^ 2 = (Complex.I * (s : ℂ)) ^ 2 := by
    constructor <;> intro h
    · push_cast at h
      linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq
    · push_cast
      linear_combination h + (s : ℂ) ^ 2 * Complex.I_sq
  rw [key, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-- 種類：組立て定理（首の W モードの無次元質量と次元の分類）。
    強さ：無次元質量 μ が非線形項 W(1 − W²) の W = 0 での傾きの
    符号を変えたものに等しいという、線形化した方程式を AdS₂ の
    質量の形に読む同定のもとでの主張。その同定自体の導出と
    1 ループ行列式の計算は入力とする。
    仮定：μ = −(W(1 − W²) の W = 0 での微分)。
    結論：μ = −1 < −1/4 で、実の次元は存在せず、複素の次元は
    Δ = 1/2 ± i√3/2 の二つに限られ、二つは相異なり、どちらも
    実部は 1/2 である。 -/
theorem ix15_neck_dimension_assembly (μ : ℝ)
    (hid : μ = -deriv (fun W : ℝ => W * (1 - W ^ 2)) 0) :
    μ = -1 ∧ μ < -(1 / 4 : ℝ)
      ∧ (¬ ∃ α : ℝ, α * (α - 1) = μ)
      ∧ (∀ Δ : ℂ, Δ * (Δ - 1) = (μ : ℂ)
          ↔ Δ = 1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2
            ∨ Δ = 1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)
      ∧ (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2
          ≠ 1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2)
      ∧ (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2).re = 1 / 2
      ∧ (1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2).re = 1 / 2 := by
  have hμ : μ = -1 := by
    rw [hid, CFT.EYM.neck_W_slope.deriv]
  refine ⟨hμ, by rw [hμ]; norm_num, ?_, ?_, ?_, by simp, by simp⟩
  · rw [ix15_real_dimension_iff, hμ]; norm_num
  · intro Δ
    have hclass := ix15_complex_dimension_classification (Real.sqrt 3 / 2) Δ
    have hval : ((-1 / 4 - (Real.sqrt 3 / 2) ^ 2 : ℝ) : ℂ) = (μ : ℂ) := by
      rw [hμ]
      congr 1
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, h3]; norm_num
      linarith [hsq]
    rw [← hval]
    refine hclass.trans ?_
    constructor <;> rintro (h | h)
    · left; rw [h]; push_cast; ring
    · right; rw [h]; push_cast; ring
    · left; rw [h]; push_cast; ring
    · right; rw [h]; push_cast; ring
  · intro h
    have hzero : Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hzero with hI | hsqrt
    · exact Complex.I_ne_zero hI
    · have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have : Real.sqrt 3 = 0 := by exact_mod_cast hsqrt
      linarith

end CFT.PatiSalamEmbeddingNeck
