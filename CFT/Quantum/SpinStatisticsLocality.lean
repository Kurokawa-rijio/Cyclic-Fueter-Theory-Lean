/-
  スピン統計と局所性：交換の符号が一様であること、局所性
  （空間的に離れた場の交換）と統計の符号が食い違う場合に
  積が消えること、二点関数に対する帰結、および正則性の入力が
  本質的であることを証明する。

  骨格は次の通りである。一次元表現では互換はすべて共役で
  あるため、交換の符号は粒子対によらず一様である。符号を
  ε とすると統計は AB = ε·BA、局所性は AB = BA を与える。
  ε ≠ 1 なら AB = 0 である。したがって半整数スピン
  （ε = -1）の場がボース統計（交換）に従う場合、あるいは
  整数スピンの場がフェルミ統計（反交換）に従う場合、
  空間的に離れた場の積はすべて消える。非零の積が存在する
  場ではこれは矛盾である。

  二点関数 W については、局所性 W(t) = W(-t) と誤った統計
  W(t) = -W(-t)（t ≠ 0 は空間的隔たりの模型）から
  W(t) = 0（t ≠ 0）が従い、W が原点で連続なら W(0) = 0、
  正値性 W(0) = ‖v‖² のもとで v = 0 である。

  範囲の明示：連続性はここでは仮定として置いた正則性の
  入力であり、代数だけからは出ない。実際、原点でのみ 1 を
  取る関数は局所性と誤った統計の両方を満たしながら
  W(0) = 1 ≠ 0 である。相対論的な場の理論では、この正則性は
  スペクトル条件と解析性から供給される段であり、その導出は
  ここでは扱わない。また、スピンと ε = (-1)^{2s} の対応
  そのものは回転の符号の段で与えられる入力として使う。
-/
import Mathlib
import CFT.Geometry.F8SpinStatistics

namespace CFT.SpinStatisticsLocality

open Equiv

/-! ## 交換の符号の一様性 -/

/-- 一次元表現では、異なる二つの互換の値は等しい。
    互換はすべて共役であり、値の側は可換だからである。
    交換の符号が粒子対ごとに混ざることはない。 -/
theorem exchange_sign_uniform {α : Type*} [DecidableEq α] (φ : Perm α →* ℝ)
    {i j k l : α} (hij : i ≠ j) (hkl : k ≠ l) :
    φ (swap i j) = φ (swap k l) :=
  isConj_iff_eq.mp (φ.map_isConj (Perm.isConj_swap hij hkl))

/-- 互換の値の二乗は 1 である。 -/
theorem exchange_sign_sq {α : Type*} [DecidableEq α] (φ : Perm α →* ℝ) (i j : α) :
    (φ (swap i j)) ^ 2 = 1 := by
  rw [pow_two, ← φ.map_mul, swap_mul_self, φ.map_one]

/-- 互換の値は 1 か -1 のいずれかである。 -/
theorem exchange_sign_eq_one_or_neg_one {α : Type*} [DecidableEq α] (φ : Perm α →* ℝ)
    (i j : α) : φ (swap i j) = 1 ∨ φ (swap i j) = -1 :=
  sq_eq_one_iff.mp (exchange_sign_sq φ i j)

/-- 自明な一次元表現は符号 +1 を与える（ボース統計の側）。 -/
theorem exchange_sign_trivial {α : Type*} [DecidableEq α] (i j : α) :
    (1 : Perm α →* ℝ) (swap i j) = 1 := rfl

/-! ## 局所性と統計の食い違い -/

/-- 統計 AB = ε·BA と局所性 AB = BA が両立し ε ≠ 1 なら、
    積 BA は消える。 -/
theorem prod_eq_zero_of_locality_of_statistics {R : Type*} [Ring R]
    [Algebra ℝ R] {A B : R} {ε : ℝ} (hε : ε ≠ 1)
    (hloc : A * B = B * A) (hstat : A * B = ε • (B * A)) :
    B * A = 0 := by
  have h : (1 - ε) • (B * A) = 0 := by
    rw [sub_smul, one_smul, ← hstat, hloc, sub_self]
  rcases smul_eq_zero.mp h with h1 | h2
  · exact absurd (sub_eq_zero.mp h1).symm hε
  · exact h2

/-- 同じ仮定のもとで積 AB も消える。 -/
theorem prod_eq_zero_of_locality_of_statistics' {R : Type*} [Ring R]
    [Algebra ℝ R] {A B : R} {ε : ℝ} (hε : ε ≠ 1)
    (hloc : A * B = B * A) (hstat : A * B = ε • (B * A)) :
    A * B = 0 := by
  rw [hloc]
  exact prod_eq_zero_of_locality_of_statistics hε hloc hstat

/-- フェルミ統計 ε = -1 と局所性（交換）の食い違い：
    交換し、かつ反交換する二つの場の積は消える。 -/
theorem prod_eq_zero_of_comm_of_anticomm {R : Type*} [Ring R]
    [Algebra ℝ R] {A B : R} (hcomm : A * B = B * A)
    (hanti : A * B = -(B * A)) : A * B = 0 := by
  apply prod_eq_zero_of_locality_of_statistics' (ε := -1) (by norm_num) hcomm
  rw [hanti, neg_one_smul]

/-- 空間的に離れた場の族すべてと食い違う統計を持つ場は、
    その族の各元との積が消える。 -/
theorem prod_family_eq_zero {R ι : Type*} [Ring R] [Algebra ℝ R]
    {A : R} {B : ι → R} {ε : ℝ} (hε : ε ≠ 1)
    (hloc : ∀ i, A * B i = B i * A)
    (hstat : ∀ i, A * B i = ε • (B i * A)) (i : ι) :
    A * B i = 0 :=
  prod_eq_zero_of_locality_of_statistics' hε (hloc i) (hstat i)

/-- 非零の積を持つ場では、局所性と ε ≠ 1 の統計は両立しない。
    誤った統計の排除の代数核である。 -/
theorem wrong_statistics_impossible {R ι : Type*} [Ring R] [Algebra ℝ R]
    {A : R} {B : ι → R} {ε : ℝ} (hε : ε ≠ 1)
    (hloc : ∀ i, A * B i = B i * A)
    (hstat : ∀ i, A * B i = ε • (B i * A))
    (hne : ∃ i, A * B i ≠ 0) : False := by
  obtain ⟨i, hi⟩ := hne
  exact hi (prod_family_eq_zero hε hloc hstat i)

/-- スピン符号 ε = (-1)^m（m = 2s）が -1 の場合（半整数
    スピン）には、局所性とボース統計の両立は非零の積を
    排除する。 -/
theorem half_integer_wrong_statistics {R ι : Type*} [Ring R] [Algebra ℝ R]
    {A : R} {B : ι → R} {m : ℕ} (hm : CFT.F8.spinSign m = -1)
    (hloc : ∀ i, A * B i = B i * A)
    (hstat : ∀ i, A * B i = CFT.F8.spinSign m • (B i * A))
    (hne : ∃ i, A * B i ≠ 0) : False :=
  wrong_statistics_impossible (by rw [hm]; norm_num) hloc hstat hne

/-! ## 正しい組合せは代数的に両立する -/

/-- ボース側：単位元は交換し、積は非零である。 -/
theorem bosonic_example :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 = 1 * 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 ≠ 0 := by
  constructor
  · rfl
  · rw [mul_one]
    exact one_ne_zero

/-- パウリ行列 σx。 -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- パウリ行列 σz。 -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- フェルミ側：σx と σz は反交換する。 -/
theorem fermionic_anticomm : sigmaX * sigmaZ = -(sigmaZ * sigmaX) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- フェルミ側の積は非零である。符号 -1 そのものは代数と
    矛盾せず、排除されるのは局所性との食い違いである。 -/
theorem fermionic_prod_ne_zero : sigmaX * sigmaZ ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- σx と σz は交換しない。局所性を課すと積が消える側の
    例であり、上の消滅定理の仮定が空虚でないことを示す。 -/
theorem fermionic_not_comm : sigmaX * sigmaZ ≠ sigmaZ * sigmaX := by
  intro h
  exact fermionic_prod_ne_zero
    (prod_eq_zero_of_comm_of_anticomm h fermionic_anticomm)

/-! ## 多粒子波動関数と排他 -/

/-- 座標の互換で符号 ε を受ける波動関数は、ε ≠ 1 なら
    二つの座標が一致する配置で消える。ε = -1 の場合が
    パウリ排他の内容である。 -/
theorem wavefunction_vanishes_on_diagonal {ι α : Type*} [DecidableEq ι] {i j : ι}
    {f : (ι → α) → ℂ} {ε : ℂ} (hε : ε ≠ 1)
    (hstat : ∀ x : ι → α, f (x ∘ swap i j) = ε * f x)
    {x : ι → α} (hx : x i = x j) : f x = 0 := by
  have hcomp : x ∘ swap i j = x := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [swap_apply_left, hx]
    · by_cases hk2 : k = j
      · subst hk2; simp [swap_apply_right, hx]
      · simp [swap_apply_of_ne_of_ne hk hk2]
  have h := hstat x
  rw [hcomp] at h
  have h2 : (1 - ε) * f x = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h4
  · exact absurd (sub_eq_zero.mp h3).symm hε
  · exact h4

/-- ε = +1（ボース側）では対角で消えない波動関数が存在する。
    定数関数 1 がその例である。 -/
theorem bosonic_wavefunction_example {ι α : Type*} [DecidableEq ι] (i j : ι) (x₀ : ι → α) :
    (∀ x : ι → α, (fun _ => (1 : ℂ)) (x ∘ swap i j)
      = (1 : ℂ) * (fun _ => (1 : ℂ)) x) ∧ ((fun _ => (1 : ℂ)) : (ι → α) → ℂ) ≠ 0 := by
  constructor
  · intro x; simp
  · intro h
    have := congrFun h x₀
    simp at this

/-! ## 二点関数：局所性・誤った統計・正則性 -/

/-- 二点関数の模型：t ≠ 0 を空間的隔たりとし、局所性は
    W(t) = W(-t)、誤った統計は W(t) = -W(-t) と書く。
    両方が成り立てば W(t) = 0（t ≠ 0）である。 -/
theorem two_point_vanishes {W : ℝ → ℂ}
    (hloc : ∀ t : ℝ, t ≠ 0 → W t = W (-t))
    (hstat : ∀ t : ℝ, t ≠ 0 → W t = -W (-t))
    {t : ℝ} (ht : t ≠ 0) : W t = 0 := by
  have h1 := hloc t ht
  have h2 := hstat t ht
  have h3 : W t = -W t := by
    calc W t = -W (-t) := h2
    _ = -W t := by rw [h1]
  have h4 : (2 : ℂ) * W t = 0 := by
    rw [two_mul]; nth_rewrite 2 [h3]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- 原点での連続性を加えると W(0) = 0 である。 -/
theorem two_point_zero_of_continuous {W : ℝ → ℂ}
    (hloc : ∀ t : ℝ, t ≠ 0 → W t = W (-t))
    (hstat : ∀ t : ℝ, t ≠ 0 → W t = -W (-t))
    (hcont : ContinuousAt W 0) : W 0 = 0 := by
  have hev : W =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact two_point_vanishes hloc hstat ht
  have hlim : Filter.Tendsto W (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    Filter.Tendsto.congr' hev.symm tendsto_const_nhds
  have hlim2 : Filter.Tendsto W (nhdsWithin 0 {0}ᶜ) (nhds (W 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim2 hlim

/-- 正値性 W(0) = ‖v‖² のもとでは、連続性と誤った統計から
    v = 0、すなわち場が真空を消すことが従う。 -/
theorem vacuum_vector_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {W : ℝ → ℂ} {v : E}
    (hloc : ∀ t : ℝ, t ≠ 0 → W t = W (-t))
    (hstat : ∀ t : ℝ, t ≠ 0 → W t = -W (-t))
    (hcont : ContinuousAt W 0)
    (hpos : W 0 = (‖v‖ ^ 2 : ℝ)) : v = 0 := by
  have h0 := two_point_zero_of_continuous hloc hstat hcont
  rw [hpos] at h0
  have hnorm : ‖v‖ ^ 2 = 0 := by
    exact_mod_cast h0
  have : ‖v‖ = 0 := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hnorm
  exact norm_eq_zero.mp this

/-- 正則性の入力は本質的である：原点でのみ 1 を取る関数は
    局所性と誤った統計の両方を満たしながら W(0) = 1 ≠ 0 で
    ある。代数だけでは誤った統計は排除できない。 -/
theorem regularity_input_essential :
    ∃ W : ℝ → ℂ,
      (∀ t : ℝ, t ≠ 0 → W t = W (-t)) ∧
      (∀ t : ℝ, t ≠ 0 → W t = -W (-t)) ∧
      W 0 = 1 := by
  refine ⟨fun t => if t = 0 then 1 else 0, ?_, ?_, by simp⟩
  · intro t ht
    simp [ht, neg_ne_zero.mpr ht]
  · intro t ht
    simp [ht, neg_ne_zero.mpr ht]

/-- 上の反例は原点で連続でない。連続性が排除の鍵である
    ことの裏返しである。 -/
theorem counterexample_not_continuous :
    ¬ ContinuousAt (fun t : ℝ => if t = 0 then (1 : ℂ) else 0) 0 := by
  intro hcont
  have h0 := two_point_zero_of_continuous
    (W := fun t : ℝ => if t = 0 then (1 : ℂ) else 0)
    (by intro t ht; simp [ht, neg_ne_zero.mpr ht])
    (by intro t ht; simp [ht, neg_ne_zero.mpr ht]) hcont
  simp at h0

/-! ## スピンとの対応 -/

/-- 偶数 m = 2s（整数スピン）では符号は +1 で、局所性と
    統計は同じ交換関係を与える。 -/
theorem integer_spin_sign (k : ℕ) : CFT.F8.spinSign (2 * k) = 1 :=
  CFT.F8.spinSign_even k

/-- 奇数 m = 2s（半整数スピン）では符号は -1 で、統計は
    反交換、局所性は交換を与え、食い違いが積を消す。 -/
theorem half_integer_spin_sign (k : ℕ) :
    CFT.F8.spinSign (2 * k + 1) = -1 :=
  CFT.F8.spinSign_odd k

/-- 組立て：半整数スピンの場が局所性（交換）と統計
    （符号 -1 の交換関係）を同時に満たし、空間的に離れた
    場との非零の積を持つことはない。 -/
theorem spin_statistics_assembly {R ι : Type*} [Ring R] [Algebra ℝ R]
    {A : R} {B : ι → R} {k : ℕ}
    (hloc : ∀ i, A * B i = B i * A)
    (hstat : ∀ i, A * B i
      = CFT.F8.spinSign (2 * k + 1) • (B i * A))
    (hne : ∃ i, A * B i ≠ 0) : False :=
  half_integer_wrong_statistics (half_integer_spin_sign k) hloc hstat hne

end CFT.SpinStatisticsLocality
