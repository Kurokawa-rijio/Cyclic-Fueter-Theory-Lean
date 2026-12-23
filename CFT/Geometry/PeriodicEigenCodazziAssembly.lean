/-
  周期軌道・有限次元固有値・Codazzi 形式ジェットの組立て。

  (1) 断面積一定の拘束 W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²) は、
      ポテンシャル U(W) = (W⁴ − 2W²)/(4r₀²) をもつ Newton 方程式
      W″ = W(1 − W²)/r₀² のエネルギー水準
      W′²/2 + U(W) = 1/(4ℓ²) − 1/(4r₀²) と同値である。
      水準の符号は r₀ と ℓ の大小で決まる。r₀ < ℓ では許容帯は
      W = 0 を含まない二つの成分に分かれ、転回点での加速度は内向き
      である。r₀ > ℓ では許容帯は W = 0 を含み、外側の転回点
      ±√(1 + r₀/ℓ) での加速度は内向きである。偶対称性と転回時刻に
      関する反射対称性をもつ半軌道は、周期 2τ の非定数周期解へ
      組み立てられる。周期は転回点の間の 1/√(右辺) の積分の 2 倍と
      いう形で表示される（被積分関数は帯の内側で正）。
      半軌道そのものの構成（楕円関数、または特異積分による逆関数
      構成）と、拘束式の幾何的導出はここには含めない。

  (2) 有限次元自己随伴作用素の固有値については、Rayleigh 商の表示、
      Gershgorin 円板による区間評価、2×2 対称行列の固有値の厳密な
      形と区間評価を示す。固有値が調和近似準位 2m + 1 から ½ 未満
      しか離れていなければ Ω 準位 n + ½ には一致しない。一方、
      有限次元切り詰めの類では固有値が n + ½ に一致する例が任意の
      n に対して存在するので、有限の K における不一致は K の範囲と
      摂動評価なしには主張できない。非調和ハミルトニアンそのものの
      スペクトル解析（定義域、自己随伴性、摂動評価）は含めない。

  (3) Codazzi 系については、固有値 λ とパラメータ (α, β, γ, η) から
      微分 e_k λ_i と接続係数 Γ の形式 1-ジェットを多項式で構成し、
      それが σ₁・σ₂ の一定性と Codazzi 方程式を恒等的にみたすことを
      示す。相異なる固有値のクラス C2 の解はこのジェットに一致し、
      パラメータはジェットから復元できる。したがって第一段階の
      方程式の形式解は (λ, α, β, γ, η) で分類される。ジェットを
      実際の枠（導分・捩れゼロ・Ricci の対角性という構造方程式）へ
      積分する段と、第二段階の両立条件がパラメータに課す制限は
      ここには含めない。
-/
import CFT.Spherical.XV25XV26ValidRange
import CFT.Quantum.NumericCertificationAssembly
import CFT.Geometry.StrongClaimRangeAssembly
import Mathlib.Tactic

namespace CFT.RemainingSteps

open Finset

/-! ## 断面積一定の拘束の位相平面 -/

/-- ポテンシャル U(W) = (W⁴ − 2W²)/(4r₀²)。 -/
noncomputable def pot26 (r0 W : ℝ) : ℝ := (W ^ 4 - 2 * W ^ 2) / (4 * r0 ^ 2)

/-- 加速度 W(1 − W²)/r₀²（Newton 方程式 W″ = accel26 r₀ W）。 -/
noncomputable def accel26 (r0 W : ℝ) : ℝ := W * (1 - W ^ 2) / r0 ^ 2

/-- エネルギー W′²/2 + U(W)。 -/
noncomputable def energy26 (r0 W W' : ℝ) : ℝ := W' ^ 2 / 2 + pot26 r0 W

/-- 拘束をみたす点ではエネルギーは 1/(4ℓ²) − 1/(4r₀²) である。
    種類：代数的恒等式 ／ 強さ：エネルギー水準の同定 ／
    仮定：r₀ ≠ 0、ℓ ≠ 0、拘束式 -/
theorem energy26_eq_of_constraint (r0 l W W' : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0)
    (h : W' ^ 2 = CFT.XV2526.rhs26 r0 l W) :
    energy26 r0 W W' = 1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) := by
  unfold energy26 pot26 CFT.XV2526.rhs26 at *
  rw [h]
  field_simp
  ring

/-- 拘束式とエネルギー水準の同値。
    種類：代数的同値 ／ 強さ：位相平面の水準集合としての表示 ／
    仮定：r₀ ≠ 0、ℓ ≠ 0 -/
theorem constraint_iff_energy26 (r0 l W W' : ℝ) (hr : r0 ≠ 0) (hl : l ≠ 0) :
    W' ^ 2 = CFT.XV2526.rhs26 r0 l W
      ↔ energy26 r0 W W' = 1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) := by
  have key : energy26 r0 W W' - (1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2))
      = (W' ^ 2 - CFT.XV2526.rhs26 r0 l W) / 2 := by
    unfold energy26 pot26 CFT.XV2526.rhs26
    field_simp
    ring
  constructor
  · intro h
    rw [h] at key
    linarith [key]
  · intro h
    rw [h] at key
    linarith [key]

/-- エネルギー水準の符号は r₀ と ℓ の大小で決まる。
    r₀ < ℓ で負、r₀ = ℓ で零、r₀ > ℓ で正。
    種類：符号の完全な分類 ／ 強さ：三つの場合の同値 ／
    仮定：r₀ > 0、ℓ > 0 -/
theorem energy26_level_sign (r0 l : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    (1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) < 0 ↔ r0 < l)
      ∧ (1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) = 0 ↔ r0 = l)
      ∧ (0 < 1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) ↔ l < r0) := by
  have hpos : (0:ℝ) < 4 * l ^ 2 * (4 * r0 ^ 2) := by positivity
  have hdiff : 1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2)
      = (r0 ^ 2 - l ^ 2) / (4 * l ^ 2 * r0 ^ 2) := by
    field_simp
    ring
  have hden : (0:ℝ) < 4 * l ^ 2 * r0 ^ 2 := by positivity
  rw [hdiff]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_neg_iff]
    constructor
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · linarith
      · have hsq : r0 ^ 2 < l ^ 2 := by linarith
        have habs := abs_lt_of_sq_lt_sq hsq hl.le
        linarith [abs_lt.mp habs]
    · intro h
      right
      exact ⟨by nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < r0 + l by linarith)], hden⟩
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · have : r0 ^ 2 = l ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h' | h'
        · exact h'
        · linarith
      · linarith [hden]
    · intro h
      left
      rw [h]; ring
  · rw [div_pos_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
      · have hsq : l ^ 2 < r0 ^ 2 := by linarith
        have habs := abs_lt_of_sq_lt_sq hsq hr.le
        linarith [abs_lt.mp habs]
      · linarith
    · intro h
      left
      exact ⟨by nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < r0 + l by linarith)], hden⟩

/-- ポテンシャルの微分は −accel26 である。
    種類：微分の計算 ／ 強さ：Newton 方程式との対応 ／ 仮定：r₀ ≠ 0 -/
theorem pot26_hasDerivAt (r0 W : ℝ) (hr : r0 ≠ 0) :
    HasDerivAt (pot26 r0) (-(accel26 r0 W)) W := by
  have h : HasDerivAt (fun y : ℝ => (y ^ 4 - 2 * y ^ 2) / (4 * r0 ^ 2))
      (((4 * W ^ 3 - 2 * (2 * W))) / (4 * r0 ^ 2)) W := by
    apply HasDerivAt.div_const
    apply HasDerivAt.sub
    · simpa using hasDerivAt_pow 4 W
    · simpa using (hasDerivAt_pow 2 W).const_mul 2
  have heq : pot26 r0 = fun y : ℝ => (y ^ 4 - 2 * y ^ 2) / (4 * r0 ^ 2) := rfl
  rw [heq]
  convert h using 1
  unfold accel26
  field_simp
  ring

/-- Newton 方程式 W″ = accel26 r₀ W の解ではエネルギーが保存する。
    種類：組立て（エネルギー保存）／ 強さ：微分が零であること ／
    仮定：r₀ ≠ 0、W と u = W′ の微分可能性と方程式 -/
theorem energy26_hasDerivAt_zero {W u : ℝ → ℝ} {r0 x : ℝ} (hr : r0 ≠ 0)
    (hW : HasDerivAt W (u x) x)
    (hu : HasDerivAt u (accel26 r0 (W x)) x) :
    HasDerivAt (fun y => energy26 r0 (W y) (u y)) 0 x := by
  have h1 : HasDerivAt (fun y => u y ^ 2 / 2) (u x * accel26 r0 (W x)) x := by
    have h := (hu.pow 2).div_const 2
    convert h using 1
    ring
  have h2 : HasDerivAt (fun y => pot26 r0 (W y))
      (-(accel26 r0 (W x)) * u x) x := by
    have h := (pot26_hasDerivAt r0 (W x) hr).comp x hW
    simpa [Function.comp_def] using h
  have h3 := h1.add h2
  have heq : (fun y => energy26 r0 (W y) (u y))
      = fun y => u y ^ 2 / 2 + pot26 r0 (W y) := rfl
  rw [heq]
  convert h3 using 1
  ring

/-- 拘束の右辺は 1/(2ℓ²) 以下である（相加相乗平均型の評価）。
    種類：不等式 ／ 強さ：速度の上界の源 ／ 仮定：r₀ > 0、ℓ > 0 -/
theorem rhs26_le (r0 l W : ℝ) (hr : 0 < r0) (hl : 0 < l) :
    CFT.XV2526.rhs26 r0 l W ≤ 1 / (2 * l ^ 2) := by
  rw [CFT.XV2526.xv26_rhs_factored r0 l W hr.ne' hl.ne']
  have hprod : (W ^ 2 - (1 - r0 / l)) * ((1 + r0 / l) - W ^ 2)
      = (r0 / l) ^ 2 - (W ^ 2 - 1) ^ 2 := by ring
  rw [hprod]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * r0 ^ 2)
    (by positivity : (0:ℝ) < 2 * l ^ 2)]
  have hsq : (0:ℝ) ≤ (W ^ 2 - 1) ^ 2 := sq_nonneg _
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  have hrl : (r0 / l) ^ 2 * (2 * l ^ 2) = 2 * r0 ^ 2 := by
    field_simp
    ring
  have hnonneg : (0:ℝ) ≤ (W ^ 2 - 1) ^ 2 * (2 * l ^ 2) :=
    mul_nonneg hsq (by positivity)
  nlinarith [hnonneg, hrl]

/-- 拘束をみたす解の速度は |W′| ≤ 1/(√2 ℓ) をみたす。
    種類：組立て（速度の上界）／ 強さ：二乗の上界 ／
    仮定：r₀ > 0、ℓ > 0、拘束式 -/
theorem deriv_sq_le_of_constraint (r0 l W W' : ℝ) (hr : 0 < r0) (hl : 0 < l)
    (h : W' ^ 2 = CFT.XV2526.rhs26 r0 l W) :
    W' ^ 2 ≤ 1 / (2 * l ^ 2) := by
  rw [h]
  exact rhs26_le r0 l W hr hl

/-- r₀ < ℓ では転回点は a = √(1 − r₀/ℓ) と b = √(1 + r₀/ℓ) で、
    0 < a < 1 < b、a での加速度は正、b での加速度は負である。
    許容帯の正の成分は [a, b] で、両端で内向きの加速度をもつ。
    種類：組立て（転回点の分類）／ 強さ：値・順序・加速度の符号 ／
    仮定：0 < r₀ < ℓ -/
theorem turning_pair_of_r0_lt (r0 l : ℝ) (hr : 0 < r0) (hlt : r0 < l) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b
      ∧ CFT.XV2526.rhs26 r0 l a = 0 ∧ CFT.XV2526.rhs26 r0 l b = 0
      ∧ 0 < accel26 r0 a ∧ accel26 r0 b < 0
      ∧ a ^ 2 = 1 - r0 / l ∧ b ^ 2 = 1 + r0 / l := by
  have hl : 0 < l := lt_trans hr hlt
  have ha1 : r0 / l < 1 := (div_lt_one hl).mpr hlt
  have ha0 : 0 < r0 / l := div_pos hr hl
  refine ⟨Real.sqrt (1 - r0 / l), Real.sqrt (1 + r0 / l), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩
  · exact Real.sqrt_pos.mpr (by linarith)
  · rw [Real.sqrt_lt' one_pos]
    nlinarith [ha0]
  · rw [Real.lt_sqrt zero_le_one]
    nlinarith [ha0]
  · rw [CFT.XV2526.xv26_rhs_eq_zero_iff r0 l _ hr.ne' hl.ne',
      Real.sq_sqrt (by linarith)]
    exact Or.inr rfl
  · rw [CFT.XV2526.xv26_rhs_eq_zero_iff r0 l _ hr.ne' hl.ne',
      Real.sq_sqrt (by linarith)]
    exact Or.inl rfl
  · unfold accel26
    apply div_pos _ (by positivity)
    have hsqrt : 0 < Real.sqrt (1 - r0 / l) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (1 - r0 / l)) ^ 2 = 1 - r0 / l :=
      Real.sq_sqrt (by linarith)
    have heq : Real.sqrt (1 - r0 / l)
        * (1 - (Real.sqrt (1 - r0 / l)) ^ 2)
        = Real.sqrt (1 - r0 / l) * (r0 / l) := by
      linear_combination (-Real.sqrt (1 - r0 / l)) * hsq
    rw [heq]
    exact mul_pos hsqrt ha0
  · unfold accel26
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hsqrt : 0 < Real.sqrt (1 + r0 / l) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (1 + r0 / l)) ^ 2 = 1 + r0 / l :=
      Real.sq_sqrt (by linarith)
    have heq : Real.sqrt (1 + r0 / l)
        * (1 - (Real.sqrt (1 + r0 / l)) ^ 2)
        = -Real.sqrt (1 + r0 / l) * (r0 / l) := by
      linear_combination (-Real.sqrt (1 + r0 / l)) * hsq
    rw [heq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsqrt) ha0

/-- r₀ > ℓ では外側の転回点は ±b（b = √(1 + r₀/ℓ) > √2）で、
    加速度は両端とも内向きであり、W = 0 では速度の二乗が正である。
    許容帯は一つの成分 [−b, b] である。
    種類：組立て（転回点の分類）／ 強さ：値・順序・加速度の符号 ／
    仮定：0 < ℓ < r₀ -/
theorem turning_pair_of_r0_gt (r0 l : ℝ) (hl : 0 < l) (hlt : l < r0) :
    ∃ b : ℝ, Real.sqrt 2 < b
      ∧ CFT.XV2526.rhs26 r0 l b = 0 ∧ CFT.XV2526.rhs26 r0 l (-b) = 0
      ∧ accel26 r0 b < 0 ∧ 0 < accel26 r0 (-b)
      ∧ 0 < CFT.XV2526.rhs26 r0 l 0
      ∧ b ^ 2 = 1 + r0 / l := by
  have hr : 0 < r0 := lt_trans hl hlt
  have ha1 : 1 < r0 / l := (one_lt_div hl).mpr hlt
  have ha0 : 0 < r0 / l := div_pos hr hl
  refine ⟨Real.sqrt (1 + r0 / l), ?_, ?_, ?_, ?_, ?_, ?_,
    Real.sq_sqrt (by linarith)⟩
  · exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [CFT.XV2526.xv26_rhs_eq_zero_iff r0 l _ hr.ne' hl.ne',
      Real.sq_sqrt (by linarith)]
    exact Or.inl rfl
  · rw [CFT.XV2526.xv26_rhs_eq_zero_iff r0 l _ hr.ne' hl.ne']
    have hsq : (-Real.sqrt (1 + r0 / l)) ^ 2 = 1 + r0 / l := by
      rw [neg_sq, Real.sq_sqrt (by linarith)]
    rw [hsq]
    exact Or.inl rfl
  · unfold accel26
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hsqrt : 0 < Real.sqrt (1 + r0 / l) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (1 + r0 / l)) ^ 2 = 1 + r0 / l :=
      Real.sq_sqrt (by linarith)
    have heq : Real.sqrt (1 + r0 / l)
        * (1 - (Real.sqrt (1 + r0 / l)) ^ 2)
        = -Real.sqrt (1 + r0 / l) * (r0 / l) := by
      linear_combination (-Real.sqrt (1 + r0 / l)) * hsq
    rw [heq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsqrt) ha0
  · unfold accel26
    apply div_pos _ (by positivity)
    have hsqrt : 0 < Real.sqrt (1 + r0 / l) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (Real.sqrt (1 + r0 / l)) ^ 2 = 1 + r0 / l :=
      Real.sq_sqrt (by linarith)
    have heq : (-Real.sqrt (1 + r0 / l))
        * (1 - (-Real.sqrt (1 + r0 / l)) ^ 2)
        = Real.sqrt (1 + r0 / l) * (r0 / l) := by
      linear_combination (Real.sqrt (1 + r0 / l)) * hsq
    rw [heq]
    exact mul_pos hsqrt ha0
  · rw [CFT.XV2526.xv26_rhs_pos_iff r0 l 0 hr hl]
    constructor <;> simp <;> linarith

/-- 周期の積分表示の被積分関数 1/√(右辺)。 -/
noncomputable def periodIntegrand26 (r0 l W : ℝ) : ℝ :=
  (Real.sqrt (CFT.XV2526.rhs26 r0 l W))⁻¹

/-- 被積分関数は許容帯の内側で正である。
    種類：符号の判定 ／ 強さ：内側での正値性 ／ 仮定：r₀ > 0、ℓ > 0 -/
theorem periodIntegrand26_pos (r0 l W : ℝ) (hr : 0 < r0) (hl : 0 < l)
    (h1 : 1 - r0 / l < W ^ 2) (h2 : W ^ 2 < 1 + r0 / l) :
    0 < periodIntegrand26 r0 l W := by
  unfold periodIntegrand26
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  rw [CFT.XV2526.xv26_rhs_pos_iff r0 l W hr hl]
  exact ⟨h1, h2⟩

/-- 転回点 a から b までの往復時間の積分表示
    2∫ₐᵇ dW/√(右辺)。 -/
noncomputable def period26 (r0 l a b : ℝ) : ℝ :=
  2 * ∫ W in a..b, periodIntegrand26 r0 l W

/-- 偶対称性と転回時刻 τ に関する反射対称性をもつ関数は
    周期 2τ をもつ。
    種類：組立て（反射による周期性）／ 強さ：周期の存在 ／
    仮定：偶性、反射対称性 -/
theorem periodic_of_reflections {u : ℝ → ℝ} {τ : ℝ}
    (heven : ∀ x : ℝ, u (-x) = u x)
    (hrefl : ∀ t : ℝ, u (τ + t) = u (τ - t)) :
    Function.Periodic u (2 * τ) := by
  intro x
  have h := hrefl (x + τ)
  have h1 : τ + (x + τ) = x + 2 * τ := by ring
  have h2 : τ - (x + τ) = -x := by ring
  rw [h1, h2, heven x] at h
  exact h

/-- 半軌道（偶対称・反射対称で拘束をみたし、両端の値が異なる）からは
    非定数の周期解が得られる。
    種類：組立て（周期解の存在）／ 強さ：半軌道の存在を入力とした
    非定数周期解の存在 ／ 仮定：τ > 0、微分可能性、拘束、対称性、
    両端の値の相異 -/
theorem exists_periodic_of_halfOrbit (r0 l τ : ℝ) (hτ : 0 < τ)
    (u : ℝ → ℝ) (hdiff : Differentiable ℝ u)
    (hode : ∀ x, (deriv u x) ^ 2 = CFT.XV2526.rhs26 r0 l (u x))
    (heven : ∀ x : ℝ, u (-x) = u x)
    (hrefl : ∀ t : ℝ, u (τ + t) = u (τ - t))
    (hne : u 0 ≠ u τ) :
    ∃ W : ℝ → ℝ, ∃ T : ℝ, 0 < T ∧ Differentiable ℝ W
      ∧ (∀ x, (deriv W x) ^ 2 = CFT.XV2526.rhs26 r0 l (W x))
      ∧ Function.Periodic W T
      ∧ ¬ ∃ c : ℝ, ∀ x, W x = c := by
  refine ⟨u, 2 * τ, by linarith, hdiff, hode,
    periodic_of_reflections heven hrefl, ?_⟩
  rintro ⟨c, hc⟩
  exact hne (by rw [hc 0, hc τ])

/-- r₀ ≠ ℓ の両場合の転回点の組立て：エネルギー水準は零でなく、
    転回点での加速度は内向きであり、半軌道が存在すれば非定数
    周期解が存在する。
    種類：組立て定理（連言）／ 強さ：位相平面の分類と周期解への
    帰着 ／ 仮定：r₀ > 0、ℓ > 0、r₀ ≠ ℓ -/
theorem xv26_phase_portrait_assembly (r0 l : ℝ) (hr : 0 < r0) (hl : 0 < l)
    (hne : r0 ≠ l) :
    (1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2) ≠ 0)
      ∧ (∀ W W' : ℝ, W' ^ 2 = CFT.XV2526.rhs26 r0 l W
          ↔ energy26 r0 W W' = 1 / (4 * l ^ 2) - 1 / (4 * r0 ^ 2))
      ∧ (r0 < l → ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b
          ∧ CFT.XV2526.rhs26 r0 l a = 0 ∧ CFT.XV2526.rhs26 r0 l b = 0
          ∧ 0 < accel26 r0 a ∧ accel26 r0 b < 0)
      ∧ (l < r0 → ∃ b : ℝ, Real.sqrt 2 < b
          ∧ CFT.XV2526.rhs26 r0 l b = 0 ∧ CFT.XV2526.rhs26 r0 l (-b) = 0
          ∧ accel26 r0 b < 0 ∧ 0 < accel26 r0 (-b))
      ∧ (∀ (τ : ℝ) (u : ℝ → ℝ), 0 < τ → Differentiable ℝ u
          → (∀ x, (deriv u x) ^ 2 = CFT.XV2526.rhs26 r0 l (u x))
          → (∀ x : ℝ, u (-x) = u x)
          → (∀ t : ℝ, u (τ + t) = u (τ - t))
          → u 0 ≠ u τ
          → ∃ W : ℝ → ℝ, ∃ T : ℝ, 0 < T ∧ Differentiable ℝ W
            ∧ (∀ x, (deriv W x) ^ 2 = CFT.XV2526.rhs26 r0 l (W x))
            ∧ Function.Periodic W T
            ∧ ¬ ∃ c : ℝ, ∀ x, W x = c) := by
  refine ⟨?_, fun W W' => constraint_iff_energy26 r0 l W W' hr.ne' hl.ne',
    ?_, ?_, fun τ u hτ hdiff hode heven hrefl hne' =>
      exists_periodic_of_halfOrbit r0 l τ hτ u hdiff hode heven hrefl hne'⟩
  · intro h
    exact hne ((energy26_level_sign r0 l hr hl).2.1.mp h)
  · intro hlt
    obtain ⟨a, b, ha0, ha1, hb1, hra, hrb, hacca, haccb, -, -⟩ :=
      turning_pair_of_r0_lt r0 l hr hlt
    exact ⟨a, b, ha0, ha1, hb1, hra, hrb, hacca, haccb⟩
  · intro hlt
    obtain ⟨b, hb, hrb, hrnb, haccb, haccnb, -, -⟩ :=
      turning_pair_of_r0_gt r0 l hl hlt
    exact ⟨b, hb, hrb, hrnb, haccb, haccnb⟩

/-! ## 有限次元自己随伴作用素の固有値 -/

section FiniteEigen

variable {n : ℕ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} {μ : ℝ}

/-- 二次形式 Σᵢⱼ xᵢ Aᵢⱼ xⱼ。 -/
noncomputable def quadForm (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- ノルムの二乗 Σᵢ xᵢ²。 -/
noncomputable def normSq (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- 固有ベクトル方程式 Σⱼ Aᵢⱼxⱼ = μxᵢ の下では
    μ‖x‖² = 二次形式（Rayleigh 商の表示）。
    種類：組立て（Rayleigh 商）／ 強さ：固有値の表示 ／
    仮定：固有ベクトル方程式 -/
theorem eigenvalue_mul_normSq
    (h : ∀ i, ∑ j, A i j * x j = μ * x i) :
    μ * normSq x = quadForm A x := by
  unfold normSq quadForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : μ * x i ^ 2 = x i * ∑ j, A i j * x j := by
    rw [h i]
    ring
  rw [hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- x ≠ 0 なら ‖x‖² > 0。
    種類：符号の判定 ／ 強さ：正値性 ／ 仮定：x ≠ 0 -/
theorem normSq_pos (hx : x ≠ 0) : 0 < normSq x := by
  unfold normSq
  apply Finset.sum_pos'
  · intro i _
    exact sq_nonneg _
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hx (funext hc)
    exact ⟨i, Finset.mem_univ i,
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩

/-- Gershgorin 評価：|xᵢ| が最大で xᵢ ≠ 0 なら
    |μ − Aᵢᵢ| ≤ Σ_{j≠i} |Aᵢⱼ|。
    種類：区間評価 ／ 強さ：固有値の円板への局在 ／
    仮定：固有ベクトル方程式、最大成分 -/
theorem gershgorin (h : ∀ i, ∑ j, A i j * x j = μ * x i)
    {i : Fin n} (hi : x i ≠ 0) (hmax : ∀ j, |x j| ≤ |x i|) :
    |μ - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  have hsplit : A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j
      = μ * x i := by
    rw [← h i]
    exact Finset.add_sum_erase Finset.univ (fun j => A i j * x j)
      (Finset.mem_univ i)
  have hkey : (μ - A i i) * x i
      = ∑ j ∈ Finset.univ.erase i, A i j * x j := by
    linear_combination -hsplit
  have habs : |(μ - A i i) * x i|
      ≤ (∑ j ∈ Finset.univ.erase i, |A i j|) * |x i| := by
    rw [hkey, Finset.sum_mul]
    calc |∑ j ∈ Finset.univ.erase i, A i j * x j|
        ≤ ∑ j ∈ Finset.univ.erase i, |A i j * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * |x i| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  rw [abs_mul] at habs
  have hxi : 0 < |x i| := abs_pos.mpr hi
  exact le_of_mul_le_mul_right habs hxi

/-- 固有値はある Gershgorin 円板に入る。
    種類：組立て（区間評価）／ 強さ：円板の存在 ／
    仮定：固有ベクトル方程式、x ≠ 0 -/
theorem exists_gershgorin_disc (h : ∀ i, ∑ j, A i j * x j = μ * x i)
    (hx : x ≠ 0) :
    ∃ i : Fin n, |μ - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hx (funext hc)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => |x j|) ⟨i, Finset.mem_univ i⟩
  have hk0 : x k ≠ 0 := by
    intro hk0
    have h1 : |x i| ≤ |x k| := hk i (Finset.mem_univ i)
    rw [hk0] at h1
    simp at h1
    exact hi h1
  exact ⟨k, gershgorin h hk0 (fun j => hk j (Finset.mem_univ j))⟩

end FiniteEigen

/-- 2×2 対称行列 [[a, b], [b, d]] の大きい方の固有値の厳密な形。 -/
noncomputable def eig2plus (a b d : ℝ) : ℝ :=
  (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)

/-- 2×2 対称行列 [[a, b], [b, d]] の小さい方の固有値の厳密な形。 -/
noncomputable def eig2minus (a b d : ℝ) : ℝ :=
  (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)

/-- 特性方程式 (a − μ)(d − μ) = b² の解は二つの固有値に限る。
    種類：代数的分類 ／ 強さ：固有値の完全な列挙 ／ 仮定：なし -/
theorem eig2_char_iff (a b d μ : ℝ) :
    (a - μ) * (d - μ) = b ^ 2
      ↔ μ = eig2plus a b d ∨ μ = eig2minus a b d := by
  set s : ℝ := Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) with hs
  have hs2 : s ^ 2 = ((a - d) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hquad : (a - μ) * (d - μ) = b ^ 2
      ↔ (μ - (a + d) / 2) ^ 2 = s ^ 2 := by
    rw [hs2]
    constructor <;> intro h <;> linear_combination h
  rw [hquad, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left
      unfold eig2plus
      rw [← hs]
      linarith
    · right
      unfold eig2minus
      rw [← hs]
      linarith
  · rintro (h | h)
    · left
      unfold eig2plus at h
      rw [← hs] at h
      linarith
    · right
      unfold eig2minus at h
      rw [← hs] at h
      linarith

/-- 2×2 固有値の区間評価：小さい方は min a d 以下、大きい方は
    max a d 以上で、差は |a − d| + 2|b| 以下である。
    種類：区間評価 ／ 強さ：固有値の上下界 ／ 仮定：なし -/
theorem eig2_bounds (a b d : ℝ) :
    eig2minus a b d ≤ min a d ∧ max a d ≤ eig2plus a b d
      ∧ eig2plus a b d - eig2minus a b d ≤ |a - d| + 2 * |b| := by
  set s : ℝ := Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hge : |(a - d) / 2| ≤ s := by
    rw [hs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : (0:ℝ) ≤ b ^ 2 := sq_nonneg _
    nlinarith [sq_abs ((a - d) / 2)]
  have hle : s ≤ |(a - d) / 2| + |b| := by
    rw [hs, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    have h1 : (0:ℝ) ≤ 2 * |(a - d) / 2| * |b| := by positivity
    nlinarith [h1]
  unfold eig2plus eig2minus
  rw [← hs]
  have habs : |(a - d) / 2| = |a - d| / 2 := by
    rw [abs_div]
    norm_num
  refine ⟨?_, ?_, by rw [habs] at hle; linarith [hle]⟩
  · rcases le_total a d with h | h
    · rw [min_eq_left h]
      have : |(a - d) / 2| = (d - a) / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith [hge]
    · rw [min_eq_right h]
      have : |(a - d) / 2| = (a - d) / 2 := by
        rw [abs_of_nonneg (by linarith)]
      linarith [hge]
  · rcases le_total a d with h | h
    · rw [max_eq_right h]
      have : |(a - d) / 2| = (d - a) / 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith [hge]
    · rw [max_eq_left h]
      have : |(a - d) / 2| = (a - d) / 2 := by
        rw [abs_of_nonneg (by linarith)]
      linarith [hge]

/-- 摂動評価による不一致：固有値 μ が調和近似準位 2m + 1 から
    ½ 未満しか離れていなければ、Ω 準位 n + ½ には一致しない。
    種類：組立て（分離の保存）／ 強さ：摂動評価を入力とした不一致 ／
    仮定：|μ − (2m + 1)| < ½ -/
theorem eigenvalue_ne_omega_of_perturbation (μ : ℝ) (m n : ℕ)
    (h : |μ - (2 * (m : ℝ) + 1)| < 1 / 2) :
    μ ≠ (n : ℝ) + 1 / 2 ∧ 0 < |(n : ℝ) + 1 / 2 - μ| := by
  have hsep := (CFT.NumericCertification.level_separation m n).1
  have hne : μ ≠ (n : ℝ) + 1 / 2 := by
    intro hμ
    rw [hμ] at h
    have hlt : |(2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)| < 1 / 2 := by
      have heq : ((n : ℝ) + 1 / 2) - (2 * (m : ℝ) + 1)
          = -((2 * (m : ℝ) + 1) - ((n : ℝ) + 1 / 2)) := by ring
      rw [heq, abs_neg] at h
      exact h
    linarith
  refine ⟨hne, ?_⟩
  rw [abs_pos]
  intro hzero
  exact hne (by linarith [sub_eq_zero.mp hzero])

/-- 反例：有限次元切り詰めの類では、任意の n に対して固有値が
    n + ½ に一致する対称行列と正の K が存在する。有限の K での
    不一致は、K の範囲と摂動評価なしには主張できない。
    種類：反例 ／ 強さ：主張の成り立つ範囲の限界 ／ 仮定：なし -/
theorem finite_truncation_eigenvalue_can_coincide (n : ℕ) :
    ∃ (K : ℝ) (A : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ),
      0 < K ∧ (∀ i j, A i j = A j i) ∧ x ≠ 0
      ∧ (∀ i, ∑ j, A i j * x j = ((n : ℝ) + 1 / 2) * x i)
      ∧ K = (n : ℝ) + 1 / 2 := by
  refine ⟨(n : ℝ) + 1 / 2,
    fun i j => if i = j then (n : ℝ) + 1 / 2 else 0,
    fun i => if i = 0 then 1 else 0, by positivity, ?_, ?_, ?_, rfl⟩
  · intro i j
    by_cases h : i = j
    · subst h
      rfl
    · have h' : j ≠ i := fun hh => h hh.symm
      dsimp only
      rw [if_neg h, if_neg h']
  · intro hx
    have h0 := congrFun hx 0
    simp at h0
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- 有限次元固有値の組立て：Rayleigh 商、Gershgorin 区間、
    2×2 の厳密形、摂動評価による不一致、切り詰め類での反例。
    種類：組立て定理（連言）／ 強さ：有限次元での主張全体 ／
    仮定：固有ベクトル方程式 -/
theorem xii8_finite_eigen_assembly {n : ℕ} (A : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ : ℝ)
    (h : ∀ i, ∑ j, A i j * x j = μ * x i) (hx : x ≠ 0) :
    μ * normSq x = quadForm A x
      ∧ 0 < normSq x
      ∧ (∃ i : Fin n, |μ - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j|)
      ∧ (∀ a b d μ' : ℝ, (a - μ') * (d - μ') = b ^ 2
          ↔ μ' = eig2plus a b d ∨ μ' = eig2minus a b d)
      ∧ (∀ m n' : ℕ, |μ - (2 * (m : ℝ) + 1)| < 1 / 2
          → μ ≠ (n' : ℝ) + 1 / 2)
      ∧ (∀ n' : ℕ, ∃ (K : ℝ) (B : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ),
          0 < K ∧ (∀ i j, B i j = B j i) ∧ y ≠ 0
          ∧ (∀ i, ∑ j, B i j * y j = ((n' : ℝ) + 1 / 2) * y i)) := by
  refine ⟨eigenvalue_mul_normSq h, normSq_pos hx,
    exists_gershgorin_disc h hx, fun a b d μ' => eig2_char_iff a b d μ',
    fun m n' hm => (eigenvalue_ne_omega_of_perturbation μ m n' hm).1,
    fun n' => ?_⟩
  obtain ⟨K, B, y, hK, hsym, hy, heig, -⟩ :=
    finite_truncation_eigenvalue_can_coincide n'
  exact ⟨K, B, y, hK, hsym, hy, heig⟩

/-! ## Codazzi 系の形式 1-ジェット -/

section CodazziJet

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- 固有値の交代多項式
    λ₀λ₁² + λ₁λ₂² + λ₂λ₀² − λ₀λ₂² − λ₁λ₀² − λ₂λ₁²。 -/
noncomputable def Ppoly (lam : Fin 3 → R) : R :=
  lam 0 * lam 1 ^ 2 + lam 1 * lam 2 ^ 2 + lam 2 * lam 0 ^ 2
    - lam 0 * lam 2 ^ 2 - lam 1 * lam 0 ^ 2 - lam 2 * lam 1 ^ 2

/-- パラメータ (λ, α, β, γ) から定まる微分の形式ジェット D k i
    （e_k λ_i の候補）。 -/
noncomputable def Djet (lam : Fin 3 → R) (α β γ : R) (k i : Fin 3) : R :=
  if k = 0 then
    if i = 0 then α * Ppoly lam
    else if i = 1 then α * (lam 0 - lam 1) * (lam 0 - lam 2) ^ 2
    else α * (lam 0 - lam 1) ^ 2 * (lam 2 - lam 0)
  else if k = 1 then
    if i = 0 then β * (lam 1 - lam 0) * (lam 1 - lam 2) ^ 2
    else if i = 1 then -β * Ppoly lam
    else β * (lam 0 - lam 1) ^ 2 * (lam 2 - lam 1)
  else
    if i = 0 then γ * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2
    else if i = 1 then γ * (lam 0 - lam 2) ^ 2 * (lam 2 - lam 1)
    else -γ * Ppoly lam

/-- パラメータ (λ, α, β, γ, η) から定まる接続係数の形式ジェット
    G i j k（Γ i j k の候補）。i, j について反対称である。 -/
noncomputable def Gjet (lam : Fin 3 → R) (α β γ η : R) (i j k : Fin 3) : R :=
  if i = 0 then
    if j = 1 then
      if k = 0 then β * (lam 1 - lam 2) ^ 2
      else if k = 1 then -α * (lam 0 - lam 2) ^ 2
      else η * (lam 2 - lam 0) * (lam 2 - lam 1)
    else if j = 2 then
      if k = 0 then -γ * (lam 1 - lam 2) ^ 2
      else if k = 1 then η * (lam 0 - lam 1) * (lam 1 - lam 2)
      else α * (lam 0 - lam 1) ^ 2
    else 0
  else if i = 1 then
    if j = 0 then
      if k = 0 then -β * (lam 1 - lam 2) ^ 2
      else if k = 1 then α * (lam 0 - lam 2) ^ 2
      else -η * (lam 2 - lam 0) * (lam 2 - lam 1)
    else if j = 2 then
      if k = 0 then η * (lam 0 - lam 1) * (lam 0 - lam 2)
      else if k = 1 then γ * (lam 0 - lam 2) ^ 2
      else β * (lam 0 - lam 1) ^ 2
    else 0
  else
    if j = 0 then
      if k = 0 then γ * (lam 1 - lam 2) ^ 2
      else if k = 1 then -η * (lam 0 - lam 1) * (lam 1 - lam 2)
      else -α * (lam 0 - lam 1) ^ 2
    else if j = 1 then
      if k = 0 then -η * (lam 0 - lam 1) * (lam 0 - lam 2)
      else if k = 1 then -γ * (lam 0 - lam 2) ^ 2
      else -β * (lam 0 - lam 1) ^ 2
    else 0

/-- 形式ジェットに対する共変微分 (∇_k Ric)(e_i, e_j) の候補。 -/
noncomputable def nablaJet (lam : Fin 3 → R) (α β γ η : R)
    (k i j : Fin 3) : R :=
  (if i = j then Djet lam α β γ k i else 0)
    - ∑ x, Gjet lam α β γ η x i k * CFT.Cartan.ricD lam x j
    - ∑ x, Gjet lam α β γ η x j k * CFT.Cartan.ricD lam i x

/-- 形式ジェットは計量両立性 G i j k = −G j i k をみたす。
    種類：代数的恒等式 ／ 強さ：全成分 ／ 仮定：なし -/
theorem Gjet_metric (lam : Fin 3 → R) (α β γ η : R) (i j k : Fin 3) :
    Gjet lam α β γ η i j k = -Gjet lam α β γ η j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Gjet] <;> ring

/-- 形式ジェットは σ₁ の一定性 Σᵢ D k i = 0 をみたす。
    種類：代数的恒等式 ／ 強さ：全方向 ／ 仮定：なし -/
theorem Djet_sigma1 (lam : Fin 3 → R) (α β γ : R) (k : Fin 3) :
    ∑ i, Djet lam α β γ k i = 0 := by
  fin_cases k <;> simp [Djet, Ppoly, Fin.sum_univ_three] <;> ring

/-- 形式ジェットは σ₂ の一定性 Σᵢ λᵢ D k i = 0 をみたす。
    種類：代数的恒等式 ／ 強さ：全方向 ／ 仮定：なし -/
theorem Djet_sigma2 (lam : Fin 3 → R) (α β γ : R) (k : Fin 3) :
    ∑ i, lam i * Djet lam α β γ k i = 0 := by
  fin_cases k <;> simp [Djet, Ppoly, Fin.sum_univ_three] <;> ring

/-- 形式ジェットは Codazzi 方程式をみたす：
    (∇_k Ric)(e_i, e_j) = (∇_i Ric)(e_k, e_j)。
    λ の相異性は要らない多項式恒等式である。
    種類：代数的恒等式 ／ 強さ：全成分 ／ 仮定：なし -/
theorem jet_codazzi (lam : Fin 3 → R) (α β γ η : R) (k i j : Fin 3) :
    nablaJet lam α β γ η k i j = nablaJet lam α β γ η i k j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [nablaJet, Djet, Gjet, Ppoly, CFT.Cartan.ricD,
      Fin.sum_univ_three] <;> ring

/-- 形式解の存在：任意の (λ, α, β, γ, η) に対して、σ₁・σ₂ の
    一定性、計量両立性、Codazzi 方程式をみたす形式 1-ジェットが
    存在する。
    種類：組立て（存在）／ 強さ：第一段階の方程式の形式解 ／
    仮定：なし -/
theorem exists_codazzi_jet (lam : Fin 3 → R) (α β γ η : R) :
    ∃ (D : Fin 3 → Fin 3 → R) (G : Fin 3 → Fin 3 → Fin 3 → R),
      (∀ k, ∑ i, D k i = 0)
      ∧ (∀ k, ∑ i, lam i * D k i = 0)
      ∧ (∀ i j k, G i j k = -G j i k)
      ∧ (∀ k i j,
          (if i = j then D k i else 0)
            - ∑ x, G x i k * CFT.Cartan.ricD lam x j
            - ∑ x, G x j k * CFT.Cartan.ricD lam i x
          = (if k = j then D i k else 0)
            - ∑ x, G x k i * CFT.Cartan.ricD lam x j
            - ∑ x, G x j i * CFT.Cartan.ricD lam k x) := by
  refine ⟨Djet lam α β γ, Gjet lam α β γ η,
    fun k => Djet_sigma1 lam α β γ k,
    fun k => Djet_sigma2 lam α β γ k,
    fun i j k => Gjet_metric lam α β γ η i j k,
    fun k i j => jet_codazzi lam α β γ η k i j⟩

/-- 相異なる固有値のクラス C2 の解の微分と接続係数は、形式ジェット
    に一致する。第一段階の一般解は (λ, α, β, γ, η) で決まる。
    種類：組立て（分類）／ 強さ：全成分の一致 ／ 仮定：C2 -/
theorem jet_of_C2 {F : CFT.Cartan.Frame R} {lam : Fin 3 → R}
    (H : CFT.Cartan.C2 F lam) :
    Djet lam (CFT.Cartan.alpha F lam) (CFT.Cartan.beta F lam)
        (CFT.Cartan.gamma F lam)
      = (fun k i => F.e k (lam i))
    ∧ Gjet lam (CFT.Cartan.alpha F lam) (CFT.Cartan.beta F lam)
        (CFT.Cartan.gamma F lam) (CFT.Cartan.eta F lam)
      = F.Γ := by
  constructor
  · funext k i
    fin_cases k <;> fin_cases i <;> simp [Djet, Ppoly] <;>
      first
        | (rw [H.pD00]; ring)
        | (rw [H.pD01]; ring)
        | (rw [H.pD02]; ring)
        | (rw [H.pD10]; ring)
        | (rw [H.pD11]; ring)
        | (rw [H.pD12]; ring)
        | (rw [H.pD20]; ring)
        | (rw [H.pD21]; ring)
        | (rw [H.pD22]; ring)
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Gjet] <;>
      first
        | rw [F.Γ_diag]
        | (rw [H.pG010]; ring)
        | (rw [H.pG011]; ring)
        | (rw [H.pG012]; ring)
        | (rw [H.pG020]; ring)
        | (rw [H.pG021]; ring)
        | (rw [H.pG022]; ring)
        | (rw [H.pG120]; ring)
        | (rw [H.pG121]; ring)
        | (rw [H.pG122]; ring)
        | (rw [F.metric, H.pG010]; ring)
        | (rw [F.metric, H.pG011]; ring)
        | (rw [F.metric, H.pG012]; ring)
        | (rw [F.metric, H.pG020]; ring)
        | (rw [F.metric, H.pG021]; ring)
        | (rw [F.metric, H.pG022]; ring)
        | (rw [F.metric, H.pG120]; ring)
        | (rw [F.metric, H.pG121]; ring)
        | (rw [F.metric, H.pG122]; ring)

/-- パラメータの復元：固有値が相異なれば、形式ジェットから
    (α, β, γ, η) が一意に決まる。
    種類：組立て（一意性）／ 強さ：パラメータの完全な復元 ／
    仮定：λ₀ ≠ λ₁、λ₀ ≠ λ₂、λ₁ ≠ λ₂、ジェットの一致。
    零因子のないことが必要である：直積環では差が非零でも
    パラメータの差との積が消え、復元は成り立たない -/
theorem jet_parameters_unique [NoZeroDivisors R]
    {lam : Fin 3 → R} {α β γ η α' β' γ' η' : R}
    (h01 : lam 0 ≠ lam 1) (h02 : lam 0 ≠ lam 2) (h12 : lam 1 ≠ lam 2)
    (hG : Gjet lam α β γ η = Gjet lam α' β' γ' η') :
    α = α' ∧ β = β' ∧ γ = γ' ∧ η = η' := by
  have c022 : α * (lam 0 - lam 1) ^ 2 = α' * (lam 0 - lam 1) ^ 2 := by
    have h := congrFun (congrFun (congrFun hG 0) 2) 2
    simpa [Gjet] using h
  have c122 : β * (lam 0 - lam 1) ^ 2 = β' * (lam 0 - lam 1) ^ 2 := by
    have h := congrFun (congrFun (congrFun hG 1) 2) 2
    simpa [Gjet] using h
  have c121 : γ * (lam 0 - lam 2) ^ 2 = γ' * (lam 0 - lam 2) ^ 2 := by
    have h := congrFun (congrFun (congrFun hG 1) 2) 1
    simpa [Gjet] using h
  have c012 : η * ((lam 2 - lam 0) * (lam 2 - lam 1))
      = η' * ((lam 2 - lam 0) * (lam 2 - lam 1)) := by
    have h := congrFun (congrFun (congrFun hG 0) 1) 2
    have h' : η * (lam 2 - lam 0) * (lam 2 - lam 1)
        = η' * (lam 2 - lam 0) * (lam 2 - lam 1) := by
      simpa [Gjet] using h
    linear_combination h'
  refine ⟨mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h01)) c022,
    mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h01)) c122,
    mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h02)) c121,
    mul_right_cancel₀ ?_ c012⟩
  apply mul_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm h02)
  · exact sub_ne_zero.mpr (Ne.symm h12)

/-- Codazzi 第一段階の組立て：形式解の存在、C2 解のジェットへの
    一致、パラメータの復元、固有値一致の場合の反例による限界。
    種類：組立て定理（連言）／ 強さ：第一段階の分類と限界 ／
    仮定：C2 の範囲では固有値の相異性、パラメータ復元には
    零因子のないこと -/
theorem ii4_jet_classification_assembly [NoZeroDivisors R] :
    (∀ (lam : Fin 3 → R) (α β γ η : R),
      ∃ (D : Fin 3 → Fin 3 → R) (G : Fin 3 → Fin 3 → Fin 3 → R),
        (∀ k, ∑ i, D k i = 0)
        ∧ (∀ k, ∑ i, lam i * D k i = 0)
        ∧ (∀ i j k, G i j k = -G j i k)
        ∧ (∀ k i j,
            (if i = j then D k i else 0)
              - ∑ x, G x i k * CFT.Cartan.ricD lam x j
              - ∑ x, G x j k * CFT.Cartan.ricD lam i x
            = (if k = j then D i k else 0)
              - ∑ x, G x k i * CFT.Cartan.ricD lam x j
              - ∑ x, G x j i * CFT.Cartan.ricD lam k x))
    ∧ (∀ (F : CFT.Cartan.Frame R) (lam : Fin 3 → R),
        CFT.Cartan.C2 F lam →
        Djet lam (CFT.Cartan.alpha F lam) (CFT.Cartan.beta F lam)
            (CFT.Cartan.gamma F lam)
          = (fun k i => F.e k (lam i))
        ∧ Gjet lam (CFT.Cartan.alpha F lam) (CFT.Cartan.beta F lam)
            (CFT.Cartan.gamma F lam) (CFT.Cartan.eta F lam)
          = F.Γ)
    ∧ (∀ (lam : Fin 3 → R) (α β γ η α' β' γ' η' : R),
        lam 0 ≠ lam 1 → lam 0 ≠ lam 2 → lam 1 ≠ lam 2
        → Gjet lam α β γ η = Gjet lam α' β' γ' η'
        → α = α' ∧ β = β' ∧ γ = γ' ∧ η = η')
    ∧ (∀ k i j, CFT.StrongClaimRange.degenerateFrame.nablaRic
          (fun _ => (0:ℝ)) k i j
        = CFT.StrongClaimRange.degenerateFrame.nablaRic
          (fun _ => (0:ℝ)) i k j)
    ∧ ¬ (CFT.StrongClaimRange.degenerateFrame.Γ 0 2 2
        = CFT.Cartan.alpha CFT.StrongClaimRange.degenerateFrame
            (fun _ => (0:ℝ))
          * ((0 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 * 0)) := by
  exact ⟨fun lam α β γ η => exists_codazzi_jet lam α β γ η,
    fun F lam H => jet_of_C2 H,
    fun lam α β γ η α' β' γ' η' h01 h02 h12 hG =>
      jet_parameters_unique h01 h02 h12 hG,
    CFT.StrongClaimRange.codazzi_distinctness_essential.1,
    CFT.StrongClaimRange.codazzi_distinctness_essential.2.2.2.2⟩

end CodazziJet

end CFT.RemainingSteps
