/-
  フラックスを含む還元での形の揺らぎの質量の符号、W を含む
  Wheeler–DeWitt 方程式の順序付けと解空間の構造、重力波とゲージ場の
  混合の線形層と非線形層

  * 形の揺らぎとフラックスの混合は二次形式
    Q(x, y) = a x² + 2b xy + c y² で表される。平方完成により
    Q の符号は a と行列式 ac − b² で完全に決まる:正定値であるのは
    a > 0 かつ ac − b² > 0 のときに限り、負定値であるのは a < 0
    かつ ac − b² > 0 のときに限り、ac − b² < 0 なら符号は不定で
    正の値も負の値も取る。混合 b が入ると行列式は b² の分だけ
    下がるので、混合は正定値性を壊す方向にだけ働く。
  * 四次ポテンシャル V(W) = (κ/2) W² + (λ/4) W⁴（λ > 0）は
    κ ≥ 0 なら W = 0 が唯一の大域最小点であり、κ < 0 なら大域最小は
    W² = −κ/λ で達成され最小値は −κ²/(4λ) である。フラックスの
    寄与 φ² が二次係数を κ₀ + φ² にずらす場合、最小点が原点に戻る
    条件は φ² ≥ −κ₀ である。
  * 演算子の順序付けは族 L_p = L₀ + p D で表される。異なる二つの
    順序でともに解になる波動関数は D Ψ = 0 かつ L₀ Ψ = 0 を満たし、
    逆も成り立つ。D Ψ = 0 の上では順序の違いは消える。拘束の解空間は
    線形結合で閉じ、二つの拘束の共通解は直積への写像の核である。
    変数分離した波動関数 Ψ(x, w) = X(x) Y(w) については、各因子の
    二階微分が固有値方程式を満たせば、和の作用素に対する固有値は
    固有値の和になる。
  * ヘリシティごとの重力波とゲージ場の混合は対称な 2 × 2 行列
    [[a, b], [b, d]] で表される。固有値は
    (a + d)/2 ± √(((a − d)/2)² + b²) で、和は a + d、積は
    ad − b² である。準位の間隔は 2|b| 以上であり、混合 b ≠ 0 なら
    準位は交差しない（回避交差）。両固有値が正であるのは
    a + d > 0 かつ ad − b² > 0 のときに限り、ad − b² < 0 なら
    固有値は異符号である。b ≠ 0 なら (b, λ − a) が固有ベクトルを
    与える。
  * 線形を超えた層では重ね合わせは成り立たない。二次の非線形項
    ε (x², 0) を加えた写像については、重ね合わせの欠陥が
    ε (2 x₁ y₁, 0) と明示的に書け、一般には消えない。
-/
import Mathlib

namespace CFT.UnstartedLayers

/-! ### フラックスを含む還元:二次形式の質量の符号 -/

/-- 二次形式 Q(x, y) = a x² + 2b xy + c y² の平方完成。
    a ≠ 0 なら Q は a (x + (b/a) y)² + ((ac − b²)/a) y² に等しい。 -/
theorem quad_form_completion (a b c x y : ℝ) (ha : a ≠ 0) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2
      = a * (x + b / a * y) ^ 2 + (a * c - b ^ 2) / a * y ^ 2 := by
  field_simp
  ring

/-- 二次形式が正定値であるための必要十分条件。
    Q(x, y) > 0 が (x, y) ≠ (0, 0) の全てで成り立つのは、
    a > 0 かつ ac − b² > 0 のときに限る。 -/
theorem quad_form_pos_iff (a b c : ℝ) :
    (∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 →
        0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
      ↔ 0 < a ∧ 0 < a * c - b ^ 2 := by
  constructor
  · intro h
    have ha : 0 < a := by
      have h1 := h 1 0 (by norm_num)
      simpa using h1
    refine ⟨ha, ?_⟩
    have h2 := h (-b / a) 1 (by positivity)
    rw [quad_form_completion a b c (-b / a) 1 ha.ne'] at h2
    have h3 : -b / a + b / a * 1 = 0 := by ring
    rw [h3] at h2
    have h2' : 0 < (a * c - b ^ 2) / a := by simpa using h2
    exact (div_pos_iff_of_pos_right ha).mp h2'
  · rintro ⟨ha, hdet⟩ x y hxy
    rw [quad_form_completion a b c x y ha.ne']
    have h1 : 0 ≤ a * (x + b / a * y) ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 ≤ (a * c - b ^ 2) / a * y ^ 2 :=
      mul_nonneg (div_nonneg hdet.le ha.le) (sq_nonneg _)
    by_cases hy : y = 0
    · subst hy
      have hx2 : 0 < x ^ 2 := by simpa using hxy
      have heq : a * (x + b / a * 0) ^ 2 + (a * c - b ^ 2) / a * (0 : ℝ) ^ 2
          = a * x ^ 2 := by ring
      rw [heq]
      exact mul_pos ha hx2
    · have hy2 : 0 < y ^ 2 := pow_pos (abs_pos.mpr hy) 2 |>.trans_eq (sq_abs y)
      have hpos : 0 < (a * c - b ^ 2) / a * y ^ 2 :=
        mul_pos (div_pos hdet ha) hy2
      linarith

/-- 二次形式が負定値であるための必要十分条件。
    Q(x, y) < 0 が (x, y) ≠ (0, 0) の全てで成り立つのは、
    a < 0 かつ ac − b² > 0 のときに限る。正定値の場合を
    (−a, −b, −c) に適用して得る。 -/
theorem quad_form_neg_iff (a b c : ℝ) :
    (∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 →
        a * x ^ 2 + 2 * b * x * y + c * y ^ 2 < 0)
      ↔ a < 0 ∧ 0 < a * c - b ^ 2 := by
  have h := quad_form_pos_iff (-a) (-b) (-c)
  constructor
  · intro hneg
    have hpos : ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 →
        0 < -a * x ^ 2 + 2 * -b * x * y + -c * y ^ 2 := by
      intro x y hxy
      have := hneg x y hxy
      linarith
    obtain ⟨ha, hdet⟩ := h.mp hpos
    refine ⟨by linarith, ?_⟩
    have : (-a) * (-c) - (-b) ^ 2 = a * c - b ^ 2 := by ring
    rwa [this] at hdet
  · rintro ⟨ha, hdet⟩ x y hxy
    have hpos := h.mpr ⟨by linarith, by
      have heq : (-a) * (-c) - (-b) ^ 2 = a * c - b ^ 2 := by ring
      rwa [heq]⟩ x y hxy
    linarith

/-- 行列式が負なら二次形式は不定である:正の値も負の値も取る。
    混合 b の二乗が ac を上回ると、形の揺らぎの質量の符号は
    方向によって変わる。 -/
theorem quad_form_indefinite_of_det_neg (a b c : ℝ)
    (hdet : a * c - b ^ 2 < 0) :
    (∃ x y : ℝ, 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ∧
    (∃ x y : ℝ, a * x ^ 2 + 2 * b * x * y + c * y ^ 2 < 0) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_sub] at hdet
    have hb : b ≠ 0 := by
      intro hb; rw [hb] at hdet; simp at hdet
    refine ⟨⟨(1 - c) / (2 * b), 1, ?_⟩, ⟨(-1 - c) / (2 * b), 1, ?_⟩⟩
    · have heq : (0 : ℝ) * ((1 - c) / (2 * b)) ^ 2
          + 2 * b * ((1 - c) / (2 * b)) * 1 + c * 1 ^ 2 = 1 := by
        field_simp
      rw [heq]; norm_num
    · have heq : (0 : ℝ) * ((-1 - c) / (2 * b)) ^ 2
          + 2 * b * ((-1 - c) / (2 * b)) * 1 + c * 1 ^ 2 = -1 := by
        field_simp
      rw [heq]; norm_num
  · have hval : ∀ t : ℝ, a * (-b / a) ^ 2 + 2 * b * (-b / a) * 1 + c * 1 ^ 2
        = (a * c - b ^ 2) / a := by
      intro t
      rw [quad_form_completion a b c (-b / a) 1 ha]
      have h3 : -b / a + b / a * 1 = 0 := by ring
      rw [h3]; simp
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · refine ⟨⟨-b / a, 1, ?_⟩, ⟨1, 0, ?_⟩⟩
      · rw [hval 0]
        exact div_pos_of_neg_of_neg hdet ha'
      · simpa using ha'
    · refine ⟨⟨1, 0, ?_⟩, ⟨-b / a, 1, ?_⟩⟩
      · simpa using ha'
      · rw [hval 0]
        exact div_neg_of_neg_of_pos hdet ha'

/-- 混合は正定値性を壊す方向にだけ働く:混合 b を入れると
    行列式は ac から ac − b² に下がり、等号は b = 0 のときに限る。 -/
theorem mixing_lowers_determinant (a b c : ℝ) :
    a * c - b ^ 2 ≤ a * c ∧ (a * c - b ^ 2 = a * c ↔ b = 0) := by
  constructor
  · have := sq_nonneg b; linarith
  · constructor
    · intro h
      have : b ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp this
    · intro h; rw [h]; simp

/-! ### 四次ポテンシャルの最小点の分類 -/

/-- 四次ポテンシャル V(W) = (κ/2) W² + (λ/4) W⁴（λ > 0）の
    大域最小点の分類。κ ≥ 0 なら W = 0 が唯一の大域最小点で
    最小値は 0。κ < 0 なら大域最小は W² = −κ/λ で達成され、
    最小値は −κ²/(4λ) である。 -/
theorem quartic_potential_minimum (κ lam : ℝ) (hlam : 0 < lam) :
    (0 ≤ κ → ∀ W : ℝ, (0 : ℝ) ≤ κ / 2 * W ^ 2 + lam / 4 * W ^ 4 ∧
      (κ / 2 * W ^ 2 + lam / 4 * W ^ 4 = 0 → W = 0)) ∧
    (κ < 0 → (∀ W : ℝ, -κ ^ 2 / (4 * lam)
          ≤ κ / 2 * W ^ 2 + lam / 4 * W ^ 4) ∧
      ∀ W : ℝ, κ / 2 * W ^ 2 + lam / 4 * W ^ 4 = -κ ^ 2 / (4 * lam)
        ↔ W ^ 2 = -κ / lam) := by
  have hfact : ∀ W : ℝ, κ / 2 * W ^ 2 + lam / 4 * W ^ 4
      = lam / 4 * (W ^ 2 + κ / lam) ^ 2 - κ ^ 2 / (4 * lam) := by
    intro W
    field_simp [hlam.ne']
    ring
  constructor
  · intro hκ W
    have h1 : 0 ≤ κ / 2 * W ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ lam / 4 * W ^ 4 :=
      mul_nonneg (by linarith) (by positivity)
    refine ⟨by linarith, fun hzero => ?_⟩
    have hW4 : lam / 4 * W ^ 4 = 0 := by linarith [h1, h2]
    have : W ^ 4 = 0 := by
      rcases mul_eq_zero.mp hW4 with h | h
      · linarith
      · exact h
    exact pow_eq_zero_iff (by norm_num : (4:ℕ) ≠ 0) |>.mp this
  · intro hκ
    constructor
    · intro W
      rw [hfact W]
      have : 0 ≤ lam / 4 * (W ^ 2 + κ / lam) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have e : -κ ^ 2 / (4 * lam) = -(κ ^ 2 / (4 * lam)) := by ring
      linarith
    · intro W
      rw [hfact W]
      constructor
      · intro h
        have e : -κ ^ 2 / (4 * lam) = -(κ ^ 2 / (4 * lam)) := by ring
        have hsq : lam / 4 * (W ^ 2 + κ / lam) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp hsq with h | h
        · linarith
        · have : W ^ 2 + κ / lam = 0 :=
            pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h
          have : W ^ 2 = -(κ / lam) := by linarith
          rw [neg_div]; exact this
      · intro h
        have : W ^ 2 + κ / lam = 0 := by
          rw [h, neg_div, neg_add_cancel]
        rw [this]; ring

/-- フラックスの寄与 φ² が二次係数を κ₀ から κ₀ + φ² にずらすとき、
    ポテンシャルの最小点が原点にある（κ₀ + φ² ≥ 0）のは
    φ² ≥ −κ₀ のときに限る。 -/
theorem flux_shift_threshold (κ₀ φ : ℝ) :
    (0 ≤ κ₀ + φ ^ 2 ↔ -κ₀ ≤ φ ^ 2) ∧
    (κ₀ + φ ^ 2 < 0 ↔ φ ^ 2 < -κ₀) := by
  constructor <;> constructor <;> intro h <;> linarith

/-! ### Wheeler–DeWitt 方程式:順序付けの族と解空間 -/

/-- 順序付けの族 L_p = L₀ + p D に対する解の特徴付け。
    異なる二つの順序 p₁ ≠ p₂ でともに解になるのは、
    L₀ Ψ = 0 かつ D Ψ = 0 のときに限る。すなわち順序の違いは
    D Ψ = 0 の上でのみ消え、それ以外では解空間は順序に依存する。 -/
theorem ordering_two_values {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L₀ D : V →ₗ[ℝ] W) (Ψ : V) {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂) :
    ((L₀ + p₁ • D) Ψ = 0 ∧ (L₀ + p₂ • D) Ψ = 0)
      ↔ L₀ Ψ = 0 ∧ D Ψ = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : (p₁ - p₂) • D Ψ = 0 := by
      have : (L₀ Ψ + p₁ • D Ψ) - (L₀ Ψ + p₂ • D Ψ) = 0 := by
        rw [h1, h2]; simp
      have heq : (L₀ Ψ + p₁ • D Ψ) - (L₀ Ψ + p₂ • D Ψ)
          = (p₁ - p₂) • D Ψ := by
        rw [sub_smul]; abel
      rwa [heq] at this
    have hD : D Ψ = 0 := by
      rcases smul_eq_zero.mp hdiff with h | h
      · exact absurd (sub_eq_zero.mp h) hp
      · exact h
    refine ⟨?_, hD⟩
    rw [hD] at h1
    simpa using h1
  · rintro ⟨hL, hD⟩
    rw [hL, hD]
    simp

/-- D Ψ = 0 なら全ての順序で L_p Ψ は一致する。
    順序の違いは (p − q) D Ψ であり、D Ψ = 0 の上では消える。 -/
theorem ordering_difference {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L₀ D : V →ₗ[ℝ] W) (Ψ : V) (p q : ℝ) :
    (L₀ + p • D) Ψ - (L₀ + q • D) Ψ = (p - q) • D Ψ ∧
    (D Ψ = 0 → ∀ r : ℝ, (L₀ + r • D) Ψ = L₀ Ψ) := by
  constructor
  · simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [sub_smul]; abel
  · intro hD r
    simp [hD]

/-- 拘束の解空間は重ね合わせで閉じる:L Ψ = 0 かつ L Φ = 0 なら
    任意の線形結合も解である。 -/
theorem constraint_superposition {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) {Ψ Φ : V} (hΨ : L Ψ = 0) (hΦ : L Φ = 0)
    (a b : ℝ) : L (a • Ψ + b • Φ) = 0 := by
  simp [map_add, map_smul, hΨ, hΦ]

/-- 二つの拘束の共通解は直積への写像の核である:
    (L Ψ, M Ψ) = 0 は L Ψ = 0 かつ M Ψ = 0 と同値である。 -/
theorem two_constraints_kernel {V W₁ W₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (L : V →ₗ[ℝ] W₁) (M : V →ₗ[ℝ] W₂) (Ψ : V) :
    (LinearMap.prod L M) Ψ = 0 ↔ L Ψ = 0 ∧ M Ψ = 0 := by
  simp [LinearMap.prod_apply, Prod.ext_iff]

/-- 変数分離した波動関数の固有値の加法性。
    Ψ(x, w) = X(x) Y(w) とし、X″ = α X、Y″ = β Y が各点で
    成り立てば、(∂ₓ² + ∂_w²) Ψ = (α + β) Ψ が各点で成り立つ。
    ここで ∂ₓ² Ψ は x についての二階微分、∂_w² Ψ は w についての
    二階微分である。 -/
theorem separation_eigenvalue_add (X Y : ℝ → ℝ) (α β : ℝ)
    (hX : ∀ x, DifferentiableAt ℝ X x)
    (hY : ∀ w, DifferentiableAt ℝ Y w)
    (hX' : ∀ x, DifferentiableAt ℝ (deriv X) x)
    (hY' : ∀ w, DifferentiableAt ℝ (deriv Y) w)
    (hX2 : ∀ x, deriv (deriv X) x = α * X x)
    (hY2 : ∀ w, deriv (deriv Y) w = β * Y w)
    (x w : ℝ) :
    deriv (fun t => deriv (fun s => X s * Y w) t) x
      + deriv (fun t => deriv (fun s => X x * Y s) t) w
      = (α + β) * (X x * Y w) := by
  have hderivX : (fun t => deriv (fun s => X s * Y w) t)
      = fun t => Y w * deriv X t := by
    funext t
    rw [show (fun s => X s * Y w) = fun s => Y w * X s from
      funext fun s => mul_comm _ _]
    rw [deriv_const_mul _ (hX t)]
  have hderivY : (fun t => deriv (fun s => X x * Y s) t)
      = fun t => X x * deriv Y t := by
    funext t
    rw [deriv_const_mul _ (hY t)]
  rw [hderivX, hderivY, deriv_const_mul _ (hX' x),
    deriv_const_mul _ (hY' w), hX2 x, hY2 w]
  ring

/-! ### 重力波とゲージ場の混合:線形層 -/

/-- 対称な混合行列 [[a, b], [b, d]] の固有値
    λ± = (a + d)/2 ± √(((a − d)/2)² + b²) の基本性質:
    和は a + d、積は ad − b²、λ₋ ≤ λ₊ であり、両者は特性方程式
    λ² − (a + d) λ + (ad − b²) = 0 を満たす。 -/
theorem mixing_eigenvalues (a b d : ℝ) :
    ((a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
      + ((a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) = a + d ∧
    ((a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
      * ((a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
      = a * d - b ^ 2 ∧
    (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)
      ≤ (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) ∧
    ∀ s : ℝ, s = 1 ∨ s = -1 →
      ((a + d) / 2 + s * Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) ^ 2
        - (a + d) * ((a + d) / 2
            + s * Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
        + (a * d - b ^ 2) = 0 := by
  set r := Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) with hr
  have hr2 : r ^ 2 = ((a - d) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨by ring, by nlinarith [hr2], by linarith, ?_⟩
  intro s hs
  rcases hs with rfl | rfl <;> nlinarith [hr2]

/-- 混合による準位の間隔:λ₊ − λ₋ は 2|b| 以上であり、
    混合 b ≠ 0 なら間隔は正である。すなわち混合がある限り
    二つの準位は交差しない（回避交差）。 -/
theorem mixing_gap (a b d : ℝ) :
    2 * |b| ≤ ((a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
      - ((a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) ∧
    (b ≠ 0 → 0 < ((a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))
      - ((a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2))) := by
  have hle : |b| ≤ Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg ((a - d) / 2)]
  constructor
  · linarith
  · intro hb
    have : 0 < |b| := abs_pos.mpr hb
    linarith

/-- 固有値の符号の分類。両固有値が正であるのは a + d > 0 かつ
    ad − b² > 0 のときに限る。ad − b² < 0 なら固有値は異符号で
    λ₋ < 0 < λ₊ である。 -/
theorem mixing_eigenvalue_signs (a b d : ℝ) :
    (0 < (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) ∧
      0 < (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)
      ↔ 0 < a + d ∧ 0 < a * d - b ^ 2) ∧
    (a * d - b ^ 2 < 0 →
      (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) < 0 ∧
      0 < (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) := by
  obtain ⟨hsum, hprod, hle, _⟩ := mixing_eigenvalues a b d
  set lp := (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) with hlp
  set lm := (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) with hlm
  constructor
  · constructor
    · rintro ⟨hm, hp⟩
      constructor
      · linarith [hsum]
      · rw [← hprod]; exact mul_pos hp hm
    · rintro ⟨hsumpos, hprodpos⟩
      rw [← hprod] at hprodpos
      constructor
      · by_contra hcon
        push_neg at hcon
        have hp : 0 < lp := by linarith [hsum]
        have : lp * lm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hcon
        linarith
      · by_contra hcon
        push_neg at hcon
        have : lp * lm ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcon (by linarith [hle])
        linarith
  · intro hdet
    rw [← hprod] at hdet
    constructor
    · by_contra hcon
      push_neg at hcon
      have : 0 ≤ lp * lm :=
        mul_nonneg (by linarith [hle]) hcon
      linarith
    · by_contra hcon
      push_neg at hcon
      have : 0 ≤ lp * lm :=
        mul_nonneg_of_nonpos_of_nonpos hcon (by linarith [hle])
      linarith

/-- 混合 b ≠ 0 のとき、特性方程式の根 λ に対して
    ベクトル (b, λ − a) は零でなく、混合行列の固有ベクトルである。 -/
theorem mixing_eigenvector (a b d lam : ℝ) (hb : b ≠ 0)
    (hlam : lam ^ 2 - (a + d) * lam + (a * d - b ^ 2) = 0) :
    (fun i : Fin 2 => ![b, lam - a] i) ≠ 0 ∧
    (Matrix.of ![![a, b], ![b, d]]).mulVec ![b, lam - a]
      = lam • ![b, lam - a] := by
  constructor
  · intro hzero
    have h0 := congrFun hzero 0
    simp at h0
    exact hb h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;>
      nlinarith [hlam]

/-! ### 線形を超えた層:重ね合わせの欠陥 -/

/-- 二次の非線形項 ε (x², 0) を線形写像に加えた写像については、
    重ね合わせの欠陥が明示的に書ける:
    N(u + v) − N(u) − N(v) = ε (2 u₁ v₁, 0)。
    特に ε ≠ 0 なら欠陥は一般に消えず、線形の重ね合わせは
    非線形層では成り立たない。 -/
theorem nonlinear_superposition_defect (ε : ℝ)
    (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (u v : Fin 2 → ℝ) :
    (L (u + v) + ε • ![ (u 0 + v 0) ^ 2, 0])
      - (L u + ε • ![u 0 ^ 2, 0])
      - (L v + ε • ![v 0 ^ 2, 0])
      = ε • ![2 * u 0 * v 0, 0] ∧
    (ε ≠ 0 → ∃ u v : Fin 2 → ℝ,
      (L (u + v) + ε • ![ (u 0 + v 0) ^ 2, 0])
        - (L u + ε • ![u 0 ^ 2, 0])
        - (L v + ε • ![v 0 ^ 2, 0]) ≠ 0) := by
  have hdefect : ∀ u v : Fin 2 → ℝ,
      (L (u + v) + ε • ![ (u 0 + v 0) ^ 2, 0])
        - (L u + ε • ![u 0 ^ 2, 0])
        - (L v + ε • ![v 0 ^ 2, 0])
        = ε • ![2 * u 0 * v 0, 0] := by
    intro u v
    rw [map_add]
    ext i
    fin_cases i <;> simp <;> ring
  refine ⟨hdefect u v, fun hε => ?_⟩
  refine ⟨![1, 0], ![1, 0], ?_⟩
  rw [hdefect]
  intro hzero
  have h0 := congrFun hzero 0
  simp at h0
  exact hε (by linarith [h0])

end CFT.UnstartedLayers
