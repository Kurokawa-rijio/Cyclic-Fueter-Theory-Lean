/-
  命題帳 L1：QG1〜QG7 で新しく出た式を形式化する

  帽子（閉じた FRW、a = ℓ cos η）の自己双対接続 A = cσ、c = 1 + iȧ = 1 − i tan η（`CFT.SelfDual`）について：
  * 位相の二乗：c²/|c|² = e^{−2iη}（`phase_sq`。`CFT.SelfDual.phase_lemma` の c·cos η = e^{−iη} から）。
  * 自己双対の流れ：dc/dη = i(c² − 2c)（`selfDual_flow`）。右辺の c² − 2c は曲率 F = (c² − 2c)·Σεσσ の係数
    （`CFT.SelfDual.curvature_real`）。
  * チャーン＝サイモンズの値：4·CS(c) = 3c² − c³（`csFour`）。正規化は CS(0) = 0、CS(2) = 1
    （c = 0 と c = 2 は平坦な接続。c = 2 は巻き数 1 の純ゲージ）と dCS/dc = −(3/4)(c² − 2c)
    （CS の変分が曲率に比例すること）で決まる（`csFour_zero`・`csFour_two`・`csFour_deriv`）。
    この多項式そのものは、四元数のモーラー＝カルタンの式 dθ = −θ∧θ（θ = q̄dq）から出る
    （`CFT.GeoRe.cs_from_maurer_cartan`）。
  * 実条件と CS：c = x + iy に対し
        Re(3c² − c³) − 2 = (x − 1)·(3y² − (x − 1)² + 3)              （`csFour_re`）
    したがって Re c = 1（c̄ = 2 − c）なら Re CS = ½（`re_cs_of_re_one`）。逆は帯 |Re c − 1| < √3 の中でだけ
    成り立つ（`re_cs_iff_in_strip`）。帯の外には双曲線 (x − 1)² − 3y² = 3 の枝があり、たとえば実数
    c = 1 + √3 で Re CS = ½ だが c̄ ≠ 2 − c（`extra_branch`）。
    【命題帳 QG3 の訂正】「c̄ = 2 − c ⇔ Re CS = ½」の ⇒ は正しいが ⇐ は帯の中に限る。
  * 自己双対への射影：⋆² = −1 をみたす線形写像 S（ローレンツ符号の 2 形式のホッジ双対）に対し
    P = ½(1 − iS) は P² = P、SP = iP（`selfDualProj_idem`・`star_selfDualProj`）。
    S と両立する双線形の括弧 B（B(Sx, y) = S B(x, y) = B(x, Sy)）に対し P B(x, y) = B(Px, Py)
    （`selfDualProj_bracket`）。S と可換な線形写像 D（外微分の役）に対し、曲率 R(ω) = Dω + ½B(ω, ω) は
    P R(ω) = R(Pω)（`selfDualProj_curvature`）。
    範囲：微分形式の次数や外積の具体形には立ち入らず、上の両立条件だけを仮定する。この両立条件は
    この幾何ではそのまま成り立つ：ローレンツ代数は Im H_ℂ で、ホッジ双対 ⋆ は H_ℂ の中心の複素スカラー ι の
    掛け算（`CFT.GeoRe.iota_bracket`。⋆ = ι はエルミート行列への作用から作った生成子で数値照合）。
  * τ₂ = τ₁∘κ は `CFT.G1.tau2` の定義そのもの（G1 で形式化済み）。
  * 候補のうち「対称な順序の一意性」は、命題帳に式の形が書かれておらず中身を特定できないため、この段では扱わない。
-/
import Mathlib
import CFT.Unification.SelfDualConnection

namespace CFT.L1

open Complex

/-! ### 位相と自己双対の流れ -/

/-- 【L1】c²/|c|² = e^{−2iθ}（c = 1 − i tan θ） -/
theorem phase_sq (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (1 + I * ((-(Real.sin θ / Real.cos θ) : ℝ) : ℂ)) ^ 2
      / ((Complex.normSq (1 + I * ((-(Real.sin θ / Real.cos θ) : ℝ) : ℂ)) : ℝ) : ℂ)
      = Complex.exp (-((2 * θ : ℝ) : ℂ) * I) := by
  have h1 := CFT.SelfDual.phase_lemma θ hc
  have hn : Complex.normSq (1 + I * ((-(Real.sin θ / Real.cos θ) : ℝ) : ℂ))
      = 1 / Real.cos θ ^ 2 := by
    rw [CFT.SelfDual.norm_c, neg_sq, div_pow]
    field_simp
  rw [hn, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, div_div_eq_mul_div, div_one,
    ← mul_pow, h1, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- 【L1】自己双対の流れ dc/dη = i(c² − 2c)（c = 1 − i tan η） -/
theorem selfDual_flow (η : ℝ) (hc : Real.cos η ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 : ℂ) + I * ((-Real.tan x : ℝ) : ℂ))
      (I * ((1 + I * ((-Real.tan η : ℝ) : ℂ)) ^ 2 - 2 * (1 + I * ((-Real.tan η : ℝ) : ℂ)))) η := by
  have ht : HasDerivAt Real.tan (1 / Real.cos η ^ 2) η := Real.hasDerivAt_tan hc
  have h2 : HasDerivAt (fun x : ℝ => ((-Real.tan x : ℝ) : ℂ)) ((-(1 / Real.cos η ^ 2) : ℝ) : ℂ) η :=
    ht.neg.ofReal_comp
  have h3 := (h2.const_mul I).const_add 1
  convert h3 using 1
  rw [CFT.SelfDual.curvature_real]
  have key : (1 + (-Real.tan η) ^ 2 : ℝ) = 1 / Real.cos η ^ 2 := by
    rw [neg_sq, Real.tan_eq_sin_div_cos, div_pow]
    field_simp
  rw [key, Complex.ofReal_neg, mul_neg]

/-! ### チャーン＝サイモンズの値 -/

/-- 4·CS(c) = 3c² − c³ -/
noncomputable def csFour (c : ℂ) : ℂ := 3 * c ^ 2 - c ^ 3

/-- 【L1】CS(0) = 0 -/
theorem csFour_zero : csFour 0 = 0 := by norm_num [csFour]

/-- 【L1】CS(2) = 1（4·CS = 4） -/
theorem csFour_two : csFour 2 = 4 := by norm_num [csFour]

/-- 【L1】4·dCS/dc = −3(c² − 2c)：CS の変分は曲率の係数 c² − 2c に比例 -/
theorem csFour_deriv (c : ℂ) :
    HasDerivAt (fun z : ℂ => 3 * z ^ 2 - z ^ 3) (-3 * (c ^ 2 - 2 * c)) c := by
  have h := ((hasDerivAt_pow 2 c).const_mul 3).sub (hasDerivAt_pow 3 c)
  convert h using 1
  norm_num <;> ring

/-- 【L1】Re(3c² − c³) − 2 = (x − 1)(3y² − (x − 1)² + 3)（c = x + iy） -/
theorem csFour_re (x y : ℝ) :
    (csFour ((x : ℂ) + (y : ℂ) * I)).re - 2 = (x - 1) * (3 * y ^ 2 - (x - 1) ^ 2 + 3) := by
  simp [csFour, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- 【L1】Re c = 1 なら Re CS = ½（4·Re CS = 2） -/
theorem re_cs_of_re_one (y : ℝ) : (csFour ((1 : ℝ) + (y : ℂ) * I)).re = 2 := by
  have h := csFour_re 1 y
  simp only [sub_self, zero_mul] at h
  linarith

/-- 【L1】帯 |x − 1| < √3 の中では Re CS = ½ ⇔ Re c = 1 -/
theorem re_cs_iff_in_strip (x y : ℝ) (hx : |x - 1| < Real.sqrt 3) :
    (csFour ((x : ℂ) + (y : ℂ) * I)).re = 2 ↔ x = 1 := by
  have h := csFour_re x y
  have hsq : (x - 1) ^ 2 < 3 := by
    have h1 := abs_lt.mp hx
    have h2 := sq_lt_sq' h1.1 h1.2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2
  have hQ : 0 < 3 * y ^ 2 - (x - 1) ^ 2 + 3 := by nlinarith [sq_nonneg y]
  constructor
  · intro hre
    have e : (x - 1) * (3 * y ^ 2 - (x - 1) ^ 2 + 3) = 0 := by linarith
    rcases mul_eq_zero.mp e with h3 | h3
    · linarith
    · linarith
  · intro hx1
    subst hx1
    linarith

/-- 【L1】帯の外の枝：実数 c = 1 + √3 は 4·CS = 2（Re CS = ½）だが c ≠ 2 − c -/
theorem extra_branch :
    (3 * (1 + Real.sqrt 3) ^ 2 - (1 + Real.sqrt 3) ^ 3 : ℝ) = 2 ∧
      (1 + Real.sqrt 3 : ℝ) ≠ 2 - (1 + Real.sqrt 3) := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · linear_combination (-Real.sqrt 3) * h
  · intro he
    linarith

/-! ### 自己双対への射影 -/

section Projection

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- P = ½(1 − iS) -/
noncomputable def selfDualProj (S : V →ₗ[ℂ] V) (x : V) : V :=
  (1 / 2 : ℂ) • (x - I • S x)

variable (S : V →ₗ[ℂ] V)

/-- P は加法的 -/
theorem selfDualProj_add (x y : V) :
    selfDualProj S (x + y) = selfDualProj S x + selfDualProj S y := by
  simp only [selfDualProj, map_add]
  module

/-- P は ℂ 線形 -/
theorem selfDualProj_smul (a : ℂ) (x : V) :
    selfDualProj S (a • x) = a • selfDualProj S x := by
  simp only [selfDualProj, map_smul]
  module

/-- 【L1】S² = −1 なら P² = P -/
theorem selfDualProj_idem (hS : ∀ x, S (S x) = -x) (x : V) :
    selfDualProj S (selfDualProj S x) = selfDualProj S x := by
  simp only [selfDualProj, map_smul, map_sub, hS]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num

/-- 【L1】S² = −1 なら SP = iP（P の像は S の固有値 i の空間） -/
theorem star_selfDualProj (hS : ∀ x, S (S x) = -x) (x : V) :
    S (selfDualProj S x) = I • selfDualProj S x := by
  simp only [selfDualProj, map_smul, map_sub, hS]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num

/-- 【L1】S と両立する双線形の括弧 B について P B(x, y) = B(Px, Py) -/
theorem selfDualProj_bracket (B : V →ₗ[ℂ] V →ₗ[ℂ] V) (hS : ∀ x, S (S x) = -x)
    (hB1 : ∀ x y, S (B x y) = B (S x) y) (hB2 : ∀ x y, B x (S y) = B (S x) y) (x y : V) :
    selfDualProj S (B x y) = B (selfDualProj S x) (selfDualProj S y) := by
  have k1 : ∀ x y, B x (S y) = S (B x y) := fun x y => by rw [hB2, hB1]
  have k2 : ∀ x y, B (S x) y = S (B x y) := fun x y => (hB1 x y).symm
  have k3 : ∀ x y, B (S x) (S y) = -B x y := fun x y => by
    rw [hB2, hS, map_neg, LinearMap.neg_apply]
  simp only [selfDualProj, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, k3, k1, k2, hS]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num

/-- S と可換な線形写像 D は P とも可換 -/
theorem selfDualProj_comm (D : V →ₗ[ℂ] V) (hD : ∀ x, D (S x) = S (D x)) (x : V) :
    D (selfDualProj S x) = selfDualProj S (D x) := by
  simp only [selfDualProj, map_smul, map_sub, hD]

/-- 曲率 R(ω) = Dω + ½B(ω, ω) -/
noncomputable def curv (D : V →ₗ[ℂ] V) (B : V →ₗ[ℂ] V →ₗ[ℂ] V) (ω : V) : V :=
  D ω + (1 / 2 : ℂ) • B ω ω

/-- 【L1】P R(ω) = R(Pω)：自己双対の部分の曲率は、接続の自己双対の部分の曲率 -/
theorem selfDualProj_curvature (D : V →ₗ[ℂ] V) (B : V →ₗ[ℂ] V →ₗ[ℂ] V)
    (hS : ∀ x, S (S x) = -x) (hD : ∀ x, D (S x) = S (D x))
    (hB1 : ∀ x y, S (B x y) = B (S x) y) (hB2 : ∀ x y, B x (S y) = B (S x) y) (ω : V) :
    selfDualProj S (curv D B ω) = curv D B (selfDualProj S ω) := by
  unfold curv
  rw [selfDualProj_add, selfDualProj_smul, selfDualProj_bracket S B hS hB1 hB2,
    selfDualProj_comm S D hD]

end Projection

end CFT.L1
