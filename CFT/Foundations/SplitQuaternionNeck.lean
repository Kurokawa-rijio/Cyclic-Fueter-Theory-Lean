/-
  土台④：首の AdS₂ を、分解型四元数 ℍ_s = ℍ[ℝ, −1, 1]（i² = −1、J² = K² = 1、K = iJ）から描く。

  ℍ_s は複素四元数 ℍ[ℂ] の部分環（J = I j、K = I k、`toH`）で、土台①・②と同じ代数の別の切り口である。
    1. `split_rel`・`split_bracket`：i² = −1、J² = K² = 1、[i/2, J/2] = K/2、[i/2, K/2] = −J/2、[J/2, K/2] = −i/2。
       首と帽子の三つの共形 Killing ベクトル（`ConformalKillingBracket.sl2_bracket_relations`）と同じ交換関係
    2. g = e^{iτ/2} e^{Kx/2}（`gs`）は単位元で、Θ = ḡ dg は Θ_τ = (cosh x i − sinh x J)/2、Θ_x = K/2（`gs_deriv`・`Theta_t`・`Theta_x`）
       `maurer_cartan_split`：∂_τΘ_x − ∂_xΘ_τ + [Θ_τ, Θ_x] = 0。K と i の成分が枠 (cosh x dτ, dx) の捩れ 0、
       J の成分が接続 ω = sinh x dτ の曲率 −1 を表す（読み方は説明で、定理は成分の式）
    3. `ads_metric`・`hyp_metric`：軌道 n = g J ḡ の計量の符号を変えたものが −cosh²x dτ² + dx²（AdS₂）、n = g i ḡ の計量は sinh²x dτ² + dx²（H²）。内積は ⟨a, b⟩ = Re(ab)
    4. `dilaton_split`・`dilaton_square`・`orbit_unit`（X.13）：首の dilaton φ = A sin t + cos t(B cosh z + C sinh z) は、Z = −C i + A J + B K と
       首の点 n(t, z) の積のスカラー部分で、不変量 A² + B² − C² は Z² に等しい。三つの類は Z² の符号で分かれる（`split_class`）

  断り：半径 ℓ = 1。計量 AdS₂ × S² が Einstein–Yang–Mills の解であることは、ここには含まない
-/
import CFT.Foundations.QuaternionEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.QSplit

open Real

/-- 分解型四元数 -/
abbrev Hs := QuaternionAlgebra ℝ (-1) 1

def iS : Hs := ⟨0, 1, 0, 0⟩
def JS : Hs := ⟨0, 0, 1, 0⟩
def KS : Hs := ⟨0, 0, 0, 1⟩

/-- 分解型四元数の関係式 -/
theorem split_rel : iS * iS = -1 ∧ JS * JS = 1 ∧ KS * KS = 1 ∧ iS * JS = KS := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [iS, JS, KS]

/-- 交換関係 -/
theorem split_bracket :
    ((1 / 2 : ℝ) • iS) * ((1 / 2 : ℝ) • JS) - ((1 / 2 : ℝ) • JS) * ((1 / 2 : ℝ) • iS) = (1 / 2 : ℝ) • KS ∧
    ((1 / 2 : ℝ) • iS) * ((1 / 2 : ℝ) • KS) - ((1 / 2 : ℝ) • KS) * ((1 / 2 : ℝ) • iS) = -((1 / 2 : ℝ) • JS) ∧
    ((1 / 2 : ℝ) • JS) * ((1 / 2 : ℝ) • KS) - ((1 / 2 : ℝ) • KS) * ((1 / 2 : ℝ) • JS) = -((1 / 2 : ℝ) • iS) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [iS, JS, KS] <;> norm_num

/-- ℍ_s は ℍ[ℂ] の部分環：J = I j、K = I k -/
def toH (x : Hs) : Quaternion ℂ := ⟨⟨x.re, 0⟩, ⟨x.imI, 0⟩, ⟨0, x.imJ⟩, ⟨0, x.imK⟩⟩

theorem toH_mul (x y : Hs) : toH (x * y) = toH x * toH y := by
  ext <;> apply Complex.ext <;> simp [toH] <;> ring
theorem toH_one : toH 1 = 1 := by ext <;> apply Complex.ext <;> simp [toH]
theorem toH_add (x y : Hs) : toH (x + y) = toH x + toH y := by ext <;> apply Complex.ext <;> simp [toH]
theorem toH_inj {x y : Hs} (h : toH x = toH y) : x = y := by
  have h0 := congrArg (fun z : Quaternion ℂ => z.re.re) h
  have h1 := congrArg (fun z : Quaternion ℂ => z.imI.re) h
  have h2 := congrArg (fun z : Quaternion ℂ => z.imJ.im) h
  have h3 := congrArg (fun z : Quaternion ℂ => z.imK.im) h
  exact QuaternionAlgebra.ext h0 h1 h2 h3

/-! ### 群の元 g と Θ = ḡ dg -/

/-- g = e^{iτ/2} e^{Kx/2} -/
noncomputable def gs (τ x : ℝ) : Hs :=
  ⟨cos (τ / 2) * cosh (x / 2), sin (τ / 2) * cosh (x / 2), -(sin (τ / 2) * sinh (x / 2)), cos (τ / 2) * sinh (x / 2)⟩
/-- ∂_τ g -/
noncomputable def gt (τ x : ℝ) : Hs :=
  ⟨-(sin (τ / 2) * cosh (x / 2)) / 2, cos (τ / 2) * cosh (x / 2) / 2, -(cos (τ / 2) * sinh (x / 2)) / 2, -(sin (τ / 2) * sinh (x / 2)) / 2⟩
/-- ∂_x g -/
noncomputable def gx (τ x : ℝ) : Hs :=
  ⟨cos (τ / 2) * sinh (x / 2) / 2, sin (τ / 2) * sinh (x / 2) / 2, -(sin (τ / 2) * cosh (x / 2)) / 2, cos (τ / 2) * cosh (x / 2) / 2⟩

theorem hc (y : ℝ) : HasDerivAt (fun y => cos (y / 2)) (-sin (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).cos
theorem hs (y : ℝ) : HasDerivAt (fun y => sin (y / 2)) (cos (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).sin
theorem hch (y : ℝ) : HasDerivAt (fun y => cosh (y / 2)) (sinh (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).cosh
theorem hsh (y : ℝ) : HasDerivAt (fun y => sinh (y / 2)) (cosh (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).sinh

/-- `gt`・`gx` は g の成分の本当の偏微分 -/
theorem gs_deriv (τ x : ℝ) :
    (HasDerivAt (fun y => (gs y x).re) (gt τ x).re τ ∧ HasDerivAt (fun y => (gs y x).imI) (gt τ x).imI τ ∧
      HasDerivAt (fun y => (gs y x).imJ) (gt τ x).imJ τ ∧ HasDerivAt (fun y => (gs y x).imK) (gt τ x).imK τ) ∧
    (HasDerivAt (fun y => (gs τ y).re) (gx τ x).re x ∧ HasDerivAt (fun y => (gs τ y).imI) (gx τ x).imI x ∧
      HasDerivAt (fun y => (gs τ y).imJ) (gx τ x).imJ x ∧ HasDerivAt (fun y => (gs τ y).imK) (gx τ x).imK x) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((hc τ).mul_const (cosh (x / 2))).congr_deriv (by simp only [gt]; ring)
  · exact ((hs τ).mul_const (cosh (x / 2))).congr_deriv (by simp only [gt]; ring)
  · exact ((hs τ).mul_const (sinh (x / 2))).neg.congr_deriv (by simp only [gt]; ring)
  · exact ((hc τ).mul_const (sinh (x / 2))).congr_deriv (by simp only [gt]; ring)
  · exact ((hch x).const_mul (cos (τ / 2))).congr_deriv (by simp only [gx]; ring)
  · exact ((hch x).const_mul (sin (τ / 2))).congr_deriv (by simp only [gx]; ring)
  · exact ((hsh x).const_mul (sin (τ / 2))).neg.congr_deriv (by simp only [gx]; ring)
  · exact ((hsh x).const_mul (cos (τ / 2))).congr_deriv (by simp only [gx]; ring)

theorem dbl (x : ℝ) : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 ∧ sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
  have h : x = 2 * (x / 2) := by ring
  constructor
  · conv_lhs => rw [h, cosh_two_mul]
  · conv_lhs => rw [h, sinh_two_mul]

theorem gs_unit (τ x : ℝ) : star (gs τ x) * gs τ x = 1 := by
  have h1 := sin_sq_add_cos_sq (τ / 2)
  have h2 := cosh_sq_sub_sinh_sq (x / 2)
  ext <;> simp [gs]
  · linear_combination (cosh (x / 2) ^ 2 - sinh (x / 2) ^ 2) * h1 + h2
  · ring
  · ring
  · ring

/-- Θ_τ = ḡ ∂_τ g = (cosh x i − sinh x J)/2 -/
theorem Theta_t (τ x : ℝ) : star (gs τ x) * gt τ x = ⟨0, cosh x / 2, -(sinh x) / 2, 0⟩ := by
  have h1 := sin_sq_add_cos_sq (τ / 2)
  rw [(dbl x).1, (dbl x).2]
  ext <;> simp [gs, gt]
  · ring
  · linear_combination (cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2) / 2 * h1
  · linear_combination -(sinh (x / 2) * cosh (x / 2)) * h1
  · ring

/-- Θ_x = ḡ ∂_x g = K/2 -/
theorem Theta_x (τ x : ℝ) : star (gs τ x) * gx τ x = ⟨0, 0, 0, 1 / 2⟩ := by
  have h1 := sin_sq_add_cos_sq (τ / 2)
  have h2 := cosh_sq_sub_sinh_sq (x / 2)
  ext <;> simp [gs, gx]
  · ring
  · ring
  · ring
  · linear_combination (cosh (x / 2) ^ 2 - sinh (x / 2) ^ 2) / 2 * h1 + 1 / 2 * h2

/-- ∂_xΘ_τ の成分 -/
theorem Theta_t_deriv (x : ℝ) : HasDerivAt (fun y => cosh y / 2) (sinh x / 2) x ∧ HasDerivAt (fun y => -(sinh y) / 2) (-(cosh x) / 2) x :=
  ⟨(hasDerivAt_cosh x).div_const 2, (hasDerivAt_sinh x).neg.div_const 2⟩

/-- Maurer–Cartan の式 ∂_τΘ_x − ∂_xΘ_τ + [Θ_τ, Θ_x] = 0（∂_τΘ_x = 0） -/
theorem maurer_cartan_split (x : ℝ) :
    let Θt : Hs := ⟨0, cosh x / 2, -(sinh x) / 2, 0⟩;
    let Θx : Hs := ⟨0, 0, 0, 1 / 2⟩;
    -(⟨0, sinh x / 2, -(cosh x) / 2, 0⟩ : Hs) + (Θt * Θx - Θx * Θt) = 0 := by
  ext <;> simp <;> ring

/-! ### 軌道の計量 -/

/-- 符号 (−, +, +) の内積：⟨a, b⟩ = Re(a b)。純虚の元で −a_i b_i + a_J b_J + a_K b_K -/
def ip (a b : Hs) : ℝ := (a * b).re

/-- 軌道 n = g X ḡ の微分 p X ḡ + g X p̄（p = ∂g） -/
def dorb (X g p : Hs) : Hs := p * X * star g + g * X * star p

/-- 計量は Θ だけで書ける：dn = g [Θ, X] ḡ -/
theorem dorb_eq {X g p : Hs} (hX : star X = -X) (hg : star g * g = 1) (hg' : g * star g = 1) (hp : star (star g * p) = -(star g * p)) :
    dorb X g p = g * ((star g * p) * X - X * (star g * p)) * star g := by
  have e1 : p = g * (star g * p) := by rw [← mul_assoc, hg', one_mul]
  have e2 : star p = -(star g * p) * star g := by
    conv_lhs => rw [e1, star_mul, hp]
  unfold dorb
  rw [e2]
  conv_lhs => rw [show p * X * star g = g * (star g * p) * X * star g by rw [← mul_assoc, hg', one_mul]]
  noncomm_ring

theorem gs_unit' (τ x : ℝ) : gs τ x * star (gs τ x) = 1 := by
  have h1 := sin_sq_add_cos_sq (τ / 2)
  have h2 := cosh_sq_sub_sinh_sq (x / 2)
  ext <;> simp [gs]
  · linear_combination (cosh (x / 2) ^ 2 - sinh (x / 2) ^ 2) * h1 + h2
  · ring
  · ring
  · ring

theorem re_conj {g : Hs} (hg : star g * g = 1) (a b : Hs) : ip (g * a * star g) (g * b * star g) = ip a b := by
  have c : ∀ y z : Hs, (y * z).re = (z * y).re := by intro y z; simp; ring
  unfold ip
  have e : g * a * star g * (g * b * star g) = g * (a * b * star g) := by
    calc _ = g * a * (star g * g) * b * star g := by noncomm_ring
      _ = _ := by rw [hg]; noncomm_ring
  rw [e, c]
  have e2 : a * b * star g * g = a * b := by rw [mul_assoc, hg, mul_one]
  rw [e2]

/-- AdS₂：n = g J ḡ について −⟨dn, dn⟩ = −cosh²x dτ² + dx² -/
theorem ads_metric (τ x : ℝ) :
    ip (dorb JS (gs τ x) (gt τ x)) (dorb JS (gs τ x) (gt τ x)) = cosh x ^ 2 ∧
    ip (dorb JS (gs τ x) (gt τ x)) (dorb JS (gs τ x) (gx τ x)) = 0 ∧
    ip (dorb JS (gs τ x) (gx τ x)) (dorb JS (gs τ x) (gx τ x)) = -1 := by
  have hX : star JS = -JS := by ext <;> simp [JS]
  have h1 : star (star (gs τ x) * gt τ x) = -(star (gs τ x) * gt τ x) := by rw [Theta_t]; ext <;> simp
  have h2 : star (star (gs τ x) * gx τ x) = -(star (gs τ x) * gx τ x) := by rw [Theta_x]; ext <;> simp
  rw [dorb_eq hX (gs_unit τ x) (gs_unit' τ x) h1, dorb_eq hX (gs_unit τ x) (gs_unit' τ x) h2]
  simp only [re_conj (gs_unit τ x), Theta_t, Theta_x]
  refine ⟨?_, ?_, ?_⟩ <;> simp [ip, JS] <;> ring

/-- H²：n = g i ḡ の計量は sinh²x dτ² + dx² -/
theorem hyp_metric (τ x : ℝ) :
    ip (dorb iS (gs τ x) (gt τ x)) (dorb iS (gs τ x) (gt τ x)) = sinh x ^ 2 ∧
    ip (dorb iS (gs τ x) (gt τ x)) (dorb iS (gs τ x) (gx τ x)) = 0 ∧
    ip (dorb iS (gs τ x) (gx τ x)) (dorb iS (gs τ x) (gx τ x)) = 1 := by
  have hX : star iS = -iS := by ext <;> simp [iS]
  have h1 : star (star (gs τ x) * gt τ x) = -(star (gs τ x) * gt τ x) := by rw [Theta_t]; ext <;> simp
  have h2 : star (star (gs τ x) * gx τ x) = -(star (gs τ x) * gx τ x) := by rw [Theta_x]; ext <;> simp
  rw [dorb_eq hX (gs_unit τ x) (gs_unit' τ x) h1, dorb_eq hX (gs_unit τ x) (gs_unit' τ x) h2]
  simp only [re_conj (gs_unit τ x), Theta_t, Theta_x]
  refine ⟨?_, ?_, ?_⟩ <;> simp [ip, iS] <;> ring

/-! ### 首の dilaton と Killing ベクトルの三つの類 -/

/-- 首の点 n(t, z)（同期座標）：純虚で n² = 1 -/
noncomputable def nk (t z : ℝ) : Hs := ⟨0, cos t * sinh z, sin t, cos t * cosh z⟩

theorem orbit_unit (t z : ℝ) : nk t z * nk t z = 1 := by
  have h1 := sin_sq_add_cos_sq t
  have h2 := cosh_sq_sub_sinh_sq z
  ext <;> simp [nk]
  · linear_combination cos t ^ 2 * h2 + h1
  · ring
  · ring
  · ring

/-- dilaton を決める元 Z = −C i + A J + B K -/
def Zk (A B C : ℝ) : Hs := ⟨0, -C, A, B⟩

/-- 首の dilaton は Z と n の積のスカラー部分 -/
theorem dilaton_split (A B C t z : ℝ) : (Zk A B C * nk t z).re = A * sin t + cos t * (B * cosh z + C * sinh z) := by
  simp [Zk, nk]; ring

/-- 不変量は Z² -/
theorem dilaton_square (A B C : ℝ) : Zk A B C * Zk A B C = ((A ^ 2 + B ^ 2 - C ^ 2 : ℝ) : Hs) := by
  ext <;> simp only [Zk, QuaternionAlgebra.mul_re, QuaternionAlgebra.mul_imI, QuaternionAlgebra.mul_imJ, QuaternionAlgebra.mul_imK,
    QuaternionAlgebra.coe_re, QuaternionAlgebra.coe_imI, QuaternionAlgebra.coe_imJ, QuaternionAlgebra.coe_imK] <;> ring

/-- 三つの類は Z² の符号：K（正、双曲的）、K + i（0、放物的）、i（負、楕円的） -/
theorem split_class : Zk 0 1 0 * Zk 0 1 0 = 1 ∧ Zk 0 1 1 * Zk 0 1 1 = 0 ∧ Zk 0 0 1 * Zk 0 0 1 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Zk]

end CFT.QSplit
