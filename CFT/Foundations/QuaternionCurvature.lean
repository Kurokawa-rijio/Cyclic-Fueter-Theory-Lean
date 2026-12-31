/-
  土台①の 2 段目：複素四元数の曲率と、座標の計量から作った曲率の一致。

  S は可換環で、互いに可換な四つの導分 D₀,…,D₃ をもつ（例：開集合の上の滑らかな関数の環と偏微分）。
  枠は e^a_m ∈ S（`e`、逆は `h`）、接続は A_m = (p_m + I q_m)·(i, j, k)、p, q は S に値をとる。計量は g = eᵀ η e。
    1. `bracket_im`・`Om_bracket`：四元数の交換子 [A, A'] は、行列 Ω の交換子に対応する
    2. `Om_curv`：F = dA + A∧A（成分は `cP`・`cQ`）の行列は、Ω の曲率 dΩ + Ω∧Ω
    3. `gauge_curv`：Γ = e⁻¹(de + Ωe) の曲率は e⁻¹(dΩ + Ω∧Ω)e
    4. `gamma_symm`・`gamma_metric`・`gamma_lower`：Γ は計量を保つ（捩れ 0 は不要）。A が捩れ 0 なら、Γ は対称で、Christoffel 記号に一致する
    5. `chr2_eq`・`dchr2_eq`：計量の jet（`MetricJet`）から作った Christoffel 記号とその微分は、Γ とその微分の値
    6. `ricci_eq`・`einstein_eq`：座標の Ricci・Einstein テンソル（`DiagonalMetricCurvature.ricciOf`・`einsteinOf`）は、
       四元数の曲率 F から作った `QEinstein.Ric`・`QEinstein.G` を枠で移したもの。計量に等長対称性（Killing ベクトル）は仮定しない

  断り：枠 e が与えられ、可逆であることを仮定する。捩れ 0 の接続 p, q が S の中にあることも、このファイルでは仮定。
  2 が S で可逆なら、存在は `QuaternionEinsteinHeadline.lean` の `exists_connection` が示す。
  S に値をとる F は、四元数としてではなく成分 `cP`・`cQ` で定義した。交換子の形は、実数値の `bracket_im` と同じ式である。
  等式は点 φ ごと。S は導分で閉じるので、例は C^∞ 級の関数。D と φ を偏微分と点での評価に取ったときに普通の jet になる
-/
import CFT.Foundations.QuaternionEinstein
import CFT.Geometry.DiagonalMetricCurvature
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.NoncommRing

set_option maxHeartbeats 1600000

namespace CFT.QEinstein

open Quaternion Finset Matrix

/-! ### 交換子 -/

/-- 外積 -/
def cross {S : Type*} [Ring S] (x y : Fin 3 → S) : Fin 3 → S := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- 四元数の交換子 [A, A'] = 2(p×p' − q×q') + 2I(p×q' + q×p') -/
theorem bracket_im (p q p' q' : Fin 3 → ℝ) :
    im p q * im p' q' - im p' q' * im p q
      = im (fun n => 2 * (cross p p' n - cross q q' n)) (fun n => 2 * (cross p q' n + cross q p' n)) := by
  ext <;> apply Complex.ext <;> simp [im, cross] <;> ring

variable {S : Type*} [CommRing S]

/-- Ω を行列とみたもの -/
def OM (p q : Fin 3 → S) : Matrix (Fin 4) (Fin 4) S := Matrix.of (Om p q)

theorem Om_bracket (p q p' q' : Fin 3 → S) :
    OM p q * OM p' q' - OM p' q' * OM p q
      = OM (fun n => 2 * (cross p p' n - cross q q' n)) (fun n => 2 * (cross p q' n + cross q p' n)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OM, Om, cross, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ### 曲率 -/

variable (D : Fin 4 → Derivation ℤ S S)

/-- 行列の成分ごとの微分 -/
def dM (m : Fin 4) (X : Matrix (Fin 4) (Fin 4) S) : Matrix (Fin 4) (Fin 4) S := X.map (D m)

theorem dM_mul (m : Fin 4) (X Y : Matrix (Fin 4) (Fin 4) S) : dM D m (X * Y) = dM D m X * Y + X * dM D m Y := by
  ext i j
  simp only [dM, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dM_add (m : Fin 4) (X Y : Matrix (Fin 4) (Fin 4) S) : dM D m (X + Y) = dM D m X + dM D m Y := by
  ext i j; simp [dM]

theorem dM_one (m : Fin 4) : dM D m (1 : Matrix (Fin 4) (Fin 4) S) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [dM]
  · simp [dM, Matrix.one_apply_ne hij]

theorem dM_comm (hD : ∀ m n x, D m (D n x) = D n (D m x)) (m n : Fin 4) (X : Matrix (Fin 4) (Fin 4) S) :
    dM D m (dM D n X) = dM D n (dM D m X) := by
  ext i j; simp [dM, hD m n]

/-- 行列の接続の曲率 dΓ + Γ∧Γ -/
def cM (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) S) (m n : Fin 4) : Matrix (Fin 4) (Fin 4) S :=
  dM D m (Γ n) - dM D n (Γ m) + (Γ m * Γ n - Γ n * Γ m)

/-- 曲率 F = dA + A∧A の成分（p の側） -/
def cP (p q : Fin 4 → Fin 3 → S) (m n : Fin 4) (k : Fin 3) : S :=
  D m (p n k) - D n (p m k) + 2 * (cross (p m) (p n) k - cross (q m) (q n) k)
/-- 曲率 F = dA + A∧A の成分（q の側） -/
def cQ (p q : Fin 4 → Fin 3 → S) (m n : Fin 4) (k : Fin 3) : S :=
  D m (q n k) - D n (q m k) + 2 * (cross (p m) (q n) k + cross (q m) (p n) k)

theorem Om_curv (p q : Fin 4 → Fin 3 → S) (m n : Fin 4) :
    cM D (fun m => OM (p m) (q m)) m n = OM (cP D p q m n) (cQ D p q m n) := by
  have two : ∀ (m : Fin 4) (x : S), D m (2 * x) = 2 * D m x := fun m x => by
    rw [two_mul, map_add, two_mul]
  unfold cM
  rw [Om_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OM, Om, dM, cP, cQ, two] <;> ring

variable {e h : Matrix (Fin 4) (Fin 4) S}

/-- 枠で移した接続 Γ_m = e⁻¹(∂_m e + Ω_m e) -/
def Gam (e h : Matrix (Fin 4) (Fin 4) S) (w : Fin 4 → Matrix (Fin 4) (Fin 4) S) (m : Fin 4) : Matrix (Fin 4) (Fin 4) S :=
  h * (dM D m e + w m * e)

theorem dM_inv (he : e * h = 1) (hh : h * e = 1) (m : Fin 4) : dM D m h = -(h * dM D m e * h) := by
  have k := dM_mul D m h e
  rw [hh, dM_one] at k
  calc dM D m h = dM D m h * (e * h) := by rw [he, mul_one]
    _ = (dM D m h * e + h * dM D m e) * h - h * dM D m e * h := by noncomm_ring
    _ = _ := by rw [← k]; simp

/-- 枠で移すと、曲率は e⁻¹(dΩ + Ω∧Ω)e になる -/
theorem gauge_curv (hD : ∀ m n x, D m (D n x) = D n (D m x)) (he : e * h = 1) (hh : h * e = 1)
    (w : Fin 4 → Matrix (Fin 4) (Fin 4) S) (m n : Fin 4) :
    cM D (Gam D e h w) m n = h * cM D w m n * e := by
  have k : ∀ m n, dM D m (Gam D e h w n) + Gam D e h w m * Gam D e h w n
      = h * (dM D m (dM D n e) + dM D m (w n) * e + w n * dM D m e + w m * dM D n e + w m * w n * e) := by
    intro m n
    unfold Gam
    rw [dM_mul, dM_add, dM_mul, dM_inv D he hh]
    calc _ = h * (dM D m (dM D n e) + (dM D m (w n) * e + w n * dM D m e)) + h * w m * (e * h) * (dM D n e + w n * e) := by noncomm_ring
      _ = _ := by rw [he]; noncomm_ring
  calc cM D (Gam D e h w) m n
      = (dM D m (Gam D e h w n) + Gam D e h w m * Gam D e h w n) - (dM D n (Gam D e h w m) + Gam D e h w n * Gam D e h w m) := by
        unfold cM; abel
    _ = _ := by
        rw [k, k, dM_comm D hD m n]
        unfold cM
        noncomm_ring

/-! ### Γ は Christoffel 記号 -/

/-- 計量の符号の行列 -/
def ET : Matrix (Fin 4) (Fin 4) S := Matrix.diagonal ![-1, 1, 1, 1]

/-- 計量 g = eᵀ η e -/
def met (e : Matrix (Fin 4) (Fin 4) S) : Matrix (Fin 4) (Fin 4) S := eᵀ * ET * e

theorem OM_eta (p q : Fin 3 → S) : ET * OM p q + (OM p q)ᵀ * ET = 0 := by
  ext i j
  simp only [ET, OM, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [Om]

theorem met_symm (e : Matrix (Fin 4) (Fin 4) S) : (met e)ᵀ = met e := by
  unfold met ET
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem dM_tr (m : Fin 4) (X : Matrix (Fin 4) (Fin 4) S) : dM D m Xᵀ = (dM D m X)ᵀ := by ext i j; rfl

theorem dM_ET (m : Fin 4) : dM D m (ET : Matrix (Fin 4) (Fin 4) S) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dM, ET, Matrix.diagonal]

/-- Γ は計量を保つ：∂_m g = gΓ_m + Γ_mᵀ g -/
theorem gamma_metric (he : e * h = 1) (p q : Fin 4 → Fin 3 → S) (m : Fin 4) :
    dM D m (met e) = met e * Gam D e h (fun m => OM (p m) (q m)) m + (Gam D e h (fun m => OM (p m) (q m)) m)ᵀ * met e := by
  have he' : hᵀ * eᵀ = 1 := by rw [← Matrix.transpose_mul, he, Matrix.transpose_one]
  have k := OM_eta (p m) (q m)
  have a1 : met e * Gam D e h (fun m => OM (p m) (q m)) m = eᵀ * ET * (dM D m e + OM (p m) (q m) * e) := by
    unfold met Gam
    calc _ = eᵀ * ET * (e * h) * (dM D m e + OM (p m) (q m) * e) := by noncomm_ring
      _ = _ := by rw [he, mul_one]
  have a2 : (Gam D e h (fun m => OM (p m) (q m)) m)ᵀ * met e = ((dM D m e)ᵀ + eᵀ * (OM (p m) (q m))ᵀ) * ET * e := by
    unfold met Gam
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul]
    calc _ = ((dM D m e)ᵀ + eᵀ * (OM (p m) (q m))ᵀ) * (hᵀ * eᵀ) * ET * e := by noncomm_ring
      _ = _ := by rw [he', mul_one]
  rw [a1, a2]
  unfold met
  rw [dM_mul, dM_mul, dM_ET, dM_tr]
  calc _ = eᵀ * ET * dM D m e + (dM D m e)ᵀ * ET * e + eᵀ * 0 * e := by noncomm_ring
    _ = _ := by rw [← k]; noncomm_ring

/-- 捩れ 0：de^a + Ω^a_b ∧ e^b = 0 -/
def TF (e : Matrix (Fin 4) (Fin 4) S) (p q : Fin 4 → Fin 3 → S) : Prop :=
  ∀ a m n, D m (e a n) - D n (e a m) + ((OM (p m) (q m) * e) a n - (OM (p n) (q n) * e) a m) = 0

/-- 捩れ 0 なら Γ^l_{mn} = Γ^l_{nm} -/
theorem gamma_symm {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (l m n : Fin 4) :
    Gam D e h (fun m => OM (p m) (q m)) m l n = Gam D e h (fun m => OM (p m) (q m)) n l m := by
  unfold Gam
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have t := T a m n
  simp only [Matrix.add_apply, dM, Matrix.map_apply]
  linear_combination t

/-- 添字を下げた Γ は第 1 種の Christoffel 記号の 2 倍：2 g_{al}Γ^l_{bc} = ∂_b g_ac + ∂_c g_ab − ∂_a g_bc -/
theorem gamma_lower (he : e * h = 1) {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (a b c : Fin 4) :
    2 * (met e * Gam D e h (fun m => OM (p m) (q m)) b) a c
      = D b (met e a c) + D c (met e a b) - D a (met e b c) := by
  set Γ := Gam D e h (fun m => OM (p m) (q m)) with hΓ
  have s : ∀ i j, met e i j = met e j i := fun i j => congrFun (congrFun (met_symm e) j) i
  have low : ∀ m i j, (met e * Γ m) i j = (met e * Γ j) i m := by
    intro m i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hΓ, gamma_symm D T]
  have c1 : ∀ m i j, D m (met e i j) = (met e * Γ m) i j + (met e * Γ m) j i := by
    intro m i j
    have k := congrFun (congrFun (gamma_metric D he p q m) i) j
    rw [← hΓ, Matrix.add_apply] at k
    have k2 : ((Γ m)ᵀ * met e) i j = (met e * Γ m) j i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply, s l j, mul_comm]
    rw [k2] at k
    exact k
  rw [c1, c1, c1, low c a b, low a b c, low a c b]
  ring

/-! ### 座標の Ricci と Einstein テンソル -/

/-- 逆計量 g⁻¹ = e⁻¹ η (e⁻¹)ᵀ -/
def imet (h : Matrix (Fin 4) (Fin 4) S) : Matrix (Fin 4) (Fin 4) S := h * ET * hᵀ

theorem ET_sq : (ET : Matrix (Fin 4) (Fin 4) S) * ET = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ET, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, Matrix.one_apply]

theorem imet_met (he : e * h = 1) (hh : h * e = 1) : imet h * met e = 1 := by
  have he' : hᵀ * eᵀ = 1 := by rw [← Matrix.transpose_mul, he, Matrix.transpose_one]
  unfold imet met
  calc _ = h * ET * (hᵀ * eᵀ) * ET * e := by noncomm_ring
    _ = h * (ET * ET) * e := by rw [he']; noncomm_ring
    _ = 1 := by rw [ET_sq, mul_one, hh]

/-- Γ^a_{bc} の 2 倍 = Σ_d g^{ad}(∂_b g_dc + ∂_c g_db − ∂_d g_bc) -/
theorem gamma_chr (he : e * h = 1) (hh : h * e = 1) {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (a b c : Fin 4) :
    2 * Gam D e h (fun m => OM (p m) (q m)) b a c
      = ∑ d, imet h a d * (D b (met e d c) + D c (met e d b) - D d (met e b c)) := by
  have k : Gam D e h (fun m => OM (p m) (q m)) b = imet h * (met e * Gam D e h (fun m => OM (p m) (q m)) b) := by
    rw [← Matrix.mul_assoc, imet_met he hh, Matrix.one_mul]
  rw [k, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← gamma_lower D he T d b c]
  ring

/-- 点 φ : S → ℝ での計量の jet -/
def jetAt (φ : S →+* ℝ) (e h : Matrix (Fin 4) (Fin 4) S) : CFT.Classical.MetricJet 4 where
  ginv := fun a b => φ (imet h a b)
  dginv := fun c a b => φ (D c (imet h a b))
  dg := fun c a b => φ (D c (met e a b))
  ddg := fun x c a b => φ (D x (D c (met e a b)))
  dg_symm := fun c a b => congrArg (fun y => φ (D c y)) (congrFun (congrFun (met_symm e) b) a)
  ddg_symm := fun x c a b => congrArg (fun y => φ (D x (D c y))) (congrFun (congrFun (met_symm e) b) a)

/-- 計量から作った Christoffel 記号は、四元数の接続から作った Γ の値 -/
theorem chr2_eq (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1) {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (a b c : Fin 4) :
    (jetAt D φ e h).chr2 a b c = φ (Gam D e h (fun m => OM (p m) (q m)) b a c) := by
  have k := congrArg φ (gamma_chr D he hh T a b c)
  simp only [_root_.map_mul, map_ofNat, _root_.map_sum, _root_.map_add, _root_.map_sub] at k
  have k2 : (jetAt D φ e h).chr2 a b c = (∑ d, φ (imet h a d) * (φ (D b (met e d c)) + φ (D c (met e d b)) - φ (D d (met e b c)))) / 2 := by
    unfold CFT.Classical.MetricJet.chr2 CFT.Classical.MetricJet.chr1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by simp only [jetAt]; ring
  rw [k2, ← k]
  ring

/-- その微分 -/
theorem dchr2_eq (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1) {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (x a b c : Fin 4) :
    (jetAt D φ e h).dchr2 x a b c = φ (D x (Gam D e h (fun m => OM (p m) (q m)) b a c)) := by
  have k := congrArg (fun y => φ (D x y)) (gamma_chr D he hh T a b c)
  simp only [two_mul, _root_.map_sum, Derivation.leibniz, smul_eq_mul, _root_.map_mul, _root_.map_add, _root_.map_sub] at k
  have k2 : (jetAt D φ e h).dchr2 x a b c
      = (∑ d, (φ (imet h a d) * (φ (D x (D b (met e d c))) + φ (D x (D c (met e d b))) - φ (D x (D d (met e b c))))
        + (φ (D b (met e d c)) + φ (D c (met e d b)) - φ (D d (met e b c))) * φ (D x (imet h a d)))) / 2 := by
    unfold CFT.Classical.MetricJet.dchr2 CFT.Classical.MetricJet.dchr1 CFT.Classical.MetricJet.chr1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by simp only [jetAt]; ring
  rw [k2, ← k]
  ring

/-- 曲率の枠の成分：Σ_mn e⁻¹(m, a) e⁻¹(n, b) F_mn の値 -/
def fr (φ : S →+* ℝ) (h : Matrix (Fin 4) (Fin 4) S) (c : Fin 4 → Fin 4 → Fin 3 → S) (a b : Fin 4) (k : Fin 3) : ℝ :=
  ∑ m, ∑ n, φ (h m a) * φ (h n b) * φ (c m n k)

theorem Om_fr (φ : S →+* ℝ) (P Q : Fin 4 → Fin 4 → Fin 3 → S) (a b i j : Fin 4) :
    Om (fr φ h P a b) (fr φ h Q a b) i j = ∑ m, ∑ n, φ (h m a) * φ (h n b) * φ (OM (P m n) (Q m n) i j) := by
  have two : φ 2 = 2 := map_ofNat φ 2
  fin_cases i <;> fin_cases j <;> simp [Om, OM, fr, two, Finset.mul_sum] <;>
    (try rw [← Finset.sum_neg_distrib]) <;>
    refine Finset.sum_congr rfl fun m _ => ?_ <;>
    (try rw [← Finset.sum_neg_distrib]) <;>
    refine Finset.sum_congr rfl fun n _ => ?_ <;> ring

/-- 座標の Ricci は、四元数の曲率 F = dA + A∧A から作った Ricci を枠で移したもの -/
theorem ricci_eq (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1)
    {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (b d : Fin 4) :
    CFT.DiagonalMetricCurvature.ricciOf (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 b d
      = ∑ c, ∑ y, φ (e c b) * φ (e y d) * Ric (fr φ h (cP D p q)) (fr φ h (cQ D p q)) c y := by
  set w : Fin 4 → Matrix (Fin 4) (Fin 4) S := fun m => OM (p m) (q m) with hw
  rw [CFT.DiagonalMetricCurvature.ricciOf_eq_sum_riemann _ _ (jetAt D φ e h).chr2_symm (jetAt D φ e h).dchr2_symm]
  have r : ∀ a, CFT.Classical.riemann (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 a b a d
      = ∑ j, ∑ i, φ (h a i) * φ (cM D w a d i j) * φ (e j b) := by
    intro a
    have g := congrArg φ (congrFun (congrFun (gauge_curv D hD he hh w a d) a) b)
    have g1 : φ (cM D (Gam D e h w) a d a b) = CFT.Classical.riemann (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 a b a d := by
      unfold CFT.Classical.riemann cM
      simp only [chr2_eq D φ he hh T, dchr2_eq D φ he hh T, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dM, Matrix.map_apply,
        _root_.map_add, _root_.map_sub, _root_.map_sum, _root_.map_mul, Finset.sum_sub_distrib, ← hw]
    rw [← g1, g]
    simp only [Matrix.mul_apply, _root_.map_sum, _root_.map_mul, Finset.sum_mul]
  have en : ∀ n x, ∑ y, φ (h n y) * φ (e y x) = if n = x then 1 else 0 := by
    intro n x
    have t := congrArg φ (congrFun (congrFun hh n) x)
    rw [Matrix.mul_apply, _root_.map_sum] at t
    simp only [_root_.map_mul] at t
    rw [t, Matrix.one_apply]
    split_ifs <;> simp
  have R : ∀ c y, Ric (fr φ h (cP D p q)) (fr φ h (cQ D p q)) c y
      = ∑ x, ∑ m, ∑ n, φ (h m x) * φ (h n y) * φ (cM D w m n x c) := by
    intro c y
    unfold Ric
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Om_fr]
    simp only [hw, Om_curv]
  simp only [r, R]
  -- 右辺：y の和で n = d になる
  have L : ∀ c, ∑ y, φ (e c b) * φ (e y d) * ∑ x, ∑ m, ∑ n, φ (h m x) * φ (h n y) * φ (cM D w m n x c)
      = ∑ x, ∑ m, φ (h m x) * φ (cM D w m d x c) * φ (e c b) := by
    intro c
    calc _ = ∑ x, ∑ m, ∑ n, (∑ y, φ (h n y) * φ (e y d)) * (φ (h m x) * φ (cM D w m n x c) * φ (e c b)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = _ := by simp [en]
  simp only [L]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- 座標の Einstein テンソルは、四元数の Einstein テンソル `G` を枠で移したもの。
`einstein_dual` と合わせると、座標の Einstein テンソルが F∧E + E∧F* から出る -/
theorem einstein_eq (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1)
    {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (b d : Fin 4) :
    CFT.DiagonalMetricCurvature.einsteinOf (fun a b => φ (met e a b)) (jetAt D φ e h).ginv (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 b d
      = ∑ c, ∑ y, φ (e c b) * φ (e y d) * G (fr φ h (cP D p q)) (fr φ h (cQ D p q)) c y := by
  have en : ∀ c x, ∑ a, φ (e c a) * φ (h a x) = if c = x then 1 else 0 := by
    intro n x
    have t := congrArg φ (congrFun (congrFun he n) x)
    rw [Matrix.mul_apply, _root_.map_sum] at t
    simp only [_root_.map_mul] at t
    rw [t, Matrix.one_apply]
    split_ifs <;> simp
  set RR := Ric (fr φ h (cP D p q)) (fr φ h (cQ D p q)) with hR
  have gi : ∀ a c, (jetAt D φ e h).ginv a c = ∑ i, eta i * (φ (h a i) * φ (h c i)) := by
    intro a c
    show φ ((h * (ET : Matrix (Fin 4) (Fin 4) S) * hᵀ : Matrix (Fin 4) (Fin 4) S) a c) = _
    rw [Matrix.mul_apply, _root_.map_sum]
    simp only [ET, Matrix.mul_diagonal, Matrix.transpose_apply, _root_.map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp [eta]
  have gg : ∀ a c, φ (met e a c) = ∑ i, eta i * (φ (e i a) * φ (e i c)) := by
    intro a c
    show φ ((eᵀ * (ET : Matrix (Fin 4) (Fin 4) S) * e : Matrix (Fin 4) (Fin 4) S) a c) = _
    rw [Matrix.mul_apply, _root_.map_sum]
    simp only [ET, Matrix.mul_diagonal, Matrix.transpose_apply, _root_.map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp [eta]
  have sc : CFT.DiagonalMetricCurvature.scalarOf (jetAt D φ e h).ginv
      (CFT.DiagonalMetricCurvature.ricciOf (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2)
      = Sc (fr φ h (cP D p q)) (fr φ h (cQ D p q)) := by
    unfold CFT.DiagonalMetricCurvature.scalarOf Sc
    simp only [ricci_eq D hD φ he hh T, gi, ← hR]
    calc _ = ∑ i, eta i * ∑ c, ∑ y, (∑ a, φ (e c a) * φ (h a i)) * (∑ a, φ (e y a) * φ (h a i)) * RR c y := by
          simp only [Fin.sum_univ_four]
          ring
      _ = _ := by simp [en]
  unfold CFT.DiagonalMetricCurvature.einsteinOf
  rw [sc, ricci_eq D hD φ he hh T]
  beta_reduce
  rw [gg]
  unfold G
  rw [← hR]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  have dd : ∀ c, ∑ y, φ (e c b) * φ (e y d) * ((if c = y then eta c else 0) / 2 * Sc (fr φ h (cP D p q)) (fr φ h (cQ D p q)))
      = φ (e c b) * φ (e c d) * (eta c / 2 * Sc (fr φ h (cP D p q)) (fr φ h (cQ D p q))) := by
    intro c
    rw [Finset.sum_eq_single c]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp only [dd]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end CFT.QEinstein
