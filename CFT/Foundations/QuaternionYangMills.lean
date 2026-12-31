/-
  土台①の 6 段目：Yang–Mills の方程式を、複素四元数の一つの形の式で書く（一般の枠、等長対称性は仮定しない）。

  設定は `QuaternionCurvature` と同じ（S は可換環、D は互いに可換でなくてもよい導分、e は枠、h はその逆、φ : S → ℝ は点）。
  色の添字は有限集合 ι で、ゲージ場は随伴の作用の行列 `w m : Matrix ι ι S` で入れる（SU(2) なら w_ab = Σ_c ε_{acb} A^c_m）。
  場の強さは F^a = eᵀ F̂(E_a, B_a) e、𝔉_a = (E_a + I B_a)·(i, j, k)。共変微分は ∇_m 𝔉 = ∂_m 𝔉 + [A_m, 𝔉] + w_m 𝔉。
    1. `dirac_algebra`：Σ_x η_x B̄_x 𝔉_x = Σ_y η_y (−I J_y + K_y) B̄_y。J は F̂ の発散、K は双対 F̂(B, −E) の発散
       `dirac_iff`：左辺が 0 ⇔ J = 0 かつ K = 0
    2. `Fh_bracket`：[A, 𝔉] は、行列では −Ωᵀ F̂ − F̂ Ω
    3. `nabla_frame`：座標の共変微分 ∂_m F − Γ_mᵀ F − F Γ_m + w_m F は、枠の共変微分を e で移したもの
    4. `ym_quaternion`：∇^m F^a_mn = 0 かつ ∇^m (⋆F)^a_mn = 0 ⇔ すべての色で Σ_x η_x B̄_x ∇_x 𝔉_a = 0
       （⋆F は F̂(B, −E) を枠で移したもの。ε_{0123} = −1 の約束で、+1 なら全体の符号が変わるが、= 0 の式は同じ）

  断り：
    * p, q の捩れ 0 は仮定しない。∇ が Levi-Civita の共変微分で、∇^m F_mn = 0 が標準の Yang–Mills の方程式になるのは、
      `TF D e p q` のとき（`gamma_symm`・`gamma_chr`）
    * 点 φ ごとの同値。∇^m(⋆F)_mn = 0 は、捩れ 0 で、F が w と同じゲージ場の曲率なら Bianchi の式として成り立つが、ここでは導いていない
    * F が w の曲率であることは仮定にも結論にも入っていない。Yang–Mills の方程式そのもの（作用）は入力
-/
import CFT.Foundations.QuaternionCurvature

set_option maxHeartbeats 1600000

namespace CFT.QEinstein

open Quaternion Finset Matrix

/-- 場の強さの枠の成分（S に値をとる）：F_{i0} = E_i、F_{ij} = ε_{ijk} B_k -/
def FS {S : Type*} [CommRing S] (E B' : Fin 3 → S) : Matrix (Fin 4) (Fin 4) S :=
  Matrix.of ![![0, -E 0, -E 1, -E 2], ![E 0, 0, B' 2, -B' 1], ![E 1, -B' 2, 0, B' 0], ![E 2, B' 1, -B' 0, 0]]

/-! ### 点での代数 -/

/-- Σ_y (a_y + I b_y) B̄_y を成分で書いたもの -/
def vb (a b : Fin 4 → ℝ) : ℍ[ℂ] := ⟨⟨a 0, b 0⟩, ⟨b 1, -a 1⟩, ⟨b 2, -a 2⟩, ⟨b 3, -a 3⟩⟩

theorem vb_eq (a b : Fin 4 → ℝ) : vb a b = ∑ y, ((a y : ℂ) + b y * Complex.I) • star (B y) := by
  rw [Fin.sum_univ_four]
  ext <;> apply Complex.ext <;> simp [vb, B]

theorem vb_zero {a b : Fin 4 → ℝ} : vb a b = 0 ↔ (∀ y, a y = 0) ∧ ∀ y, b y = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun z : ℍ[ℂ] => z.re) h
    have h1 := congrArg (fun z : ℍ[ℂ] => z.imI) h
    have h2 := congrArg (fun z : ℍ[ℂ] => z.imJ) h
    have h3 := congrArg (fun z : ℍ[ℂ] => z.imK) h
    simp only [vb, Quaternion.zero_re, Quaternion.zero_imI, Quaternion.zero_imJ, Quaternion.zero_imK, Complex.ext_iff, Complex.zero_re,
      Complex.zero_im, neg_eq_zero] at h0 h1 h2 h3
    constructor <;> intro y <;> fin_cases y
    exacts [h0.1, h1.2, h2.2, h3.2, h0.2, h1.1, h2.1, h3.1]
  · rintro ⟨ha, hb⟩
    ext <;> apply Complex.ext <;> simp [vb, ha, hb]

/-- 発散 J_y = Σ_x η_x (∇_x F̂)_{xy} -/
def Jf (de db : Fin 4 → Fin 3 → ℝ) (y : Fin 4) : ℝ := ∑ x, eta x * FS (de x) (db x) x y

/-- 双対の発散 K_y -/
def Kf (de db : Fin 4 → Fin 3 → ℝ) (y : Fin 4) : ℝ := ∑ x, eta x * FS (db x) (fun n => -de x n) x y

/-- Σ_x η_x B̄_x 𝔉_x = Σ_y η_y (−I J_y + K_y) B̄_y -/
theorem dirac_algebra (de db : Fin 4 → Fin 3 → ℝ) :
    ∑ x, ((eta x : ℝ) : ℂ) • (star (B x) * im (de x) (db x)) = vb (fun y => eta y * Kf de db y) (fun y => -(eta y * Jf de db y)) := by
  rw [Fin.sum_univ_four]
  ext <;> apply Complex.ext <;> simp [vb, B, im, eta, Jf, Kf, FS, Fin.sum_univ_four] <;> ring

theorem dirac_iff (de db : Fin 4 → Fin 3 → ℝ) :
    ∑ x, ((eta x : ℝ) : ℂ) • (star (B x) * im (de x) (db x)) = 0 ↔ (∀ y, Jf de db y = 0) ∧ ∀ y, Kf de db y = 0 := by
  have e0 : ∀ y, eta y ≠ 0 := by intro y; fin_cases y <;> simp [eta]
  rw [dirac_algebra, vb_zero, and_comm]
  refine and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_)
  · rw [neg_eq_zero, mul_eq_zero, or_iff_right (e0 y)]
  · rw [mul_eq_zero, or_iff_right (e0 y)]

/-! ### 共変微分 -/

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S) {e h : Matrix (Fin 4) (Fin 4) S}

/-- [A, 𝔉] の実の側 -/
def cE (p q E B' : Fin 3 → S) (k : Fin 3) : S := 2 * (cross p E k - cross q B' k)
/-- [A, 𝔉] の I の係数の側 -/
def cB (p q E B' : Fin 3 → S) (k : Fin 3) : S := 2 * (cross p B' k + cross q E k)

/-- 実数値では、`cE`・`cB` は四元数の交換子 -/
theorem bracket_field (p q E B' : Fin 3 → ℝ) : im p q * im E B' - im E B' * im p q = im (cE p q E B') (cB p q E B') := bracket_im p q E B'

theorem Fh_bracket (p q E B' : Fin 3 → S) : FS (cE p q E B') (cB p q E B') = -((OM p q)ᵀ * FS E B') - FS E B' * OM p q := by
  ext i j
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [FS, OM, Om, cE, cB, cross] <;> ring

variable {ι : Type*} [Fintype ι]

/-- 枠の共変微分 ∇_m E_a -/
def nE (p q : Fin 4 → Fin 3 → S) (w : Fin 4 → Matrix ι ι S) (E B' : ι → Fin 3 → S) (m : Fin 4) (a : ι) (k : Fin 3) : S :=
  D m (E a k) + cE (p m) (q m) (E a) (B' a) k + ∑ b, w m a b * E b k
/-- 枠の共変微分 ∇_m B_a -/
def nB (p q : Fin 4 → Fin 3 → S) (w : Fin 4 → Matrix ι ι S) (E B' : ι → Fin 3 → S) (m : Fin 4) (a : ι) (k : Fin 3) : S :=
  D m (B' a k) + cB (p m) (q m) (E a) (B' a) k + ∑ b, w m a b * B' b k

/-- 座標の場の強さ F^a = eᵀ F̂ e -/
def Fco (e : Matrix (Fin 4) (Fin 4) S) (E B' : ι → Fin 3 → S) (a : ι) : Matrix (Fin 4) (Fin 4) S := eᵀ * FS (E a) (B' a) * e

/-- 座標の共変微分 ∇_m F^a = ∂_m F^a − Γ_mᵀ F^a − F^a Γ_m + Σ_b w_ab F^b -/
def nC (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) S) (w : Fin 4 → Matrix ι ι S) (F : ι → Matrix (Fin 4) (Fin 4) S) (m : Fin 4) (a : ι) :
    Matrix (Fin 4) (Fin 4) S := dM D m (F a) - (Γ m)ᵀ * F a - F a * Γ m + ∑ b, w m a b • F b

theorem FS_add (E B' E' B'' : Fin 3 → S) : FS (fun k => E k + E' k) (fun k => B' k + B'' k) = FS E B' + FS E' B'' := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FS] <;> ring

theorem FS_sum (c : ι → S) (E B' : ι → Fin 3 → S) :
    FS (fun k => ∑ b, c b * E b k) (fun k => ∑ b, c b * B' b k) = ∑ b, c b • FS (E b) (B' b) := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> simp [FS, Finset.sum_neg_distrib]

theorem dM_FS (m : Fin 4) (E B' : Fin 3 → S) : dM D m (FS E B') = FS (fun k => D m (E k)) (fun k => D m (B' k)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dM, FS]

/-- 座標の共変微分は、枠の共変微分を e で移したもの -/
theorem nabla_frame (he : e * h = 1) (p q : Fin 4 → Fin 3 → S) (w : Fin 4 → Matrix ι ι S) (E B' : ι → Fin 3 → S) (m : Fin 4) (a : ι) :
    nC D (Gam D e h fun m => OM (p m) (q m)) w (Fco e E B') m a = eᵀ * FS (nE D p q w E B' m a) (nB D p q w E B' m a) * e := by
  have he' : hᵀ * eᵀ = 1 := by rw [← Matrix.transpose_mul, he, Matrix.transpose_one]
  have s : FS (nE D p q w E B' m a) (nB D p q w E B' m a)
      = dM D m (FS (E a) (B' a)) + (-((OM (p m) (q m))ᵀ * FS (E a) (B' a)) - FS (E a) (B' a) * OM (p m) (q m)) + ∑ b, w m a b • FS (E b) (B' b) := by
    rw [dM_FS, ← Fh_bracket, ← FS_sum, ← FS_add, ← FS_add]
    rfl
  have c : ∑ b, w m a b • Fco e E B' b = eᵀ * (∑ b, w m a b • FS (E b) (B' b)) * e := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [s]
  unfold nC
  rw [c]
  set X := FS (E a) (B' a)
  set O := OM (p m) (q m)
  have g1 : (Gam D e h (fun m => OM (p m) (q m)) m)ᵀ * Fco e E B' a = ((dM D m e)ᵀ + eᵀ * Oᵀ) * X * e := by
    unfold Gam Fco
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul]
    calc _ = ((dM D m e)ᵀ + eᵀ * Oᵀ) * (hᵀ * eᵀ) * X * e := by noncomm_ring
      _ = _ := by rw [he', mul_one]
  have g2 : Fco e E B' a * Gam D e h (fun m => OM (p m) (q m)) m = eᵀ * X * (dM D m e + O * e) := by
    unfold Gam Fco
    calc _ = eᵀ * X * (e * h) * (dM D m e + O * e) := by noncomm_ring
      _ = _ := by rw [he, mul_one]
  rw [g1, g2]
  unfold Fco
  rw [dM_mul, dM_mul, dM_tr]
  noncomm_ring

/-- 座標の発散 Σ_mk g^{mk} (∇_m F^a)_{kn} -/
def divC (h : Matrix (Fin 4) (Fin 4) S) (N : Fin 4 → ι → Matrix (Fin 4) (Fin 4) S) (a : ι) (n : Fin 4) : S :=
  ∑ m, ∑ k, imet h m k * N m a k n

theorem div_frame (he : e * h = 1) (X : Fin 4 → ι → Matrix (Fin 4) (Fin 4) S) (a : ι) (n : Fin 4) :
    divC h (fun m a => eᵀ * X m a * e) a n = ∑ y, (∑ x, ∑ m, h m x * (![-1, 1, 1, 1] x * X m a x y)) * e y n := by
  have he' : hᵀ * eᵀ = 1 := by rw [← Matrix.transpose_mul, he, Matrix.transpose_one]
  have t : ∀ m, ∑ k, imet h m k * (eᵀ * X m a * e) k n = ∑ y, (∑ x, h m x * (![-1, 1, 1, 1] x * X m a x y)) * e y n := by
    intro m
    rw [← Matrix.mul_apply]
    have u : imet h * (eᵀ * X m a * e) = h * (ET * X m a) * e := by
      unfold imet
      calc _ = h * ET * (hᵀ * eᵀ) * X m a * e := by noncomm_ring
        _ = _ := by rw [he', mul_one]; noncomm_ring
    rw [u, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [ET, Matrix.diagonal_mul]
  unfold divC
  simp only [t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_comm]

/-- 枠の向き x の共変微分の値 -/
def frD (φ : S →+* ℝ) (h : Matrix (Fin 4) (Fin 4) S) (d : Fin 4 → ι → Fin 3 → S) (a : ι) (x : Fin 4) (k : Fin 3) : ℝ :=
  ∑ m, φ (h m x) * φ (d m a k)

theorem div_value (φ : S →+* ℝ) (he : e * h = 1) (dE dB : Fin 4 → ι → Fin 3 → S) (a : ι) (n : Fin 4) :
    φ (divC h (fun m a => eᵀ * FS (dE m a) (dB m a) * e) a n) = ∑ y, Jf (frD φ h dE a) (frD φ h dB a) y * φ (e y n) := by
  rw [div_frame he, _root_.map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [_root_.map_mul]
  congr 1
  unfold Jf
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [_root_.map_sum]
  fin_cases x <;> fin_cases y <;> simp [FS, frD, eta, Finset.sum_neg_distrib]

theorem frame_zero (φ : S →+* ℝ) (he : e * h = 1) (j : Fin 4 → ℝ) : (∀ n, ∑ y, j y * φ (e y n) = 0) ↔ ∀ y, j y = 0 := by
  constructor
  · intro H y
    have en : ∀ x, ∑ n, φ (e x n) * φ (h n y) = if x = y then 1 else 0 := by
      intro x
      have t := congrArg φ (congrFun (congrFun he x) y)
      rw [Matrix.mul_apply, _root_.map_sum] at t
      simp only [_root_.map_mul] at t
      rw [t, Matrix.one_apply]
      split_ifs <;> simp
    have k : ∑ n, (∑ x, j x * φ (e x n)) * φ (h n y) = j y := by
      calc _ = ∑ x, j x * ∑ n, φ (e x n) * φ (h n y) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => by ring
        _ = _ := by simp [en]
    rw [← k]
    exact Finset.sum_eq_zero fun n _ => by rw [H n, zero_mul]
  · intro H n
    exact Finset.sum_eq_zero fun y _ => by rw [H y, zero_mul]

/-- Yang–Mills の方程式と Bianchi の式 ⇔ すべての色で Σ_x η_x B̄_x ∇_x 𝔉_a = 0 -/
theorem ym_quaternion (φ : S →+* ℝ) (he : e * h = 1) (p q : Fin 4 → Fin 3 → S) (w : Fin 4 → Matrix ι ι S) (E B' : ι → Fin 3 → S) :
    (∀ a, ∑ x, ((eta x : ℝ) : ℂ) • (star (B x) * im (frD φ h (nE D p q w E B') a x) (frD φ h (nB D p q w E B') a x)) = 0) ↔
      (∀ a n, φ (divC h (nC D (Gam D e h fun m => OM (p m) (q m)) w (Fco e E B')) a n) = 0) ∧
      ∀ a n, φ (divC h (nC D (Gam D e h fun m => OM (p m) (q m)) w (Fco e B' fun a k => -E a k)) a n) = 0 := by
  have r1 : ∀ a n, φ (divC h (nC D (Gam D e h fun m => OM (p m) (q m)) w (Fco e E B')) a n)
      = ∑ y, Jf (frD φ h (nE D p q w E B') a) (frD φ h (nB D p q w E B') a) y * φ (e y n) := by
    intro a n
    rw [← div_value φ he]
    unfold divC
    simp only [nabla_frame D he]
  -- 双対：∇(B, −E) = (∇B, −∇E)
  have d1 : ∀ m a, nE D p q w B' (fun a k => -E a k) m a = nB D p q w E B' m a := by
    intro m a
    funext k
    unfold nE nB
    congr 2
    fin_cases k <;> simp [cE, cB, cross] <;> ring
  have d2 : ∀ m a, nB D p q w B' (fun a k => -E a k) m a = fun k => -nE D p q w E B' m a k := by
    intro m a
    funext k
    unfold nE nB
    have c : cB (p m) (q m) (B' a) (fun k => -E a k) k = -cE (p m) (q m) (E a) (B' a) k := by
      fin_cases k <;> simp [cE, cB, cross] <;> ring
    rw [c, _root_.map_neg]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have r2 : ∀ a n, φ (divC h (nC D (Gam D e h fun m => OM (p m) (q m)) w (Fco e B' fun a k => -E a k)) a n)
      = ∑ y, Kf (frD φ h (nE D p q w E B') a) (frD φ h (nB D p q w E B') a) y * φ (e y n) := by
    intro a n
    have k : φ (divC h (fun m a => eᵀ * FS (nB D p q w E B' m a) (fun k => -nE D p q w E B' m a k) * e) a n)
        = ∑ y, Kf (frD φ h (nE D p q w E B') a) (frD φ h (nB D p q w E B') a) y * φ (e y n) := by
      rw [div_value φ he (fun m a => nB D p q w E B' m a) (fun m a k => -nE D p q w E B' m a k)]
      have z : frD φ h (fun m a k => -nE D p q w E B' m a k) a = fun x k => -frD φ h (nE D p q w E B') a x k := by
        funext x k
        simp only [frD, _root_.map_neg, mul_neg, Finset.sum_neg_distrib]
      rw [z]
      rfl
    rw [← k]
    unfold divC
    simp only [nabla_frame D he, d1, d2]
  simp only [dirac_iff, r1, r2, frame_zero φ he]
  exact forall_and

end CFT.QEinstein
