/-
  土台①の 3 段目（重力のまとめ）：座標の Einstein の式 ⇔ 複素四元数の一つの形の式（d = 0,…,3）。計量に等長対称性（Killing ベクトル）は仮定しない。

  設定は `QuaternionCurvature` と同じ。S は可換環、D₀,…,D₃ は互いに可換な導分、e は枠、h はその逆、φ : S → ℝ は点。
    1. `exists_connection`：2 が S で可逆なら、捩れ 0 の四元数の接続 (p, q) が S の中にある（明示の公式）
    2. `bianchi`：捩れ 0 なら、曲率 F = dA + A∧A は第 1 Bianchi の式 F∧E = E∧F* をみたす
    3. `einstein_coordinate`：捩れ 0 の (p, q) について、座標の Einstein の式 G_bd = κ Σ_色 T_bd ⇔ ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†
       ここで T_bd = Σ_cy e^c_b e^y_d T_cy。T_cy は枠の成分 E_i, B_i から作った `QEinstein.T`
    4. `einstein_quaternion`：1 と 3 を合わせたもの。可逆な枠 e から始まる（g = eᵀηe）。捩れ 0 の (p, q) は仮定せず、e から作る

  断り：
    * 1 の型が述べるのは存在だけ。一意性は S の中では定理にしていない（点ごとには `torsion_unique`）
    * 点 φ ごとの同値。電場 E_i と磁場 B_i は枠の成分として与えた数で、Yang–Mills の式と、ゲージ場の曲率からの導出は含まない
    * Einstein の式そのもの（作用、κ の値、宇宙項なし）は入力。枠が全体で取れることは仮定する
-/
import CFT.Foundations.QuaternionCurvature

set_option maxHeartbeats 1600000

namespace CFT.QEinstein

open Quaternion Finset Matrix

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S) {e h : Matrix (Fin 4) (Fin 4) S}

/-! ### 捩れ 0 の接続の存在 -/

/-- de^d の座標の成分 ∂_m e^d_n − ∂_n e^d_m -/
def dE (e : Matrix (Fin 4) (Fin 4) S) (d : Fin 4) : Matrix (Fin 4) (Fin 4) S := Matrix.of fun m n => D m (e d n) - D n (e d m)

/-- de^d の枠の成分 -/
def tau (e h : Matrix (Fin 4) (Fin 4) S) (d : Fin 4) : Matrix (Fin 4) (Fin 4) S := hᵀ * dE D e d * h

theorem tau_anti (d a b : Fin 4) : tau D e h d a b = -tau D e h d b a := by
  have t : (dE D e d)ᵀ = -dE D e d := by ext i j; simp [dE]
  have t2 : (tau D e h d)ᵀ = -tau D e h d := by
    unfold tau
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, t]
    noncomm_ring
  have k := congrFun (congrFun t2 b) a
  simpa using k

def etaS : Fin 4 → S := ![-1, 1, 1, 1]

/-- 接続の公式（r = 1/2） -/
def KS (r : S) (τ : Fin 4 → Matrix (Fin 4) (Fin 4) S) (d b a : Fin 4) : S :=
  r * (-(etaS d * τ d a b) - etaS a * τ a d b + etaS b * τ b a d)

def pS (r : S) (τ : Fin 4 → Matrix (Fin 4) (Fin 4) S) (a : Fin 4) : Fin 3 → S := ![r * KS r τ 3 2 a, r * KS r τ 1 3 a, r * KS r τ 2 1 a]
def qS (r : S) (τ : Fin 4 → Matrix (Fin 4) (Fin 4) S) (a : Fin 4) : Fin 3 → S := ![-(r * KS r τ 0 1 a), -(r * KS r τ 0 2 a), -(r * KS r τ 0 3 a)]

theorem Om_solS {r : S} (hr : 2 * r = 1) {τ : Fin 4 → Matrix (Fin 4) (Fin 4) S} (hτ : ∀ d a b, τ d a b = -τ d b a) (d b a : Fin 4) :
    Om (pS r τ a) (qS r τ a) d b = etaS d * KS r τ d b a := by
  have t : ∀ x : S, 2 * (r * x) = x := fun x => by linear_combination x * hr
  have s : ∀ d b, KS r τ d b a + KS r τ b d a = 0 := by
    intro d b
    unfold KS
    linear_combination (-(r * etaS a)) * hτ a d b
  have z : ∀ d, KS r τ d d a = 0 := fun d => by linear_combination r * s d d - KS r τ d d a * hr
  fin_cases d <;> fin_cases b <;> simp [Om, pS, qS, etaS, z, t] <;>
    first
      | ring1
      | linear_combination s 1 0
      | linear_combination -s 1 0
      | linear_combination s 2 0
      | linear_combination -s 2 0
      | linear_combination s 3 0
      | linear_combination -s 3 0
      | linear_combination s 1 2
      | linear_combination -s 1 2
      | linear_combination s 1 3
      | linear_combination -s 1 3
      | linear_combination s 2 3
      | linear_combination -s 2 3

theorem Om_linear (c : Fin 4 → S) (P Q : Fin 4 → Fin 3 → S) (i j : Fin 4) :
    Om (fun k => ∑ a, c a * P a k) (fun k => ∑ a, c a * Q a k) i j = ∑ a, c a * Om (P a) (Q a) i j := by
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Om] <;> ring

/-- 捩れ 0 の四元数の接続が S の中にある -/
theorem exists_connection {r : S} (hr : 2 * r = 1) (hh : h * e = 1) : ∃ p q : Fin 4 → Fin 3 → S, TF D e p q := by
  set τ := tau D e h with hτ
  have e2 : ∀ d : Fin 4, (etaS d : S) * etaS d = 1 := by intro d; fin_cases d <;> simp [etaS]
  have he' : eᵀ * hᵀ = 1 := by rw [← Matrix.transpose_mul, hh, Matrix.transpose_one]
  have anti : ∀ d a b, τ d a b = -τ d b a := tau_anti D
  -- 枠の成分で捩れ 0
  let Y : Fin 4 → Matrix (Fin 4) (Fin 4) S := fun d => Matrix.of fun x y => Om (pS r τ x) (qS r τ x) d y
  have f : ∀ d, τ d + Y d - (Y d)ᵀ = 0 := by
    intro d
    ext x y
    simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Om_solS hr anti, Om_solS hr anti]
    unfold KS
    linear_combination (-(r * τ d x y) * 2) * e2 d - τ d x y * hr + (r * (etaS d * etaS d)) * anti d y x
      - (r * (etaS d * etaS x)) * anti x d y + (r * (etaS d * etaS y)) * anti y x d
  refine ⟨fun m k => ∑ a, e a m * pS r τ a k, fun m k => ∑ a, e a m * qS r τ a k, fun d m n => ?_⟩
  have o : ∀ m n, (OM (fun k => ∑ a, e a m * pS r τ a k) (fun k => ∑ a, e a m * qS r τ a k) * e) d n = (eᵀ * Y d * e) m n := by
    intro m n
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Matrix.mul_apply]
    exact Om_linear _ _ _ _ _
  have x : dE D e d + eᵀ * Y d * e - eᵀ * (Y d)ᵀ * e = 0 := by
    calc _ = (eᵀ * hᵀ) * dE D e d * (h * e) + eᵀ * Y d * e - eᵀ * (Y d)ᵀ * e := by rw [he', hh]; noncomm_ring
      _ = eᵀ * (τ d + Y d - (Y d)ᵀ) * e := by rw [hτ]; unfold tau; noncomm_ring
      _ = 0 := by rw [f]; simp
  have y := congrFun (congrFun x m) n
  have tr : (eᵀ * (Y d)ᵀ * e) m n = (eᵀ * Y d * e) n m := by
    have : eᵀ * (Y d)ᵀ * e = (eᵀ * Y d * e)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [this, Matrix.transpose_apply]
  rw [Matrix.sub_apply, Matrix.add_apply, tr, Matrix.zero_apply] at y
  rw [o m n, o n m]
  simp only [dE, Matrix.of_apply] at y
  linear_combination y

/-! ### 第 1 Bianchi -/

theorem cP_anti (p q : Fin 4 → Fin 3 → S) (m n : Fin 4) (k : Fin 3) : cP D p q m n k = -cP D p q n m k := by
  fin_cases k <;> simp [cP, cross] <;> ring
theorem cQ_anti (p q : Fin 4 → Fin 3 → S) (m n : Fin 4) (k : Fin 3) : cQ D p q m n k = -cQ D p q n m k := by
  fin_cases k <;> simp [cQ, cross] <;> ring

theorem fr_anti (φ : S →+* ℝ) {c : Fin 4 → Fin 4 → Fin 3 → S} (hc : ∀ m n k, c m n k = -c n m k) (a b : Fin 4) (k : Fin 3) :
    fr φ h c a b k = -fr φ h c b a k := by
  unfold fr
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc m n k, map_neg]
  ring

/-- D²e = 0：(Ω_cd e)_ib + (Ω_db e)_ic + (Ω_bc e)_id = 0 -/
theorem bianchi_coord (hD : ∀ m n x, D m (D n x) = D n (D m x)) (he : e * h = 1) (hh : h * e = 1)
    {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (i b c d : Fin 4) :
    let w : Fin 4 → Matrix (Fin 4) (Fin 4) S := fun m => OM (p m) (q m)
    (cM D w c d * e) i b + (cM D w d b * e) i c + (cM D w b c * e) i d = 0 := by
  intro w
  have R : ∀ a b c d, CFT.Classical.riemann (fun a b c => Gam D e h w b a c) (fun x a b c => D x (Gam D e h w b a c)) a b c d
      = (h * (cM D w c d * e)) a b := by
    intro a b c d
    rw [← Matrix.mul_assoc, ← gauge_curv D hD he hh w c d]
    unfold CFT.Classical.riemann cM
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dM, Matrix.map_apply, Finset.sum_sub_distrib]
  have B0 : ∀ a, (h * (cM D w c d * e)) a b + (h * (cM D w d b * e)) a c + (h * (cM D w b c * e)) a d = 0 := by
    intro a
    rw [← R, ← R, ← R]
    exact CFT.Classical.bianchi_first _ _ (fun a b c => gamma_symm D T a b c) (fun x a b c => congrArg (D x) (gamma_symm D T a b c)) a b c d
  have U : ∀ (X : Matrix (Fin 4) (Fin 4) S) (b : Fin 4), X i b = ∑ a, e i a * (h * X) a b := by
    intro X b
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, he, Matrix.one_mul]
  rw [U (cM D w c d * e), U (cM D w d b * e), U (cM D w b c * e), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  linear_combination e i a * B0 a

/-- 枠の成分での第 1 Bianchi の式 -/
theorem bianchi_frame (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1)
    {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (i x y z : Fin 4) :
    Om (fr φ h (cP D p q) x z) (fr φ h (cQ D p q) x z) i y + Om (fr φ h (cP D p q) z y) (fr φ h (cQ D p q) z y) i x
      + Om (fr φ h (cP D p q) y x) (fr φ h (cQ D p q) y x) i z = 0 := by
  set w : Fin 4 → Matrix (Fin 4) (Fin 4) S := fun m => OM (p m) (q m) with hw
  have U : ∀ (X : Matrix (Fin 4) (Fin 4) S) (y : Fin 4), φ (X i y) = ∑ b, φ (h b y) * φ ((X * e) i b) := by
    intro X y
    have k : X i y = ∑ b, (X * e) i b * h b y := by
      rw [← Matrix.mul_apply, Matrix.mul_assoc, he, Matrix.mul_one]
    rw [k, _root_.map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [_root_.map_mul, mul_comm]
  have O : ∀ x z y, Om (fr φ h (cP D p q) x z) (fr φ h (cQ D p q) x z) i y
      = ∑ c, ∑ d, ∑ b, φ (h c x) * φ (h d z) * φ (h b y) * φ ((cM D w c d * e) i b) := by
    intro x z y
    rw [Om_fr]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Om_curv, U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have o2 : Om (fr φ h (cP D p q) z y) (fr φ h (cQ D p q) z y) i x
      = ∑ c, ∑ d, ∑ b, φ (h c x) * φ (h d z) * φ (h b y) * φ ((cM D w d b * e) i c) := by
    rw [O, Finset.sum_comm (s := univ) (t := univ) (f := fun c d => ∑ b, φ (h c x) * φ (h d z) * φ (h b y) * φ ((cM D w d b * e) i c))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  have o3 : Om (fr φ h (cP D p q) y x) (fr φ h (cQ D p q) y x) i z
      = ∑ c, ∑ d, ∑ b, φ (h c x) * φ (h d z) * φ (h b y) * φ ((cM D w b c * e) i d) := by
    rw [O, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  rw [O x z y, o2, o3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  have k := congrArg φ (bianchi_coord D hD he hh T i b c d)
  simp only [_root_.map_add, _root_.map_zero] at k
  linear_combination (φ (h c x) * φ (h d z) * φ (h b y)) * k

/-- 捩れ 0 なら F∧E = E∧F*（D²E = 0） -/
theorem bianchi (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) (he : e * h = 1) (hh : h * e = 1)
    {p q : Fin 4 → Fin 3 → S} (T : TF D e p q) (d : Fin 4) :
    dual (FE (fr φ h (cP D p q)) (fr φ h (cQ D p q))) d = dual (EF (fr φ h (cP D p q)) (fr φ h (cQ D p q))) d := by
  have k : ∀ a b c, FE (fr φ h (cP D p q)) (fr φ h (cQ D p q)) a b c = EF (fr φ h (cP D p q)) (fr φ h (cQ D p q)) a b c := by
    intro a b c
    rw [← sub_eq_zero]
    have t : FE (fr φ h (cP D p q)) (fr φ h (cQ D p q)) a b c - EF (fr φ h (cP D p q)) (fr φ h (cQ D p q)) a b c
        = vec (fun i => Om (fr φ h (cP D p q) a b) (fr φ h (cQ D p q) a b) i c + Om (fr φ h (cP D p q) b c) (fr φ h (cQ D p q) b c) i a
          + Om (fr φ h (cP D p q) c a) (fr φ h (cQ D p q) c a) i b) := by
      rw [← vec_add, ← vec_add, ← act, ← act, ← act]
      unfold FE EF
      abel
    rw [t, ← vec_zero]
    congr 1
    funext i
    exact bianchi_frame D hD φ he hh T i a c b
  fin_cases d <;> simp [dual, k]

/-! ### まとめ -/

/-- 枠で移しても、式は同値 -/
theorem frame_iff (φ : S →+* ℝ) (he : e * h = 1) (X Y : Fin 4 → Fin 4 → ℝ) :
    (∀ b d, ∑ c, ∑ y, φ (e c b) * φ (e y d) * X c y = ∑ c, ∑ y, φ (e c b) * φ (e y d) * Y c y) ↔ ∀ c y, X c y = Y c y := by
  constructor
  · intro H
    let M : Matrix (Fin 4) (Fin 4) ℝ := e.map φ
    let N : Matrix (Fin 4) (Fin 4) ℝ := h.map φ
    have MN : M * N = 1 := by
      have : (e * h).map φ = M * N := Matrix.map_mul
      rw [← this, he]
      exact Matrix.map_one φ (_root_.map_zero φ) (_root_.map_one φ)
    have NM : Nᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, MN, Matrix.transpose_one]
    have c1 : ∀ (Z : Fin 4 → Fin 4 → ℝ) b d, (Mᵀ * Matrix.of Z * M) b d = ∑ c, ∑ y, φ (e c b) * φ (e y d) * Z c y := by
      intro Z b d
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring
    have c2 : Mᵀ * Matrix.of X * M = Mᵀ * Matrix.of Y * M := by
      ext b d
      rw [c1, c1]
      exact H b d
    have c3 : ∀ Z : Matrix (Fin 4) (Fin 4) ℝ, Nᵀ * (Mᵀ * Z * M) * N = Z := by
      intro Z
      calc _ = (Nᵀ * Mᵀ) * Z * (M * N) := by noncomm_ring
        _ = Z := by rw [NM, MN, Matrix.one_mul, Matrix.mul_one]
    have c4 : Matrix.of X = Matrix.of Y := by rw [← c3 (Matrix.of X), c2, c3]
    intro c y
    exact congrFun (congrFun c4 c) y
  · intro H b d
    simp only [H]

/-- 座標の Einstein の式 ⇔ 複素四元数の一つの式 -/
theorem einstein_coordinate {ι : Type*} [Fintype ι] (hD : ∀ m n x, D m (D n x) = D n (D m x)) (φ : S →+* ℝ) (he : e * h = 1)
    (hh : h * e = 1) {p q : Fin 4 → Fin 3 → S} (T0 : TF D e p q) (κ : ℝ) (E B' : ι → Fin 3 → ℝ) :
    (∀ b d, CFT.DiagonalMetricCurvature.einsteinOf (fun a b => φ (met e a b)) (jetAt D φ e h).ginv (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 b d
        = ∑ c, ∑ y, φ (e c b) * φ (e y d) * (κ * ∑ i, T (E i) (B' i) c y)) ↔
      ∀ d, dual (FE (fr φ h (cP D p q)) (fr φ h (cQ D p q))) d
        = (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ i, im (E i) (B' i) * B d * dag (im (E i) (B' i)) := by
  rw [← einstein_iff (fr_anti φ (cP_anti D p q)) (fr_anti φ (cQ_anti D p q)) (bianchi D hD φ he hh T0) κ E B']
  simp only [einstein_eq D hD φ he hh T0]
  exact frame_iff φ he _ _

/-- 計量 g = eᵀηe から始めて、捩れ 0 の四元数の接続があり、座標の Einstein の式は四元数の一つの式と同値になる -/
theorem einstein_quaternion {ι : Type*} [Fintype ι] {r : S} (hr : 2 * r = 1) (hD : ∀ m n x, D m (D n x) = D n (D m x))
    (he : e * h = 1) (hh : h * e = 1) :
    ∃ p q : Fin 4 → Fin 3 → S, TF D e p q ∧ ∀ (φ : S →+* ℝ) (κ : ℝ) (E B' : ι → Fin 3 → ℝ),
      ((∀ b d, CFT.DiagonalMetricCurvature.einsteinOf (fun a b => φ (met e a b)) (jetAt D φ e h).ginv (jetAt D φ e h).chr2 (jetAt D φ e h).dchr2 b d
          = ∑ c, ∑ y, φ (e c b) * φ (e y d) * (κ * ∑ i, T (E i) (B' i) c y)) ↔
        ∀ d, dual (FE (fr φ h (cP D p q)) (fr φ h (cQ D p q))) d
          = (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ i, im (E i) (B' i) * B d * dag (im (E i) (B' i))) := by
  obtain ⟨p, q, T0⟩ := exists_connection D hr hh
  exact ⟨p, q, T0, fun φ κ E B' => einstein_coordinate D hD φ he hh T0 κ E B'⟩

end CFT.QEinstein
