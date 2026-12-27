/-
  VIII.2 の補題の 1 段目:捩れのある接続の曲率と、添字の入れかえ(任意次元、正規直交枠)

  R は開集合の上の関数の環(可換 ℚ 代数)、e_a は正規直交枠(R の導分)。
  Levi-Civita 接続の係数 Γ a b c = ⟨∇_{e_c} e_b, e_a⟩ を、計量との両立と捩れゼロで持つ。
  枠の一次独立(関数への作用で見る)indep も枠の条件として置く。
  H は完全反対称な 3 階の量(3 形式の枠の成分)で、接続 Ω_s = Γ + s H を考える(Ω_± は s = ±1/2)。

  定理:
    * bianchi1:Levi-Civita の第一 Bianchi 恒等式(Jacobi 恒等式と indep から導く)
    * riem_pair:R_abkd = R_kdab
    * curv_add:F(Γ + P) = Riem + (∇_k P_d − ∇_d P_k) + [P_k, P_d]
    * exchange:F^s(k,d)_ab − F^{−s}(a,b)_kd = s (dH)_kabd。
      dH = 0 なら F^s(k,d)_ab = F^{−s}(a,b)_kd(exchange_of_closed)

  記号の約束と断り:
    * F^s(k,d)_ab は curv (Om H s) a b k d、すなわち ⟨F(e_k, e_d) e_b, e_a⟩。
      曲率は R(X,Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_[X,Y] の約束
    * ⟨∇^s_{e_c} e_b, e_a⟩ = Γ_abc + s H_abc なので、∇^s_X Y = ∇_X Y − s H(X,Y,·)。
      接続形式で書けば (Ω_s)_c^{ab} = ω_c^{ab} + s H_c^{ab}
    * ファイル名の Bismut は、完全反対称な捩れをもつ計量接続という意味で使う。
      複素構造 J は仮定しない(エルミート多様体の Bismut–Strominger 接続そのものではない)
    * 計量は正定値(Euclid)。枠が接空間を張ることは仮定に書いていない(張る枠が普通の計量にあたる)

  作用や場の方程式はまだ出てこない(次の段)。
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CFT.BdR

/-- 正規直交枠と Levi-Civita 接続の係数(添字の数は有限なら任意) -/
structure OFrame (ι : Type*) [Fintype ι] (R : Type*) [CommRing R] [Algebra ℚ R] where
  e : ι → Derivation ℚ R R
  Γ : ι → ι → ι → R
  metric : ∀ i j k, Γ i j k = -Γ j i k
  torsion : ∀ k m (f : R), e k (e m f) - e m (e k f) = ∑ x, (Γ x m k - Γ x k m) * e x f
  indep : ∀ a : ι → R, (∀ f, ∑ x, a x * e x f = 0) → ∀ x, a x = 0

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- ℚ 代数では 2 倍して 0 なら 0 -/
theorem eq_zero_of_two_mul {x : R} (h : 2 * x = 0) : x = 0 := by
  have h1 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    have : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    rw [this, ← map_mul]; norm_num
  linear_combination (algebraMap ℚ R (1 / 2)) * h - x * h1

/-- 完全反対称な 3 階の量 -/
structure Alt3 (H : ι → ι → ι → R) : Prop where
  s12 : ∀ a b c, H a b c = -H b a c
  s23 : ∀ a b c, H a b c = -H a c b

theorem Alt3.s13 {H : ι → ι → ι → R} (h : Alt3 H) (a b c : ι) : H a b c = -H c b a := by
  rw [h.s12 a b c, h.s23 b a c, h.s12 b c a, neg_neg]

theorem Alt3.cyc {H : ι → ι → ι → R} (h : Alt3 H) (a b c : ι) : H a b c = H b c a := by
  rw [h.s12 a b c, h.s23 b a c, neg_neg]

namespace OFrame

variable (F : OFrame ι R)

/-- 枠の交換子の係数 [e_k, e_m] = Σ_x br k m x · e_x -/
def br (k m x : ι) : R := F.Γ x m k - F.Γ x k m

/-- 接続の係数 Ω の曲率 ⟨F(e_k, e_m) e_j, e_n⟩ -/
def curv (Ω : ι → ι → ι → R) (n j k m : ι) : R :=
  F.e k (Ω n j m) - F.e m (Ω n j k)
    + ∑ x, (Ω n x k * Ω x j m - Ω n x m * Ω x j k) - ∑ x, F.br k m x * Ω n j x

/-- Levi-Civita の曲率 -/
def Riem (n j k m : ι) : R := F.curv F.Γ n j k m

/-- 3 階の量の Levi-Civita 共変微分 (∇_a P)_bcd -/
def D3 (P : ι → ι → ι → R) (a b c d : ι) : R :=
  F.e a (P b c d) - ∑ x, (F.Γ x b a * P x c d + F.Γ x c a * P b x d + F.Γ x d a * P b c x)

/-- 3 形式の外微分の枠の成分 (dH)_abcd -/
def dH (H : ι → ι → ι → R) (a b c d : ι) : R :=
  F.D3 H a b c d - F.D3 H b a c d + F.D3 H c a b d - F.D3 H d a b c

/-- 捩れのある接続 Ω_s = Γ + s H -/
def Om (H : ι → ι → ι → R) (s : ℚ) (a b c : ι) : R := F.Γ a b c + algebraMap ℚ R s * H a b c

/-- 曲率は形の添字について反対称 -/
theorem curv_anti_form (Ω : ι → ι → ι → R) (n j k m : ι) :
    F.curv Ω n j k m = -F.curv Ω n j m k := by
  simp only [curv, br, sub_mul, Finset.sum_sub_distrib]
  ring

/-- 計量と両立する接続の曲率は、ファイバーの添字について反対称 -/
theorem curv_anti_fiber {Ω : ι → ι → ι → R} (hΩ : ∀ i j k, Ω i j k = -Ω j i k) (n j k m : ι) :
    F.curv Ω n j k m = -F.curv Ω j n k m := by
  have h1 : ∑ x, (Ω n x k * Ω x j m - Ω n x m * Ω x j k)
      = -∑ x, (Ω j x k * Ω x n m - Ω j x m * Ω x n k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hΩ n x k, hΩ x j m, hΩ n x m, hΩ x j k]; ring
  have h2 : ∑ x, F.br k m x * Ω n j x = -∑ x, F.br k m x * Ω j n x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hΩ n j x]; ring
  simp only [curv]
  rw [h1, h2, hΩ n j m, hΩ n j k, map_neg, map_neg]
  ring

/-- 枠の Jacobi 恒等式 -/
theorem jacobi (j k m y : ι) :
    (F.e j (F.br k m y) + ∑ x, F.br k m x * F.br j x y)
      + (F.e k (F.br m j y) + ∑ x, F.br m j x * F.br k x y)
      + (F.e m (F.br j k y) + ∑ x, F.br j k x * F.br m x y) = 0 := by
  have key : ∀ (j k m : ι) (f : R),
      F.e j (F.e k (F.e m f) - F.e m (F.e k f)) - (F.e k (F.e m (F.e j f)) - F.e m (F.e k (F.e j f)))
        = ∑ y, (F.e j (F.br k m y) + ∑ x, F.br k m x * F.br j x y) * F.e y f := by
    intro j k m f
    have t1 : F.e j (F.e k (F.e m f) - F.e m (F.e k f))
        = ∑ x, (F.br k m x * F.e j (F.e x f) + F.e x f * F.e j (F.br k m x)) := by
      rw [F.torsion k m f, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz]; rfl
    have t2 : F.e k (F.e m (F.e j f)) - F.e m (F.e k (F.e j f))
        = ∑ x, F.br k m x * F.e x (F.e j f) := F.torsion k m (F.e j f)
    have t3 : ∑ x, F.br k m x * (F.e j (F.e x f) - F.e x (F.e j f))
        = ∑ y, (∑ x, F.br k m x * F.br j x y) * F.e y f := by
      have : ∀ x, F.br k m x * (F.e j (F.e x f) - F.e x (F.e j f))
          = ∑ y, F.br k m x * F.br j x y * F.e y f := by
        intro x
        rw [F.torsion j x f, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by simp only [br]; ring
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    rw [t1, t2]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← t3]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have t4 : ∑ x, F.e x f * F.e j (F.br k m x) = ∑ x, F.e j (F.br k m x) * F.e x f :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [t4]; ring
  refine F.indep (fun y => (F.e j (F.br k m y) + ∑ x, F.br k m x * F.br j x y)
      + (F.e k (F.br m j y) + ∑ x, F.br m j x * F.br k x y)
      + (F.e m (F.br j k y) + ∑ x, F.br j k x * F.br m x y)) (fun f => ?_) y
  have e1 := key j k m f
  have e2 := key k m j f
  have e3 := key m j k f
  simp only [add_mul _ _ (F.e _ f), Finset.sum_add_distrib] at e1 e2 e3 ⊢
  simp only [map_sub] at e1 e2 e3
  linear_combination -e1 - e2 - e3

/-- Levi-Civita の第一 Bianchi 恒等式 -/
theorem bianchi1 (n j k m : ι) : F.Riem n j k m + F.Riem n k m j + F.Riem n m j k = 0 := by
  have hJ := F.jacobi j k m n
  have hs : ∑ x, ((F.Γ n x k * F.Γ x j m - F.Γ n x m * F.Γ x j k) - F.br k m x * F.Γ n j x
        + ((F.Γ n x m * F.Γ x k j - F.Γ n x j * F.Γ x k m) - F.br m j x * F.Γ n k x)
        + ((F.Γ n x j * F.Γ x m k - F.Γ n x k * F.Γ x m j) - F.br j k x * F.Γ n m x))
      = ∑ x, (F.br k m x * F.br j x n + F.br m j x * F.br k x n + F.br j k x * F.br m x n) :=
    Finset.sum_congr rfl fun x _ => by simp only [br]; ring
  have hd : F.e j (F.br k m n) + F.e k (F.br m j n) + F.e m (F.br j k n)
      = (F.e k (F.Γ n j m) - F.e m (F.Γ n j k)) + (F.e m (F.Γ n k j) - F.e j (F.Γ n k m))
        + (F.e j (F.Γ n m k) - F.e k (F.Γ n m j)) := by
    simp only [br, map_sub]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  simp only [Riem, curv, Finset.sum_sub_distrib]
  linear_combination hJ + hs - hd

/-- 曲率の対称性 R_abkd = R_kdab -/
theorem riem_pair (a b k d : ι) : F.Riem a b k d = F.Riem k d a b := by
  have f : ∀ n j k m, F.Riem n j k m = -F.Riem n j m k := F.curv_anti_form F.Γ
  have g : ∀ n j k m, F.Riem n j k m = -F.Riem j n k m := F.curv_anti_fiber F.metric
  have h : 2 * (F.Riem a b k d - F.Riem k d a b) = 0 := by
    have b1 := F.bianchi1 a b k d
    have b2 := F.bianchi1 b a k d
    have b3 := F.bianchi1 k a b d
    have b4 := F.bianchi1 d a b k
    have x1 : F.Riem a b k d = -F.Riem a b d k := f a b k d
    have x2 : F.Riem k d a b = -F.Riem d k a b := g k d a b
    have x3 : F.Riem a k d b = -F.Riem a k b d := f a k d b
    have x4 : F.Riem b a k d = F.Riem a b d k := by rw [g b a k d, f a b k d, neg_neg]
    have x5 : F.Riem b k d a = -F.Riem b k a d := f b k d a
    have x6 : F.Riem k a b d = -F.Riem a k b d := g k a b d
    have x7 : F.Riem k b d a = F.Riem b k a d := by rw [g k b d a, f b k d a, neg_neg]
    have x8 : F.Riem d a b k = -F.Riem a d b k := g d a b k
    have x9 : F.Riem d b k a = F.Riem b d a k := by rw [g d b k a, f b d k a, neg_neg]
    linear_combination b1 - b2 - b3 + b4 + 1 * x1 - 1 * x2 - 1 * x3 + 1 * x4 + 1 * x5 + 1 * x6 + 1 * x7 - 1 * x8 - 1 * x9
  exact sub_eq_zero.mp (eq_zero_of_two_mul h)

/-- 接続に P を足したときの曲率 -/
theorem curv_add (P : ι → ι → ι → R) (n j k m : ι) :
    F.curv (fun a b c => F.Γ a b c + P a b c) n j k m
      = F.Riem n j k m + (F.D3 P k n j m - F.D3 P m n j k)
        + ∑ x, (P n x k * P x j m - P n x m * P x j k) := by
  have hs : ∑ x, (((F.Γ n x k + P n x k) * (F.Γ x j m + P x j m)
          - (F.Γ n x m + P n x m) * (F.Γ x j k + P x j k)) - F.br k m x * (F.Γ n j x + P n j x))
      = ∑ x, (((F.Γ n x k * F.Γ x j m - F.Γ n x m * F.Γ x j k) - F.br k m x * F.Γ n j x)
          - (F.Γ x n k * P x j m + F.Γ x j k * P n x m + F.Γ x m k * P n j x)
          + (F.Γ x n m * P x j k + F.Γ x j m * P n x k + F.Γ x k m * P n j x)
          + (P n x k * P x j m - P n x m * P x j k)) :=
    Finset.sum_congr rfl fun x _ => by
      rw [F.metric n x k, F.metric n x m]; simp only [br]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  simp only [Riem, curv, D3, map_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination hs

/-- 共変微分は完全反対称性を保つ(1) -/
theorem D3_s12 {H : ι → ι → ι → R} (hH : Alt3 H) (a b c d : ι) :
    F.D3 H a b c d = -F.D3 H a c b d := by
  have hs : ∑ x, (F.Γ x b a * H x c d + F.Γ x c a * H b x d + F.Γ x d a * H b c x)
      = -∑ x, (F.Γ x c a * H x b d + F.Γ x b a * H c x d + F.Γ x d a * H c b x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hH.s12 x c d, hH.s12 b x d, hH.s12 b c x]; ring
  simp only [D3]
  rw [hs, hH.s12 b c d, map_neg]; ring

/-- 共変微分は完全反対称性を保つ(2) -/
theorem D3_s23 {H : ι → ι → ι → R} (hH : Alt3 H) (a b c d : ι) :
    F.D3 H a b c d = -F.D3 H a b d c := by
  have hs : ∑ x, (F.Γ x b a * H x c d + F.Γ x c a * H b x d + F.Γ x d a * H b c x)
      = -∑ x, (F.Γ x b a * H x d c + F.Γ x d a * H b x c + F.Γ x c a * H b d x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hH.s23 x c d, hH.s23 b x d, hH.s23 b c x]; ring
  simp only [D3]
  rw [hs, hH.s23 b c d, map_neg]; ring

theorem D3_smul (s : ℚ) (H : ι → ι → ι → R) (a b c d : ι) :
    F.D3 (fun a b c => algebraMap ℚ R s * H a b c) a b c d = algebraMap ℚ R s * F.D3 H a b c d := by
  have h0 : F.e a (algebraMap ℚ R s * H b c d) = algebraMap ℚ R s * F.e a (H b c d) := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  simp only [D3]
  rw [h0, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Ω_s の曲率を Riem・∇H・H² に分ける -/
theorem curv_Om (H : ι → ι → ι → R) (s : ℚ) (n j k m : ι) :
    F.curv (F.Om H s) n j k m
      = F.Riem n j k m + algebraMap ℚ R s * (F.D3 H k n j m - F.D3 H m n j k)
        + algebraMap ℚ R s ^ 2 * ∑ x, (H n x k * H x j m - H n x m * H x j k) := by
  have h := F.curv_add (fun a b c => algebraMap ℚ R s * H a b c) n j k m
  rw [F.D3_smul, F.D3_smul] at h
  have hs : ∑ x, (algebraMap ℚ R s * H n x k * (algebraMap ℚ R s * H x j m)
        - algebraMap ℚ R s * H n x m * (algebraMap ℚ R s * H x j k))
      = algebraMap ℚ R s ^ 2 * ∑ x, (H n x k * H x j m - H n x m * H x j k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hs] at h
  have h' : F.curv (F.Om H s) n j k m
      = F.curv (fun a b c => F.Γ a b c + algebraMap ℚ R s * H a b c) n j k m := rfl
  rw [h', h]; ring

/-- H² の項は添字の組の入れかえで変わらない -/
theorem HH_pair {H : ι → ι → ι → R} (hH : Alt3 H) (a b k d : ι) :
    ∑ x, (H a x k * H x b d - H a x d * H x b k)
      = ∑ x, (H k x a * H x d b - H k x b * H x d a) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hH.s13 k x a, hH.s23 x d b, ← hH.cyc k x b, ← hH.cyc a x d]; ring

/-- **添字の入れかえ**:F^s(k,d)_ab − F^{−s}(a,b)_kd = s (dH)_kabd -/
theorem exchange {H : ι → ι → ι → R} (hH : Alt3 H) (s : ℚ) (a b k d : ι) :
    F.curv (F.Om H s) a b k d - F.curv (F.Om H (-s)) k d a b
      = algebraMap ℚ R s * F.dH H k a b d := by
  rw [F.curv_Om, F.curv_Om, F.riem_pair a b k d, HH_pair hH a b k d, map_neg]
  have h1 := F.D3_s23 hH a k d b
  have h2 := F.D3_s23 hH b k d a
  have h3 : F.D3 H d a b k = F.D3 H d k a b := by
    rw [F.D3_s23 hH d a b k, F.D3_s12 hH d a k b, neg_neg]
  simp only [dH]
  linear_combination algebraMap ℚ R s * (h1 - h2 - h3)

/-- dH = 0 なら F^s(k,d)_ab = F^{−s}(a,b)_kd -/
theorem exchange_of_closed {H : ι → ι → ι → R} (hH : Alt3 H) (hd : ∀ a b c d, F.dH H a b c d = 0)
    (s : ℚ) (a b k d : ι) :
    F.curv (F.Om H s) a b k d = F.curv (F.Om H (-s)) k d a b := by
  have h := F.exchange hH s a b k d
  rw [hd, mul_zero] at h
  exact sub_eq_zero.mp h

end OFrame

end CFT.BdR
