/-
  VIII.2 の補題の 2 段目:Bergshoeff–de Roo 型の恒等式(任意次元、正規直交枠)

  記号は BismutFrame.lean のとおり。Ω_s = Γ + s H、F^s をその曲率、f_a を任意の 1 形式の枠の成分として
    E_bd = Σ_a F^s(a,d)_ab + 2 (∇^s_d f)_b                         (lowE)
    Y_b,kd = Σ_a ∇_a F^{−s}(a,b)_kd − 2 Σ_a f_a F^{−s}(a,b)_kd + s Σ_ax H_abx F^{−s}(a,x)_kd   (ymTor)
  とおく。Y の微分は、形の添字 a, b に Levi-Civita、so(n) の添字 k, d に Ω_{−s} を使う。

  定理:
    * bianchi2:任意の接続 Ω の第二 Bianchi 恒等式
    * ricci_id:∇_k(∇f)_bd − ∇_d(∇f)_bk = −Σ_x F(k,d)_xb f_x
    * ymTor_eq:dH = 0 なら Y_b,kd = ∇_k E_bd − ∇_d E_bk
      (右辺の微分は b に Ω_s、形の添字に Levi-Civita)
    * ymTor_of_lowE:dH = 0 かつ E = 0 なら Y = 0(逆は主張しない)

  断り:
    * s は任意の有理数、f は勾配でなくてもよい。s ≠ 0 は H の正規化のとり方にあたる。
      E の反対称部分を H の方程式と読めるのは f が勾配のとき(TorsionLowOrder.lean)
    * ヘテロティックでは、α′ の最低次(dH = 0)で s = 1/2、f = ∂φ として読む。
      ディラトンの方程式は E = 0 に含まれない
    * Y を作用の A についての変分と読むには、A を独立な変数とみて、作用の F² の係数と
      H の Chern–Simons 項の係数の比を決め、B の方程式を使う必要がある。その変分は形式化していない
    * 「Bergshoeff–de Roo 型」は、補題の核になる恒等式という意味。
      作用を Ω_{−s} で変分する部分と、α′ の次数の議論は入っていない
-/
import CFT.Unification.BismutFrame
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

namespace CFT.BdR

namespace OFrame

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R] (F : OFrame ι R)

/-! ### 第二 Bianchi 恒等式(行列の形) -/

/-- 行列の成分ごとの微分 -/
def mE (a : ι) (M : Matrix ι ι R) : Matrix ι ι R := fun n j => F.e a (M n j)

/-- 接続の行列 Ω_k -/
def mOm (Ω : ι → ι → ι → R) (k : ι) : Matrix ι ι R := fun n j => Ω n j k

/-- 曲率の行列 F(e_k, e_m) -/
def mF (Ω : ι → ι → ι → R) (k m : ι) : Matrix ι ι R := fun n j => F.curv Ω n j k m

theorem mE_add (a : ι) (M N : Matrix ι ι R) : F.mE a (M + N) = F.mE a M + F.mE a N := by
  ext n j; simp [mE]

theorem mE_sub (a : ι) (M N : Matrix ι ι R) : F.mE a (M - N) = F.mE a M - F.mE a N := by
  ext n j; simp [mE]

theorem mE_mul (a : ι) (M N : Matrix ι ι R) : F.mE a (M * N) = F.mE a M * N + M * F.mE a N := by
  ext n j
  simp only [mE, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem mE_sum_smul (a : ι) (r : ι → R) (M : ι → Matrix ι ι R) :
    F.mE a (∑ x, r x • M x) = ∑ x, F.e a (r x) • M x + ∑ x, r x • F.mE a (M x) := by
  ext n j
  simp only [mE, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, map_sum, smul_eq_mul,
    Derivation.leibniz, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem mE_comm (a k : ι) (M : Matrix ι ι R) :
    F.mE a (F.mE k M) - F.mE k (F.mE a M) = ∑ x, F.br a k x • F.mE x M := by
  ext n j
  simp only [mE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact F.torsion a k (M n j)

theorem mF_eq (Ω : ι → ι → ι → R) (k m : ι) :
    F.mF Ω k m = F.mE k (mOm Ω m) - F.mE m (mOm Ω k)
      + (mOm Ω k * mOm Ω m - mOm Ω m * mOm Ω k) - ∑ x, F.br k m x • mOm Ω x := by
  ext n j
  simp only [mF, curv, mE, mOm, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]

/-- 巡回和をとる前の展開 -/
theorem bianchi2_aux (Ω : ι → ι → ι → R) (a k m : ι) :
    F.mE a (F.mF Ω k m) + (mOm Ω a * F.mF Ω k m - F.mF Ω k m * mOm Ω a)
        + ∑ x, F.br k m x • F.mF Ω a x
      = (F.mE a (F.mE k (mOm Ω m)) - F.mE a (F.mE m (mOm Ω k)))
        - (F.mE k (F.mE m (mOm Ω a)) - F.mE m (F.mE k (mOm Ω a)))
        + (F.mE a (mOm Ω k) * mOm Ω m + mOm Ω k * F.mE a (mOm Ω m)
            - (F.mE a (mOm Ω m) * mOm Ω k + mOm Ω m * F.mE a (mOm Ω k)))
        + (mOm Ω a * (F.mE k (mOm Ω m) - F.mE m (mOm Ω k)
              + (mOm Ω k * mOm Ω m - mOm Ω m * mOm Ω k))
            - (F.mE k (mOm Ω m) - F.mE m (mOm Ω k)
              + (mOm Ω k * mOm Ω m - mOm Ω m * mOm Ω k)) * mOm Ω a)
        - ∑ y, (F.e a (F.br k m y) + ∑ x, F.br k m x * F.br a x y) • mOm Ω y := by
  have h1 : ∑ x, F.br k m x • F.mF Ω a x
      = ∑ x, F.br k m x • F.mE a (mOm Ω x) - ∑ x, F.br k m x • F.mE x (mOm Ω a)
        + (mOm Ω a * (∑ x, F.br k m x • mOm Ω x) - (∑ x, F.br k m x • mOm Ω x) * mOm Ω a)
        - ∑ y, (∑ x, F.br k m x * F.br a x y) • mOm Ω y := by
    have h2 : ∑ y, (∑ x, F.br k m x * F.br a x y) • mOm Ω y
        = ∑ x, F.br k m x • ∑ y, F.br a x y • mOm Ω y := by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    rw [h2, Finset.mul_sum, Finset.sum_mul]
    simp only [mF_eq, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, ← F.mE_comm k m (mOm Ω a), F.mF_eq Ω k m, mE_sub, mE_add, mE_sub, mE_sub, mE_mul, mE_mul,
    mE_sum_smul]
  simp only [add_smul, Finset.sum_add_distrib, mul_sub, sub_mul, mul_add, add_mul]
  abel

/-- **第二 Bianchi 恒等式**(任意の接続、枠の成分) -/
theorem bianchi2 (Ω : ι → ι → ι → R) (n j a k m : ι) :
    (F.e a (F.curv Ω n j k m)
        + ∑ x, (Ω n x a * F.curv Ω x j k m - F.curv Ω n x k m * Ω x j a)
        + ∑ x, F.br k m x * F.curv Ω n j a x)
      + (F.e k (F.curv Ω n j m a)
        + ∑ x, (Ω n x k * F.curv Ω x j m a - F.curv Ω n x m a * Ω x j k)
        + ∑ x, F.br m a x * F.curv Ω n j k x)
      + (F.e m (F.curv Ω n j a k)
        + ∑ x, (Ω n x m * F.curv Ω x j a k - F.curv Ω n x a k * Ω x j m)
        + ∑ x, F.br a k x * F.curv Ω n j m x) = 0 := by
  have hJ : ∑ y, (F.e a (F.br k m y) + ∑ x, F.br k m x * F.br a x y) • mOm Ω y
      + ∑ y, (F.e k (F.br m a y) + ∑ x, F.br m a x * F.br k x y) • mOm Ω y
      + ∑ y, (F.e m (F.br a k y) + ∑ x, F.br a k x * F.br m x y) • mOm Ω y = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← add_smul, ← add_smul, F.jacobi a k m y, zero_smul]
  have hM : (F.mE a (F.mF Ω k m) + (mOm Ω a * F.mF Ω k m - F.mF Ω k m * mOm Ω a)
        + ∑ x, F.br k m x • F.mF Ω a x)
      + (F.mE k (F.mF Ω m a) + (mOm Ω k * F.mF Ω m a - F.mF Ω m a * mOm Ω k)
        + ∑ x, F.br m a x • F.mF Ω k x)
      + (F.mE m (F.mF Ω a k) + (mOm Ω m * F.mF Ω a k - F.mF Ω a k * mOm Ω m)
        + ∑ x, F.br a k x • F.mF Ω m x) = 0 := by
    rw [F.bianchi2_aux Ω a k m, F.bianchi2_aux Ω k m a, F.bianchi2_aux Ω m a k, ← neg_eq_zero.mpr hJ]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
    abel
  have h := congrFun (congrFun hM n) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mE, mF, mOm] at h
  simp only [Finset.sum_sub_distrib]
  exact h

/-! ### 低次の方程式と、捩れのあるゲージ場の方程式 -/

/-- 2 階の量の微分:ファイバーの添字 b に Ω、形の添字 d に Levi-Civita -/
def D2 (Ω : ι → ι → ι → R) (E : ι → ι → R) (k b d : ι) : R :=
  F.e k (E b d) - ∑ x, (Ω x b k * E x d + F.Γ x d k * E b x)

/-- Ω の Ricci 縮約 Σ_a F(a,d)_ab -/
def ricT (Ω : ι → ι → ι → R) (b d : ι) : R := ∑ a, F.curv Ω a b a d

/-- 1 階の量の共変微分 (∇_d f)_b -/
def D1 (Ω : ι → ι → ι → R) (f : ι → R) (b d : ι) : R := F.e d (f b) - ∑ x, Ω x b d * f x

/-- 低次の方程式の左辺 E_bd = Σ_a F^s(a,d)_ab + 2 (∇^s_d f)_b -/
def lowE (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) (b d : ι) : R :=
  F.ricT (F.Om H s) b d + 2 * F.D1 (F.Om H s) f b d

/-- so(n) に値をとる 2 形式 G_kd(a,b) の発散 Σ_a (∇_a G)_kd(a,b)
  (k, d に Ω、a, b に Levi-Civita) -/
def divG (Ω : ι → ι → ι → R) (G : ι → ι → ι → ι → R) (b k d : ι) : R :=
  ∑ a, (F.e a (G k d a b) - ∑ x, (Ω x k a * G x d a b + Ω x d a * G k x a b)
    - ∑ x, (F.Γ x a a * G k d x b + F.Γ x b a * G k d a x))

/-- 接続 Ω_{−s} の、f と H の入ったゲージ場の方程式の左辺 -/
def ymTor (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) (b k d : ι) : R :=
  F.divG (F.Om H (-s)) (F.curv (F.Om H (-s))) b k d
    - 2 * ∑ a, f a * F.curv (F.Om H (-s)) k d a b
    + algebraMap ℚ R s * ∑ a, ∑ x, H a b x * F.curv (F.Om H (-s)) k d a x

/-- ∇∇f の反対称化 -/
theorem ricci_id (Ω : ι → ι → ι → R) (f : ι → R) (b k d : ι) :
    F.D2 Ω (F.D1 Ω f) k b d - F.D2 Ω (F.D1 Ω f) d b k = -∑ x, F.curv Ω x b k d * f x := by
  have ht := F.torsion k d (f b)
  have l1 : ∀ k d, F.e k (∑ x, Ω x b d * f x)
      = ∑ x, F.e k (Ω x b d) * f x + ∑ x, Ω x b d * F.e k (f x) := by
    intro k d
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have l2 : ∀ k d, ∑ x, Ω x b k * ∑ y, Ω y x d * f y = ∑ x, (∑ y, Ω x y d * Ω y b k) * f x := by
    intro k d
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have l3 : ∀ k d, ∑ x, F.Γ x d k * ∑ y, Ω y b x * f y = ∑ x, (∑ y, F.Γ y d k * Ω x b y) * f x := by
    intro k d
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hR : ∑ x, F.curv Ω x b k d * f x
      = ∑ x, F.e k (Ω x b d) * f x - ∑ x, F.e d (Ω x b k) * f x
        + (∑ x, (∑ y, Ω x y k * Ω y b d) * f x - ∑ x, (∑ y, Ω x y d * Ω y b k) * f x)
        - (∑ x, (∑ y, F.Γ y d k * Ω x b y) * f x - ∑ x, (∑ y, F.Γ y k d * Ω x b y) * f x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [curv, br, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hR]
  simp only [sub_mul, Finset.sum_sub_distrib] at ht
  simp only [D2, D1, map_sub, l1, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, l2, l3]
  linear_combination ht

/-- 第二 Bianchi の縮約(P は F^s を P_ab(k,d) と見たもの) -/
theorem div_eq {H : ι → ι → ι → R} (hH : Alt3 H) (s : ℚ) (b k d : ι) :
    F.divG (F.Om H (-s)) (fun k d a b => F.curv (F.Om H s) a b k d) b k d
        + algebraMap ℚ R s * ∑ a, ∑ x, H a b x * F.curv (F.Om H s) a x k d
      = F.D2 (F.Om H s) (F.ricT (F.Om H s)) k b d - F.D2 (F.Om H s) (F.ricT (F.Om H s)) d b k := by
  have hB : ∑ a, _ = ∑ a : ι, (0 : R) :=
    Finset.sum_congr rfl fun a _ => F.bianchi2 (F.Om H s) a b a k d
  have hP : ∀ n j k m, F.curv (F.Om H s) n j k m = -F.curv (F.Om H s) n j m k :=
    F.curv_anti_form (F.Om H s)
  have hO : ∀ a b c, F.Om H s a b c = F.Γ a b c + algebraMap ℚ R s * H a b c := fun _ _ _ => rfl
  have hO' : ∀ a b c, F.Om H (-s) a b c = F.Γ a b c - algebraMap ℚ R s * H a b c := by
    intro a b c; simp only [Om, map_neg]; ring
  have hric : ∀ b d, F.ricT (F.Om H s) b d = ∑ a, F.curv (F.Om H s) a b a d := fun _ _ => rfl
  generalize F.curv (F.Om H s) = P at hB hP hric ⊢
  generalize algebraMap ℚ R s = t at hO hO' ⊢
  -- 縮約した添字の付けかえ
  have w1 : ∑ a, ∑ x, F.Om H s a x k * P x b d a = ∑ a, ∑ x, F.Om H s x a k * P a b d x :=
    Finset.sum_comm
  have w2 : ∑ a, ∑ x, F.Om H s a x d * P x b a k = ∑ a, ∑ x, F.Om H s x a d * P a b x k :=
    Finset.sum_comm
  have v1 : ∀ k d, ∑ x, F.Om H s x b k * ∑ a, P a x a d = ∑ a, ∑ x, F.Om H s x b k * P a x a d := by
    intro k d; simp only [Finset.mul_sum]; exact Finset.sum_comm
  have v2 : ∀ k d, ∑ x, F.Γ x d k * ∑ a, P a b a x = ∑ a, ∑ x, F.Γ x d k * P a b a x := by
    intro k d; simp only [Finset.mul_sum]; exact Finset.sum_comm
  have hs : ∑ a, ∑ x, (-(F.Om H (-s) x k a * P a b x d) - F.Om H (-s) x d a * P a b k x
        - F.Γ x a a * P x b k d - F.Γ x b a * P a x k d + t * (H a b x * P a x k d)
        + F.Om H s x b k * P a x a d + F.Γ x d k * P a b a x
        - F.Om H s x b d * P a x a k - F.Γ x k d * P a b a x
        - F.Om H s a x a * P x b k d + P a x k d * F.Om H s x b a - F.br k d x * P a b a x
        - F.Om H s x a k * P a b d x + P a x d a * F.Om H s x b k - F.br d a x * P a b k x
        - F.Om H s x a d * P a b x k + P a x a k * F.Om H s x b d - F.br a k x * P a b d x) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
    have g1 : H a x a = 0 := by
      refine eq_zero_of_two_mul ?_
      have := hH.s13 a x a
      linear_combination this
    simp only [hO, hO', br]
    rw [hP a b x d, hP a x d a, hP a b x k, F.metric a x a, g1, hH.s13 x b a, hH.s23 x a k,
      hH.s23 x a d]
    ring
  have hd : ∀ (c b d : ι), F.e c (∑ a, P a b a d) = ∑ a, F.e c (P a b a d) := fun _ _ _ => map_sum _ _ _
  have hn : ∑ a, F.e k (P a b d a) = -∑ a, F.e k (P a b a d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hP a b d a, map_neg]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const_zero, ← Finset.mul_sum] at hs hB
  simp only [divG, D2, hric, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, v1, v2]
  rw [w1, w2, hn] at hB
  linear_combination hs + hB

/-- **Bergshoeff–de Roo 型の恒等式**:dH = 0 なら
  接続 Ω_{−s} のゲージ場の方程式の左辺は、低次の方程式の左辺の微分の反対称化に等しい -/
theorem ymTor_eq {H : ι → ι → ι → R} (hH : Alt3 H) (hd : ∀ a b c d, F.dH H a b c d = 0)
    (s : ℚ) (f : ι → R) (b k d : ι) :
    F.ymTor H s f b k d
      = F.D2 (F.Om H s) (F.lowE H s f) k b d - F.D2 (F.Om H s) (F.lowE H s f) d b k := by
  have hG : F.curv (F.Om H (-s)) = fun k d a b => F.curv (F.Om H s) a b k d := by
    funext k d a b; exact (F.exchange_of_closed hH hd s a b k d).symm
  have h1 := F.div_eq hH s b k d
  have h2 := F.ricci_id (F.Om H s) f b k d
  have h3 : ∀ k d, F.D2 (F.Om H s) (F.lowE H s f) k b d
      = F.D2 (F.Om H s) (F.ricT (F.Om H s)) k b d + 2 * F.D2 (F.Om H s) (F.D1 (F.Om H s) f) k b d := by
    intro k d
    have e2 : F.e k (2 * F.D1 (F.Om H s) f b d) = 2 * F.e k (F.D1 (F.Om H s) f b d) := by
      rw [two_mul, map_add, two_mul]
    have hs : ∑ x, (F.Om H s x b k * F.lowE H s f x d + F.Γ x d k * F.lowE H s f b x)
        = ∑ x, (F.Om H s x b k * F.ricT (F.Om H s) x d + F.Γ x d k * F.ricT (F.Om H s) b x)
          + 2 * ∑ x, (F.Om H s x b k * F.D1 (F.Om H s) f x d + F.Γ x d k * F.D1 (F.Om H s) f b x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [lowE]; ring
    simp only [D2]
    rw [hs, show F.lowE H s f b d = F.ricT (F.Om H s) b d + 2 * F.D1 (F.Om H s) f b d from rfl,
      map_add, e2]
    ring
  have h4 : ∑ a, f a * F.curv (F.Om H s) a b k d = ∑ a, F.curv (F.Om H s) a b k d * f a :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h3, h3]
  simp only [ymTor]
  rw [hG]
  simp only [h4]
  linear_combination h1 - 2 * h2

/-- dH = 0 で低次の方程式 E = 0 が成り立てば、Ω_{−s} のゲージ場の方程式が成り立つ -/
theorem ymTor_of_lowE {H : ι → ι → ι → R} (hH : Alt3 H) (hd : ∀ a b c d, F.dH H a b c d = 0)
    (s : ℚ) (f : ι → R) (hE : ∀ b d, F.lowE H s f b d = 0) (b k d : ι) :
    F.ymTor H s f b k d = 0 := by
  rw [F.ymTor_eq hH hd]
  simp [D2, hE]

end OFrame

end CFT.BdR
