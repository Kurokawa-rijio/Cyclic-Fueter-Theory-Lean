/-
  VIII.2 の 4 段目:共形平坦な 4 次元の計量 U² δ で、U が調和なら、スピン接続は Yang–Mills 方程式をみたす

  ∂_a は互いに可換で一次独立な導分(平らな座標の微分)、U は単元で V = U⁻¹、枠は e_a = V ∂_a。
  Levi-Civita 接続は Γ_abc = (∂_aV)δ_bc − (∂_bV)δ_ac(`cfFrame`、計量との両立と捩れゼロを示す)。

  定理(cf_ricci と cf_yangMills は添字の数が 4。ほかは任意の個数):
    * cf_riem:R_njkm = V(w_nk δ_jm − w_jk δ_nm − w_nm δ_jk + w_jm δ_nk) − |∂V|²(δ_nk δ_jm − δ_nm δ_jk)、
      w_ab = ∂_a∂_bV
    * cf_ricci:R_bd = V(ΔV) δ_bd + 2V w_bd − 3|∂V|² δ_bd
    * harm_inv:ΔU = 0 なら V ΔV = 2|∂V|²
    * div_riem:∇^aR_abkd = ∇_kR_bd − ∇_dR_bk(任意の計量、任意次元。2 段目の H = 0、f = 0 の場合)
    * cf_yangMills:ΔU = 0 なら Σ_a ∇_aF(a,b)_kd = 0(F はスピン接続 Γ の曲率)

  断り:
    * H = 0、φ = 一定 のときの、スピン接続のゲージ場の方程式についての定理である。
      共形平坦な計量で R_bd = 0 になるのは平坦な場合だけなので、曲がった例は低次の計量の方程式を
      みたさない。つまり、低次の解の上で成り立つ ymTor_of_lowE とは別の理由による
    * ΔU = 0 は十分条件(計算では、方程式の破れはスカラー曲率 −6U⁻³ΔU の微分に比例する。Lean にはない)
    * 曲率が 0 でないことは主張しない(U = 定数 なら自明)。帽子と首への適用は DumbbellSpinConnection.lean
    * 符号は Euclid。indep は関数を係数とする一次独立で、平らな座標の微分がその読み方
-/
import CFT.Unification.TorsionLowOrder

namespace CFT.BdR

/-- Kronecker の δ -/
def dl {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] (a b : ι) : R := if a = b then 1 else 0

section delta

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

omit [Fintype ι] in
theorem dl_comm (a b : ι) : dl R a b = dl R b a := by
  simp only [dl, eq_comm]

omit [Fintype ι] in
theorem dl_self (a : ι) : dl R a a = 1 := by simp [dl]

theorem sum_dl (k : ι) (f : ι → R) : ∑ x, dl R x k * f x = f k := by
  simp [dl]

theorem sum_dl2 (k m : ι) (f g h : ι → R) :
    ∑ x, (dl R x k * f x + dl R x m * g x + h x) = f k + g m + ∑ x, h x := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dl, sum_dl]

end delta

/-- 平らな座標の微分:可換で一次独立な導分 -/
structure Flat (ι : Type*) [Fintype ι] (R : Type*) [CommRing R] [Algebra ℚ R] where
  D : ι → Derivation ℚ R R
  comm : ∀ a b (f : R), D a (D b f) = D b (D a f)
  indep : ∀ a : ι → R, (∀ f, ∑ x, a x * D x f = 0) → ∀ x, a x = 0

namespace Flat

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [Algebra ℚ R] (P : Flat ι R)

/-- 計量 U² δ の正規直交枠 e_a = V ∂_a(UV = 1)と、その Levi-Civita 接続 -/
def cfFrame (U V : R) (hUV : U * V = 1) : OFrame ι R where
  e a := V • P.D a
  Γ a b c := P.D a V * dl R b c - P.D b V * dl R a c
  metric i j k := by ring
  torsion k m f := by
    have h : ∀ x, (P.D x V * dl R m k - P.D m V * dl R x k - (P.D x V * dl R k m - P.D k V * dl R x m))
          * (V • P.D x) f
        = dl R x k * (-(P.D m V) * (V * P.D x f)) + dl R x m * (P.D k V * (V * P.D x f)) + 0 := by
      intro x
      rw [dl_comm m k, Derivation.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun x _ => h x, sum_dl2]
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Finset.sum_const_zero]
    rw [P.comm k m f]; ring
  indep a h x := by
    have h1 := P.indep (fun x => a x * V) (fun f => by
      rw [← h f]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Derivation.smul_apply, smul_eq_mul]; ring) x
    linear_combination U * h1 - a x * hUV

/-- 平らな Laplacian Σ_a ∂_a∂_a f -/
def lap (f : R) : R := ∑ a, P.D a (P.D a f)

/-- |∂V|² -/
def gsq (V : R) : R := ∑ a, P.D a V * P.D a V

omit [Fintype ι] in
theorem D_dl (d : Derivation ℚ R R) (a b : ι) : d (dl R a b) = 0 := by
  unfold dl
  split_ifs
  · exact Derivation.map_one_eq_zero d
  · exact map_zero d

variable {U V : R} (hUV : U * V = 1)

/-- 共形平坦な計量の曲率 -/
theorem cf_riem (n j k m : ι) :
    (P.cfFrame U V hUV).Riem n j k m
      = V * (P.D k (P.D n V) * dl R j m - P.D k (P.D j V) * dl R n m
          - P.D m (P.D n V) * dl R j k + P.D m (P.D j V) * dl R n k)
        - P.gsq V * (dl R n k * dl R j m - dl R n m * dl R j k) := by
  have hbr : ∀ x, (P.cfFrame U V hUV).br k m x = P.D k V * dl R x m - P.D m V * dl R x k := by
    intro x
    show P.D x V * dl R m k - P.D m V * dl R x k - (P.D x V * dl R k m - P.D k V * dl R x m) = _
    rw [dl_comm m k]; ring
  have h1 : ∑ x, ((P.D n V * dl R x k - P.D x V * dl R n k) * (P.D x V * dl R j m - P.D j V * dl R x m)
        - (P.D n V * dl R x m - P.D x V * dl R n m) * (P.D x V * dl R j k - P.D j V * dl R x k))
      = P.D n V * dl R j m * P.D k V - dl R n m * P.D j V * P.D k V
        + (dl R n k * P.D j V * P.D m V - P.D n V * dl R j k * P.D m V)
        - P.gsq V * (dl R n k * dl R j m - dl R n m * dl R j k) := by
    have : ∀ x, ((P.D n V * dl R x k - P.D x V * dl R n k) * (P.D x V * dl R j m - P.D j V * dl R x m)
        - (P.D n V * dl R x m - P.D x V * dl R n m) * (P.D x V * dl R j k - P.D j V * dl R x k))
      = dl R x k * (P.D n V * dl R j m * P.D x V - dl R n m * P.D j V * P.D x V)
        + dl R x m * (dl R n k * P.D j V * P.D x V - P.D n V * dl R j k * P.D x V)
        + P.D x V * P.D x V * -(dl R n k * dl R j m - dl R n m * dl R j k) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, sum_dl2, ← Finset.sum_mul, gsq]; ring
  have h2 : ∑ x, (P.D k V * dl R x m - P.D m V * dl R x k) * (P.D n V * dl R j x - P.D j V * dl R n x)
      = -(P.D m V * (P.D n V * dl R j k - P.D j V * dl R n k))
        + P.D k V * (P.D n V * dl R j m - P.D j V * dl R n m) := by
    have : ∀ x, (P.D k V * dl R x m - P.D m V * dl R x k) * (P.D n V * dl R j x - P.D j V * dl R n x)
      = dl R x k * (-(P.D m V * (P.D n V * dl R j x - P.D j V * dl R n x)))
        + dl R x m * (P.D k V * (P.D n V * dl R j x - P.D j V * dl R n x)) + 0 := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, sum_dl2, Finset.sum_const_zero, add_zero]
  have h3 : ∀ k n j m, (V • P.D k) (P.D n V * dl R j m - P.D j V * dl R n m)
      = V * (P.D k (P.D n V) * dl R j m - P.D k (P.D j V) * dl R n m) := by
    intro k n j m
    simp only [Derivation.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz, D_dl, mul_zero,
      zero_add]
    ring
  have h4 : (P.cfFrame U V hUV).Riem n j k m
      = (V • P.D k) (P.D n V * dl R j m - P.D j V * dl R n m)
        - (V • P.D m) (P.D n V * dl R j k - P.D j V * dl R n k)
        + ∑ x, ((P.D n V * dl R x k - P.D x V * dl R n k) * (P.D x V * dl R j m - P.D j V * dl R x m)
          - (P.D n V * dl R x m - P.D x V * dl R n m) * (P.D x V * dl R j k - P.D j V * dl R x k))
        - ∑ x, (P.cfFrame U V hUV).br k m x * (P.D n V * dl R j x - P.D j V * dl R n x) := rfl
  rw [h4, h1, h3, h3, Finset.sum_congr rfl fun x _ => by rw [hbr x], h2]
  ring

/-- 共形平坦な 4 次元の計量の Ricci テンソル -/
theorem cf_ricci (h4 : Fintype.card ι = 4) (b d : ι) :
    (P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ b d
      = V * P.lap V * dl R b d + 2 * (V * P.D b (P.D d V)) - 3 * (P.gsq V * dl R b d) := by
  have h0 : (P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ b d
      = ∑ n, (P.cfFrame U V hUV).Riem n b n d := rfl
  have h1 : ∀ n, (P.cfFrame U V hUV).Riem n b n d
      = dl R n d * (-(V * P.D n (P.D b V)) + P.gsq V * dl R b n) + dl R n b * (-(V * P.D d (P.D n V)))
        + (P.D n (P.D n V) * (V * dl R b d) + (V * P.D d (P.D b V) - P.gsq V * dl R b d)) := by
    intro n
    rw [P.cf_riem hUV, dl_self, dl_comm n b]; ring
  rw [h0, Finset.sum_congr rfl fun n _ => h1 n, sum_dl2, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, h4, P.comm d b V]
  simp only [lap, nsmul_eq_mul, Nat.cast_ofNat]
  ring

omit [DecidableEq ι] in
/-- UV = 1 で U が調和なら V ΔV = 2|∂V|² -/
theorem harm_inv {U V : R} (hUV : U * V = 1) (hU : P.lap U = 0) : V * P.lap V = 2 * P.gsq V := by
  have h1 : ∀ a, U * P.D a V + V * P.D a U = 0 := by
    intro a
    have := congrArg (P.D a) hUV
    rwa [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
  have h2 : ∀ a, U * P.D a (P.D a V) + V * P.D a (P.D a U) = 2 * (U * U) * (P.D a V * P.D a V) := by
    intro a
    have := congrArg (P.D a) (h1 a)
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_zero] at this
    linear_combination this + 2 * P.D a U * P.D a V * hUV - 2 * U * P.D a V * h1 a
  have h3 : U * P.lap V + V * P.lap U = 2 * (U * U) * P.gsq V := by
    simp only [lap, gsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => h2 a
  rw [hU, mul_zero, add_zero] at h3
  linear_combination V * V * h3 - (V * P.lap V) * hUV + 2 * P.gsq V * (U * V + 1) * hUV

end Flat

/-- 曲率の発散は Ricci テンソルの微分の反対称化(縮約した第二 Bianchi、任意の計量) -/
theorem OFrame.div_riem {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : OFrame ι R) (b k d : ι) :
    F.divG F.Γ (F.curv F.Γ) b k d
      = F.D2 F.Γ (F.ricT F.Γ) k b d - F.D2 F.Γ (F.ricT F.Γ) d b k := by
  have hH : Alt3 (fun _ _ _ : ι => (0 : R)) := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  have hO : ∀ s, F.Om (fun _ _ _ => 0) s = F.Γ := by
    intro s; funext a b c; simp [OFrame.Om]
  have h := F.div_eq hH 0 b k d
  rw [hO, hO] at h
  have hG : (fun k d a b => F.curv F.Γ a b k d) = F.curv F.Γ := by
    funext k d a b; exact F.riem_pair a b k d
  rw [hG] at h
  simpa using h

/-- **共形平坦な 4 次元の計量 U² δ で ΔU = 0 なら、スピン接続は Yang–Mills 方程式をみたす** -/
theorem Flat.cf_yangMills {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [Algebra ℚ R] (P : Flat ι R) (h4 : Fintype.card ι = 4) {U V : R} (hUV : U * V = 1)
    (hU : P.lap U = 0) (b k d : ι) :
    (P.cfFrame U V hUV).divG (P.cfFrame U V hUV).Γ
      ((P.cfFrame U V hUV).curv (P.cfFrame U V hUV).Γ) b k d = 0 := by
  have hr : ∀ b d, (P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ b d
      = 2 * (V * P.D b (P.D d V)) - P.gsq V * dl R b d := by
    intro b d
    rw [P.cf_ricci hUV h4]
    linear_combination dl R b d * P.harm_inv hUV hU
  -- 補助:∂_k|∂V|² と v·w
  have hg : ∀ k, P.D k (P.gsq V) = 2 * ∑ x, P.D x V * P.D x (P.D k V) := by
    intro k
    simp only [Flat.gsq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, P.comm k x V]; ring
  have hD : ∀ k b d, (P.cfFrame U V hUV).D2 (P.cfFrame U V hUV).Γ
        ((P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ) k b d
      = 2 * V * (P.D k V * P.D b (P.D d V)) + 2 * V * V * P.D k (P.D b (P.D d V))
        - 2 * V * (∑ x, P.D x V * P.D x (P.D k V)) * dl R b d
        - dl R b k * (2 * V * (∑ x, P.D x V * P.D x (P.D d V)) - P.gsq V * P.D d V)
        + P.D b V * (2 * (V * P.D k (P.D d V)) - P.gsq V * dl R k d)
        - dl R d k * (2 * V * (∑ x, P.D x V * P.D x (P.D b V)) - P.gsq V * P.D b V)
        + P.D d V * (2 * (V * P.D b (P.D k V)) - P.gsq V * dl R b k) := by
    intro k b d
    have e1 : (V • P.D k) (2 * (V * P.D b (P.D d V)) - P.gsq V * dl R b d)
        = 2 * V * (P.D k V * P.D b (P.D d V)) + 2 * V * V * P.D k (P.D b (P.D d V))
          - 2 * V * (∑ x, P.D x V * P.D x (P.D k V)) * dl R b d := by
      have e2 : P.D k (2 * (V * P.D b (P.D d V))) = 2 * P.D k (V * P.D b (P.D d V)) := by
        rw [two_mul, map_add, two_mul]
      rw [Derivation.smul_apply, smul_eq_mul, map_sub, e2, Derivation.leibniz, Derivation.leibniz,
        Flat.D_dl, hg k]
      simp only [smul_eq_mul]; ring
    have e3 : ∑ x, ((P.D x V * dl R b k - P.D b V * dl R x k)
            * (2 * (V * P.D x (P.D d V)) - P.gsq V * dl R x d)
          + (P.D x V * dl R d k - P.D d V * dl R x k)
            * (2 * (V * P.D b (P.D x V)) - P.gsq V * dl R b x))
        = (-(P.D b V) * (2 * (V * P.D k (P.D d V)) - P.gsq V * dl R k d)
            - P.D d V * (2 * (V * P.D b (P.D k V)) - P.gsq V * dl R b k))
          + (-(P.gsq V) * dl R b k * P.D d V)
          + ((∑ x, P.D x V * P.D x (P.D d V)) * (2 * V * dl R b k)
            + (∑ x, P.D x V * P.D x (P.D b V)) * (2 * V * dl R d k)
            - P.D b V * (P.gsq V * dl R d k)) := by
      have t : ∀ x, ((P.D x V * dl R b k - P.D b V * dl R x k)
            * (2 * (V * P.D x (P.D d V)) - P.gsq V * dl R x d)
          + (P.D x V * dl R d k - P.D d V * dl R x k)
            * (2 * (V * P.D b (P.D x V)) - P.gsq V * dl R b x))
        = (dl R x k * (-(P.D b V) * (2 * (V * P.D x (P.D d V)) - P.gsq V * dl R x d)
              - P.D d V * (2 * (V * P.D b (P.D x V)) - P.gsq V * dl R b x))
            + dl R x d * (-(P.gsq V) * dl R b k * P.D x V)
            + (P.D x V * P.D x (P.D d V) * (2 * V * dl R b k)
              + P.D x V * P.D x (P.D b V) * (2 * V * dl R d k)))
          + dl R x b * (-(P.D x V * (P.gsq V * dl R d k))) := by
        intro x
        rw [P.comm b x V, dl_comm b x]; ring
      rw [Finset.sum_congr rfl fun x _ => t x, Finset.sum_add_distrib, sum_dl2, sum_dl,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
    have e4 : (P.cfFrame U V hUV).D2 (P.cfFrame U V hUV).Γ
        ((P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ) k b d
      = (V • P.D k) ((P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ b d)
        - ∑ x, ((P.D x V * dl R b k - P.D b V * dl R x k)
            * (P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ x d
          + (P.D x V * dl R d k - P.D d V * dl R x k)
            * (P.cfFrame U V hUV).ricT (P.cfFrame U V hUV).Γ b x) := rfl
    rw [e4]
    simp only [hr]
    rw [e1, e3]; ring
  rw [OFrame.div_riem, hD, hD, P.comm k d V, dl_comm d k, P.comm b d V, P.comm b k V,
    P.comm k d (P.D b V)]
  ring

end CFT.BdR
