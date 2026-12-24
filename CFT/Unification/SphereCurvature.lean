/-
  座標の計量の成分の偏微分から作るスカラー曲率（X.10-B）。

  ℝⁿ の点 y での計量の成分 g_ab(y) について
  * 偏微分 `pd`（座標の方向の実際の微分）、Christoffel 記号 `Gam`、Ricci テンソル `ricC`、スカラー曲率 `scalC` を定義する。
      Γ^a_bc = Σ_d g^ad (∂_b g_dc + ∂_c g_db − ∂_d g_bc)/2
      R_bd = Σ_a (∂_a Γ^a_bd − ∂_d Γ^a_ba + Σ_f (Γ^a_af Γ^f_bd − Γ^a_df Γ^f_ba))、R = Σ g^bd R_bd
  * R は 2 階までの微分の値 (g, ∂g, ∂∂g) の代数的な式 `jScal` に等しい（`scalC_eq`）。
  * (R − c)√det g は、det g > 0 の所で (g, ∂g, ∂∂g) の滑らかな関数である（`contDiffAt_Fdens`）。
-/
import CFT.Unification.SphereBasics
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.SphereVar -- 座標の計量のスカラー曲率（X.10-B、曲率）。監査ずみの組。

open Finset Filter Topology

section defs

variable {n : ℕ}

/-- 座標 y_c の方向の偏微分 ∂_c h(y)（定義） -/
noncomputable def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Fin n) (h : V n → F) (y : V n) : F :=
  deriv (fun s : ℝ => h (y + s • e c)) 0

/-- 行列の逆行列の成分（定義） -/
noncomputable def mInv (M : Fin n → Fin n → ℝ) (a b : Fin n) : ℝ := (Matrix.of M)⁻¹ a b

/-- 行列式（定義） -/
noncomputable def mDet (M : Fin n → Fin n → ℝ) : ℝ := (Matrix.of M).det

/-- Christoffel 記号 Γ^a_bc（定義） -/
noncomputable def Gam (g : V n → Fin n → Fin n → ℝ) (a b c : Fin n) (y : V n) : ℝ :=
  ∑ d, mInv (g y) a d * ((pd b (fun z => g z d c) y + pd c (fun z => g z d b) y - pd d (fun z => g z b c) y) / 2)

/-- Ricci テンソル R_bd（定義） -/
noncomputable def ricC (g : V n → Fin n → Fin n → ℝ) (b d : Fin n) (y : V n) : ℝ :=
  ∑ a, (pd a (Gam g a b d) y - pd d (Gam g a b a) y
    + ∑ f, (Gam g a a f y * Gam g f b d y - Gam g a d f y * Gam g f b a y))

/-- スカラー曲率 R = Σ g^bd R_bd（定義） -/
noncomputable def scalC (g : V n → Fin n → Fin n → ℝ) (y : V n) : ℝ := ∑ b, ∑ d, mInv (g y) b d * ricC g b d y

/-- 第 1 種の Christoffel 記号（微分の値 D c a b = ∂_c g_ab から、定義） -/
noncomputable def chr1 (D : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ := (D b a c + D c a b - D a b c) / 2

/-- 第 2 種の Christoffel 記号（定義） -/
noncomputable def jG (I : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  ∑ d, I a d * chr1 D d b c

/-- 逆行列の微分 ∂_c g^ab = −g^ap ∂_c g_pq g^qb（定義） -/
noncomputable def jdI (I : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (c a b : Fin n) : ℝ :=
  -∑ p, ∑ q, I a p * D c p q * I q b

/-- Christoffel 記号の微分 ∂_c Γ^a_bd（H e c a b = ∂_e ∂_c g_ab、定義） -/
noncomputable def jdG (I : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → ℝ) (c a b d : Fin n) : ℝ :=
  ∑ f, (jdI I D c a f * chr1 D f b d + I a f * chr1 (H c) f b d)

/-- 微分の値から作る Ricci テンソル（定義） -/
noncomputable def jRic (I : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ :=
  ∑ a, (jdG I D H a a b d - jdG I D H d a b a + ∑ f, (jG I D a a f * jG I D f b d - jG I D a d f * jG I D f b a))

/-- 微分の値から作るスカラー曲率（定義） -/
noncomputable def jScal (I : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ := ∑ b, ∑ d, I b d * jRic I D H b d

/-- 計量の 2 階までの微分の値 (g, ∂g, ∂∂g) の空間（定義） -/
abbrev JetE (n : ℕ) :=
  (Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → Fin n → ℝ)

/-- (R − c)√det g を (g, ∂g, ∂∂g) の関数とみたもの（定義） -/
noncomputable def Fdens (c : ℝ) (j : JetE n) : ℝ :=
  (jScal (mInv j.1) j.2.1 j.2.2 - c) * Real.sqrt (mDet j.1)

end defs

section inverse

variable {n : ℕ}

/-- 補題（中）：行列式は成分の滑らかな関数 -/
theorem contDiff_mDet {m : WithTop ℕ∞} : ContDiff ℝ m (fun M : Fin n → Fin n → ℝ => mDet M) := by
  have h : (fun M : Fin n → Fin n → ℝ => mDet M)
      = fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    exact Matrix.det_apply' _
  rw [h]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℝ (σ i) i)

/-- 補題（中）：余因子の成分は滑らかな関数 -/
theorem contDiff_adj {m : WithTop ℕ∞} (a b : Fin n) :
    ContDiff ℝ m (fun M : Fin n → Fin n → ℝ => (Matrix.of M).adjugate a b) := by
  have h : (fun M : Fin n → Fin n → ℝ => (Matrix.of M).adjugate a b)
      = fun M => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ)
        * ∏ i, (if σ i = b then (Pi.single a (1 : ℝ) : Fin n → ℝ) i else M (σ i) i) := by
    funext M
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [Matrix.updateRow_apply]
    rfl
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  by_cases hi : σ i = b
  · simp only [hi, if_true]
    exact contDiff_const
  · simp only [hi, if_false]
    exact contDiff_apply_apply ℝ ℝ (σ i) i

/-- 補題（中）：逆行列の成分は det ≠ 0 の所で滑らか -/
theorem contDiffAt_mInv {m : WithTop ℕ∞} {M : Fin n → Fin n → ℝ} (h0 : mDet M ≠ 0) (a b : Fin n) :
    ContDiffAt ℝ m (fun M : Fin n → Fin n → ℝ => mInv M a b) M := by
  have h : (fun M : Fin n → Fin n → ℝ => mInv M a b) = fun M => (mDet M)⁻¹ * (Matrix.of M).adjugate a b := by
    funext M
    unfold mInv mDet
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [h]
  exact (contDiff_mDet.contDiffAt.inv h0).mul (contDiff_adj a b).contDiffAt

/-- 補題（軽）：g⁻¹g = 1 の成分 -/
theorem mInv_mul {M : Fin n → Fin n → ℝ} (h0 : mDet M ≠ 0) (a b : Fin n) :
    ∑ c, mInv M a c * M c b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of M) (isUnit_iff_ne_zero.mpr h0)) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- 補題（軽）：gg⁻¹ = 1 の成分 -/
theorem mul_mInv {M : Fin n → Fin n → ℝ} (h0 : mDet M ≠ 0) (a b : Fin n) :
    ∑ c, M a c * mInv M c b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of M) (isUnit_iff_ne_zero.mpr h0)) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- 定理（重）：逆行列の微分 (g⁻¹)′ = −g⁻¹ g′ g⁻¹ -/
theorem hasDerivAt_mInv {M : ℝ → Fin n → Fin n → ℝ} {M' : Fin n → Fin n → ℝ} {s : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t => M t a b) (M' a b) s) (h0 : mDet (M s) ≠ 0) (a b : Fin n) :
    HasDerivAt (fun t => mInv (M t) a b) (-∑ p, ∑ q, mInv (M s) a p * M' p q * mInv (M s) q b) s := by
  have hM1 : HasDerivAt M M' s := hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => hM a b
  have hd : ∀ a b, ∃ x : ℝ, HasDerivAt (fun t => mInv (M t) a b) x s := by
    intro a b
    have h1 := ((contDiffAt_mInv (m := 1) h0 a b).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s hM1
    exact ⟨_, h1⟩
  choose X hX using hd
  have hdet : ∀ᶠ t in 𝓝 s, mDet (M t) ≠ 0 := by
    have hc : ContinuousAt (fun t => mDet (M t)) s :=
      ContinuousAt.comp (g := fun M : Fin n → Fin n → ℝ => mDet M)
        (contDiff_mDet (m := 0)).continuous.continuousAt hM1.continuousAt
    exact hc.eventually_ne h0
  have key : ∀ p, ∑ q, (M' p q * mInv (M s) q b + M s p q * X q b) = 0 := by
    intro p
    have h1 : HasDerivAt (fun t => ∑ q, M t p q * mInv (M t) q b)
        (∑ q, (M' p q * mInv (M s) q b + M s p q * X q b)) s :=
      HasDerivAt.sum fun q _ => (hM p q).mul (hX q b)
    have h2 : (fun t => ∑ q, M t p q * mInv (M t) q b) =ᶠ[𝓝 s] fun _ => if p = b then (1 : ℝ) else 0 := by
      filter_upwards [hdet] with t ht
      exact mul_mInv ht p b
    exact h1.unique ((hasDerivAt_const s _).congr_of_eventuallyEq h2)
  have h3 : ∑ p, mInv (M s) a p * ∑ q, (M' p q * mInv (M s) q b + M s p q * X q b) = 0 :=
    sum_eq_zero fun p _ => by rw [key p, mul_zero]
  have h4 : ∑ p, mInv (M s) a p * ∑ q, M s p q * X q b = X a b := by
    have h5 : ∀ p, mInv (M s) a p * ∑ q, M s p q * X q b = ∑ q, mInv (M s) a p * M s p q * X q b := fun p => by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
    rw [sum_congr rfl fun p _ => h5 p, sum_comm]
    have h6 : ∀ q, ∑ p, mInv (M s) a p * M s p q * X q b = if a = q then X q b else 0 := fun q => by
      rw [← sum_mul, mInv_mul h0, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun q _ => h6 q, sum_ite_eq, if_pos (mem_univ a)]
  have h7 : ∑ p, mInv (M s) a p * ∑ q, (M' p q * mInv (M s) q b + M s p q * X q b)
      = ∑ p, ∑ q, mInv (M s) a p * M' p q * mInv (M s) q b + X a b := by
    rw [← h4, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_add_distrib, mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  rw [h7] at h3
  exact (hX a b).congr_deriv (by linarith)

end inverse

section bridge

variable {n : ℕ}

/-- 補題（中）：Christoffel 記号の微分 -/
theorem hasDerivAt_jG {M : ℝ → Fin n → Fin n → ℝ} {D : ℝ → Fin n → Fin n → Fin n → ℝ}
    {c : Fin n} {H : Fin n → Fin n → Fin n → ℝ} {s : ℝ}
    (hM : ∀ a b, HasDerivAt (fun t => M t a b) (D s c a b) s)
    (hD : ∀ c' a b, HasDerivAt (fun t => D t c' a b) (H c' a b) s) (h0 : mDet (M s) ≠ 0) (a b d : Fin n) :
    HasDerivAt (fun t => jG (mInv (M t)) (D t) a b d)
      (∑ f, (jdI (mInv (M s)) (D s) c a f * chr1 (D s) f b d + mInv (M s) a f * chr1 H f b d)) s := by
  have h1 : ∀ f, HasDerivAt (fun t => chr1 (D t) f b d) (chr1 H f b d) s := fun f =>
    (((hD b f d).add (hD d f b)).sub (hD f b d)).div_const 2
  exact HasDerivAt.sum fun f _ => (hasDerivAt_mInv hM h0 a f).mul (h1 f)

/-- 定理（重）：スカラー曲率は 2 階までの微分の値の代数的な式。D は 0 の近くでの ∂g の値、H は 0 での ∂∂g の値。 -/
theorem scalC_eq {g : V n → Fin n → Fin n → ℝ} {D : V n → Fin n → Fin n → Fin n → ℝ}
    {H : Fin n → Fin n → Fin n → Fin n → ℝ} (hdet : mDet (g 0) ≠ 0)
    (h1 : ∀ᶠ y in 𝓝 (0 : V n), ∀ c a b, HasDerivAt (fun s : ℝ => g (y + s • e c) a b) (D y c a b) 0)
    (h2 : ∀ x c a b, HasDerivAt (fun s : ℝ => D (s • e x) c a b) (H x c a b) 0) :
    scalC g 0 = jScal (mInv (g 0)) (D 0) H := by
  have hG : ∀ᶠ y in 𝓝 (0 : V n), ∀ a b c, Gam g a b c y = jG (mInv (g y)) (D y) a b c := by
    filter_upwards [h1] with y hy a b c
    unfold Gam jG chr1 pd
    refine sum_congr rfl fun d _ => ?_
    rw [(hy b d c).deriv, (hy c d b).deriv, (hy d b c).deriv]
  have hG0 : ∀ a b c, Gam g a b c 0 = jG (mInv (g 0)) (D 0) a b c := hG.self_of_nhds
  have hline : ∀ x : Fin n, Tendsto (fun s : ℝ => (0 : V n) + s • e x) (𝓝 0) (𝓝 0) := by
    intro x
    have hc : Continuous fun s : ℝ => (0 : V n) + s • e x := continuous_const.add (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simpa using this
  have hdG : ∀ x a b d, pd x (Gam g a b d) 0 = jdG (mInv (g 0)) (D 0) H x a b d := by
    intro x a b d
    unfold pd
    have h3 : (fun s : ℝ => Gam g a b d (0 + s • e x))
        =ᶠ[𝓝 0] fun s => jG (mInv (g (s • e x))) (D (s • e x)) a b d := by
      filter_upwards [(hline x).eventually hG] with s hs
      rw [hs a b d, zero_add]
    rw [h3.deriv_eq]
    have hz : (0 : ℝ) • (e x : V n) = 0 := zero_smul _ _
    have hM : ∀ a b, HasDerivAt (fun s : ℝ => g (s • e x) a b) (D ((0 : ℝ) • e x) x a b) 0 := by
      intro a b
      have := h1.self_of_nhds x a b
      simp only [zero_add] at this
      rw [hz]
      exact this
    have h4 := hasDerivAt_jG (M := fun s : ℝ => g (s • e x)) (D := fun s : ℝ => D (s • e x)) (c := x) (H := H x)
      (s := 0) hM (fun c' a b => h2 x c' a b) (by
        show mDet (g ((0 : ℝ) • e x)) ≠ 0
        rw [hz]
        exact hdet) a b d
    rw [h4.deriv]
    simp only [hz]
    rfl
  unfold scalC jScal
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  congr 1
  unfold ricC jRic
  refine sum_congr rfl fun a _ => ?_
  rw [hdG, hdG]
  congr 1
  exact sum_congr rfl fun f _ => by rw [hG0, hG0, hG0, hG0]

/-- 定理（重）：(R − c)√det g は det g > 0 の所で (g, ∂g, ∂∂g) の滑らかな関数 -/
theorem contDiffAt_Fdens {m : WithTop ℕ∞} (c : ℝ) {j : JetE n} (h0 : 0 < mDet j.1) :
    ContDiffAt ℝ m (Fdens (n := n) c) j := by
  have hI : ∀ a b, ContDiffAt ℝ m (fun j : JetE n => mInv j.1 a b) j := fun a b =>
    ContDiffAt.comp (g := fun M : Fin n → Fin n → ℝ => mInv M a b) j (contDiffAt_mInv h0.ne' a b) contDiffAt_fst
  have hD : ∀ x a b, ContDiffAt ℝ m (fun j : JetE n => j.2.1 x a b) j := fun x a b =>
    (contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_fst.comp contDiff_snd) x) a) b).contDiffAt
  have hH : ∀ y x a b, ContDiffAt ℝ m (fun j : JetE n => j.2.2 y x a b) j := fun y x a b =>
    (contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp contDiff_snd) y) x) a) b).contDiffAt
  have hC : ∀ a b d, ContDiffAt ℝ m (fun j : JetE n => chr1 j.2.1 a b d) j := fun a b d =>
    (((hD b a d).add (hD d a b)).sub (hD a b d)).div_const 2
  have hC2 : ∀ x a b d, ContDiffAt ℝ m (fun j : JetE n => chr1 (j.2.2 x) a b d) j := fun x a b d =>
    (((hH x b a d).add (hH x d a b)).sub (hH x a b d)).div_const 2
  have hG : ∀ a b d, ContDiffAt ℝ m (fun j : JetE n => jG (mInv j.1) j.2.1 a b d) j := fun a b d =>
    ContDiffAt.sum fun f _ => (hI a f).mul (hC f b d)
  have hdI : ∀ x a b, ContDiffAt ℝ m (fun j : JetE n => jdI (mInv j.1) j.2.1 x a b) j := by
    intro x a b
    have h1 : ContDiffAt ℝ m (fun j : JetE n => ∑ p, ∑ q, mInv j.1 a p * j.2.1 x p q * mInv j.1 q b) j :=
      ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ((hI a p).mul (hD x p q)).mul (hI q b)
    exact h1.neg
  have hdG : ∀ x a b d, ContDiffAt ℝ m (fun j : JetE n => jdG (mInv j.1) j.2.1 j.2.2 x a b d) j := fun x a b d =>
    ContDiffAt.sum fun f _ => ((hdI x a f).mul (hC f b d)).add ((hI a f).mul (hC2 x f b d))
  have hR : ∀ b d, ContDiffAt ℝ m (fun j : JetE n => jRic (mInv j.1) j.2.1 j.2.2 b d) j := fun b d =>
    ContDiffAt.sum fun a _ => ((hdG a a b d).sub (hdG d a b a)).add
      (ContDiffAt.sum fun f _ => ((hG a a f).mul (hG f b d)).sub ((hG a d f).mul (hG f b a)))
  have hS : ContDiffAt ℝ m (fun j : JetE n => jScal (mInv j.1) j.2.1 j.2.2) j :=
    ContDiffAt.sum fun b _ => ContDiffAt.sum fun d _ => (hI b d).mul (hR b d)
  have hdet : ContDiffAt ℝ m (fun j : JetE n => mDet j.1) j :=
    ContDiffAt.comp (g := fun M : Fin n → Fin n → ℝ => mDet M) j contDiff_mDet.contDiffAt contDiffAt_fst
  exact (hS.sub contDiffAt_const).mul (hdet.sqrt h0.ne')

/-- 補題（軽）：det g > 0 の (g, ∂g, ∂∂g) の集合は開集合 -/
theorem isOpen_posJet : IsOpen {j : JetE n | 0 < mDet j.1} :=
  isOpen_lt continuous_const ((contDiff_mDet (m := 0)).continuous.comp continuous_fst)

end bridge

end CFT.SphereVar
