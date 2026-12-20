/-
  運動量に依存するゲージ変換のもとでの曲率の共役性。

  接続を方向ごとの行列値関数 `A : Fin 3 → (Fin 3 → ℝ) → M₂(ℂ)` として与え、
  偏微分は座標直線に沿う微分、曲率は
  `F_ij = ∂ᵢA_j − ∂ⱼA_i + [A_i, A_j]` とする。
  運動量に依存する行列値関数 `g` とその逆元にあたる `e`（各点で
  `e q * g q = g q * e q = 1`）および `g` の偏微分の場 `Dg` に対し、
  ゲージ変換された接続を
  `A'_l q = e q * A_l q * g q + e q * Dg l q`
  （`e = g⁻¹` のとき `A' = g⁻¹Ag + g⁻¹∂g`）と定める。
  `e`、`g`、`A` の座標直線に沿う微分可能性と、混合偏微分
  `∂ᵢ(Dg j) = ∂ⱼ(Dg i)`（点 `q` での値の一致）を仮定すれば、
  変換された接続の曲率は点 `q` で `e q * F_ij(q) * g q` に一致する。

  Berry・Wigner 型の接続 `Aconn a` については、係数 `a` が `s q` で
  微分可能ならこの結論が `curvFun a i j q` の共役として得られる。
  さらに `g` が `C²`、`e` が `C¹` なら、`Dg` として座標直線に沿う
  微分そのものを取り、混合偏微分の対称性は二階微分の対称性から従う。
-/
import CFT.Foundations.BerryWignerSmoothCurvature
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace CFT.BerryWignerGaugeSmooth

open CFT.BerryWignerSmooth

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

noncomputable local instance : NormedSpace ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

/-- 一般の接続（方向ごとの行列値関数）の座標直線に沿う偏微分
    `∂ₗA_m`（点 `q` での値） -/
noncomputable def pdGen (A : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (l m : Fin 3) (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  deriv (fun t : ℝ => A m (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) 0

/-- 一般の接続の曲率 `F_ij = ∂ᵢA_j − ∂ⱼA_i + [A_i, A_j]`（点 `q` での値） -/
noncomputable def curvGen (A : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 3) (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pdGen A i j q - pdGen A j i q + (A i q * A j q - A j q * A i q)

/-- ゲージ変換された接続 `A'_l = e A_l g + e (Dg l)`。
    `e` は `g` の逆元にあたる行列値関数、`Dg l` は `g` の `l` 方向の
    偏微分の場である。 -/
noncomputable def gaugeTransformFun (e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (Dg : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (A : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun l q => e q * A l q * g q + e q * Dg l q

/-- 行列値関数の座標直線に沿う偏微分（点 `q'` での値） -/
noncomputable def pdFunMat (g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (l : Fin 3) (q' : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  deriv (fun t : ℝ => g (q' + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) 0

/-- `Aconn a` の曲率は `curvFun a` に一致する。 -/
theorem curvGen_Aconn (a : ℝ → ℝ) (i j : Fin 3) (q : Fin 3 → ℝ) :
    curvGen (fun l q' => Aconn a l q') i j q = curvFun a i j q :=
  rfl

/-- 行列の積の微分：成分ごとの積の法則から得られる Leibniz 則。
    仮定：`f`、`g` が `0` で微分可能で微分係数が `f'`、`g'` -/
theorem hasDerivAt_matrix_mul {f g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' g' : Matrix (Fin 2) (Fin 2) ℂ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => f t * g t) (f' * g 0 + f 0 * g') 0 := by
  apply hasDerivAt_pi.2
  intro a
  apply hasDerivAt_pi.2
  intro b
  have hsum : HasDerivAt (fun t => ∑ k, f t a k * g t k b)
      (∑ k, (f' a k * g 0 k b + f 0 a k * g' k b)) 0 :=
    HasDerivAt.sum (fun k _ =>
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 hf a) k).mul
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) b)))
  have heq1 : (fun t => (f t * g t) a b) = fun t => ∑ k, f t a k * g t k b :=
    funext fun t => Matrix.mul_apply (M := f t) (N := g t) (i := a) (k := b)
  have heq2 : (f' * g 0 + f 0 * g') a b
      = ∑ k, (f' a k * g 0 k b + f 0 a k * g' k b) := by
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [heq1, heq2]
  exact hsum

/-- ゲージ変換のもとで曲率は共役に変わる。
    仮定：各点で `e q' * g q' = 1` かつ `g q' * e q' = 1`；
    点 `q` で `A`、`e`、`g` が各座標直線に沿って微分可能で
    微分係数がそれぞれ `dA l m`、`De l`、`Dg l q`；
    混合偏微分 `∂ᵢ(Dg j)` と `∂ⱼ(Dg i)` が点 `q` で共通の値 `W` をもつ。 -/
theorem curvGen_gaugeTransformFun
    (A : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (Dg : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (dA : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (De : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin 3 → ℝ) (i j : Fin 3)
    (heg : ∀ q', e q' * g q' = 1) (hge : ∀ q', g q' * e q' = 1)
    (hA : ∀ l m, HasDerivAt
      (fun t : ℝ => A m (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) (dA l m) 0)
    (he : ∀ l, HasDerivAt
      (fun t : ℝ => e (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) (De l) 0)
    (hg : ∀ l, HasDerivAt
      (fun t : ℝ => g (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) (Dg l q) 0)
    (hDg : ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℝ => Dg j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) W 0
        ∧ HasDerivAt (fun t : ℝ => Dg i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) W 0) :
    curvGen (gaugeTransformFun e g Dg A) i j q = e q * curvGen A i j q * g q := by
  obtain ⟨W, hWij, hWji⟩ := hDg
  -- 逆元の微分 `∂ₗe = −e (∂ₗg) e` は `e g = 1` の微分から従う。
  have hDe : ∀ l, De l = -(e q * Dg l q * e q) := by
    intro l
    have hprod := hasDerivAt_matrix_mul (he l) (hg l)
    simp only [zero_smul, add_zero] at hprod
    have hfun : (fun t : ℝ =>
        e (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))
          * g (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ)))
        = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun t => heg _
    have hsum : De l * g q + e q * Dg l q = 0 := by
      have h := hprod.deriv
      rw [hfun] at h
      simpa using h.symm
    calc De l = De l * (g q * e q) := by rw [hge q, mul_one]
      _ = (De l * g q) * e q := by rw [mul_assoc]
      _ = (-(e q * Dg l q)) * e q := by
          rw [eq_neg_of_add_eq_zero_left hsum]
      _ = -(e q * Dg l q * e q) := by rw [neg_mul]
  -- 変換された接続の偏微分（積の法則）。
  have hpdi : pdGen (gaugeTransformFun e g Dg A) i j q
      = ((De i * A j q + e q * dA i j) * g q + e q * A j q * Dg i q)
        + (De i * Dg j q + e q * W) := by
    have h1 : HasDerivAt
        (fun t : ℝ => e (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * A j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * g (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
        ((De i * A j q + e q * dA i j) * g q + e q * A j q * Dg i q) 0 := by
      have h := hasDerivAt_matrix_mul
        (hasDerivAt_matrix_mul (he i) (hA i j)) (hg i)
      simpa only [zero_smul, add_zero] using h
    have h2 : HasDerivAt
        (fun t : ℝ => e (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * Dg j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
        (De i * Dg j q + e q * W) 0 := by
      have h := hasDerivAt_matrix_mul (he i) hWij
      simpa only [zero_smul, add_zero] using h
    have h := h1.add h2
    show deriv (fun t : ℝ =>
        e (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * A j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * g (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
        + e (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
          * Dg j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) 0 = _
    exact h.deriv
  have hpdj : pdGen (gaugeTransformFun e g Dg A) j i q
      = ((De j * A i q + e q * dA j i) * g q + e q * A i q * Dg j q)
        + (De j * Dg i q + e q * W) := by
    have h1 : HasDerivAt
        (fun t : ℝ => e (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * A i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * g (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
        ((De j * A i q + e q * dA j i) * g q + e q * A i q * Dg j q) 0 := by
      have h := hasDerivAt_matrix_mul
        (hasDerivAt_matrix_mul (he j) (hA j i)) (hg j)
      simpa only [zero_smul, add_zero] using h
    have h2 : HasDerivAt
        (fun t : ℝ => e (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * Dg i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)))
        (De j * Dg i q + e q * W) 0 := by
      have h := hasDerivAt_matrix_mul (he j) hWji
      simpa only [zero_smul, add_zero] using h
    have h := h1.add h2
    show deriv (fun t : ℝ =>
        e (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * A i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * g (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
        + e (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
          * Dg i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) 0 = _
    exact h.deriv
  have hpdAij : pdGen A i j q = dA i j := (hA i j).deriv
  have hpdAji : pdGen A j i q = dA j i := (hA j i).deriv
  unfold curvGen
  rw [hpdi, hpdj, hpdAij, hpdAji, hDe i, hDe j]
  simp only [gaugeTransformFun]
  have hEG : e q * g q = 1 := heg q
  have hGE : g q * e q = 1 := hge q
  have hEG' : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, e q * (g q * x) = x :=
    fun x => by rw [← mul_assoc, hEG, one_mul]
  have hGE' : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, g q * (e q * x) = x :=
    fun x => by rw [← mul_assoc, hGE, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
    mul_assoc, hEG, hGE, hEG', hGE', mul_one, one_mul]
  abel

/-- Berry・Wigner 型の接続 `Aconn a` のゲージ変換の曲率は
    `curvFun a i j q` の共役 `e q * curvFun a i j q * g q` に一致する。
    仮定：係数 `a` が `s q` で微分可能；`e`、`g` については
    `curvGen_gaugeTransformFun` と同じ仮定。 -/
theorem curvFun_gaugeTransformFun (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q))
    (e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (Dg : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (De : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3)
    (heg : ∀ q', e q' * g q' = 1) (hge : ∀ q', g q' * e q' = 1)
    (he : ∀ l, HasDerivAt
      (fun t : ℝ => e (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) (De l) 0)
    (hg : ∀ l, HasDerivAt
      (fun t : ℝ => g (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))) (Dg l q) 0)
    (hDg : ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℝ => Dg j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) W 0
        ∧ HasDerivAt (fun t : ℝ => Dg i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) W 0) :
    curvGen (gaugeTransformFun e g Dg (fun l q' => Aconn a l q')) i j q
      = e q * curvFun a i j q * g q := by
  have hA : ∀ l m, HasDerivAt
      (fun t : ℝ => Aconn a m (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ)))
      (pdFun a l m q) 0 := by
    intro l m
    rw [pdFun_eq_dA a a' q ha l m]
    exact hasDerivAt_Aconn_line a a' q ha l m
  rw [← curvGen_Aconn a i j q]
  exact curvGen_gaugeTransformFun (fun l q' => Aconn a l q') e g Dg
    (fun l m => pdFun a l m q) De q i j heg hge hA he hg hDg

/-- 微分可能な行列値関数の座標直線に沿う微分は Fréchet 微分の
    座標方向への適用に一致する。 -/
theorem hasDerivAt_line {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (F : (Fin 3 → ℝ) → M) (q : Fin 3 → ℝ) (hF : DifferentiableAt ℝ F q)
    (l : Fin 3) :
    HasDerivAt (fun t : ℝ => F (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ)))
      (fderiv ℝ F q (Pi.single l (1 : ℝ) : Fin 3 → ℝ)) 0 := by
  have hline : HasDerivAt
      (fun t : ℝ => q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))
      (Pi.single l (1 : ℝ) : Fin 3 → ℝ) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single l (1 : ℝ) : Fin 3 → ℝ)).const_add q
    simpa using h
  have h := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt hline (by simp)
  simpa only [Function.comp_apply] using h

/-- 微分可能な `g` について、座標直線に沿う偏微分は Fréchet 微分の
    座標方向への適用に一致する。 -/
theorem pdFunMat_eq_fderiv (g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : Differentiable ℝ g) (l : Fin 3) (q' : Fin 3 → ℝ) :
    pdFunMat g l q' = fderiv ℝ g q' (Pi.single l (1 : ℝ) : Fin 3 → ℝ) :=
  (hasDerivAt_line g q' (hg q') l).deriv

/-- `C²` の `g` について混合偏微分は対称である：
    `∂ᵢ(∂ⱼg)` と `∂ⱼ(∂ᵢg)` は点 `q` で共通の値をもつ。 -/
theorem pdFunMat_mixed (g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ContDiff ℝ 2 g) (q : Fin 3 → ℝ) (i j : Fin 3) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℝ => pdFunMat g j (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))) W 0
        ∧ HasDerivAt (fun t : ℝ => pdFunMat g i (q + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) W 0 := by
  have hgdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hderiv : ∀ l m : Fin 3, HasDerivAt
      (fun t : ℝ => pdFunMat g m (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ)))
      (fderiv ℝ (fderiv ℝ g) q (Pi.single l (1 : ℝ) : Fin 3 → ℝ)
        (Pi.single m (1 : ℝ) : Fin 3 → ℝ)) 0 := by
    intro l m
    have hfun : (fun t : ℝ => pdFunMat g m (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ)))
        = fun t : ℝ => fderiv ℝ g (q + t • (Pi.single l (1 : ℝ) : Fin 3 → ℝ))
            (Pi.single m (1 : ℝ) : Fin 3 → ℝ) :=
      funext fun t => pdFunMat_eq_fderiv g hgdiff m _
    rw [hfun]
    have h1 := hasDerivAt_line (fderiv ℝ g) q (hfdiff q) l
    have h2 := h1.clm_apply
      (hasDerivAt_const (0 : ℝ) (Pi.single m (1 : ℝ) : Fin 3 → ℝ))
    simpa using h2
  refine ⟨fderiv ℝ (fderiv ℝ g) q (Pi.single i (1 : ℝ) : Fin 3 → ℝ)
    (Pi.single j (1 : ℝ) : Fin 3 → ℝ), hderiv i j, ?_⟩
  have hsymm := second_derivative_symmetric
    (fun y => (hgdiff y).hasFDerivAt) (hfdiff q).hasFDerivAt
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
  rw [hsymm]
  exact hderiv j i

/-- 滑らかなゲージ変換のもとで `curvFun` は共役に変わる。
    仮定：係数 `a` が `s q` で微分可能；`g` は `C²`、`e` は `C¹`；
    各点で `e q' * g q' = 1` かつ `g q' * e q' = 1`。
    変換は `A'_l = e A_l g + e (∂ₗg)`（偏微分は座標直線に沿う微分）。 -/
theorem curvFun_gaugeTransformFun_smooth (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q))
    (e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ContDiff ℝ 2 g) (he : ContDiff ℝ 1 e)
    (heg : ∀ q', e q' * g q' = 1) (hge : ∀ q', g q' * e q' = 1)
    (i j : Fin 3) :
    curvGen (gaugeTransformFun e g (pdFunMat g) (fun l q' => Aconn a l q')) i j q
      = e q * curvFun a i j q * g q := by
  have hgdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hediff : Differentiable ℝ e := he.differentiable (by norm_num)
  exact curvFun_gaugeTransformFun a a' q ha e g (pdFunMat g)
    (fun l => fderiv ℝ e q (Pi.single l (1 : ℝ) : Fin 3 → ℝ)) i j heg hge
    (fun l => hasDerivAt_line e q (hediff q) l)
    (fun l => by
      rw [pdFunMat_eq_fderiv g hgdiff l q]
      exact hasDerivAt_line g q (hgdiff q) l)
    (pdFunMat_mixed g hg q i j)

/-- `e q' = (g q')⁻¹` の形のゲージ変換 `A' = g⁻¹Ag + g⁻¹∂g` のもとで、
    曲率は `(g q)⁻¹ * curvFun a i j q * g q` に変わる。
    仮定：係数 `a` が `s q` で微分可能；`g` は `C²`；
    `q' ↦ (g q')⁻¹` は `C¹`；各点で `(g q')⁻¹ * g q' = 1` かつ
    `g q' * (g q')⁻¹ = 1`。 -/
theorem curvFun_gaugeTransformFun_inv (a : ℝ → ℝ) (a' : ℝ) (q : Fin 3 → ℝ)
    (ha : HasDerivAt a a' (s q))
    (g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ContDiff ℝ 2 g)
    (he : ContDiff ℝ 1 (fun q' => (g q')⁻¹))
    (hinv : ∀ q', (g q')⁻¹ * g q' = 1 ∧ g q' * (g q')⁻¹ = 1)
    (i j : Fin 3) :
    curvGen (gaugeTransformFun (fun q' => (g q')⁻¹) g (pdFunMat g)
        (fun l q' => Aconn a l q')) i j q
      = (g q)⁻¹ * curvFun a i j q * g q :=
  curvFun_gaugeTransformFun_smooth a a' q ha (fun q' => (g q')⁻¹) g hg he
    (fun q' => (hinv q').1) (fun q' => (hinv q').2) i j

end CFT.BerryWignerGaugeSmooth
