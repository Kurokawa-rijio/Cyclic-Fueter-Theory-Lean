/-
Q3:水素原子 ― Fock の立体射影、第14段(超球座標での Δ_{S³} の軸対称表示と
ambient 表示の同一視、一般の滑らかな f に対する橋)

命題帳 Q3 の残りだった「一般の滑らかな f に対する橋」を Lean で形式化する。
g(χ, θ) = f(cos χ, sin χ cos θ) (f : ℝ → ℝ → ℝ は C² 級) に対し、
  coordLapAxisym g = ambLap f + sin χ cos χ cos θ · (f_uv − f_vu)
ただし ambLap f u v =
  (1−u²)f_uu − 2uv f_uv + (1−v²)f_vv − 3u f_u − 3v f_v
は ambient 表示の (ξ₀, ξ₃) への制限。差の項は混合偏微分の順序によるもの
で、第9段の sympy による照合と一致する。系として、Clairaut の条件
f_uv = f_vu のもとで両表示は一致する。

* 滑らかさの仮定は「C² 級」として、f・f_u・f_v の非カリー化版の
  DifferentiableAt と、各偏微分のスライスの DifferentiableAt で与える。
* Clairaut の定理そのもの(C² なら f_uv = f_vu)は本段では仮定として置き、
  証明は残る(Mathlib には ContDiffAt.isSymmSndFDerivAt があるが、
  偏微分の deriv 表示との接続が要るため次回以降に回す)。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限も引き続き残る。

* 数値・代数照合(2026-11-25):差の公式は乱数 5 組で誤差 ~1e-15 で確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalLaplacianAxisym
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace CFT.Q3

/-! ### 偏微分と ambient 表示 -/

/-- u 方向の偏微分. -/
noncomputable def partialU (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun s => f s v) u

/-- v 方向の偏微分. -/
noncomputable def partialV (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun t => f u t) v

/-- 2 階偏微分 f_uu. -/
noncomputable def partialUU (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun s => partialU f s v) u

/-- 2 階偏微分 f_uv. -/
noncomputable def partialUV (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun t => partialU f u t) v

/-- 2 階偏微分 f_vu. -/
noncomputable def partialVU (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun s => partialV f s v) u

/-- 2 階偏微分 f_vv. -/
noncomputable def partialVV (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun t => partialV f u t) v

/-- ambient 表示の (ξ₀, ξ₃) への制限:
    (1−u²)f_uu − 2uv f_uv + (1−v²)f_vv − 3u f_u − 3v f_v. -/
noncomputable def ambLapAxisym (f : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (1 - u ^ 2) * partialUU f u v - 2 * u * v * partialUV f u v
    + (1 - v ^ 2) * partialVV f u v - 3 * u * partialU f u v - 3 * v * partialV f u v

/-! ### 2 変数関数の fderiv と偏微分 -/

/-- fderiv を基底ベクトルでの偏微分で表す. -/
theorem fderiv_apply (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hG : DifferentiableAt ℝ G p)
    (hGu : DifferentiableAt ℝ (fun s => G (s, p.2)) p.1)
    (hGv : DifferentiableAt ℝ (fun t => G (p.1, t)) p.2)
    (a b : ℝ) :
    fderiv ℝ G p (a, b)
      = deriv (fun s => G (s, p.2)) p.1 * a
        + deriv (fun t => G (p.1, t)) p.2 * b := by
  have hsplit : (a, b) = a • (1, 0) + b • (0, 1) := by
    ext <;> simp
  have h1 : fderiv ℝ G p (1, 0) = deriv (fun s => G (s, p.2)) p.1 := by
    have hα : HasDerivAt (fun (t : ℝ) => p + t • ((1, 0) : ℝ × ℝ)) (1, 0) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : ℝ × ℝ)).const_add p
      simpa using h
    have hcomp : HasDerivAt (fun t => G (p.1 + t, p.2)) (fderiv ℝ G p (1, 0)) 0 := by
      have hc : HasDerivAt (G ∘ fun (t : ℝ) => p + t • ((1, 0) : ℝ × ℝ))
          (fderiv ℝ G p (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hα (by simp)
      simp only [Function.comp_apply] at hc
      have heq : ∀ t : ℝ, p + t • ((1, 0) : ℝ × ℝ) = (p.1 + t, p.2) := by
        intro t
        ext <;> simp
      simpa only [heq] using hc
    have hslice : HasDerivAt (fun t => G (p.1 + t, p.2))
        (deriv (fun s => G (s, p.2)) p.1) 0 := by
      have hc := HasDerivAt.comp_of_eq 0 hGu.hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add p.1) (by simp)
      simpa using hc
    exact hcomp.unique hslice
  have h2 : fderiv ℝ G p (0, 1) = deriv (fun t => G (p.1, t)) p.2 := by
    have hα : HasDerivAt (fun (t : ℝ) => p + t • ((0, 1) : ℝ × ℝ)) (0, 1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : ℝ × ℝ)).const_add p
      simpa using h
    have hcomp : HasDerivAt (fun t => G (p.1, p.2 + t)) (fderiv ℝ G p (0, 1)) 0 := by
      have hc : HasDerivAt (G ∘ fun (t : ℝ) => p + t • ((0, 1) : ℝ × ℝ))
          (fderiv ℝ G p (0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq 0 hG.hasFDerivAt hα (by simp)
      simp only [Function.comp_apply] at hc
      have heq : ∀ t : ℝ, p + t • ((0, 1) : ℝ × ℝ) = (p.1, p.2 + t) := by
        intro t
        ext <;> simp
      simpa only [heq] using hc
    have hslice : HasDerivAt (fun t => G (p.1, p.2 + t))
        (deriv (fun t => G (p.1, t)) p.2) 0 := by
      have hc := HasDerivAt.comp_of_eq 0 hGv.hasDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add p.2) (by simp)
      simpa using hc
    exact hcomp.unique hslice
  rw [hsplit, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

/-- χ 方向の連鎖律:経路 t ↦ (cos t, sin t cos θ) に沿う微分. -/
theorem deriv_comp_chi (G : ℝ × ℝ → ℝ) (θ : ℝ)
    (hG : ∀ p : ℝ × ℝ, DifferentiableAt ℝ G p)
    (hGu : ∀ u v, DifferentiableAt ℝ (fun s => G (s, v)) u)
    (hGv : ∀ u v, DifferentiableAt ℝ (fun t => G (u, t)) v)
    (χ : ℝ) :
    deriv (fun t => G (Real.cos t, Real.sin t * Real.cos θ)) χ
      = deriv (fun s => G (s, Real.sin χ * Real.cos θ)) (Real.cos χ) * (-Real.sin χ)
        + deriv (fun t => G (Real.cos χ, t)) (Real.sin χ * Real.cos θ)
          * (Real.cos χ * Real.cos θ) := by
  have hγ : HasDerivAt (fun t => (Real.cos t, Real.sin t * Real.cos θ))
      (-Real.sin χ, Real.cos χ * Real.cos θ) χ :=
    HasDerivAt.prod (Real.hasDerivAt_cos χ)
      ((Real.hasDerivAt_sin χ).mul_const (Real.cos θ))
  have hcomp : HasDerivAt (G ∘ fun t => (Real.cos t, Real.sin t * Real.cos θ))
      (fderiv ℝ G (Real.cos χ, Real.sin χ * Real.cos θ)
        (-Real.sin χ, Real.cos χ * Real.cos θ)) χ :=
    HasFDerivAt.comp_hasDerivAt χ (hG _).hasFDerivAt hγ
  have happ : fderiv ℝ G (Real.cos χ, Real.sin χ * Real.cos θ)
        (-Real.sin χ, Real.cos χ * Real.cos θ)
      = deriv (fun s => G (s, Real.sin χ * Real.cos θ)) (Real.cos χ) * (-Real.sin χ)
        + deriv (fun t => G (Real.cos χ, t)) (Real.sin χ * Real.cos θ)
          * (Real.cos χ * Real.cos θ) :=
    fderiv_apply G _ (hG _) (hGu _ _) (hGv _ _)
      (-Real.sin χ) (Real.cos χ * Real.cos θ)
  rw [happ] at hcomp
  exact hcomp.deriv

/-- θ 方向の連鎖律:経路 t ↦ (cos χ, sin χ cos t) に沿う微分. -/
theorem deriv_comp_theta (G : ℝ × ℝ → ℝ) (χ : ℝ)
    (hG : ∀ p : ℝ × ℝ, DifferentiableAt ℝ G p)
    (hGu : ∀ u v, DifferentiableAt ℝ (fun s => G (s, v)) u)
    (hGv : ∀ u v, DifferentiableAt ℝ (fun t => G (u, t)) v)
    (θ : ℝ) :
    deriv (fun t => G (Real.cos χ, Real.sin χ * Real.cos t)) θ
      = deriv (fun t => G (Real.cos χ, t)) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) := by
  have hγ : HasDerivAt (fun t => (Real.cos χ, Real.sin χ * Real.cos t))
      (0, -(Real.sin χ * Real.sin θ)) θ := by
    have h1 : HasDerivAt (fun _ : ℝ => Real.cos χ) 0 θ := hasDerivAt_const θ _
    have h2 : HasDerivAt (fun t => Real.sin χ * Real.cos t)
        (-(Real.sin χ * Real.sin θ)) θ := by
      have h := (Real.hasDerivAt_cos θ).const_mul (Real.sin χ)
      simpa using h
    exact HasDerivAt.prod h1 h2
  have hcomp : HasDerivAt (G ∘ fun t => (Real.cos χ, Real.sin χ * Real.cos t))
      (fderiv ℝ G (Real.cos χ, Real.sin χ * Real.cos θ)
        (0, -(Real.sin χ * Real.sin θ))) θ :=
    HasFDerivAt.comp_hasDerivAt θ (hG _).hasFDerivAt hγ
  have happ : fderiv ℝ G (Real.cos χ, Real.sin χ * Real.cos θ)
        (0, -(Real.sin χ * Real.sin θ))
      = deriv (fun s => G (s, Real.sin χ * Real.cos θ)) (Real.cos χ) * (0 : ℝ)
        + deriv (fun t => G (Real.cos χ, t)) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) :=
    fderiv_apply G _ (hG _) (hGu _ _) (hGv _ _)
      (0 : ℝ) (-(Real.sin χ * Real.sin θ))
  rw [happ] at hcomp
  simpa using hcomp.deriv

/-! ### 差の公式と橋 -/

/-- 一般の滑らかな f に対する差の公式:
    座標表示 = ambient 表示 + sin χ cos χ cos θ · (f_uv − f_vu). -/
theorem coordLapAxisym_comp (f : ℝ → ℝ → ℝ) (χ θ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hF : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) p)
    (hFu : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => partialU f q.1 q.2) p)
    (hFv : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => partialV f q.1 q.2) p)
    (hf1 : ∀ u v, DifferentiableAt ℝ (fun s => f s v) u)
    (hf2 : ∀ u v, DifferentiableAt ℝ (fun t => f u t) v)
    (hfu1 : ∀ u v, DifferentiableAt ℝ (fun s => partialU f s v) u)
    (hfu2 : ∀ u v, DifferentiableAt ℝ (fun t => partialU f u t) v)
    (hfv1 : ∀ u v, DifferentiableAt ℝ (fun s => partialV f s v) u)
    (hfv2 : ∀ u v, DifferentiableAt ℝ (fun t => partialV f u t) v) :
    coordLapAxisym (fun χ θ => f (Real.cos χ) (Real.sin χ * Real.cos θ)) χ θ
      = ambLapAxisym f (Real.cos χ) (Real.sin χ * Real.cos θ)
        + Real.sin χ * Real.cos χ * Real.cos θ
          * (partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
             - partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ)) := by
  have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  -- χ 方向の 1 階微分
  have hd1χ : deriv (fun χ' => f (Real.cos χ') (Real.sin χ' * Real.cos θ)) χ
      = partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
        + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ * Real.cos θ) :=
    deriv_comp_chi (fun q : ℝ × ℝ => f q.1 q.2) θ hF hf1 hf2 χ
  -- χ 方向の 2 階微分のための funext
  have hfunχ : deriv (fun χ' => f (Real.cos χ') (Real.sin χ' * Real.cos θ))
      = fun χ' => partialU f (Real.cos χ') (Real.sin χ' * Real.cos θ) * (-Real.sin χ')
        + partialV f (Real.cos χ') (Real.sin χ' * Real.cos θ)
          * (Real.cos χ' * Real.cos θ) := by
    funext t
    exact deriv_comp_chi (fun q : ℝ × ℝ => f q.1 q.2) θ hF hf1 hf2 t
  -- 偏微分の χ 方向の微分
  have hdUχ : deriv (fun χ' => partialU f (Real.cos χ') (Real.sin χ' * Real.cos θ)) χ
      = partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
        + partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ * Real.cos θ) :=
    deriv_comp_chi (fun q : ℝ × ℝ => partialU f q.1 q.2) θ hFu hfu1 hfu2 χ
  have hdVχ : deriv (fun χ' => partialV f (Real.cos χ') (Real.sin χ' * Real.cos θ)) χ
      = partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
        + partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ * Real.cos θ) :=
    deriv_comp_chi (fun q : ℝ × ℝ => partialV f q.1 q.2) θ hFv hfv1 hfv2 χ
  -- 微分可能性の側条件(χ 方向)
  have hγdiff : DifferentiableAt ℝ (fun t => (Real.cos t, Real.sin t * Real.cos θ)) χ :=
    HasDerivAt.differentiableAt (HasDerivAt.prod (Real.hasDerivAt_cos χ)
      ((Real.hasDerivAt_sin χ).mul_const (Real.cos θ)))
  have hdUdiff : DifferentiableAt ℝ
      (fun χ' => partialU f (Real.cos χ') (Real.sin χ' * Real.cos θ)) χ :=
    (hFu _).comp χ hγdiff
  have hdVdiff : DifferentiableAt ℝ
      (fun χ' => partialV f (Real.cos χ') (Real.sin χ' * Real.cos θ)) χ :=
    (hFv _).comp χ hγdiff
  have hdSinNeg : DifferentiableAt ℝ (fun χ' => -Real.sin χ') χ :=
    ((Real.hasDerivAt_sin χ).neg).differentiableAt
  have hdCosMul : DifferentiableAt ℝ (fun χ' => Real.cos χ' * Real.cos θ) χ :=
    ((Real.hasDerivAt_cos χ).mul_const (Real.cos θ)).differentiableAt
  have hdUprod : DifferentiableAt ℝ
      (fun χ' => partialU f (Real.cos χ') (Real.sin χ' * Real.cos θ)
        * (-Real.sin χ')) χ :=
    hdUdiff.mul hdSinNeg
  have hdVprod : DifferentiableAt ℝ
      (fun χ' => partialV f (Real.cos χ') (Real.sin χ' * Real.cos θ)
        * (Real.cos χ' * Real.cos θ)) χ :=
    hdVdiff.mul hdCosMul
  have hdsin : deriv (fun χ' => -Real.sin χ') χ = -Real.cos χ :=
    ((Real.hasDerivAt_sin χ).neg).deriv
  have hdcos : deriv (fun χ' => Real.cos χ' * Real.cos θ) χ
      = -Real.sin χ * Real.cos θ :=
    ((Real.hasDerivAt_cos χ).mul_const (Real.cos θ)).deriv
  -- χ 方向の 2 階微分
  have hd2χ : deriv (deriv (fun χ' => f (Real.cos χ') (Real.sin χ' * Real.cos θ))) χ
      = (partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
          + partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ * Real.cos θ)) * (-Real.sin χ)
        + partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.cos χ)
        + (partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
          + partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ * Real.cos θ)) * (Real.cos χ * Real.cos θ)
        + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.cos θ)) := by
    rw [hfunχ, deriv_add hdUprod hdVprod, deriv_mul hdUdiff hdSinNeg,
      deriv_mul hdVdiff hdCosMul, hdUχ, hdVχ, hdsin, hdcos]
    ring
  -- θ 方向の 1 階微分
  have hd1θ : deriv (fun θ' => f (Real.cos χ) (Real.sin χ * Real.cos θ')) θ
      = partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) :=
    deriv_comp_theta (fun q : ℝ × ℝ => f q.1 q.2) χ hF hf1 hf2 θ
  have hfunθ : deriv (fun θ' => f (Real.cos χ) (Real.sin χ * Real.cos θ'))
      = fun θ' => partialV f (Real.cos χ) (Real.sin χ * Real.cos θ')
          * (-(Real.sin χ * Real.sin θ')) := by
    funext t
    exact deriv_comp_theta (fun q : ℝ × ℝ => f q.1 q.2) χ hF hf1 hf2 t
  have hdVθ : deriv (fun θ' => partialV f (Real.cos χ) (Real.sin χ * Real.cos θ')) θ
      = partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) :=
    deriv_comp_theta (fun q : ℝ × ℝ => partialV f q.1 q.2) χ hFv hfv1 hfv2 θ
  -- 微分可能性の側条件(θ 方向)
  have hγθdiff : DifferentiableAt ℝ (fun t => (Real.cos χ, Real.sin χ * Real.cos t)) θ := by
    have h1 : HasDerivAt (fun _ : ℝ => Real.cos χ) 0 θ := hasDerivAt_const θ _
    have h2 : HasDerivAt (fun t => Real.sin χ * Real.cos t)
        (-(Real.sin χ * Real.sin θ)) θ := by
      have h := (Real.hasDerivAt_cos θ).const_mul (Real.sin χ)
      simpa using h
    exact HasDerivAt.differentiableAt (HasDerivAt.prod h1 h2)
  have hdVθdiff : DifferentiableAt ℝ
      (fun θ' => partialV f (Real.cos χ) (Real.sin χ * Real.cos θ')) θ :=
    (hFv _).comp θ hγθdiff
  have hdSinθ : DifferentiableAt ℝ (fun θ' => -(Real.sin χ * Real.sin θ')) θ :=
    (((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).neg).differentiableAt
  have hdVθprod : DifferentiableAt ℝ
      (fun θ' => partialV f (Real.cos χ) (Real.sin χ * Real.cos θ')
        * (-(Real.sin χ * Real.sin θ'))) θ :=
    hdVθdiff.mul hdSinθ
  have hdsinθ : deriv (fun θ' => -(Real.sin χ * Real.sin θ')) θ
      = -(Real.sin χ * Real.cos θ) := by
    have h := (((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).neg).deriv
    exact h
  -- θ 方向の 2 階微分
  have hd2θ : deriv (deriv (fun θ' => f (Real.cos χ) (Real.sin χ * Real.cos θ'))) θ
      = partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) * (-(Real.sin χ * Real.sin θ))
        + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.cos θ)) := by
    rw [hfunθ, deriv_mul hdVθdiff hdSinθ, hdVθ, hdsinθ]
  -- θ 部の内側
  have hinner : partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.sin θ)) * (-(Real.sin χ * Real.sin θ))
        + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.cos θ))
        + (Real.cos θ / Real.sin θ)
          * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (-(Real.sin χ * Real.sin θ)))
      = partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ ^ 2 * Real.sin θ ^ 2)
        - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ * Real.cos θ)) := by
    have hat : (Real.cos θ / Real.sin θ)
          * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (-(Real.sin χ * Real.sin θ)))
        = -(partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ * Real.cos θ)) := by
      field_simp
      ring
    rw [hat]
    ring
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ ^ 2 * Real.sin θ ^ 2)
          - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.sin χ * Real.cos θ)))
      = partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.sin θ ^ 2
        - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ)
          / Real.sin χ := by
    field_simp
    ring
  have hχpiece : (partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
          + partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ * Real.cos θ)) * (-Real.sin χ)
        + partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.cos χ)
        + (partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
          + partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ * Real.cos θ)) * (Real.cos χ * Real.cos θ)
        + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (-(Real.sin χ * Real.cos θ))
        + 2 * (Real.cos χ / Real.sin χ)
          * (partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
            + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
              * (Real.cos χ * Real.cos θ))
      = partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.sin χ ^ 2
        - (partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          + partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ))
          * (Real.sin χ * Real.cos χ * Real.cos θ)
        + partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ ^ 2 * Real.cos θ ^ 2)
        - 3 * (partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos χ)
        - partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ * Real.cos θ)
        + 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ ^ 2 * Real.cos θ)) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * (partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * (-Real.sin χ)
            + partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
              * (Real.cos χ * Real.cos θ))
        = -2 * (partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos χ)
          + 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ ^ 2 * Real.cos θ)) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
    ring
  have hcomb : (partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.sin χ ^ 2
        - (partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          + partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ))
          * (Real.sin χ * Real.cos χ * Real.cos θ)
        + partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ ^ 2 * Real.cos θ ^ 2)
        - 3 * (partialU f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos χ)
        - partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ * Real.cos θ)
        + 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.cos χ ^ 2 * Real.cos θ)) / Real.sin χ)
      + (partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.sin θ ^ 2
        - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ)
          / Real.sin χ)
      = ambLapAxisym f (Real.cos χ) (Real.sin χ * Real.cos θ)
        + Real.sin χ * Real.cos χ * Real.cos θ
          * (partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
             - partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ)) := by
    unfold ambLapAxisym
    have hV : 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
            * (Real.cos χ ^ 2 * Real.cos θ)) / Real.sin χ
          - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ)
            / Real.sin χ
        = -2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
          * (Real.sin χ * Real.cos θ)) := by
      have h1 : 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ)
              * (Real.cos χ ^ 2 * Real.cos θ)) / Real.sin χ
            - 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ)
              / Real.sin χ
          = 2 * (partialV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ)
            * (Real.cos χ ^ 2 - 1) / Real.sin χ := by
        field_simp
        ring
      rw [h1]
      have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
        have h := Real.sin_sq_add_cos_sq χ
        linarith
      rw [hcs]
      field_simp
      ring
    linear_combination hV
      + (partialUU f (Real.cos χ) (Real.sin χ * Real.cos θ)) * hχ
      + (partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ) * Real.cos θ ^ 2) * hχ
      + (partialVV f (Real.cos χ) (Real.sin χ * Real.cos θ)) * hθ
  unfold coordLapAxisym
  rw [hd2χ, hd1χ, hd2θ, hd1θ, hinner, hθpiece, hχpiece]
  exact hcomb

/-- Clairaut の条件のもとでの橋:座標表示 = ambient 表示. -/
theorem coordLapAxisym_bridge (f : ℝ → ℝ → ℝ) (χ θ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hF : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) p)
    (hFu : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => partialU f q.1 q.2) p)
    (hFv : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun q : ℝ × ℝ => partialV f q.1 q.2) p)
    (hf1 : ∀ u v, DifferentiableAt ℝ (fun s => f s v) u)
    (hf2 : ∀ u v, DifferentiableAt ℝ (fun t => f u t) v)
    (hfu1 : ∀ u v, DifferentiableAt ℝ (fun s => partialU f s v) u)
    (hfu2 : ∀ u v, DifferentiableAt ℝ (fun t => partialU f u t) v)
    (hfv1 : ∀ u v, DifferentiableAt ℝ (fun s => partialV f s v) u)
    (hfv2 : ∀ u v, DifferentiableAt ℝ (fun t => partialV f u t) v)
    (hcl : partialUV f (Real.cos χ) (Real.sin χ * Real.cos θ)
      = partialVU f (Real.cos χ) (Real.sin χ * Real.cos θ)) :
    coordLapAxisym (fun χ θ => f (Real.cos χ) (Real.sin χ * Real.cos θ)) χ θ
      = ambLapAxisym f (Real.cos χ) (Real.sin χ * Real.cos θ) := by
  rw [coordLapAxisym_comp f χ θ hsin hsinθ hF hFu hFv hf1 hf2 hfu1 hfu2 hfv1 hfv2, hcl]
  simp

end CFT.Q3
