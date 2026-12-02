/-
Q3:水素原子 ― Fock の立体射影、第15段(Clairaut の定理そのもの)

命題帳 Q3 の残りだった「Clairaut の定理そのもの(C² なら f_uv = f_vu)」を
Lean で形式化する。Mathlib の ContDiffAt.isSymmSndFDerivAt(第2微分の対称性)
と、第14段の fderiv_apply(偏微分の deriv 表示)との接続が核心。

* f : ℝ → ℝ → ℝ を非カリー化 F q = f q.1 q.2 とし、ContDiffAt ℝ 2 F (u, v)
  のもとで partialUV f u v = partialVU f u v を証明する。
* 系として、第14段の橋 coordLapAxisym_bridge の Clairaut 仮定 hcl を
  C² 性に置き換えた無条件版(微分可能性の仮定はそのまま)を得る。
* グローバルな C² 性(ContDiff ℝ 2 F)から橋のすべての仮定を導く段と、
  多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限は引き続き残る。

* 数値・代数照合(2026-11-25):3 例の C² 関数について sympy で
  ∂²f/∂u∂v − ∂²f/∂v∂u = 0 を確認。フロートの桁は証明に使わず、
  Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalLaplacianBridge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace CFT.Q3

open Filter
open scoped Topology

/-! ### fderiv の基底ベクトルへの適用と偏微分 -/

/-- fderiv の (1, 0) への適用は u 方向の偏微分. -/
theorem fderiv_apply_eq_partialU (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) p)
    (hf1 : DifferentiableAt ℝ (fun s => f s p.2) p.1)
    (hf2 : DifferentiableAt ℝ (fun t => f p.1 t) p.2) :
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (1, 0) = partialU f p.1 p.2 := by
  rw [fderiv_apply _ p hF hf1 hf2 1 0]
  simp only [mul_one, mul_zero, add_zero]
  rfl

/-- fderiv の (0, 1) への適用は v 方向の偏微分. -/
theorem fderiv_apply_eq_partialV (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) p)
    (hf1 : DifferentiableAt ℝ (fun s => f s p.2) p.1)
    (hf2 : DifferentiableAt ℝ (fun t => f p.1 t) p.2) :
    fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (0, 1) = partialV f p.1 p.2 := by
  rw [fderiv_apply _ p hF hf1 hf2 0 1]
  simp only [mul_zero, zero_add, mul_one]
  rfl

/-! ### Clairaut の定理 -/

/-- Clairaut の定理:C² なら f_uv = f_vu. -/
theorem clairaut_partialUV_eq_partialVU (f : ℝ → ℝ → ℝ) (u v : ℝ)
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) (u, v)) :
    partialUV f u v = partialVU f u v := by
  set F : ℝ × ℝ → ℝ := fun q => f q.1 q.2 with hFdef
  -- 第2微分の対称性
  have hsym : IsSymmSndFDerivAt ℝ F (u, v) :=
    hF.isSymmSndFDerivAt (by simp)
  have hsym2 := hsym (1, 0) (0, 1)
  -- fderiv ℝ F の (u, v) での微分可能性
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ F) (u, v) := hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) (u, v) := hF1.differentiableAt (by norm_num)
  have hFd' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (u, v)) (u, v) :=
    hFd.hasFDerivAt
  -- G1, G2 の微分可能性
  have hG1 : DifferentiableAt ℝ (fun q => fderiv ℝ F q (1, 0)) (u, v) :=
    hFd.clm_apply (differentiableAt_const (1, 0))
  have hG2 : DifferentiableAt ℝ (fun q => fderiv ℝ F q (0, 1)) (u, v) :=
    hFd.clm_apply (differentiableAt_const (0, 1))
  -- G1, G2 の fderiv
  have hG1f : HasFDerivAt (fun q => fderiv ℝ F q (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (u, v)).flip (1, 0)) (u, v) := by
    have h := hFd'.clm_apply (hasFDerivAt_const (1, 0) (u, v))
    simpa using h
  have hG2f : HasFDerivAt (fun q => fderiv ℝ F q (0, 1))
      ((fderiv ℝ (fderiv ℝ F) (u, v)).flip (0, 1)) (u, v) := by
    have h := hFd'.clm_apply (hasFDerivAt_const (0, 1) (u, v))
    simpa using h
  have hG1fd : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (u, v)
      = (fderiv ℝ (fderiv ℝ F) (u, v)).flip (1, 0) := hG1f.fderiv
  have hG2fd : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (u, v)
      = (fderiv ℝ (fderiv ℝ F) (u, v)).flip (0, 1) := hG2f.fderiv
  -- 近傍での C² 性から、縦・横のスライスでの偏微分の一致
  have hevF : ∀ᶠ q in 𝓝 (u, v), ContDiffAt ℝ 2 F q :=
    hF.eventually (by decide)
  have hev1 : (fun t => fderiv ℝ F (u, t) (1, 0)) =ᶠ[𝓝 v] (fun t => partialU f u t) := by
    have hT : Tendsto (fun t => (u, t)) (𝓝 v) (𝓝 (u, v)) :=
      Filter.Tendsto.prod_mk_nhds tendsto_const_nhds tendsto_id
    have hline : ∀ᶠ t in 𝓝 v, ContDiffAt ℝ 2 F (u, t) := hT.eventually hevF
    filter_upwards [hline] with t ht
    have hFt : DifferentiableAt ℝ F (u, t) := ht.differentiableAt (by norm_num)
    have hf1t : DifferentiableAt ℝ (fun s => f s t) u :=
      DifferentiableAt.comp (f := fun s => (s, t)) (g := F) u hFt
        ((hasDerivAt_id u).prod (hasDerivAt_const u t)).differentiableAt
    have hf2t : DifferentiableAt ℝ (fun s => f u s) t :=
      DifferentiableAt.comp (f := fun s => (u, s)) (g := F) t hFt
        ((hasDerivAt_const t u).prod (hasDerivAt_id t)).differentiableAt
    exact fderiv_apply_eq_partialU f (u, t) hFt hf1t hf2t
  have hev2 : (fun s => fderiv ℝ F (s, v) (0, 1)) =ᶠ[𝓝 u] (fun s => partialV f s v) := by
    have hT : Tendsto (fun s => (s, v)) (𝓝 u) (𝓝 (u, v)) :=
      Filter.Tendsto.prod_mk_nhds tendsto_id tendsto_const_nhds
    have hline : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ 2 F (s, v) := hT.eventually hevF
    filter_upwards [hline] with s hs
    have hFs : DifferentiableAt ℝ F (s, v) := hs.differentiableAt (by norm_num)
    have hf1s : DifferentiableAt ℝ (fun t => f t v) s :=
      DifferentiableAt.comp (f := fun t => (t, v)) (g := F) s hFs
        ((hasDerivAt_id s).prod (hasDerivAt_const s v)).differentiableAt
    have hf2s : DifferentiableAt ℝ (fun t => f s t) v :=
      DifferentiableAt.comp (f := fun t => (s, t)) (g := F) v hFs
        ((hasDerivAt_const v s).prod (hasDerivAt_id v)).differentiableAt
    exact fderiv_apply_eq_partialV f (s, v) hFs hf1s hf2s
  -- fderiv ℝ G1 (u, v) (0, 1) = partialUV
  have hG1val : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (u, v) (0, 1)
      = partialUV f u v := by
    have hG1s1 : DifferentiableAt ℝ (fun s => fderiv ℝ F (s, v) (1, 0)) u :=
      DifferentiableAt.comp (f := fun s => (s, v)) (g := fun q => fderiv ℝ F q (1, 0)) u hG1
        ((hasDerivAt_id u).prod (hasDerivAt_const u v)).differentiableAt
    have hG1s2 : DifferentiableAt ℝ (fun t => fderiv ℝ F (u, t) (1, 0)) v :=
      DifferentiableAt.comp (f := fun t => (u, t)) (g := fun q => fderiv ℝ F q (1, 0)) v hG1
        ((hasDerivAt_const v u).prod (hasDerivAt_id v)).differentiableAt
    rw [fderiv_apply _ (u, v) hG1 hG1s1 hG1s2 0 1]
    simp only [mul_zero, zero_add, mul_one]
    rw [hev1.deriv_eq]
    rfl
  -- fderiv ℝ G2 (u, v) (1, 0) = partialVU
  have hG2val : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (u, v) (1, 0)
      = partialVU f u v := by
    have hG2s1 : DifferentiableAt ℝ (fun s => fderiv ℝ F (s, v) (0, 1)) u :=
      DifferentiableAt.comp (f := fun s => (s, v)) (g := fun q => fderiv ℝ F q (0, 1)) u hG2
        ((hasDerivAt_id u).prod (hasDerivAt_const u v)).differentiableAt
    have hG2s2 : DifferentiableAt ℝ (fun t => fderiv ℝ F (u, t) (0, 1)) v :=
      DifferentiableAt.comp (f := fun t => (u, t)) (g := fun q => fderiv ℝ F q (0, 1)) v hG2
        ((hasDerivAt_const v u).prod (hasDerivAt_id v)).differentiableAt
    rw [fderiv_apply _ (u, v) hG2 hG2s1 hG2s2 1 0]
    simp only [mul_one, mul_zero, add_zero]
    rw [hev2.deriv_eq]
    rfl
  -- 組立て
  have key1 : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (u, v) (1, 0)
      = fderiv ℝ (fderiv ℝ F) (u, v) (1, 0) (0, 1) := by
    rw [hG2fd, ContinuousLinearMap.flip_apply]
  have key2 : fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (u, v) (0, 1)
      = fderiv ℝ (fderiv ℝ F) (u, v) (0, 1) (1, 0) := by
    rw [hG1fd, ContinuousLinearMap.flip_apply]
  rw [← hG1val, ← hG2val, key2, key1]
  exact hsym2.symm

/-! ### 橋の無条件版 -/

/-- Clairaut の条件を C² 性に置き換えた橋:座標表示 = ambient 表示. -/
theorem coordLapAxisym_bridge_of_clairaut (f : ℝ → ℝ → ℝ) (χ θ : ℝ)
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
    (hF2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)
      (Real.cos χ, Real.sin χ * Real.cos θ)) :
    coordLapAxisym (fun χ θ => f (Real.cos χ) (Real.sin χ * Real.cos θ)) χ θ
      = ambLapAxisym f (Real.cos χ) (Real.sin χ * Real.cos θ) :=
  coordLapAxisym_bridge f χ θ hsin hsinθ hF hFu hFv hf1 hf2 hfu1 hfu2 hfv1 hfv2
    (clairaut_partialUV_eq_partialVU f _ _ hF2)

end CFT.Q3
