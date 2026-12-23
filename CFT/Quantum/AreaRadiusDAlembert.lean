/-
  鍵 K1（XV.2）：面積半径の波動方程式の一般解（d'Alembert）。

  帯 D = {(η, χ) | 0 < χ < π} の上の C² 級関数 f(η, χ) について、
    f_ηη = f_χχ  ⇒  f = F(η + χ) + G(η − χ)
  を示す。ヌル方向 (1, 1) の微分 P = f_η + f_χ は、混合偏微分の対称性と波動方程式から
  もう一つのヌル方向 (1, −1) に沿って一定なので u = η + χ だけの関数 p(u) になる。
  F を p/2 の原始関数とすると、f − F(η + χ) は方向 (1, 1) に沿って一定で、η − χ だけの関数 G になる。

  極 χ → 0 で f → 0 であることと、G = −F と取れること（f = F(η + χ) − F(η − χ)）は同値である。
  零でない定数（首 r = ℓ）は F(η + χ) − F(η − χ) の形には書けない。首は極を含まないので、
  一般形 F + G（たとえば F = G = ℓ/2）だけで表される。

  種類：定理。仮定：f は帯の上で C² 級、波動方程式は 2 階の Fréchet 微分の成分で述べる。
-/
import CFT.Spherical.SliceIntervalForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic

namespace CFT.DAlembert

open Real Set Filter Topology

/-- 帯 D = {(η, χ) | 0 < χ < π}（定義） -/
def strip : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < π}

/-- 補題（軽）：帯の点 -/
theorem mem_strip {η χ : ℝ} (h0 : 0 < χ) (h1 : χ < π) : ((η, χ) : ℝ × ℝ) ∈ strip := ⟨h0, h1⟩

/-- 補題（軽）：帯は開集合 -/
theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

/-- ∂_η f（定義） -/
noncomputable def pE (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- ∂_χ f（定義） -/
noncomputable def pC (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- ∂_η∂_η f（定義） -/
noncomputable def pEE (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)

/-- ∂_χ∂_χ f（定義） -/
noncomputable def pCC (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)

/-- ∂_η∂_χ f（定義） -/
noncomputable def pEC (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)

/-- ∂_χ∂_η f（定義） -/
noncomputable def pCE (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)

variable {f : ℝ × ℝ → ℝ}

/-- 補題（軽）：帯の上の C² 級関数は各点で Fréchet 微分可能 -/
theorem hasFDerivAt_of_C2 (hf : ContDiffOn ℝ 2 f strip) {p : ℝ × ℝ} (hp : p ∈ strip) :
    HasFDerivAt f (fderiv ℝ f p) p :=
  ((hf.contDiffAt (isOpen_strip.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt

/-- 補題（軽）：帯の上の C² 級関数の 1 階微分は各点で Fréchet 微分可能 -/
theorem hasFDerivAt_fderiv_of_C2 (hf : ContDiffOn ℝ 2 f strip) {p : ℝ × ℝ} (hp : p ∈ strip) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (hf.contDiffAt (isOpen_strip.mem_nhds hp)).fderiv_right (by norm_num)
  exact (h.differentiableAt le_rfl).hasFDerivAt

/-- 補題（中）：混合偏微分の対称性 ∂_η∂_χ f = ∂_χ∂_η f -/
theorem mixed_symm (hf : ContDiffOn ℝ 2 f strip) {p : ℝ × ℝ} (hp : p ∈ strip) :
    pEC f p = pCE f p := by
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [isOpen_strip.mem_nhds hp] with y hy
    exact hasFDerivAt_of_C2 hf hy
  exact second_derivative_symmetric_of_eventually hev (hasFDerivAt_fderiv_of_C2 hf hp) (1, 0) (0, 1)

/-- 補題（軽）：曲線に沿った f の微分 -/
theorem curve_deriv (hf : ContDiffOn ℝ 2 f strip) (γ : ℝ → ℝ × ℝ) (w : ℝ × ℝ) (t : ℝ)
    (hγ : HasDerivAt γ w t) (hp : γ t ∈ strip) :
    HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) w) t :=
  (hasFDerivAt_of_C2 hf hp).comp_hasDerivAt t hγ

/-- 補題（軽）：曲線に沿った 1 階の方向微分の微分 -/
theorem curve_deriv2 (hf : ContDiffOn ℝ 2 f strip) (γ : ℝ → ℝ × ℝ) (w a : ℝ × ℝ) (t : ℝ)
    (hγ : HasDerivAt γ w t) (hp : γ t ∈ strip) :
    HasDerivAt (fun s => fderiv ℝ f (γ s) a) (fderiv ℝ (fderiv ℝ f) (γ t) w a) t := by
  have h1 : HasDerivAt (fun s => fderiv ℝ f (γ s)) (fderiv ℝ (fderiv ℝ f) (γ t) w) t :=
    (hasFDerivAt_fderiv_of_C2 hf hp).comp_hasDerivAt t hγ
  have h2 := h1.clm_apply (hasDerivAt_const t a)
  refine h2.congr_deriv ?_
  rw [map_zero, add_zero]

/-- 補題（中）：波動方程式のもとで、(1, 1) 方向の微分は (1, −1) 方向に変わらない -/
theorem null_transport (hf : ContDiffOn ℝ 2 f strip) {p : ℝ × ℝ} (hp : p ∈ strip)
    (hw : pEE f p = pCC f p) :
    fderiv ℝ (fderiv ℝ f) p (1 / 2, -1 / 2) (1, 1) = 0 := by
  have hs := mixed_symm hf hp
  have e1 : ((1 / 2, -1 / 2) : ℝ × ℝ) = (1 / 2 : ℝ) • ((1, 0) : ℝ × ℝ) - (1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp <;> norm_num
  have e2 : ((1, 1) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  unfold pEE pCC at hw
  unfold pEC pCE at hs
  rw [e1, e2, map_sub, map_smul, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, map_add, map_add, smul_eq_mul, smul_eq_mul]
  linear_combination (1 / 2 : ℝ) * hw + (1 / 2 : ℝ) * hs

/-- 補題（軽）：v を動かすヌル曲線 ((u + v)/2, (u − v)/2) の微分は (1/2, −1/2) -/
theorem hasDerivAt_null_v (u v : ℝ) :
    HasDerivAt (fun t : ℝ => (((u + t) / 2, (u - t) / 2) : ℝ × ℝ)) (1 / 2, -1 / 2) v :=
  (((hasDerivAt_id' v).const_add u).div_const 2).prod (((hasDerivAt_id' v).const_sub u).div_const 2)

/-- 補題（軽）：u を動かすヌル曲線 ((u + v)/2, (u − v)/2) の微分は (1/2, 1/2) -/
theorem hasDerivAt_null_u (u v : ℝ) :
    HasDerivAt (fun t : ℝ => (((t + v) / 2, (t - v) / 2) : ℝ × ℝ)) (1 / 2, 1 / 2) u :=
  (((hasDerivAt_id' u).add_const v).div_const 2).prod (((hasDerivAt_id' u).sub_const v).div_const 2)

/-- 補題（軽）：χ = π/2 の直線 (t + c, π/2) の微分は (1, 0) -/
theorem hasDerivAt_equator (c t : ℝ) :
    HasDerivAt (fun s : ℝ => ((s + c, π / 2) : ℝ × ℝ)) (1, 0) t :=
  ((hasDerivAt_id' t).add_const c).prod (hasDerivAt_const t (π / 2))

/-- 補題（軽）：赤道の点は帯に入る -/
theorem equator_mem (η : ℝ) : ((η, π / 2) : ℝ × ℝ) ∈ strip :=
  mem_strip (by have := pi_pos; linarith) (by have := pi_pos; linarith)

/-- ヌル方向の微分 P = f_η + f_χ の、赤道 χ = π/2 での値を u = η + χ の関数としたもの（定義） -/
noncomputable def pU (f : ℝ × ℝ → ℝ) (u : ℝ) : ℝ := fderiv ℝ f (u + -(π / 2), π / 2) (1, 1)

/-- 補題（中）：波動方程式のもとで、f_η + f_χ は u = η + χ だけの関数 -/
theorem null_deriv_eq (hf : ContDiffOn ℝ 2 f strip) (hw : ∀ p ∈ strip, pEE f p = pCC f p)
    (u v : ℝ) (hv : v ∈ Ioo (u - 2 * π) u) :
    fderiv ℝ f ((u + v) / 2, (u - v) / 2) (1, 1) = pU f u := by
  have hpi := pi_pos
  have hmem : ∀ t ∈ Ioo (u - 2 * π) u, (((u + t) / 2, (u - t) / 2) : ℝ × ℝ) ∈ strip := fun t ht =>
    mem_strip (by have := ht.2; linarith) (by have := ht.1; linarith)
  have hconst := CFT.SliceInterval.const_on_Ioo (u - 2 * π) u
    (fun t => fderiv ℝ f ((u + t) / 2, (u - t) / 2) (1, 1))
    (fun t ht => (curve_deriv2 hf (fun s : ℝ => (((u + s) / 2, (u - s) / 2) : ℝ × ℝ))
      (1 / 2, -1 / 2) (1, 1) t (hasDerivAt_null_v u t) (hmem t ht)).congr_deriv
        (null_transport hf (hmem t ht) (hw _ (hmem t ht))))
  have h := hconst v hv (u - π) ⟨by linarith, by linarith⟩
  have e : (((u + (u - π)) / 2, (u - (u - π)) / 2) : ℝ × ℝ) = (u + -(π / 2), π / 2) := by
    refine Prod.ext ?_ ?_
    · show (u + (u - π)) / 2 = u + -(π / 2)
      ring1
    · show (u - (u - π)) / 2 = π / 2
      ring1
  have h' : fderiv ℝ f ((u + v) / 2, (u - v) / 2) (1, 1)
      = fderiv ℝ f ((u + (u - π)) / 2, (u - (u - π)) / 2) (1, 1) := h
  rw [h', e]
  rfl

/-- 補題（軽）：pU は連続 -/
theorem continuous_pU (hf : ContDiffOn ℝ 2 f strip) : Continuous (pU f) := by
  rw [continuous_iff_continuousAt]
  intro u
  exact (curve_deriv2 hf (fun s : ℝ => ((s + -(π / 2), π / 2) : ℝ × ℝ)) (1, 0) (1, 1) u
    (hasDerivAt_equator (-(π / 2)) u) (equator_mem _)).continuousAt

/-- XV.2 (a)（定理・重）：d'Alembert の一般解。帯の上の C² 級の解は f = F(η + χ) + G(η − χ)（F, G は連続）。
    仮定：f は帯で C² 級、f_ηη = f_χχ -/
theorem dalembert_general (hf : ContDiffOn ℝ 2 f strip) (hw : ∀ p ∈ strip, pEE f p = pCC f p) :
    ∃ F G : ℝ → ℝ, Continuous F ∧ Continuous G ∧
      ∀ η χ : ℝ, 0 < χ → χ < π → f (η, χ) = F (η + χ) + G (η - χ) := by
  have hpi := pi_pos
  have hF : ∀ u, HasDerivAt (fun t => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..t, pU f x) ((1 / 2 : ℝ) * pU f u) u :=
    fun u => (((continuous_pU hf).integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul (1 / 2 : ℝ)
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℝ, ∀ u, HasDerivAt F ((1 / 2 : ℝ) * pU f u) u := ⟨_, hF⟩
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hFd u).continuousAt
  have hfc : Continuous fun v : ℝ => f (v + π / 2, π / 2) := continuous_iff_continuousAt.mpr fun v =>
    (curve_deriv hf (fun s : ℝ => ((s + π / 2, π / 2) : ℝ × ℝ)) (1, 0) v
      (hasDerivAt_equator (π / 2) v) (equator_mem _)).continuousAt
  refine ⟨F, fun v => f (v + π / 2, π / 2) - F (v + π), hFc,
    hfc.sub (hFc.comp (continuous_id.add continuous_const)), ?_⟩
  intro η χ h0 h1
  -- v = η − χ を止めて u を動かす
  have hmem : ∀ t ∈ Ioo (η - χ) (η - χ + 2 * π), (((t + (η - χ)) / 2, (t - (η - χ)) / 2) : ℝ × ℝ) ∈ strip :=
    fun t ht => mem_strip (by have := ht.1; linarith) (by have := ht.2; linarith)
  have hd : ∀ t ∈ Ioo (η - χ) (η - χ + 2 * π),
      HasDerivAt (fun s => f ((s + (η - χ)) / 2, (s - (η - χ)) / 2) - F s) 0 t := by
    intro t ht
    have a1 := (curve_deriv hf (fun s : ℝ => (((s + (η - χ)) / 2, (s - (η - χ)) / 2) : ℝ × ℝ))
      (1 / 2, 1 / 2) t (hasDerivAt_null_u t (η - χ)) (hmem t ht)).sub (hFd t)
    refine a1.congr_deriv ?_
    have e : ((1 / 2, 1 / 2) : ℝ × ℝ) = (1 / 2 : ℝ) • ((1, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hP := null_deriv_eq hf hw t (η - χ) ⟨by have := ht.2; linarith, ht.1⟩
    show fderiv ℝ f ((t + (η - χ)) / 2, (t - (η - χ)) / 2) (1 / 2, 1 / 2) - 1 / 2 * pU f t = 0
    rw [e, map_smul, hP, smul_eq_mul, sub_self]
  have h := CFT.SliceInterval.const_on_Ioo (η - χ) (η - χ + 2 * π) _ hd (η + χ)
    ⟨by linarith, by linarith⟩ (η - χ + π) ⟨by linarith, by linarith⟩
  have e1 : (((η + χ + (η - χ)) / 2, (η + χ - (η - χ)) / 2) : ℝ × ℝ) = (η, χ) := by
    refine Prod.ext ?_ ?_
    · show (η + χ + (η - χ)) / 2 = η
      ring1
    · show (η + χ - (η - χ)) / 2 = χ
      ring1
  have e2 : (((η - χ + π + (η - χ)) / 2, (η - χ + π - (η - χ)) / 2) : ℝ × ℝ) = (η - χ + π / 2, π / 2) := by
    refine Prod.ext ?_ ?_
    · show (η - χ + π + (η - χ)) / 2 = η - χ + π / 2
      ring1
    · show (η - χ + π - (η - χ)) / 2 = π / 2
      ring1
  have h' : f ((η + χ + (η - χ)) / 2, (η + χ - (η - χ)) / 2) - F (η + χ)
      = f ((η - χ + π + (η - χ)) / 2, (η - χ + π - (η - χ)) / 2) - F (η - χ + π) := h
  rw [e1, e2] at h'
  show f (η, χ) = F (η + χ) + (f (η - χ + π / 2, π / 2) - F (η - χ + π))
  linarith

/-- XV.2 (b)（定理・中）：極の条件と F − F の形の同値。
    χ → 0+ で f → 0 ⇔ 連続な F があって f = F(η + χ) − F(η − χ)。
    仮定：f は帯で C² 級、f_ηη = f_χχ -/
theorem dalembert_pole_iff (hf : ContDiffOn ℝ 2 f strip) (hw : ∀ p ∈ strip, pEE f p = pCC f p) :
    (∀ η : ℝ, Tendsto (fun χ : ℝ => f (η, χ)) (𝓝[>] 0) (𝓝 0)) ↔
      ∃ F : ℝ → ℝ, Continuous F ∧ ∀ η χ : ℝ, 0 < χ → χ < π → f (η, χ) = F (η + χ) - F (η - χ) := by
  have hlim : ∀ (F G : ℝ → ℝ), Continuous F → Continuous G → ∀ η : ℝ,
      Tendsto (fun χ : ℝ => F (η + χ) + G (η - χ)) (𝓝[>] 0) (𝓝 (F η + G η)) := by
    intro F G hF hG η
    have hc : Continuous fun χ : ℝ => F (η + χ) + G (η - χ) :=
      (hF.comp (continuous_const.add continuous_id)).add (hG.comp (continuous_const.sub continuous_id))
    have ht : Tendsto (fun χ : ℝ => F (η + χ) + G (η - χ)) (𝓝 0) (𝓝 (F (η + 0) + G (η - 0))) := hc.tendsto 0
    rw [add_zero, sub_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  constructor
  · intro hpole
    obtain ⟨F, G, hF, hG, hFG⟩ := dalembert_general hf hw
    refine ⟨F, hF, ?_⟩
    have hGF : ∀ η, G η = -F η := by
      intro η
      have h1 : Tendsto (fun χ : ℝ => F (η + χ) + G (η - χ)) (𝓝[>] 0) (𝓝 0) := by
        refine (hpole η).congr' ?_
        filter_upwards [Ioo_mem_nhdsWithin_Ioi' pi_pos] with χ hχ
        exact hFG η χ hχ.1 hχ.2
      have h2 := tendsto_nhds_unique (hlim F G hF hG η) h1
      linarith
    intro η χ h0 h1
    rw [hFG η χ h0 h1, hGF]
    ring1
  · rintro ⟨F, hF, hFF⟩ η
    have h2 : Tendsto (fun χ : ℝ => F (η + χ) + -F (η - χ)) (𝓝[>] 0) (𝓝 (F η + -F η)) :=
      hlim F (fun x => -F x) hF hF.neg η
    rw [show F η + -F η = 0 by ring1] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsWithin_Ioi' pi_pos] with χ hχ
    rw [hFF η χ hχ.1 hχ.2]
    ring1

/-- XV.2 (c)（定理・軽）：定数 ℓ が F(η + χ) − F(η − χ) の形に書けるのは ℓ = 0 のときだけ。
    首 r = ℓ はこの形に入らない。仮定：帯の上で等しい（F の連続性は要らない） -/
theorem const_eq_diff_imp_zero (l : ℝ) (F : ℝ → ℝ)
    (h : ∀ η χ : ℝ, 0 < χ → χ < π → l = F (η + χ) - F (η - χ)) : l = 0 := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have h1 := h 0 1 (by norm_num) (by linarith)
  have h2 := h (1 / 2) (1 / 2) (by norm_num) (by linarith)
  have h3 := h (-(1 / 2)) (1 / 2) (by norm_num) (by linarith)
  rw [show (0 : ℝ) + 1 = 1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num] at h1
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num] at h2
  rw [show (-(1 / 2) : ℝ) + 1 / 2 = 0 by norm_num, show (-(1 / 2) : ℝ) - 1 / 2 = -1 by norm_num] at h3
  linarith

end CFT.DAlembert
