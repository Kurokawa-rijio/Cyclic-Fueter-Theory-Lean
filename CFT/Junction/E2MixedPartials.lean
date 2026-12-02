import CFT.Junction.E2RayNeck
import CFT.Junction.E2RayUniqueness

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第4段 (E2-2c-4) (2026-11-23 夜間): 混合偏微分の交換 (C² 性) の導出。

  E2-2c-2 (v = 0 の光線) では横断微分 Rv の C¹ 性 (hRv) を、E2-2c-3 (u = 0 の光線)
  では混合偏微分の交換 (hComm) を仮定として明示した。どちらも「解の正則性」に
  属する仮定で、この段ではその抽象の部分を導出する: 関数 F : ℝ → ℝ → ℝ が
  点 (u, v) で C² (ContDiffAt ℝ 2) ならば、切片の deriv による二つの反復微分は
  一致する (Schwarz の定理の切片版)。
  Mathlib の対称性定理 `IsSymmSndFDerivAt` (fderiv の形) から、切片の deriv
  への橋を架ける:
    deriv (fun u' => F u' v) u = fderiv ℝ G (u, v) (1, 0)
    deriv (fun v' => F u v') v = fderiv ℝ G (u, v) (0, 1)
  (G p := F p.1 p.2) と、反復微分が第二 fderiv の基底ベクトルへの適用に
  等しいこと (e2_iterated_deriv_vu / e2_iterated_deriv_uv) を示し、
  対称性で結ぶ。C² は近傍でのみ要るため、ContDiffAt から開近傍を取り出し、
  `Filter.EventuallyEq.deriv_eq` で切片の deriv と fderiv の切片を結ぶ。
  ウェッジへの適用 (e2_wedge_comm_of_c2) は E2RayNeck の hComm の形そのもの
  で、C² の仮定のもとで Ru ≡ 0 と D̃ = 0 が得られる
  (e2_neck_ru_eq_zero_of_c2 / e2_neck_dtilde_eq_zero_of_c2)。
  同じ橋で切片の deriv の微分可能性も得られ、E2RayUniqueness の hRv も
  C² の仮定のもとで除去できる (e2_ray_rv_differentiable_of_c2 /
  e2_ray_dtilde_eq_zero_of_c2)。
  残るのはウェッジ解そのものの C² 性 (発展方程式からの正則性の伝播) と
  内部での D̃ < 0 の符号の解析的な証明。

  数値・代数の照合: sympy (/tmp/e2_2c4_check.py) で具体例 (u²v³、sin u cos v、
  u³v²+v⁴、exp(uv)、(u²+1)log(v²+1)) について ∂_v∂_u = ∂_u∂_v を確認し、
  G = u²v³ について A((0,1),(1,0)) = A((1,0),(0,1)) = 6uv² を確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Topology

namespace CFT.E2

/-- 切片の u 微分は fderiv の (1, 0) への適用。 -/
theorem e2_slice_deriv_u {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    deriv (fun u' => (fun p : ℝ × ℝ => F p.1 p.2) (u', v)) u
      = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v) (1, 0) := by
  have hcomp : HasFDerivAt (fun u' => (fun p : ℝ × ℝ => F p.1 p.2) (u', v))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) ∘L
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) u :=
    HasFDerivAt.comp (x := u) (f := fun e : ℝ => (e, v))
      (g := fun p : ℝ × ℝ => F p.1 p.2)
      (f' := ContinuousLinearMap.inl ℝ ℝ ℝ)
      (g' := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v))
      hF.hasFDerivAt (hasFDerivAt_prod_mk_left u v)
  calc deriv (fun u' => (fun p : ℝ × ℝ => F p.1 p.2) (u', v)) u
      = fderiv ℝ (fun u' => (fun p : ℝ × ℝ => F p.1 p.2) (u', v)) u 1 := by
        rw [fderiv_eq_deriv_mul, mul_one]
    _ = ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) ∘L
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 := by
        rw [hcomp.fderiv]
    _ = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v) (1, 0) := by
        simp

/-- 切片の v 微分は fderiv の (0, 1) への適用。 -/
theorem e2_slice_deriv_v {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    deriv (fun v' => (fun p : ℝ × ℝ => F p.1 p.2) (u, v')) v
      = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v) (0, 1) := by
  have hcomp : HasFDerivAt (fun v' => (fun p : ℝ × ℝ => F p.1 p.2) (u, v'))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) ∘L
        (ContinuousLinearMap.inr ℝ ℝ ℝ)) v :=
    HasFDerivAt.comp (x := v) (f := fun f : ℝ => (u, f))
      (g := fun p : ℝ × ℝ => F p.1 p.2)
      (f' := ContinuousLinearMap.inr ℝ ℝ ℝ)
      (g' := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v))
      hF.hasFDerivAt (hasFDerivAt_prod_mk_right u v)
  calc deriv (fun v' => (fun p : ℝ × ℝ => F p.1 p.2) (u, v')) v
      = fderiv ℝ (fun v' => (fun p : ℝ × ℝ => F p.1 p.2) (u, v')) v 1 := by
        rw [fderiv_eq_deriv_mul, mul_one]
    _ = ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) ∘L
          (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 := by
        rw [hcomp.fderiv]
    _ = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v) (0, 1) := by
        simp

/-- 反復微分 ∂_v∂_u は第二 fderiv の (0, 1)・(1, 0) への適用。 -/
theorem e2_iterated_deriv_vu {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    deriv (fun v' => deriv (fun u' => F u' v') u) v
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) (0, 1) (1, 0) := by
  obtain ⟨s, hs_nhds, hsC2⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hs_nhds with ⟨t, hts, ht_open, ht_uv⟩
  have htC2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) t := hsC2.mono hts
  have hmem : ∀ᶠ v' in 𝓝 v, (u, v') ∈ t := by
    have hcont : Continuous (fun v' : ℝ => (u, v')) := continuous_const.prod_mk continuous_id
    exact (hcont.tendsto v) (ht_open.mem_nhds ht_uv)
  have hev : (fun v' => deriv (fun u' => F u' v') u)
      =ᶠ[𝓝 v] (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0)) := by
    filter_upwards [hmem] with v' hv'
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') :=
      ((ht_open.contDiffOn_iff.1 htC2) hv').differentiableAt (by norm_num)
    exact e2_slice_deriv_u hdiff
  rw [hev.deriv_eq]
  have hA : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ : HasFDerivAt (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v'))
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
        (ContinuousLinearMap.inr ℝ ℝ ℝ)) v :=
    HasFDerivAt.comp (x := v) (f := fun f : ℝ => (u, f))
      (g := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2))
      (f' := ContinuousLinearMap.inr ℝ ℝ ℝ)
      (g' := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v))
      hA.hasFDerivAt (hasFDerivAt_prod_mk_right u v)
  have hφ : HasFDerivAt (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
        + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ ℝ)).flip (1, 0)) v :=
    hψ.clm_apply (hasFDerivAt_const (1, 0) v)
  calc deriv (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0)) v
      = fderiv ℝ (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0)) v 1 := by
        rw [fderiv_eq_deriv_mul, mul_one]
    _ = ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
          + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
              (ContinuousLinearMap.inr ℝ ℝ ℝ)).flip (1, 0)) 1 := by
        rw [hφ.fderiv]
    _ = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) (0, 1) (1, 0) := by
        simp

/-- 反復微分 ∂_u∂_v は第二 fderiv の (1, 0)・(0, 1) への適用。 -/
theorem e2_iterated_deriv_uv {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    deriv (fun u' => deriv (fun v' => F u' v') v) u
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) (1, 0) (0, 1) := by
  obtain ⟨s, hs_nhds, hsC2⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hs_nhds with ⟨t, hts, ht_open, ht_uv⟩
  have htC2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) t := hsC2.mono hts
  have hmem : ∀ᶠ u' in 𝓝 u, (u', v) ∈ t := by
    have hcont : Continuous (fun u' : ℝ => (u', v)) := continuous_id.prod_mk continuous_const
    exact (hcont.tendsto u) (ht_open.mem_nhds ht_uv)
  have hev : (fun u' => deriv (fun v' => F u' v') v)
      =ᶠ[𝓝 u] (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1)) := by
    filter_upwards [hmem] with u' hu'
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) :=
      ((ht_open.contDiffOn_iff.1 htC2) hu').differentiableAt (by norm_num)
    exact e2_slice_deriv_v hdiff
  rw [hev.deriv_eq]
  have hA : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ : HasFDerivAt (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v))
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) u :=
    HasFDerivAt.comp (x := u) (f := fun e : ℝ => (e, v))
      (g := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2))
      (f' := ContinuousLinearMap.inl ℝ ℝ ℝ)
      (g' := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v))
      hA.hasFDerivAt (hasFDerivAt_prod_mk_left u v)
  have hφ : HasFDerivAt (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
        + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
            (ContinuousLinearMap.inl ℝ ℝ ℝ)).flip (0, 1)) u :=
    hψ.clm_apply (hasFDerivAt_const (0, 1) u)
  calc deriv (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1)) u
      = fderiv ℝ (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1)) u 1 := by
        rw [fderiv_eq_deriv_mul, mul_one]
    _ = ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
          + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
              (ContinuousLinearMap.inl ℝ ℝ ℝ)).flip (0, 1)) 1 := by
        rw [hφ.fderiv]
    _ = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) (1, 0) (0, 1) := by
        simp

/-- Schwarz の定理の切片版: C² なら ∂_v∂_u = ∂_u∂_v。 -/
theorem e2_mixed_partial_comm {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    deriv (fun v' => deriv (fun u' => F u' v') u) v
      = deriv (fun u' => deriv (fun v' => F u' v') v) u := by
  rw [e2_iterated_deriv_vu hF, e2_iterated_deriv_uv hF]
  exact (hF.isSymmSndFDerivAt (by simp [minSmoothness])) (0, 1) (1, 0)

/-- C² なら切片の u 微分 (v の関数) は微分可能。 -/
theorem e2_slice_deriv_differentiable_u {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    DifferentiableAt ℝ (fun u' => deriv (fun v' => F u' v') v) u := by
  obtain ⟨s, hs_nhds, hsC2⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hs_nhds with ⟨t, hts, ht_open, ht_uv⟩
  have htC2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) t := hsC2.mono hts
  have hmem : ∀ᶠ u' in 𝓝 u, (u', v) ∈ t := by
    have hcont : Continuous (fun u' : ℝ => (u', v)) := continuous_id.prod_mk continuous_const
    exact (hcont.tendsto u) (ht_open.mem_nhds ht_uv)
  have hev : (fun u' => deriv (fun v' => F u' v') v)
      =ᶠ[𝓝 u] (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1)) := by
    filter_upwards [hmem] with u' hu'
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) :=
      ((ht_open.contDiffOn_iff.1 htC2) hu').differentiableAt (by norm_num)
    exact e2_slice_deriv_v hdiff
  have hA : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ : HasFDerivAt (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v))
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) u :=
    HasFDerivAt.comp (x := u) (f := fun e : ℝ => (e, v))
      (g := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2))
      (f' := ContinuousLinearMap.inl ℝ ℝ ℝ)
      (g' := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v))
      hA.hasFDerivAt (hasFDerivAt_prod_mk_left u v)
  have hφ : HasFDerivAt (fun u' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u', v) (0, 1))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
        + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
            (ContinuousLinearMap.inl ℝ ℝ ℝ)).flip (0, 1)) u :=
    hψ.clm_apply (hasFDerivAt_const (0, 1) u)
  exact hev.differentiableAt_iff.mpr hφ.differentiableAt

/-- C² なら切片の v 微分 (u の関数) は微分可能。 -/
theorem e2_slice_deriv_differentiable_v {F : ℝ → ℝ → ℝ} {u v : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (u, v)) :
    DifferentiableAt ℝ (fun v' => deriv (fun u' => F u' v') u) v := by
  obtain ⟨s, hs_nhds, hsC2⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hs_nhds with ⟨t, hts, ht_open, ht_uv⟩
  have htC2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) t := hsC2.mono hts
  have hmem : ∀ᶠ v' in 𝓝 v, (u, v') ∈ t := by
    have hcont : Continuous (fun v' : ℝ => (u, v')) := continuous_const.prod_mk continuous_id
    exact (hcont.tendsto v) (ht_open.mem_nhds ht_uv)
  have hev : (fun v' => deriv (fun u' => F u' v') u)
      =ᶠ[𝓝 v] (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0)) := by
    filter_upwards [hmem] with v' hv'
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') :=
      ((ht_open.contDiffOn_iff.1 htC2) hv').differentiableAt (by norm_num)
    exact e2_slice_deriv_u hdiff
  have hA : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψ : HasFDerivAt (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v'))
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
        (ContinuousLinearMap.inr ℝ ℝ ℝ)) v :=
    HasFDerivAt.comp (x := v) (f := fun f : ℝ => (u, f))
      (g := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2))
      (f' := ContinuousLinearMap.inr ℝ ℝ ℝ)
      (g' := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v))
      hA.hasFDerivAt (hasFDerivAt_prod_mk_right u v)
  have hφ : HasFDerivAt (fun v' => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v') (1, 0))
      ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, v)).comp (0 : ℝ →L[ℝ] (ℝ × ℝ))
        + ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (u, v)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ ℝ)).flip (1, 0)) v :=
    hψ.clm_apply (hasFDerivAt_const (1, 0) v)
  exact hev.differentiableAt_iff.mpr hφ.differentiableAt

/-- ウェッジの動径が C² なら hComm の形の交換が成り立つ。 -/
theorem e2_wedge_comm_of_c2 {F : CFT.Wedge.WedgeFields} {v : ℝ}
    (hC2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (0, v)) :
    deriv (fun v' => CFT.Wedge.Du F.r 0 v') v = CFT.Wedge.Duv F.r 0 v :=
  e2_mixed_partial_comm hC2

/-- C² なら Ru は v の関数として微分可能 (hRu の除去)。 -/
theorem e2_neck_ru_differentiable_of_c2 {F : CFT.Wedge.WedgeFields} {v : ℝ}
    (hC2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (0, v)) :
    DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v :=
  e2_slice_deriv_differentiable_v hC2

/-- C² のもとで Ru ≡ 0 (hComm・hRu なし)。 -/
theorem e2_neck_ru_eq_zero_of_c2 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hC2 : ∀ v, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (0, v))
    (v : ℝ) :
    CFT.Wedge.Du F.r 0 v = 0 :=
  e2_neck_ru_eq_zero hEv hData (fun v => e2_neck_ru_differentiable_of_c2 (hC2 v))
    (fun v => e2_wedge_comm_of_c2 (hC2 v)) v

/-- C² のもとで光線 u = 0 上で D̃ = 0 (hComm・hRu なし)。 -/
theorem e2_neck_dtilde_eq_zero_of_c2 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hC2 : ∀ v, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (0, v))
    (v : ℝ) :
    e2Dtilde F.Om F.W F.r 0 v = 0 :=
  e2_neck_dtilde_eq_zero hEv hData (fun v => e2_neck_ru_differentiable_of_c2 (hC2 v))
    (fun v => e2_wedge_comm_of_c2 (hC2 v)) v

/-- C² なら Rv は u の関数として微分可能 (hRv の除去)。 -/
theorem e2_ray_rv_differentiable_of_c2 {F : CFT.Wedge.WedgeFields} {u : ℝ}
    (hC2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (u, 0)) :
    DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u :=
  e2_slice_deriv_differentiable_u hC2

/-- C² のもとで光線 v = 0 の区間 I 上で D̃ = 0 (hRv なし)。 -/
theorem e2_ray_dtilde_eq_zero_of_c2 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hC2 : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (u, 0))
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    e2Dtilde F.Om F.W F.r u 0 = 0 :=
  e2_ray_dtilde_eq_zero hEv hData
    (fun u' hu' => e2_ray_rv_differentiable_of_c2 (hC2 u' hu')) u hu

/-- まとめ: C² のもとで、境界の 2 本の光線の上ではどちらも D̃ = 0
    (hComm・hRv・hRu の仮定なし)。残りはウェッジ解そのものの C² 性
    (発展方程式からの正則性の伝播) と内部での D̃ < 0 の符号の解析的な証明。 -/
theorem e2_mixed_partials_summary {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hC2neck : ∀ v, ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (0, v))
    (hC2cap : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F.r p.1 p.2) (u, 0))
    (v : ℝ) (u : ℝ)
    (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    (∀ v', CFT.Wedge.Du F.r 0 v' = 0)
      ∧ e2Dtilde F.Om F.W F.r 0 v = 0
      ∧ e2Dtilde F.Om F.W F.r u 0 = 0 :=
  ⟨fun v' => e2_neck_ru_eq_zero_of_c2 hEv hData hC2neck v',
    e2_neck_dtilde_eq_zero_of_c2 hEv hData hC2neck v,
    e2_ray_dtilde_eq_zero_of_c2 hEv hData hC2cap u hu⟩

end CFT.E2
