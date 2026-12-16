/-
  EX-H-5 の含意部分：**接続定理 CONN**（地平線点を横切る対応の接続）。

  存在理論を仮定せず、含意として述べられる部分。固定した切片上で、
  地平線点 u₀ の両側で対応 Ω = c₋·f(ρ)（左）・Ω = c₊·f(ρ)（右）が
  成り立ち、u₀ で非退化条件（Ω の単純零点、ρ′(u₀) ≠ 0、f の単純零点）が
  成り立てば、比 Ω/f(ρ) の両側極限は L13a の極限
  L = Ω′(u₀)/(f′(r₊)·ρ′(u₀)) に一致し、各側で比は定数 c± だから
  **c₋ = c₊ = L**、すなわち対応は同じ定数で地平線点を横切って接続する。
  さらに Ω(u₀) = 0 = f(ρ(u₀)) なので、接続した対応は u₀ 自身でも成り立つ。

  鍵は f(ρ(u)) ≠ 0 が穿孔近傍 ∀ᶠ で成り立つこと：ρ の傾きが dρ ≠ 0 に
  収束するので ρ(u) ≠ r₊（u ≠ u₀）、f の傾きが df ≠ 0 に収束するので
  f(x) ≠ 0（x ≠ r₊）。これは傾きの極限（`hasDerivAt_iff_tendsto_slope`）
  から得る。比の極限そのものは `wedgeOmega_ratio_tendsto`（L13a）を再利用する。

  残るのは、この含意の仮説（両側の対応と非退化）を実際の解で満たすこと
  であり、それは存在理論 EX-H と R2-5 の検証問題に属する
  （検証記録）。
-/
import CFT.Spherical.WedgeHorizonRatioLimit

open Real Set Filter Topology
open CFT.WedgeHorizonRatio CFT.RNExtremalZero

namespace CFT.WedgeHorizonConnection

/-- 傾きが 0 でない極限を持てば、関数は穿孔近傍で基準値と異なる：
    ρ(u) ≠ ρ(u₀)（u ≠ u₀）が ∀ᶠ で成り立つ。 -/
theorem eventually_ne_of_hasDerivAt {ρ : ℝ → ℝ} {u₀ dρ : ℝ}
    (hρ : HasDerivAt ρ dρ u₀) (hdρ : dρ ≠ 0) :
    ∀ᶠ u in 𝓝[≠] u₀, ρ u ≠ ρ u₀ := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hρ).eventually_ne hdρ
  filter_upwards [hs, self_mem_nhdsWithin] with u hu hu_ne
  intro hcon
  apply hu
  rw [slope, hcon, vsub_self, smul_zero]

/-- 接続定理 CONN：両側の対応定数は比の極限に一致し、対応は地平線点を
    横切って同じ定数で接続する。 -/
theorem correspondence_connect_across_horizon {Om ρ f : ℝ → ℝ}
    {a b u₀ rp dOm df dρ cL cR : ℝ}
    (hu₀ : u₀ ∈ Ioo a b)
    (hOm : HasDerivAt Om dOm u₀) (hOm0 : Om u₀ = 0)
    (hρ : HasDerivAt ρ dρ u₀) (hρ0 : ρ u₀ = rp) (hdρ : dρ ≠ 0)
    (hf : HasDerivAt f df rp) (hf0 : f rp = 0) (hdf : df ≠ 0)
    (hleft : ∀ u ∈ Ico a u₀, Om u = cL * f (ρ u))
    (hright : ∀ u ∈ Ioc u₀ b, Om u = cR * f (ρ u)) :
    cL = dOm / (df * dρ) ∧ cR = dOm / (df * dρ)
      ∧ ∀ u ∈ Icc a b, Om u = (dOm / (df * dρ)) * f (ρ u) := by
  set L : ℝ := dOm / (df * dρ) with hLdef
  have hT : Tendsto (fun u => Om u / f (ρ u)) (𝓝[≠] u₀) (𝓝 L) :=
    wedgeOmega_ratio_tendsto (Om := fun u _ => Om u) (v := 0)
      hOm hOm0 hρ hρ0 hdρ hf hf0 hdf
  -- f(ρ(u)) ≠ 0 が穿孔近傍で成り立つ
  have hρne : ∀ᶠ u in 𝓝[≠] u₀, ρ u ≠ rp := by
    have h := eventually_ne_of_hasDerivAt hρ hdρ
    filter_upwards [h] with u hu hcon
    exact hu (by rw [hcon, hρ0])
  have hfne : ∀ᶠ x in 𝓝[≠] rp, f x ≠ 0 := by
    have h := eventually_ne_of_hasDerivAt hf hdf
    filter_upwards [h] with x hx hcon
    exact hx (by rw [hcon, hf0])
  have hρcont : Tendsto ρ (𝓝[≠] u₀) (𝓝 rp) := by
    have h : Tendsto ρ (𝓝[≠] u₀) (𝓝 (ρ u₀)) :=
      hρ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hρ0] at h
  have hρtendsto : Tendsto ρ (𝓝[≠] u₀) (𝓝[≠] rp) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ρ hρcont
      (by filter_upwards [hρne] with u hu; exact hu)
  have hne : ∀ᶠ u in 𝓝[≠] u₀, f (ρ u) ≠ 0 := hρtendsto.eventually hfne
  -- 左側：比は cL に等しく、極限の一意性から cL = L
  have hEqL : (fun u => Om u / f (ρ u)) =ᶠ[𝓝[<] u₀] (fun _ => cL) := by
    filter_upwards [Ico_mem_nhdsLT_of_mem (show u₀ ∈ Ioc a u₀ from ⟨hu₀.1, le_refl _⟩),
      (nhdsWithin_mono u₀ (fun x hx => ne_of_lt hx)) hne] with u hu1 hu2
    rw [hleft u hu1]
    exact mul_div_cancel_right₀ cL hu2
  have hcL : cL = L := by
    have h1 : Tendsto (fun u => Om u / f (ρ u)) (𝓝[<] u₀) (𝓝 L) :=
      hT.mono_left (nhdsWithin_mono u₀ (fun x hx => ne_of_lt hx))
    have h2 : Tendsto (fun _ => cL) (𝓝[<] u₀) (𝓝 L) := h1.congr' hEqL
    have h3 : Tendsto (fun _ => cL) (𝓝[<] u₀) (𝓝 cL) := tendsto_const_nhds
    exact (tendsto_nhds_unique h2 h3).symm
  -- 右側：同様に cR = L
  have hEqR : (fun u => Om u / f (ρ u)) =ᶠ[𝓝[>] u₀] (fun _ => cR) := by
    filter_upwards [Ioc_mem_nhdsGT_of_mem (show u₀ ∈ Ico u₀ b from ⟨le_refl _, hu₀.2⟩),
      (nhdsWithin_mono u₀ (fun x hx => ne_of_gt hx)) hne] with u hu1 hu2
    rw [hright u hu1]
    exact mul_div_cancel_right₀ cR hu2
  have hcR : cR = L := by
    have h1 : Tendsto (fun u => Om u / f (ρ u)) (𝓝[>] u₀) (𝓝 L) :=
      hT.mono_left (nhdsWithin_mono u₀ (fun x hx => ne_of_gt hx))
    have h2 : Tendsto (fun _ => cR) (𝓝[>] u₀) (𝓝 L) := h1.congr' hEqR
    have h3 : Tendsto (fun _ => cR) (𝓝[>] u₀) (𝓝 cR) := tendsto_const_nhds
    exact (tendsto_nhds_unique h2 h3).symm
  refine ⟨hcL, hcR, ?_⟩
  intro u hu
  rcases lt_trichotomy u u₀ with h | h | h
  · rw [← hcL]
    exact hleft u ⟨hu.1, h⟩
  · rw [h, hOm0, hρ0, hf0, mul_zero]
  · rw [← hcR]
    exact hright u ⟨h, hu.2⟩

/-- RN 版：f = rnF の場合の接続定理。極限は dOm / (((r₊ − r₋)/r₊²)·ρ′(u₀))。 -/
theorem correspondence_connect_across_horizon_rn {Om ρ : ℝ → ℝ}
    {a b u₀ rp rm dOm dρ cL cR : ℝ}
    (hu₀ : u₀ ∈ Ioo a b)
    (hOm : HasDerivAt Om dOm u₀) (hOm0 : Om u₀ = 0)
    (hρ : HasDerivAt ρ dρ u₀) (hρ0 : ρ u₀ = rp) (hdρ : dρ ≠ 0)
    (hp : rp ≠ 0) (hm : rp ≠ rm)
    (hleft : ∀ u ∈ Ico a u₀, Om u = cL * rnF rp rm (ρ u))
    (hright : ∀ u ∈ Ioc u₀ b, Om u = cR * rnF rp rm (ρ u)) :
    cL = dOm / ((rp - rm) / rp ^ 2 * dρ) ∧ cR = dOm / ((rp - rm) / rp ^ 2 * dρ)
      ∧ ∀ u ∈ Icc a b, Om u = (dOm / ((rp - rm) / rp ^ 2 * dρ)) * rnF rp rm (ρ u) :=
  correspondence_connect_across_horizon hu₀ hOm hOm0 hρ hρ0 hdρ
    (rnF_hasDerivAt rp rm hp) (rnF_at_rp rp rm)
    (div_ne_zero (sub_ne_zero.mpr hm) (pow_ne_zero 2 hp)) hleft hright

end CFT.WedgeHorizonConnection
