/-
  IX.14 の段 2 のまとめ：円周の取り直し θ から、閉じた境界の曲線の族と Schwarz 微分の作用へ。

  入力は、θ′ = e^σ（σ は 2 階まで連続に微分できる）と θ(u + β) = θ(u) + 2π だけ（円周の向きを保つ取り直し）。
  `closed_family`：定数 c(ε) → 0 と角度 TT ε があって、曲線 (TT ε, ρ_ε)（sinh ρ_ε = 1/(εe^{σ+c(ε)})）は、
  * 小さい ε > 0 で、閉じていて（TT ε は一周で 2π 増え、ρ_ε は周期 β）、角度は狭義に増え、速さは 1/ε、全長は β/ε、
  * ε → 0 で TT ε → θ（各点）、
  * φ_b = φ_r/ε として ∮φ_b(K − 1)ds → φ_r∫₀^β Sch(tan(θ/2)) du。
  cos(θ/2) = 0 の点（一周に有限個、測度 0）では tan が発散し、`sch` の値に意味はないが、積分には効かない。
  範囲：作用全体の係数、バルクの項、位相の項は `SchwarzianDiskAction`。長さの条件をみたす曲線がこの族で尽くされることは示していない。
-/
import CFT.Quantum.SchwarzianDiskLimit

namespace CFT.SchwDisk

open Real Filter Topology CFT.SchwBdy CFT.SchwClassical MeasureTheory

variable {σ σ1 σ2 θ : ℝ → ℝ}

/-- 一周で 2π 増えるなら σ と σ′ は周期 β -/
theorem periodic_of_winding {β : ℝ} (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t)
    (hw : ∀ u, θ (u + β) = θ u + 2 * π) : (∀ u, σ (u + β) = σ u) ∧ ∀ u, σ1 (u + β) = σ1 u := by
  have a : ∀ u, σ (u + β) = σ u := fun u => by
    have h1 : HasDerivAt (fun s => θ (s + β)) (rexp (σ (u + β))) u := (hθ (u + β)).comp_add_const u β
    have h2 : HasDerivAt (fun s => θ (s + β)) (rexp (σ u)) u := by
      have e : (fun s => θ (s + β)) = fun s => θ s + 2 * π := funext hw
      rw [e]
      exact (hθ u).add_const (2 * π)
    exact Real.exp_injective (h1.unique h2)
  refine ⟨a, fun u => ?_⟩
  have h1 : HasDerivAt (fun s => σ (s + β)) (σ1 (u + β)) u := (h0 (u + β)).comp_add_const u β
  have h2 : HasDerivAt (fun s => σ (s + β)) (σ1 u) u := by
    have e : (fun s => σ (s + β)) = σ := funext a
    rw [e]
    exact h0 u
  exact h1.unique h2

/-- 周期をもつ連続関数は有界 -/
theorem bound_of_periodic {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ u, f (u + β) = f u) : ∃ M, ∀ u, |f u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun u => ?_⟩
  obtain ⟨y, hy, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := f) hp hβ u
  rw [e, ← Real.norm_eq_abs]
  exact hM y ⟨hy.1, hy.2.le⟩

/-- ∫ sg = ∫ Sch(tan(θ/2)) -/
theorem integral_sg_eq_sch (β : ℝ) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t) :
    ∫ u in (0 : ℝ)..β, sg σ σ1 σ2 u = ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u := by
  have mono : StrictMono θ := strictMono_of_deriv_pos fun t => by
    rw [(hθ t).deriv]
    exact Real.exp_pos _
  have cnt : (θ ⁻¹' (Set.range fun k : ℤ => (2 * (k : ℝ) + 1) * π)).Countable :=
    (Set.countable_range _).preimage_of_injOn mono.injective.injOn
  have ae : ∀ᵐ u : ℝ, u ∉ θ ⁻¹' (Set.range fun k : ℤ => (2 * (k : ℝ) + 1) * π) := measure_zero_iff_ae_nmem.mp (cnt.measure_zero _)
  refine intervalIntegral.integral_congr_ae (ae.mono fun u hu _ => ?_)
  refine (sch_tan h0 h1 hθ fun hc => hu ?_).symm
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  exact ⟨k, by show (2 * (k : ℝ) + 1) * π = θ u; linarith⟩

theorem closing_bound_tendsto (M : ℝ) : Tendsto (fun ε : ℝ => -(Real.log (1 - ε ^ 2 * M ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
  have a : ContinuousAt (fun ε : ℝ => -(Real.log (1 - ε ^ 2 * M ^ 2) / 2)) 0 := by
    have b : ContinuousAt (fun ε : ℝ => 1 - ε ^ 2 * M ^ 2) 0 := by fun_prop
    exact ((b.log (by norm_num)).div_const 2).neg
  have c := a.tendsto
  have e : -(Real.log (1 - (0 : ℝ) ^ 2 * M ^ 2) / 2) = 0 := by norm_num
  rw [e] at c
  exact c.mono_left nhdsWithin_le_nhds

/-- 閉じた曲線の族と、境界の作用の極限 -/
theorem closed_family {β : ℝ} (hβ : 0 < β) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (h2 : Continuous σ2)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t) (hw : ∀ u, θ (u + β) = θ u + 2 * π) :
    ∃ (c : ℝ → ℝ) (TT : ℝ → ℝ → ℝ), Tendsto c (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε t, HasDerivAt (TT ε) (rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) t) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ t, ε ^ 2 * σ1 t ^ 2 < 1) ∧
        (∀ t, 0 < rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) ∧
        (∀ t, rho ε (fun s => σ s + c ε) (t + β) = rho ε (fun s => σ s + c ε) t ∧ TT ε (t + β) = TT ε t + 2 * π) ∧
        (∀ t, √(gIp dg (curve (TT ε) (rho ε fun s => σ s + c ε) t) (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) t)
          (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) t)) = 1 / ε) ∧
        ∫ t in (0 : ℝ)..β, √(gIp dg (curve (TT ε) (rho ε fun s => σ s + c ε) t) (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) t)
          (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) t)) = β / ε) ∧
      (∀ u, Tendsto (fun ε => TT ε u) (𝓝[>] 0) (𝓝 (θ u))) ∧
      ∀ φr : ℝ, Tendsto (fun ε => ∫ u in (0 : ℝ)..β, φr / ε * (Kd (curve (TT ε) (rho ε fun s => σ s + c ε)) u - 1)
          * √(gIp dg (curve (TT ε) (rho ε fun s => σ s + c ε) u) (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) u)
            (vel (curve (TT ε) (rho ε fun s => σ s + c ε)) u))) (𝓝[>] 0)
        (𝓝 (φr * ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u)) := by
  have c0 : Continuous σ := continuous_iff_continuousAt.mpr fun t => (h0 t).continuousAt
  have c1 : Continuous σ1 := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  obtain ⟨p0, p1⟩ := periodic_of_winding h0 hθ hw
  obtain ⟨M, hM⟩ := bound_of_periodic hβ c1 p1
  have hn : ∫ u in (0 : ℝ)..β, rexp (σ u) = 2 * π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hθ t) ((Real.continuous_exp.comp c0).intervalIntegrable _ _)]
    have := hw 0
    rw [zero_add] at this
    linarith
  have ex : ∀ ε : ℝ, ∃ c : ℝ, ε ^ 2 * M ^ 2 < 1 → 0 ≤ c ∧ c ≤ -(Real.log (1 - ε ^ 2 * M ^ 2) / 2) ∧ adv σ σ1 β (ε, c) = 2 * π := fun ε => by
    by_cases hs : ε ^ 2 * M ^ 2 < 1
    · obtain ⟨c, hc⟩ := closing hβ c0 c1 hM hs hn
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose c hc using ex
  have hc0 : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (closing_bound_tendsto M) ?_ ?_
    · filter_upwards [small_ev M] with ε hs using (hc ε (by linarith)).1
    · filter_upwards [small_ev M] with ε hs using (hc ε (by linarith)).2.1
  have hT : ∀ ε t, HasDerivAt (fun v => θ 0 + ∫ s in (0 : ℝ)..v, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s)
      (rexp (σ t + c ε) * ww ε (fun s => σ s + c ε) σ1 t) t := fun ε t =>
    ((cont_integrand c0 c1 ε (c ε)).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (θ 0)
  refine ⟨c, fun ε v => θ 0 + ∫ s in (0 : ℝ)..v, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s, hc0, hT, ?_, ?_, ?_⟩
  · filter_upwards [small_ev M, self_mem_nhdsWithin] with ε hs hε
    have hε0 : (0 : ℝ) < ε := hε
    have sp : ∀ t, √(gIp dg (curve (fun v => θ 0 + ∫ s in (0 : ℝ)..v, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s) (rho ε fun s => σ s + c ε) t)
        (vel (curve (fun v => θ 0 + ∫ s in (0 : ℝ)..v, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s) (rho ε fun s => σ s + c ε)) t)
        (vel (curve (fun v => θ 0 + ∫ s in (0 : ℝ)..v, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s) (rho ε fun s => σ s + c ε)) t)) = 1 / ε :=
      fun t => by
        rw [(disk_curve (σ := fun s => σ s + c ε) hε0 (fun t => (h0 t).add_const (c ε)) h1 (hT ε) (small_pt hM hs t)).1,
          Real.sqrt_sq (inv_pos.mpr hε0).le, one_div]
    refine ⟨small_pt hM hs, fun t => mul_pos (Real.exp_pos _) (ww_pos (σ := fun s => σ s + c ε) (small_pt hM hs t)), fun t => ?_, sp, ?_⟩
    · refine closed_curve (σ := fun s => σ s + c ε) (c0.add continuous_const) c1 (fun u => ?_) p1 (hT ε) ?_ t
      · show σ (u + β) + c ε = σ u + c ε
        rw [p0]
      · have e := (hc ε (by linarith)).2.2
        unfold adv at e ⊢
        simp only [add_zero]
        exact e
    · rw [intervalIntegral.integral_congr (g := fun _ => 1 / ε) fun t _ => sp t, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div]
  · exact theta_limit c0 c1 hθ hc0 _ hT fun ε => by
      show θ 0 + ∫ s in (0 : ℝ)..0, rexp (σ s + c ε) * ww ε (fun s => σ s + c ε) σ1 s = θ 0
      rw [intervalIntegral.integral_same, add_zero]
  · intro φr
    rw [← integral_sg_eq_sch β h0 h1 hθ]
    exact disk_action_limit φr β h0 h1 h2 hM hc0 _ hT

/-- 例：θ = 2πu/β、σ = log(2π/β) は入力の条件をみたす -/
theorem example_circle {β : ℝ} (hβ : 0 < β) :
    (∀ t : ℝ, HasDerivAt (fun u => 2 * π / β * u) (rexp ((fun _ => Real.log (2 * π / β)) t)) t) ∧
    ∀ u : ℝ, 2 * π / β * (u + β) = 2 * π / β * u + 2 * π := by
  have h : 0 < 2 * π / β := div_pos (mul_pos two_pos Real.pi_pos) hβ
  refine ⟨fun t => ?_, fun u => ?_⟩
  · beta_reduce
    rw [Real.exp_log h]
    exact ((hasDerivAt_id t).const_mul (2 * π / β)).congr_deriv (mul_one _)
  · have := hβ.ne'
    field_simp
    ring

end CFT.SchwDisk
