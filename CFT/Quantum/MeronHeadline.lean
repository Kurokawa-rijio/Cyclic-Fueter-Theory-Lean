import CFT.Quantum.CapStressLocal
import CFT.Quantum.MeronFields
import CFT.Quantum.MeronModeCount

/-!
# V.7′：背景 SU(2) 場の揺らぎと、走る結合定数・反作用（組立て）

メロン（W = 0）の背景の SU(2) の揺らぎ（ベクトル L₁、a₀ とゴースト L₀）の零点エネルギー `Emer` と、古典のエネルギー 3π²/g²（= 2π²a⁴·3/(2g²a⁴)）の和。
* 引き算（定義）：曲率による発散は、背景に結合しない自由なゲージ場 3 本の引き算（`VectorStressCap.reg` の引く項）で除く。
  背景の場の強さによる対数の発散は、裸の結合定数 1/g_B² = 1/g² + ħb₀/(8π²)·ln(1/(μδ))（δ は固有時間の間隔、b₀ = 22/3）で除く。
* a による走りは、間隔を固有時間 δ で a によらずに取り、裸の結合定数も a によらないとすることから出る（定義）。共形時間の間隔 ε は ε/δ → 1/a をみたせば
  よい（`Emer` − 3 本の自由場には 1/ε⁴・1/ε² がないので、その中での選び方によらない）。
* 負のモード（λ = −2、一様なモード 1 個）は除く（定義）。
* 規格化：`MeronAction` は e_i = 2T_i（[T_i, T_j] = ε_ijk T_k、⟨T_i, T_j⟩ = δ_ij）と g = 1 で書く。⟨e_i, e_i⟩ = 4、S³ の体積 2π² を戻すと、メロンの
  磁場のエネルギーは 3π²/g²（`background_energy`）。
* 跡は T = −ρ + 3p。β 関数の項は +6ħb₀/(32π²)/a⁴ = −(β/2g)F²（β(g) = −ħb₀g³/(16π²)、F² = 2(B² − E²) = 6g²/a⁴、g は正準の場の規格化）。
-/

open Real Filter Topology

namespace CFT.MeronHeadline -- 再

open CFT.MeronModeCount CFT.ScalarTraceAnomaly CFT.ConformalTrace

/-- b₀ = 22/3（定義、SU(2)：(11/3)·2） -/
noncomputable def b0 : ℝ := 22 / 3

/-- 裸の結合定数 1/g_B²（定義） -/
noncomputable def bare (hb g μ δ : ℝ) : ℝ := 1 / g ^ 2 + hb * b0 / (8 * π ^ 2) * log (1 / (μ * δ))

/-- 走る結合定数 1/g²(1/a)（定義） -/
noncomputable def run (hb g μ a : ℝ) : ℝ := 1 / g ^ 2 + hb * b0 / (8 * π ^ 2) * log (1 / (μ * a))

/-- 繰り込んだエネルギー密度（定義）：走る結合定数での古典の密度 + 有限の定数 + 曲率の項（自由場 3 本） -/
noncomputable def dens (hb g μ C a a1 a2 a3 : ℝ) : ℝ :=
  3 / (2 * a ^ 4) * run hb g μ a + hb * C / (2 * π ^ 2 * a ^ 4) + 3 * hb * VectorStressCap.rho a a1 a2 a3

/-- 帽子の ⁽³⁾H の係数 β_g = −3·62ħ/(2880π²)（定義、SU(2) の 3 本） -/
noncomputable def bg (hb : ℝ) : ℝ := -(186 * hb / (2880 * π ^ 2))

/-- 定理（中）：メロンの背景の磁場のエネルギー。e_i の内積 4、体積 2π²、1/g² を戻すと 3π²/g² -/
theorem background_energy (g : ℝ) : MeronFields.meanF MeronFields.oneF ≠ 0 ∧
    1 / (g : ℂ) ^ 2 * 4 * (2 * (π : ℂ) ^ 2 / MeronFields.meanF MeronFields.oneF)
      * MeronFields.s3.mag ((1 / 2 : ℂ) • MeronFields.s3.e1) ((1 / 2 : ℂ) • MeronFields.s3.e2) ((1 / 2 : ℂ) • MeronFields.s3.e3)
      = 3 * (π : ℂ) ^ 2 / (g : ℂ) ^ 2 := by
  have h1 : MeronFields.meanF MeronFields.oneF ≠ 0 := S3Op.mean_one_ne
  refine ⟨h1, ?_⟩
  have k := MeronFields.s3.mag_expand 0 0 0 0
  simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at k
  have p1 : MeronFields.s3.P MeronFields.s3.e1 MeronFields.s3.e1 = MeronFields.meanF MeronFields.oneF := by
    show MeronFields.PN _ _ = _
    rw [MeronFields.PN_apply]; simp [MeronFields.s3, MeronFields.oneF_mul]
  have p2 : MeronFields.s3.P MeronFields.s3.e2 MeronFields.s3.e2 = MeronFields.meanF MeronFields.oneF := by
    show MeronFields.PN _ _ = _
    rw [MeronFields.PN_apply]; simp [MeronFields.s3, MeronFields.oneF_mul]
  have p3 : MeronFields.s3.P MeronFields.s3.e3 MeronFields.s3.e3 = MeronFields.meanF MeronFields.oneF := by
    show MeronFields.PN _ _ = _
    rw [MeronFields.PN_apply]; simp [MeronFields.s3, MeronFields.oneF_mul]
  rw [k, p1, p2, p3]
  generalize MeronFields.meanF MeronFields.oneF = v at h1
  by_cases hg : (g : ℂ) = 0
  · simp [hg]
  · field_simp
    ring

/-- 有限の定数 C（定義、`meron_energy` の極限。約 1.347、数値は証明していない） -/
noncomputable def C0 : ℝ := meron_energy.choose

theorem C0_spec : Tendsto (fun ε : ℝ => Emer ε - 3 * VectorStressCap.zsum ε - 11 / 4 * log ε) (𝓝[>] 0) (𝓝 C0) := meron_energy.choose_spec

set_option maxHeartbeats 4000000 in
/-- V.7′（定理・重）：
    (1) 裸の結合定数の古典のエネルギーと、揺らぎの零点エネルギー（曲率の引き算をしたもの）の和は、δ → +0 で 2π²a⁴ρ に収束する。
        ρ は、走る結合定数での古典の密度 (3/2a⁴)(1/g²(1/a))、定数、自由場 3 本の曲率の項の和。C は a、g、μ、ħ によらない。
    (2) 1/g²(1/a) は a が小さいほど大きい（漸近自由）。a·d/da(1/g²) = −ħb₀/(8π²)。C は μ の取り直しに吸収できる。
    (3) ρ 全体は保存則をみたし（仮定は時刻 t の近くだけなので帽子にも使える）、跡 −ρ + 3p は 6ħ(b₀/(32π²))/a⁴（β 関数の項）+ 3ħ(−18□R − 31E)/(2880π²)（曲率の項）。a′ ≠ 0 なら跡はただ一つに決まる。
    (4) 帽子 a = ℓ cos η では、曲率の項（自由場 3 本の部分だけ）は β_g(−3X²)、X = ℓ²/a⁴ で、古典の密度 3/(2g²a⁴) との比は −2g²β_gℓ⁴/a⁴ > 0。a が小さいほど大きい -/
theorem v7p_headline :
    (∀ hb g μ a a1 a2 a3 : ℝ, 0 < μ → 0 < a → ∃ R : ℝ → ℝ,
      (∀ ε, 0 < ε → Tendsto (VectorStressCap.reg a a1 a2 a3 ε) (𝓝[>] 0) (𝓝 (R ε))) ∧
      ∀ e : ℝ → ℝ, (∀ δ, 0 < δ → 0 < e δ) → Tendsto (fun δ => e δ / δ) (𝓝[>] 0) (𝓝 (1 / a)) →
        Tendsto (fun δ => 3 * π ^ 2 * bare hb g μ δ + hb * (Emer (e δ) - 3 * VectorStressCap.zsum (e δ) + 3 * R (e δ))) (𝓝[>] 0)
          (𝓝 (2 * π ^ 2 * a ^ 4 * dens hb g μ C0 a a1 a2 a3))) ∧
    (∀ hb g μ a : ℝ, 0 < hb → 0 < μ → 0 < a →
      (∀ a', a < a' → run hb g μ a' < run hb g μ a) ∧ HasDerivAt (run hb g μ) (-(hb * b0 / (8 * π ^ 2)) / a) a ∧
      ∀ a1 a2 a3, dens hb g μ C0 a a1 a2 a3 = dens hb g (μ * exp (-(4 / 11 * C0))) 0 a a1 a2 a3) ∧
    (∀ (hb g μ : ℝ) (a a1 a2 a3 : ℝ → ℝ) (a4 t : ℝ), 0 < μ → HasDerivAt a (a1 t) t → HasDerivAt a1 (a2 t) t →
      HasDerivAt a2 (a3 t) t → HasDerivAt a3 a4 t → 0 < a t → ∀ T : ℝ,
      T = 6 * (hb * b0 / (32 * π ^ 2)) / a t ^ 4 + 3 * hb * TC 62 (-18) (a t) (a1 t) (a2 t) (a3 t) a4 →
      HasDerivAt (fun s => dens hb g μ C0 (a s) (a1 s) (a2 s) (a3 s)) (-(a1 t / a t) * (4 * dens hb g μ C0 (a t) (a1 t) (a2 t) (a3 t) + T)) t ∧
      ∀ τ, a1 t ≠ 0 → HasDerivAt (fun s => dens hb g μ C0 (a s) (a1 s) (a2 s) (a3 s))
        (-(a1 t / a t) * (4 * dens hb g μ C0 (a t) (a1 t) (a2 t) (a3 t) + τ)) t → τ = T) ∧
    (∀ hb g l η : ℝ, 0 < hb → g ≠ 0 → 0 < l → 0 < cos η →
      3 * hb * VectorStressCap.rho (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = bg hb * (-3 * (l ^ 2 / (l * cos η) ^ 4) ^ 2) ∧
      bg hb * (-3 * (l ^ 2 / (l * cos η) ^ 4) ^ 2) / (3 / (2 * g ^ 2 * (l * cos η) ^ 4)) = -2 * g ^ 2 * bg hb * l ^ 4 / (l * cos η) ^ 4 ∧
      0 < -2 * g ^ 2 * bg hb * l ^ 4 / (l * cos η) ^ 4 ∧
      ∀ a', 0 < a' → a' < l * cos η → -2 * g ^ 2 * bg hb * l ^ 4 / (l * cos η) ^ 4 < -2 * g ^ 2 * bg hb * l ^ 4 / a' ^ 4) := by
  have hC := C0_spec
  generalize C0 = C at hC ⊢
  have hp := pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb g μ a a1 a2 a3 hμ ha
    obtain ⟨R, h1, h2⟩ := VectorStressCap.vector_energy (a1 := a1) (a2 := a2) (a3 := a3) ha
    refine ⟨R, h1, fun e he hea => ?_⟩
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have he0 : Tendsto e (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := hea.mul hδ
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hd
        exact div_mul_cancel₀ _ (ne_of_gt hd)
      · filter_upwards [self_mem_nhdsWithin] with δ hd using he δ hd
    have hl : Tendsto (fun δ => log (e δ / δ)) (𝓝[>] 0) (𝓝 (log (1 / a))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp hea
    have hh := (((hC.comp he0).add (hl.const_mul (11 / 4))).add ((h2.comp he0).const_mul 3)).const_mul hb
    have hh2 := hh.const_add (3 * π ^ 2 * (1 / g ^ 2) + hb * (11 / 4) * log (1 / μ))
    have key : 3 * π ^ 2 * (1 / g ^ 2) + hb * (11 / 4) * log (1 / μ) + hb * (C + 11 / 4 * log (1 / a) + 3 * (11 / 120 + VectorStressCap.anom a a1 a2 a3))
        = 2 * π ^ 2 * a ^ 4 * dens hb g μ C a a1 a2 a3 := by
      unfold dens run b0 VectorStressCap.rho
      rw [show (1 : ℝ) / (μ * a) = 1 / μ * (1 / a) by rw [one_div_mul_one_div], log_mul (by positivity) (by positivity)]
      generalize log (1 / μ) = L1
      generalize log (1 / a) = L2
      by_cases hg : g = 0
      · subst hg; field_simp; ring
      · field_simp; ring
    rw [← key]
    refine hh2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have hd0 : (0 : ℝ) < δ := hd
    have hed := he δ hd
    simp only [Function.comp_apply]
    unfold bare b0
    rw [show (1 : ℝ) / (μ * δ) = 1 / μ * (1 / δ) by rw [one_div_mul_one_div], log_mul (by positivity) (by positivity), log_div hed.ne' hd0.ne',
      one_div δ, log_inv]
    generalize 1 / g ^ 2 = G
    field_simp
    ring
  · intro hb g μ a hhb hμ ha
    refine ⟨fun a' h => ?_, ?_, fun a1 a2 a3 => ?_⟩
    · unfold run
      have : log (1 / (μ * a')) < log (1 / (μ * a)) :=
        log_lt_log (by have := ha.trans h; positivity) (one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left h hμ))
      have k : 0 < hb * b0 / (8 * π ^ 2) := by unfold b0; positivity
      nlinarith
    · have h1 : HasDerivAt (fun a => log (μ * a)) (μ * 1 / (μ * a)) a := ((hasDerivAt_id a).const_mul μ).log (by positivity)
      have h2 := ((h1.neg.const_mul (hb * b0 / (8 * π ^ 2))).const_add (1 / g ^ 2))
      have e : run hb g μ = fun a => 1 / g ^ 2 + hb * b0 / (8 * π ^ 2) * -log (μ * a) := by
        funext x; unfold run; rw [one_div (μ * x), log_inv]
      rw [e]
      refine h2.congr_deriv ?_
      field_simp
      ring
    · unfold dens run b0
      rw [one_div (μ * a), one_div (μ * exp (-(4 / 11 * C)) * a), log_inv, log_inv, log_mul hμ.ne' ha.ne',
        log_mul (by positivity) ha.ne', log_mul hμ.ne' (exp_pos _).ne', log_exp]
      generalize 1 / g ^ 2 = G
      field_simp
      ring
  · intro hb g μ a a1 a2 a3 a4 t hμ h h1 h2 h3 h0 T hT
    have hv := (CapStress.conserved_at 62 (-18) h h1 h2 h3 h0.ne').const_mul (3 * hb)
    have hat := h0.ne'
    have hn : ∀ᶠ s in 𝓝 t, 0 < a s := h.continuousAt.eventually (lt_mem_nhds h0)
    have hrun : HasDerivAt (fun s => run hb g μ (a s)) (-(hb * b0 / (8 * π ^ 2)) * (a1 t / a t)) t := by
      have k1 : HasDerivAt (fun s => log (μ * a s)) (μ * a1 t / (μ * a t)) t := (h.const_mul μ).log (by positivity)
      have k2 := (k1.neg.const_mul (hb * b0 / (8 * π ^ 2))).const_add (1 / g ^ 2)
      have e : (fun s => run hb g μ (a s)) = fun s => 1 / g ^ 2 + hb * b0 / (8 * π ^ 2) * -log (μ * a s) := by
        funext x; unfold run; rw [one_div (μ * a x), log_inv]
      rw [e]
      refine k2.congr_deriv ?_
      have := hμ.ne'
      field_simp
      ring
    have hi : HasDerivAt (fun s => (a s ^ 4)⁻¹) (-(4 * a t ^ 3 * a1 t) / (a t ^ 4) ^ 2) t := by
      have := (h.pow 4).inv (pow_ne_zero 4 hat)
      refine this.congr_deriv ?_
      push_cast; ring
    have hs := (((hi.const_mul (3 / 2)).mul hrun).add (hi.const_mul (hb * C / (2 * π ^ 2)))).add hv
    have e : ∀ s, 0 < a s → dens hb g μ C (a s) (a1 s) (a2 s) (a3 s)
        = 3 / 2 * (a s ^ 4)⁻¹ * run hb g μ (a s) + hb * C / (2 * π ^ 2) * (a s ^ 4)⁻¹ + 3 * hb * rhoC 62 (-18) (a s) (a1 s) (a2 s) (a3 s) := by
      intro s hs
      unfold dens
      rw [vector_form hs.ne']
      have := hs.ne'
      field_simp
    have hmain : HasDerivAt (fun s => dens hb g μ C (a s) (a1 s) (a2 s) (a3 s)) (-(a1 t / a t) * (4 * dens hb g μ C (a t) (a1 t) (a2 t) (a3 t) + T)) t := by
      have e' := e t h0
      rw [e', hT]
      refine (hs.congr_of_eventuallyEq (by filter_upwards [hn] with s hs' using e s hs')).congr_deriv ?_
      clear hs hv hi hrun e e' hT h h1 h2 h3 hC hn
      generalize run hb g μ (a t) = r
      generalize rhoC 62 (-18) (a t) (a1 t) (a2 t) (a3 t) = q
      generalize TC 62 (-18) (a t) (a1 t) (a2 t) (a3 t) a4 = w
      field_simp
      ring
    refine ⟨hmain, fun τ hd hτ => ?_⟩
    have hq := mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hd hat)) (hτ.unique hmain)
    linarith
  · intro hb g l η hhb hg hl hc
    have ha : 0 < l * cos η := mul_pos hl hc
    have hbg : 0 < -bg hb := by unfold bg; rw [neg_neg]; positivity
    have hpos : 0 < -2 * g ^ 2 * bg hb * l ^ 4 := by
      have : 0 < 2 * g ^ 2 * l ^ 4 * -bg hb := by positivity
      linarith
    refine ⟨?_, ?_, div_pos hpos (by positivity), fun a' h0 h1 => ?_⟩
    · rw [vector_form ha.ne', cap_rho _ _ hl hc]
      unfold bg
      ring
    · generalize bg hb = b
      generalize l * cos η = a at ha
      have := ha.ne'
      field_simp
      ring
    · exact div_lt_div_of_pos_left hpos (by positivity) (pow_lt_pow_left₀ h1 h0.le (by norm_num))

end CFT.MeronHeadline
