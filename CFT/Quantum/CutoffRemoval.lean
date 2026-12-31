/-
  XV.13 の部品：短い波の切断を外すときの、最後の段（関数解析だけの部分）。

  切断 a > 0 をつけたベクトル w(a) = e^{−aK}w が、⟨w(a), w(b)⟩ = g((a + b)/2) をみたすとき（半群の性質から出る形）、
  ノルムが一様に有界なら、a → 0 で強収束する。
  1. `strong_limit`：g が減少し上に有界なら、w(a) は極限 w₀ に強収束し、‖w₀‖² = lim g
  2. `limit_ne_zero`：ある固定したベクトルとの内積が、切断によらず下から正の数でおさえられるなら、極限は 0 でない
  3. `kernel_integrable`：|x|^{−a}(1 + |ln x|)^k は a < 1 なら 0 のまわりで積分できる（1/9 < 1。V が 4 次なら k は有限）
  4. `ninth_integrable`：a = 1/9 の場合

  断り：重力の演算子がこれらの仮定をみたすこと（二点関数の上界と半群の形）は、ここでは仮定で、証明していない。
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.Order.MonotoneConvergence

namespace CFT.CutoffRemoval

open Filter Topology Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- 差のノルムの 2 乗 -/
theorem norm_sub {w : ℝ → E} {g : ℝ → ℝ} (h : ∀ a b, 0 < a → 0 < b → inner (w a) (w b) = ((g ((a + b) / 2) : ℝ) : ℂ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ‖w a - w b‖ ^ 2 = g a + g b - 2 * g ((a + b) / 2) := by
  have n : ∀ c, 0 < c → ‖w c‖ ^ 2 = g c := fun c hc => by
    have h1 := h c c hc hc
    rw [show (c + c) / 2 = c by ring] at h1
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (w c)
    rw [h1] at h2
    simpa using h2.symm
  have h3 := @norm_sub_sq ℂ E _ _ _ (w a) (w b)
  rw [n a ha, n b hb, h a b ha hb] at h3
  rw [h3]
  simp
  ring

/-- 有界なら強収束する -/
theorem strong_limit {w : ℝ → E} {g : ℝ → ℝ} (h : ∀ a b, 0 < a → 0 < b → inner (w a) (w b) = ((g ((a + b) / 2) : ℝ) : ℂ))
    (mono : ∀ a b, 0 < a → a ≤ b → g b ≤ g a) {C : ℝ} (bd : ∀ a, 0 < a → g a ≤ C) :
    ∃ (w₀ : E) (L : ℝ), Tendsto w (𝓝[>] 0) (𝓝 w₀) ∧ Tendsto g (𝓝[>] 0) (𝓝 L) ∧ ‖w₀‖ ^ 2 = L := by
  -- g の極限
  let G : Set ℝ := g '' Ioi 0
  have hG : BddAbove G := ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact bd a ha⟩
  have hne : G.Nonempty := ⟨g 1, mem_image_of_mem g (show (1 : ℝ) ∈ Ioi (0 : ℝ) from one_pos)⟩
  have near : ∀ ε > 0, ∃ d > 0, ∀ a, 0 < a → a ≤ d → sSup G - ε < g a ∧ g a ≤ sSup G := fun ε he => by
    obtain ⟨_, ⟨d, hd, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne (show sSup G - ε < sSup G by linarith)
    exact ⟨d, hd, fun a ha hle => ⟨h1.trans_le (mono a d ha hle), le_csSup hG ⟨a, ha, rfl⟩⟩⟩
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (sSup G)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨d, hd, H⟩ := near ε he
    filter_upwards [Ioc_mem_nhdsWithin_Ioi (show (0 : ℝ) ∈ Ico 0 d from ⟨le_refl 0, hd⟩)] with a ha
    have := H a ha.1 ha.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Cauchy
  have hc : Cauchy (map w (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨d, hd, H⟩ := near (ε ^ 2 / 4) (by positivity)
    refine ⟨w '' Ioc 0 d, image_mem_map (Ioc_mem_nhdsWithin_Ioi ⟨le_refl 0, hd⟩), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := norm_sub h ha.1 hb.1
    have h2 := H a ha.1 ha.2
    have h3 := H b hb.1 hb.2
    have h4 := H ((a + b) / 2) (by linarith [ha.1, hb.1]) (by linarith [ha.2, hb.2])
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
    have : 0 < ε ^ 2 := by positivity
    linarith
  obtain ⟨w₀, hw⟩ := CompleteSpace.complete hc
  have hw' : Tendsto w (𝓝[>] 0) (𝓝 w₀) := hw
  refine ⟨w₀, sSup G, hw', hg, ?_⟩
  have h1 : Tendsto (fun a => ‖w a‖ ^ 2) (𝓝[>] 0) (𝓝 (‖w₀‖ ^ 2)) := (hw'.norm).pow 2
  refine tendsto_nhds_unique (h1.congr' ?_) hg
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h2 := h a a ha ha
  rw [show (a + a) / 2 = a by ring] at h2
  have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (w a)
  rw [h2] at h3
  simpa using h3.symm

omit [CompleteSpace E] in
/-- 固定したベクトルとの内積が下からおさえられるなら、極限は 0 でない -/
theorem limit_ne_zero {w : ℝ → E} {w₀ u : E} (hw : Tendsto w (𝓝[>] 0) (𝓝 w₀)) {c : ℝ} (hc : 0 < c)
    (h : ∀ a, 0 < a → c ≤ ‖(inner u (w a) : ℂ)‖) : w₀ ≠ 0 := by
  rintro rfl
  have h1 : Tendsto (fun a => ‖(inner u (w a) : ℂ)‖) (𝓝[>] 0) (𝓝 ‖(inner u (0 : E) : ℂ)‖) :=
    (tendsto_const_nhds.inner hw).norm
  rw [inner_zero_right, norm_zero] at h1
  have h2 : c ≤ 0 := ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with a ha using h a ha)
  linarith

/-- 二点関数の上界は、a < 1 なら 0 のまわりで積分できる -/
theorem kernel_integrable {a : ℝ} (ha : a < 1) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (-a) * (1 + |Real.log x|) ^ k) (Ioc 0 1) := by
  obtain ⟨t, ht, hk⟩ : ∃ t : ℝ, 0 < t ∧ a + k * t < 1 := by
    refine ⟨(1 - a) / (2 * (k + 1)), by have : 0 < 1 - a := by linarith
                                        positivity, ?_⟩
    have h1 : (k : ℝ) * ((1 - a) / (2 * (k + 1))) ≤ (1 - a) / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < 1 - a := by linarith
      nlinarith
    linarith
  have hi : IntegrableOn (fun x : ℝ => (1 + 1 / t) ^ k * x ^ (-(a + k * t))) (Ioc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(a + k * t)) (by linarith)).const_mul ((1 + 1 / t) ^ k)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  refine Integrable.mono' hi ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (measurable_id.pow_const _).mul (((continuous_abs.measurable.comp Real.measurable_log).const_add 1).pow_const k)
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have xt : 0 < x ^ t := Real.rpow_pos_of_pos hx0 t
    have x1 : x ^ t ≤ 1 := Real.rpow_le_one hx0.le hx.2 ht.le
    have hl : |Real.log x| * x ^ t ≤ 1 / t := by
      have := (Real.abs_log_mul_self_rpow_lt x t hx0 hx.2 ht).le
      rwa [abs_mul, abs_of_pos xt] at this
    have hb : (1 + |Real.log x|) * x ^ t ≤ 1 + 1 / t := by nlinarith
    have hp : ((1 + |Real.log x|) * x ^ t) ^ k ≤ (1 + 1 / t) ^ k := pow_le_pow_left₀ (by positivity) hb k
    rw [mul_pow, ← Real.rpow_natCast (x ^ t) k, ← Real.rpow_mul hx0.le] at hp
    have hs : x ^ (-a) = x ^ (t * k) * x ^ (-(a + k * t)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [Real.norm_of_nonneg (by positivity), hs]
    have hq : 0 ≤ x ^ (-(a + k * t)) := Real.rpow_nonneg hx0.le _
    calc x ^ (t * k) * x ^ (-(a + k * t)) * (1 + |Real.log x|) ^ k
        = ((1 + |Real.log x|) ^ k * x ^ (t * k)) * x ^ (-(a + k * t)) := by ring
      _ ≤ (1 + 1 / t) ^ k * x ^ (-(a + k * t)) := mul_le_mul_of_nonneg_right hp hq

theorem ninth_integrable (k : ℕ) : IntegrableOn (fun x : ℝ => x ^ (-(1 / 9 : ℝ)) * (1 + |Real.log x|) ^ k) (Ioc 0 1) :=
  kernel_integrable (by norm_num) k

end CFT.CutoffRemoval
