/-
  鍵 K1（XI.7）：Higgs 場を入れたときの帽子と首。

  `HiggsReduction` で、Einstein–Yang–Mills–Higgs の 31 成分 ⇔ E_W = 0、E_H = 0 と Einstein の四成分、を示した。
  ここでは次を示す。
  1. W = cos χ を入れると E_W = g²Ω²H² cos χ。見出しの残差 −Ω²m²h² cos χ（m = gv、h = H/v）は −E_W。
     だから、帽子のプロファイル W = cos χ が Yang–Mills の方程式をみたすのは H ≡ 0 のときだけ。
  2. H = v（真空の値、v ≠ 0）で一様なら、E_H = −2Ω²W²v = 0 から W = 0。
     首 Ω = ℓ/sin χ、W = 0、H = v は、31 成分すべてをみたす厳密な解（Higgs の応力も 0）。
  3. 対称な相 H ≡ 0 では Higgs の応力は −g_ij λv⁴/4 で、方程式は宇宙定数 Λ = 2πGλv⁴ の
     Einstein–Yang–Mills：G_ij + Λg_ij = 8πG T^YM_ij/g²。
  4. このとき帽子 W = cos χ、Ω = Ω(η) が解 ⇔ Ω′² + Ω² = ℓ² + (Λ/3)Ω⁴、Ω″ = −Ω + (2Λ/3)Ω³。
     そのような Ω は実際に存在する（Picard–Lindelöf。拘束は時間発展で保たれる）。
-/
import CFT.Quantum.HiggsReduction
import Mathlib.Analysis.ODE.PicardLindelof

namespace CFT.HiggsConf -- Higgs 場を入れた帽子と首

open Real Set Filter Topology CFT.DAlembert CFT.ReducedAction CFT.NeckIsometry CFT.TraceKey
  CFT.ConformalEinstein CFT.YMAnsatz CFT.DiagonalMetricCurvature CFT.CapLinear

/-! ### 1. 帽子のプロファイルと Higgs の質量項 -/

/-- 計算（中）：W = cos χ のとき E_W = g²Ω²H² cos χ。仮定：考えている点の近くで W = cos χ、sin χ ≠ 0 -/
theorem eqW_cap (g : ℝ) (Ω H : ℝ × ℝ → ℝ) {W : ℝ × ℝ → ℝ} {η χ : ℝ} (hs : sin χ ≠ 0)
    (hW : W =ᶠ[𝓝 (η, χ)] fun q => cos q.2) :
    eqW g Ω W H (η, χ) = g ^ 2 * (Ω (η, χ) ^ 2 * H (η, χ) ^ 2 * cos χ) := by
  obtain ⟨-, -, -, c8, c9⟩ := CFT.CapLinear.cap_partials 1 η χ
  obtain ⟨w3, -, w5⟩ := second_of_eventually hW
  have hi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hx := sin_sq_add_cos_sq χ
  have w0 : W (η, χ) = cos χ := hW.eq_of_nhds
  unfold eqW
  rw [w3, w5, c8, c9, w0]
  show 0 - -cos χ - cos χ * (1 - cos χ ^ 2) * (sin χ)⁻¹ ^ 2 + g ^ 2 * (Ω (η, χ) ^ 2 * H (η, χ) ^ 2 * cos χ)
    = g ^ 2 * (Ω (η, χ) ^ 2 * H (η, χ) ^ 2 * cos χ)
  linear_combination (-(cos χ * (sin χ * (sin χ)⁻¹ + 1))) * hi + (cos χ * (sin χ)⁻¹ ^ 2) * hx

/-- 定理（重）：W = cos χ が Yang–Mills の方程式をみたすなら H ≡ 0（逆も成り立つ）。
    仮定：U は帯の中の開集合、Ω ≠ 0、g ≠ 0、H は連続 -/
theorem cap_forces_symmetric {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hstrip : ∀ p ∈ U, 0 < p.2 ∧ p.2 < π) (g : ℝ) (hg : g ≠ 0)
    {Ω H : ℝ × ℝ → ℝ} (hΩ0 : ∀ p ∈ U, Ω p ≠ 0) (hH : ContinuousOn H U) :
    (∀ p ∈ U, eqW g Ω (fun q => cos q.2) H p = 0) ↔ ∀ p ∈ U, H p = 0 := by
  have key : ∀ η χ : ℝ, ((η, χ) : ℝ × ℝ) ∈ U → eqW g Ω (fun q => cos q.2) H (η, χ)
      = g ^ 2 * (Ω (η, χ) ^ 2 * H (η, χ) ^ 2 * cos χ) := fun η χ hp =>
    eqW_cap g Ω H (sin_pos_of_pos_of_lt_pi (hstrip (η, χ) hp).1 (hstrip (η, χ) hp).2).ne' (Eventually.of_forall fun _ => rfl)
  constructor
  · intro h
    have k0 : ∀ η χ : ℝ, ((η, χ) : ℝ × ℝ) ∈ U → cos χ ≠ 0 → H (η, χ) = 0 := by
      intro η χ hp hc
      have e := h (η, χ) hp
      rw [key η χ hp] at e
      have e1 := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hg)
      have e2 := (mul_eq_zero.mp e1).resolve_right hc
      exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp e2).resolve_left (pow_ne_zero 2 (hΩ0 (η, χ) hp)))
    rintro ⟨η, χ⟩ hp
    by_cases hc : cos χ = 0
    · have hl : ContinuousAt (fun t : ℝ => ((η, t) : ℝ × ℝ)) χ := (line_C η χ).continuousAt
      have cH : ContinuousAt (fun t : ℝ => H (η, t)) χ :=
        ContinuousAt.comp (g := H) (f := fun t : ℝ => ((η, t) : ℝ × ℝ)) (hH.continuousAt (hU.mem_nhds hp)) hl
      refine zero_of_punctured (g := fun t : ℝ => H (η, t)) (a := χ) cH ?_
      have hI : ∀ᶠ t in 𝓝[≠] χ, ((η, t) : ℝ × ℝ) ∈ U := nhdsWithin_le_nhds (hl.eventually (hU.mem_nhds hp))
      filter_upwards [hI, self_mem_nhdsWithin] with t ht hne
      refine k0 η t ht fun h0 => hne ?_
      exact injOn_cos ⟨(hstrip (η, t) ht).1.le, (hstrip (η, t) ht).2.le⟩
        ⟨(hstrip (η, χ) hp).1.le, (hstrip (η, χ) hp).2.le⟩ (h0.trans hc.symm)
    · exact k0 η χ hp hc
  · rintro h ⟨η, χ⟩ hp
    rw [key η χ hp, h (η, χ) hp]
    ring1

/-! ### 2. 真空の値 H = v -/

/-- 計算（中）：H = v（一様）なら E_H = −2Ω²v W² -/
theorem eqH_vev (lam v : ℝ) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eqH lam v Ω W (fun _ => v) p = (-2 * Ω p ^ 2 * v) * W p ^ 2 := by
  have a1 : pE (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pE_const v q
  have a2 : pC (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pC_const v q
  unfold eqH
  rw [a1, a2, pE_const, pC_const]
  try dsimp only
  ring1

/-- 定理（中）：H = v（一様、v ≠ 0）なら E_H = 0 ⇔ W = 0。仮定：Ω ≠ 0 -/
theorem vev_forces_zero (lam v : ℝ) (hv : v ≠ 0) (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hO : Ω p ≠ 0) :
    eqH lam v Ω W (fun _ => v) p = 0 ↔ W p = 0 := by
  rw [eqH_vev]
  constructor
  · intro h
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hO)) hv))
  · intro h
    rw [h]
    ring1

/-- 定理（重）：首 Ω = ℓ/sin χ、W = 0、H = v は、Einstein–Yang–Mills–Higgs の 31 成分をみたす。
    仮定：ℓ, g ≠ 0、ℓ² = 4πG/g²、0 < χ < π。λ, v は任意 -/
theorem neck_higgs_exact (G g lam v l : ℝ) (hg : g ≠ 0) (hl0 : l ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) (η χ : ℝ)
    (h0 : 0 < χ) (h1 : χ < π) : FullEYMH G g lam v (neckO l) (fun _ => 0) (fun _ => v) η χ := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have a1 : pE (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pE_const v q
  have a2 : pC (fun _ : ℝ × ℝ => v) = fun _ => 0 := funext fun q => pC_const v q
  have b1 : pE (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pE_const 0 q
  have b2 : pC (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pC_const 0 q
  refine (higgs_reduction isOpen_strip (fun p hp => (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne') G g lam v l hg hl
    (neckO_C2 l) contDiffOn_const contDiffOn_const
    (fun p hp => div_ne_zero hl0 (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne') (mem_strip h0 h1)).mpr ⟨?_, ?_, ?_⟩
  · unfold eqW
    rw [b1, b2, pE_const, pC_const]
    try dsimp only
    ring1
  · rw [eqH_vev]
    show (-2 * neckO l (η, χ) ^ 2 * v) * (0 : ℝ) ^ 2 = 0
    ring1
  · -- Einstein：Yang–Mills だけの首の残差が 0 で、Higgs の応力も 0
    have hE := (neck_eym l hl0 η χ h0 h1).1
    have hθ : sin (π / 2) ≠ 0 := by
      rw [sin_pi_div_two]
      exact one_ne_zero
    have r := fun i j => ((eymRes_eq isOpen_strip l (W := fun _ => 0) (neckO_C2 l) (mem_strip h0 h1) hs hθ
      (div_ne_zero hl0 hs) i j).symm.trans ((eymRes_zero_iff l (neckO l) (fun _ => 0) (η, χ) (π / 2)).mpr
        (hE (π / 2) hθ) i j))
    have hd : hDen lam v (neckO l (η, χ)) (sin χ) 0 v 0 0 = 0 := by
      unfold hDen pot
      ring1
    unfold RedEinstein
    rw [a1, a2]
    try dsimp only
    rw [hd]
    refine ⟨(r 0 0).trans ?_, (r 0 1).trans ?_, (r 1 1).trans ?_, (r 2 2).trans ?_⟩ <;> ring1

/-! ### 3. 対称な相 H = 0 とポテンシャル -/

/-- 対称な相の宇宙定数 Λ = 8πG·λv⁴/4 = 2πGλv⁴（定義） -/
noncomputable def lamC (G lam v : ℝ) : ℝ := 2 * π * G * lam * v ^ 4

/-- 定理（中）：H = 0 では、Higgs の応力は −(λv⁴/4)g_ij。8πG 倍して左辺に移すと宇宙定数の項 Λg_ij になる -/
theorem symmetric_phase_stress (G lam v : ℝ) (gm gi : Fin 4 → Fin 4 → ℝ) (W u c : ℝ) (i j : Fin 4) :
    8 * π * G * tPhi gm gi lam v W 0 0 0 u c i j = -(lamC G lam v * gm i j) := by
  have hk : ∀ i j, kinT W 0 0 0 u c i j = 0 := by
    intro i j
    rw [kinT_eq]
    fin_cases i <;> fin_cases j
    · show (0 : ℝ) ^ 2 = 0
      ring1
    · show (0 : ℝ) * 0 = 0
      ring1
    · rfl
    · rfl
    · show (0 : ℝ) * 0 = 0
      ring1
    · show (0 : ℝ) ^ 2 = 0
      ring1
    · rfl
    · rfl
    · rfl
    · rfl
    · show W ^ 2 * (0 : ℝ) ^ 2 = 0
      ring1
    · rfl
    · rfl
    · rfl
    · rfl
    · show u ^ 2 * (W ^ 2 * (0 : ℝ) ^ 2) = 0
      ring1
  unfold tPhi pot lamC
  simp only [hk, mul_zero, Finset.sum_const_zero]
  ring1

/-- 定理（中）：対称な相の Einstein 方程式 ⇔ 宇宙定数 Λ のある Einstein–Yang–Mills：G_ij + Λg_ij = 8πG T^YM_ij/g² -/
theorem symmetric_phase_cosmological (G lam v x y : ℝ) (gm gi : Fin 4 → Fin 4 → ℝ) (W u c : ℝ) (i j : Fin 4) :
    x = 8 * π * G * (y + tPhi gm gi lam v W 0 0 0 u c i j) ↔ x + lamC G lam v * gm i j = 8 * π * G * y := by
  have h := symmetric_phase_stress G lam v gm gi W u c i j
  constructor <;> intro k <;> linarith

/-! ### 4. 宇宙定数のある帽子 -/

/-- 定理（重）：対称な相の帽子 W = cos χ、H = 0、Ω = Ω(η) が 31 成分をみたす
    ⇔ Ω′² + Ω² = ℓ² + (Λ/3)Ω⁴ と Ω″ = −Ω + (2Λ/3)Ω³。
    仮定：Ω は開区間 I で C² 級で 0 でない、g ≠ 0、ℓ² = 4πG/g²、0 < χ < π -/
theorem cap_symmetric_iff (G g lam v l : ℝ) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) {a b : ℝ}
    {Om Om1 Om2 : ℝ → ℝ} (h1 : ∀ t ∈ Ioo a b, HasDerivAt Om (Om1 t) t) (h2 : ∀ t ∈ Ioo a b, HasDerivAt Om1 (Om2 t) t)
    (hC : ContDiffOn ℝ 2 Om (Ioo a b)) (hO : ∀ t ∈ Ioo a b, Om t ≠ 0) {η χ : ℝ} (hη : η ∈ Ioo a b)
    (x0 : 0 < χ) (x1 : χ < π) :
    FullEYMH G g lam v (fun p => Om p.1) (fun p => cos p.2) (fun _ => 0) η χ ↔
      (Om1 η ^ 2 + Om η ^ 2 = l ^ 2 + lamC G lam v / 3 * Om η ^ 4 ∧
        Om2 η = -Om η + 2 * lamC G lam v / 3 * Om η ^ 3) := by
  have hUo : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ 0 < p.2 ∧ p.2 < π} :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hp : ((η, χ) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ 0 < p.2 ∧ p.2 < π} := ⟨hη, x0, x1⟩
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi x0 x1).ne'
  have cO : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Om p.1) {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ 0 < p.2 ∧ p.2 < π} :=
    hC.comp contDiff_fst.contDiffOn fun p hq => hq.1
  have cW : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => cos p.2) {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ 0 < p.2 ∧ p.2 < π} :=
    (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  -- 偏微分
  have p1 : ∀ q ∈ {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ 0 < p.2 ∧ p.2 < π}, pE (fun p : ℝ × ℝ => Om p.1) q = Om1 q.1 ∧
      pC (fun p : ℝ × ℝ => Om p.1) q = 0 := fun q hq => partials_of_fst Om (Om1 q.1) q.1 q.2 (h1 q.1 hq.1)
  have e1 : pE (fun p : ℝ × ℝ => Om p.1) =ᶠ[𝓝 (η, χ)] fun q => Om1 q.1 := by
    filter_upwards [hUo.mem_nhds hp] with q hq
    exact (p1 q hq).1
  have e2 : pC (fun p : ℝ × ℝ => Om p.1) =ᶠ[𝓝 (η, χ)] fun _ => 0 := by
    filter_upwards [hUo.mem_nhds hp] with q hq
    exact (p1 q hq).2
  have q1 : pE (fun p : ℝ × ℝ => Om p.1) (η, χ) = Om1 η := (p1 (η, χ) hp).1
  have q2 : pC (fun p : ℝ × ℝ => Om p.1) (η, χ) = 0 := (p1 (η, χ) hp).2
  have q3 : pE (pE fun p : ℝ × ℝ => Om p.1) (η, χ) = Om2 η :=
    (pE_congr e1).trans (partials_of_fst Om1 (Om2 η) η χ (h2 η hη)).1
  have q4 : pE (pC fun p : ℝ × ℝ => Om p.1) (η, χ) = 0 := (pE_congr e2).trans (pE_const 0 _)
  have q5 : pC (pC fun p : ℝ × ℝ => Om p.1) (η, χ) = 0 := (pC_congr e2).trans (pC_const 0 _)
  obtain ⟨-, c6, c7, -, -⟩ := CFT.CapLinear.cap_partials 1 η χ
  have b1 : pE (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pE_const 0 q
  have b2 : pC (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => pC_const 0 q
  have hO0 : Om η ≠ 0 := hO η hη
  have hi : Om η * (Om η)⁻¹ = 1 := mul_inv_cancel₀ hO0
  have hsi : sin χ * (sin χ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hx := sin_sq_add_cos_sq χ
  rw [higgs_reduction hUo (fun p hq => (sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne') G g lam v l hg hl cO cW
    contDiffOn_const (fun p hq => hO p.1 hq.1) hp]
  have hd : hDen lam v (Om η) (sin χ) (cos χ) 0 0 0 = lam * v ^ 4 / 4 := by
    unfold hDen pot
    ring1
  have eW : eqW g (fun p : ℝ × ℝ => Om p.1) (fun p => cos p.2) (fun _ => 0) (η, χ) = 0 := by
    rw [eqW_cap g _ _ hs (Eventually.of_forall fun _ => rfl)]
    show g ^ 2 * (Om η ^ 2 * (0 : ℝ) ^ 2 * cos χ) = 0
    ring1
  have eH : eqH lam v (fun p : ℝ × ℝ => Om p.1) (fun p => cos p.2) (fun _ => 0) (η, χ) = 0 := by
    unfold eqH
    rw [b1, b2, pE_const, pC_const]
    try dsimp only
    ring1
  -- 分子を計算する
  have n00 : num00 l (sin χ) (cos χ) (Om η) (Om1 η) 0 (Om2 η) 0 0 (cos χ) 0 (-sin χ)
      = 3 * (Om η ^ 2 + Om1 η ^ 2 - l ^ 2) := by
    unfold num00
    linear_combination (l ^ 2*(sin χ*(sin χ)⁻¹ + 1)*(cos χ ^ 2*(sin χ)⁻¹ ^ 2 - (sin χ)⁻¹ ^ 2 - 3)) * hsi + (-(sin χ)⁻¹ ^ 2*l ^ 2*(cos χ ^ 2*(sin χ)⁻¹ ^ 2 - (sin χ)⁻¹ ^ 2 - 1)) * hx
  have n01 : num01 l (sin χ) (cos χ) (Om η) (Om1 η) 0 (Om2 η) 0 0 (cos χ) 0 (-sin χ) = 0 := by
    unfold num01
    ring1
  have n11 : num11 l (sin χ) (cos χ) (Om η) (Om1 η) 0 (Om2 η) 0 0 (cos χ) 0 (-sin χ)
      = -2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2 := by
    unfold num11
    linear_combination (-l ^ 2*(sin χ*(sin χ)⁻¹ + 1)*(cos χ ^ 2*(sin χ)⁻¹ ^ 2 - (sin χ)⁻¹ ^ 2 + 1)) * hsi + ((sin χ)⁻¹ ^ 2*l ^ 2*(cos χ ^ 2*(sin χ)⁻¹ ^ 2 - (sin χ)⁻¹ ^ 2 - 1)) * hx
  have n22 : num22 l (sin χ) (cos χ) (Om η) (Om1 η) 0 (Om2 η) 0 0 (cos χ) 0 (-sin χ)
      = sin χ ^ 2 * (-2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2) := by
    unfold num22
    linear_combination (l ^ 2*(cos χ - 1)*(cos χ + 1)*(sin χ*(sin χ)⁻¹ + 1)) * hsi + (-l ^ 2*(cos χ ^ 2*(sin χ)⁻¹ ^ 2 - (sin χ)⁻¹ ^ 2 - 1)) * hx
  have red : RedEinstein G l lam v (fun p : ℝ × ℝ => Om p.1) (fun p => cos p.2) (fun _ => 0) η χ ↔
      (3 * (Om η ^ 2 + Om1 η ^ 2 - l ^ 2) * (Om η)⁻¹ ^ 2 = 8 * π * G * (0 ^ 2 + Om η ^ 2 * (lam * v ^ 4 / 4)) ∧
       (0 : ℝ) * (Om η)⁻¹ ^ 2 = 8 * π * G * (0 * 0) ∧
       (-2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2) * (Om η)⁻¹ ^ 2
          = 8 * π * G * (0 ^ 2 - Om η ^ 2 * (lam * v ^ 4 / 4)) ∧
       sin χ ^ 2 * (-2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2) * (Om η)⁻¹ ^ 2
          = 8 * π * G * (cos χ ^ 2 * 0 ^ 2 - (Om η * sin χ) ^ 2 * (lam * v ^ 4 / 4))) := by
    unfold RedEinstein
    rw [q1, q2, q3, q4, q5, c6, c7, b1, b2]
    try dsimp only
    rw [n00, n01, n11, n22, hd]
  rw [red]
  unfold lamC
  constructor
  · rintro ⟨-, -, r0, -, r1, -⟩
    have k0 : Om1 η ^ 2 + Om η ^ 2 = l ^ 2 + 2 * π * G * lam * v ^ 4 / 3 * Om η ^ 4 := by
      linear_combination (Om η ^ 2 / 3) * r0
        - ((Om η ^ 2 + Om1 η ^ 2 - l ^ 2) * (Om η * (Om η)⁻¹ + 1)) * hi
    refine ⟨k0, ?_⟩
    have k1 : Om η * (Om2 η - (-Om η + 2 * (2 * π * G * lam * v ^ 4) / 3 * Om η ^ 3)) = 0 := by
      linear_combination (-(Om η ^ 2) / 2) * r1 + (1 / 2 : ℝ) * k0
        + ((-2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2) * (Om η * (Om η)⁻¹ + 1) / 2) * hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left hO0)
  · rintro ⟨r0, r1⟩
    have k1 : (-2 * Om η * Om2 η + Om1 η ^ 2 - Om η ^ 2 - l ^ 2) * (Om η)⁻¹ ^ 2
        = 8 * π * G * (0 ^ 2 - Om η ^ 2 * (lam * v ^ 4 / 4)) := by
      linear_combination ((Om η)⁻¹ ^ 2) * r0 - (2 * Om η * (Om η)⁻¹ ^ 2) * r1
        - (2 * π * G * lam * v ^ 4 * Om η ^ 2 * (Om η * (Om η)⁻¹ + 1)) * hi
    refine ⟨eW, eH, ?_, by ring1, k1, ?_⟩
    · linear_combination (3 * (Om η)⁻¹ ^ 2) * r0
        + (2 * π * G * lam * v ^ 4 * Om η ^ 2 * (Om η * (Om η)⁻¹ + 1)) * hi
    · linear_combination (sin χ ^ 2) * k1

/-- 補題（中）：開区間で Om′ = Om1、Om1′ = Om2（連続）なら Om は C² 級 -/
theorem c2_of_derivs {a b : ℝ} {Om Om1 Om2 : ℝ → ℝ} (h1 : ∀ t ∈ Ioo a b, HasDerivAt Om (Om1 t) t)
    (h2 : ∀ t ∈ Ioo a b, HasDerivAt Om1 (Om2 t) t) (hc : ContinuousOn Om2 (Ioo a b)) : ContDiffOn ℝ 2 Om (Ioo a b) := by
  have k1 : ContDiffOn ℝ 1 Om1 (Ioo a b) := by
    have k : ContDiffOn ℝ (0 + 1) Om1 (Ioo a b) := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun t ht => (h2 t ht).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hc.congr fun t ht => (h2 t ht).deriv)⟩
    rwa [zero_add] at k
  have k2 : ContDiffOn ℝ (1 + 1) Om (Ioo a b) := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, k1.congr fun t ht => (h1 t ht).deriv⟩
  rwa [one_add_one_eq_two] at k2

/-- 定理（重）：宇宙定数のある帽子の存在。拘束をみたす初期値 Ω(0) = w0 ≠ 0、Ω′(0) = w1 に対して、0 を含む開区間で
    Ω″ = −Ω + (2Λ/3)Ω³、Ω ≠ 0 の解があり、拘束 Ω′² + Ω² = ℓ² + (Λ/3)Ω⁴ は区間全体で保たれる -/
theorem cap_with_constant_exists (l L w0 w1 : ℝ) (hw : w0 ≠ 0) (hc : w1 ^ 2 + w0 ^ 2 = l ^ 2 + L / 3 * w0 ^ 4) :
    ∃ (a b : ℝ) (Om Om1 : ℝ → ℝ), (0 : ℝ) ∈ Ioo a b ∧ Om 0 = w0 ∧ Om1 0 = w1 ∧
      (∀ t ∈ Ioo a b, HasDerivAt Om (Om1 t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt Om1 (-Om t + 2 * L / 3 * Om t ^ 3) t) ∧
      (∀ t ∈ Ioo a b, Om t ≠ 0) ∧ (∀ t ∈ Ioo a b, Om1 t ^ 2 + Om t ^ 2 = l ^ 2 + L / 3 * Om t ^ 4) := by
  have hv : ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.2, -z.1 + 2 * L / 3 * z.1 ^ 3)) :=
    contDiff_snd.prod (contDiff_fst.neg.add (contDiff_const.mul (contDiff_fst.pow 3)))
  obtain ⟨f, hf0, ε, hε, hf⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiff 0 (x₀ := (w0, w1)) hv
  have d1 : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun s => (f s).1) (f t).2 t := fun t ht =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have d2 : ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun s => (f s).2) (-(f t).1 + 2 * L / 3 * (f t).1 ^ 3) t :=
    fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have m0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have i0 : (f 0).1 = w0 := by rw [hf0]
  have i1 : (f 0).2 = w1 := by rw [hf0]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (f t).1 ≠ 0 :=
    (d1 0 m0).continuousAt.eventually_ne (by show (f 0).1 ≠ 0; rw [i0]; exact hw)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hne.and (Ioo_mem_nhds m0.1 m0.2))
  have e1 := fun t (ht : t ∈ Ioo a b) => d1 t (hsub ht).2
  have e2 := fun t (ht : t ∈ Ioo a b) => d2 t (hsub ht).2
  refine ⟨a, b, fun s => (f s).1, fun s => (f s).2, hab, i0, i1, e1, e2, fun t ht => (hsub ht).1, ?_⟩
  -- 拘束の保存
  have hz : ∀ t : ℝ, a < t → t < b → HasDerivAt (fun s => (f s).2 * (f s).2 + (f s).1 * (f s).1
      - L / 3 * ((f s).1 * (f s).1 * ((f s).1 * (f s).1))) 0 t := by
    intro t ta tb
    have x1 := e1 t ⟨ta, tb⟩
    have x2 := e2 t ⟨ta, tb⟩
    refine (((x2.mul x2).add (x1.mul x1)).sub (((x1.mul x1).mul (x1.mul x1)).const_mul (L / 3))).congr_deriv ?_
    try beta_reduce
    ring1
  intro t ht
  have k : (f t).2 * (f t).2 + (f t).1 * (f t).1 - L / 3 * ((f t).1 * (f t).1 * ((f t).1 * (f t).1))
      = (f 0).2 * (f 0).2 + (f 0).1 * (f 0).1 - L / 3 * ((f 0).1 * (f 0).1 * ((f 0).1 * (f 0).1)) :=
    const_on_interval hz ht hab
  rw [i0, i1] at k
  show (f t).2 ^ 2 + (f t).1 ^ 2 = l ^ 2 + L / 3 * (f t).1 ^ 4
  linear_combination k + hc

/-- XI.7 の見出し（組立て・重）。Einstein–Yang–Mills–Higgs（31 成分、結合 g、ポテンシャル (λ/4)(Φ² − v²)²）について、
    (1) W = cos χ の残差は −E_W = −Ω²(gv)²(H/v)² cos χ（v ≠ 0）。Yang–Mills の方程式をみたすのは H ≡ 0 のときに限る。
    (2) 一様な H = v ≠ 0 は W = 0 を要求する。首 Ω = ℓ/sin χ、W = 0、H = v は 31 成分の厳密な解。
    (3) 対称な相 H ≡ 0 では、ポテンシャル λv⁴/4 が宇宙定数 Λ = 2πGλv⁴ として加わる（G_ij + Λg_ij = 8πG T^YM_ij/g²）。
    (4) そこでは帽子 W = cos χ が残る：Ω(η) について解 ⇔ Ω′² + Ω² = ℓ² + (Λ/3)Ω⁴ かつ Ω″ = −Ω + (2Λ/3)Ω³ で、
        Λ ≥ 0 ならそのような解が、時刻 0 を含む開区間で存在する。
    仮定：g, ℓ ≠ 0、ℓ² = 4πG/g² -/
theorem xi7_headline (G g lam v l : ℝ) (hg : g ≠ 0) (hl0 : l ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2) :
    ((∀ (Ω H : ℝ × ℝ → ℝ) (η χ : ℝ), 0 < χ → χ < π → v ≠ 0 → -eqW g Ω (fun q => cos q.2) H (η, χ)
        = -(Ω (η, χ) ^ 2 * (g * v) ^ 2 * (H (η, χ) / v) ^ 2 * cos χ)) ∧
      ∀ U : Set (ℝ × ℝ), IsOpen U → (∀ p ∈ U, 0 < p.2 ∧ p.2 < π) → ∀ Ω H : ℝ × ℝ → ℝ, (∀ p ∈ U, Ω p ≠ 0) →
        ContinuousOn H U → ((∀ p ∈ U, eqW g Ω (fun q => cos q.2) H p = 0) ↔ ∀ p ∈ U, H p = 0)) ∧
    ((v ≠ 0 → ∀ (Ω W : ℝ × ℝ → ℝ) (p : ℝ × ℝ), Ω p ≠ 0 → (eqH lam v Ω W (fun _ => v) p = 0 ↔ W p = 0)) ∧
      ∀ η χ : ℝ, 0 < χ → χ < π → FullEYMH G g lam v (neckO l) (fun _ => 0) (fun _ => v) η χ) ∧
    (∀ (x y : ℝ) (gm gi : Fin 4 → Fin 4 → ℝ) (W u c : ℝ) (i j : Fin 4),
      x = 8 * π * G * (y + tPhi gm gi lam v W 0 0 0 u c i j) ↔ x + lamC G lam v * gm i j = 8 * π * G * y) ∧
    (0 ≤ lamC G lam v → ∃ (a b : ℝ) (Om Om1 : ℝ → ℝ), (0 : ℝ) ∈ Ioo a b ∧
      (∀ t ∈ Ioo a b, HasDerivAt Om (Om1 t) t ∧ HasDerivAt Om1 (-Om t + 2 * lamC G lam v / 3 * Om t ^ 3) t ∧
        Om t ≠ 0 ∧ Om1 t ^ 2 + Om t ^ 2 = l ^ 2 + lamC G lam v / 3 * Om t ^ 4) ∧
      ∀ η ∈ Ioo a b, ∀ χ : ℝ, 0 < χ → χ < π →
        FullEYMH G g lam v (fun p => Om p.1) (fun p => cos p.2) (fun _ => 0) η χ) := by
  refine ⟨⟨fun Ω H η χ x0 x1 hv => ?_, fun U hU hs Ω H hΩ hH => cap_forces_symmetric hU hs g hg hΩ hH⟩,
    ⟨fun hv Ω W p hO => vev_forces_zero lam v hv Ω W p hO, fun η χ x0 x1 => neck_higgs_exact G g lam v l hg hl0 hl η χ x0 x1⟩,
    fun x y gm gi W u c i j => symmetric_phase_cosmological G lam v x y gm gi W u c i j, fun hL => ?_⟩
  · rw [eqW_cap g Ω H (sin_pos_of_pos_of_lt_pi x0 x1).ne' (Eventually.of_forall fun _ => rfl)]
    have hi : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
    linear_combination (Ω (η, χ) ^ 2 * g ^ 2 * H (η, χ) ^ 2 * cos χ * (v * v⁻¹ + 1)) * hi
  · have hL3 : 0 ≤ lamC G lam v / 3 := by linarith
    have hsq : √(lamC G lam v / 3) * √(lamC G lam v / 3) = lamC G lam v / 3 := Real.mul_self_sqrt hL3
    obtain ⟨a, b, Om, Om1, h0, -, -, h1, h2, h3, h4⟩ :=
      cap_with_constant_exists l (lamC G lam v) l (√(lamC G lam v / 3) * l ^ 2) hl0 (by
        linear_combination (l ^ 4) * hsq)
    refine ⟨a, b, Om, Om1, h0, fun t ht => ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩, fun η hη χ x0 x1 => ?_⟩
    have cO : ContinuousOn Om (Ioo a b) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    have hC := c2_of_derivs h1 h2 (cO.neg.add (continuousOn_const.mul (cO.pow 3)))
    exact (cap_symmetric_iff G g lam v l hg hl h1 h2 hC h3 hη x0 x1).mpr ⟨h4 η hη, rfl⟩

end CFT.HiggsConf
