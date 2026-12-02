import CFT.Junction.E2DiffVolterraB4Lip
import CFT.Junction.E2DiffVolterraB1
import CFT.Junction.E2DiffSystemCoeffCont

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (b) の第3段 (E2-2c-16b-3b-3) (2026-11-23 夜間):
  B4 の導出のうち、FTC による組立て。

  16b-3b-3 [このモジュール]: B4
  (|D_i(u,v)| ≤ ∫₀^u L·W(t,v) dt、L = e2LB4 M m) の導出。
  - `E2DiffVolterraB4Lip` の点ごとの評価 |Du D_i| ≤ L_i·W (i = 0, 1, 2) と
    D(0,v) = 0 (`e2_volterra_res_neck_family`) から、FTC
    (`e2_volterra_ftc_u`) で積分評価へ組み立てる。
  - 可積分性に要る連続性: 係数関数 e2Coeff* と rhsR/rhsW/rhsOm の
    ContinuousOn 補題 (分母 ≠ 0 の集合の上で、fun_prop による) と、
    δ・duδ・dvδ・D の 4 族の (uncurried) 連続性。
    切片への fun_prop の直接適用は、局所の Continuous 仮定を atom として
    拾わないため使えない (プローブで確認)。係数関数ごとの補題に分ける方針。
  - 定数 L0/L1/L2 の数値照合: /tmp/e2_2c16b3b3_check.py
    (300 試行 × 5 組 (M, m)、最悪比 R 0.002・W 0.0053・Om 0.001・ruv 0.0018)。
    rhsR の分解は sympy で記号照合済み。Lean のビルドが本体の証明。
  - 主定理 `e2_volterra_b4` は `e2_volterra_unique` の hB4 と同じ形。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- B4 の定数 L0 の非負性。 -/
theorem e2LB0_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2LB0 M m := by
  unfold e2LB0
  positivity

/-- B4 の定数 L1 の非負性。 -/
theorem e2LB1_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2LB1 M m := by
  unfold e2LB1
  positivity

/-- B4 の定数 L2 の非負性 (e2KRuv の非負性を使う)。 -/
theorem e2LB2_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2LB2 M m := by
  have hK := e2KRuv_nonneg M m hm hM
  unfold e2LB2
  positivity

/-- L_i ≤ L (i = 0, 1, 2)。 -/
theorem e2LB0_le_LB4 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2LB0 M m ≤ e2LB4 M m := by
  unfold e2LB4
  linarith [e2LB1_nonneg M m hm hM, e2LB2_nonneg M m hm hM]

theorem e2LB1_le_LB4 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2LB1 M m ≤ e2LB4 M m := by
  unfold e2LB4
  linarith [e2LB0_nonneg M m hm hM, e2LB2_nonneg M m hm hM]

theorem e2LB2_le_LB4 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2LB2 M m ≤ e2LB4 M m := by
  unfold e2LB4
  linarith [e2LB0_nonneg M m hm hM, e2LB1_nonneg M m hm hM]

/-- 2 変数関数の合成の ContinuousOn (ペアの形)。 -/
theorem e2_continuousOn_c2 {α : Type*} [TopologicalSpace α] {c : ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) s)
    {f g : α → ℝ} {t : Set α} (hf : ContinuousOn f t) (hg : ContinuousOn g t)
    (h : ∀ x ∈ t, (f x, g x) ∈ s) :
    ContinuousOn (fun x => c (f x) (g x)) t :=
  hc.comp (hf.prod hg) h

/-- 3 変数関数の合成の ContinuousOn。 -/
theorem e2_continuousOn_c3 {α : Type*} [TopologicalSpace α] {c : ℝ → ℝ → ℝ → ℝ} {s : Set (ℝ × ℝ × ℝ)}
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => c p.1 p.2.1 p.2.2) s)
    {f g h : α → ℝ} {t : Set α} (hf : ContinuousOn f t) (hg : ContinuousOn g t)
    (hh : ContinuousOn h t)
    (hm : ∀ x ∈ t, (f x, g x, h x) ∈ s) :
    ContinuousOn (fun x => c (f x) (g x) (h x)) t :=
  hc.comp (hf.prod (hg.prod hh)) hm

/-- 4 変数関数の合成の ContinuousOn。 -/
theorem e2_continuousOn_c4 {α : Type*} [TopologicalSpace α] {c : ℝ → ℝ → ℝ → ℝ → ℝ}
    {s : Set (ℝ × ℝ × ℝ × ℝ)}
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      c p.1 p.2.1 p.2.2.1 p.2.2.2) s)
    {f g h i : α → ℝ} {t : Set α} (hf : ContinuousOn f t)
    (hg : ContinuousOn g t) (hh : ContinuousOn h t) (hi : ContinuousOn i t)
    (hm : ∀ x ∈ t, (f x, g x, h x, i x) ∈ s) :
    ContinuousOn (fun x => c (f x) (g x) (h x) (i x)) t :=
  hc.comp (hf.prod (hg.prod (hh.prod hi))) hm

/-- 5 変数関数の合成の ContinuousOn。 -/
theorem e2_continuousOn_c5 {α : Type*} [TopologicalSpace α] {c : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) s)
    {f g h i j : α → ℝ} {t : Set α} (hf : ContinuousOn f t)
    (hg : ContinuousOn g t) (hh : ContinuousOn h t) (hi : ContinuousOn i t)
    (hj : ContinuousOn j t)
    (hm : ∀ x ∈ t, (f x, g x, h x, i x, j x) ∈ s) :
    ContinuousOn (fun x => c (f x) (g x) (h x) (i x) (j x)) t :=
  hc.comp (hf.prod (hg.prod (hh.prod (hi.prod hj)))) hm

/-- 6 変数関数の合成の ContinuousOn。 -/
theorem e2_continuousOn_c6 {α : Type*} [TopologicalSpace α] {c : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hc : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) s)
    {f g h i j k : α → ℝ} {t : Set α} (hf : ContinuousOn f t)
    (hg : ContinuousOn g t) (hh : ContinuousOn h t) (hi : ContinuousOn i t)
    (hj : ContinuousOn j t) (hk : ContinuousOn k t)
    (hm : ∀ x ∈ t, (f x, g x, h x, i x, j x, k x) ∈ s) :
    ContinuousOn (fun x => c (f x) (g x) (h x) (i x) (j x) (k x)) t :=
  hc.comp (hf.prod (hg.prod (hh.prod (hi.prod (hj.prod hk))))) hm

/- ## 係数関数の連続性 (分母 ≠ 0 の集合の上で) -/

theorem e2CoeffR_Om_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffR_Om p.1 p.2) s := by
  unfold e2CoeffR_Om
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffR_W_continuousOn {s : Set (ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => e2CoeffR_W p.1 p.2.1 p.2.2) s := by
  unfold e2CoeffR_W
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffR_ru_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffR_ru p.1 p.2) s := by
  unfold e2CoeffR_ru
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffR_rv_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffR_rv p.1 p.2) s := by
  unfold e2CoeffR_rv
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffR_r_continuousOn {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      e2CoeffR_r p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) s := by
  unfold e2CoeffR_r
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffW_Om_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffW_Om p.1 p.2) s := by
  unfold e2CoeffW_Om
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffW_W_continuousOn {s : Set (ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => e2CoeffW_W p.1 p.2.1 p.2.2) s := by
  unfold e2CoeffW_W
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffW_r_continuousOn {s : Set (ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => e2CoeffW_r p.1 p.2.1 p.2.2) s := by
  unfold e2CoeffW_r
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffOm_Om_continuousOn {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      e2CoeffOm_Om p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) s := by
  unfold e2CoeffOm_Om
  fun_prop (disch := (first
    | exact fun p hp => (hs p hp).1
    | exact fun p hp => (hs p hp).2
    | exact fun p hp => pow_ne_zero _ (hs p hp).1
    | exact fun p hp => pow_ne_zero _ (hs p hp).2
    | norm_num
    | assumption))

theorem e2CoeffOm_Ou_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffOm_Ou p.1 p.2) s := by
  unfold e2CoeffOm_Ou
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffOm_Ov_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffOm_Ov p.1 p.2) s := by
  unfold e2CoeffOm_Ov
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffOm_ruv_continuousOn {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ => e2CoeffOm_ruv p.1 p.2) s := by
  unfold e2CoeffOm_ruv
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffOm_r_continuousOn {s : Set (ℝ × ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2.1 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      e2CoeffOm_r p.1 p.2.1 p.2.2.1 p.2.2.2) s := by
  unfold e2CoeffOm_r
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2CoeffOm_W_continuousOn {s : Set (ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => e2CoeffOm_W p.1 p.2.1 p.2.2) s := by
  unfold e2CoeffOm_W
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

/- ## rhsR/rhsW/rhsOm の連続性 (分母 ≠ 0 の集合の上で) -/

theorem e2_rhsR_continuousOn {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      CFT.Wedge.rhsR p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) s := by
  unfold CFT.Wedge.rhsR
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2_rhsW_continuousOn {s : Set (ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.2.2 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      CFT.Wedge.rhsW p.1 p.2.1 p.2.2) s := by
  unfold CFT.Wedge.rhsW
  fun_prop (disch := (first
    | exact fun p hp => hs p hp
    | exact fun p hp => pow_ne_zero _ (hs p hp)
    | norm_num
    | assumption))

theorem e2_rhsOm_continuousOn {s : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hs : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      CFT.Wedge.rhsOm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) s := by
  unfold CFT.Wedge.rhsOm
  fun_prop (disch := (first
    | exact fun p hp => (hs p hp).1
    | exact fun p hp => (hs p hp).2
    | exact fun p hp => pow_ne_zero _ (hs p hp).1
    | exact fun p hp => pow_ne_zero _ (hs p hp).2
    | norm_num
    | assumption))

/- ## δ・duδ・dvδ・D の 4 族の連続性 -/

/-- δ の uncurried 連続性 (16b-4 の hδ にも使う)。 -/
theorem e2_volterra_delta_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, Continuous (Function.uncurry (e2VolterraDelta F U i)) := by
  obtain ⟨hr, hW, hOmF, -, -, -, -, -, -, -⟩ := hreg
  apply e2_forall_fin_three
  · rw [e2VolterraDelta_zero]
    exact (e2_int_cand_cont hC2 0).sub hr
  · rw [e2VolterraDelta_one]
    exact (e2_int_cand_cont hC2 1).sub hW
  · rw [e2VolterraDelta_two]
    exact (e2_int_cand_cont hC2 2).sub hOmF

/-- duδ の uncurried 連続性 (16b-4 の hdu にも使う)。
    W の Du・Dv の連続性は E2BackgroundC1 から (E2BackgroundReg にはない)。 -/
theorem e2_volterra_deltaU_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, Continuous (Function.uncurry (e2VolterraDeltaU F U i)) := by
  obtain ⟨-, -, hOmF, hDu_r, -, hDu_Om, -, -, -, -⟩ := hreg
  apply e2_forall_fin_three
  · rw [e2VolterraDeltaU_zero]
    exact (hC2 0).cont.sub hDu_r
  · rw [e2VolterraDeltaU_one]
    exact (hC2 1).cont.sub (hC1.2.2.1 1)
  · rw [e2VolterraDeltaU_two]
    exact (hC2 2).cont.sub hDu_Om

/-- dvδ の uncurried 連続性 (16b-4 の hdv にも使う)。 -/
theorem e2_volterra_deltaV_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, Continuous (Function.uncurry (e2VolterraDeltaV F U Uv i)) := by
  obtain ⟨-, -, hOmF, -, hDv_r, -, hDv_Om, -, -, -⟩ := hreg
  apply e2_forall_fin_three
  · rw [e2VolterraDeltaV_zero]
    exact (e2_int_candV_cont hC2 0).sub hDv_r
  · rw [e2VolterraDeltaV_one]
    exact (e2_int_candV_cont hC2 1).sub (hC1.2.2.2 1)
  · rw [e2VolterraDeltaV_two]
    exact (e2_int_candV_cont hC2 2).sub hDv_Om

/-- D の uncurried 連続性 (長方形の上で。16b-4 の hD にも使う)。
    候補の動径・Ω が長方形の上で消えないことを要する。 -/
theorem e2_volterra_res_contOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0) :
    ∀ i, ContinuousOn (Function.uncurry (e2VolterraRes U Uv i))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := by
  apply e2_forall_fin_three
  · rw [e2VolterraRes_zero]
    have hRHS : ContinuousOn (fun p : ℝ × ℝ =>
        CFT.Wedge.rhsR (e2IntCand U 2 p.1 p.2) (e2IntCand U 1 p.1 p.2)
          (U 0 p.1 p.2) (e2IntCandV Uv 0 p.1 p.2) (e2IntCand U 0 p.1 p.2))
        (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
      e2_continuousOn_c5 (t := Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
        (e2_rhsR_continuousOn (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.2 ≠ 0})
          (fun p hp => hp))
        (e2_int_cand_cont hC2 2).continuousOn
        (e2_int_cand_cont hC2 1).continuousOn
        (hC2 0).cont.continuousOn
        (e2_int_candV_cont hC2 0).continuousOn
        (e2_int_cand_cont hC2 0).continuousOn
        (fun p hp => hR p.1 hp.1 p.2 hp.2)
    exact (hC2 0).cont_v.continuousOn.sub hRHS
  · rw [e2VolterraRes_one]
    have hRHS : ContinuousOn (fun p : ℝ × ℝ =>
        CFT.Wedge.rhsW (e2IntCand U 2 p.1 p.2) (e2IntCand U 1 p.1 p.2)
          (e2IntCand U 0 p.1 p.2))
        (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
      e2_continuousOn_c3 (t := Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
        (e2_rhsW_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
          (fun p hp => hp))
        (e2_int_cand_cont hC2 2).continuousOn
        (e2_int_cand_cont hC2 1).continuousOn
        (e2_int_cand_cont hC2 0).continuousOn
        (fun p hp => hR p.1 hp.1 p.2 hp.2)
    exact (hC2 1).cont_v.continuousOn.sub hRHS
  · rw [e2VolterraRes_two]
    have hRHS : ContinuousOn (fun p : ℝ × ℝ =>
        CFT.Wedge.rhsOm (e2IntCand U 2 p.1 p.2) (U 2 p.1 p.2)
          (e2IntCandV Uv 2 p.1 p.2) (Uv 0 p.1 p.2) (e2IntCand U 0 p.1 p.2)
          (e2IntCand U 1 p.1 p.2))
        (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
      e2_continuousOn_c6 (t := Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
        (e2_rhsOm_continuousOn
          (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0})
          (fun p hp => hp))
        (e2_int_cand_cont hC2 2).continuousOn
        (hC2 2).cont.continuousOn
        (e2_int_candV_cont hC2 2).continuousOn
        (hC2 0).cont_v.continuousOn
        (e2_int_cand_cont hC2 0).continuousOn
        (e2_int_cand_cont hC2 1).continuousOn
        (fun p hp => ⟨hOm p.1 hp.1 p.2 hp.2, hR p.1 hp.1 p.2 hp.2⟩)
    exact (hC2 2).cont_v.continuousOn.sub hRHS

/-- W の u 切片の連続性 (B4 の積分の可積分性に使う)。 -/
theorem e2_volterra_W_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    ContinuousOn (fun t => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
      (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) (Icc (0:ℝ) a) := by
  have hδ := e2_volterra_delta_cont hreg hC2
  have hdu := e2_volterra_deltaU_cont hreg hC1 hC2
  have hdv := e2_volterra_deltaV_cont hreg hC1 hC2
  have hD := e2_volterra_res_contOn hreg hC2 hR hOm
  have hslice : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      Continuous (fun t => g t v) :=
    fun g hg => hg.comp (continuous_id.prod_mk continuous_const)
  have hsδ : ∀ i, ContinuousOn (fun t => e2VolterraDelta F U i t v) (Icc (0:ℝ) a) :=
    fun i => (hslice _ (hδ i)).continuousOn
  have hsdu : ∀ i, ContinuousOn (fun t => e2VolterraDeltaU F U i t v) (Icc (0:ℝ) a) :=
    fun i => (hslice _ (hdu i)).continuousOn
  have hsdv : ∀ i, ContinuousOn (fun t => e2VolterraDeltaV F U Uv i t v) (Icc (0:ℝ) a) :=
    fun i => (hslice _ (hdv i)).continuousOn
  have hsD : ∀ i, ContinuousOn (fun t => e2VolterraRes U Uv i t v) (Icc (0:ℝ) a) :=
    fun i => (hD i).comp ((continuous_id.prod_mk continuous_const).continuousOn)
      (fun t ht => ⟨ht, hv⟩)
  unfold e2VolterraW
  simp only [Fin.sum_univ_three]
  apply ContinuousOn.add
  · apply ContinuousOn.add
    · exact ((((hsδ 0).abs.add (hsdu 0).abs).add (hsdv 0).abs).add (hsD 0).abs)
    · exact ((((hsδ 1).abs.add (hsdu 1).abs).add (hsdv 1).abs).add (hsD 1).abs)
  · exact ((((hsδ 2).abs.add (hsdu 2).abs).add (hsdv 2).abs).add (hsD 2).abs)

/- ## 残差の u 微分の明示式の切片の連続性 -/

/-- 行 0 の明示式の u 切片の連続性。 -/
theorem e2_resR_deriv_expr_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0) :
    ContinuousOn (fun t => e2ResRDerivExpr F U Uu Uv t v) (Icc (0:ℝ) a) := by
  obtain ⟨hr, hW, hOmF, hDu_r, hDv_r, -, -, -, hr0, -⟩ := hreg
  have hslice : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      Continuous (fun t => g t v) :=
    fun g hg => hg.comp (continuous_id.prod_mk continuous_const)
  have hcFr : Continuous (fun t => F.r t v) := hslice _ hr
  have hcFW : Continuous (fun t => F.W t v) := hslice _ hW
  have hcFOm : Continuous (fun t => F.Om t v) := hslice _ hOmF
  have hcDur : Continuous (fun t => CFT.Wedge.Du F.r t v) := hslice _ hDu_r
  have hcDvr : Continuous (fun t => CFT.Wedge.Dv F.r t v) := hslice _ hDv_r
  have hcCand : ∀ i, Continuous (fun t => e2IntCand U i t v) :=
    fun i => hslice _ (e2_int_cand_cont hC2 i)
  have hcCandV : ∀ i, Continuous (fun t => e2IntCandV Uv i t v) :=
    fun i => hslice _ (e2_int_candV_cont hC2 i)
  have hcU : ∀ i, Continuous (fun t => U i t v) :=
    fun i => hslice _ (hC2 i).cont
  have hcUu : ∀ i, Continuous (fun t => Uu i t v) :=
    fun i => hslice _ (hC2 i).cont_u
  have hcUv : ∀ i, Continuous (fun t => Uv i t v) :=
    fun i => hslice _ (hC2 i).cont_v
  have dOm : ContinuousOn (fun t => e2CoeffR_Om (F.W t v) (F.r t v)
      - e2CoeffR_Om (e2IntCand U 1 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffR_Om_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcFW.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c2 (e2CoeffR_Om_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcCand 1).continuousOn (hcCand 0).continuousOn
        (fun t ht => hR t ht v hv))
  have dW : ContinuousOn (fun t => e2CoeffR_W (F.Om t v) (F.W t v) (F.r t v)
      - e2CoeffR_W (e2IntCand U 2 t v) (e2IntCand U 1 t v)
        (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c3 (e2CoeffR_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) hcFOm.continuousOn hcFW.continuousOn hcFr.continuousOn
        (fun t _ => hr0 t v))
      (e2_continuousOn_c3 (e2CoeffR_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) (hcCand 2).continuousOn (hcCand 1).continuousOn
        (hcCand 0).continuousOn (fun t ht => hR t ht v hv))
  have dR : ContinuousOn (fun t => e2CoeffR_r (F.Om t v) (F.W t v)
        (CFT.Wedge.Du F.r t v) (CFT.Wedge.Dv F.r t v) (F.r t v)
      - e2CoeffR_r (e2IntCand U 2 t v) (e2IntCand U 1 t v) (U 0 t v)
        (e2IntCandV Uv 0 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c5 (e2CoeffR_r_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.2 ≠ 0}) (fun p hp => hp))
        hcFOm.continuousOn hcFW.continuousOn hcDur.continuousOn
        hcDvr.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c5 (e2CoeffR_r_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.2 ≠ 0}) (fun p hp => hp))
        (hcCand 2).continuousOn (hcCand 1).continuousOn (hcU 0).continuousOn
        (hcCandV 0).continuousOn (hcCand 0).continuousOn (fun t ht => hR t ht v hv))
  have dRu : ContinuousOn (fun t => e2CoeffR_ru (CFT.Wedge.Dv F.r t v) (F.r t v)
      - e2CoeffR_ru (e2IntCandV Uv 0 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffR_ru_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcDvr.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c2 (e2CoeffR_ru_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcCandV 0).continuousOn (hcCand 0).continuousOn
        (fun t ht => hR t ht v hv))
  have dRv : ContinuousOn (fun t => e2CoeffR_rv (CFT.Wedge.Du F.r t v) (F.r t v)
      - e2CoeffR_rv (U 0 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffR_rv_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcDur.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c2 (e2CoeffR_rv_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcU 0).continuousOn (hcCand 0).continuousOn
        (fun t ht => hR t ht v hv))
  unfold e2ResRDerivExpr
  exact ((((dOm.mul (hcU 2).continuousOn).add (dW.mul (hcU 1).continuousOn)).add
    (dR.mul (hcU 0).continuousOn)).add (dRu.mul (hcUu 0).continuousOn)).add
    (dRv.mul (hcUv 0).continuousOn)

/-- 行 1 の明示式の u 切片の連続性。 -/
theorem e2_resW_deriv_expr_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0) :
    ContinuousOn (fun t => e2ResWDerivExpr F U Uu Uv t v) (Icc (0:ℝ) a) := by
  obtain ⟨hr, hW, hOmF, -, -, -, -, -, hr0, -⟩ := hreg
  have hslice : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      Continuous (fun t => g t v) :=
    fun g hg => hg.comp (continuous_id.prod_mk continuous_const)
  have hcFr : Continuous (fun t => F.r t v) := hslice _ hr
  have hcFW : Continuous (fun t => F.W t v) := hslice _ hW
  have hcFOm : Continuous (fun t => F.Om t v) := hslice _ hOmF
  have hcCand : ∀ i, Continuous (fun t => e2IntCand U i t v) :=
    fun i => hslice _ (e2_int_cand_cont hC2 i)
  have hcU : ∀ i, Continuous (fun t => U i t v) :=
    fun i => hslice _ (hC2 i).cont
  have dOm : ContinuousOn (fun t => e2CoeffW_Om (F.W t v) (F.r t v)
      - e2CoeffW_Om (e2IntCand U 1 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffW_Om_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcFW.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c2 (e2CoeffW_Om_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcCand 1).continuousOn (hcCand 0).continuousOn
        (fun t ht => hR t ht v hv))
  have dW : ContinuousOn (fun t => e2CoeffW_W (F.Om t v) (F.W t v) (F.r t v)
      - e2CoeffW_W (e2IntCand U 2 t v) (e2IntCand U 1 t v)
        (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c3 (e2CoeffW_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) hcFOm.continuousOn hcFW.continuousOn hcFr.continuousOn
        (fun t _ => hr0 t v))
      (e2_continuousOn_c3 (e2CoeffW_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) (hcCand 2).continuousOn (hcCand 1).continuousOn
        (hcCand 0).continuousOn (fun t ht => hR t ht v hv))
  have dR : ContinuousOn (fun t => e2CoeffW_r (F.Om t v) (F.W t v) (F.r t v)
      - e2CoeffW_r (e2IntCand U 2 t v) (e2IntCand U 1 t v)
        (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c3 (e2CoeffW_r_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) hcFOm.continuousOn hcFW.continuousOn hcFr.continuousOn
        (fun t _ => hr0 t v))
      (e2_continuousOn_c3 (e2CoeffW_r_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) (hcCand 2).continuousOn (hcCand 1).continuousOn
        (hcCand 0).continuousOn (fun t ht => hR t ht v hv))
  unfold e2ResWDerivExpr
  exact ((dOm.mul (hcU 2).continuousOn).add (dW.mul (hcU 1).continuousOn)).add
    (dR.mul (hcU 0).continuousOn)

/-- 行 2 の明示式の u 切片の連続性。ruv 項の行 0 の和も含む。 -/
theorem e2_resOm_deriv_expr_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0) :
    ContinuousOn (fun t => e2ResOmDerivExpr F U Uu Uv t v) (Icc (0:ℝ) a) := by
  have hreg0 := hreg
  obtain ⟨hr, hW, hOmF, hDu_r, hDv_r, hDu_Om, hDv_Om, hDuv_r, hr0, hOm0⟩ := hreg
  have hslice : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      Continuous (fun t => g t v) :=
    fun g hg => hg.comp (continuous_id.prod_mk continuous_const)
  have hcFr : Continuous (fun t => F.r t v) := hslice _ hr
  have hcFW : Continuous (fun t => F.W t v) := hslice _ hW
  have hcFOm : Continuous (fun t => F.Om t v) := hslice _ hOmF
  have hcDuOm : Continuous (fun t => CFT.Wedge.Du F.Om t v) := hslice _ hDu_Om
  have hcDvOm : Continuous (fun t => CFT.Wedge.Dv F.Om t v) := hslice _ hDv_Om
  have hcDuvr : Continuous (fun t => CFT.Wedge.Duv F.r t v) := hslice _ hDuv_r
  have hcCand : ∀ i, Continuous (fun t => e2IntCand U i t v) :=
    fun i => hslice _ (e2_int_cand_cont hC2 i)
  have hcCandV : ∀ i, Continuous (fun t => e2IntCandV Uv i t v) :=
    fun i => hslice _ (e2_int_candV_cont hC2 i)
  have hcU : ∀ i, Continuous (fun t => U i t v) :=
    fun i => hslice _ (hC2 i).cont
  have hcUu : ∀ i, Continuous (fun t => Uu i t v) :=
    fun i => hslice _ (hC2 i).cont_u
  have hcUv : ∀ i, Continuous (fun t => Uv i t v) :=
    fun i => hslice _ (hC2 i).cont_v
  have dOmOm : ContinuousOn (fun t => e2CoeffOm_Om (F.Om t v)
        (CFT.Wedge.Du F.Om t v) (CFT.Wedge.Dv F.Om t v)
        (CFT.Wedge.Duv F.r t v) (F.r t v) (F.W t v)
      - e2CoeffOm_Om (e2IntCand U 2 t v) (U 2 t v) (e2IntCandV Uv 2 t v)
        (Uv 0 t v) (e2IntCand U 0 t v) (e2IntCand U 1 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c6 (e2CoeffOm_Om_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0})
        (fun p hp => hp))
        hcFOm.continuousOn hcDuOm.continuousOn hcDvOm.continuousOn
        hcDuvr.continuousOn hcFr.continuousOn hcFW.continuousOn
        (fun t _ => ⟨hOm0 t v, hr0 t v⟩))
      (e2_continuousOn_c6 (e2CoeffOm_Om_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0})
        (fun p hp => hp))
        (hcCand 2).continuousOn (hcU 2).continuousOn (hcCandV 2).continuousOn
        (hcUv 0).continuousOn (hcCand 0).continuousOn (hcCand 1).continuousOn
        (fun t ht => ⟨hOm t ht v hv, hR t ht v hv⟩))
  have dOmW : ContinuousOn (fun t => e2CoeffOm_W (F.Om t v) (F.W t v) (F.r t v)
      - e2CoeffOm_W (e2IntCand U 2 t v) (e2IntCand U 1 t v)
        (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c3 (e2CoeffOm_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) hcFOm.continuousOn hcFW.continuousOn hcFr.continuousOn
        (fun t _ => hr0 t v))
      (e2_continuousOn_c3 (e2CoeffOm_W_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp)) (hcCand 2).continuousOn (hcCand 1).continuousOn
        (hcCand 0).continuousOn (fun t ht => hR t ht v hv))
  have dOmr : ContinuousOn (fun t => e2CoeffOm_r (F.Om t v)
        (CFT.Wedge.Duv F.r t v) (F.r t v) (F.W t v)
      - e2CoeffOm_r (e2IntCand U 2 t v) (Uv 0 t v) (e2IntCand U 0 t v)
        (e2IntCand U 1 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c4 (e2CoeffOm_r_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 ≠ 0}) (fun p hp => hp))
        hcFOm.continuousOn hcDuvr.continuousOn hcFr.continuousOn
        hcFW.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c4 (e2CoeffOm_r_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 ≠ 0}) (fun p hp => hp))
        (hcCand 2).continuousOn (hcUv 0).continuousOn (hcCand 0).continuousOn
        (hcCand 1).continuousOn (fun t ht => hR t ht v hv))
  have dOmOu : ContinuousOn (fun t => e2CoeffOm_Ou (CFT.Wedge.Dv F.Om t v)
        (F.Om t v)
      - e2CoeffOm_Ou (e2IntCandV Uv 2 t v) (e2IntCand U 2 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffOm_Ou_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcDvOm.continuousOn hcFOm.continuousOn
        (fun t _ => hOm0 t v))
      (e2_continuousOn_c2 (e2CoeffOm_Ou_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcCandV 2).continuousOn (hcCand 2).continuousOn
        (fun t ht => hOm t ht v hv))
  have dOmOv : ContinuousOn (fun t => e2CoeffOm_Ov (CFT.Wedge.Du F.Om t v)
        (F.Om t v)
      - e2CoeffOm_Ov (U 2 t v) (e2IntCand U 2 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffOm_Ov_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcDuOm.continuousOn hcFOm.continuousOn
        (fun t _ => hOm0 t v))
      (e2_continuousOn_c2 (e2CoeffOm_Ov_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcU 2).continuousOn (hcCand 2).continuousOn
        (fun t ht => hOm t ht v hv))
  have dOmruv : ContinuousOn (fun t => e2CoeffOm_ruv (F.Om t v) (F.r t v)
      - e2CoeffOm_ruv (e2IntCand U 2 t v) (e2IntCand U 0 t v)) (Icc (0:ℝ) a) :=
    ContinuousOn.sub
      (e2_continuousOn_c2 (e2CoeffOm_ruv_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) hcFOm.continuousOn hcFr.continuousOn (fun t _ => hr0 t v))
      (e2_continuousOn_c2 (e2CoeffOm_ruv_continuousOn (s := {p : ℝ × ℝ | p.2 ≠ 0})
        (fun p hp => hp)) (hcCand 2).continuousOn (hcCand 0).continuousOn
        (fun t ht => hR t ht v hv))
  have hrow0 : ContinuousOn (fun t => ∑ j, (e2DiffCoeffA F 0 j t v * U j t v
      + e2DiffCoeffB F 0 j t v * Uu j t v + e2DiffCoeffC F 0 j t v * Uv j t v))
      (Icc (0:ℝ) a) := by
    apply continuousOn_finset_sum
    intro j _
    have hAj : Continuous (fun t => e2DiffCoeffA F 0 j t v) :=
      hslice _ (e2_diff_coeffA_cont hreg0 0 j)
    have hBj : Continuous (fun t => e2DiffCoeffB F 0 j t v) :=
      hslice _ (e2_diff_coeffB_cont hreg0 0 j)
    have hCj : Continuous (fun t => e2DiffCoeffC F 0 j t v) :=
      hslice _ (e2_diff_coeffC_cont hreg0 0 j)
    exact ((hAj.continuousOn.mul (hcU j).continuousOn).add
      (hBj.continuousOn.mul (hcUu j).continuousOn)).add
      (hCj.continuousOn.mul (hcUv j).continuousOn)
  unfold e2ResOmDerivExpr
  exact (((((dOmOm.mul (hcU 2).continuousOn).add (dOmW.mul (hcU 1).continuousOn)).add
    (dOmr.mul (hcU 0).continuousOn)).add (dOmOu.mul (hcUu 2).continuousOn)).add
    (dOmOv.mul (hcUv 2).continuousOn)).add (dOmruv.mul hrow0)

/- ## 残差の u 微分 (HasDerivAt) -/

/-- 行 0 の残差の u 微分は明示式に等しい。 -/
theorem e2_volterra_resR_hasDerivAt_u {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) :
    HasDerivAt (fun t => e2ResR U Uv t v) (e2ResRDerivExpr F U Uu Uv u v) u := by
  have h1 : HasDerivAt (fun t => Uv 0 t v) (Uuv 0 u v) u := (hC2 0).deriv_uv_u u v
  have h2 := e2_rhsR_chain_hasDerivAt
    (a := fun t => e2IntCand U 2 t v) (b := fun t => e2IntCand U 1 t v)
    (c := fun t => U 0 t v) (d := fun t => e2IntCandV Uv 0 t v)
    (e := fun t => e2IntCand U 0 t v)
    (e2_int_cand_hasDerivAt_u hC2 2 u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 1 u v).differentiableAt
    ((hC2 0).deriv_u u v).differentiableAt
    (e2_int_candV_hasDerivAt_u hC2 0 u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 0 u v).differentiableAt hR
  have hdiff : DifferentiableAt ℝ (fun t => e2ResR U Uv t v) u := by
    have hfun : (fun t => e2ResR U Uv t v)
        = fun t => Uv 0 t v - CFT.Wedge.rhsR (e2IntCand U 2 t v)
            (e2IntCand U 1 t v) (U 0 t v) (e2IntCandV Uv 0 t v)
            (e2IntCand U 0 t v) :=
      funext fun t => rfl
    rw [hfun]
    exact (h1.sub h2).differentiableAt
  have h := hdiff.hasDerivAt
  rw [e2_resR_deriv_eq_expr hC2 hSys hu hv hR] at h
  exact h

/-- 行 1 の残差の u 微分は明示式に等しい。 -/
theorem e2_volterra_resW_hasDerivAt_u {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) :
    HasDerivAt (fun t => e2ResW U Uv t v) (e2ResWDerivExpr F U Uu Uv u v) u := by
  have h1 : HasDerivAt (fun t => Uv 1 t v) (Uuv 1 u v) u := (hC2 1).deriv_uv_u u v
  have h2 := e2_rhsW_chain_hasDerivAt
    (a := fun t => e2IntCand U 2 t v) (b := fun t => e2IntCand U 1 t v)
    (c := fun t => e2IntCand U 0 t v)
    (e2_int_cand_hasDerivAt_u hC2 2 u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 1 u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 0 u v).differentiableAt hR
  have hdiff : DifferentiableAt ℝ (fun t => e2ResW U Uv t v) u := by
    have hfun : (fun t => e2ResW U Uv t v)
        = fun t => Uv 1 t v - CFT.Wedge.rhsW (e2IntCand U 2 t v)
            (e2IntCand U 1 t v) (e2IntCand U 0 t v) :=
      funext fun t => rfl
    rw [hfun]
    exact (h1.sub h2).differentiableAt
  have h := hdiff.hasDerivAt
  rw [e2_resW_deriv_eq_expr hC2 hSys hu hv hR] at h
  exact h

/-- 行 2 の残差の u 微分は明示式に等しい。 -/
theorem e2_volterra_resOm_hasDerivAt_u {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) (hOm : e2IntCand U 2 u v ≠ 0) :
    HasDerivAt (fun t => e2ResOm U Uv t v) (e2ResOmDerivExpr F U Uu Uv u v) u := by
  have h1 : HasDerivAt (fun t => Uv 2 t v) (Uuv 2 u v) u := (hC2 2).deriv_uv_u u v
  have h2 := e2_rhsOm_chain_hasDerivAt
    (a := fun t => e2IntCand U 2 t v) (b := fun t => U 2 t v)
    (c := fun t => e2IntCandV Uv 2 t v) (d := fun t => Uv 0 t v)
    (e := fun t => e2IntCand U 0 t v) (f := fun t => e2IntCand U 1 t v)
    (e2_int_cand_hasDerivAt_u hC2 2 u v).differentiableAt
    ((hC2 2).deriv_u u v).differentiableAt
    (e2_int_candV_hasDerivAt_u hC2 2 u v).differentiableAt
    ((hC2 0).deriv_uv_u u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 0 u v).differentiableAt
    (e2_int_cand_hasDerivAt_u hC2 1 u v).differentiableAt hOm hR
  have hdiff : DifferentiableAt ℝ (fun t => e2ResOm U Uv t v) u := by
    have hfun : (fun t => e2ResOm U Uv t v)
        = fun t => Uv 2 t v - CFT.Wedge.rhsOm (e2IntCand U 2 t v) (U 2 t v)
            (e2IntCandV Uv 2 t v) (Uv 0 t v) (e2IntCand U 0 t v)
            (e2IntCand U 1 t v) :=
      funext fun t => rfl
    rw [hfun]
    exact (h1.sub h2).differentiableAt
  have h := hdiff.hasDerivAt
  rw [e2_resOm_deriv_eq_expr hC2 hSys hu hv hR hOm] at h
  exact h

/- ## 行別 B4 と主定理 -/

/-- 行 0 の B4 評価：|D_r| ≤ ∫₀ᵘ L4·W。 -/
theorem e2_volterra_b4_R {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2VolterraRes U Uv 0 u v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraRes U Uv 0 t v) 0 = 0 := hNeck v hv 0
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraRes U Uv 0 t' v)
      (e2ResRDerivExpr F U Uu Uv t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_resR_hasDerivAt_u hC2 hSys ⟨ht.1, le_trans ht.2 hu.2⟩ hv
      (hR t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
  have hint : IntervalIntegrable (fun t => e2ResRDerivExpr F U Uu Uv t v)
      volume 0 u :=
    ((e2_resR_deriv_expr_continuousOn hreg hC2 hv hR).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hintAbs : IntervalIntegrable (fun t => |e2ResRDerivExpr F U Uu Uv t v|)
      volume 0 u :=
    hint.abs
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
        (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
        (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.const_mul
    exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |e2ResRDerivExpr F U Uu Uv t v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
    apply intervalIntegral.integral_mono_on hu0 hintAbs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    calc |e2ResRDerivExpr F U Uu Uv t v|
        ≤ e2LB0 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          e2_resR_deriv_abs_le hB htIcc hv
      _ ≤ e2LB4 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          mul_le_mul_of_nonneg_right (e2LB0_le_LB4 M m hB.1 hB.2.1) (e2VolterraW_nonneg t v)
  exact le_trans hftc hle

/-- 行 1 の B4 評価：|D_W| ≤ ∫₀ᵘ L4·W。 -/
theorem e2_volterra_b4_W {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2VolterraRes U Uv 1 u v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraRes U Uv 1 t v) 0 = 0 := hNeck v hv 1
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraRes U Uv 1 t' v)
      (e2ResWDerivExpr F U Uu Uv t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_resW_hasDerivAt_u hC2 hSys ⟨ht.1, le_trans ht.2 hu.2⟩ hv
      (hR t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
  have hint : IntervalIntegrable (fun t => e2ResWDerivExpr F U Uu Uv t v)
      volume 0 u :=
    ((e2_resW_deriv_expr_continuousOn hreg hC2 hv hR).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hintAbs : IntervalIntegrable (fun t => |e2ResWDerivExpr F U Uu Uv t v|)
      volume 0 u :=
    hint.abs
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
        (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
        (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.const_mul
    exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |e2ResWDerivExpr F U Uu Uv t v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
    apply intervalIntegral.integral_mono_on hu0 hintAbs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    calc |e2ResWDerivExpr F U Uu Uv t v|
        ≤ e2LB1 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          e2_resW_deriv_abs_le hB htIcc hv
      _ ≤ e2LB4 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          mul_le_mul_of_nonneg_right (e2LB1_le_LB4 M m hB.1 hB.2.1) (e2VolterraW_nonneg t v)
  exact le_trans hftc hle

/-- 行 2 の B4 評価：|D_Ω| ≤ ∫₀ᵘ L4·W。 -/
theorem e2_volterra_b4_Om {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2VolterraRes U Uv 2 u v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraRes U Uv 2 t v) 0 = 0 := hNeck v hv 2
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraRes U Uv 2 t' v)
      (e2ResOmDerivExpr F U Uu Uv t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_resOm_hasDerivAt_u hC2 hSys ⟨ht.1, le_trans ht.2 hu.2⟩ hv
      (hR t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
      (hOm t ⟨ht.1, le_trans ht.2 hu.2⟩ v hv)
  have hint : IntervalIntegrable (fun t => e2ResOmDerivExpr F U Uu Uv t v)
      volume 0 u :=
    ((e2_resOm_deriv_expr_continuousOn hreg hC2 hv hR hOm).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hintAbs : IntervalIntegrable (fun t => |e2ResOmDerivExpr F U Uu Uv t v|)
      volume 0 u :=
    hint.abs
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
        (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
        (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.const_mul
    exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
      (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |e2ResOmDerivExpr F U Uu Uv t v|
      ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v := by
    apply intervalIntegral.integral_mono_on hu0 hintAbs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    calc |e2ResOmDerivExpr F U Uu Uv t v|
        ≤ e2LB2 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          e2_resOm_deriv_abs_le hB hEv hSys htIcc hv
      _ ≤ e2LB4 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v :=
          mul_le_mul_of_nonneg_right (e2LB2_le_LB4 M m hB.1 hB.2.1) (e2VolterraW_nonneg t v)
  exact le_trans hftc hle

/-- B4 主定理：`e2_volterra_unique` の hB4 と同じ形。
    残差の各成分は neck (u = 0) で消え、u 方向の微分が L4·W で抑えられるので、
    基本定理 (FTC) から |D_i| ≤ ∫₀ᵘ L4·W が従う。 -/
theorem e2_volterra_b4 {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraRes U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
            (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
            (e2VolterraRes U Uv) t v := by
  have hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0 :=
    fun v _ i => e2_volterra_res_neck_family hEv hData hSo hCommOm hC2 hV0 v i
  apply e2_forall_fin_three
  · intro u hu v hv
    exact e2_volterra_b4_R hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_W hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_Om hreg hC1 hC2 hB hEv hSys hR hOm hNeck hu hv
