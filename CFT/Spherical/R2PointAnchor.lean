/-
  命題帳 R2-L11a（2026-12-03）：R2-5 の仮説の「点錨型」への組み替え。

  **監査の結論**。ρ = r 版の対応の鎖
  （`WedgeHorizonDefectTransport` → `WedgeHorizonDefectConstancy`
  → `WedgeHorizonRatioODE`）で「区間上で S = 0」が使われるのは
  正確に 1 箇所だけである：`defect_const_of_source_zero` において、
  固定した u での v 区間 Icc c d の**全点**で S(u, ·) = 0 とし、
  平均値の定理（`const_of_hasDerivAt_zero_Icc`）で D(u, ·) の
  定数性を出すところ。輸送方程式 `defect_hasDerivAt_v` 自体は
  点ごとの主張であり区間を要しない。もう一つの区間は RatioODE 側の
  u 区間（D(·, v) = 0 が切片の全点で要り、比の定数性に積分される）。
  錨の仮説も正確には「一点」ではなく、v₀ 切片上の u 区間全体での
  D(·, v₀) = 0 である。なお r_u·r_v の正の下界はこの鎖の仮説には
  **現れない**（それは S = 0 を「解いた形」で検証する側の条件）。

  **点錨型の最強形（本モジュールで証明）**。
  (i) 一点 (u, v) では、D(u, v) = 0 ⟺ 切片の比
      R(x) = Ω(x, v)/f(r(x, v)) の u 微分が u で 0
      （`ratio_deriv_zero_iff_defect_zero`、HasDerivAt 版
      `ratio_hasDerivAt_zero_iff_defect_zero`、RN 版・Tolman 版）。
      すなわち同時ゼロ点では、対応は「一点での停留」として成り立つ。
  (ii) 同時ゼロ点（D = 0 かつ S = 0）ではさらに ∂_v D = 0、つまり
      D は v 方向にも停留する
      （`defect_hasDerivAt_zero_of_source_zero_point`、C² 版つき）。
  (iii) 区間の必要性：D(u, ·) ≡ 0 が開 v 区間で成り立てば S = 0 が
      その内点で従う（既存 `correspondence_nec_source_zero` の再輸出
      `source_zero_of_defect_zero_on_Ioo`）。よって v 方向へ D = 0 を
      伝播させる結論には、区間型の S = 0 が（一点での D = 0 と合わせて）
      必要十分であり、点だけの仮説では代替できない。抽象的な反例でも
      裏づけられる：D(v) = v²、S(v) = 2v は輸送方程式 D′ = S を
      至るところでみたし S(0) = D(0) = 0 だが、D は 0 の任意の近傍で
      0 でない値を取る（`pointwise_anchor_insufficient`、
      `pointwise_anchor_insufficient_nhds`）。
  (iv) 帽子面上の錨：Tolman 候補 g_T(r) = 1/r については、特性データを
      持つ場では帽子面 v = 0 の全点で D = 0 が**厳密に**成り立つ
      （`defect_tolman_zero_on_cap`。Ω と r の帽子データが同じ
      cos²(u/√2) であることから）。数値診断（r2_numerics.md）で
      D_T ≡ 0 が帽子面でのみ観測されたことの証明版である。
-/
import CFT.Spherical.R2HorizonCorrespondence
import CFT.Spherical.WedgeHorizonDefectSource

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeUniq CFT.WedgeDefectTransport CFT.WedgeHorizonRatioODE
open CFT.RNLogDeriv CFT.RNExtremalZero

namespace CFT.R2PointAnchor

/-- 点錨型の対応（一般の f, g）：一点で D = 0 であることと、切片の比
    Ω/f(r) の u 微分がその点で 0 であることは同値。区間上での対応
    （`wedge_correspondence_of_logDeriv_match`）の 1 点版であり、
    一点のデータから得られるのはこの停留形までである。 -/
theorem ratio_deriv_zero_iff_defect_zero {F : WedgeFields} {g f : ℝ → ℝ}
    {u v : ℝ} {dOm df dr : ℝ}
    (hOm : HasDerivAt (fun u => F.Om u v) dOm u)
    (hr : HasDerivAt (fun u => F.r u v) dr u)
    (hf : HasDerivAt f df (F.r u v))
    (hf0 : f (F.r u v) ≠ 0)
    (hOm0 : F.Om u v ≠ 0)
    (hgf : g (F.r u v) * f (F.r u v) = df) :
    deriv (fun x => F.Om x v / f (F.r x v)) u = 0
      ↔ logDerivDefect F g u v = 0 := by
  have hDuOm : Du F.Om u v = dOm := hOm.deriv
  have hDur : Du F.r u v = dr := hr.deriv
  have hD_expand : logDerivDefect F g u v
      = dOm / F.Om u v - g (F.r u v) * dr := by
    unfold logDerivDefect
    rw [hDuOm, hDur]
  have hD_iff : logDerivDefect F g u v = 0
      ↔ dOm = F.Om u v * (g (F.r u v) * dr) := by
    rw [hD_expand, sub_eq_zero, div_eq_iff hOm0,
      mul_comm (g (F.r u v) * dr)]
  have hN : dOm * f (F.r u v) - F.Om u v * (df * dr)
      = f (F.r u v) * (dOm - F.Om u v * (g (F.r u v) * dr)) := by
    rw [← hgf]
    ring
  have hder := (wedge_ratio_hasDerivAt hOm hr hf hf0).deriv
  rw [hder, hN, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hf0
      · exact hD_iff.mpr (sub_eq_zero.mp h1)
    · exact absurd h (pow_ne_zero 2 hf0)
  · intro h
    left
    have hA := hD_iff.mp h
    rw [hA, sub_self, mul_zero]

/-- 点錨型の対応（HasDerivAt 版）：比 Ω/f(r) が u で停留することと
    D(u, v) = 0 は同値。 -/
theorem ratio_hasDerivAt_zero_iff_defect_zero {F : WedgeFields} {g f : ℝ → ℝ}
    {u v : ℝ} {dOm df dr : ℝ}
    (hOm : HasDerivAt (fun u => F.Om u v) dOm u)
    (hr : HasDerivAt (fun u => F.r u v) dr u)
    (hf : HasDerivAt f df (F.r u v))
    (hf0 : f (F.r u v) ≠ 0)
    (hOm0 : F.Om u v ≠ 0)
    (hgf : g (F.r u v) * f (F.r u v) = df) :
    HasDerivAt (fun x => F.Om x v / f (F.r x v)) 0 u
      ↔ logDerivDefect F g u v = 0 := by
  have hiff := ratio_deriv_zero_iff_defect_zero hOm hr hf hf0 hOm0 hgf
  constructor
  · intro h
    exact hiff.mp h.deriv
  · intro h
    have hder := wedge_ratio_hasDerivAt hOm hr hf hf0
    have hval : (dOm * f (F.r u v) - F.Om u v * (df * dr)) / f (F.r u v) ^ 2
        = 0 := by
      rw [← hder.deriv]
      exact hiff.mpr h
    rwa [hval] at hder

/-- 点錨型の対応（RN 版）：g = rnLogDeriv、f = rnF の場合。
    数値診断で見つかった同時ゼロ点 ≈ (0.857, 0.61)（診断）で
    適用できるのはこの形までである。 -/
theorem rn_ratio_deriv_zero_iff_defect_zero {F : WedgeFields} {rp rm : ℝ}
    {u v : ℝ} {dOm dr : ℝ}
    (hOm : HasDerivAt (fun u => F.Om u v) dOm u)
    (hr : HasDerivAt (fun u => F.r u v) dr u)
    (hOm0 : F.Om u v ≠ 0)
    (hr0 : F.r u v ≠ 0) (hrp : F.r u v ≠ rp) (hrm : F.r u v ≠ rm) :
    deriv (fun x => F.Om x v / rnF rp rm (F.r x v)) u = 0
      ↔ logDerivDefect F (rnLogDeriv rp rm) u v = 0 :=
  ratio_deriv_zero_iff_defect_zero hOm hr
    (rnF_hasDerivAt_logDeriv hr0 hrp hrm)
    (rnF_ne_zero_of_ne hr0 hrp hrm) hOm0 (mul_comm _ _)

/-- Tolman 候補の対数微分 g_T(r) = 1/r（f(r) = r の f′/f）。
    帽子データから決まる候補（土台 FND-136）。 -/
noncomputable def tolmanG (r : ℝ) : ℝ := 1 / r

/-- 点錨型の対応（Tolman 版）：比 Ω/r の u 停留と D_T = 0 は同値。 -/
theorem tolman_ratio_deriv_zero_iff_defect_zero {F : WedgeFields}
    {u v : ℝ} {dOm dr : ℝ}
    (hOm : HasDerivAt (fun u => F.Om u v) dOm u)
    (hr : HasDerivAt (fun u => F.r u v) dr u)
    (hOm0 : F.Om u v ≠ 0) (hr0 : F.r u v ≠ 0) :
    deriv (fun x => F.Om x v / F.r x v) u = 0
      ↔ logDerivDefect F tolmanG u v = 0 := by
  refine ratio_deriv_zero_iff_defect_zero hOm hr (hasDerivAt_id (F.r u v))
    hr0 hOm0 ?_
  show tolmanG (F.r u v) * F.r u v = 1
  unfold tolmanG
  exact one_div_mul_cancel hr0

/-- 同時ゼロ点での v 停留：一点で S = 0 なら、その点で D は
    v 方向に停留する（∂_v D = 0）。輸送方程式の点版そのものであり、
    区間は要らない。 -/
theorem defect_hasDerivAt_zero_of_source_zero_point {F : WedgeFields}
    {g g' : ℝ → ℝ} {u v : ℝ}
    (heq : WedgeEvolutionEqs F)
    (hOm : F.Om u v ≠ 0) (hr : F.r u v ≠ 0)
    (hg : HasDerivAt g (g' (F.r u v)) (F.r u v))
    (hOmu : HasDerivAt (fun v' => Du F.Om u v') (Duv F.Om u v) v)
    (hOmv : HasDerivAt (fun v' => F.Om u v') (Dv F.Om u v) v)
    (hrv : HasDerivAt (fun v' => F.r u v') (Dv F.r u v) v)
    (hru : HasDerivAt (fun v' => Du F.r u v') (Duv F.r u v) v)
    (hS : defectSource F g g' u v = 0) :
    HasDerivAt (fun v' => logDerivDefect F g u v') 0 v := by
  have h := defect_hasDerivAt_v heq hOm hr hg hOmu hOmv hrv hru
  rwa [hS] at h

/-- 同時ゼロ点での v 停留（C² 級の解への適用版）。 -/
theorem defect_hasDerivAt_zero_of_source_zero_point_of_C2 {F : WedgeFields}
    {g g' : ℝ → ℝ} {a b u v : ℝ}
    (heq : WedgeEvolutionEqs F)
    (hOm : F.Om u v ≠ 0) (hr : F.r u v ≠ 0)
    (hg : HasDerivAt g (g' (F.r u v)) (F.r u v))
    (hC2Om : C2On a b F.Om) (hC2r : C2On a b F.r)
    (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) b)
    (hS : defectSource F g g' u v = 0) :
    HasDerivAt (fun v' => logDerivDefect F g u v') 0 v := by
  have h := defect_hasDerivAt_v_of_C2 heq hOm hr hg hC2Om hC2r hu hv
  rwa [hS] at h

/-- 区間の必要性：D(u, ·) ≡ 0 が開 v 区間で成り立てば、S = 0 が
    その内点で従う。すなわち v 方向に D = 0 を伝播させる結論には
    区間型の S = 0 が必要であり、点錨型では代替できない
    （既存 `correspondence_nec_source_zero` の再輸出）。 -/
theorem source_zero_of_defect_zero_on_Ioo {F : WedgeFields} {g g' : ℝ → ℝ}
    {u v : ℝ} {a b : ℝ}
    (hv : v ∈ Ioo a b)
    (heq : WedgeEvolutionEqs F)
    (hOm : F.Om u v ≠ 0) (hr : F.r u v ≠ 0)
    (hg : HasDerivAt g (g' (F.r u v)) (F.r u v))
    (hOmu : HasDerivAt (fun v' => Du F.Om u v') (Duv F.Om u v) v)
    (hOmv : HasDerivAt (fun v' => F.Om u v') (Dv F.Om u v) v)
    (hrv : HasDerivAt (fun v' => F.r u v') (Dv F.r u v) v)
    (hru : HasDerivAt (fun v' => Du F.r u v') (Duv F.r u v) v)
    (hdef : ∀ v' ∈ Ioo a b, logDerivDefect F g u v' = 0) :
    defectSource F g g' u v = 0 :=
  correspondence_nec_source_zero hv heq hOm hr hg hOmu hOmv hrv hru hdef

/-- 点錨では輸送の段は代替できない（抽象反例）：輸送方程式
    D′ = S を至るところでみたし、一点 v₀ で S(v₀) = D(v₀) = 0
    でも、別の点で D ≠ 0 でありうる。D(v) = v²、S(v) = 2v。 -/
theorem pointwise_anchor_insufficient :
    ∃ D S : ℝ → ℝ, ∃ v₀ v₁ : ℝ,
      (∀ v, HasDerivAt D (S v) v) ∧ S v₀ = 0 ∧ D v₀ = 0 ∧ D v₁ ≠ 0 := by
  refine ⟨fun v => v ^ 2, fun v => 2 * v, 0, 1, ?_, by norm_num, by norm_num,
    by norm_num⟩
  intro v
  simpa using hasDerivAt_pow 2 v

/-- 点錨では輸送の段は代替できない（近傍版）：上の反例では、
    D ≠ 0 の点は v₀ の任意の近傍にもある。よって「点での同時ゼロ
    ＋輸送」からは、どんなに小さい区間でも D = 0 は従わない。 -/
theorem pointwise_anchor_insufficient_nhds :
    ∃ D S : ℝ → ℝ, ∃ v₀ : ℝ,
      (∀ v, HasDerivAt D (S v) v) ∧ S v₀ = 0 ∧ D v₀ = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ v₁ : ℝ, |v₁ - v₀| < ε ∧ D v₁ ≠ 0 := by
  refine ⟨fun v => v ^ 2, fun v => 2 * v, 0, ?_, by norm_num, by norm_num, ?_⟩
  · intro v
    simpa using hasDerivAt_pow 2 v
  · intro ε hε
    refine ⟨ε / 2, ?_, ?_⟩
    · rw [sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · exact pow_ne_zero 2 (ne_of_gt (half_pos hε))

/-- 帽子面上の錨（Tolman g）：特性データを持つ場では、帽子面
    v = 0 の**全点**で D_T = 0 が厳密に成り立つ。Ω と r の帽子
    データが同じ関数 cos²(u/√2) で、切片微分も値も一致するため。
    数値診断で D_T ≡ 0 が帽子面でのみ観測されたことの証明版。
    なお帽子面上では S_T = −1/r ≠ 0（角の障害の一般形）なので、
    ここから v 方向への伝播はできない——錨はあっても鎖は進まない。 -/
theorem defect_tolman_zero_on_cap {F : WedgeFields} (hdata : HasWedgeData F)
    (u : ℝ) :
    logDerivDefect F tolmanG u 0 = 0 := by
  have hcapEq : capOm = capR := rfl
  have hsliceOm : (fun u' => F.Om u' 0) = capOm :=
    funext fun u' => (hdata.1 u').2.1
  have hsliceR : (fun u' => F.r u' 0) = capR :=
    funext fun u' => (hdata.1 u').1
  have hDuOm : Du F.Om u 0 = deriv capR u := by
    have h1 : Du F.Om u 0 = deriv capOm u := by
      show deriv (fun u' => F.Om u' 0) u = deriv capOm u
      rw [hsliceOm]
    rw [h1, hcapEq]
  have hDur : Du F.r u 0 = deriv capR u := by
    show deriv (fun u' => F.r u' 0) u = deriv capR u
    rw [hsliceR]
  have hval : F.Om u 0 = F.r u 0 :=
    ((hdata.1 u).2.1).trans ((congrFun hcapEq u).trans ((hdata.1 u).1).symm)
  have hterm : deriv capR u / F.Om u 0 = (1 / F.Om u 0) * deriv capR u := by
    rw [div_eq_mul_inv, one_div, mul_comm]
  unfold logDerivDefect
  unfold tolmanG
  rw [hDuOm, hDur, ← hval, hterm, sub_self]

end CFT.R2PointAnchor
