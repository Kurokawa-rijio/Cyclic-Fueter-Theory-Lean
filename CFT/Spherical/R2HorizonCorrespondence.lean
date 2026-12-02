/-
  命題帳 R2（2026-11-24、GQFR 回）：地平線の分類の「対応仮説」
  Ω(u, v) = c · f(ρ(u)) の証明への段。

  **仮説の特定**。対応仮説の正確な出所は命題集 `LEAN_GAP_TREES.md` 12-8 (b)
  であり、ツリー内では次の形で固定されている（`WedgeHorizonClassification`
  の冒頭、`WedgeHorizonCorrespondence` の構造体 `HorizonCorrespondence`）：
  固定した v でのヌル切片上で、くさび解の共形因子 Ω が RN の計量関数
  f(r) = (r − r₊)(r − r₋)/r²（`rnF rp rm`）の正の定数倍・再パラメータ化に
  等しい：Ω(u, v) = c · f(ρ(u))、c > 0、ρ(u₀) = r₊、ρ′(u₀) ≠ 0。
  分類表（単純ゼロ ⟺ 有限温度・有限の喉、二重ゼロ ⟺ 極端・T = 0・無限の喉・
  AdS₂ × S²）はこの仮説の**もとで**既に閉じている。残っていたのは仮説
  そのものの証明である。

  **この段で閉じた範囲**。
  (1) v 依存性の切り分け（抽象部）：対応が各切片で別々の定数 c(v) を持つ
      だけでは Ω の v 非依存性は従わない（反例 `slice_counterexample` /
      `no_global_form_counterexample`：Ω(u, v) = (1 + v)·u は切片ごとに
      対応の形を持つが、v に依らない (c, ρ) の組では書けない）。
      一方、同じ ρ を共有し、錨となる一点 u₀（f(ρ(u₀)) ≠ 0）で Ω(u₀, ·) が
      v に依らなければ、c(v) は定数になり大域形が従う
      （`c_const_of_anchor`・`global_corr_of_slice_corr_anchor`）。
      また Ω 自体が v に依らなければ、一切片での対応は同じ (c, ρ) で
      全切片に移る（`corr_all_v_of_v_indep`）。
  (2) 定数 c の同定：f(ρ(u)) ≠ 0 の点では c = Ω(u, v)/f(ρ(u)) と一意に
      決まる（`c_eq_ratio_of_corr`・`corr_c_eq_ratio`）。区間版（存在定理が
      与える c）でも、Ω と f(r) がともに正になる一点があれば c > 0 が
      従う（`c_pos_of_eq_on_Icc`・`correspondence_on_Icc_of_source_zero_rn_pos`）。
  (3) ρ = r 版の区間上での対応（RN）：既存の欠陥輸送の鎖
      （輸送方程式 D_v = S、`WedgeHorizonDefectTransport`／S = 0 なら D は
      v 方向に定数、`WedgeHorizonDefectConstancy`）を組み立て、S = 0 と
      一点 v₀ での D = 0 から、区間上で Ω(u, v) = c · rnF(r(u, v)) を得る
      （`correspondence_on_Icc_of_source_zero_rn`、足場定理の再輸出＋c > 0 版）。
      これは対応仮説の ρ = r・固定 v・地平線を含まない区間での形である。
  (4) 角の障害の定式化：角 (0, 0) では S = −1 ≠ 0（`WedgeHorizonDefectCorner`）
      なので、(3) の仮定「v 区間上で S = 0」は u = 0 の切片では角を含む
      区間に取れない（`source_zero_impossible_at_corner`）。対応は角から
      離れた領域でのみ確立しうる。
  (5) ゼロ集合と符号の精密化：ρ(u) ≠ 0 のもとで Ω(u, v) = 0 ⟺ ρ(u) ∈
      {r₊, r₋}（`corr_zero_iff_rho_eq`）。極端版では対応のもとで Ω ≥ 0
      （`corr_extremal_nonneg`）、非極端では ρ(u) > r₊ で Ω > 0、二つの
      地平線の間で Ω < 0（`corr_pos_of_rho_gt`・`corr_neg_of_rho_between`）。

  **残り（正直な限定）**。
  * (3) の仮定（S = 0 の v 区間、D = 0 の一点、r_u·r_v の正の下界、
    Ω 項の下界など）を実際のくさび解（4-17 の局所解とその延長）の
    データから検証することは未完。S = 0 の一点の構成は
    `WedgeHorizonDefectZeroPoint` で「左端の負値＋地平線での発散」という
    検証可能な条件に帰着済みだが、その条件自体の検証が残る。
  * 一般の ρ(u)（ρ ≠ r）の構成は未完：ここで得たのは ρ = r 版のみ。
  * v に依らない大域形 Ω(u, v) = c·f(ρ(u))（全 v で同一の c, ρ）は、
    (1) の錨条件を実際の解で満たすことが別途必要であり、無条件には
    成り立たない（反例参照）。地平線そのもの（Ω = 0 の点）を含む区間への
    延長も、比が特異になるため別段が必要。

  関係式の照合（sympy、2026-11-24）：f = (r−r₊)(r−r₋)/r² について
  f′/f = 1/(r−r₊) + 1/(r−r₋) − 2/r、標準形 f = 1 − (r₊+r₋)/r + r₊r₋/r²、
  極端版の係数 c(r) = 2/r² − g′ + g/r = 2(r² + r·r₊ − r₊²)/(r²(r−r₊)²)、
  角での S の第 1 括弧 = −1 をすべて恒等式として確認した。
-/
import CFT.Spherical.WedgeHorizonCorrespondence
import CFT.Spherical.WedgeHorizonDefectConstancy
import CFT.Spherical.WedgeHorizonDefectCorner
import CFT.Spherical.WedgeHorizonRApproach

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeHorizonCorr CFT.RNExtremalZero
open CFT.WedgeDefectTransport CFT.WedgeDefectCorner CFT.RNLogDeriv

namespace CFT.R2

/-! ## 1. v 依存性の切り分け（抽象部：f は一般の関数） -/

section Abstract

variable {Om : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {ρ : ℝ → ℝ}

/-- 同じ切片・同じ ρ に対する二つの表示の定数は、f(ρ(u)) ≠ 0 の点が
    一つあれば一致する（c の一意性）。 -/
theorem c_unique_of_corr {v : ℝ} {c₁ c₂ : ℝ}
    (h₁ : ∀ u, Om u v = c₁ * f (ρ u)) (h₂ : ∀ u, Om u v = c₂ * f (ρ u))
    {u : ℝ} (hu : f (ρ u) ≠ 0) : c₁ = c₂ := by
  have h := h₁ u
  rw [h₂ u] at h
  exact (mul_right_cancel₀ hu h).symm

/-- c の同定：f(ρ(u)) ≠ 0 の点では c = Ω(u, v)/f(ρ(u))。 -/
theorem c_eq_ratio_of_corr {v : ℝ} {c : ℝ}
    (h : ∀ u, Om u v = c * f (ρ u)) {u : ℝ} (hu : f (ρ u) ≠ 0) :
    c = Om u v / f (ρ u) := by
  rw [h u]
  exact (mul_div_cancel_right₀ c hu).symm

/-- 同じ (c, ρ) が二つの切片で成り立てば、その二切片の間で Ω は
    v に依らない。 -/
theorem corr_v_indep_of_same {v₁ v₂ : ℝ} {c : ℝ}
    (h₁ : ∀ u, Om u v₁ = c * f (ρ u)) (h₂ : ∀ u, Om u v₂ = c * f (ρ u)) :
    ∀ u, Om u v₁ = Om u v₂ := by
  intro u
  rw [h₁ u, h₂ u]

/-- Ω が v に依らなければ、一切片での対応は同じ (c, ρ) で全切片に移る。 -/
theorem corr_all_v_of_v_indep {v₀ : ℝ} {c : ℝ}
    (hin : ∀ u v₁ v₂, Om u v₁ = Om u v₂)
    (h : ∀ u, Om u v₀ = c * f (ρ u)) :
    ∀ v, ∀ u, Om u v = c * f (ρ u) := by
  intro v u
  rw [hin u v v₀]
  exact h u

/-- 切片ごとの定数の一意性（錨）：各切片で Ω(u, v) = cv(v)·F(u) と書け、
    F(u₀) ≠ 0 で、錨の点 u₀ での値が v に依らなければ、cv は定数。 -/
theorem c_const_of_anchor {F : ℝ → ℝ} {cv : ℝ → ℝ} {u₀ : ℝ}
    (hcorr : ∀ v, ∀ u, Om u v = cv v * F u)
    (hF : F u₀ ≠ 0) (hanchor : ∀ v₁ v₂, Om u₀ v₁ = Om u₀ v₂) :
    ∀ v₁ v₂, cv v₁ = cv v₂ := by
  intro v₁ v₂
  have h1 := hcorr v₁ u₀
  have h2 := hcorr v₂ u₀
  have h : cv v₁ * F u₀ = cv v₂ * F u₀ := by
    rw [← h1, ← h2]
    exact hanchor v₁ v₂
  exact mul_right_cancel₀ hF h

/-- 大域形：切片ごとの対応＋錨条件から、v に依らない一つの c で
    Ω(u, v) = c·F(u) が全切片で成り立つ。 -/
theorem global_corr_of_slice_corr_anchor {F : ℝ → ℝ} {cv : ℝ → ℝ} {u₀ : ℝ}
    (hcorr : ∀ v, ∀ u, Om u v = cv v * F u)
    (hF : F u₀ ≠ 0) (hanchor : ∀ v₁ v₂, Om u₀ v₁ = Om u₀ v₂) :
    ∃ c : ℝ, ∀ v, ∀ u, Om u v = c * F u := by
  refine ⟨cv 0, fun v u => ?_⟩
  have hc : cv v = cv 0 := c_const_of_anchor hcorr hF hanchor v 0
  rw [hcorr v u, hc]

/-- 反例（切片形）：Ω(u, v) = (1 + v)·u は、v > −1 の各切片では
    f = id、ρ = id、c = 1 + v として対応の形を持つ。 -/
theorem slice_counterexample :
    ∀ v : ℝ, -1 < v → ∀ u : ℝ,
      (fun u' v' => (1 + v') * u') u v
        = (1 + v) * (fun x : ℝ => x) ((fun u' : ℝ => u') u) := by
  intro v _ u
  rfl

/-- 反例（大域形の否定）：Ω(u, v) = (1 + v)·u は、v に依らない
    (c, σ)（σ = f ∘ ρ の合成を一つの関数と見たもの）では書けない。
    すなわち「各切片で対応の形」だけからは大域の対応仮説は従わない。 -/
theorem no_global_form_counterexample :
    ¬ ∃ c : ℝ, ∃ σ : ℝ → ℝ, ∀ u v : ℝ, (1 + v) * u = c * σ u := by
  rintro ⟨c, σ, h⟩
  have h0 := h 1 0
  have h1 := h 1 1
  norm_num at h0 h1
  linarith

end Abstract

/-! ## 2. RN の f のゼロ集合と、対応のもとでのゼロ・符号 -/

/-- r ≠ 0 のもとで rnF のゼロはちょうど二つの地平線。 -/
theorem rnF_eq_zero_iff {rp rm r : ℝ} (hr : r ≠ 0) :
    rnF rp rm r = 0 ↔ r = rp ∨ r = rm := by
  unfold rnF
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact absurd h (pow_ne_zero 2 hr)
  · intro h
    rcases h with rfl | rfl
    · simp
    · simp

/-- 対応のもとでのゼロ集合の精密化：ρ(u) ≠ 0 なら
    Ω(u, v) = 0 ⟺ ρ(u) ∈ {r₊, r₋}。 -/
theorem corr_zero_iff_rho_eq {Om : ℝ → ℝ → ℝ} {v rp rm : ℝ}
    (H : HorizonCorrespondence Om v rp rm) {u : ℝ} (hu : H.ρ u ≠ 0) :
    Om u v = 0 ↔ H.ρ u = rp ∨ H.ρ u = rm :=
  (corr_zero_iff H u).trans (rnF_eq_zero_iff hu)

/-- 対応のもとでの c の同定（RN 版）。 -/
theorem corr_c_eq_ratio {Om : ℝ → ℝ → ℝ} {v rp rm : ℝ}
    (H : HorizonCorrespondence Om v rp rm) {u : ℝ}
    (hu : rnF rp rm (H.ρ u) ≠ 0) :
    H.c = Om u v / rnF rp rm (H.ρ u) := by
  rw [H.hcorr u]
  exact (mul_div_cancel_right₀ H.c hu).symm

/-- 極端版：対応のもとでは Ω は切片上で非負（f = (r − r₊)²/r² ≥ 0）。 -/
theorem corr_extremal_nonneg {Om : ℝ → ℝ → ℝ} {v rp : ℝ}
    (H : HorizonCorrespondence Om v rp rp) (u : ℝ) :
    0 ≤ Om u v := by
  rw [H.hcorr u]
  exact mul_nonneg (le_of_lt H.hc) (rnF_extremal_nonneg rp (H.ρ u))

/-- 非極端・外側：ρ(u) > r₊ なら Ω(u, v) > 0。 -/
theorem corr_pos_of_rho_gt {Om : ℝ → ℝ → ℝ} {v rp rm : ℝ}
    (H : HorizonCorrespondence Om v rp rm)
    (hrp : 0 < rp) (hrm : rm < rp) {u : ℝ} (hu : rp < H.ρ u) :
    0 < Om u v := by
  rw [H.hcorr u]
  exact mul_pos H.hc
    (CFT.WedgeHorizonRApproach.rnF_pos_of_gt hrp hrm hu)

/-- 非極端・内側：r₋ < ρ(u) < r₊ なら Ω(u, v) < 0。 -/
theorem corr_neg_of_rho_between {Om : ℝ → ℝ → ℝ} {v rp rm : ℝ}
    (H : HorizonCorrespondence Om v rp rm)
    {u : ℝ} (hr : 0 < H.ρ u) (hrm : rm < H.ρ u) (hrp : H.ρ u < rp) :
    Om u v < 0 := by
  rw [H.hcorr u]
  exact mul_neg_of_pos_of_neg H.hc
    (CFT.WedgeHorizonRApproach.rnF_neg_of_between hr hrm hrp)

/-! ## 3. 区間版：c の符号と、欠陥輸送からの ρ = r 版の対応 -/

/-- 区間版の c の符号：区間上で Ω = c·G と書け、Ω と G がともに正に
    なる一点があれば c > 0。 -/
theorem c_pos_of_eq_on_Icc {Om G : ℝ → ℝ} {a b : ℝ} {c : ℝ}
    (h : ∀ x ∈ Icc a b, Om x = c * G x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hOm : 0 < Om x₀) (hG : 0 < G x₀) :
    0 < c := by
  have hx := h x₀ hx₀
  rw [hx] at hOm
  exact (mul_pos_iff_of_pos_right hG).mp hOm

/-- ρ = r 版の対応（RN、区間上）：欠陥 D の輸送（D_v = S）のもとで、
    S = 0 の v 区間と一点 v₀ での D = 0 から、固定した切片 v 上の
    u 区間全体で Ω(u, v) = c · rnF(r(u, v))。
    足場 `CFT.WedgeDefectConstancy.wedge_correspondence_of_source_zero_rn`
    の R2 への再輸出。仮定は地平線を含まない区間（Ω ≠ 0、r ∉ {0, r₊, r₋}）
    での形であることに注意。 -/
theorem correspondence_on_Icc_of_source_zero_rn {F : WedgeFields} {rp rm : ℝ}
    {a b c d : ℝ} {v v₀ : ℝ}
    (htrans : ∀ x ∈ Icc a b, ∀ v' ∈ Icc c d,
      HasDerivAt (fun v'' => logDerivDefect F (rnLogDeriv rp rm) x v'')
        (defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) x v') v')
    (hS : ∀ x ∈ Icc a b, ∀ v' ∈ Icc c d,
      defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) x v' = 0)
    (hv₀ : v₀ ∈ Icc c d)
    (hD₀ : ∀ x ∈ Icc a b, logDerivDefect F (rnLogDeriv rp rm) x v₀ = 0)
    (hv : v ∈ Icc c d)
    (hcont : ContinuousOn (fun x => F.Om x v / rnF rp rm (F.r x v)) (Icc a b))
    (hOm : ∀ x ∈ Icc a b, ∃ dOm, HasDerivAt (fun u => F.Om u v) dOm x)
    (hr : ∀ x ∈ Icc a b, ∃ dr, HasDerivAt (fun u => F.r u v) dr x)
    (hrne : ∀ x ∈ Icc a b, F.r x v ≠ 0 ∧ F.r x v ≠ rp ∧ F.r x v ≠ rm)
    (hOm0 : ∀ x ∈ Icc a b, F.Om x v ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, F.Om x v = c * rnF rp rm (F.r x v) :=
  CFT.WedgeDefectConstancy.wedge_correspondence_of_source_zero_rn
    htrans hS hv₀ hD₀ hv hcont hOm hr hrne hOm0

/-- ρ = r 版の対応（c > 0 つき）：上記に加え、Ω > 0 かつ r > r₊ の点が
    区間にあれば、得られる定数は正になる（対応仮説の c > 0 の形）。 -/
theorem correspondence_on_Icc_of_source_zero_rn_pos {F : WedgeFields} {rp rm : ℝ}
    {a b c d : ℝ} {v v₀ : ℝ}
    (htrans : ∀ x ∈ Icc a b, ∀ v' ∈ Icc c d,
      HasDerivAt (fun v'' => logDerivDefect F (rnLogDeriv rp rm) x v'')
        (defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) x v') v')
    (hS : ∀ x ∈ Icc a b, ∀ v' ∈ Icc c d,
      defectSource F (rnLogDeriv rp rm) (rnLogDeriv' rp rm) x v' = 0)
    (hv₀ : v₀ ∈ Icc c d)
    (hD₀ : ∀ x ∈ Icc a b, logDerivDefect F (rnLogDeriv rp rm) x v₀ = 0)
    (hv : v ∈ Icc c d)
    (hcont : ContinuousOn (fun x => F.Om x v / rnF rp rm (F.r x v)) (Icc a b))
    (hOm : ∀ x ∈ Icc a b, ∃ dOm, HasDerivAt (fun u => F.Om u v) dOm x)
    (hr : ∀ x ∈ Icc a b, ∃ dr, HasDerivAt (fun u => F.r u v) dr x)
    (hrne : ∀ x ∈ Icc a b, F.r x v ≠ 0 ∧ F.r x v ≠ rp ∧ F.r x v ≠ rm)
    (hOm0 : ∀ x ∈ Icc a b, F.Om x v ≠ 0)
    (hrp : 0 < rp) (hrm : rm < rp)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hOmpos : 0 < F.Om x₀ v)
    (hrgt : rp < F.r x₀ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, F.Om x v = c * rnF rp rm (F.r x v) := by
  obtain ⟨c, hc⟩ := correspondence_on_Icc_of_source_zero_rn
    htrans hS hv₀ hD₀ hv hcont hOm hr hrne hOm0
  have hG : 0 < rnF rp rm (F.r x₀ v) :=
    CFT.WedgeHorizonRApproach.rnF_pos_of_gt hrp hrm hrgt
  exact ⟨c, c_pos_of_eq_on_Icc hc hx₀ hOmpos hG, hc⟩

/-- 角の障害：特性データを持つ場では、u = 0 の切片上で S = 0 は
    角 v = 0 を含む v 区間には取れない（角では S(0, 0) = −1）。
    すなわち上の対応定理の仮定 hS は、角から離れた区間でのみ
    満たしうる。 -/
theorem source_zero_impossible_at_corner {F : WedgeFields} {g g' : ℝ → ℝ}
    {c d : ℝ} (hdata : HasWedgeData F) (h0 : (0 : ℝ) ∈ Icc c d)
    (hS : ∀ v' ∈ Icc c d, defectSource F g g' 0 v' = 0) : False :=
  defectSource_corner_ne_zero hdata (hS 0 h0)

end CFT.R2
