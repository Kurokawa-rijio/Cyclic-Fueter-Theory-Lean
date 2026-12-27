/-
  XIII.4-E（4）：見出しの組立てと例。

  * `box`：一つの四辺形（χ = 1）。`band`：x 方向に周期 L で巻いた二枚の帯（内側の辺 3 本、内側の頂点 1 個、χ = 0）
  * `xiii4e_headline`：体積の項、Gauss–Bonnet、GHY の項、角の項。体積 + GHY は、角と χ だけで決まる
-/
import CFT.Geometry.NeckPolygonAction

namespace CFT.NeckPatch

open Real Set MeasureTheory InnerProductGeometry CFT.DiagonalMetricCurvature CFT.YMAnsatz

set_option maxHeartbeats 1000000

variable {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- 定理（重）：作用の五つの式（見出しの (1)〜(5)） -/
theorem action_formula (D : Region F E V) {G l : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) :
    (∑ f, volAct G l (D.Φ f) = D.A l / (2 * G)) ∧
    (D.A l = l ^ 2 * (D.K + ∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (D.K = 0 → ∑ f, volAct G l (D.Φ f) = l ^ 2 / (2 * G) * (∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (∑ f, volAct G l (D.Φ f) + ghy G l D = l ^ 2 / (2 * G) * (∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (∑ f, volAct G l (D.Φ f) + ghy G l D + cornerTerm G l D = -(π * l ^ 2 / G) * D.chi) := by
  have h1 : ∑ f, volAct G l (D.Φ f) = D.A l / (2 * G) := by
    unfold Region.A
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => volume_action (D.patch f) hG hl
  have h2 : D.A l = l ^ 2 * (D.K + ∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi) := by
    have h := region_gauss_bonnet D hl
    have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
    have e : D.A l = -(l ^ 2) * (-(D.A l) / l ^ 2) := by field_simp
    rw [e]
    linear_combination -(l ^ 2) * h
  have hp := pi_pos.ne'
  refine ⟨h1, h2, fun hk => ?_, ?_, ?_⟩
  · rw [h1, h2, hk]
    field_simp
  · rw [h1, h2]
    unfold ghy
    field_simp
    ring
  · rw [h1, h2]
    unfold ghy cornerTerm
    field_simp
    ring

/-- 長方形（定義）：0 ≤ x ≤ L、a ≤ y ≤ a + h -/
noncomputable def rect (L a h : ℝ) (p : ℝ × ℝ) : ℂ := ((L * p.1 : ℝ) : ℂ) + ((a + h * p.2 : ℝ) : ℂ) * Complex.I

theorem rect_smooth (L a h : ℝ) : ContDiff ℝ 3 (rect L a h) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_snd))).mul contDiff_const)

theorem rect_ds (L a h : ℝ) (p : ℝ × ℝ) : ds (rect L a h) p = (L : ℂ) ∧ dt (rect L a h) p = (h : ℂ) * Complex.I := by
  obtain ⟨s, t⟩ := p
  have k := line_ds ((rect_smooth L a h).differentiable (by norm_num)) s t
  constructor
  · have g : HasDerivAt (fun s : ℝ => L * s) L s := ((hasDerivAt_id' s).const_mul L).congr_deriv (mul_one L)
    have g2 : HasDerivAt (fun s : ℝ => ((L * s : ℝ) : ℂ) + ((a + h * t : ℝ) : ℂ) * Complex.I) (L : ℂ) s :=
      g.ofReal_comp.add_const (((a + h * t : ℝ) : ℂ) * Complex.I)
    exact k.1.unique g2
  · have g : HasDerivAt (fun t : ℝ => a + h * t) h t := (((hasDerivAt_id' t).const_mul h).congr_deriv (mul_one h)).const_add a
    have g2 : HasDerivAt (fun t : ℝ => ((L * s : ℝ) : ℂ) + ((a + h * t : ℝ) : ℂ) * Complex.I) ((h : ℂ) * Complex.I) t :=
      (g.ofReal_comp.mul_const Complex.I).const_add ((L * s : ℝ) : ℂ)
    exact k.2.unique g2

theorem rect_patch {L a h : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (k : a + h < π) : Patch (rect L a h) := by
  refine ⟨rect_smooth L a h, fun p hp => ?_, fun p _ => ?_⟩
  · have e : (rect L a h p).im = a + h * p.2 := by
      unfold rect
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have h2 := hp.2
    have h3 : 0 ≤ h * p.2 := mul_nonneg hh.le h2.1
    have h4 : h * p.2 ≤ h := mul_le_of_le_one_right hh.le h2.2
    rw [e]
    exact ⟨by linarith, by linarith⟩
  · rw [(rect_ds L a h p).1, (rect_ds L a h p).2]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_im, mul_zero, sub_zero]
    exact mul_pos hL hh

/-- 補題（中）：長方形の内角は π/2 -/
theorem rect_corner (L a h : ℝ) (i : Fin 4) : cornerA (rect L a h) i = π / 2 := by
  have o : @inner ℝ ℂ _ (L : ℂ) ((h : ℂ) * Complex.I) = 0 := by
    rw [Complex.inner]
    simp
  have g : angle (L : ℂ) ((h : ℂ) * Complex.I) = π / 2 := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 o
  have g2 : π - π / 2 = π / 2 := by ring
  unfold cornerA
  simp only [(rect_ds L a h _).1, (rect_ds L a h _).2, angle_neg_neg, angle_neg_left, angle_neg_right, g, g2]
  fin_cases i <;> rfl

/-- 例（中）：一つの四辺形（χ = 1、定義） -/
noncomputable def box {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) : Region Unit (Fin 4) (Fin 4) where
  Φ := fun _ => Φ
  patch := fun _ => H
  e := fun x => x.2
  v := fun x => x.2
  two := fun ε => Or.inl (by revert ε; decide)
  glue := fun x y h k => absurd (show x = y from Prod.ext rfl k) h
  vert := fun x y => ⟨fun h => by
      have : x = y := Prod.ext rfl h
      rw [this]
      exact VRel.refl y, fun h => VRel.eq_of (e := fun x : Unit × Fin 4 => x.2) (v := fun x : Unit × Fin 4 => x.2) (h := fun a c h1 h2 => absurd (show c = a from Prod.ext rfl h2) h1) h⟩
  vsurj := fun w => ⟨((), w), rfl⟩
  bd_inj := fun x y _ _ h => Prod.ext rfl h
  bd_next := fun x _ => ⟨nxt x, by generalize nxt x = y; revert y; decide, rfl⟩
  full := fun w h => absurd (by revert w; decide) (h ((), w) rfl)

theorem box_chi {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) : (box H).chi = 1 := by
  unfold Region.chi
  simp

theorem box_ang {L a h : ℝ} (H : Patch (rect L a h)) : ∑ w ∈ (box H).VB, (π - (box H).ang w) = 2 * π := by
  have e : (box H).VB = Finset.univ := by
    show (Finset.univ.filter fun x : Unit × Fin 4 => (Finset.univ.filter fun z : Unit × Fin 4 => z.2 = x.2).card = 1).image (fun x => x.2)
      = Finset.univ
    decide
  have c : ∀ w : Fin 4, (Finset.univ.filter fun x : Unit × Fin 4 => x.2 = w).card = 1 := by decide
  have k : ∀ w, (box H).ang w = π / 2 := fun w => by
    show ∑ x ∈ Finset.univ.filter (fun x : Unit × Fin 4 => x.2 = w), cornerA (rect L a h) x.2 = _
    rw [Finset.sum_congr rfl fun x _ => rect_corner L a h x.2, Finset.sum_const, c w, one_smul]
  rw [e]
  simp only [k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- 二枚の帯の辺と頂点（定義）：面 0 が下、面 1 が上。左右の辺を貼り合わせ、面 0 の上の辺と面 1 の下の辺を貼り合わせる -/
def bandE (x : Fin 2 × Fin 4) : Fin 5 := (![![0, 3, 1, 3], ![1, 4, 2, 4]] : Fin 2 → Fin 4 → Fin 5) x.1 x.2
def bandV (x : Fin 2 × Fin 4) : Fin 3 := (![![0, 0, 1, 1], ![1, 1, 2, 2]] : Fin 2 → Fin 4 → Fin 3) x.1 x.2

theorem band_two : ∀ ε, (Finset.univ.filter fun x => bandE x = ε).card = 1 ∨ (Finset.univ.filter fun x => bandE x = ε).card = 2 := by
  decide

theorem band_pairs : ∀ x y : Fin 2 × Fin 4, x ≠ y → bandE x = bandE y → (x = (0, 1) ∧ y = (0, 3)) ∨ (x = (0, 3) ∧ y = (0, 1)) ∨
    (x = (1, 1) ∧ y = (1, 3)) ∨ (x = (1, 3) ∧ y = (1, 1)) ∨ (x = (0, 2) ∧ y = (1, 0)) ∨ (x = (1, 0) ∧ y = (0, 2)) := by
  decide

theorem band_step : ∀ a c : Fin 2 × Fin 4, c ≠ a → bandE c = bandE a → bandV a = bandV (nxt c) := by
  decide

theorem band_rep (x : Fin 2 × Fin 4) : VRel bandE x ((![(0, 0), (0, 2), (1, 2)] : Fin 3 → Fin 2 × Fin 4) (bandV x)) := by
  have s : ∀ a c b : Fin 2 × Fin 4, c ≠ a → bandE c = bandE a → nxt c = b → VRel bandE a b := fun a c b h1 h2 h3 => h3 ▸ VRel.step a c h1 h2
  have h03 : VRel bandE (0, 3) (0, 2) := s _ (0, 1) _ (by decide) (by decide) (by decide)
  have h10 : VRel bandE (1, 0) (0, 2) := (s _ (0, 2) (0, 3) (by decide) (by decide) (by decide)).trans h03
  obtain ⟨f, i⟩ := x
  fin_cases f <;> fin_cases i
  · exact VRel.refl _
  · exact s _ (0, 3) _ (by decide) (by decide) (by decide)
  · exact VRel.refl _
  · exact h03
  · exact h10
  · exact (s (1, 1) (1, 3) (1, 0) (by decide) (by decide) (by decide)).trans h10
  · exact VRel.refl _
  · exact s _ (1, 1) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
theorem band_inj : ∀ x y : Fin 2 × Fin 4, (Finset.univ.filter fun z => bandE z = bandE x).card = 1 →
    (Finset.univ.filter fun z => bandE z = bandE y).card = 1 → bandV x = bandV y → x = y := by
  decide

set_option maxRecDepth 8000 in
theorem band_next : ∀ x : Fin 2 × Fin 4, (Finset.univ.filter fun z => bandE z = bandE x).card = 1 →
    ∃ y, (Finset.univ.filter fun z => bandE z = bandE y).card = 1 ∧ bandV y = bandV (nxt x) := by
  decide

/-- 二枚の長方形（定義） -/
noncomputable def bandΦ (L a h : ℝ) (f : Fin 2) : ℝ × ℝ → ℂ := rect L ((![a, a + h] : Fin 2 → ℝ) f) h

theorem band_corner (L a h : ℝ) (x : Fin 2 × Fin 4) : cornerA (bandΦ L a h x.1) x.2 = π / 2 := rect_corner L _ h x.2

/-- 例（重）：x 方向に周期 L で巻いた二枚の帯（内側の辺が 3 本、内側の頂点が 1 個、χ = 0、定義） -/
noncomputable def band {L a h : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (k : a + h + h < π) : Region (Fin 2) (Fin 5) (Fin 3) where
  Φ := bandΦ L a h
  patch := fun f => by
    fin_cases f
    · exact rect_patch (L := L) (a := a) (h := h) hL ha hh (by linarith)
    · exact rect_patch (a := a + h) hL (by linarith) hh k
  e := bandE
  v := bandV
  two := band_two
  glue := fun x y h1 h2 => by
    rcases band_pairs x y h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨L, fun t _ => ?_⟩
      show rect L a h (1, t) = rect L a h (0, 1 - (1 - t)) + (L : ℂ)
      unfold rect
      push_cast
      ring
    · refine ⟨-L, fun t _ => ?_⟩
      show rect L a h (0, 1 - t) = rect L a h (1, 1 - t) + ((-L : ℝ) : ℂ)
      unfold rect
      push_cast
      ring
    · refine ⟨L, fun t _ => ?_⟩
      show rect L (a + h) h (1, t) = rect L (a + h) h (0, 1 - (1 - t)) + (L : ℂ)
      unfold rect
      push_cast
      ring
    · refine ⟨-L, fun t _ => ?_⟩
      show rect L (a + h) h (0, 1 - t) = rect L (a + h) h (1, 1 - t) + ((-L : ℝ) : ℂ)
      unfold rect
      push_cast
      ring
    · refine ⟨0, fun t _ => ?_⟩
      show rect L a h (1 - t, 1) = rect L (a + h) h (1 - t, 0) + ((0 : ℝ) : ℂ)
      unfold rect
      push_cast
      ring
    · refine ⟨0, fun t _ => ?_⟩
      show rect L (a + h) h (t, 0) = rect L a h (1 - (1 - t), 1) + ((0 : ℝ) : ℂ)
      unfold rect
      push_cast
      ring
  vert := fun x y => ⟨fun h => (band_rep x).trans (h ▸ (band_rep y).symm), fun h => h.eq_of band_step⟩
  vsurj := by decide
  bd_inj := band_inj
  bd_next := band_next
  full := fun w hw => by
    rw [Finset.sum_congr rfl fun x _ => band_corner L a h x, Finset.sum_const]
    have c : w = 0 ∨ w = 1 ∨ w = 2 := by revert w; decide
    rcases c with rfl | rfl | rfl
    · exact absurd (by decide) (hw (0, 0) (by decide))
    · have : (Finset.univ.filter fun x => bandV x = 1).card = 4 := by decide
      rw [this, nsmul_eq_mul]
      push_cast
      ring
    · exact absurd (by decide) (hw (1, 2) (by decide))

theorem band_chi {L a h : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (k : a + h + h < π) : (band hL ha hh k).chi = 0 := by
  unfold Region.chi
  simp

theorem band_ang {L a h : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (k : a + h + h < π) :
    ∑ w ∈ (band hL ha hh k).VB, (π - (band hL ha hh k).ang w) = 0 := by
  have c : ∀ w ∈ (Finset.univ.filter fun x => (Finset.univ.filter fun z => bandE z = bandE x).card = 1).image bandV,
      (Finset.univ.filter fun x => bandV x = w).card = 2 := by decide
  refine Finset.sum_eq_zero fun w hw => ?_
  show π - ∑ x ∈ Finset.univ.filter (fun x => bandV x = w), cornerA (bandΦ L a h x.1) x.2 = 0
  rw [Finset.sum_congr rfl fun x _ => band_corner L a h x, Finset.sum_const, c w hw, nsmul_eq_mul]
  push_cast
  ring

/-- 見出し XIII.4-E（定理・重）。首の中の、C³ 級の四辺形に分けた領域 D について
    (0) スカラー曲率 R = 0、磁場の F² = 2/ℓ⁴
    (1) 4 次元の作用の密度から、体積の項 = A/(2G)
    (2) Gauss–Bonnet：A = ℓ²(∮k ds + Σ(π − θ_v) − 2πχ)
    (3) ∮k ds = 0（境界の辺がすべて測地線ならそうなる：`NeckGeodesic` の `xiii4e_geodesic`）なら、体積の項は角の角度と χ だけで決まる
    (4) GHY の項を足すと、曲がった辺でも ∮k ds が消えて、角と χ だけが残る：(ℓ²/2G)(Σ(π − θ_v) − 2πχ)
    (5) 角の項も足すと −πℓ²χ/G：長さにも角にもよらず、χ だけで決まる。大きさは πℓ²/G の |χ| 倍
    (6) だから、角の和と χ が同じ二つの領域では、体積 + GHY の作用は等しい（辺の長さや形によらない）
    (7) 例：長さ L の長方形（χ = 1）と、x 方向に周期 L で巻いた二枚の帯（内側の辺と頂点があり、χ = 0）では、どの L でも、体積 + GHY は 0 -/
theorem xiii4e_headline (D : Region F E V) {G l : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) :
    (∀ y θ, sin y ≠ 0 → sin θ ≠ 0 → nR (fN l y) l (sin θ) (cos θ) (fN1 l y) (fN2 l y) = 0 ∧
      ymFsq (diagInv (nH (fN l y) l (sin θ))) (ymF 0 0 0 (sin θ) (cos θ)) = 2 / l ^ 4) ∧
    (∑ f, volAct G l (D.Φ f) = D.A l / (2 * G)) ∧
    (D.A l = l ^ 2 * (D.K + ∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (D.K = 0 → ∑ f, volAct G l (D.Φ f) = l ^ 2 / (2 * G) * (∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (∑ f, volAct G l (D.Φ f) + ghy G l D = l ^ 2 / (2 * G) * (∑ w ∈ D.VB, (π - D.ang w) - 2 * π * D.chi)) ∧
    (∑ f, volAct G l (D.Φ f) + ghy G l D + cornerTerm G l D = -(π * l ^ 2 / G) * D.chi) ∧
    (∀ {F' E' V' : Type} [Fintype F'] [Fintype E'] [Fintype V'] [DecidableEq E'] [DecidableEq V'] (D' : Region F' E' V'),
      ∑ w ∈ D'.VB, (π - D'.ang w) = ∑ w ∈ D.VB, (π - D.ang w) → D'.chi = D.chi →
        ∑ f, volAct G l (D'.Φ f) + ghy G l D' = ∑ f, volAct G l (D.Φ f) + ghy G l D) ∧
    (∀ {L a h : ℝ} (hL : 0 < L) (ha : 0 < a) (hh : 0 < h),
      (∀ k : a + h < π, (box (rect_patch hL ha hh k)).chi = 1 ∧
        ∑ f, volAct G l ((box (rect_patch hL ha hh k)).Φ f) + ghy G l (box (rect_patch hL ha hh k)) = 0) ∧
      ∀ k : a + h + h < π, (band hL ha hh k).chi = 0 ∧
        ∑ f, volAct G l ((band hL ha hh k).Φ f) + ghy G l (band hL ha hh k) = 0) := by
  have key := fun {F' E' V' : Type} [Fintype F'] [Fintype E'] [Fintype V'] [DecidableEq E'] [DecidableEq V'] (D' : Region F' E' V') =>
    action_formula D' hG hl
  obtain ⟨k1, k2, k3, k4, k5⟩ := key D
  refine ⟨fun y θ hy hθ => curv_zero hl hy hθ, k1, k2, k3, k4, k5, fun D' h1 h2 => ?_, fun {L a h} hL ha hh => ⟨fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩⟩
  · rw [(key D').2.2.2.1, k4, h1, h2]
  · exact box_chi _
  · rw [(key (box (rect_patch hL ha hh k))).2.2.2.1, box_chi, box_ang]
    push_cast
    ring
  · exact band_chi hL ha hh k
  · rw [(key (band hL ha hh k)).2.2.2.1, band_chi, band_ang]
    push_cast
    ring

end CFT.NeckPatch

