/-
  XIII.4-E（3）：首の中の、四辺形に分けた領域の Gauss–Bonnet と、首のユークリッド作用の項。

  領域は、曲がった四辺形（`NeckPatch.Patch`、C³ 級）を面とする有限の胞体分割で与える（`Region`）。辺の貼り合わせは同じ曲線であることを求め、
  頂点は貼り合わせで同一視される角の組とするので、χ = V − E + F は貼り合わせた面の Euler 標数。連結は仮定せず、面どうしの重なりも禁じない（面積は重複度つき）。
  多角形が四辺形に分けられることは、ここでは述べない。
  * 内側の辺では曲率が打ち消し（`Region.cancel`）、内側の頂点では角の和が 2π なので
      −A/ℓ² + ∮k ds + Σ_{境界の頂点}(π − θ_v) = 2πχ（`region_gauss_bonnet`）
  * 首のユークリッド計量 ℓ²(dx² + dy²)/sin²y + ℓ²dΩ² のスカラー曲率は 0、磁場の F² = 2/ℓ⁴ を、計量と場の成分から計算し、
    作用の密度 −R/(16πG) + F²/(4g²)、1/g² = ℓ²/(4πG) を S² で積分して、体積の項 I_vol = A/(2G)（`volume_action`）
  * 境界の Gibbons–Hawking–York の項は −(1/8πG)·4πℓ²∮k ds（定義 `ghy`。断面の S² の半径が一定なので外的曲率の跡は k、を定義に入れてある）
  見出しは `NeckActionHeadline` の `xiii4e_headline`。
-/
import CFT.Geometry.NeckGluing
import CFT.Geometry.DiagonalMetricCurvature
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Real.Pi.Bounds

namespace CFT.NeckPatch

open Real Set MeasureTheory intervalIntegral InnerProductGeometry

set_option maxHeartbeats 1000000

/-- 面の四つの内角（定義） -/
noncomputable def cornerA (Φ : ℝ × ℝ → ℂ) : Fin 4 → ℝ :=
  ![angle (ds Φ (0, 0)) (dt Φ (0, 0)), angle (-ds Φ (1, 0)) (dt Φ (1, 0)), angle (-ds Φ (1, 1)) (-dt Φ (1, 1)),
    angle (ds Φ (0, 1)) (-dt Φ (0, 1))]

/-- 首の中の、四辺形に分けた領域（定義）。F：面、E：辺、V：頂点。`e x`、`v x` は、面 x.1 の x.2 番の辺と、その始点 -/
structure Region (F E V : Type) [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] where
  Φ : F → ℝ × ℝ → ℂ
  patch : ∀ f, Patch (Φ f)
  e : F × Fin 4 → E
  v : F × Fin 4 → V
  /-- 辺には面の辺が一つ（境界）か二つ（内側）付く -/
  two : ∀ ε, (Finset.univ.filter fun x => e x = ε).card = 1 ∨ (Finset.univ.filter fun x => e x = ε).card = 2
  /-- 内側の辺では、二つの面の辺が同じ曲線を逆向きにたどる（x 方向の平行移動は許す） -/
  glue : ∀ x y, x ≠ y → e x = e y → ∃ a : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, side (Φ x.1) x.2 t = side (Φ y.1) y.2 (1 - t) + a
  /-- 頂点は、辺の貼り合わせで同一視される角の組と、ちょうど一対一 -/
  vert : ∀ x y, v x = v y ↔ VRel e x y
  vsurj : Function.Surjective v
  /-- 境界は自分に触れない閉じた折れ線：境界の辺の始点はみな違い、境界の辺の終点は、境界の辺の始点 -/
  bd_inj : ∀ x y, (Finset.univ.filter fun z => e z = e x).card = 1 → (Finset.univ.filter fun z => e z = e y).card = 1 → v x = v y → x = y
  bd_next : ∀ x, (Finset.univ.filter fun z => e z = e x).card = 1 →
    ∃ y, (Finset.univ.filter fun z => e z = e y).card = 1 ∧ v y = v (nxt x)
  /-- 内側の頂点のまわりの角の和は 2π（錐の特異点がない） -/
  full : ∀ w, (∀ x, v x = w → (Finset.univ.filter fun z => e z = e x).card ≠ 1) →
    ∑ x ∈ Finset.univ.filter (fun x => v x = w), cornerA (Φ x.1) x.2 = 2 * π

section region

variable {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] (D : Region F E V)

/-- 境界の辺、境界の頂点（定義） -/
def Region.EB : Finset E := Finset.univ.filter fun ε => (Finset.univ.filter fun x => D.e x = ε).card = 1
def Region.VB : Finset V := (Finset.univ.filter fun x => (Finset.univ.filter fun z => D.e z = D.e x).card = 1).image D.v

theorem Region.count (ε : E) : (Finset.univ.filter fun x => D.e x = ε).card = if ε ∈ D.EB then 1 else 2 := by
  by_cases h : ε ∈ D.EB
  · rw [if_pos h]
    exact (Finset.mem_filter.1 h).2
  · rw [if_neg h]
    exact (D.two ε).resolve_left fun k => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩)

/-- 定理（中）：境界の辺と頂点は同じ数 -/
theorem Region.closed : D.EB.card = D.VB.card := by
  unfold Region.VB
  rw [Finset.card_image_of_injOn fun x hx y hy h => D.bd_inj x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 h]
  have h : D.EB = (Finset.univ.filter fun x => (Finset.univ.filter fun z => D.e z = D.e x).card = 1).image D.e := by
    ext ε
    unfold Region.EB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      have : x ∈ Finset.univ.filter fun x => D.e x = ε := by rw [hx]; exact Finset.mem_singleton_self x
      have k := (Finset.mem_filter.1 this).2
      exact ⟨x, by rw [k]; exact h, k⟩
    · rintro ⟨x, h, rfl⟩
      exact h
  rw [h, Finset.card_image_of_injOn]
  intro x hx y _ hxy
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hx).2
  have h1 : x ∈ Finset.univ.filter fun z => D.e z = D.e x := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have h2 : y ∈ Finset.univ.filter fun z => D.e z = D.e x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy.symm⟩
  rw [hz, Finset.mem_singleton] at h1 h2
  exact h1.trans h2.symm

/-- 定理（重）：内側の辺では、曲率が打ち消す -/
theorem Region.cancel (ε : E) (h : ε ∉ D.EB) : ∑ x ∈ Finset.univ.filter (fun x => D.e x = ε), sideK (D.Φ x.1) x.2 = 0 := by
  classical
  have h2 := D.count ε
  rw [if_neg h] at h2
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 h2
  have hx : D.e x = ε := (Finset.mem_filter.1 (by rw [hs]; simp : x ∈ Finset.univ.filter fun x => D.e x = ε)).2
  have hy : D.e y = ε := (Finset.mem_filter.1 (by rw [hs]; simp : y ∈ Finset.univ.filter fun x => D.e x = ε)).2
  obtain ⟨a, ha⟩ := D.glue x y hxy (hx.trans hy.symm)
  rw [hs, Finset.sum_pair hxy]
  exact glue_cancel (D.patch x.1).smooth (D.patch y.1).smooth ha

theorem Region.full' (w : V) (h : w ∉ D.VB) : ∑ x ∈ Finset.univ.filter (fun x => D.v x = w), cornerA (D.Φ x.1) x.2 = 2 * π :=
  D.full w fun x hx k => h (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩, hx⟩)

/-- 領域の面積（定義） -/
noncomputable def Region.A (l : ℝ) : ℝ := ∑ f, area l (D.Φ f)
/-- 境界の測地的曲率の積分 ∮k ds（定義） -/
noncomputable def Region.K : ℝ := ∑ ε ∈ D.EB, ∑ x ∈ Finset.univ.filter (fun x => D.e x = ε), sideK (D.Φ x.1) x.2
/-- 境界の頂点での内角（定義） -/
noncomputable def Region.ang (w : V) : ℝ := ∑ x ∈ Finset.univ.filter (fun x => D.v x = w), cornerA (D.Φ x.1) x.2
/-- Euler 標数 V − E + F（定義） -/
def Region.chi (_D : Region F E V) : ℤ := (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F

/-- 定理（重）：一般の多角形の Gauss–Bonnet -/
theorem region_gauss_bonnet {l : ℝ} (hl : l ≠ 0) :
    -(D.A l) / l ^ 2 + D.K + ∑ w ∈ D.VB, (π - D.ang w) = 2 * π * D.chi := by
  have hf : ∀ f, -(area l (D.Φ f)) / l ^ 2 + ∑ i, sideK (D.Φ f) i + (4 * π - ∑ i, cornerA (D.Φ f) i) = 2 * π := fun f => by
    have h := patch_gauss_bonnet (D.patch f) hl
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [sideK, cornerA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
    linarith
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset F) = Finset.univ) fun f _ => hf f
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  -- 辺
  have eK : ∑ f, ∑ i, sideK (D.Φ f) i = D.K := by
    rw [← Fintype.sum_prod_type' (f := fun f i => sideK (D.Φ f) i), ← Finset.sum_fiberwise Finset.univ D.e]
    unfold Region.K
    rw [← Finset.sum_subset (Finset.subset_univ D.EB) fun ε _ hε => D.cancel ε hε]
  -- 角
  have eA : ∑ f, ∑ i, cornerA (D.Φ f) i = ∑ w ∈ D.VB, D.ang w + ((Fintype.card V : ℝ) - D.VB.card) * (2 * π) := by
    rw [← Fintype.sum_prod_type' (f := fun f i => cornerA (D.Φ f) i), ← Finset.sum_fiberwise Finset.univ D.v,
      ← Finset.sum_add_sum_compl D.VB]
    congr 1
    rw [Finset.sum_congr rfl fun w hw => D.full' w (Finset.mem_compl.1 hw), Finset.sum_const, Finset.card_compl, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_le_univ _)]
  -- 辺の数
  have eN : (4 : ℝ) * Fintype.card F = 2 * Fintype.card E - D.EB.card := by
    have h1 : ∑ ε, (Finset.univ.filter fun x => D.e x = ε).card = Fintype.card (F × Fin 4) :=
      (Finset.card_eq_sum_card_fiberwise (f := D.e) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    simp only [D.count] at h1
    rw [Fintype.card_prod, Fintype.card_fin, ← Finset.sum_add_sum_compl D.EB, Finset.sum_congr rfl fun ε hε => if_pos hε,
      Finset.sum_congr (rfl : D.EBᶜ = D.EBᶜ) fun ε hε => if_neg (Finset.mem_compl.1 hε), Finset.sum_const, Finset.sum_const,
      Finset.card_compl, smul_eq_mul, smul_eq_mul, mul_one] at h1
    have h2 := Finset.card_le_univ D.EB
    have h3 : 4 * Fintype.card F + D.EB.card = 2 * Fintype.card E := by omega
    have h4 : (4 : ℝ) * Fintype.card F + D.EB.card = 2 * Fintype.card E := by exact_mod_cast h3
    linarith
  have cl : (D.EB.card : ℝ) = D.VB.card := by exact_mod_cast D.closed
  have aa : ∑ f, -(area l (D.Φ f)) / l ^ 2 = -(D.A l) / l ^ 2 := by
    unfold Region.A
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [aa, eK, eA] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold Region.chi
  push_cast
  linear_combination hs - π * eN + π * cl

end region

/-! ### 4 次元のユークリッド作用 -/

open CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-- 首のユークリッド計量 f(y)(dx² + dy²) + ℓ²(dθ² + s²dφ²) の成分と偏微分の値（定義） -/
def nH (f l s : ℝ) : Fin 4 → ℝ := ![f, f, l ^ 2, l ^ 2 * s ^ 2]
def nDh (l s c fy : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![fy, fy, 0, 0], ![0, 0, 0, 2 * l ^ 2 * s * c], ![0, 0, 0, 0]]
def nDdh (l s c fyy : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![fyy, fyy, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 2 * l ^ 2 * (c ^ 2 - s ^ 2)], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- スカラー曲率（定義、Christoffel 記号から） -/
noncomputable def nR (f l s c fy fyy : ℝ) : ℝ :=
  scalarOf (diagInv (nH f l s)) (ricciOf (diagJet (nH f l s) (nDh l s c fy) (nDdh l s c fyy)).chr2
    (diagJet (nH f l s) (nDh l s c fy) (nDdh l s c fyy)).dchr2)

set_option maxHeartbeats 0 in
/-- 計算（重）：スカラー曲率 = −(f f″ − f′²)/f³ + 2/ℓ² -/
theorem nR_eq {f l s c fy fyy : ℝ} (hf : f ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (sc : s ^ 2 + c ^ 2 = 1) :
    nR f l s c fy fyy = -(f * fyy - fy ^ 2) / f ^ 3 + 2 / l ^ 2 := by
  have ric : ∀ b, ricciOf (diagJet (nH f l s) (nDh l s c fy) (nDdh l s c fyy)).chr2
      (diagJet (nH f l s) (nDh l s c fy) (nDdh l s c fyy)).dchr2 b b
      = (![-(f * fyy - fy ^ 2) / (2 * f ^ 2), -(f * fyy - fy ^ 2) / (2 * f ^ 2), 1, s ^ 2] : Fin 4 → ℝ) b := by
    have c2 : c ^ 2 = 1 - s ^ 2 := by linarith
    intro b
    fin_cases b <;>
      simp [ricciOf, nH, nDh, nDdh, CFT.Classical.MetricJet.chr2, CFT.Classical.MetricJet.chr1,
        CFT.Classical.MetricJet.dchr2, CFT.Classical.MetricJet.dchr1, diagJet, diagInv, diagDg, diagDdg, diagDginv, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      field_simp <;> ring_nf <;> simp only [c2] <;> ring
  unfold nR
  rw [scalarOf_diagInv, Fin.sum_univ_four, ric, ric, ric, ric]
  simp [nH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  field_simp
  ring

/-- f(y) = ℓ²/sin²y の 1 階・2 階の微分の値（定義） -/
noncomputable def fN (l y : ℝ) : ℝ := l ^ 2 / sin y ^ 2
noncomputable def fN1 (l y : ℝ) : ℝ := -(2 * l ^ 2 * cos y) / sin y ^ 3
noncomputable def fN2 (l y : ℝ) : ℝ := l ^ 2 * (2 * sin y ^ 2 + 6 * cos y ^ 2) / sin y ^ 4

theorem fN_deriv (l : ℝ) {y : ℝ} (h : sin y ≠ 0) : HasDerivAt (fN l) (fN1 l y) y ∧ HasDerivAt (fN1 l) (fN2 l y) y := by
  constructor
  · refine ((hasDerivAt_const y (l ^ 2)).div ((hasDerivAt_sin y).pow 2) (pow_ne_zero 2 h)).congr_deriv ?_
    unfold fN1
    push_cast
    field_simp
    ring
  · refine ((((hasDerivAt_cos y).const_mul (2 * l ^ 2)).neg).div ((hasDerivAt_sin y).pow 3) (pow_ne_zero 3 h)).congr_deriv ?_
    unfold fN2
    push_cast
    field_simp
    ring

/-- ユークリッドの作用の密度 (−R/(16πG) + F²/(4g²))√g、1/g² = ℓ²/(4πG)（定義） -/
noncomputable def dens (G l y θ : ℝ) : ℝ :=
  (-(nR (fN l y) l (sin θ) (cos θ) (fN1 l y) (fN2 l y)) / (16 * π * G)
      + l ^ 2 / (4 * π * G) / 4 * ymFsq (diagInv (nH (fN l y) l (sin θ))) (ymF 0 0 0 (sin θ) (cos θ)))
    * (fN l y * l ^ 2 * |sin θ|)

/-- 定理（重）：R = 0、F² = 2/ℓ⁴ -/
theorem curv_zero {l y θ : ℝ} (hl : l ≠ 0) (hy : sin y ≠ 0) (hθ : sin θ ≠ 0) :
    nR (fN l y) l (sin θ) (cos θ) (fN1 l y) (fN2 l y) = 0 ∧
      ymFsq (diagInv (nH (fN l y) l (sin θ))) (ymF 0 0 0 (sin θ) (cos θ)) = 2 / l ^ 4 := by
  constructor
  · have hf : fN l y ≠ 0 := div_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 hy)
    rw [nR_eq hf hl hθ (sin_sq_add_cos_sq θ)]
    have c2 : cos y ^ 2 = 1 - sin y ^ 2 := by linarith [sin_sq_add_cos_sq y]
    unfold fN fN1 fN2
    field_simp
    ring_nf
    simp only [c2]
    ring
  · have e : ymF 0 0 0 (sin θ) (cos θ) = ymFt 0 0 0 (sin θ) := funext fun a => funext fun i => funext fun j => ymF_eq _ _ _ _ _ a i j
    rw [e]
    unfold ymFsq
    simp only [ymK_diag]
    simp [diagInv, nH, ymFt, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
    field_simp
    ring

/-- 定理（中）：S² で積分した密度は f/(2G) -/
theorem dens_sphere {G l y : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) (hy : sin y ≠ 0) :
    ∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), dens G l y θ = fN l y / (2 * G) := by
  have hpi := pi_pos
  have e : ∀ θ ∈ uIcc 0 π, (∫ _φ in (0 : ℝ)..(2 * π), dens G l y θ) = fN l y / (4 * G) * sin θ := fun θ hθ => by
    rw [uIcc_of_le hpi.le] at hθ
    have h0 := sin_nonneg_of_mem_Icc hθ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    unfold dens
    rw [abs_of_nonneg h0]
    by_cases hs : sin θ = 0
    · rw [hs]
      ring
    · rw [(curv_zero hl hy hs).1, (curv_zero hl hy hs).2]
      have := hpi.ne'
      field_simp
      ring
  rw [integral_congr e, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  field_simp
  ring

/-- 四辺形の上の体積の作用（定義）：4 次元の密度の積分を、Φ の座標で書いたもの -/
noncomputable def volAct (G l : ℝ) (Φ : ℝ × ℝ → ℂ) : ℝ := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
  ((ds Φ (s, t)).re * (dt Φ (s, t)).im - (dt Φ (s, t)).re * (ds Φ (s, t)).im)
    * ∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), dens G l (Φ (s, t)).im θ

/-- 定理（重）：体積の項は A/(2G) -/
theorem volume_action {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) {G l : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) : volAct G l Φ = area l Φ / (2 * G) := by
  have e : volAct G l Φ = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (2 * G)⁻¹ *
      (l ^ 2 * (((ds Φ (s, t)).re * (dt Φ (s, t)).im - (dt Φ (s, t)).re * (ds Φ (s, t)).im) / sin (Φ (s, t)).im ^ 2)) :=
    integral_congr fun s hs => integral_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at hs ht
      have hp := H.strip (s, t) ⟨hs, ht⟩
      beta_reduce
      rw [dens_sphere hG hl (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne']
      unfold fN
      have := (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
      field_simp
      ring
  rw [e]
  simp only [intervalIntegral.integral_const_mul]
  unfold area
  simp only [intervalIntegral.integral_const_mul]
  rw [div_eq_inv_mul]

section headline

variable {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- 境界の GHY の項（定義）：−(1/8πG)∮∮K、K = k（S² の半径が一定であることを定義に入れた）、S² の面積 4πℓ² -/
noncomputable def ghy (G l : ℝ) (D : Region F E V) : ℝ := -(1 / (8 * π * G)) * (4 * π * l ^ 2) * D.K

/-- 角の項（定義）：−(1/8πG)Σ(π − θ_v)·4πℓ² -/
noncomputable def cornerTerm (G l : ℝ) (D : Region F E V) : ℝ := -(1 / (8 * π * G)) * (4 * π * l ^ 2) * ∑ w ∈ D.VB, (π - D.ang w)

end headline

end CFT.NeckPatch
