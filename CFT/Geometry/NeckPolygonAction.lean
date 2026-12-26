/-
  XIII.4-E（2）：首の中の一般の多角形の Gauss–Bonnet と、首のユークリッド作用。

  領域は、曲がった四辺形（`NeckPatch.Patch`）を面とする有限の胞体分割で与える（どんな多角形も、中心と辺の中点を結べば四辺形に分かれる）。
  * 内側の辺では二つの面の測地的曲率が打ち消し、内側の頂点では角の和が 2π なので
      −A/ℓ² + ∮k ds + Σ_{境界の頂点}(π − θ_v) = 2πχ、 χ = V − E + F（`region_gauss_bonnet`）
  * 首のユークリッド計量 ℓ²(dx² + dy²)/sin²y + ℓ²dΩ² のスカラー曲率は 0、磁場の F² = 2/ℓ⁴ を、計量と場の成分から計算し、
    作用の密度 −R/(16πG) + F²/(4g²)、1/g² = ℓ²/(4πG) を S² で積分して、体積の項 I_vol = A/(2G)（`volume_action`）
  * 境界の Gibbons–Hawking–York の項は、断面の S² の半径が一定なので K = k で、−(1/8πG)·4πℓ²∮k ds（定義 `ghy`）。
    体積の項と合わせると、どんな曲がった境界でも ∮k ds が消えて、角と χ だけが残る（`x_headline`）。
-/
import CFT.Geometry.NeckPatchGaussBonnet
import CFT.Geometry.DiagonalMetricCurvature
import CFT.Quantum.YangMillsAnsatzStress
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Real.Pi.Bounds

namespace CFT.NeckPatch

open Real Set MeasureTheory intervalIntegral InnerProductGeometry

set_option maxHeartbeats 1000000

/-- 補題（軽）：同じ曲線を逆向きにたどると、測地的曲率の密度は符号が変わる -/
theorem kgd_reverse (z v a : ℂ) : kgd z (-v) a = -kgd z v a := by
  unfold kgd
  rw [div_neg, Complex.neg_im, Complex.neg_re]
  ring

/-- 面の四つの辺の曲率（反時計回り、定義） -/
noncomputable def sideK (Φ : ℝ × ℝ → ℂ) : Fin 4 → ℝ := ![kS Φ 0, kT Φ 1, -kS Φ 1, -kT Φ 0]

/-- 面の四つの内角（定義） -/
noncomputable def cornerA (Φ : ℝ × ℝ → ℂ) : Fin 4 → ℝ :=
  ![angle (ds Φ (0, 0)) (dt Φ (0, 0)), angle (-ds Φ (1, 0)) (dt Φ (1, 0)), angle (-ds Φ (1, 1)) (-dt Φ (1, 1)),
    angle (ds Φ (0, 1)) (-dt Φ (0, 1))]

/-- 首の中の、四辺形に分けた領域（定義）。F：面、E：辺、V：頂点、EB・VB：境界の辺と頂点 -/
structure Region (F E V : Type) [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] where
  Φ : F → ℝ × ℝ → ℂ
  patch : ∀ f, Patch (Φ f)
  e : F × Fin 4 → E
  v : F × Fin 4 → V
  EB : Finset E
  VB : Finset V
  /-- 内側の辺には面の辺がちょうど二つ、境界の辺には一つ付く -/
  two : ∀ ε, (Finset.univ.filter fun x => e x = ε).card = if ε ∈ EB then 1 else 2
  /-- 内側の辺では、二つの面が同じ曲線を逆向きにたどるので曲率が打ち消す（`kgd_reverse`） -/
  cancel : ∀ ε ∉ EB, ∑ x ∈ Finset.univ.filter (fun x => e x = ε), sideK (Φ x.1) x.2 = 0
  /-- 内側の頂点のまわりの角の和は 2π -/
  full : ∀ w ∉ VB, ∑ x ∈ Finset.univ.filter (fun x => v x = w), cornerA (Φ x.1) x.2 = 2 * π
  /-- 境界は閉じた折れ線なので、境界の辺と頂点は同じ数 -/
  closed : EB.card = VB.card

section region

variable {F E V : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] (D : Region F E V)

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
    rw [Finset.sum_congr rfl fun w hw => D.full w (Finset.mem_compl.1 hw), Finset.sum_const, Finset.card_compl, nsmul_eq_mul,
      Nat.cast_sub (Finset.card_le_univ _)]
  -- 辺の数
  have eN : (4 : ℝ) * Fintype.card F = 2 * Fintype.card E - D.EB.card := by
    have h1 : ∑ ε, (Finset.univ.filter fun x => D.e x = ε).card = Fintype.card (F × Fin 4) :=
      (Finset.card_eq_sum_card_fiberwise (f := D.e) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    simp only [D.two] at h1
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

/-- 境界の GHY の項（定義）：−(1/8πG)∮∮K、K = k（S² の半径は一定）、S² の面積 4πℓ² -/
noncomputable def ghy (G l : ℝ) (D : Region F E V) : ℝ := -(1 / (8 * π * G)) * (4 * π * l ^ 2) * D.K

/-- 角の項（定義）：−(1/8πG)Σ(π − θ_v)·4πℓ² -/
noncomputable def cornerTerm (G l : ℝ) (D : Region F E V) : ℝ := -(1 / (8 * π * G)) * (4 * π * l ^ 2) * ∑ w ∈ D.VB, (π - D.ang w)

/-- 見出し XIII.4-E（定理・重）。首の中の、四辺形に分けた任意の領域 D（辺は任意の曲線）について
    (1) 4 次元の作用の密度から、体積の項 = A/(2G)
    (2) Gauss–Bonnet：A = ℓ²(∮k ds + Σ(π − θ_v) − 2πχ)
    (3) 辺がすべて測地線（∮k ds = 0）なら、体積の項は角の角度と χ だけで決まり、辺の長さによらない
    (4) GHY の項を足すと、曲がった辺でも ∮k ds が消えて、角と χ だけが残る：(ℓ²/2G)(Σ(π − θ_v) − 2πχ)
    (5) 角の項も足すと −πℓ²χ/G：長さにも角にもよらず、χ だけで決まる。大きさは S₀ = πℓ²/G と同じ -/
theorem xiii4e_headline (D : Region F E V) {G l : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) :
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

/-- 例（中）：一つの四辺形は、χ = 1 の領域 -/
noncomputable def single {Φ : ℝ × ℝ → ℂ} (H : Patch Φ) : Region Unit (Fin 4) (Fin 4) where
  Φ := fun _ => Φ
  patch := fun _ => H
  e := fun x => x.2
  v := fun x => x.2
  EB := Finset.univ
  VB := Finset.univ
  two := by decide
  cancel := fun ε h => absurd (Finset.mem_univ ε) h
  full := fun w h => absurd (Finset.mem_univ w) h
  closed := rfl

/-- 例（中）：四辺形は実際にある。Φ(s, t) = s + i(1 + t) -/
theorem patch_example : Patch fun p : ℝ × ℝ => ((p.1 : ℂ) + (1 + (p.2 : ℂ)) * Complex.I) := by
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => ((p.1 : ℂ) + (1 + (p.2 : ℂ)) * Complex.I))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I) p :=
    fun p => by
      have a : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
      have b : HasFDerivAt (fun p : ℝ × ℝ => (p.2 : ℂ)) (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
      refine (a.add ((b.const_add 1).mul_const' Complex.I)).congr_fderiv ?_
      ext <;> simp
  refine ⟨?_, fun p hp => ?_, fun p _ => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const)
  · have h2 := hp.2
    have e : ((p.1 : ℂ) + (1 + (p.2 : ℂ)) * Complex.I).im = 1 + p.2 := by simp
    rw [e]
    exact ⟨by linarith [h2.1], by linarith [h2.2, pi_gt_three]⟩
  · unfold ds dt
    rw [(hd p).fderiv]
    simp

end headline

end CFT.NeckPatch

