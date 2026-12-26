/-
  物理的内積の一意性：古典的な簡約位相空間から標準実現と条件付き一意性まで。

  簡約位相空間の座標は Dirac 観測量 K（K > K₀ = 8c²ℓ）と T で、
  {T, K} = 1、{K, H} = 0、拘束面の上では {T, H} = 0 である。
  D = (K − K₀)T と置くと {D, K} = K − K₀ となり、(K − K₀, D) は
  affine 群の Lie 代数を張る。物理的内積への要請は
    (P1) 実の Dirac 観測量 K、D は自己共役な作用素で表す。
    (P2) K のスペクトルは古典的な値域と一致する: K̂ − K₀ > 0。
    (P3) 各セクターで既約。
  標準実現 H = L²((0, ∞), dk)、k = K − K₀、
  U(α, τ)ψ(k) = e^{iτkκ} √α ψ(αk) について、群の法則（単位元と逆元を
  含む）、ユニタリ性、交換関係 [D̂, K̂] = iħ(K̂ − K₀)、K̂ − K₀ の正値性、
  物理的内積の積分表示と正定値性を一つの連言に組み立てる。

  (P1)〜(P3) を満たす表現の一意性そのものは、affine 群の正の軌道の
  既約ユニタリ表現の分類（Gel'fand–Naimark）という外部入力であり、
  ここでは証明しない。分類を仮定として型に明示した上で、
  「(P1)〜(P3) を満たす任意の二つの表現は互いに同値である」という
  推論段を証明する。自己共役性（P1 の作用素論的な内容）と既約性
  （P3）の同定も入力として残る。
  （2026-12-26：分類定理を使わない一意性の証明は `CFT.PhysInner.vi6_headline`。）
-/
import CFT.Quantum.PhysicalInnerProductAssembly

namespace CFT.PhysInnerUniqueness

open MeasureTheory Set

/-- 標準実現の単位元: U(1, 0) は恒等写像である。 -/
theorem affine_identity (κ : ℝ) (ψ : ℝ → ℂ) :
    CFT.Affine.U κ 1 0 ψ = ψ := by
  funext k
  simp [CFT.Affine.U]

/-- 標準実現の逆元（左）: U(α, τ) の逆は U(α⁻¹, −α⁻¹τ) である。 -/
theorem affine_inverse_left (κ α τ : ℝ) (hα : 0 < α) (ψ : ℝ → ℂ) :
    CFT.Affine.U κ α τ (CFT.Affine.U κ α⁻¹ (-(α⁻¹ * τ)) ψ) = ψ := by
  rw [CFT.Affine.affine_group_law κ α α⁻¹ τ (-(α⁻¹ * τ)) hα
    (inv_pos.mpr hα) ψ]
  have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
  have h2 : τ + α * (-(α⁻¹ * τ)) = 0 := by
    rw [mul_neg, ← mul_assoc, h1, one_mul, add_neg_cancel]
  rw [h1, h2]
  exact affine_identity κ ψ

/-- 標準実現の逆元（右）: U(α⁻¹, −α⁻¹τ) ∘ U(α, τ) も恒等写像である。 -/
theorem affine_inverse_right (κ α τ : ℝ) (hα : 0 < α) (ψ : ℝ → ℂ) :
    CFT.Affine.U κ α⁻¹ (-(α⁻¹ * τ)) (CFT.Affine.U κ α τ ψ) = ψ := by
  rw [CFT.Affine.affine_group_law κ α⁻¹ α (-(α⁻¹ * τ)) τ
    (inv_pos.mpr hα) hα ψ]
  have h1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα.ne'
  have h2 : -(α⁻¹ * τ) + α⁻¹ * τ = 0 := neg_add_cancel _
  rw [h1, h2]
  exact affine_identity κ ψ

/-- 古典側の組立て: (K, T) は簡約位相空間の正準座標であり
（{T, K} = 1、{K, H} = 0、拘束面の上で {T, H} = 0）、
K の値域は K > K₀ = 8c²ℓ、物理的な枝 Q_C(b) > 0（b > 0）が
存在するのは C > K₀ のときに限られ、D = (K − K₀)T は
{D, K} = K − K₀ を満たす。偏微分は明示式の値である。 -/
theorem classical_reduced_phase (a b pa pb c l C : ℝ)
    (hb : 0 < b) (hpa : pa ≠ 0) (hc : 0 < c) (hl : 0 < l)
    (hH : CFT.AlphaCompleteA.Hfun a b pa pb c l = 0) :
    (CFT.AlphaVI.Ta b pa * CFT.AlphaVI.Kpa b pa
        - CFT.AlphaVI.Tpa a b pa * CFT.AlphaVI.Ka
        + CFT.AlphaVI.Tb a pa * CFT.AlphaVI.Kpb
        - CFT.AlphaVI.Tpb * CFT.AlphaVI.Kb b pa c l = 1)
      ∧ (CFT.AlphaVI.Ka * CFT.AlphaVI.Hpa a b pa pb c
        - CFT.AlphaVI.Kpa b pa * CFT.AlphaVI.Ha b pa c l
        + CFT.AlphaVI.Kb b pa c l * CFT.AlphaVI.Hpb b pa c
        - CFT.AlphaVI.Kpb * CFT.AlphaVI.Hb a b pa pb c l = 0)
      ∧ (CFT.AlphaVI.Ta b pa * CFT.AlphaVI.Hpa a b pa pb c
        + CFT.AlphaVI.Tb a pa * CFT.AlphaVI.Hpb b pa c
        - CFT.AlphaVI.Tpa a b pa * CFT.AlphaVI.Ha b pa c l
        - CFT.AlphaVI.Tpb * CFT.AlphaVI.Hb a b pa pb c l = 0)
      ∧ 8 * c ^ 2 * l < (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b
      ∧ ((∃ b', 0 < b' ∧ 0 < CFT.WKB.Q c l C b') ↔ 8 * c ^ 2 * l < C)
      ∧ ((CFT.AlphaVI.Ka * (a * b / (2 * pa))
            + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
              * CFT.AlphaVI.Ta b pa) * CFT.AlphaVI.Kpa b pa
          - (CFT.AlphaVI.Kpa b pa * (a * b / (2 * pa))
            + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
              * CFT.AlphaVI.Tpa a b pa) * CFT.AlphaVI.Ka
          + (CFT.AlphaVI.Kb b pa c l * (a * b / (2 * pa))
            + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
              * CFT.AlphaVI.Tb a pa) * CFT.AlphaVI.Kpb
          - (CFT.AlphaVI.Kpb * (a * b / (2 * pa))
            + ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l)
              * CFT.AlphaVI.Tpb) * CFT.AlphaVI.Kb b pa c l
        = (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b - 8 * c ^ 2 * l) :=
  ⟨CFT.AlphaVI.bracket_TK a b pa c l hb.ne' hpa,
    CFT.AlphaVI.bracket_KH a b pa pb c l hb.ne' hc.ne',
    CFT.Phys.bracket_TH_weak a b pa pb c l hb.ne' hpa hc.ne' hH,
    CFT.Phys2.K_gt_min b pa c l hb hpa,
    CFT.Phys2.physical_branch c l C hc hl,
    CFT.Phys2.affine_bracket a b pa c l
      ((pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b) (8 * c ^ 2 * l)
      (a * b / (2 * pa)) hb.ne' hpa⟩

/-- 標準実現の組立て: affine 群の法則（単位元・逆元を含む）、
ユニタリ性、交換関係 [D̂, K̂] = iħ(K̂ − K₀) の各点形、K̂ − K₀ の
正値性（P2）、T の符号と p_a の符号の一致（セクター）、物理的内積の
積分表示・正定値性・共役対称性・加法性・スカラー倍。 -/
theorem standard_realization_full (κ α β τ σ hb K0 k : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (ψ : ℝ → ℂ) (ψ' : ℂ)
    (hψ : HasDerivAt ψ ψ' k) (a b pa : ℝ) (ha : 0 < a) (hbpos : 0 < b)
    (c l : ℝ) (f g : CFT.Phys.Hphys c l) (hf : f ≠ 0) :
    (CFT.Affine.U κ α τ (CFT.Affine.U κ β σ ψ)
        = CFT.Affine.U κ (α * β) (τ + α * σ) ψ)
      ∧ CFT.Affine.U κ 1 0 ψ = ψ
      ∧ CFT.Affine.U κ α τ (CFT.Affine.U κ α⁻¹ (-(α⁻¹ * τ)) ψ) = ψ
      ∧ (∫ x in Ioi (0 : ℝ), ‖CFT.Affine.U κ α τ ψ x‖ ^ 2
          = ∫ x in Ioi (0 : ℝ), ‖ψ x‖ ^ 2)
      ∧ (HasDerivAt (fun x => ((K0 + x : ℝ) : ℂ) * ψ x)
            (ψ k + ((K0 + k : ℝ) : ℂ) * ψ') k
          ∧ Complex.I * hb
              * ((k : ℂ) * (ψ k + ((K0 + k : ℝ) : ℂ) * ψ')
                + 1 / 2 * (((K0 + k : ℝ) : ℂ) * ψ k))
            - ((K0 + k : ℝ) : ℂ)
              * (Complex.I * hb * ((k : ℂ) * ψ' + 1 / 2 * ψ k))
            = Complex.I * hb * ((k : ℂ) * ψ k))
      ∧ 0 ≤ ∫ x in Ioi (0 : ℝ), x * ‖ψ x‖ ^ 2
      ∧ (0 < a * b / (2 * pa) ↔ 0 < pa)
      ∧ (inner f g
          = ∫ x, starRingEnd ℂ (f x) * g x
            ∂(MeasureTheory.volume.restrict (Set.Ioi (8 * c ^ 2 * l))))
      ∧ 0 < RCLike.re (inner f f : ℂ)
      ∧ 0 < ∫ x, ‖f x‖ ^ 2
            ∂(MeasureTheory.volume.restrict (Set.Ioi (8 * c ^ 2 * l)))
      ∧ star (inner f g : ℂ) = (inner g f : ℂ)
      ∧ (inner f (f + g) : ℂ) = (inner f f : ℂ) + (inner f g : ℂ) :=
  ⟨CFT.Affine.affine_group_law κ α β τ σ hα hβ ψ,
    affine_identity κ ψ,
    affine_inverse_left κ α τ hα ψ,
    CFT.Affine.affine_unitary κ α τ hα ψ,
    CFT.Affine.affine_commutator hb K0 k ψ ψ' hψ,
    CFT.Affine.K_positive ψ,
    CFT.Affine.sector_sign a b pa ha hbpos,
    CFT.PhysInner.phys_inner_eq_integral c l f g,
    CFT.PhysInner.phys_inner_pos_of_ne_zero c l f hf,
    CFT.PhysInner.phys_inner_pos_integral c l f hf,
    CFT.PhysInner.phys_inner_conj_symm c l f g,
    CFT.PhysInner.phys_inner_add_right c l f f g⟩

/-- 条件付き一意性の組立て: (P1)〜(P3) を満たす表現が標準実現と
同値であること（affine 群の正の軌道の既約ユニタリ表現の分類）を
外部入力 `hclassification` として仮定すれば、標準実現自身が
(P1)〜(P3) を満たし、(P1)〜(P3) を満たす任意の表現は標準実現と
同値で、任意の二つは互いに同値である。すなわち物理的内積は
同値を除いて一意に決まる。 -/
theorem conditional_uniqueness_full
    {Rep : Type*} (P123 : Rep → Prop) (equiv : Rep → Rep → Prop)
    (hequiv : Equivalence equiv) (standard : Rep)
    (hstandard : P123 standard)
    (hclassification : ∀ r : Rep, P123 r → equiv r standard) :
    P123 standard
      ∧ (∀ r : Rep, P123 r → equiv r standard)
      ∧ (∀ r₁ r₂ : Rep, P123 r₁ → P123 r₂ → equiv r₁ r₂) :=
  ⟨hstandard, hclassification, fun r₁ r₂ h₁ h₂ =>
    CFT.PhysInnerAssembly.physical_inner_unique_of_classification
      P123 equiv hequiv standard hstandard hclassification r₁ r₂ h₁ h₂⟩

/-- 見出しの組立て: 古典的な簡約位相空間（正準座標・K の値域・
物理的な枝・affine の括弧）、標準実現が物理的内積の要請を満たす
こと、そして分類定理を外部入力として仮定した上での物理的内積の
条件付き一意性を、一つの連言にまとめる。分類定理そのもの、
自己共役性と既約性の同定は仮定として型に明示され、ここでは
証明しない。 -/
theorem physical_inner_product_uniqueness_assembly
    (a b pa pb c l C κ α β τ σ hb K0 k : ℝ)
    (hbpos : 0 < b) (hpa : pa ≠ 0) (hc : 0 < c) (hl : 0 < l)
    (hH : CFT.AlphaCompleteA.Hfun a b pa pb c l = 0)
    (hα : 0 < α) (hβ : 0 < β) (ψ : ℝ → ℂ) (ψ' : ℂ)
    (hψ : HasDerivAt ψ ψ' k) (ha : 0 < a)
    (f g : CFT.Phys.Hphys c l) (hf : f ≠ 0)
    {Rep : Type*} (P123 : Rep → Prop) (equiv : Rep → Rep → Prop)
    (hequiv : Equivalence equiv) (standard : Rep)
    (hstandard : P123 standard)
    (hclassification : ∀ r : Rep, P123 r → equiv r standard) :
    (CFT.AlphaVI.Ta b pa * CFT.AlphaVI.Kpa b pa
        - CFT.AlphaVI.Tpa a b pa * CFT.AlphaVI.Ka
        + CFT.AlphaVI.Tb a pa * CFT.AlphaVI.Kpb
        - CFT.AlphaVI.Tpb * CFT.AlphaVI.Kb b pa c l = 1)
      ∧ 8 * c ^ 2 * l < (pa ^ 2 + 4 * c ^ 2 * (b ^ 2 + l ^ 2)) / b
      ∧ ((∃ b', 0 < b' ∧ 0 < CFT.WKB.Q c l C b') ↔ 8 * c ^ 2 * l < C)
      ∧ (CFT.Affine.U κ α τ (CFT.Affine.U κ β σ ψ)
          = CFT.Affine.U κ (α * β) (τ + α * σ) ψ)
      ∧ CFT.Affine.U κ α τ (CFT.Affine.U κ α⁻¹ (-(α⁻¹ * τ)) ψ) = ψ
      ∧ (∫ x in Ioi (0 : ℝ), ‖CFT.Affine.U κ α τ ψ x‖ ^ 2
          = ∫ x in Ioi (0 : ℝ), ‖ψ x‖ ^ 2)
      ∧ 0 ≤ ∫ x in Ioi (0 : ℝ), x * ‖ψ x‖ ^ 2
      ∧ 0 < RCLike.re (inner f f : ℂ)
      ∧ P123 standard
      ∧ (∀ r₁ r₂ : Rep, P123 r₁ → P123 r₂ → equiv r₁ r₂) :=
  ⟨(classical_reduced_phase a b pa pb c l C hbpos hpa hc hl hH).1,
    (classical_reduced_phase a b pa pb c l C hbpos hpa hc hl hH).2.2.2.1,
    (classical_reduced_phase a b pa pb c l C hbpos hpa hc hl hH).2.2.2.2.1,
    (standard_realization_full κ α β τ σ hb K0 k hα hβ ψ ψ' hψ a b pa
      ha hbpos c l f g hf).1,
    (standard_realization_full κ α β τ σ hb K0 k hα hβ ψ ψ' hψ a b pa
      ha hbpos c l f g hf).2.2.1,
    (standard_realization_full κ α β τ σ hb K0 k hα hβ ψ ψ' hψ a b pa
      ha hbpos c l f g hf).2.2.2.1,
    (standard_realization_full κ α β τ σ hb K0 k hα hβ ψ ψ' hψ a b pa
      ha hbpos c l f g hf).2.2.2.2.2.1,
    (standard_realization_full κ α β τ σ hb K0 k hα hβ ψ ψ' hψ a b pa
      ha hbpos c l f g hf).2.2.2.2.2.2.2.2.1,
    (conditional_uniqueness_full P123 equiv hequiv standard hstandard
      hclassification).1,
    (conditional_uniqueness_full P123 equiv hequiv standard hstandard
      hclassification).2.2⟩

end CFT.PhysInnerUniqueness
