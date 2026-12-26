/-
  物理的内積の一意性（P1〜P3 のもとで）: 組立て

  簡約位相空間の Dirac 観測量 K（K > K₀ = 8c²ℓ）と D = (K − K₀)T は
  affine 群の Lie 代数を張る（{D, K} = K − K₀）。物理的内積への要請は
    (P1) 実の Dirac 観測量 K、D は自己共役な作用素で表す。
    (P2) K のスペクトルは古典的な値域と一致する: K̂ − K₀ > 0。
    (P3) 各セクターで既約。
  標準実現 H = L²((0, ∞), dk)、k = K − K₀、
  U(α, τ)ψ(k) = e^{iτkκ} √α ψ(αk) がこれらの要請を満たすことは
  部品（群の法則、ユニタリ性、交換関係、K̂ − K₀ の正値性、内積の
  正定値性）として証明済みであり、ここではその連言を一つの定理に
  組み立てる。

  一意性そのもの、すなわち (P1)〜(P3) を満たす affine 群のユニタリ
  表現が同値を除いてただ一つであることは、Gel'fand–Naimark の
  分類定理（正の軌道の既約表現の一意性）という外部入力であり、
  ここでは証明しない。外部入力を仮定として型に明示した上で、
  「(P1)〜(P3) を満たす任意の二つの表現は互いに同値である」
  （物理的内積は同値を除いて一意に決まる）という推論段を証明する。
  自己共役性（P1 の作用素論的な内容）と既約性（P3）の同定も
  入力として残る。
  （2026-12-26：分類定理を使わない一意性の証明は `CFT.PhysInner.vi6_headline`。）
-/
import CFT.Quantum.AffineQuantizationInnerProduct
import CFT.Quantum.PhysicalInnerProductIntegral

namespace CFT.PhysInnerAssembly

open MeasureTheory Set

/-- 標準実現が物理的内積の要請を満たすことの連言:
群の法則、ユニタリ性（内積の保存）、K̂ − K₀ の正値性（P2）、
物理的内積の正定値性（非負性と非退化性）。 -/
theorem standard_realization (κ α β τ σ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (ψ : ℝ → ℂ) (c l : ℝ) (f : CFT.Phys.Hphys c l) :
    CFT.Affine.U κ α τ (CFT.Affine.U κ β σ ψ)
        = CFT.Affine.U κ (α * β) (τ + α * σ) ψ
      ∧ (∫ k in Ioi (0 : ℝ), ‖CFT.Affine.U κ α τ ψ k‖ ^ 2
          = ∫ k in Ioi (0 : ℝ), ‖ψ k‖ ^ 2)
      ∧ 0 ≤ ∫ k in Ioi (0 : ℝ), k * ‖ψ k‖ ^ 2
      ∧ 0 ≤ RCLike.re (inner f f : ℂ)
      ∧ ((inner f f : ℂ) = 0 ↔ f = 0) :=
  ⟨CFT.Affine.affine_group_law κ α β τ σ hα hβ ψ,
    CFT.Affine.affine_unitary κ α τ hα ψ,
    CFT.Affine.K_positive ψ,
    CFT.Phys.phys_inner_nonneg c l f,
    CFT.Phys.phys_inner_eq_zero c l f⟩

/-- 物理的内積の条件付き一意性: (P1)〜(P3) を満たす表現が標準実現と
同値であること（Gel'fand–Naimark の分類定理）を外部入力として
仮定すれば、(P1)〜(P3) を満たす任意の二つの表現は互いに同値である。
すなわち物理的内積は同値を除いて一意に決まる。 -/
theorem physical_inner_unique_of_classification
    {Rep : Type*} (P123 : Rep → Prop) (equiv : Rep → Rep → Prop)
    (hequiv : Equivalence equiv) (standard : Rep)
    (hstandard : P123 standard)
    (hclassification : ∀ r : Rep, P123 r → equiv r standard)
    (r₁ r₂ : Rep) (h₁ : P123 r₁) (h₂ : P123 r₂) :
    equiv r₁ r₂ :=
  hequiv.trans (hclassification r₁ h₁) (hequiv.symm (hclassification r₂ h₂))

/-- 上の系: (P1)〜(P3) を満たす表現は、標準実現と同値なものとして
同値類の意味でただ一つに定まる。 -/
theorem physical_inner_unique_class
    {Rep : Type*} (P123 : Rep → Prop) (equiv : Rep → Rep → Prop)
    (hequiv : Equivalence equiv) (standard : Rep)
    (hstandard : P123 standard)
    (hclassification : ∀ r : Rep, P123 r → equiv r standard) :
    ∀ r : Rep, P123 r → equiv r standard ∧
      ∀ r' : Rep, P123 r' → equiv r r' := by
  intro r hr
  refine ⟨hclassification r hr, fun r' hr' => ?_⟩
  exact physical_inner_unique_of_classification P123 equiv hequiv standard
    hstandard hclassification r r' hr hr'

end CFT.PhysInnerAssembly
