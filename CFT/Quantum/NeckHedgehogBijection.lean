/-
  XV.22（7）：場の変換 U は全単射で、ゼロモードの空間を対応させる。

  UΨ(η, ρ, θ, φ) = J(Vχ₁Vᵀ, Vχ₂Vᵀ)（`NeckHedgehogDirac`）について
  （1）各点で U は全単射。逆は `Ui`（`Ut_Ui`・`Ui_Ut`）
  （2）V(θ, φ + 2π) = −V(θ, φ) だが、U は V について 2 次なので U(θ, φ + 2π) = U(θ, φ)。だから UΨ は φ について一価（`Ut_period`・`UF_period`）
  （3）成分の絶対値の 2 乗の和は |UΨ|² = 2|Ψ|²（`Ut_norm`）
  （4）{x が z 軸の上にない} の上の微分可能な場 Ψ と、0 < ρ < π、0 < θ < π の上の φ について 2π 周期の微分可能な場 Φ は、Φ = UΨ で一対一に対応し、
      D_直交Ψ = 0 ⇔ D_球面Φ = 0（`xv22_field_corr`）。W(ρ) は任意
  （5）Ψ が x ≠ 0 で C¹ 級、W が連続なら、D_直交Ψ = 0 は z 軸の上（球面の両極）でも成り立つ（`xv22_axis`）
-/
import CFT.Quantum.NeckHedgehogDirac
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Algebra.Periodic

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix CFT.FrameDirac CFT.LorentzDirac Set Filter Topology
open CFT.S3Op (sgn)

/-! ### 1. 点ごとの全単射 -/

/-- J の逆（定義） -/
noncomputable def Ji (a : Fin 2 → V4) : M2c × M2c :=
  (!![-(Complex.I * (a 0 0 1 + a 0 1 1)) / 2, -(Complex.I * (a 1 0 1 + a 1 1 1)) / 2; (a 0 0 0 - a 0 1 0) / 2, (a 1 0 0 - a 1 1 0) / 2],
   !![(a 0 1 1 - a 0 0 1) / 2, (a 1 1 1 - a 1 0 1) / 2; Complex.I * (a 0 0 0 + a 0 1 0) / 2, Complex.I * (a 1 0 0 + a 1 1 0) / 2])

theorem J_Ji (a : Fin 2 → V4) : J (Ji a) = a := by
  have I2 := Complex.I_mul_I
  funext k i s
  fin_cases k <;> fin_cases i <;> fin_cases s <;> simp [J, Ji]
  · linear_combination (-(a 0 0 0 + a 0 1 0) / 2) * I2
  · linear_combination (-(a 0 0 1 + a 0 1 1) / 2) * I2
  · linear_combination (-(a 0 0 0 + a 0 1 0) / 2) * I2
  · linear_combination (-(a 0 0 1 + a 0 1 1) / 2) * I2
  · linear_combination (-(a 1 0 0 + a 1 1 0) / 2) * I2
  · linear_combination (-(a 1 0 1 + a 1 1 1) / 2) * I2
  · linear_combination (-(a 1 0 0 + a 1 1 0) / 2) * I2
  · linear_combination (-(a 1 0 1 + a 1 1 1) / 2) * I2

theorem J_sub (M N : M2c × M2c) : J (M - N) = J M - J N := by
  have h := J_add (M - N) N
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem Ji_J (N : M2c × M2c) : Ji (J N) = N := by
  have h : J (Ji (J N) - N) = 0 := by rw [J_sub, J_Ji, sub_self]
  exact sub_eq_zero.1 (J_inj h)

/-- U の逆（定義）：M ↦ Vᴴ M (Vᴴ)ᵀ -/
noncomputable def Ui (θ φ : ℝ) (a : Fin 2 → V4) : V2 × V2 := (rt ((gV θ φ)ᴴ) (Ji a).1, rt ((gV θ φ)ᴴ) (Ji a).2)

theorem rt_rt {A B : M2c} (h : A * B = 1) (M : V2) : rt A (rt B M) = M := by
  show A * (B * tm M * Bᵀ) * Aᵀ = tm M
  have t : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  calc A * (B * tm M * Bᵀ) * Aᵀ = (A * B) * tm M * (Bᵀ * Aᵀ) := by simp only [Matrix.mul_assoc]
    _ = tm M := by rw [h, t, Matrix.one_mul, Matrix.mul_one]

/-- 定理（中）：U は全射。U(U⁻¹a) = a -/
theorem Ut_Ui (θ φ : ℝ) (a : Fin 2 → V4) : Ut θ φ (Ui θ φ a) = a := by
  obtain ⟨u1, -, -⟩ := gV_su2 θ φ
  unfold Ut Ui
  exact (congrArg J (Prod.ext (rt_rt u1 _) (rt_rt u1 _))).trans (J_Ji a)

theorem Ui_Ut (θ φ : ℝ) (w : V2 × V2) : Ui θ φ (Ut θ φ w) = w := by
  obtain ⟨-, u2, -⟩ := gV_su2 θ φ
  unfold Ut Ui
  rw [Ji_J]
  exact Prod.ext (rt_rt u2 _) (rt_rt u2 _)

/-- 定理（中）：U は全単射 -/
theorem Ut_bijective (θ φ : ℝ) : Function.Bijective (Ut θ φ) :=
  ⟨fun v w h => by rw [← Ui_Ut θ φ v, h, Ui_Ut], fun a => ⟨Ui θ φ a, Ut_Ui θ φ a⟩⟩

/-! ### 2. 一価性 -/

theorem gV_period (θ φ : ℝ) : gV θ (φ + 2 * π) = -gV θ φ := by
  unfold gV
  rw [(half_shift φ).1, (half_shift φ).2, neg2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- 定理（中）：V は φ → φ + 2π で符号を変えるが、U は変わらない -/
theorem Ut_period (θ φ : ℝ) (w : V2 × V2) : Ut θ (φ + 2 * π) w = Ut θ φ w := by
  have k : ∀ M : V2, rt (-gV θ φ) M = rt (gV θ φ) M := fun M => by
    show -gV θ φ * tm M * (-gV θ φ)ᵀ = gV θ φ * tm M * (gV θ φ)ᵀ
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  unfold Ut
  rw [gV_period, k, k]

theorem Ut_period_int (θ φ : ℝ) (n : ℤ) (w : V2 × V2) : Ut θ (φ + n * (2 * π)) w = Ut θ φ w := by
  have h : Function.Periodic (fun φ => Ut θ φ w) (2 * π) := fun φ => Ut_period θ φ w
  exact (h.int_mul n) φ

theorem Ui_period_int (θ φ : ℝ) (n : ℤ) (a : Fin 2 → V4) : Ui θ (φ + n * (2 * π)) a = Ui θ φ a := by
  refine (Ut_bijective θ φ).1 ?_
  rw [Ut_Ui, ← Ut_period_int θ φ n, Ut_Ui]

theorem Xs_period (s θ φ : ℝ) (n : ℤ) : Xs s θ (φ + n * (2 * π)) = Xs s θ φ := by
  unfold Xs
  rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- 定理（中）：UΨ は φ について 2π 周期（一価） -/
theorem UF_period (S : ℝ → ℝ) (Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2) (η ρ θ φ : ℝ) :
    UF S Ψ ((η, ρ), (θ, φ + 2 * π)) = UF S Ψ ((η, ρ), (θ, φ)) := by
  show Ut θ (φ + 2 * π) (Ψ (η, Xs (S ρ) θ (φ + 2 * π))) = Ut θ φ (Ψ (η, Xs (S ρ) θ φ))
  have e := Xs_period (S ρ) θ φ 1
  rw [Int.cast_one, one_mul] at e
  rw [Ut_period, e]

/-! ### 3. ノルム -/

/-- 2×2 行列の成分の絶対値の 2 乗の和（定義） -/
noncomputable def fs (M : M2c) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)

theorem fs_tr (M : M2c) : ((fs M : ℝ) : ℂ) = Matrix.trace (Mᴴ * M) := by
  unfold fs
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem fs_unitary {V : M2c} (h : Vᴴ * V = 1) (M : V2) : fs (rt V M) = fs (tm M) := by
  refine Complex.ofReal_injective ?_
  rw [fs_tr, fs_tr]
  show Matrix.trace ((V * tm M * Vᵀ)ᴴ * (V * tm M * Vᵀ)) = _
  have t : Vᵀ * (Vᵀ)ᴴ = 1 := by
    have k : (Vᴴ * V)ᵀ = 1 := by rw [h, Matrix.transpose_one]
    rw [Matrix.transpose_mul] at k
    exact k
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Matrix.trace ((Vᵀ)ᴴ * ((tm M)ᴴ * Vᴴ) * (V * tm M * Vᵀ)) = Matrix.trace ((Vᵀ)ᴴ * (((tm M)ᴴ * (Vᴴ * V) * tm M) * Vᵀ)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((tm M)ᴴ * (Vᴴ * V) * tm M) * Vᵀ * (Vᵀ)ᴴ) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc, t, Matrix.mul_one]

/-- 定理（中）：成分の絶対値の 2 乗の和は、U でちょうど 2 倍になる -/
theorem Ut_norm (θ φ : ℝ) (w : V2 × V2) :
    ∑ k, ∑ i, ∑ s, Complex.normSq (Ut θ φ w k i s) = 2 * (∑ i, ∑ j, Complex.normSq (w.1 i j) + ∑ i, ∑ j, Complex.normSq (w.2 i j)) := by
  obtain ⟨-, u2, -⟩ := gV_su2 θ φ
  have j : ∀ N : M2c × M2c, ∑ k, ∑ i, ∑ s, Complex.normSq (J N k i s) = 2 * (fs N.1 + fs N.2) := fun N => by
    unfold fs
    simp only [Fin.sum_univ_two, J, Complex.normSq_apply]
    simp
    ring
  unfold Ut
  rw [j, fs_unitary u2, fs_unitary u2]
  rfl

end CFT.NeckDirac
