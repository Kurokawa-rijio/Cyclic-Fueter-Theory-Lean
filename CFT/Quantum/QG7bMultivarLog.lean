/-
  QG7b 't Hooft 型の YM 場・第2段 (c) (2026-11-22): 多変数の log 恒等式

  命題帳 QG7b-2b からの残り: 組立ては径方向の勾配・ヘッセ行列の形を
  仮定した上でのものだった (多変数の微分計算による裏づけが残っていた)。
  この段では一般の u : (Fin 4 → ℝ) → ℝ について、φ = log u に対して
  Δφ + |∇φ|² = Δu/u を証明する。Δ・∇ は座標方向の方向微分の和で定義する
  (qg7bLap・qg7bGradSq)。証明は各座標方向の 1 次元切片に帰着させる:
  切片 s(t) = u(x + t·eᵢ) について log の 1 次元恒等式 (qg7b_log_radlap)
  を使い、方向ごとに (log∘s)''(0) + ((log∘s)'(0))² = s''(0)/s(0) を示して
  4 方向で和を取る。sympy で非動径の具体例 (u = 1 + x₀² + 2x₁² + 3x₂²
  + 4x₃² + x₀x₁) と一般形 (Δ log u = Δu/u - |∇u|²/u²) を照合済み。
  さらに QG7b-2b の組立て (qg7b_full_part) と組み合わせて、一般の u での
  F - *F = -η̄·(Δu/u) と、Δu = 0 なら F = *F (自己双対) を示す。
  対角ヘッセ行列への具体化も付ける (実際の勾配・対角 2 階微分で組立てが
  使える形)。これで QG7b-2b の残りは解消される。
  定理 8 件、定義 4 件。
-/
import CFT.Quantum.QG7bTHooftQuadratic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Finset
open scoped Topology

namespace CFT.QG7b

/-- 座標 i 方向の 1 階方向微分 ∂_i u (x)。 -/
noncomputable def qg7bDirDeriv1 (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  deriv (fun t => u (Function.update x i (x i + t))) 0

/-- 座標 i 方向の 2 階方向微分 ∂²_i u (x)。 -/
noncomputable def qg7bDirDeriv2 (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  iteratedDeriv 2 (fun t => u (Function.update x i (x i + t))) 0

/-- 多変数ラプラシアン Δu(x) = Σ_i ∂²_i u(x)。 -/
noncomputable def qg7bLap (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, qg7bDirDeriv2 u x i

/-- 勾配の 2 乗 |∇u(x)|² = Σ_i (∂_i u(x))²。 -/
noncomputable def qg7bGradSq (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (qg7bDirDeriv1 u x i) ^ 2

/-- iteratedDeriv 2 は 2 回の deriv。 -/
theorem qg7b_iteratedDeriv_two (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- log の 1 次元切片の恒等式: s が微分可能で s 0 ≠ 0 なら
    (log∘s)''(0) + ((log∘s)'(0))² = s''(0)/s(0)。 -/
theorem qg7b_log_dir {s : ℝ → ℝ} (hs : Differentiable ℝ s) (hs0 : s 0 ≠ 0)
    (h2 : DifferentiableAt ℝ (deriv s) 0) :
    iteratedDeriv 2 (fun t => Real.log (s t)) 0
      + (deriv (fun t => Real.log (s t)) 0) ^ 2
      = deriv (deriv s) 0 / s 0 := by
  have hne : ∀ᶠ t in 𝓝 0, s t ≠ 0 := (hs 0).continuousAt.eventually_ne hs0
  have hlog : ∀ t, s t ≠ 0 →
      HasDerivAt (fun r => Real.log (s r)) (deriv s t / s t) t :=
    fun t ht => ((hs t).hasDerivAt).log ht
  have h1 : deriv (fun r => Real.log (s r)) 0 = deriv s 0 / s 0 :=
    (hlog 0 hs0).deriv
  have hderiv_eq : deriv (fun r => Real.log (s r))
      =ᶠ[𝓝 0] fun t => deriv s t / s t :=
    hne.mono fun t ht => (hlog t ht).deriv
  have h2deriv : deriv (deriv (fun r => Real.log (s r))) 0
      = deriv (fun t => deriv s t / s t) 0 := hderiv_eq.deriv_eq
  have hdiv : HasDerivAt (fun t => deriv s t / s t)
      ((deriv (deriv s) 0 * s 0 - deriv s 0 * deriv s 0) / (s 0) ^ 2) 0 :=
    h2.hasDerivAt.div (hs 0).hasDerivAt hs0
  have h2val : deriv (fun t => deriv s t / s t) 0
      = (deriv (deriv s) 0 * s 0 - deriv s 0 * deriv s 0) / (s 0) ^ 2 := hdiv.deriv
  calc iteratedDeriv 2 (fun t => Real.log (s t)) 0
        + (deriv (fun t => Real.log (s t)) 0) ^ 2
      = deriv (deriv (fun t => Real.log (s t))) 0 + (deriv s 0 / s 0) ^ 2 := by
        rw [qg7b_iteratedDeriv_two, h1]
    _ = deriv (fun t => deriv s t / s t) 0 + (deriv s 0 / s 0) ^ 2 := by
        rw [h2deriv]
    _ = (deriv (deriv s) 0 * s 0 - deriv s 0 * deriv s 0) / (s 0) ^ 2
        + (deriv s 0 / s 0) ^ 2 := by rw [h2val]
    _ = deriv (deriv s) 0 / s 0 := by
        rw [← pow_two (deriv s 0)]
        exact qg7b_log_radlap hs0

/-- log の多変数恒等式: φ = log u なら Δφ + |∇φ|² = Δu/u。
    各座標方向の切片に qg7b_log_dir を適用して和を取る。 -/
theorem qg7b_log_lap {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0) :
    qg7bLap (fun y => Real.log (u y)) x + qg7bGradSq (fun y => Real.log (u y)) x
      = qg7bLap u x / u x := by
  have key : ∀ i, iteratedDeriv 2
        (fun t => Real.log (u (Function.update x i (x i + t)))) 0
        + (deriv (fun t => Real.log (u (Function.update x i (x i + t)))) 0) ^ 2
        = iteratedDeriv 2 (fun t => u (Function.update x i (x i + t))) 0 / u x := by
    intro i
    have hs0 : (fun t => u (Function.update x i (x i + t))) 0 = u x := by
      simp only [add_zero]
      rw [Function.update_eq_self]
    have h := qg7b_log_dir (s := fun t => u (Function.update x i (x i + t)))
      (hdiff i) (by rw [hs0]; exact hu) (h2 i)
    rw [hs0] at h
    simpa only [qg7b_iteratedDeriv_two] using h
  simp only [qg7bLap, qg7bGradSq, qg7bDirDeriv2, qg7bDirDeriv1]
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ i, (iteratedDeriv 2
        (fun t => Real.log (u (Function.update x i (x i + t)))) 0
        + (deriv (fun t => Real.log (u (Function.update x i (x i + t)))) 0) ^ 2))
      = ∑ i, iteratedDeriv 2 (fun t => u (Function.update x i (x i + t))) 0 / u x :=
    Finset.sum_congr rfl fun i _ => key i
  rw [hsum, Finset.sum_div]

/-- 多変数版の組立て: φ = log u の勾配・ヘッセ行列について
    F - *F = -η̄·(Δu/u)。 -/
theorem qg7b_full_multivar {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i)
    (hTr : ∑ i, H i i = qg7bLap (fun y => Real.log (u y)) x)
    (g : Fin 4 → ℝ)
    (hg : ∑ i, g i * g i = qg7bGradSq (fun y => Real.log (u y)) x)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF H g a μ ν - qg7bDual (qg7bFullF H g) a μ ν
      = -(qg7bEtaBar a μ ν : ℝ) * (qg7bLap u x / u x) := by
  rw [qg7b_full_part H hH g a μ ν, hTr, hg, qg7b_log_lap hu hdiff h2]

/-- 多変数版: Δu = 0 なら F = *F (自己双対)。 -/
theorem qg7b_selfdual_multivar {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (H : Fin 4 → Fin 4 → ℝ) (hH : ∀ i j, H i j = H j i)
    (hTr : ∑ i, H i i = qg7bLap (fun y => Real.log (u y)) x)
    (g : Fin 4 → ℝ)
    (hg : ∑ i, g i * g i = qg7bGradSq (fun y => Real.log (u y)) x)
    (hLap : qg7bLap u x = 0)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF H g a μ ν = qg7bDual (qg7bFullF H g) a μ ν := by
  apply qg7b_selfdual_of_trace_zero H hH g a μ ν
  rw [hTr, hg, qg7b_log_lap hu hdiff h2, hLap]
  simp

/-- 対角ヘッセ行列は対称。 -/
theorem qg7b_diag_hess_symm (d : Fin 4 → ℝ) :
    ∀ i j, (fun i j => if i = j then d i else 0) i j
      = (fun i j => if i = j then d i else 0) j i := by
  intro i j
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hj => h hj.symm
    simp [h, h']

/-- 対角ヘッセ行列のトレースは対角成分の和。 -/
theorem qg7b_diag_hess_trace (d : Fin 4 → ℝ) :
    (∑ i, (fun i j => if i = j then d i else 0) i i) = ∑ i, d i := by
  apply Finset.sum_congr rfl; intro i _
  simp

/-- 具体化: φ = log u の実際の勾配・対角ヘッセ行列で、Δu = 0 なら F = *F。
    すなわち調和な U に対して 't Hooft アンザッツが自己双対な YM 場を与える
    ことの、多変数の微分計算による裏づけ。 -/
theorem qg7b_selfdual_multivar_diag {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : u x ≠ 0)
    (hdiff : ∀ i, Differentiable ℝ (fun t => u (Function.update x i (x i + t))))
    (h2 : ∀ i, DifferentiableAt ℝ
      (deriv (fun t => u (Function.update x i (x i + t)))) 0)
    (hLap : qg7bLap u x = 0)
    (a : Fin 3) (μ ν : Fin 4) :
    qg7bFullF
      (fun i j => if i = j then qg7bDirDeriv2 (fun y => Real.log (u y)) x i else 0)
      (qg7bDirDeriv1 (fun y => Real.log (u y)) x) a μ ν
      = qg7bDual (qg7bFullF
        (fun i j => if i = j then qg7bDirDeriv2 (fun y => Real.log (u y)) x i else 0)
        (qg7bDirDeriv1 (fun y => Real.log (u y)) x)) a μ ν := by
  apply qg7b_selfdual_multivar hu hdiff h2
  · exact qg7b_diag_hess_symm _
  · rw [qg7b_diag_hess_trace]
    rfl
  · simp only [qg7bGradSq, qg7bDirDeriv1]
    apply Finset.sum_congr rfl; intro i _
    rw [pow_two]
  · exact hLap

end CFT.QG7b
