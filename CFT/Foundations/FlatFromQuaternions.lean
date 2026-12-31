/-
  土台②：平坦な時空の電磁場・荷電粒子・流体の方程式を、土台①と同じ複素四元数の積で書く。

  4 元ベクトル u は U = u⁰ + I(u¹ i + u² j + u³ k)（`vec u`）、2 形式 f（f_mn = −f_nm）は 𝔉 = (E + I B)·(i, j, k)、
  E_n = f_{n0}、B₁ = f₂₃（以下巡回）とする。
    1. `two_form`：反対称な f は、すべて `FS E B` の形に書ける
    2. `contraction`：(I/2)(𝔉U − U𝔉†) = Σ_m η_m f_m B_m、f_m = Σ_n f_mn uⁿ。
       `contraction_zero`：Σ_n f_mn uⁿ = 0（すべての m）⇔ 𝔉U = U𝔉†
       `lorentz_force`：M η_m a_m = Q Σ_n f_mn uⁿ（すべての m）⇔ M·(a の四元数) = (QI/2)(𝔉U − U𝔉†)（IX.7・IX.8 の力の形）
    3. `kelvin_quaternion`・`frozen_flux_quaternion`（IX.18・IX.19）：至る所で 𝔉U = U𝔉† なら、𝔉 は流れに凍りつく（L_u f = 0）
    4. `maxwell_quaternion`（IX.2・IX.3・IX.6 の仮定の形）：F = dA のとき、真空の Maxwell の方程式 ⇔ Σ_m η_m B̄_m ∂_m 𝔉 = 0
    5. `potential`：Σ_m η_m B̄_m ∂_m 𝔸 = −∂·A + I 𝔉*（𝔸 = Σ η_a A_a B_a）。ゲージ条件と場の強さが一つの積から出る
    6. `mass_shell`（IX.9）：P P̄ = (p⁰)² − |p|²

  断り：3 と 4 は ℝⁿ 全体の C^∞ 関数（`SmoothBridge.Sm`）。方程式そのものは入力。1 点ごとの代数（1, 2, 5, 6）は値についての式
-/
import CFT.Foundations.QuaternionYangMills
import CFT.Foundations.SmoothFunctionDerivations

set_option maxHeartbeats 1000000

namespace CFT.QFlat

open Quaternion Finset CFT.QEinstein CFT.SmoothBridge

/-- 2 形式の電場の側 E_n = f_{n0} -/
def eo (f : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![f 1 0, f 2 0, f 3 0]
/-- 2 形式の磁場の側 B₁ = f₂₃、B₂ = f₃₁、B₃ = f₁₂ -/
def bo (f : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![f 2 3, f 3 1, f 1 2]

/-- 反対称な 2 形式は `FS E B` の形 -/
theorem two_form {f : Fin 4 → Fin 4 → ℝ} (h : ∀ m n, f m n = -f n m) (m n : Fin 4) : FS (eo f) (bo f) m n = f m n := by
  have z : ∀ m, f m m = 0 := fun m => by linarith [h m m]
  fin_cases m <;> fin_cases n <;> simp [FS, eo, bo, z] <;> linarith [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

/-- (I/2)(𝔉U − U𝔉†) = Σ_m η_m (Σ_n f_mn uⁿ) B_m -/
theorem contraction {f : Fin 4 → Fin 4 → ℝ} (h : ∀ m n, f m n = -f n m) (u : Fin 4 → ℝ) :
    (Complex.I / 2) • (CFT.QEinstein.im (eo f) (bo f) * vec u - vec u * dag (CFT.QEinstein.im (eo f) (bo f))) = vec fun m => eta m * ∑ n, f m n * u n := by
  simp only [← two_form h, Fin.sum_univ_four]
  have e1 : eo (fun m n => FS (eo f) (bo f) m n) = eo f := by
    funext k; fin_cases k <;> simp [eo, FS]
  ext <;> apply Complex.ext <;> simp [CFT.QEinstein.im, vec, dag, cc, eta, FS, eo, bo] <;> ring

theorem contraction_zero {f : Fin 4 → Fin 4 → ℝ} (h : ∀ m n, f m n = -f n m) (u : Fin 4 → ℝ) :
    CFT.QEinstein.im (eo f) (bo f) * vec u = vec u * dag (CFT.QEinstein.im (eo f) (bo f)) ↔ ∀ m, ∑ n, f m n * u n = 0 := by
  have e0 : ∀ m, eta m ≠ 0 := by intro m; fin_cases m <;> simp [eta]
  have I0 : (Complex.I / 2) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  have c := contraction h u
  constructor
  · intro H m
    rw [H, sub_self] at c
    have c0 : (Complex.I / 2) • (0 : ℍ[ℂ]) = 0 := by ext <;> simp
    rw [c0, ← vec_zero] at c
    have k : (0 : ℝ) = eta m * ∑ n, f m n * u n := congrFun (vec_inj c) m
    exact (mul_eq_zero.mp k.symm).resolve_left (e0 m)
  · intro H
    have z : (fun m => eta m * ∑ n, f m n * u n) = fun _ => 0 := funext fun m => by rw [H m, mul_zero]
    rw [z, vec_zero] at c
    have k := congrArg (fun y : ℍ[ℂ] => (Complex.I / 2)⁻¹ • y) c
    have c0 : (Complex.I / 2)⁻¹ • (0 : ℍ[ℂ]) = 0 := by ext <;> simp
    simp only [smul_smul, inv_mul_cancel₀ I0, one_smul, c0] at k
    exact sub_eq_zero.mp k

/-- 荷電粒子・荷電した塵の力の式。a は加速度（添字は上）、M は質量（密度）、Q は電荷（密度） -/
theorem lorentz_force {f : Fin 4 → Fin 4 → ℝ} (h : ∀ m n, f m n = -f n m) (u a : Fin 4 → ℝ) (M Q : ℝ) :
    (∀ m, M * (eta m * a m) = Q * ∑ n, f m n * u n) ↔
      (M : ℂ) • vec a = (Q * (Complex.I / 2) : ℂ) • (CFT.QEinstein.im (eo f) (bo f) * vec u - vec u * dag (CFT.QEinstein.im (eo f) (bo f))) := by
  have e2 : ∀ m, eta m * eta m = 1 := by intro m; fin_cases m <;> simp [eta]
  rw [← smul_smul, contraction h u, vec_smul, vec_smul]
  constructor
  · intro H
    refine congrArg vec (funext fun m => ?_)
    linear_combination eta m * H m - M * a m * e2 m
  · intro H m
    have k := congrFun (vec_inj H) m
    simp only at k
    linear_combination eta m * k + (Q * ∑ n, f m n * u n) * e2 m

/-! ### C^∞ の場 -/

/-- 点 x での F = dA の値 -/
noncomputable def fv (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) (m n : Fin 4) : ℝ :=
  ((pd 4 m (A n) - pd 4 n (A m) : Sm 4) : (Fin 4 → ℝ) → ℝ) x

theorem fv_anti (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) (m n : Fin 4) : fv A x m n = -fv A x n m := by
  unfold fv
  rw [← neg_sub (pd 4 m (A n)) (pd 4 n (A m))]
  simp

/-- IX.18：至る所で 𝔚U = U𝔚†（𝔚 は渦度 dw の四元数）なら、L_u dw = 0 -/
theorem kelvin_quaternion (w u : Fin 4 → Sm 4)
    (h : ∀ x, CFT.QEinstein.im (eo (fv w x)) (bo (fv w x)) * vec (fun n => (u n : (Fin 4 → ℝ) → ℝ) x)
      = vec (fun n => (u n : (Fin 4 → ℝ) → ℝ) x) * dag (CFT.QEinstein.im (eo (fv w x)) (bo (fv w x)))) (μ ν : Fin 4) :
    CFT.Fluid.lieOm (pd 4) w u μ ν = 0 := by
  refine kelvin_smooth 4 w u (fun ν => ?_) μ ν
  apply Subtype.ext
  funext x
  have k := (contraction_zero (fv_anti w x) _).mp (h x) ν
  have e : ((CFT.Fluid.iuOm (pd 4) w u ν : Sm 4) : (Fin 4 → ℝ) → ℝ) x = -∑ n, fv w x ν n * (u n : (Fin 4 → ℝ) → ℝ) x := by
    unfold CFT.Fluid.iuOm CFT.Fluid.om
    simp only [Fin.sum_univ_four, fv]
    simp
    ring
  rw [e, k, neg_zero]
  rfl

/-- IX.19：理想 MHD の条件 𝔉U = U𝔉† なら、磁束は流れに凍りつく（L_u F = 0） -/
theorem frozen_flux_quaternion (A u : Fin 4 → Sm 4)
    (h : ∀ x, CFT.QEinstein.im (eo (fv A x)) (bo (fv A x)) * vec (fun n => (u n : (Fin 4 → ℝ) → ℝ) x)
      = vec (fun n => (u n : (Fin 4 → ℝ) → ℝ) x) * dag (CFT.QEinstein.im (eo (fv A x)) (bo (fv A x)))) (μ ν : Fin 4) :
    CFT.Fluid.lieOm (pd 4) A u μ ν = 0 := kelvin_quaternion A u h μ ν

/-- 点 x での ∂_l F_mn の値 -/
noncomputable def dfv (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) (l m n : Fin 4) : ℝ :=
  ((pd 4 l (pd 4 m (A n) - pd 4 n (A m)) : Sm 4) : (Fin 4 → ℝ) → ℝ) x

theorem dfv_anti (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) (l m n : Fin 4) : dfv A x l m n = -dfv A x l n m := by
  unfold dfv
  have k : pd 4 l (pd 4 n (A m) - pd 4 m (A n)) = -pd 4 l (pd 4 m (A n) - pd 4 n (A m)) := by rw [← map_neg, neg_sub]
  rw [k]
  exact (neg_neg _).symm

/-- Bianchi の式 ∂_l F_mn + ∂_m F_nl + ∂_n F_lm = 0 -/
theorem dfv_cyc (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) (l m n : Fin 4) : dfv A x l m n + dfv A x m n l + dfv A x n l m = 0 := by
  have k : pd 4 l (pd 4 m (A n) - pd 4 n (A m)) + pd 4 m (pd 4 n (A l) - pd 4 l (A n)) + pd 4 n (pd 4 l (A m) - pd 4 m (A l)) = 0 := by
    simp only [map_sub]
    rw [pd_comm 4 l m (A n), pd_comm 4 l n (A m), pd_comm 4 m n (A l)]
    ring
  exact congrFun (congrArg Subtype.val k) x

/-- 真空の Maxwell の方程式 Σ_m η_m ∂_m F_mn = 0 ⇔ Σ_m η_m B̄_m ∂_m 𝔉 = 0（F = dA。Bianchi の式は自動） -/
theorem maxwell_quaternion (A : Fin 4 → Sm 4) (x : Fin 4 → ℝ) :
    (∀ n, ∑ m, eta m * dfv A x m m n = 0) ↔
      ∑ m, ((eta m : ℝ) : ℂ) • (star (B m) * CFT.QEinstein.im (eo (dfv A x m)) (bo (dfv A x m))) = 0 := by
  rw [dirac_iff]
  have K : ∀ y, Kf (fun m => eo (dfv A x m)) (fun m => bo (dfv A x m)) y = 0 := by
    intro y
    unfold Kf
    rw [Fin.sum_univ_four]
    fin_cases y <;> simp [FS, eo, bo, eta] <;>
      linarith [dfv_cyc A x 1 2 3, dfv_cyc A x 0 2 3, dfv_cyc A x 0 1 3, dfv_cyc A x 0 1 2, dfv_anti A x 0 1 2, dfv_anti A x 0 1 3, dfv_anti A x 0 2 3,
        dfv_anti A x 1 2 3, dfv_anti A x 1 0 2, dfv_anti A x 1 0 3, dfv_anti A x 2 0 1, dfv_anti A x 2 0 3, dfv_anti A x 2 1 3, dfv_anti A x 3 0 1,
        dfv_anti A x 3 0 2, dfv_anti A x 3 1 2]
  rw [and_iff_left K]
  refine forall_congr' fun n => ?_
  unfold Jf
  simp only [two_form (fun a b => dfv_anti A x _ a b)]

/-! ### ポテンシャルと質量殻 -/

/-- Σ_m η_m B̄_m ∂_m 𝔸 = −∂·A + I 𝔉*。a m n は ∂_m A_n の値 -/
theorem potential (a : Fin 4 → Fin 4 → ℝ) :
    ∑ m, ((eta m : ℝ) : ℂ) • (star (B m) * vec fun n => eta n * a m n)
      = ⟨((-∑ m, eta m * a m m : ℝ) : ℂ), 0, 0, 0⟩ + Complex.I • cc (CFT.QEinstein.im (eo fun m n => a m n - a n m) (bo fun m n => a m n - a n m)) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  ext <;> apply Complex.ext <;> simp [B, vec, eta, CFT.QEinstein.im, cc, eo, bo] <;> ring

/-- 質量殻 P P̄ = (p⁰)² − |p|² -/
theorem mass_shell (p : Fin 4 → ℝ) : vec p * star (vec p) = ⟨((p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) : ℝ) : ℂ), 0, 0, 0⟩ := by
  ext <;> apply Complex.ext <;> simp [vec, pow_two] <;> ring

end CFT.QFlat
