/-
  X.10-C（1）：定数の双線形形式 K を単位球面に制限した計量の Ricci 曲率とスカラー曲率（微分の値からの計算）。

  枠 b の座標の y = 0 で、M_ij = K(b_i, b_j)、r_i = K(ω, b_i)、β = K(ω, ω)、I = M⁻¹、z = I r、γ = Σ r_i z_i とおくと
    ∂_c g_ij = −δ_ci r_j − δ_cj r_i、 Γ^a_bc = −δ_bc z_a、 R_bd = (β − γ)((tr I)δ_bd − I_bd)、 R = (β − γ)((tr I)² − Σ I_ij²)。
  主曲率についての Gauss の式を、外の空間を使わずに座標の Christoffel 記号から出したもの。
-/
import CFT.Unification.SphereFirstVariation

namespace CFT.SphereVar

open Finset

set_option maxHeartbeats 1000000

variable {n : ℕ}

/-- 補題（軽）：δ との和 -/
theorem kd_pick (e : Fin n) (F : Fin n → ℝ) : ∑ q, kd e q * F q = F e := by
  unfold kd
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ e)]

/-- ∂_c g_ij の値（定義） -/
def Dc (r : Fin n → ℝ) (c i j : Fin n) : ℝ := -(kd c i * r j) - kd c j * r i

/-- ∂_x∂_c g_ij の値（定義） -/
noncomputable def Hc (M : Fin n → Fin n → ℝ) (β : ℝ) (x c i j : Fin n) : ℝ :=
  -(1 / 2) * (kd c i * M x j + kd x i * M c j + kd x c * M i j) + kd c i * kd x j * β + kd x i * kd c j * β
    - (1 / 2) * (kd c j * M i x + kd x j * M i c + kd x c * M i j)

theorem chr1_Dc (r : Fin n → ℝ) (a b c : Fin n) : chr1 (Dc r) a b c = -(kd b c * r a) := by
  unfold chr1 Dc
  rw [kd_comm b a, kd_comm c a, kd_comm c b]
  ring

theorem chr1_Hc {M : Fin n → Fin n → ℝ} (Ms : ∀ i j, M i j = M j i) (β : ℝ) (e f b d : Fin n) :
    chr1 (Hc M β e) f b d = -(1 / 2) * (kd b d * M f e + kd e b * M f d + kd e d * M f b) + β * kd b d * kd e f := by
  unfold chr1 Hc
  rw [Ms e f, Ms e b, Ms e d, Ms d b, Ms d f, Ms b f, kd_comm d b, kd_comm f b, kd_comm f d]
  ring

section calc_

variable {I M : Fin n → Fin n → ℝ} {r z : Fin n → ℝ} {β γ : ℝ}

theorem jG_Dc (hz : ∀ a, z a = ∑ f, I a f * r f) (a b c : Fin n) : jG I (Dc r) a b c = -(kd b c * z a) := by
  unfold jG
  rw [hz, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [chr1_Dc]
  ring

theorem jdI_Dc (Is : ∀ i j, I i j = I j i) (hz : ∀ a, z a = ∑ f, I a f * r f) (e a f : Fin n) :
    jdI I (Dc r) e a f = I a e * z f + z a * I e f := by
  unfold jdI
  have h : ∀ p, ∑ q, I a p * Dc r e p q * I q f = -(z f) * (kd e p * I a p) - I e f * (I a p * r p) := fun p => by
    have e1 : ∀ q, I a p * Dc r e p q * I q f = -(I a p * kd e p) * (I f q * r q) - (I a p * r p) * (kd e q * I q f) := fun q => by
      unfold Dc
      rw [Is f q]
      ring
    simp only [e1]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kd_pick, ← hz]
    ring
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kd_pick, ← hz]
  ring

theorem jdG_Dc (Is : ∀ i j, I i j = I j i) (Ms : ∀ i j, M i j = M j i) (hI : ∀ a e, ∑ f, I a f * M f e = kd a e)
    (hz : ∀ a, z a = ∑ f, I a f * r f) (hγ : γ = ∑ f, r f * z f) (e a b d : Fin n) :
    jdG I (Dc r) (Hc M β) e a b d
      = kd b d * ((β - γ) * I a e - z a * z e) - 1 / 2 * (kd b d * kd a e + kd e b * kd a d + kd e d * kd a b) := by
  unfold jdG
  have h : ∀ f, jdI I (Dc r) e a f * chr1 (Dc r) f b d + I a f * chr1 (Hc M β e) f b d
      = -(kd b d * I a e) * (r f * z f) + -(kd b d * z a) * (I e f * r f) + -(1 / 2) * kd b d * (I a f * M f e)
        + -(1 / 2) * kd e b * (I a f * M f d) + -(1 / 2) * kd e d * (I a f * M f b) + β * kd b d * (kd e f * I a f) := fun f => by
    rw [jdI_Dc Is hz, chr1_Dc, chr1_Hc Ms]
    ring
  simp only [h, sum_add_distrib, ← mul_sum]
  rw [← hγ, ← hz, hI, hI, hI, kd_pick]
  ring

/-- 定理（重）：Ricci 曲率 -/
theorem jRic_const (Is : ∀ i j, I i j = I j i) (Ms : ∀ i j, M i j = M j i) (hI : ∀ a e, ∑ f, I a f * M f e = kd a e)
    (hz : ∀ a, z a = ∑ f, I a f * r f) (hγ : γ = ∑ f, r f * z f) (b d : Fin n) :
    jRic I (Dc r) (Hc M β) b d = (β - γ) * (kd b d * ∑ a, I a a - I b d) := by
  unfold jRic
  have h : ∀ a, jdG I (Dc r) (Hc M β) a a b d - jdG I (Dc r) (Hc M β) d a b a
      + ∑ f, (jG I (Dc r) a a f * jG I (Dc r) f b d - jG I (Dc r) a d f * jG I (Dc r) f b a)
      = ((β - γ) * kd b d) * I a a - (β - γ) * (kd b a * I a d) := fun a => by
    have s : ∑ f, (jG I (Dc r) a a f * jG I (Dc r) f b d - jG I (Dc r) a d f * jG I (Dc r) f b a)
        = kd b d * z a * z a - kd b a * z a * z d := by
      have e1 : ∀ f, jG I (Dc r) a a f * jG I (Dc r) f b d - jG I (Dc r) a d f * jG I (Dc r) f b a
          = (kd b d * z a) * (kd a f * z f) - (kd b a * z a) * (kd d f * z f) := fun f => by
        rw [jG_Dc hz, jG_Dc hz, jG_Dc hz, jG_Dc hz]
        ring
      simp only [e1]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kd_pick, kd_pick]
    rw [s, jdG_Dc Is Ms hI hz hγ, jdG_Dc Is Ms hI hz hγ, kd_self, kd_comm d b, kd_comm d a, kd_comm b a]
    ring
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kd_pick]
  ring

/-- 定理（重）：スカラー曲率 -/
theorem jScal_const (Is : ∀ i j, I i j = I j i) (Ms : ∀ i j, M i j = M j i) (hI : ∀ a e, ∑ f, I a f * M f e = kd a e)
    (hz : ∀ a, z a = ∑ f, I a f * r f) (hγ : γ = ∑ f, r f * z f) :
    jScal I (Dc r) (Hc M β) = (β - γ) * ((∑ a, I a a) ^ 2 - ∑ i, ∑ j, I i j ^ 2) := by
  unfold jScal
  have h : ∀ b, ∑ d, I b d * jRic I (Dc r) (Hc M β) b d
      = (β - γ) * (∑ a, I a a) * I b b - (β - γ) * ∑ d, I b d ^ 2 := fun b => by
    have e1 : ∀ d, I b d * jRic I (Dc r) (Hc M β) b d
        = (β - γ) * (∑ a, I a a) * (kd b d * I b d) - (β - γ) * I b d ^ 2 := fun d => by
      rw [jRic_const Is Ms hI hz hγ]
      ring
    simp only [e1]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, kd_pick]
  simp only [h]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

end calc_

end CFT.SphereVar
