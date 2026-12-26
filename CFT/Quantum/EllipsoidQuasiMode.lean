/-
  楕円体の Dirac 作用素の近似の固有スピノル（VII.4 の道具）。

  定数スピノル s に、1 次の補正 W s = αq s + β γ(Bx)γ(x) s を足す（B = diag b、q = ⟨Bx, x⟩、β = −(N + 1)/(2N)、α = (N − 4)β/2）。
  定理（`Gam_Ws`）：Γ(W s) = −((N + 1)/2) q s。これが、1 次の摂動を打ち消す式。
-/
import CFT.Quantum.EllipsoidMoments

namespace CFT.EllipsoidSphere -- 再

open Finset Metric CFT.EllipsoidDirac CFT.SphereCalc CFT.SphereCalc.SV

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {γ : Eu N →L[ℝ] S →L[ℝ] S} {b : Fin N → ℝ}

/-- ベクトル Bx/|x| -/
noncomputable def bv (b : Fin N → ℝ) (x : Eu N) : Eu N := ∑ k, (b k * u k x) • eb k

/-- γ(Bx) を掛ける（定義） -/
noncomputable def Bu (γ : Eu N →L[ℝ] S →L[ℝ] S) (b : Fin N → ℝ) : SV N S →ₗ[ℝ] SV N S := ∑ k, b k • (U k ∘ₗ G γ k)

theorem Bu_apply (f : SV N S) : Bu γ b f = ∑ k, b k • U k (G γ k f) := by simp [Bu]

theorem G_at (j : Fin N) (f : SV N S) (w : sphere (0 : Eu N) 1) : (G γ j f).at' w = γ (eb j) (f.at' w) := A_at _ f w

theorem Bu_at (f : SV N S) (w : sphere (0 : Eu N) 1) : (Bu γ b f).at' w = γ (bv b w) (f.at' w) := by
  unfold bv
  rw [Bu_apply, sum_at, map_sum, ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_at, U_at, G_at, _root_.map_smul, ContinuousLinearMap.smul_apply, mul_smul]

theorem bv_coord (b : Fin N → ℝ) (x : Eu N) (j : Fin N) : bv b x j = b j * u j x := by
  have h : bv b x j = ∑ k, ((b k * u k x) • (eb k : Eu N)) j :=
    map_sum (EuclideanSpace.proj j : Eu N →L[ℝ] ℝ) (fun k => (b k * u k x) • (eb k : Eu N)) univ
  rw [h]
  simp [coord_eb]

theorem inner_bv (b : Fin N → ℝ) (w : sphere (0 : Eu N) 1) : ⟪bv b (w : Eu N), (w : Eu N)⟫ = qF b w := by
  rw [inner_coord]
  exact sum_congr rfl fun j _ => by rw [bv_coord, u_sp]; ring

theorem norm_bv (b : Fin N → ℝ) (w : sphere (0 : Eu N) 1) : ‖bv b (w : Eu N)‖ ^ 2 = pF b w := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]
  exact sum_congr rfl fun j _ => by rw [bv_coord]; ring

/-- 補題（軽）：⟨γ(v)γ(w)s, s⟩ = ⟨v, w⟩|s|² -/
theorem inner_cc (hγ : IsCliff γ) (v w : Eu N) (s : S) : ⟪γ v (γ w s), s⟫ = ⟪v, w⟫ * ‖s‖ ^ 2 := by
  have h1 : ⟪γ v (γ w s), s⟫ = ⟪γ w (γ v s), s⟫ := by rw [hγ.symm, hγ.symm w, real_inner_comm]
  have h2 := congrArg (fun r => ⟪r, s⟫) (hγ.rel v w s)
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  linarith

/-! ### Γ(W s) の計算 -/

theorem cu_Bu (hγ : IsCliff γ) (f : SV N S) : cu γ (Bu γ b f) = (2 : ℝ) • mulF (qF b) (qF_sm b) f - Bu γ b (cu γ f) := ext' fun w => by
  rw [cu_at, Bu_at, sub_at, smul_at, mulF_at, Bu_at, cu_at, eq_sub_iff_add_eq, hγ.rel, real_inner_comm, inner_bv, smul_smul]

theorem cu_mulF (a : Eu N → ℝ) (ha : Sm a) (f : SV N S) : cu γ (mulF a ha f) = mulF a ha (cu γ f) := ext' fun w => by
  rw [cu_at, mulF_at, mulF_at, cu_at, _root_.map_smul]

theorem Pd_q (s : S) : Pd γ (mulF (qF b) (qF_sm b) (co s : SV N S)) = (2 : ℝ) • Bu γ b (co s) - (2 : ℝ) • mulF (qF b) (qF_sm b) (cu γ (co s)) :=
  ext' fun w => by
    have e : ∀ j, (G γ j (D j (mulF (qF b) (qF_sm b) (co s : SV N S)))).at' w = (2 : ℝ) • (b j • u j w • γ (eb j) s) - (2 * qF b w) • u j w • γ (eb j) s :=
      fun j => by
        rw [G_at, D_mulF, D_co, map_zero, add_zero, mulF_at, co_at, d_qF b j (sph_ne w), _root_.map_smul]
        module
    rw [Pd_apply, sum_at]
    simp only [e, sum_sub_distrib]
    rw [sub_at, smul_at, smul_at, mulF_at, Bu_apply, cu_apply, sum_at, sum_at, smul_smul, ← smul_sum, ← smul_sum]
    simp only [smul_at, U_at, G_at, co_at]

theorem D_cu_co (j : Fin N) (s : S) : D j (cu γ (co s : SV N S)) = G γ j (co s) - U j (cu γ (co s)) := by
  have e : D j (cu γ (co s : SV N S)) = (∑ k, U k (G γ k (D j (co s)))) + G γ j (co s) - U j (cu γ (co s)) := by
    rw [cu_apply, map_sum, map_sum]
    simp only [D_U, D_G, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [e]
  simp only [D_co, map_zero, sum_const_zero, zero_add]

theorem D_Bu (j : Fin N) (f : SV N S) : D j (Bu γ b f) = Bu γ b (D j f) + b j • G γ j f - U j (Bu γ b f) := by
  rw [Bu_apply, Bu_apply, map_sum, map_sum]
  have e : ∀ k, D j (b k • U k (G γ k f)) = b k • U k (G γ k (D j f)) + (if k = j then b j • G γ j f else 0) - U j (b k • U k (G γ k f)) := fun k => by
    rw [map_smul, D_U, D_G, map_smul]
    split_ifs with h
    · rw [h]; module
    · module
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem G_Bu (hγ : IsCliff γ) (j : Fin N) (f : SV N S) : G γ j (Bu γ b f) = (2 * b j) • U j f - Bu γ b (G γ j f) := ext' fun w => by
  have h : ⟪(eb j : Eu N), bv b (w : Eu N)⟫ = b j * u j w := by rw [real_inner_comm, inner_eb, bv_coord]
  rw [G_at, Bu_at, sub_at, smul_at, U_at, Bu_at, G_at, eq_sub_iff_add_eq, hγ.rel, h, smul_smul]
  congr 1
  ring

/-- 補題（中）：P(γ(Bx)γ(x)s) -/
theorem Pd_Bu (hγ : IsCliff γ) (hb : ∑ j, b j = 0) (s : S) : Pd γ (Bu γ b (cu γ (co s : SV N S)))
    = (3 - (N : ℝ)) • Bu γ b (co s) - (2 : ℝ) • mulF (qF b) (qF_sm b) (cu γ (co s)) - cu γ (Bu γ b (cu γ (co s))) := by
  set g : SV N S := cu γ (co s)
  have hP : Pd γ g = ((N : ℝ) - 1) • co s := by
    have h : Pd γ (co s : SV N S) = 0 := by rw [Pd_apply]; simp only [D_co, map_zero, sum_const_zero]
    rw [Pd_cu hγ, h, map_zero, sub_zero]
  have e : ∀ j, G γ j (D j (Bu γ b g)) = (2 : ℝ) • (b j • U j (G γ j (co s))) - (2 : ℝ) • (b j • U j (U j g)) - Bu γ b (G γ j (D j g)) + b j • g - U j (G γ j (Bu γ b g)) :=
    fun j => by
      rw [D_Bu, map_sub, map_add, map_smul, G_sq hγ, G_Bu hγ, ← U_G j j (Bu γ b g), D_cu_co]
      simp only [map_sub, smul_sub]
      module
  have q : ∑ j, b j • U j (U j g) = mulF (qF b) (qF_sm b) g := ext' fun w => by
    rw [sum_at, mulF_at]
    unfold qF
    rw [sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_at, U_at, U_at]
    module
  rw [Pd_apply]
  simp only [e, sum_add_distrib, sum_sub_distrib]
  rw [← smul_sum, ← smul_sum, ← Bu_apply, q, ← map_sum, ← Pd_apply, hP, ← sum_smul, hb, zero_smul, ← cu_apply, map_smul]
  module

theorem Gam_q (hγ : IsCliff γ) (s : S) : Gam γ (mulF (qF b) (qF_sm b) (co s : SV N S)) = (2 : ℝ) • Bu γ b (cu γ (co s)) - (2 : ℝ) • mulF (qF b) (qF_sm b) (co s) := by
  rw [Gam_apply, Pd_q, map_sub, map_smul, map_smul, cu_mulF, cu_cu hγ, cu_Bu hγ]
  module

theorem Gam_Bu (hγ : IsCliff γ) (hb : ∑ j, b j = 0) (s : S) : Gam γ (Bu γ b (cu γ (co s : SV N S)))
    = (4 - (N : ℝ)) • Bu γ b (cu γ (co s)) + (2 * (N : ℝ) - 4) • mulF (qF b) (qF_sm b) (co s) := by
  rw [Gam_apply, Pd_Bu hγ hb, map_sub, map_sub, map_smul, map_smul, cu_mulF, cu_cu hγ, cu_cu hγ, cu_Bu hγ]
  module

/-- β = −(N + 1)/(2N)（定義） -/
noncomputable def be (N : ℕ) : ℝ := -((N : ℝ) + 1) / (2 * N)
/-- α = (N − 4)β/2（定義） -/
noncomputable def al (N : ℕ) : ℝ := ((N : ℝ) - 4) * be N / 2

/-- 1 次の補正 W s = αq s + βγ(Bx)γ(x)s（定義） -/
noncomputable def Ws (γ : Eu N →L[ℝ] S →L[ℝ] S) (b : Fin N → ℝ) : S →ₗ[ℝ] SV N S :=
  al N • (mulF (qF b) (qF_sm b) ∘ₗ co) + be N • (Bu γ b ∘ₗ cu γ ∘ₗ co)

theorem Ws_apply (s : S) : Ws γ b s = al N • mulF (qF b) (qF_sm b) (co s) + be N • Bu γ b (cu γ (co s)) := rfl

/-- 定理（中・主）：Γ(W s) = −((N + 1)/2) q s -/
theorem Gam_Ws (hγ : IsCliff γ) (hN : N ≠ 0) (hb : ∑ j, b j = 0) (s : S) :
    Gam γ (Ws γ b s) = -(((N : ℝ) + 1) / 2) • mulF (qF b) (qF_sm b) (co s) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Ws_apply, map_add, map_smul, map_smul, Gam_q hγ, Gam_Bu hγ hb]
  have e1 : al N * 2 + be N * (4 - N) = 0 := by unfold al; ring
  have e2 : al N * -2 + be N * (2 * N - 4) = -((N + 1) / 2) := by
    have : al N * -2 + be N * (2 * N - 4) = N * be N := by unfold al; ring
    rw [this]
    unfold be
    field_simp
    ring
  rw [← e2]
  have e3 : ∀ X Y : SV N S, al N • ((2 : ℝ) • X - (2 : ℝ) • Y) + be N • ((4 - (N : ℝ)) • X + (2 * (N : ℝ) - 4) • Y)
      = (al N * 2 + be N * (4 - N)) • X + (al N * -2 + be N * (2 * N - 4)) • Y := fun X Y => by module
  rw [e3, e1, zero_smul, zero_add]

/-! ### 一点での値 -/

theorem Ws_at (s : S) (w : sphere (0 : Eu N) 1) : (Ws γ b s).at' w = (al N * qF b w) • s + be N • γ (bv b w) (γ (w : Eu N) s) := by
  rw [Ws_apply, add_at, smul_at, smul_at, mulF_at, Bu_at, cu_at, co_at, smul_smul]

/-- ⟨W s, s⟩ = (α + β)q|s|² -/
theorem Ws_inner (hγ : IsCliff γ) (s : S) (w : sphere (0 : Eu N) 1) :
    ⟪(Ws γ b s).at' w, s⟫ = (al N + be N) * qF b w * ‖s‖ ^ 2 := by
  rw [Ws_at, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_cc hγ, inner_bv, real_inner_self_eq_norm_sq]
  ring

/-- |W s|² = ((α² + 2αβ)q² + β²p)|s|² -/
theorem Ws_norm (hγ : IsCliff γ) (s : S) (w : sphere (0 : Eu N) 1) :
    ⟪(Ws γ b s).at' w, (Ws γ b s).at' w⟫ = ((al N ^ 2 + 2 * al N * be N) * (qF b w * qF b w) + be N ^ 2 * pF b w) * ‖s‖ ^ 2 := by
  have h1 : ⟪γ (bv b w) (γ (w : Eu N) s), γ (bv b w) (γ (w : Eu N) s)⟫ = pF b w * ‖s‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, cliff_norm hγ, cliff_norm hγ, sph_norm, norm_bv]
    ring
  rw [Ws_at]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [h1, real_inner_comm (γ (bv b w) (γ (w : Eu N) s)) s, inner_cc hγ, inner_bv, real_inner_self_eq_norm_sq]
  ring

end CFT.EllipsoidSphere
