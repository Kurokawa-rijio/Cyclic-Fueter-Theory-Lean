/-
  共形な計量のスカラー曲率と、その積分（X.10-B の定理 A）。

  球面の上の共形な計量 u²g₀（u > 0、C²）について、座標の Christoffel 記号から作ったスカラー曲率は
      R = (n(n−1)u² − 2(n−1)uΔ_S u − (n−1)(n−4)|∇_S u|²)/u⁴            （`conf_scal`）
  w^{4/(n−2)}g₀ の形では
      R = w^{−(n+2)/(n−2)}(−a Δ_S w + n(n−1)w)、a = 4(n−1)/(n−2)          （`scal_confW`）
  したがって ∫R√g = ∫(a|∇_S w|² + n(n−1)w²) = `yamNum n w`（`total_scal_confW`）。
-/
import CFT.Unification.SphereFirstVariation
import CFT.Unification.SphereYamabe

namespace CFT.SphereVar -- 共形な計量のスカラー曲率（X.10-B、定理 A）。監査ずみの組。

open Finset Filter Topology

set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 3

section algebra

variable {n : ℕ}

/-- 補題（中）：U²δ の逆行列 -/
theorem mInv_conf {U : ℝ} (hU : U ≠ 0) :
    mInv (fun a b : Fin n => U ^ 2 * kd a b) = fun a b => (U⁻¹) ^ 2 * kd a b := by
  have h : (Matrix.of fun a b : Fin n => (U⁻¹) ^ 2 * kd a b) * (Matrix.of fun a b : Fin n => U ^ 2 * kd a b) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    show ∑ c, (U⁻¹) ^ 2 * kd a c * (U ^ 2 * kd c b) = kd a b
    have h1 : ∀ c, (U⁻¹) ^ 2 * kd a c * (U ^ 2 * kd c b) = kd a c * kd c b := by
      intro c
      field_simp
      ring
    rw [sum_congr rfl fun c _ => h1 c, sum_kd_left a fun c => kd c b]
  funext a b
  unfold mInv
  rw [Matrix.inv_eq_left_inv h]
  rfl

/-- 補題（中）：U²δ の行列式 -/
theorem mDet_conf (U : ℝ) : mDet (fun a b : Fin n => U ^ 2 * kd a b) = (U ^ 2) ^ n := by
  have h : (Matrix.of fun a b : Fin n => U ^ 2 * kd a b) = U ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rfl
  unfold mDet
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- 補題（重、計算）：共形平坦な計量の Christoffel 記号の二次の項の縮約 -/
theorem conf_GG (v : Fin n → ℝ) (b : Fin n) {G : Fin n → Fin n → Fin n → ℝ}
    (hG : ∀ a b c, G a b c = v b * kd a c + v c * kd a b - v a * kd b c) :
    ∑ a, ∑ f, (G a a f * G f b b - G a b f * G f b a)
      = (n : ℝ) * (2 * v b ^ 2 - ∑ f, v f ^ 2) - (((n : ℝ) + 2) * v b ^ 2 - 2 * ∑ f, v f ^ 2) := by
  have h1 : ∀ a, ∑ f, G a a f * G f b b = 2 * v b ^ 2 - ∑ f, v f ^ 2 := by
    intro a
    have h : ∀ f, G a a f * G f b b = kd b f * (2 * v b * v f) - v f ^ 2 := by
      intro f
      rw [hG, hG, kd_self, kd_self, kd_comm f b]
      ring
    rw [sum_congr rfl fun f _ => h f, sum_sub_distrib, sum_kd_left]
    ring
  have h2 : ∀ a, ∑ f, G a b f * G f b a = v b ^ 2 + kd a b * (2 * v a * v b - ∑ f, v f ^ 2) - v a ^ 2 := by
    intro a
    have hk : kd a b * kd a b = kd a b := by
      unfold kd
      split_ifs <;> ring
    have h : ∀ f, G a b f * G f b a = kd a f * (v b * (v b * kd a f + v a * kd b f - v f * kd a b))
        + kd a f * (kd a b * v f * v b) + kd b f * (kd a b * v f * v a) - kd a b * v f ^ 2
        - kd b f * (v a * (v b * kd a f + v a * kd b f - v f * kd a b)) := by
      intro f
      rw [hG, hG, kd_comm f a, kd_comm f b, kd_comm b a]
      linear_combination (-(v f ^ 2)) * hk
    rw [sum_congr rfl fun f _ => h f]
    simp only [sum_add_distrib, sum_sub_distrib, sum_kd_left, ← mul_sum, kd_self]
    rw [kd_comm b a]
    ring
  have h3 : ∀ a, ∑ f, (G a a f * G f b b - G a b f * G f b a) = (2 * v b ^ 2 - ∑ f, v f ^ 2)
      - (v b ^ 2 + kd a b * (2 * v a * v b - ∑ f, v f ^ 2) - v a ^ 2) := fun a => by
    rw [sum_sub_distrib, h1, h2]
  rw [sum_congr rfl fun a _ => h3 a]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const_fin]
  rw [sum_kd_left' b fun a => 2 * v a * v b - ∑ f, v f ^ 2]
  ring

/-- 定理（重）：g = U²δ、∂_c g = 2U p_c δ、∂_e∂_c g = (2p_e p_c + 2U q_ec)δ のスカラー曲率 -/
theorem jScal_conf {U : ℝ} (hU : U ≠ 0) (p : Fin n → ℝ) (q : Fin n → Fin n → ℝ) :
    jScal (mInv fun a b : Fin n => U ^ 2 * kd a b) (fun c a b => 2 * U * p c * kd a b)
        (fun x c a b => (2 * p x * p c + 2 * U * q x c) * kd a b)
      = (-(2 * ((n : ℝ) - 1)) * U * ∑ a, q a a - ((n : ℝ) - 1) * ((n : ℝ) - 4) * ∑ a, p a ^ 2) / U ^ 4 := by
  rw [mInv_conf hU]
  set w := U⁻¹ with hw
  have hwU : w * U = 1 := inv_mul_cancel₀ hU
  set I : Fin n → Fin n → ℝ := fun a b => w ^ 2 * kd a b with hI
  set D : Fin n → Fin n → Fin n → ℝ := fun c a b => 2 * U * p c * kd a b with hD
  set H : Fin n → Fin n → Fin n → Fin n → ℝ := fun x c a b => (2 * p x * p c + 2 * U * q x c) * kd a b with hH
  have sI : ∀ (a : Fin n) (f : Fin n → ℝ), ∑ d, I a d * f d = w ^ 2 * f a := by
    intro a f
    have h : ∀ d, I a d * f d = w ^ 2 * (kd a d * f d) := fun d => by
      rw [hI]
      ring
    rw [sum_congr rfl fun d _ => h d, ← mul_sum, sum_kd_left]
  have c1 : ∀ a b c, chr1 D a b c = U * (p b * kd a c + p c * kd a b - p a * kd b c) := by
    intro a b c
    unfold chr1
    rw [hD]
    ring
  have hG : ∀ a b c, jG I D a b c = (w * p b) * kd a c + (w * p c) * kd a b - (w * p a) * kd b c := by
    intro a b c
    unfold jG
    rw [sI a fun d => chr1 D d b c, c1]
    linear_combination (w * (p b * kd a c + p c * kd a b - p a * kd b c)) * hwU
  have hdI : ∀ c a b, jdI I D c a b = -(2 * w ^ 3 * p c * kd a b) := by
    intro c a b
    unfold jdI
    congr 1
    have h1 : ∀ x, ∑ y, I a x * D c x y * I y b = I a x * (2 * U * p c * w ^ 2 * kd x b) := by
      intro x
      have h2 : ∀ y, I a x * D c x y * I y b = kd x y * (I a x * (2 * U * p c * w ^ 2 * kd y b)) := fun y => by
        rw [hI, hD]
        ring
      rw [sum_congr rfl fun y _ => h2 y, sum_kd_left]
    rw [sum_congr rfl fun x _ => h1 x, sI a fun x => 2 * U * p c * w ^ 2 * kd x b]
    linear_combination (2 * w ^ 3 * p c * kd a b) * hwU
  have c2 : ∀ x f b d, chr1 (H x) f b d = (p x * p b + U * q x b) * kd f d + (p x * p d + U * q x d) * kd f b
      - (p x * p f + U * q x f) * kd b d := by
    intro x f b d
    unfold chr1
    rw [hH]
    ring
  obtain ⟨Q, hQd⟩ : ∃ Q : Fin n → Fin n → ℝ, ∀ x b, Q x b = w ^ 2 * (U * q x b - p x * p b) := ⟨_, fun _ _ => rfl⟩
  have hdG : ∀ x a b d, jdG I D H x a b d = Q x b * kd a d + Q x d * kd a b - Q x a * kd b d := by
    intro x a b d
    unfold jdG
    rw [sum_add_distrib, sI a fun f => chr1 (H x) f b d, c2]
    have h1 : ∀ f, jdI I D x a f * chr1 D f b d = kd a f * (-(2 * w ^ 3 * p x) * chr1 D f b d) := fun f => by
      rw [hdI]
      ring
    rw [sum_congr rfl fun f _ => h1 f, sum_kd_left a fun f => -(2 * w ^ 3 * p x) * chr1 D f b d, c1]
    rw [hQd, hQd, hQd]
    linear_combination (-(2 * w ^ 2 * p x) * (p b * kd a d + p d * kd a b - p a * kd b d)) * hwU
  have hRic : ∀ b, jRic I D H b b = 2 * Q b b - ∑ a, Q a a - (n : ℝ) * Q b b
      + ((n : ℝ) * (2 * (w * p b) ^ 2 - ∑ f, (w * p f) ^ 2)
        - (((n : ℝ) + 2) * (w * p b) ^ 2 - 2 * ∑ f, (w * p f) ^ 2)) := by
    intro b
    unfold jRic
    rw [sum_add_distrib, conf_GG (fun a => w * p a) b (G := jG I D) hG]
    congr 1
    have h1 : ∀ a, jdG I D H a a b b - jdG I D H b a b a = kd a b * (2 * Q a b) - Q a a - Q b b := by
      intro a
      rw [hdG, hdG, kd_self, kd_self, kd_comm b a]
      ring
    rw [sum_congr rfl fun a _ => h1 a, sum_sub_distrib, sum_sub_distrib, sum_kd_left' b fun a => 2 * Q a b,
      sum_const_fin]
  unfold jScal
  have h2 : ∀ b, ∑ d, I b d * jRic I D H b d = w ^ 2 * jRic I D H b b := fun b => sI b fun d => jRic I D H b d
  rw [sum_congr rfl fun b _ => h2 b, ← mul_sum]
  simp only [hRic]
  have hQ : ∑ a, Q a a = w ^ 2 * (U * ∑ a, q a a - ∑ a, p a ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by
      rw [hQd]
      ring
  have hP : ∑ f, (w * p f) ^ 2 = w ^ 2 * ∑ a, p a ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => mul_pow _ _ _
  simp only [sum_add_distrib, sum_sub_distrib, sum_const_fin, ← mul_sum]
  rw [hQ, hP]
  have h4 : (U ^ 4)⁻¹ = w ^ 4 := by rw [hw, inv_pow]
  rw [div_eq_mul_inv, h4]
  ring

end algebra

section generic

variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- 補題（軽）：引数を止めた微分 -/
theorem fderiv_applied {G : V N → V N →L[ℝ] F} {x : V N} (hG : DifferentiableAt ℝ G x) (w y : V N) :
    fderiv ℝ (fun z => G z w) x y = fderiv ℝ G x y w := by
  have h := hG.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  rw [h.fderiv]
  simp

/-- 補題（軽）：h(x)•c の微分 -/
theorem fderiv_smulB (c : F) {h : V N → ℝ} {x : V N} (hh : DifferentiableAt ℝ h x) (w : V N) :
    fderiv ℝ (fun y => h y • c) x w = fderiv ℝ h x w • c := by
  rw [(hh.hasFDerivAt.smul_const c).fderiv, ContinuousLinearMap.smulRight_apply]

/-- 補題（中）：h(x)•c の二階微分 -/
theorem fderiv2_smulB (c : F) {h : V N → ℝ} {x : V N} (hh : ContDiffAt ℝ 2 h x) (y w : V N) :
    fderiv ℝ (fderiv ℝ fun z => h z • c) x y w = D2 h x y w • c := by
  have h1 : ContDiffAt ℝ 2 (fun z => h z • c) x := hh.smul contDiffAt_const
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun z => h z • c) x :=
    (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h3 : DifferentiableAt ℝ (fderiv ℝ h) x := (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  rw [← fderiv_applied h2 w y]
  have h4 : (fun z => fderiv ℝ (fun z => h z • c) z w) =ᶠ[𝓝 x] fun z => fderiv ℝ h z w • c := by
    filter_upwards [hh.eventually (by simp)] with z hz
    exact fderiv_smulB c (hz.differentiableAt (by norm_num)) w
  have h5 : DifferentiableAt ℝ (fun z => fderiv ℝ h z w) x := h3.clm_apply (differentiableAt_const w)
  rw [h4.fderiv_eq, fderiv_smulB c h5, fderiv_applied h3]
  rfl

/-- 補題（中）：u² の一階微分 -/
theorem fderiv_sq {u : V N → ℝ} {x : V N} (hu : DifferentiableAt ℝ u x) (w : V N) :
    fderiv ℝ (fun y => u y * u y) x w = 2 * u x * fderiv ℝ u x w := by
  rw [(hu.hasFDerivAt.mul hu.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- 補題（中）：u² の二階微分 -/
theorem D2_sq {u : V N → ℝ} {x : V N} (hu : ContDiffAt ℝ 2 u x) (y w : V N) :
    D2 (fun z => u z * u z) x y w = 2 * fderiv ℝ u x y * fderiv ℝ u x w + 2 * u x * D2 u x y w := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun z => u z * u z) x :=
    ((hu.mul hu).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h3 : DifferentiableAt ℝ (fderiv ℝ u) x := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold D2
  rw [← fderiv_applied h2 w y]
  have h4 : (fun z => fderiv ℝ (fun z => u z * u z) z w) =ᶠ[𝓝 x] fun z => 2 * u z * fderiv ℝ u z w := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact fderiv_sq (hz.differentiableAt (by norm_num)) w
  have h5 : DifferentiableAt ℝ (fun z => fderiv ℝ u z w) x := h3.clm_apply (differentiableAt_const w)
  rw [h4.fderiv_eq, ((hu1.hasFDerivAt.const_mul 2).mul h5.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_applied h3]
  ring

end generic

section sphere

variable {n : ℕ}

/-- 共形な計量 u²g₀ の双線形形式の場（定義） -/
noncomputable def KC (u : V (n + 1) → ℝ) (x : V (n + 1)) : BF (n + 1) := (u x * u x) • ipB (n + 1)

/-- 補題（軽）：その値 -/
theorem KC_apply (u : V (n + 1) → ℝ) (x a b : V (n + 1)) : KC u x a b = u x ^ 2 * ip a b := by
  unfold KC
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ipB_apply, smul_eq_mul, pow_two]

/-- 補題（軽）：滑らかさ -/
theorem contDiffAt_KC {u : V (n + 1) → ℝ} {x : V (n + 1)} (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 2 (KC u) x :=
  (hu.mul hu).smul contDiffAt_const

variable {u : V (n + 1) → ℝ} {ω : V (n + 1)} {b : Fin n → V (n + 1)}

/-- 定理（重）：共形な計量の y = 0 での (g, ∂g, ∂∂g) -/
theorem jet_KC (hu : ContDiffAt ℝ 2 u ω) (hb : IsFr ω b) :
    jet (KC u) ω b = (fun i j => u ω ^ 2 * kd i j, fun c i j => 2 * u ω * fderiv ℝ u ω (b c) * kd i j,
      fun x c i j => (2 * fderiv ℝ u ω (b x) * fderiv ℝ u ω (b c)
        + 2 * u ω * (D2 u ω (b x) (b c) - kd x c * (fderiv ℝ u ω ω + u ω / 2))) * kd i j) := by
  have hu1 : DifferentiableAt ℝ u ω := hu.differentiableAt (by norm_num)
  have d1 : ∀ w p q, fderiv ℝ (KC u) ω w p q = 2 * u ω * fderiv ℝ u ω w * ip p q := by
    intro w p q
    have h : fderiv ℝ (KC u) ω w = fderiv ℝ (fun y => u y * u y) ω w • ipB (n + 1) :=
      fderiv_smulB (ipB (n + 1)) (hu1.mul hu1) w
    rw [h, fderiv_sq hu1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ipB_apply, smul_eq_mul]
  have d2 : ∀ y w p q, fderiv ℝ (fderiv ℝ (KC u)) ω y w p q
      = (2 * fderiv ℝ u ω y * fderiv ℝ u ω w + 2 * u ω * D2 u ω y w) * ip p q := by
    intro y w p q
    have h : fderiv ℝ (fderiv ℝ (KC u)) ω y w = D2 (fun y => u y * u y) ω y w • ipB (n + 1) :=
      fderiv2_smulB (ipB (n + 1)) (hu.mul hu) y w
    rw [h, D2_sq hu, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ipB_apply, smul_eq_mul]
  have h0 : ip ω ω = 1 := by rw [ip_self, hb.unit, one_pow]
  have h1 : ∀ i, ip (b i) ω = 0 := fun i => by rw [ip_comm, hb.orth]
  have hkd : ∀ i j, ip (b i) (b j) = kd i j := hb.ortho
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    show KC u ω (b i) (b j) = _
    rw [KC_apply, hkd]
  · funext c i j
    show tau1 (KC u) ω (b c) (b i) (b j) = _
    unfold tau1
    rw [d1, KC_apply, KC_apply, hkd]
    unfold q2
    rw [ip_smul_left, ip_smul_r, hb.orth, h1]
    ring
  · funext x c i j
    show tau2 (KC u) ω (b x) (b c) (b i) (b j) = _
    unfold tau2
    simp only [d1, d2, KC_apply]
    unfold q2 q3
    simp only [ip_smul_left, ip_smul_r, ip_add_left, ip_add_r, h0, h1, hb.orth, hkd, map_smul, smul_eq_mul]
    rw [kd_comm i x, kd_comm i c]
    ring

/-- 補題（中）：Σ_i(D_{b_i}u)² = |∇_S u|² -/
theorem sum_frame_sq (hb : IsFr ω b) (u : V (n + 1) → ℝ) : ∑ i, fderiv ℝ u ω (b i) ^ 2 = gradSq u ω := by
  have h := trace_split hb (β := fun p q => fderiv ℝ u ω p * fderiv ℝ u ω q)
    (fun q => (lin_clm _).mul_const _) (fun p => (lin_clm _).const_mul _)
  beta_reduce at h
  unfold gradSq
  simp only [pow_two]
  linarith

/-- 補題（中）：Σ_i D²u(b_i,b_i) = Δ_S u + n Du(ω)ω -/
theorem sum_frame_D2 (hb : IsFr ω b) (u : V (n + 1) → ℝ) :
    ∑ i, D2 u ω (b i) (b i) = sphLap u ω + n * fderiv ℝ u ω ω := by
  have h := trace_split hb (β := fun p q => D2 u ω p q)
    (fun q => lin_clm ((fderiv ℝ (fderiv ℝ u) ω).flip q)) (fun p => lin_clm (fderiv ℝ (fderiv ℝ u) ω p))
  beta_reduce at h
  unfold sphLap lapE
  rw [h]
  push_cast
  ring

/-- 定理（重）：共形な計量 u²g₀ のスカラー曲率と体積の密度 -/
theorem conf_scal (hu : ContDiffAt ℝ 2 u ω) (hU : 0 < u ω) (hb : IsFr ω b) :
    jScal (mInv (jet (KC u) ω b).1) (jet (KC u) ω b).2.1 (jet (KC u) ω b).2.2
        = ((n : ℝ) * ((n : ℝ) - 1) * u ω ^ 2 - 2 * ((n : ℝ) - 1) * u ω * sphLap u ω
          - ((n : ℝ) - 1) * ((n : ℝ) - 4) * gradSq u ω) / u ω ^ 4
      ∧ Real.sqrt (mDet (jet (KC u) ω b).1) = u ω ^ n ∧ 0 < mDet (jet (KC u) ω b).1 := by
  rw [jet_KC hu hb]
  refine ⟨?_, ?_, ?_⟩
  · refine (jScal_conf hU.ne' (fun c => fderiv ℝ u ω (b c))
      (fun x c => D2 u ω (b x) (b c) - kd x c * (fderiv ℝ u ω ω + u ω / 2))).trans ?_
    congr 1
    rw [sum_frame_sq hb, sum_sub_distrib, sum_frame_D2 hb]
    simp only [kd_self, one_mul]
    rw [sum_const_fin]
    ring
  · show Real.sqrt (mDet fun i j : Fin n => u ω ^ 2 * kd i j) = _
    rw [mDet_conf, ← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hU.le n)]
  · show 0 < mDet fun i j : Fin n => u ω ^ 2 * kd i j
    rw [mDet_conf]
    positivity

end sphere

section metric

variable {n : ℕ}

/-- 球面の上の計量 G の、枠 b の座標でのスカラー曲率（定義、座標の Christoffel 記号から） -/
noncomputable def scalFr (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) (ω : V (n + 1)) (b : Fin n → V (n + 1)) : ℝ :=
  scalC (pull G ω b) 0

/-- 体積の密度 √det g（定義。丸い球面で 1） -/
noncomputable def volFr (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) (ω : V (n + 1)) (b : Fin n → V (n + 1)) : ℝ :=
  Real.sqrt (mDet (pull G ω b 0))

open Classical in
/-- 点 ω での枠の一つの選び方（定義。どれを選んでも同じ値になることは `scalFr_frame`） -/
noncomputable def frameAt (ω : V (n + 1)) : Fin n → V (n + 1) :=
  if h : ‖ω‖ = 1 then (exists_frame h).choose else fun _ => 0

/-- 補題（軽）：選んだものは枠 -/
theorem isFr_frameAt {ω : V (n + 1)} (h : ‖ω‖ = 1) : IsFr ω (frameAt (n := n) ω) := by
  unfold frameAt
  rw [dif_pos h]
  exact (exists_frame h).choose_spec

/-- 接ベクトルの上で K の制限になっている計量（定義） -/
def Restr (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) (K : V (n + 1) → BF (n + 1)) : Prop :=
  ∀ x u v : V (n + 1), ‖x‖ = 1 → ip x u = 0 → ip x v = 0 → G x u v = K x u v

/-- 定理（重）：曲率と体積の密度は `jet` の代数的な式 -/
theorem scalFr_eq {G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ} {K : V (n + 1) → BF (n + 1)} (h : Restr G K)
    {ω : V (n + 1)} (hK : ContDiffAt ℝ 2 K ω) {b : Fin n → V (n + 1)} (hb : IsFr ω b)
    (hdet : 0 < mDet (jet K ω b).1) :
    scalFr G ω b = jScal (mInv (jet K ω b).1) (jet K ω b).2.1 (jet K ω b).2.2
      ∧ volFr G ω b = Real.sqrt (mDet (jet K ω b).1) := by
  obtain ⟨h1, h2⟩ := scalC_pull hK hb hdet.ne'
  have h3 : pull G ω b = pull (fun x u v => K x u v) ω b := pull_congr hb h
  unfold scalFr volFr
  rw [h3]
  refine ⟨h2, ?_⟩
  congr 2
  funext i j
  exact h1 i j

/-- 定理（重）：スカラー曲率と体積の密度は枠（座標）の選び方によらない -/
theorem scalFr_frame {G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ} {K : V (n + 1) → BF (n + 1)} (h : Restr G K)
    {ω : V (n + 1)} (hK : ContDiffAt ℝ 2 K ω) {b b' : Fin n → V (n + 1)} (hb : IsFr ω b) (hb' : IsFr ω b')
    (hdet : 0 < mDet (jet K ω b).1) : scalFr G ω b' = scalFr G ω b ∧ volFr G ω b' = volFr G ω b := by
  obtain ⟨h1, h2⟩ := jet_frame hb hb' K
  have hdet' : 0 < mDet (jet K ω b').1 := by rw [h1]; exact hdet
  obtain ⟨a1, a2⟩ := scalFr_eq h hK hb hdet
  obtain ⟨a3, a4⟩ := scalFr_eq h hK hb' hdet'
  exact ⟨by rw [a1, a3, h2], by rw [a2, a4, h1]⟩

/-- 全スカラー曲率 ∫R√g（定義） -/
noncomputable def totScal (n : ℕ) (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) : ℝ :=
  sint fun ω => scalFr G ω (frameAt ω) * volFr G ω (frameAt ω)

/-- 体積 ∫√g（定義） -/
noncomputable def totVol (n : ℕ) (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) : ℝ :=
  sint fun ω => volFr G ω (frameAt ω)

/-- 宇宙項つきの作用 ∫(R − 2Λ)√g、2Λ = (n−1)(n−2)（定義） -/
noncomputable def totAct (n : ℕ) (G : V (n + 1) → V (n + 1) → V (n + 1) → ℝ) : ℝ :=
  sint fun ω => (scalFr G ω (frameAt ω) - ((n : ℝ) - 1) * ((n : ℝ) - 2)) * volFr G ω (frameAt ω)

/-- 共形な計量 w^{4/(n−2)}g₀（定義） -/
noncomputable def confW (n : ℕ) (w : V (n + 1) → ℝ) (x u v : V (n + 1)) : ℝ := w x ^ (4 / ((n : ℝ) - 2)) * ip u v

/-- 共形な計量 u²g₀（定義） -/
noncomputable def confU (u : V (n + 1) → ℝ) (x a b : V (n + 1)) : ℝ := u x ^ 2 * ip a b

/-- 補題（軽）：u²g₀ は `KC u` の制限 -/
theorem restr_confU (u : V (n + 1) → ℝ) : Restr (confU u) (KC u) := fun x a b _ _ _ => (KC_apply u x a b).symm

/-- 補題（中、計算）：u = w^α、(n−2)α = 2 を代入した式の整理 -/
theorem confW_algebra {m α W Y L G : ℝ} (hW : W ≠ 0) (hY : Y ≠ 0) (hα : (m - 2) * α = 2) :
    (m * (m - 1) * Y ^ 2 - 2 * (m - 1) * Y * (α * (Y / W) * L + α * ((α - 1) * (Y / W / W)) * G)
        - (m - 1) * (m - 4) * ((α * (Y / W)) ^ 2 * G)) / Y ^ 4
      = (Y ^ 2 * W)⁻¹ * (-(2 * (m - 1) * α) * L + m * (m - 1) * W) := by
  obtain ⟨T, hT⟩ : ∃ T, Y = T * W ^ 2 := ⟨Y / W ^ 2, (div_mul_cancel₀ _ (pow_ne_zero 2 hW)).symm⟩
  have h1 : Y / W = T * W := by
    rw [hT, div_eq_iff hW]
    ring
  have h2 : T * W / W = T := mul_div_cancel_right₀ _ hW
  have h3 : (Y ^ 2 * W)⁻¹ * Y ^ 4 = T ^ 2 * W ^ 3 := by
    have h4 : Y ^ 2 * W ≠ 0 := mul_ne_zero (pow_ne_zero 2 hY) hW
    rw [inv_mul_eq_iff_eq_mul₀ h4, hT]
    ring
  rw [div_eq_iff (pow_ne_zero 4 hY), h1, h2]
  have h5 : (Y ^ 2 * W)⁻¹ * (-(2 * (m - 1) * α) * L + m * (m - 1) * W) * Y ^ 4
      = T ^ 2 * W ^ 3 * (-(2 * (m - 1) * α) * L + m * (m - 1) * W) := by
    rw [← h3]
    ring
  rw [h5, hT]
  linear_combination (-(m - 1) * α * T ^ 2 * W ^ 2 * G) * hα

/-- 定理（重）：共形な計量のスカラー曲率 R = w^{−(n+2)/(n−2)}(−aΔ_S w + n(n−1)w)、√g = w^p。どの枠の座標でも。 -/
theorem scal_confW (hn : 3 ≤ n) {w : V (n + 1) → ℝ} {ω : V (n + 1)} (hω : ‖ω‖ = 1) (hw : ContDiffAt ℝ 2 w ω)
    (hpos : ∀ x : V (n + 1), ‖x‖ = 1 → 0 < w x) {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    scalFr (confW n w) ω b
        = w ω ^ (-(((n : ℝ) + 2) / ((n : ℝ) - 2))) * (-(ya n) * sphLap w ω + (n : ℝ) * ((n : ℝ) - 1) * w ω)
      ∧ volFr (confW n w) ω b = w ω ^ yp n
      ∧ scalFr (confW n w) ω b * volFr (confW n w) ω b
        = w ω * (-(ya n) * sphLap w ω + (n : ℝ) * ((n : ℝ) - 1) * w ω) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hW := hpos ω hω
  set α : ℝ := 2 / ((n : ℝ) - 2) with hα
  have hαn : ((n : ℝ) - 2) * α = 2 := mul_div_cancel₀ _ hn2
  let u : V (n + 1) → ℝ := fun x => w x ^ α
  have hu : ContDiffAt ℝ 2 u ω := hw.rpow_const_of_ne hW.ne'
  have hU : 0 < u ω := Real.rpow_pos_of_pos hW α
  have hR : Restr (confW n w) (KC u) := by
    intro x p q hx _ _
    rw [KC_apply]
    unfold confW
    congr 1
    show w x ^ (4 / ((n : ℝ) - 2)) = (w x ^ α) ^ 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x hx).le]
    congr 1
    rw [hα]
    push_cast
    ring
  -- u の微分を w の微分で書く
  have ev : ∀ᶠ z in 𝓝 ω, 0 < w z := (hw.continuousAt).eventually (lt_mem_nhds hW)
  have fu : ∀ᶠ z in 𝓝 ω, ∀ v, fderiv ℝ u z v = α * w z ^ (α - 1) * fderiv ℝ w z v := by
    filter_upwards [ev, hw.eventually (by simp)] with z h1 h2 v
    have h3 : HasFDerivAt u _ z := (h2.differentiableAt (by norm_num)).hasFDerivAt.rpow_const (Or.inl h1.ne')
    rw [h3.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have fu0 := fu.self_of_nhds
  have hw1 : DifferentiableAt ℝ w ω := hw.differentiableAt (by norm_num)
  have hw2 : DifferentiableAt ℝ (fderiv ℝ w) ω := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) ω := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have d2u : ∀ v, D2 u ω v v = α * w ω ^ (α - 1) * D2 w ω v v
      + α * ((α - 1) * w ω ^ (α - 1 - 1)) * fderiv ℝ w ω v ^ 2 := by
    intro v
    unfold D2
    rw [← fderiv_applied hu2 v v]
    have h4 : (fun z => fderiv ℝ u z v) =ᶠ[𝓝 ω] fun z => α * w z ^ (α - 1) * fderiv ℝ w z v := by
      filter_upwards [fu] with z hz
      exact hz v
    have h5 : DifferentiableAt ℝ (fun z => fderiv ℝ w z v) ω := hw2.clm_apply (differentiableAt_const v)
    have h6 := ((hw1.hasFDerivAt.rpow_const (p := α - 1) (Or.inl hW.ne')).const_mul α).mul h5.hasFDerivAt
    rw [h4.fderiv_eq, h6.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_applied hw2]
    ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = u ω := ⟨_, rfl⟩
  have e1 : w ω ^ (α - 1) = Y / w ω := by rw [Real.rpow_sub_one hW.ne', hY]
  have e2 : w ω ^ (α - 1 - 1) = Y / w ω / w ω := by rw [Real.rpow_sub_one hW.ne', e1]
  have gU : gradSq u ω = (α * (Y / w ω)) ^ 2 * gradSq w ω := by
    refine gradSq_of_fderiv ?_
    ext v
    rw [fu0 v, e1, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have lU : sphLap u ω = α * (Y / w ω) * sphLap w ω + α * ((α - 1) * (Y / w ω / w ω)) * gradSq w ω := by
    have h := sum_frame_D2 hb u
    have h' := sum_frame_D2 hb w
    simp only [d2u] at h
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h', sum_frame_sq hb w, fu0 ω, e1, e2] at h
    linear_combination -h
  obtain ⟨c1, c2, c3⟩ := conf_scal hu hU hb
  obtain ⟨a1, a2⟩ := scalFr_eq hR (contDiffAt_KC hu) hb c3
  have hYpos : 0 < Y := by rw [hY]; exact hU
  have ha : ya n = 2 * ((n : ℝ) - 1) * α := by
    unfold ya
    rw [hα]
    ring
  have hexp : w ω ^ (-(((n : ℝ) + 2) / ((n : ℝ) - 2))) = (Y ^ 2 * w ω)⁻¹ := by
    have h : ((n : ℝ) + 2) / ((n : ℝ) - 2) = α * (2 : ℕ) + 1 := by
      rw [hα]
      field_simp
      ring
    rw [Real.rpow_neg hW.le, h, Real.rpow_add hW, Real.rpow_one, Real.rpow_mul hW.le, Real.rpow_natCast, hY]
  have hs : scalFr (confW n w) ω b
      = w ω ^ (-(((n : ℝ) + 2) / ((n : ℝ) - 2))) * (-(ya n) * sphLap w ω + (n : ℝ) * ((n : ℝ) - 1) * w ω) := by
    rw [a1, c1, gU, lU, hexp, ha, ← hY]
    exact confW_algebra hW.ne' hYpos.ne' hαn
  have hv : volFr (confW n w) ω b = w ω ^ yp n := by
    rw [a2, c2]
    show (w ω ^ α) ^ n = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]
    congr 1
    unfold yp
    rw [hα]
    ring
  refine ⟨hs, hv, ?_⟩
  have hp : yp n = 2 / ((n : ℝ) - 2) * (2 : ℕ) + (2 : ℕ) := by
    unfold yp
    field_simp
    ring
  have hv2 : w ω ^ yp n = Y ^ 2 * w ω ^ 2 := by
    rw [hp, Real.rpow_add hW, Real.rpow_mul hW.le, Real.rpow_natCast, Real.rpow_natCast, hY]
  rw [hs, hv, hv2, hexp]
  have hW' := hW.ne'
  have hY' := hYpos.ne'
  field_simp
  ring

/-- 定理（重、定理 A）：共形な計量 w^{4/(n−2)}g₀ の ∫R√g は `yamNum n w` = ∫(a|∇_S w|² + n(n−1)w²)、
    体積は `yamVol n w`、宇宙項つきの作用は `ehLam n w`。R は座標の Christoffel 記号から作ったもの。 -/
theorem total_scal_confW (hn : 3 ≤ n) {w : V (n + 1) → ℝ} (hw : ContDiff ℝ 2 w)
    (hpos : ∀ x : V (n + 1), ‖x‖ = 1 → 0 < w x) :
    totScal n (confW n w) = yamNum n w ∧ totVol n (confW n w) = yamVol n w
      ∧ totAct n (confW n w) = ehLam n w := by
  have hs : ∀ x : V (n + 1), ‖x‖ = 1 → _ := fun x hx =>
    scal_confW hn hx hw.contDiffAt hpos (isFr_frameAt (n := n) hx)
  have cw : Continuous w := hw.continuous
  have cl : CS fun x => w x * sphLap w x := CS.of (cw.mul (continuous_sphLap hw))
  have cg : CS (gradSq w) := CS.of (continuous_gradSq hw)
  have c2 : CS fun x => w x ^ 2 := CS.of (cw.pow 2)
  have cm : ∀ (c : ℝ) {F : V (n + 1) → ℝ}, CS F → CS fun x => c * F x := fun c F hF => continuous_const.mul hF
  have h1 : totScal n (confW n w) = yamNum n w := by
    have e1 : totScal n (confW n w) = sint fun x => -(ya n) * (w x * sphLap w x) + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2 :=
      sint_congr fun x hx => by
        rw [(hs x hx).2.2]
        ring
    unfold yamNum
    rw [e1, sint_add (cm _ cl) (cm _ c2), sint_add (cm _ cg) (cm _ c2), sint_cmul, sint_cmul, sint_cmul, sint_ibp hw]
    ring
  have h2 : totVol n (confW n w) = yamVol n w := sint_congr fun x hx => (hs x hx).2.1
  refine ⟨h1, h2, ?_⟩
  have cv : CS fun x => w x ^ yp n := by
    have : Continuous fun ω : Sph (n + 1) => w ω := CS.of cw
    exact this.rpow_const fun ω => Or.inl (hpos ω (norm_sph ω)).ne'
  have e3 : totAct n (confW n w) = sint fun x => (-(ya n) * (w x * sphLap w x) + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2)
      - ((n : ℝ) - 1) * ((n : ℝ) - 2) * w x ^ yp n := sint_congr fun x hx => by
    rw [sub_mul, (hs x hx).2.2, (hs x hx).2.1]
    ring
  have e4 : totScal n (confW n w) = sint fun x => -(ya n) * (w x * sphLap w x) + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2 :=
    sint_congr fun x hx => by
      rw [(hs x hx).2.2]
      ring
  have c5 : CS fun x => -(ya n) * (w x * sphLap w x) + (n : ℝ) * ((n : ℝ) - 1) * w x ^ 2 :=
    Continuous.add (cm _ cl) (cm _ c2)
  rw [e3, sint_sub c5 (cm _ cv), ← e4, h1, sint_cmul]
  rfl

end metric

end CFT.SphereVar
