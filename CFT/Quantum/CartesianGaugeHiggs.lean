/-
  XI.7-B の補い、2 段目:直交座標でのゲージ場と Higgs 場(応力、Yang–Mills と Higgs の方程式の両辺)

  一般の計量 g、SU(2) のゲージ場 A_μ^a、随伴 Higgs 場 Φ^a について、場の強さ F、共変微分 DΦ、応力、二つの方程式の両辺を
  実際の偏微分で定義する。次に、ρ = |x|²、n = 1 − 2ρM として、1 段目の計量と
    A_i^a = ε_aij x_j U(ρ)、A_t = 0、Φ^a = x_a H(ρ)
  の場合を計算する。p = −2(U + ρU')、q = U² + 2U'、α = H(1 − ρU)、β = HU + 2H' として
    F_ij^a = Σ_k ε_ijk (p δ_ka + q x_k x_a)、D_iΦ^a = α δ_ia + β x_i x_a
  添字を上げたものは (p, q) → (np, q + 2Mp)、(α, β) → (α, β − 2M(α + ρβ))。√(−g) を掛けた成分を (u, v)、(α̂, β̂) と書くと
    Yang–Mills の左辺 = Σ_k ε_jak x_k (2u' − v + U(u + ρv))、右辺(Higgs の流れ) = Σ_k ε_jak x_k H α̂
    Higgs の左辺 = x_a (2α̂' + 4β̂ + 2ρβ̂' + 2Uα̂)

  となる(' は ρ についての微分で、ρ = 0 では片側の微分。ε_123 = 1。t 成分は両辺とも 0)。
  方程式の正規化:作用 √(−g)(R/(4α²) − ¼F² − ½(DΦ)²)、α² = 4πG。このとき G_ij = 2α²T_ij、Yang–Mills は ymL = ymR、Higgs は hgL = 0。

  断り:
    * 計算の表だけで、方程式が成り立つことはここでは使わない。ゲージ結合 1、Higgs のポテンシャル 0
    * ym_table、hg_table は任意の u、v についての式。表をつないで ymL、ymR、hgL、strT の値にするところと t 成分は、次の段
    * 一般の定義は、g が対称で det g < 0、g が 1 回、A と Φ が 2 回微分できるときに標準の意味をもつ
-/
import CFT.Quantum.CartesianCurvature
import CFT.Quantum.MonopoleField

namespace CFT.MonopoleCartesian

open Set CFT.PsMonopole

/-! ### 一般の定義 -/

/-- 場の強さ F_ij^a = ∂_i A_j^a − ∂_j A_i^a + ε_abc A_i^b A_j^c -/
noncomputable def fs (A : Fin 4 → Fin 3 → P4 → ℝ) (X : P4) (i j : Fin 4) (a : Fin 3) : ℝ :=
  pd4 i (A j a) X - pd4 j (A i a) X + ∑ b, ∑ c, eps3 a b c * A i b X * A j c X

/-- 共変微分 D_iΦ^a = ∂_iΦ^a + ε_abc A_i^b Φ^c -/
noncomputable def dP (A : Fin 4 → Fin 3 → P4 → ℝ) (Φ : Fin 3 → P4 → ℝ) (X : P4) (i : Fin 4) (a : Fin 3) : ℝ :=
  pd4 i (Φ a) X + ∑ b, ∑ c, eps3 a b c * A i b X * Φ c X

/-- F^{ij a} = g^ik g^jl F_kl^a -/
noncomputable def up2 (gi : Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) (i j : Fin 4) (a : Fin 3) : ℝ :=
  ∑ k, ∑ l, gi i k * gi j l * F k l a

/-- D^iΦ^a = g^ik D_kΦ^a -/
noncomputable def up1 (gi : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 3 → ℝ) (i : Fin 4) (a : Fin 3) : ℝ :=
  ∑ k, gi i k * D k a

/-- F_ik^a F_jl^a g^kl -/
noncomputable def fsq (gi : Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, ∑ l, gi k l * ∑ a, F i k a * F j l a

/-- D_iΦ·D_jΦ -/
noncomputable def dsq (D : Fin 4 → Fin 3 → ℝ) (i j : Fin 4) : ℝ := ∑ a, D i a * D j a

/-- g^ij による跡 -/
noncomputable def tr4 (gi B : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, gi i j * B i j

/-- 応力 T_ij = F_ik·F_j^k − ¼ g_ij F_kl·F^kl + D_iΦ·D_jΦ − ½ g_ij D_kΦ·D^kΦ -/
noncomputable def strT (g : Fin 4 → Fin 4 → P4 → ℝ) (A : Fin 4 → Fin 3 → P4 → ℝ) (Φ : Fin 3 → P4 → ℝ) (X : P4)
    (i j : Fin 4) : ℝ :=
  fsq (ginv g X) (fs A X) i j - 1 / 4 * g i j X * tr4 (ginv g X) (fsq (ginv g X) (fs A X))
    + (dsq (dP A Φ X) i j - 1 / 2 * g i j X * tr4 (ginv g X) (dsq (dP A Φ X)))

/-- √(−det g) -/
noncomputable def vol (g : Fin 4 → Fin 4 → P4 → ℝ) (X : P4) : ℝ := √(-(Matrix.of fun i j => g i j X).det)

/-- Yang–Mills の左辺 ∂_i(√−g F^{ij a}) + ε_abc A_i^b √−g F^{ij c} -/
noncomputable def ymL (g : Fin 4 → Fin 4 → P4 → ℝ) (A : Fin 4 → Fin 3 → P4 → ℝ) (X : P4) (j : Fin 4) (a : Fin 3) : ℝ :=
  ∑ i, pd4 i (fun Y => vol g Y * up2 (ginv g Y) (fs A Y) i j a) X
    + ∑ i, ∑ b, ∑ c, eps3 a b c * A i b X * (vol g X * up2 (ginv g X) (fs A X) i j c)

/-- Higgs の流れ √−g ε_abc Φ^b D^jΦ^c -/
noncomputable def ymR (g : Fin 4 → Fin 4 → P4 → ℝ) (A : Fin 4 → Fin 3 → P4 → ℝ) (Φ : Fin 3 → P4 → ℝ) (X : P4)
    (j : Fin 4) (a : Fin 3) : ℝ :=
  ∑ b, ∑ c, eps3 a b c * Φ b X * (vol g X * up1 (ginv g X) (dP A Φ X) j c)

/-- Higgs の左辺 ∂_i(√−g D^iΦ^a) + ε_abc A_i^b √−g D^iΦ^c -/
noncomputable def hgL (g : Fin 4 → Fin 4 → P4 → ℝ) (A : Fin 4 → Fin 3 → P4 → ℝ) (Φ : Fin 3 → P4 → ℝ) (X : P4)
    (a : Fin 3) : ℝ :=
  ∑ i, pd4 i (fun Y => vol g Y * up1 (ginv g Y) (dP A Φ Y) i a) X
    + ∑ i, ∑ b, ∑ c, eps3 a b c * A i b X * (vol g X * up1 (ginv g X) (dP A Φ X) i c)

/-! ### ヘッジホッグの場 -/

/-- A_i^a = ε_aij x_j U(ρ)、A_t = 0 -/
noncomputable def hA (U : ℝ → ℝ) : Fin 4 → Fin 3 → P4 → ℝ :=
  Fin.cases (fun _ _ => 0) fun i a X => (∑ j, eps3 a i j * X j.succ) * U (rh X)

/-- Φ^a = x_a H(ρ) -/
noncomputable def hP (H : ℝ → ℝ) (a : Fin 3) (X : P4) : ℝ := X a.succ * H (rh X)

/-- Σ_k ε_ijk (p δ_ka + q x_k x_a) -/
noncomputable def fT (p q : ℝ) (X : P4) : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  Fin.cases (fun _ _ => 0) fun i => Fin.cases (fun _ => 0) fun j a =>
    ∑ k, eps3 i j k * (p * dl k a + q * (X k.succ * X a.succ))

/-- α δ_ia + β x_i x_a -/
noncomputable def dT (al be : ℝ) (X : P4) : Fin 4 → Fin 3 → ℝ :=
  Fin.cases (fun _ => 0) fun i a => al * dl i a + be * (X i.succ * X a.succ)

variable {T F M T1 F1 M1 a1 b1 c1 U H U1 H1 : ℝ → ℝ}

set_option maxHeartbeats 2000000

theorem gr_hA (X : P4) (hU : HasDerivWithinAt U (U1 (rh X)) (Ici 0) (rh X)) (i a : Fin 3) :
    Gr (hA U i.succ a) (sv fun k => eps3 a i k * U (rh X)
      + (∑ j, eps3 a i j * X j.succ) * (U1 (rh X) * (2 * X k.succ))) X := by
  have h := fun j => (Gr.const (eps3 a i j) X).mul (Gr.coord j X)
  have h' := (((h 0).add (h 1)).add (h 2)).mul (Gr.rad X hU)
  have e : hA U i.succ a = fun Y => (eps3 a i 0 * Y (Fin.succ 0) + eps3 a i 1 * Y (Fin.succ 1)
      + eps3 a i 2 * Y (Fin.succ 2)) * U (rh Y) := by
    funext Y; simp only [hA, Fin.cases_succ, Fin.sum_univ_three]
  rw [e]
  refine h'.congr fun μ => ?_
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp
  · simp only [sv_succ, Fin.sum_univ_three]
    fin_cases k <;> simp [dl] <;> ring

theorem gr_hA0 (U : ℝ → ℝ) (X : P4) (a : Fin 3) : Gr (hA U 0 a) (fun _ => 0) X := Gr.const 0 X

/-- 場の強さの表 -/
theorem fs_eq (X : P4) (hU : HasDerivWithinAt U (U1 (rh X)) (Ici 0) (rh X)) (i j : Fin 4) (a : Fin 3) :
    fs (hA U) X i j a = fT (-(2 * (U (rh X) + rh X * U1 (rh X)))) (U (rh X) ^ 2 + 2 * U1 (rh X)) X i j a := by
  unfold fs
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [fun i a => (gr_hA X hU i a).pd, fun a => (gr_hA0 U X a).pd, sv_zero, sv_succ]
  · simp [hA, fT]
  · simp [hA, fT]
  · simp [hA, fT]
  · simp only [hA, fT, Fin.cases_succ]
    generalize U (rh X) = u
    generalize U1 (rh X) = u1
    unfold rh
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

/-- 共変微分の表 -/
theorem dP_eq (X : P4) (hH : HasDerivWithinAt H (H1 (rh X)) (Ici 0) (rh X)) (i : Fin 4) (a : Fin 3) :
    dP (hA U) (hP H) X i a = dT (H (rh X) * (1 - rh X * U (rh X))) (H (rh X) * U (rh X) + 2 * H1 (rh X)) X i a := by
  unfold dP
  have h : ∀ i, pd4 i (hP H a) X = _ := fun i => (gr_x X hH a).pd i
  rw [h]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [hA, dT]
  · simp only [hA, hP, dT, Fin.cases_succ, sv_succ]
    generalize U (rh X) = u
    generalize H (rh X) = h
    generalize H1 (rh X) = h1
    unfold rh
    fin_cases i <;> fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

/-! ### 添字を上げる、2 乗、跡 -/

theorem up2_eq (p q : ℝ) (X : P4) (i j : Fin 4) (a : Fin 3) :
    up2 (gI T M X) (fT p q X) i j a = fT ((1 - 2 * rh X * M (rh X)) * p) (q + 2 * M (rh X) * p) X i j a := by
  unfold up2
  simp only [s4]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [gI, fT]
  · simp [gI, fT]
  · simp [gI, fT]
  · simp only [gI, fT, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
    generalize M (rh X) = m
    unfold rh
    fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

theorem up1_eq (al be : ℝ) (X : P4) (i : Fin 4) (a : Fin 3) :
    up1 (gI T M X) (dT al be X) i a = dT al (be - 2 * M (rh X) * (al + rh X * be)) X i a := by
  unfold up1
  rw [s4]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [gI, dT]
  · simp only [gI, dT, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]
    generalize M (rh X) = m
    unfold rh
    fin_cases i <;> fin_cases a <;> simp [Fin.sum_univ_three, dl] <;> ring

/-- A δ_ij + B x_i x_j(空間の成分だけ) -/
noncomputable def sT (A B : ℝ) (X : P4) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (fun _ => 0) fun i => Fin.cases 0 fun j => A * dl i j + B * (X i.succ * X j.succ)

theorem fsq_eq (p q : ℝ) (X : P4) (i j : Fin 4) :
    fsq (gI T M X) (fT p q X) i j = sT ((1 - 2 * rh X * M (rh X)) * p ^ 2 + (p + rh X * q) ^ 2)
      (2 * M (rh X) * p ^ 2 - 2 * p * q - rh X * q ^ 2) X i j := by
  unfold fsq
  simp only [s4]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [gI, fT, sT]
  · simp [gI, fT, sT]
  · simp [gI, fT, sT]
  · simp only [gI, fT, sT, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, mul_zero, zero_add,
      Finset.sum_const_zero]
    generalize M (rh X) = m
    unfold rh
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

theorem dsq_eq (al be : ℝ) (X : P4) (i j : Fin 4) :
    dsq (dT al be X) i j = sT (al ^ 2) (be * (2 * al + rh X * be)) X i j := by
  unfold dsq
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [dT, sT]
  · simp [dT, sT]
  · simp [dT, sT]
  · simp only [dT, sT, Fin.cases_succ]
    unfold rh
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, dl] <;> ring

theorem tr_eq (A B : ℝ) (X : P4) :
    tr4 (gI T M X) (sT A B X) = 3 * A + rh X * B - 2 * M (rh X) * rh X * (A + rh X * B) := by
  unfold tr4
  simp only [s4, gI, sT, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
  generalize M (rh X) = m
  unfold rh
  simp [Fin.sum_univ_three, dl]; ring

/-! ### 体積 -/

theorem vol_eq (T F : ℝ → ℝ) (X : P4) : vol (gM T F) X = √(T (rh X) * (1 + rh X * F (rh X))) := by
  unfold vol
  congr 1
  rw [Matrix.det_succ_row_zero, s4]
  have e : ∀ j : Fin 3, (Matrix.of fun i j => gM T F i j X) 0 j.succ = 0 := fun j => rfl
  simp only [e, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Matrix.det_fin_three]
  have f : ∀ i j : Fin 3, ((Matrix.of fun i j => gM T F i j X).submatrix Fin.succ (Fin.succAbove 0)) i j
      = dl i j + X i.succ * X j.succ * F (rh X) := by
    intro i j
    rw [Matrix.submatrix_apply, Fin.zero_succAbove]; rfl
  have f0 : (Matrix.of fun i j => gM T F i j X) 0 0 = -T (rh X) := rfl
  simp only [f, f0]
  generalize T (rh X) = t
  generalize F (rh X) = m
  unfold rh
  simp [dl]
  left; ring

/-! ### 二つの方程式の両辺 -/

variable {u v : ℝ → ℝ} {u1 v1 : ℝ}

theorem gr_fT (X : P4) (hu : HasDerivWithinAt u u1 (Ici 0) (rh X)) (hv : HasDerivWithinAt v v1 (Ici 0) (rh X))
    (i j a : Fin 3) :
    Gr (fun Y => fT (u (rh Y)) (v (rh Y)) Y i.succ j.succ a) (sv fun l => ∑ k, eps3 i j k *
      (u1 * (2 * X l.succ) * dl k a + ((dl l k * X a.succ + dl l a * X k.succ) * v (rh X)
        + X k.succ * X a.succ * (v1 * (2 * X l.succ))))) X := by
  have h := fun k => (Gr.const (eps3 i j k) X).mul (((Gr.rad X hu).mul (Gr.const (dl k a) X)).add (gr_xx X hv k a))
  have h' := ((h 0).add (h 1)).add (h 2)
  have e : (fun Y => fT (u (rh Y)) (v (rh Y)) Y i.succ j.succ a)
      = fun Y => eps3 i j 0 * (u (rh Y) * dl 0 a + Y (Fin.succ 0) * Y a.succ * v (rh Y))
        + eps3 i j 1 * (u (rh Y) * dl 1 a + Y (Fin.succ 1) * Y a.succ * v (rh Y))
        + eps3 i j 2 * (u (rh Y) * dl 2 a + Y (Fin.succ 2) * Y a.succ * v (rh Y)) := by
    funext Y; simp only [fT, Fin.cases_succ, Fin.sum_univ_three]; ring
  rw [e]
  refine h'.congr fun μ => ?_
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp
  · simp only [sv_succ, Fin.sum_univ_three]; ring

theorem gr_dT (X : P4) (hu : HasDerivWithinAt u u1 (Ici 0) (rh X)) (hv : HasDerivWithinAt v v1 (Ici 0) (rh X))
    (i a : Fin 3) :
    Gr (fun Y => dT (u (rh Y)) (v (rh Y)) Y i.succ a) (sv fun l => u1 * (2 * X l.succ) * dl i a
      + ((dl l i * X a.succ + dl l a * X i.succ) * v (rh X) + X i.succ * X a.succ * (v1 * (2 * X l.succ)))) X := by
  have h := ((Gr.rad X hu).mul (Gr.const (dl i a) X)).add (gr_xx X hv i a)
  have e : (fun Y => dT (u (rh Y)) (v (rh Y)) Y i.succ a)
      = fun Y => u (rh Y) * dl i a + Y i.succ * Y a.succ * v (rh Y) := by
    funext Y; simp only [dT, Fin.cases_succ]; ring
  rw [e]
  refine h.congr fun μ => ?_
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp
  · simp only [sv_succ]; ring

/-- Yang–Mills の左辺の表 -/
theorem ym_table (X : P4) (hu : HasDerivWithinAt u u1 (Ici 0) (rh X)) (hv : HasDerivWithinAt v v1 (Ici 0) (rh X))
    (j a : Fin 3) :
    ∑ i, pd4 i (fun Y => fT (u (rh Y)) (v (rh Y)) Y i j.succ a) X
        + ∑ i, ∑ b, ∑ c, eps3 a b c * hA U i b X * fT (u (rh X)) (v (rh X)) X i j.succ c
      = (∑ k, eps3 j a k * X k.succ)
        * (2 * u1 - v (rh X) + U (rh X) * (u (rh X) + rh X * v (rh X))) := by
  have z : pd4 0 (fun Y => fT (u (rh Y)) (v (rh Y)) Y 0 j.succ a) X = 0 := (Gr.const 0 X).pd 0
  rw [s4, s4, z]
  simp only [fun i j a => (gr_fT X hu hv i j a).pd, sv_succ]
  simp only [hA, fT, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
  generalize u (rh X) = u0
  generalize v (rh X) = v0
  generalize U (rh X) = U0
  unfold rh
  fin_cases j <;> fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

/-- Higgs の左辺の表 -/
theorem hg_table (X : P4) (hu : HasDerivWithinAt u u1 (Ici 0) (rh X)) (hv : HasDerivWithinAt v v1 (Ici 0) (rh X))
    (a : Fin 3) :
    ∑ i, pd4 i (fun Y => dT (u (rh Y)) (v (rh Y)) Y i a) X
        + ∑ i, ∑ b, ∑ c, eps3 a b c * hA U i b X * dT (u (rh X)) (v (rh X)) X i c
      = X a.succ * (2 * u1 + 4 * v (rh X) + 2 * rh X * v1 + 2 * U (rh X) * u (rh X)) := by
  have z : pd4 0 (fun Y => dT (u (rh Y)) (v (rh Y)) Y 0 a) X = 0 := (Gr.const 0 X).pd 0
  rw [s4, s4, z]
  simp only [fun i a => (gr_dT X hu hv i a).pd, sv_succ]
  simp only [hA, dT, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
  generalize u (rh X) = u0
  generalize v (rh X) = v0
  generalize U (rh X) = U0
  unfold rh
  fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

/-- Higgs の流れの表 -/
theorem cur_table (h al be : ℝ) (X : P4) (j a : Fin 3) :
    ∑ b, ∑ c, eps3 a b c * (X b.succ * h) * dT al be X j.succ c = (∑ k, eps3 j a k * X k.succ) * (h * al) := by
  simp only [dT, Fin.cases_succ]
  fin_cases j <;> fin_cases a <;> simp [Fin.sum_univ_three, eps3, dl] <;> ring

end CFT.MonopoleCartesian
