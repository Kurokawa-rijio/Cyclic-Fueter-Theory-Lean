/-
  XI.7-B の補い、1 段目:直交座標の 4 次元の計量と、球対称で静的な場合の曲率

  座標 X = (t, x₁, x₂, x₃) の上の計量 g_μν(X) について、Christoffel 記号・Ricci・Einstein テンソルを、実際の偏微分で定義する。
  次に、ρ = |x|² として
    g_tt = −T(ρ)、g_ij = δ_ij + x_i x_j F(ρ)、F(1 − 2ρM) = 2M
  の場合を計算する(中心 x = 0 と軸の上も含む)。c = (1 − 2ρM)F'、a = T'/T、b = (1 − 2ρM)T' として
    Γ^k_ij = x_k(2M δ_ij + c x_i x_j)、Γ^t_ti = x_i a、Γ^k_tt = x_k b
    R_tt = 3b + 2ρb' + ρb(2M − a + ρc)
    R_ij = A δ_ij + B x_i x_j
      A = 4M + 4ρM' − a − ρc + 2Mρ(2M + a + ρc)、B = 3c − 4M' − 2a' − 4M² − 2Mρc − a² + ρac

  を示す。Γ^t_ij などここに書いていない Γ と R_ti は 0。' は ρ についての微分。
  Ricci の符号は R_bd = ∂_aΓ^a_bd − ∂_dΓ^a_ba + Γ^a_aeΓ^e_bd − Γ^a_deΓ^e_ba(球面で正)。

  断り:
    * 計算したのは Γ と Ricci まで。Einstein テンソル ein はここでは定義だけ
    * 仮定は構造体 Geo:ρ ≥ 0 の全体で T ≠ 0、F(1 − 2ρM) = 2M で、T、F、M、a、b、c が微分可能(ρ = 0 では片側の微分)
    * 一般の定義 ginv、chr、ric、ein は、g が対称で退化せず、2 回微分できるときに標準の意味をもつ
    * ここでは場の方程式は使わない
-/
import CFT.Geometry.DiagonalMetricCurvature

namespace CFT.MonopoleCartesian

open Set CFT.DiagonalMetricCurvature

/-- 座標 (t, x₁, x₂, x₃) -/
abbrev P4 := Fin 4 → ℝ

/-- 偏微分 ∂_μ f -/
noncomputable def pd4 (μ : Fin 4) (f : P4 → ℝ) (X : P4) : ℝ := fderiv ℝ f X (Pi.single μ 1)

/-! ### 一般の計量の曲率 -/

/-- 逆の計量 -/
noncomputable def ginv (g : Fin 4 → Fin 4 → P4 → ℝ) (X : P4) (i j : Fin 4) : ℝ :=
  (Matrix.of fun i j => g i j X)⁻¹ i j

/-- Christoffel 記号 Γ^l_ab = ½ g^lk (∂_a g_kb + ∂_b g_ka − ∂_k g_ab) -/
noncomputable def chr (g : Fin 4 → Fin 4 → P4 → ℝ) (X : P4) (l a b : Fin 4) : ℝ :=
  1 / 2 * ∑ k, ginv g X l k * (pd4 a (g k b) X + pd4 b (g k a) X - pd4 k (g a b) X)

/-- Ricci テンソル -/
noncomputable def ric (g : Fin 4 → Fin 4 → P4 → ℝ) (X : P4) : Fin 4 → Fin 4 → ℝ :=
  ricciOf (chr g X) (fun e l a b => pd4 e (fun Y => chr g Y l a b) X)

/-- Einstein テンソル -/
noncomputable def ein (g : Fin 4 → Fin 4 → P4 → ℝ) (X : P4) : Fin 4 → Fin 4 → ℝ :=
  einsteinOf (fun i j => g i j X) (ginv g X) (chr g X) (fun e l a b => pd4 e (fun Y => chr g Y l a b) X)

/-! ### 勾配の計算の道具 -/

/-- f は X で微分可能で、偏微分は v -/
def Gr (f : P4 → ℝ) (v : Fin 4 → ℝ) (X : P4) : Prop :=
  ∃ L : P4 →L[ℝ] ℝ, HasFDerivAt f L X ∧ ∀ μ, L (Pi.single μ 1) = v μ

variable {f g : P4 → ℝ} {v w : Fin 4 → ℝ} {X : P4}

theorem Gr.pd (h : Gr f v X) (μ : Fin 4) : pd4 μ f X = v μ := by
  obtain ⟨L, h1, h2⟩ := h
  rw [pd4, h1.fderiv, h2]

theorem Gr.congr (h : Gr f v X) (e : ∀ μ, v μ = w μ) : Gr f w X := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1, fun μ => (h2 μ).trans (e μ)⟩

theorem Gr.const (k : ℝ) (X : P4) : Gr (fun _ => k) (fun _ => 0) X :=
  ⟨0, hasFDerivAt_const k X, fun _ => rfl⟩

theorem Gr.add (hf : Gr f v X) (hg : Gr g w X) : Gr (fun Y => f Y + g Y) (fun μ => v μ + w μ) X := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨K, k1, k2⟩ := hg
  exact ⟨L + K, h1.add k1, fun μ => by rw [ContinuousLinearMap.add_apply, h2, k2]⟩

theorem Gr.neg (hf : Gr f v X) : Gr (fun Y => -f Y) (fun μ => -v μ) X := by
  obtain ⟨L, h1, h2⟩ := hf
  exact ⟨-L, h1.neg, fun μ => by rw [ContinuousLinearMap.neg_apply, h2]⟩

theorem Gr.mul (hf : Gr f v X) (hg : Gr g w X) :
    Gr (fun Y => f Y * g Y) (fun μ => f X * w μ + g X * v μ) X := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨K, k1, k2⟩ := hg
  refine ⟨f X • K + g X • L, h1.mul k1, fun μ => ?_⟩
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, h2, k2,
    smul_eq_mul, smul_eq_mul]

/-- δ_ij -/
def dl {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- ρ = |x|² -/
def rh (X : P4) : ℝ := X (Fin.succ 0) ^ 2 + X (Fin.succ 1) ^ 2 + X (Fin.succ 2) ^ 2

theorem rh_nonneg (X : P4) : 0 ≤ rh X := by unfold rh; positivity

/-- (0, u) の形の勾配 -/
def sv (u : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cases 0 u

@[simp] theorem sv_zero (u : Fin 3 → ℝ) : sv u 0 = 0 := rfl
@[simp] theorem sv_succ (u : Fin 3 → ℝ) (i : Fin 3) : sv u i.succ = u i := rfl

theorem Gr.coord (i : Fin 3) (X : P4) : Gr (fun Y => Y i.succ) (sv fun k => dl k i) X := by
  refine ⟨ContinuousLinearMap.proj i.succ, hasFDerivAt_apply i.succ X, fun μ => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp [Pi.single_apply, Fin.succ_ne_zero i]
  · simp [dl, Pi.single_apply, eq_comm]

theorem Gr.rh (X : P4) : Gr rh (sv fun k => 2 * X k.succ) X := by
  have h := fun i => (Gr.coord i X).mul (Gr.coord i X)
  have h' := ((h 0).add (h 1)).add (h 2)
  have e : CFT.MonopoleCartesian.rh = fun Y : P4 => Y (Fin.succ 0) * Y (Fin.succ 0) + Y (Fin.succ 1) * Y (Fin.succ 1)
      + Y (Fin.succ 2) * Y (Fin.succ 2) := by
    funext Y; unfold CFT.MonopoleCartesian.rh; ring
  rw [e]
  refine h'.congr fun μ => ?_
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp
  · simp only [sv_succ]
    fin_cases k <;> simp [dl] <;> ring

/-- [0, ∞) の上の関数 φ から作った φ(|x|²) -/
theorem Gr.rad {φ : ℝ → ℝ} {φ1 : ℝ} (X : P4) (h : HasDerivWithinAt φ φ1 (Ici 0) (CFT.MonopoleCartesian.rh X)) :
    Gr (fun Y => φ (CFT.MonopoleCartesian.rh Y)) (sv fun k => φ1 * (2 * X k.succ)) X := by
  obtain ⟨L, h1, h2⟩ := Gr.rh X
  have h3 := h.comp_hasFDerivWithinAt X (h1.hasFDerivWithinAt (s := univ)) (fun Y _ => rh_nonneg Y)
  refine ⟨φ1 • L, hasFDerivWithinAt_univ.mp h3, fun μ => ?_⟩
  rw [ContinuousLinearMap.smul_apply, h2, smul_eq_mul]
  refine Fin.cases ?_ (fun k => ?_) μ <;> simp

theorem s4 (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f

/-! ### 球対称で静的な計量 -/

/-- g_tt = −T、g_ij = δ_ij + x_i x_j F -/
noncomputable def gM (T F : ℝ → ℝ) : Fin 4 → Fin 4 → P4 → ℝ :=
  Fin.cases (Fin.cases (fun X => -T (rh X)) fun _ _ => 0)
    fun i => Fin.cases (fun _ => 0) fun j X => dl i j + X i.succ * X j.succ * F (rh X)

/-- 逆の計量:−1/T、δ_ij − 2M x_i x_j -/
noncomputable def gI (T M : ℝ → ℝ) (X : P4) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases (-(T (rh X))⁻¹) fun _ => 0)
    fun i => Fin.cases 0 fun j => dl i j - X i.succ * X j.succ * (2 * M (rh X))

/-- Christoffel 記号の表 -/
noncomputable def chT (M a b c : ℝ → ℝ) (X : P4) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases (Fin.cases 0 fun j => X j.succ * a (rh X)) fun i => Fin.cases (X i.succ * a (rh X)) fun _ => 0)
    fun k => Fin.cases (Fin.cases (X k.succ * b (rh X)) fun _ => 0)
      fun i => Fin.cases 0 fun j => X k.succ * (2 * M (rh X) * dl i j + c (rh X) * (X i.succ * X j.succ))

/-- 計量の関数と、その微分 -/
structure Geo (T F M T1 F1 M1 a1 b1 c1 : ℝ → ℝ) : Prop where
  T0 : ∀ s, 0 ≤ s → T s ≠ 0
  hF : ∀ s, 0 ≤ s → F s * (1 - 2 * s * M s) = 2 * M s
  dT : ∀ s, 0 ≤ s → HasDerivWithinAt T (T1 s) (Ici 0) s
  dF : ∀ s, 0 ≤ s → HasDerivWithinAt F (F1 s) (Ici 0) s
  dM : ∀ s, 0 ≤ s → HasDerivWithinAt M (M1 s) (Ici 0) s
  da : ∀ s, 0 ≤ s → HasDerivWithinAt (fun t => T1 t * (T t)⁻¹) (a1 s) (Ici 0) s
  db : ∀ s, 0 ≤ s → HasDerivWithinAt (fun t => (1 - 2 * t * M t) * T1 t) (b1 s) (Ici 0) s
  dc : ∀ s, 0 ≤ s → HasDerivWithinAt (fun t => (1 - 2 * t * M t) * F1 t) (c1 s) (Ici 0) s

section curv
variable {T F M T1 F1 M1 a1 b1 c1 : ℝ → ℝ}

set_option maxHeartbeats 1000000

theorem ginv_gM (G : Geo T F M T1 F1 M1 a1 b1 c1) (X : P4) (i j : Fin 4) : ginv (gM T F) X i j = gI T M X i j := by
  have h : (Matrix.of fun i j => gM T F i j X) * (Matrix.of fun i j => gI T M X i j) = 1 := by
    have hT := G.T0 _ (rh_nonneg X)
    have hF := G.hF _ (rh_nonneg X)
    ext i j
    rw [Matrix.mul_apply, s4]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [gM, gI, hT]
    · simp [gM, gI, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
    · simp [gM, gI, Matrix.one_apply, Fin.succ_ne_zero i]
    · have e : (1 : Matrix (Fin 4) (Fin 4) ℝ) i.succ j.succ = dl i j := by
        simp [Matrix.one_apply, dl]
      rw [e]
      simp only [Matrix.of_apply, gM, gI, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_three, zero_mul, zero_add]
      generalize hp : F (rh X) = p at hF ⊢
      generalize hq : M (rh X) = q at hF ⊢
      unfold rh at hF
      have key : dl i 0 * dl 0 j + dl i 1 * dl 1 j + dl i 2 * dl 2 j = dl i j := by
        fin_cases i <;> fin_cases j <;> simp [dl]
      have k1 : dl i 0 * X (Fin.succ 0) + dl i 1 * X (Fin.succ 1) + dl i 2 * X (Fin.succ 2) = X i.succ := by
        fin_cases i <;> simp [dl]
      have k2 : dl 0 j * X (Fin.succ 0) + dl 1 j * X (Fin.succ 1) + dl 2 j * X (Fin.succ 2) = X j.succ := by
        fin_cases j <;> simp [dl]
      linear_combination key - 2 * q * X j.succ * k1 + p * X i.succ * k2 + X i.succ * X j.succ * hF
  rw [ginv, Matrix.inv_eq_right_inv h]; rfl

/-- g_tt の勾配 -/
theorem gr_tt (G : Geo T F M T1 F1 M1 a1 b1 c1) (X : P4) :
    Gr (gM T F 0 0) (sv fun k => -(T1 (rh X) * (2 * X k.succ))) X :=
  ((Gr.rad X (G.dT _ (rh_nonneg X))).neg).congr fun μ => by
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp

/-- x_i x_j φ(ρ) の勾配 -/
theorem gr_xx {φ : ℝ → ℝ} {φ1 : ℝ} (X : P4) (h : HasDerivWithinAt φ φ1 (Ici 0) (rh X)) (i j : Fin 3) :
    Gr (fun Y => Y i.succ * Y j.succ * φ (rh Y)) (sv fun k => (dl k i * X j.succ + dl k j * X i.succ) * φ (rh X)
      + X i.succ * X j.succ * (φ1 * (2 * X k.succ))) X :=
  (((Gr.coord i X).mul (Gr.coord j X)).mul (Gr.rad X h)).congr fun μ => by
    refine Fin.cases ?_ (fun k => ?_) μ
    · simp
    · simp only [sv_succ]; ring

/-- x_i φ(ρ) の勾配 -/
theorem gr_x {φ : ℝ → ℝ} {φ1 : ℝ} (X : P4) (h : HasDerivWithinAt φ φ1 (Ici 0) (rh X)) (i : Fin 3) :
    Gr (fun Y => Y i.succ * φ (rh Y)) (sv fun k => dl k i * φ (rh X) + X i.succ * (φ1 * (2 * X k.succ))) X :=
  ((Gr.coord i X).mul (Gr.rad X h)).congr fun μ => by
    refine Fin.cases ?_ (fun k => ?_) μ
    · simp
    · simp only [sv_succ]; ring

theorem gr_ij (G : Geo T F M T1 F1 M1 a1 b1 c1) (X : P4) (i j : Fin 3) :
    Gr (gM T F i.succ j.succ) (sv fun k => (dl k i * X j.succ + dl k j * X i.succ) * F (rh X)
      + X i.succ * X j.succ * (F1 (rh X) * (2 * X k.succ))) X :=
  ((Gr.const (dl i j) X).add (gr_xx X (G.dF _ (rh_nonneg X)) i j)).congr fun μ => by simp

theorem gr_0j (T F : ℝ → ℝ) (X : P4) (j : Fin 3) : Gr (gM T F 0 j.succ) (fun _ => 0) X := Gr.const 0 X
theorem gr_i0 (T F : ℝ → ℝ) (X : P4) (i : Fin 3) : Gr (gM T F i.succ 0) (fun _ => 0) X := Gr.const 0 X

/-- Σ_l (δ_kl − 2M x_k x_l) x_l = (1 − 2ρM) x_k -/
theorem contr (X : P4) (k : Fin 3) (q : ℝ) :
    ∑ l : Fin 3, (dl k l - X k.succ * X l.succ * (2 * q)) * X l.succ = X k.succ * (1 - 2 * rh X * q) := by
  rw [Fin.sum_univ_three]; unfold rh
  have k1 : dl k 0 * X (Fin.succ 0) + dl k 1 * X (Fin.succ 1) + dl k 2 * X (Fin.succ 2) = X k.succ := by
    fin_cases k <;> simp [dl]
  linear_combination k1

theorem dl_comm {n : ℕ} (i j : Fin n) : dl i j = dl j i := by unfold dl; simp only [eq_comm]

/-- Christoffel 記号の計算 -/
theorem chr_gM (G : Geo T F M T1 F1 M1 a1 b1 c1) (X : P4) (l a b : Fin 4) :
    chr (gM T F) X l a b = chT M (fun t => T1 t * (T t)⁻¹) (fun t => (1 - 2 * t * M t) * T1 t)
      (fun t => (1 - 2 * t * M t) * F1 t) X l a b := by
  have hF := G.hF _ (rh_nonneg X)
  unfold chr
  simp only [ginv_gM G]
  rw [s4]
  refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
    simp only [(gr_tt G X).pd, fun i j => (gr_ij G X i j).pd, fun j => (gr_0j T F X j).pd, fun i => (gr_i0 T F X i).pd,
      sv_zero, sv_succ, gI, chT, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, neg_zero, Finset.sum_const_zero, neg_neg]
  · ring
  · ring
  · have h := contr X l (M (rh X))
    have e : ∀ x : Fin 3, (dl l x - X l.succ * X x.succ * (2 * M (rh X))) * (T1 (rh X) * (2 * X x.succ))
        = 2 * T1 (rh X) * ((dl l x - X l.succ * X x.succ * (2 * M (rh X))) * X x.succ) := fun x => by ring
    simp only [e, ← Finset.mul_sum, h]; ring
  · have h := contr X l (M (rh X))
    have e : ∀ x : Fin 3, (dl l x - X l.succ * X x.succ * (2 * M (rh X)))
        * ((dl a x * X b.succ + dl a b * X x.succ) * F (rh X) + X x.succ * X b.succ * (F1 (rh X) * (2 * X a.succ))
          + ((dl b x * X a.succ + dl b a * X x.succ) * F (rh X) + X x.succ * X a.succ * (F1 (rh X) * (2 * X b.succ)))
          - ((dl x a * X b.succ + dl x b * X a.succ) * F (rh X) + X a.succ * X b.succ * (F1 (rh X) * (2 * X x.succ))))
        = 2 * (dl a b * F (rh X) + X a.succ * X b.succ * F1 (rh X))
          * ((dl l x - X l.succ * X x.succ * (2 * M (rh X))) * X x.succ) := fun x => by
      rw [dl_comm x a, dl_comm x b, dl_comm b a]; ring
    simp only [e, ← Finset.mul_sum, h]
    linear_combination X l.succ * dl a b * hF

/-! ### Ricci テンソル -/

/-- Christoffel 記号の微分の表 ∂_e Γ^l_ab -/
noncomputable def dchT (M a c M1 a1 b b1 c1 : ℝ → ℝ) (X : P4) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  Fin.cases (fun _ _ _ => 0) fun e =>
    Fin.cases (Fin.cases (Fin.cases 0 fun j => dl e j * a (rh X) + X j.succ * (a1 (rh X) * (2 * X e.succ)))
        fun i => Fin.cases (dl e i * a (rh X) + X i.succ * (a1 (rh X) * (2 * X e.succ))) fun _ => 0)
      fun k => Fin.cases (Fin.cases (dl e k * b (rh X) + X k.succ * (b1 (rh X) * (2 * X e.succ))) fun _ => 0)
        fun i => Fin.cases 0 fun j =>
          (dl e k * M (rh X) + X k.succ * (M1 (rh X) * (2 * X e.succ))) * (2 * dl i j)
            + (dl e k * (X i.succ * X j.succ * c (rh X))
              + X k.succ * ((dl e i * X j.succ + dl e j * X i.succ) * c (rh X)
                + X i.succ * X j.succ * (c1 (rh X) * (2 * X e.succ))))

theorem d_chT {a b c : ℝ → ℝ} (X : P4) (hM : HasDerivWithinAt M (M1 (rh X)) (Ici 0) (rh X))
    (ha : HasDerivWithinAt a (a1 (rh X)) (Ici 0) (rh X)) (hb : HasDerivWithinAt b (b1 (rh X)) (Ici 0) (rh X))
    (hc : HasDerivWithinAt c (c1 (rh X)) (Ici 0) (rh X)) (e l i j : Fin 4) :
    pd4 e (fun Y => chT M a b c Y l i j) X = dchT M a c M1 a1 b b1 c1 X e l i j := by
  have z : ∀ e, pd4 e (fun _ => (0 : ℝ)) X = 0 := fun e => (Gr.const 0 X).pd e
  refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · refine (z e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine ((gr_x X ha j).pd e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine ((gr_x X ha i).pd e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine (z e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine ((gr_x X hb l).pd e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine (z e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · refine (z e).trans ?_
    refine Fin.cases ?_ (fun e => ?_) e <;> rfl
  · have h := ((gr_x X hM l).mul (Gr.const (2 * dl i j) X)).add ((Gr.coord l X).mul (gr_xx X hc i j))
    have e1 : (fun Y : P4 => chT M a b c Y l.succ i.succ j.succ)
        = fun Y => Y l.succ * M (rh Y) * (2 * dl i j) + Y l.succ * (Y i.succ * Y j.succ * c (rh Y)) := by
      funext Y
      show Y l.succ * (2 * M (rh Y) * dl i j + c (rh Y) * (Y i.succ * Y j.succ)) = _
      ring
    rw [e1, h.pd]
    refine Fin.cases ?_ (fun e => ?_) e
    · simp only [sv_zero, mul_zero, add_zero]; rfl
    · simp only [sv_succ, dchT, Fin.cases_succ]; ring

/-- Ricci テンソルの表 -/
noncomputable def ricT (M a c M1 a1 b b1 : ℝ → ℝ) (X : P4) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases (3 * b (rh X) + 2 * rh X * b1 (rh X)
      + rh X * b (rh X) * (2 * M (rh X) - a (rh X) + rh X * c (rh X))) fun _ => 0)
    fun i => Fin.cases 0 fun j =>
      (4 * M (rh X) + 4 * rh X * M1 (rh X) - a (rh X) - rh X * c (rh X)
          + 2 * M (rh X) * rh X * (2 * M (rh X) + a (rh X) + rh X * c (rh X))) * dl i j
        + (3 * c (rh X) - 4 * M1 (rh X) - 2 * a1 (rh X) - 4 * M (rh X) ^ 2 - 2 * M (rh X) * rh X * c (rh X)
          - a (rh X) ^ 2 + rh X * a (rh X) * c (rh X)) * (X i.succ * X j.succ)

theorem ric_table (M a b c M1 a1 b1 c1 : ℝ → ℝ) (X : P4) (i j : Fin 4) :
    ricciOf (chT M a b c X) (dchT M a c M1 a1 b b1 c1 X) i j = ricT M a c M1 a1 b b1 X i j := by
  unfold ricciOf
  simp only [s4]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [chT, dchT, ricT, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
      zero_sub, neg_zero, Finset.sum_const_zero]
  · generalize M (rh X) = q
    generalize a (rh X) = a
    generalize b (rh X) = b
    generalize c (rh X) = c
    generalize b1 (rh X) = b1
    unfold rh
    simp [Fin.sum_univ_three, dl]; ring
  · generalize M (rh X) = q
    generalize a (rh X) = a
    generalize b (rh X) = b
    generalize c (rh X) = c
    generalize M1 (rh X) = q1
    generalize a1 (rh X) = a1
    generalize c1 (rh X) = c1
    unfold rh
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, dl] <;> ring

/-- Ricci テンソルの計算(中心と軸の上も含む) -/
theorem ric_gM (G : Geo T F M T1 F1 M1 a1 b1 c1) (X : P4) (i j : Fin 4) :
    ric (gM T F) X i j = ricT M (fun t => T1 t * (T t)⁻¹) (fun t => (1 - 2 * t * M t) * F1 t) M1 a1
      (fun t => (1 - 2 * t * M t) * T1 t) b1 X i j := by
  have e : ∀ Y, chr (gM T F) Y = chT M (fun t => T1 t * (T t)⁻¹) (fun t => (1 - 2 * t * M t) * T1 t)
      (fun t => (1 - 2 * t * M t) * F1 t) Y := fun Y => by
    funext l a b; exact chr_gM G Y l a b
  have r := rh_nonneg X
  unfold ric
  simp only [e]
  have e2 : (fun e l a b => pd4 e (fun Y => chT M (fun t => T1 t * (T t)⁻¹) (fun t => (1 - 2 * t * M t) * T1 t)
      (fun t => (1 - 2 * t * M t) * F1 t) Y l a b) X) = dchT M (fun t => T1 t * (T t)⁻¹)
        (fun t => (1 - 2 * t * M t) * F1 t) M1 a1 (fun t => (1 - 2 * t * M t) * T1 t) b1 c1 X := by
    funext e l a b
    exact d_chT X (G.dM _ r) (G.da _ r) (G.db _ r) (G.dc _ r) e l a b
  rw [e2]
  exact ric_table M _ _ _ M1 a1 b1 c1 X i j

end curv

end CFT.MonopoleCartesian
