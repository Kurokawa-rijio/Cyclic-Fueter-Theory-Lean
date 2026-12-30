/-
  XV.13 の部品（B）：左右両方の拘束が、一つの空間の上で、余分な項なしに同時に閉じること（U = 0）。

  正準交換関係をみたす場の係数 P_i(n), d_i(n) と、左右のゴーストをもつ一つの空間があり、α = −23ħ/(24π) のとき、
  場から作った左右の拘束（ゴーストと定数 −1 を足したもの）𝒯, 𝒯′ は
    [𝒯_m, 𝒯_n] = (m−n)𝒯_{m+n}、 [𝒯′_m, 𝒯′_n] = (m−n)𝒯′_{m+n}、 [𝒯_m, 𝒯′_n] = 0
  をみたす（`both_closed`）。空間は 0 でない。仮定は ħ ≠ 0 と、規格化 λμ = ħ/π、ν² = ħ/2π だけである。
  範囲：U = 0。左右のゴーストは互いに交換する作用素として作った（拘束はゴーストの二次式なので、反交換でも同じ関係になる）。
-/
import CFT.Quantum.GhostCentral
import CFT.Quantum.FieldRealization

set_option maxHeartbeats 1000000

namespace CFT.BothC

open CFT.Vir CFT.GravC CFT.VertW CFT.CanM CFT.ConA CFT.Ghost CFT.TwoS
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ゴーストを足した拘束（定義） -/
noncomputable def TT {j k w b c : ℤ → Module.End ℂ V} (g : Grav j k w) (h : BC b c) (p q : ℂ) (n : ℤ) : Module.End ℂ V :=
  T g p q (-(p * q)) n + Lg h n + (if n = 0 then (-1 : ℂ) else 0) • 1

/-- 左右の部品がすべて交換すれば、左右の拘束も交換する -/
theorem TT_comm {j k w b c j' k' w' b' c' : ℤ → Module.End ℂ V} (g : Grav j k w) (h : BC b c) (g' : Grav j' k' w') (h' : BC b' c')
    (cm : ∀ x ∈ ({j, k, w, b, c} : Set (ℤ → Module.End ℂ V)), ∀ y ∈ ({j', k', w', b', c'} : Set (ℤ → Module.End ℂ V)),
      ∀ m n, x m * y n = y n * x m) (p q p' q' : ℂ) (m n : ℤ) :
    TT g h p q m * TT g' h' p' q' n = TT g' h' p' q' n * TT g h p q m := by
  have k1 : ∀ y ∈ ({j', k', w', b', c'} : Set (ℤ → Module.End ℂ V)), ∀ l, Commute (T g p q (-(p * q)) m) (y l) :=
    fun y hy l => (T_commute g p q _ (y l) (fun i => (cm j (by simp) y hy i l).symm) (fun i => (cm k (by simp) y hy i l).symm)
      (fun i => (cm w (by simp) y hy i l).symm) m).symm
  have k2 : ∀ y ∈ ({j', k', w', b', c'} : Set (ℤ → Module.End ℂ V)), ∀ l, Commute (Lg h m) (y l) :=
    fun y hy l => (Lg_commute h (y l) (fun i => (cm b (by simp) y hy i l).symm) (fun i => (cm c (by simp) y hy i l).symm) m).symm
  have a1 : Commute (T g p q (-(p * q)) m) (T g' p' q' (-(p' * q')) n) :=
    T_commute g' p' q' _ _ (k1 j' (by simp)) (k1 k' (by simp)) (k1 w' (by simp)) n
  have a2 : Commute (T g p q (-(p * q)) m) (Lg h' n) := Lg_commute h' _ (k1 b' (by simp)) (k1 c' (by simp)) n
  have a3 : Commute (Lg h m) (T g' p' q' (-(p' * q')) n) :=
    T_commute g' p' q' _ _ (k2 j' (by simp)) (k2 k' (by simp)) (k2 w' (by simp)) n
  have a4 : Commute (Lg h m) (Lg h' n) := Lg_commute h' _ (k2 b' (by simp)) (k2 c' (by simp)) n
  have s1 : ∀ (r : ℂ) (X : Module.End ℂ V), Commute X (r • (1 : Module.End ℂ V)) := fun r X => by
    show X * (r • 1) = (r • 1) * X
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  unfold TT
  exact (((a1.add_right a2).add_left (a3.add_right a4)).add_right (s1 _ _)).add_left (s1 _ _).symm

variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]

theorem lf_neg_add (X : Module.End ℂ V1) (r : ℂ) :
    (lf (-X + r • (1 : Module.End ℂ V1)) : Module.End ℂ (V1 ⊗[ℂ] V2)) = -lf X + r • 1 := by
  refine TensorProduct.ext' fun x y => ?_
  show (-X x + r • x) ⊗ₜ[ℂ] y = -(X x ⊗ₜ[ℂ] y) + r • (x ⊗ₜ[ℂ] y)
  rw [TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
theorem lf_neg (X : Module.End ℂ V1) : (lf (-X) : Module.End ℂ (V1 ⊗[ℂ] V2)) = -lf X :=
  TensorProduct.ext' fun x y => TensorProduct.neg_tmul (X x) y

theorem bc_lf {b c : ℤ → Module.End ℂ V1} (h : BC b c) : BC (V := V1 ⊗[ℂ] V2) (fun n => lf (b n)) (fun n => lf (c n)) := by
  refine ⟨fun m n => ?_, fun m n => ?_, fun m n => ?_, fin_l h.finb, fin_l h.finc⟩
  · rw [lf_mul, lf_mul, h.bb, lf_neg]
  · rw [lf_mul, lf_mul, h.cc, lf_neg]
  · rw [lf_mul, lf_mul, h.bc, lf_neg_add]

theorem lf_smul (r : ℂ) (X : Module.End ℂ V1) : (lf (r • X) : Module.End ℂ (V1 ⊗[ℂ] V2)) = r • lf X :=
  TensorProduct.ext' fun x y => (TensorProduct.smul_tmul' r (X x) y).symm

theorem lf_addd (X Y : Module.End ℂ V1) : (lf (X + Y) : Module.End ℂ (V1 ⊗[ℂ] V2)) = lf X + lf Y :=
  TensorProduct.ext' fun x y => TensorProduct.add_tmul (X x) (Y x) y

/-- 正準交換関係は、テンソル積の左の因子に働かせても成り立つ -/
theorem can_lf {hb : ℂ} {P d : Fin 3 → ℤ → Module.End ℂ V1} (h : Can hb P d) :
    Can (V := V1 ⊗[ℂ] V2) hb (fun i n => lf (P i n)) (fun i n => lf (d i n)) := by
  refine ⟨fun i j m n => ?_, fun i j m n => ?_, fun i j m n => ?_⟩
  · rw [lf_mul, lf_mul, h.pp]
  · rw [lf_mul, lf_mul, h.dd]
  · rw [lf_mul, lf_mul, h.dp, lf_add _ 0, zero_mul, add_zero]

theorem lc_lf (P d : Fin 3 → ℤ → Module.End ℂ V1) (i j : Fin 3) (σ : ℤ) (s : ℂ) (n : ℤ) :
    lc (V := V1 ⊗[ℂ] V2) (fun i n => lf (P i n)) (fun i n => lf (d i n)) i j σ s n = lf (lc P d i j σ s n) := by
  unfold lc
  rw [lf_addd, lf_smul, lf_smul]

/-- 場から作った j, k, w を並べたもの（略記） -/
theorem modes_lf (P d : Fin 3 → ℤ → Module.End ℂ V1) (lam mu nu : ℂ) (σ : ℤ) :
    jj (V := V1 ⊗[ℂ] V2) (fun i n => lf (P i n)) (fun i n => lf (d i n)) lam σ = (fun n => lf (jj P d lam σ n)) ∧
    kk (V := V1 ⊗[ℂ] V2) (fun i n => lf (P i n)) (fun i n => lf (d i n)) mu σ = (fun n => lf (kk P d mu σ n)) ∧
    ww (V := V1 ⊗[ℂ] V2) (fun i n => lf (P i n)) (fun i n => lf (d i n)) nu σ = (fun n => lf (ww P d nu σ n)) := by
  refine ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩
  · unfold jj; rw [lc_lf, lf_smul]
  · unfold kk; rw [lc_lf, lf_smul]
  · unfold ww; rw [lc_lf, lf_smul]

/-- 左右両方の拘束が、余分な項なしに同時に閉じる場の係数が V の上にある（定義） -/
def Closed (V : Type*) [AddCommGroup V] [Module ℂ V] (hb lam mu nu : ℂ) : Prop :=
  ∃ (P d : Fin 3 → ℤ → Module.End ℂ V) (b c b' c' : ℤ → Module.End ℂ V), Can hb P d ∧
    ∃ (g : Grav (jj P d lam 1) (kk P d mu 1) (ww P d nu 1)) (g' : Grav (jj P d lam (-1)) (kk P d mu (-1)) (ww P d nu (-1)))
      (h : BC b c) (h' : BC b' c'),
      let p := Complex.I * Real.pi * lam / hb
      let q := -(Complex.I * Real.pi * (-(23 * hb / (24 * Real.pi))) * mu / hb)
      (∀ m n : ℤ, TT g h p q m * TT g h p q n = TT g h p q n * TT g h p q m + ((m : ℂ) - n) • TT g h p q (m + n)) ∧
      (∀ m n : ℤ, TT g' h' p q m * TT g' h' p q n = TT g' h' p q n * TT g' h' p q m + ((m : ℂ) - n) • TT g' h' p q (m + n)) ∧
      ∀ m n : ℤ, TT g h p q m * TT g' h' p q n = TT g' h' p q n * TT g h p q m

/-- 一般の形：交換する左右の組 X, Y と、ゴーストの組があれば、(V0 ⊗ E) ⊗ E の上で閉じる -/
theorem closed_gen {V0 E : Type*} [AddCommGroup V0] [Module ℂ V0] [AddCommGroup E] [Module ℂ E] {hb lam mu nu : ℂ}
    (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi)) {X Y : Fin 3 → ℤ → Module.End ℂ V0}
    (tX : FieldR.Tri X) (tY : FieldR.Tri Y) (gX : Grav (X 1) (X 0) (X 2)) (gY : Grav (Y 1) (Y 0) (Y 2))
    (cc : ∀ a b m n, X a m * Y b n = Y b n * X a m) {bM cM : ℤ → Module.End ℂ E} (gh : BC bM cM) :
    Closed ((V0 ⊗[ℂ] E) ⊗[ℂ] E) hb lam mu nu := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlm : lam * mu ≠ 0 := by rw [hl]; exact div_ne_zero hh hpi
  have hnn : nu * nu ≠ 0 := by rw [hn]; exact div_ne_zero hh (mul_ne_zero two_ne_zero hpi)
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := FieldR.back (left_ne_zero_of_mul hlm) (right_ne_zero_of_mul hlm)
    (left_ne_zero_of_mul hnn) X Y
  have hcan := can_lf (V2 := E) (can_lf (V2 := E) (FieldR.can_real hl hn tX tY cc))
  generalize FieldR.Pr lam mu nu X Y = P at a1 a2 a3 b1 b2 b3 hcan
  generalize FieldR.dr lam mu nu X Y = d at a1 a2 a3 b1 b2 b3 hcan
  have ml := fun σ => modes_lf (V1 := V0) (V2 := E) P d lam mu nu σ
  have mm := fun σ => modes_lf (V1 := V0 ⊗[ℂ] E) (V2 := E) (fun i n => lf (P i n)) (fun i n => lf (d i n)) lam mu nu σ
  refine ⟨fun i n => lf (lf (P i n)), fun i n => lf (lf (d i n)), fun n => lf (rf (bM n)), fun n => lf (rf (cM n)),
    fun n => rf (bM n), fun n => rf (cM n), hcan, ?_⟩
  rw [(mm 1).1, (mm 1).2.1, (mm 1).2.2, (mm (-1)).1, (mm (-1)).2.1, (mm (-1)).2.2, (ml 1).1, (ml 1).2.1, (ml 1).2.2,
    (ml (-1)).1, (ml (-1)).2.1, (ml (-1)).2.2, a1, a2, a3, b1, b2, b3]
  have G1 := (full_model (full_model gX gh).1 gh).1
  have G2 := (full_model (full_model gY gh).1 gh).1
  have H1 : BC (V := (V0 ⊗[ℂ] E) ⊗[ℂ] E) (fun n => lf (rf (bM n))) (fun n => lf (rf (cM n))) := bc_lf (full_model gX gh).2.1
  have H2 : BC (V := (V0 ⊗[ℂ] E) ⊗[ℂ] E) (fun n => rf (bM n)) (fun n => rf (cM n)) := (full_model (full_model gX gh).1 gh).2.1
  have hc26 := central_alpha (hb := hb) (lam := lam) (mu := mu) (al := -(23 * hb / (24 * Real.pi))) hh hl
  have h26 := hc26.1.trans (hc26.2 rfl)
  have ab : ∀ (A : Module.End ℂ V0) (B : Module.End ℂ E),
      (lf (rf B) * lf (lf A) : Module.End ℂ ((V0 ⊗[ℂ] E) ⊗[ℂ] E)) = lf (lf A) * lf (rf B) :=
    fun A B => by rw [lf_mul, lf_mul, lf_rf]
  refine ⟨G1, G2, H1, H2, fun m n => ?_, fun m n => ?_, fun m n => ?_⟩
  · refine anomaly_free G1 H1 ?_ h26 m n
    intro x hx m n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨ab _ _, ab _ _⟩
  · refine anomaly_free G2 H2 ?_ h26 m n
    intro x hx m n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨lf_rf _ _, lf_rf _ _⟩
  · refine TT_comm G1 H1 G2 H2 ?_ _ _ _ _ m n
    have key : ∀ a b m n, (lf (lf (X a m)) * lf (lf (Y b n)) : Module.End ℂ ((V0 ⊗[ℂ] E) ⊗[ℂ] E))
        = lf (lf (Y b n)) * lf (lf (X a m)) := fun a b m n => by rw [lf_mul, lf_mul, lf_mul, lf_mul, cc]
    intro x hx y hy m n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact key 1 1 m n
      · exact key 1 0 m n
      · exact key 1 2 m n
      · exact (lf_rf _ (bM n)).symm
      · exact (lf_rf _ (cM n)).symm
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact key 0 1 m n
      · exact key 0 0 m n
      · exact key 0 2 m n
      · exact (lf_rf _ (bM n)).symm
      · exact (lf_rf _ (cM n)).symm
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact key 2 1 m n
      · exact key 2 0 m n
      · exact key 2 2 m n
      · exact (lf_rf _ (bM n)).symm
      · exact (lf_rf _ (cM n)).symm
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ab (Y 1 n) (bM m)
      · exact ab (Y 0 n) (bM m)
      · exact ab (Y 2 n) (bM m)
      · exact (lf_rf _ (bM n)).symm
      · exact (lf_rf _ (cM n)).symm
    · rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ab (Y 1 n) (cM m)
      · exact ab (Y 0 n) (cM m)
      · exact ab (Y 2 n) (cM m)
      · exact (lf_rf _ (bM n)).symm
      · exact (lf_rf _ (cM n)).symm

/-- 値 1 をとる一次形式がある（定義）。空間が 0 でないことを確かめるために使う -/
def HasF (V : Type*) [AddCommGroup V] [Module ℂ V] : Prop := ∃ (f : V →ₗ[ℂ] ℂ) (v : V), f v = 1

theorem HasF.nontrivial {V : Type*} [AddCommGroup V] [Module ℂ V] (h : HasF V) : Nontrivial V := by
  obtain ⟨f, v, hv⟩ := h
  exact ⟨⟨v, 0, fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv⟩⟩

theorem hasF_t (h1 : HasF V1) (h2 : HasF V2) : HasF (V1 ⊗[ℂ] V2) := by
  obtain ⟨f, v, hf⟩ := h1
  obtain ⟨g, w, hg⟩ := h2
  refine ⟨(LinearMap.mul' ℂ ℂ).comp (TensorProduct.map f g), v ⊗ₜ w, ?_⟩
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, hf, hg, LinearMap.mul'_apply, one_mul]

theorem hasF_R : HasF VertM.R :=
  ⟨(MvPolynomial.aeval (R := ℂ) (S₁ := ℂ) (fun _ => (0 : ℂ))).toLinearMap, 1, map_one (MvPolynomial.aeval (R := ℂ) (S₁ := ℂ) _)⟩

theorem hasF_T2 : HasF T2 := hasF_t (V1 := VertM.R) (V2 := VertM.R) hasF_R hasF_R

theorem hasF_S2 : HasF S2 := by
  obtain ⟨f, v, hf⟩ := hasF_T2
  refine ⟨f.comp (Finsupp.lapply 0), Finsupp.single 0 v, ?_⟩
  rw [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.single_eq_same, hf]

theorem hasF_Ext : HasF Ext :=
  ⟨(CliffordAlgebra.lift (0 : QuadraticForm ℂ M0) (A := ℂ) ⟨0, fun m => by simp⟩).toLinearMap, 1,
    map_one (CliffordAlgebra.lift (0 : QuadraticForm ℂ M0) (A := ℂ) ⟨0, fun m => by simp⟩)⟩

/-- XV.13 の部品：場から作った左右両方の拘束が、α = −23ħ/(24π) で、余分な項なしに同時に閉じる空間がある（U = 0） -/
theorem both_closed {hb lam mu nu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V), Nontrivial V ∧ Closed V hb lam mu nu := by
  have cc : ∀ a b m n, (![JL 1 0 1, JL 0 1 1, JL 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) a m
      * (![JRt 1 0 1, JRt 0 1 1, JRt 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) b n
      = (![JRt 1 0 1, JRt 0 1 1, JRt 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) b n
        * (![JL 1 0 1, JL 0 1 1, JL 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) a m := by
    intro a b m n
    fin_cases a <;> fin_cases b <;> exact JL_JR _ _ _ _ _ _ _ _
  exact ⟨_, _, _, (hasF_t (hasF_t hasF_S2 hasF_Ext) hasF_Ext).nontrivial, closed_gen (V0 := S2) (E := Ext) hh hl hn (FieldR.tri_of (gravL 1 1 1)) (FieldR.tri_of (gravR 1 1 1))
    (gravL 1 1 1) (gravR 1 1 1) cc ghost_model⟩

end CFT.BothC
