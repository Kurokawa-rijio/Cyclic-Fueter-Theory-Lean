/-
  XI.7-B の補い、4 段目:重力を入れた単極子は、直交座標で、中心も含むすべての点で 4 次元の方程式をみたす

  座標 X = (t, x)、ρ = |x|² として
    A_i^a = ε_aij x_j U(ρ)、A_t = 0、Φ^a = x_a H(ρ)
    g_tt = −(1 − 2ρM)S²、g_ij = δ_ij + x_i x_j 2M/(1 − 2ρM)、g_ti = 0
  は、X のすべての点(中心 x = 0 と軸の上も含む)で
    Einstein 16 成分    G_ij = 2α²T_ij
    Yang–Mills 12 成分  ∂_i(√−g F^{ij a}) + ε_abc A_i^b √−g F^{ij c} = √−g ε_abc Φ^b D^jΦ^c
    Higgs 3 成分        ∂_i(√−g D^iΦ^a) + ε_abc A_i^b √−g D^iΦ^c = 0
  をみたす(CartEYMH)。微分は実際の偏微分。

  定理:
    * cart_of_radial:動径の方程式の解で、中心で滑らかなもの(SmoothCentre)は、すべての X で CartEYMH をみたす
    * cart_smooth:計量・ゲージ場・Higgs 場の成分は ℝ⁴ 全体で C^∞ で、√−g > 0(vol_S:√−g = S)
    * exists_cartesian:結合 α² = ε² が小さいとき、このような解がある(N ≥ 1/2、遠方で W → 0、h → 1、σ → 1)

  断り:ゲージ結合 1、Higgs の遠方の値 1、ポテンシャル 0。球座標・A³ = cos θ dφ のゲージとの間の変換は、ここでは使っていない
  (同じ動径の関数から作った二つの形が、それぞれ方程式をみたすことを、別々に示した)。
-/
import CFT.Quantum.CartesianGaugeHiggs
import CFT.Quantum.CartesianRadialIdentities

namespace CFT.MonopoleCartesian

open Set Filter Topology
open CFT.PsMonopole (RadialEYMH eps3 Near)
open CFT.MonopoleCentre (SmoothCentre hgA hgPhi hgG hgT hedgehog_smooth exists_smooth_gravitating)
open CFT.MonopoleFourDim (nn EYMH4 lap rad)

/-- 点 X での 4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分 -/
def CartEYMH (al : ℝ) (g : Fin 4 → Fin 4 → P4 → ℝ) (A : Fin 4 → Fin 3 → P4 → ℝ) (Φ : Fin 3 → P4 → ℝ) (X : P4) : Prop :=
  (∀ i j, ein g X i j = 2 * al * strT g A Φ X i j) ∧ (∀ j a, ymL g A X j a = ymR g A Φ X j a) ∧ ∀ a, hgL g A Φ X a = 0

/-- −g_tt = (1 − 2ρM)S² -/
noncomputable def TT (M S : ℝ → ℝ) (s : ℝ) : ℝ := (1 - 2 * s * M s) * S s ^ 2
/-- F = 2M/(1 − 2ρM) -/
noncomputable def FF (M : ℝ → ℝ) (s : ℝ) : ℝ := 2 * M s / (1 - 2 * s * M s)

section
variable {U U1 U2 H H1 H2 M M1 M2 S S1 S2 : ℝ → ℝ} {W W' h h' m σ : ℝ → ℝ} {al : ℝ}

local notation "J" => jt U U1 U2 H H1 H2 M M1 M2 S S1 S2

/-- F' -/
noncomputable def Fd (M M1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * M1 s * (1 - 2 * s * M s)⁻¹ - 2 * M s * (1 - 2 * s * M s)⁻¹ ^ 2 * (-2 * M s - 2 * s * M1 s)

set_option maxHeartbeats 1000000

theorem geo_of (np : ∀ s, 0 ≤ s → (J s).n s ≠ 0) (Sp : ∀ s, 0 ≤ s → S s ≠ 0) (dM : D2 M M1 M2) (dS : D2 S S1 S2) :
    Geo (TT M S) (FF M) M (fun s => (J s).T1 s) (Fd M M1) M1 (fun s => (J s).a1 s ((J s).n s)⁻¹ (S s)⁻¹)
      (fun s => (J s).b1 s) (derivWithin (fun t => (1 - 2 * t * M t) * Fd M M1 t) (Ici 0)) := by
  have dn := fun s (hs : (0 : ℝ) ≤ s) => d_n (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) (S := S)
    (S1 := S1) (S2 := S2) dM hs
  have dn1 := fun s (hs : (0 : ℝ) ≤ s) => d_n1 (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) (S := S)
    (S1 := S1) (S2 := S2) dM hs
  have dT : ∀ s, 0 ≤ s → HasDerivWithinAt (TT M S) ((J s).T1 s) (Ici 0) s := fun s hs =>
    ((dn s hs).mul ((dS.d0 s hs).pow 2)).congr_deriv (by
      simp only [Jet.T1, jt, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have dT1 : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => (J s).T1 s) ((J s).T2 s) (Ici 0) s := fun s hs =>
    (((dn1 s hs).mul ((dS.d0 s hs).pow 2)).add ((((dn s hs).const_mul 2).mul (dS.d0 s hs)).mul (dS.d1 s hs))).congr_deriv
      (by simp only [Jet.T2, jt, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have T0 : ∀ s, 0 ≤ s → TT M S s ≠ 0 := fun s hs => mul_ne_zero (np s hs) (pow_ne_zero 2 (Sp s hs))
  refine ⟨T0, ?_, dT, ?_, dM.d0, ?_, ?_, ?_⟩
  · intro s hs
    have := np s hs
    exact div_mul_cancel₀ _ this
  · intro s hs
    have k := np s hs
    refine (((dM.d0 s hs).const_mul 2).div (dn s hs) k).congr_deriv ?_
    have e : (J s).n1 s = -2 * M s - 2 * s * M1 s := rfl
    have e' : (J s).n s = 1 - 2 * s * M s := rfl
    rw [e'] at k
    rw [e, e', Fd]; field_simp; ring
  · intro s hs
    have k := np s hs
    have l := Sp s hs
    refine ((dT1 s hs).mul ((dT s hs).inv (T0 s hs))).congr_deriv ?_
    have e : TT M S s = (J s).n s * S s ^ 2 := rfl
    rw [e]
    have e1 : (J s).T1 s = (J s).n1 s * S s ^ 2 + 2 * (J s).n s * S s * S1 s := rfl
    have e2 : (J s).T2 s = (J s).n2 s * S s ^ 2 + 4 * (J s).n1 s * S s * S1 s + 2 * (J s).n s * S1 s ^ 2
      + 2 * (J s).n s * S s * S2 s := rfl
    have e3 : (J s).a1 s ((J s).n s)⁻¹ (S s)⁻¹ = ((J s).n s)⁻¹ * (J s).n2 s - ((J s).n s)⁻¹ ^ 2 * (J s).n1 s ^ 2
      + 2 * ((S s)⁻¹ * S2 s - (S s)⁻¹ ^ 2 * S1 s ^ 2) := rfl
    rw [e1, e2, e3]
    generalize (J s).n s = n at k ⊢
    generalize (J s).n1 s = n1
    generalize (J s).n2 s = n2
    field_simp; ring
  · intro s hs
    exact ((dn s hs).mul (dT1 s hs)).congr_deriv rfl
  · intro s hs
    have k := (dn s hs).differentiableWithinAt
    have k1 := ((dn s hs).inv (np s hs)).differentiableWithinAt
    have k2 := (dn1 s hs).differentiableWithinAt
    have k3 := (dM.d0 s hs).differentiableWithinAt
    have k4 := (dM.d1 s hs).differentiableWithinAt
    exact (k.mul (((k4.const_mul 2).mul k1).sub (((k3.const_mul 2).mul (k1.pow 2)).mul k2))).hasDerivWithinAt

theorem fT_smul (c p q : ℝ) (X : P4) (i j : Fin 4) (a : Fin 3) : c * fT p q X i j a = fT (c * p) (c * q) X i j a := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [fT]
  · simp [fT]
  · simp [fT]
  · simp only [fT, Fin.cases_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem dT_smul (c p q : ℝ) (X : P4) (i : Fin 4) (a : Fin 3) : c * dT p q X i a = dT (c * p) (c * q) X i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [dT]
  · simp only [dT, Fin.cases_succ]; ring

/-- g^ij g_ij = 4 -/
theorem tr_g (T F M : ℝ → ℝ) (X : P4) (hT : T (rh X) ≠ 0) (hF : F (rh X) * (1 - 2 * rh X * M (rh X)) = 2 * M (rh X)) :
    tr4 (gI T M X) (fun i j => gM T F i j X) = 4 := by
  unfold tr4
  simp only [s4, gI, gM, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
  have e : -(T (rh X))⁻¹ * -T (rh X) = 1 := by field_simp
  rw [e]
  generalize F (rh X) = f at hF ⊢
  generalize M (rh X) = q at hF ⊢
  have x : ∑ i : Fin 3, ∑ j : Fin 3, (dl i j - X i.succ * X j.succ * (2 * q)) * (dl i j + X i.succ * X j.succ * f)
      = 3 + rh X * (f * (1 - 2 * rh X * q) - 2 * q) := by
    unfold rh; simp [Fin.sum_univ_three, dl]; ring
  rw [x, hF]; ring

variable (C : SmoothCentre W h m σ U H M S) (R : RadialEYMH al W W' h h' m σ)

/-- √−g = S -/
theorem vol_S (np : ∀ s, 0 ≤ s → 0 < 1 - 2 * s * M s) (Sp : ∀ s, 0 ≤ s → 0 < S s) (X : P4) :
    vol (gM (TT M S) (FF M)) X = S (rh X) := by
  have n0 := (np _ (rh_nonneg X)).ne'
  rw [vol_eq, TT, FF]
  have e : (1 - 2 * rh X * M (rh X)) * S (rh X) ^ 2 * (1 + rh X * (2 * M (rh X) / (1 - 2 * rh X * M (rh X))))
      = S (rh X) ^ 2 := by field_simp; ring
  rw [e, Real.sqrt_sq (Sp _ (rh_nonneg X)).le]

include C R in
theorem cart_core (dU : D2 U U1 U2) (dH : D2 H H1 H2) (dM : D2 M M1 M2) (dS : D2 S S1 S2) (X : P4) :
    CartEYMH al (gM (TT M S) (FF M)) (hA U) (hP H) X := by
  have np : ∀ t, 0 ≤ t → (J t).n t ≠ 0 := fun t ht => (C.np t ht).ne'
  have Sp : ∀ t, 0 ≤ t → S t ≠ 0 := fun t ht => (C.S0 t ht).ne'
  have G := geo_of (U := U) (U1 := U1) (U2 := U2) (H := H) (H1 := H1) (H2 := H2) np Sp dM dS
  have r0 := rh_nonneg X
  obtain ⟨zY, zH, zA, zB, z0⟩ := coef_zero C R dU dH dM dS r0
  have eI : ∀ Y, ginv (gM (TT M S) (FF M)) Y = gI (TT M S) M Y := fun Y => by
    funext i j; exact ginv_gM G Y i j
  have eF : ∀ Y, fs (hA U) Y = fT ((J (rh Y)).p (rh Y)) ((J (rh Y)).q) Y := fun Y => by
    funext i j a; exact fs_eq Y (dU.d0 _ (rh_nonneg Y)) i j a
  have eD : ∀ Y, dP (hA U) (hP H) Y = dT ((J (rh Y)).A (rh Y)) ((J (rh Y)).B) Y := fun Y => by
    funext i a; exact dP_eq Y (dH.d0 _ (rh_nonneg Y)) i a
  have k2 : ∀ Y i j a, vol (gM (TT M S) (FF M)) Y * up2 (ginv (gM (TT M S) (FF M)) Y) (fs (hA U) Y) i j a
      = fT (S (rh Y) * (J (rh Y)).n (rh Y) * (J (rh Y)).p (rh Y)) ((J (rh Y)).v (rh Y)) Y i j a := by
    intro Y i j a
    rw [vol_S C.np C.S0, eI, eF, up2_eq, fT_smul, ← mul_assoc]; rfl
  have k1 : ∀ Y i a, vol (gM (TT M S) (FF M)) Y * up1 (ginv (gM (TT M S) (FF M)) Y) (dP (hA U) (hP H) Y) i a
      = dT (S (rh Y) * (J (rh Y)).A (rh Y)) ((J (rh Y)).bh (rh Y)) Y i a := by
    intro Y i a
    rw [vol_S C.np C.S0, eI, eD, up1_eq, dT_smul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Einstein
    have hT := G.T0 _ r0
    have hF := G.hF _ r0
    have n0 := np _ r0
    have S0 := Sp _ r0
    have ea : (J (rh X)).T1 (rh X) * (TT M S (rh X))⁻¹ = (J (rh X)).a (rh X) ((J (rh X)).n (rh X))⁻¹ (S (rh X))⁻¹ := by
      have e : TT M S (rh X) = (J (rh X)).n (rh X) * S (rh X) ^ 2 := rfl
      have e1 : (J (rh X)).T1 (rh X) = (J (rh X)).n1 (rh X) * S (rh X) ^ 2
        + 2 * (J (rh X)).n (rh X) * S (rh X) * S1 (rh X) := rfl
      have e2 : (J (rh X)).a (rh X) ((J (rh X)).n (rh X))⁻¹ (S (rh X))⁻¹
        = ((J (rh X)).n (rh X))⁻¹ * (J (rh X)).n1 (rh X) + 2 * (S (rh X))⁻¹ * S1 (rh X) := rfl
      rw [e, e1, e2]
      generalize (J (rh X)).n (rh X) = n at n0 ⊢
      field_simp; ring
    have ec : (1 - 2 * rh X * M (rh X)) * Fd M M1 (rh X) = (J (rh X)).c (rh X) ((J (rh X)).n (rh X))⁻¹ := by
      have e : (J (rh X)).n (rh X) = 1 - 2 * rh X * M (rh X) := rfl
      have e2 : (J (rh X)).c (rh X) ((J (rh X)).n (rh X))⁻¹
        = 2 * M1 (rh X) - 2 * M (rh X) * ((J (rh X)).n (rh X))⁻¹ * (-2 * M (rh X) - 2 * rh X * M1 (rh X)) := rfl
      rw [e2, Fd, e]
      rw [e] at n0
      field_simp; ring
    have hR : ∀ i j, ric (gM (TT M S) (FF M)) X i j
        = 2 * al * (fsq (gI (TT M S) M X) (fT ((J (rh X)).p (rh X)) ((J (rh X)).q) X) i j
          - 1 / 4 * gM (TT M S) (FF M) i j X * (J (rh X)).ft (rh X)
          + dsq (dT ((J (rh X)).A (rh X)) ((J (rh X)).B) X) i j) := by
      intro i j
      rw [ric_gM G, fsq_eq, dsq_eq]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp only [ricT, sT, gM, Fin.cases_zero, ea, ec]
        have eb : (1 - 2 * rh X * M (rh X)) * (J (rh X)).T1 (rh X) = (J (rh X)).b (rh X) := rfl
        have eT : TT M S (rh X) = (J (rh X)).T (rh X) := rfl
        rw [eb, eT]
        simp only [Jet.c0] at z0
        have em : (J (rh X)).M = M (rh X) := rfl
        rw [em] at z0
        linear_combination z0
      · simp [ricT, sT, gM]
      · simp [ricT, sT, gM]
      · simp only [ricT, sT, gM, Fin.cases_succ, ea, ec]
        have eFF : FF M (rh X) = 2 * M (rh X) * ((J (rh X)).n (rh X))⁻¹ := div_eq_mul_inv _ _
        rw [eFF]
        simp only [Jet.cA] at zA
        simp only [Jet.cB] at zB
        have em : (J (rh X)).M = M (rh X) := rfl
        have em1 : (J (rh X)).M1 = M1 (rh X) := rfl
        have ef : (1 - 2 * rh X * M (rh X)) * (J (rh X)).p (rh X) ^ 2
          + ((J (rh X)).p (rh X) + rh X * (J (rh X)).q) ^ 2 = (J (rh X)).fa (rh X) := rfl
        have eg : 2 * M (rh X) * (J (rh X)).p (rh X) ^ 2 - 2 * (J (rh X)).p (rh X) * (J (rh X)).q
          - rh X * (J (rh X)).q ^ 2 = (J (rh X)).fb (rh X) := rfl
        rw [em, em1] at zA zB
        rw [ef, eg]
        linear_combination dl i j * zA + X i.succ * X j.succ * zB
    have tF : tr4 (gI (TT M S) M X) (fsq (gI (TT M S) M X) (fT ((J (rh X)).p (rh X)) ((J (rh X)).q) X))
        = (J (rh X)).ft (rh X) := by
      have e : ∀ p q, fsq (gI (TT M S) M X) (fT p q X) = sT ((1 - 2 * rh X * M (rh X)) * p ^ 2 + (p + rh X * q) ^ 2)
          (2 * M (rh X) * p ^ 2 - 2 * p * q - rh X * q ^ 2) X := fun p q => by
        funext i j; exact fsq_eq p q X i j
      rw [e, tr_eq]; rfl
    have lin : ∀ (P Q D : Fin 4 → Fin 4 → ℝ) (c : ℝ), tr4 (gI (TT M S) M X) (fun i j => 2 * al * (P i j - 1 / 4 * Q i j * c
        + D i j)) = 2 * al * (tr4 (gI (TT M S) M X) P - 1 / 4 * tr4 (gI (TT M S) M X) Q * c + tr4 (gI (TT M S) M X) D) := by
      intro P Q D c
      simp only [tr4, Fin.sum_univ_four]; ring
    have sc : tr4 (gI (TT M S) M X) (ric (gM (TT M S) (FF M)) X)
        = 2 * al * tr4 (gI (TT M S) M X) (dsq (dT ((J (rh X)).A (rh X)) ((J (rh X)).B) X)) := by
      have e : ric (gM (TT M S) (FF M)) X = fun i j =>
          2 * al * (fsq (gI (TT M S) M X) (fT ((J (rh X)).p (rh X)) ((J (rh X)).q) X) i j
            - 1 / 4 * (fun i j => gM (TT M S) (FF M) i j X) i j * (J (rh X)).ft (rh X)
            + dsq (dT ((J (rh X)).A (rh X)) ((J (rh X)).B) X) i j) := by
        funext i j; exact hR i j
      rw [e]
      refine (lin _ (fun i j => gM (TT M S) (FF M) i j X) _ _).trans ?_
      rw [tF, tr_g _ _ _ X hT hF]; ring
    intro i j
    have e1 : ein (gM (TT M S) (FF M)) X i j = ric (gM (TT M S) (FF M)) X i j
        - 1 / 2 * gM (TT M S) (FF M) i j X * tr4 (ginv (gM (TT M S) (FF M)) X) (ric (gM (TT M S) (FF M)) X) := rfl
    rw [e1, eI, sc, hR, strT, eI, eF, eD, tF]; ring
  · -- Yang–Mills
    intro j a
    unfold ymL ymR
    simp only [k2, k1]
    refine Fin.cases ?_ (fun j => ?_) j
    · have z : ∀ Y (p q : ℝ) i c, fT p q Y i 0 c = 0 := by
        intro Y p q i c
        refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      have z' : ∀ (p q : ℝ) c, dT p q X 0 c = 0 := fun _ _ _ => rfl
      simp only [z, z', mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun i _ => (Gr.const 0 X).pd i
    · have hv : HasDerivWithinAt (fun t => (J t).v t)
          (S1 (rh X) * ((J (rh X)).q + 2 * M (rh X) * (J (rh X)).p (rh X))
            + S (rh X) * ((2 * U (rh X) * U1 (rh X) + 2 * U2 (rh X))
              + (2 * M1 (rh X) * (J (rh X)).p (rh X) + 2 * M (rh X) * (J (rh X)).p1 (rh X)))) (Ici 0) (rh X) := by
        have p := d_p (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dU r0
        exact ((dS.d0 _ r0).mul ((((dU.d0 _ r0).pow 2).add ((dU.d1 _ r0).const_mul 2)).add
          (((dM.d0 _ r0).const_mul 2).mul p))).congr_deriv (by
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; rfl)
      have t := ym_table (U := U) X (d_u (H := H) (H1 := H1) (H2 := H2) dU dM dS r0) hv j a
      refine t.trans ?_
      have t2 := cur_table (H (rh X)) (S (rh X) * (J (rh X)).A (rh X)) ((J (rh X)).bh (rh X)) X j a
      refine Eq.trans ?_ t2.symm
      simp only [Jet.cY] at zY
      have eU : (J (rh X)).U = U (rh X) := rfl
      have eH : (J (rh X)).H = H (rh X) := rfl
      have eS : (J (rh X)).S = S (rh X) := rfl
      rw [eU, eH, eS] at zY
      linear_combination (∑ k, eps3 j a k * X k.succ) * zY
  · -- Higgs
    intro a
    unfold hgL
    simp only [k1]
    have w := d_w (H := H) (H1 := H1) (H2 := H2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dU r0
    have g := d_g (U := U) (U1 := U1) (U2 := U2) (M := M) (M1 := M1) (M2 := M2) (S := S) (S1 := S1) (S2 := S2) dH r0
    have ha : HasDerivWithinAt (fun t => S t * (J t).A t) ((J (rh X)).ah1 (rh X)) (Ici 0) (rh X) :=
      ((dS.d0 _ r0).mul ((dH.d0 _ r0).mul w)).congr_deriv rfl
    have hb : HasDerivWithinAt (fun t => (J t).bh t) ((J (rh X)).bh1 (rh X)) (Ici 0) (rh X) := by
      have hB := ((dH.d0 _ r0).mul (dU.d0 _ r0)).add ((dH.d1 _ r0).const_mul 2)
      have h1 := (dS.d0 _ r0).mul (hB.sub (((dM.d0 _ r0).const_mul 2).mul g))
      have e : (fun t => (J t).bh t) = fun t => S t * (H t * U t + 2 * H1 t - 2 * M t * (J t).g t) := by
        funext t; simp only [Jet.bh, Jet.B, Jet.A, Jet.g, jt]; ring
      rw [e]
      refine h1.congr_deriv ?_
      simp only [Jet.bh1, Jet.B, Jet.A, Jet.g, Jet.g1, jt]; ring
    have t := hg_table (U := U) X ha hb a
    refine t.trans ?_
    simp only [Jet.cH] at zH
    have eU : (J (rh X)).U = U (rh X) := rfl
    have eS : (J (rh X)).S = S (rh X) := rfl
    rw [eU, eS] at zH
    linear_combination X a.succ * zH

include C R in
/-- 動径の方程式の、中心で滑らかな解は、直交座標のすべての点で 4 次元の方程式をみたす -/
theorem cart_of_radial (X : P4) : CartEYMH al (gM (TT M S) (FF M)) (hA U) (hP H) X := by
  obtain ⟨_, _, dU⟩ := D2.of C.sU
  obtain ⟨_, _, dH⟩ := D2.of C.sH
  obtain ⟨_, _, dM⟩ := D2.of C.sM
  obtain ⟨_, _, dS⟩ := D2.of C.sS
  exact cart_core C R dU dH dM dS X

/-! ### 3 次元の場との対応と滑らかさ -/

/-- (t, x) ↦ x -/
def sp (X : P4) : Fin 3 → ℝ := fun i => X i.succ

theorem hA_eq (U : ℝ → ℝ) (i a : Fin 3) (X : P4) : hA U i.succ a X = hgA U i a (sp X) := rfl
theorem hP_eq (H : ℝ → ℝ) (a : Fin 3) (X : P4) : hP H a X = hgPhi H a (sp X) := rfl
theorem gM_ij (M S : ℝ → ℝ) (i j : Fin 3) (X : P4) : gM (TT M S) (FF M) i.succ j.succ X = hgG M i j (sp X) := rfl
theorem gM_tt (M S : ℝ → ℝ) (X : P4) : gM (TT M S) (FF M) 0 0 X = -hgT M S (sp X) := rfl

include C in
/-- 計量・ゲージ場・Higgs 場の成分は ℝ⁴ 全体で C^∞ で、√−g > 0 -/
theorem cart_smooth : (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (gM (TT M S) (FF M) i j)) ∧ (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hA U i a))
    ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hP H a)) ∧ ∀ X, 0 < vol (gM (TT M S) (FF M)) X := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hedgehog_smooth C
  have s : ContDiff ℝ (⊤ : ℕ∞) sp := contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  refine ⟨fun i j => ?_, fun i a => ?_, fun a => (c2 a).comp s, fun X => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact (c4.comp s).neg
    · exact contDiff_const
    · exact contDiff_const
    · exact (c3 i j).comp s
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact contDiff_const
    · exact (c1 i a).comp s
  · rw [vol_S C.np C.S0]; exact C.S0 _ (rh_nonneg X)

end

/-- 小さい結合で、直交座標のすべての点(中心も含む)で 4 次元の方程式の全成分をみたす、滑らかな単極子がある -/
theorem exists_cartesian : ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 ≤ K ∧ ∀ ε, 0 < ε → ε < ε₀ →
    ∃ W W1 h h1 m σ U H M S : ℝ → ℝ, RadialEYMH (ε ^ 2) W W1 h h1 m σ ∧ Near (K * ε ^ 2) W h m
      ∧ (∀ r, 0 < r → 1 / 2 ≤ nn m r) ∧ (Tendsto W atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 1) ∧ Tendsto σ atTop (𝓝 1))
      ∧ SmoothCentre W h m σ U H M S
      ∧ (∀ X, CartEYMH (ε ^ 2) (gM (TT M S) (FF M)) (hA U) (hP H) X)
      ∧ ((∀ i j, ContDiff ℝ (⊤ : ℕ∞) (gM (TT M S) (FF M) i j)) ∧ (∀ i a, ContDiff ℝ (⊤ : ℕ∞) (hA U i a))
        ∧ (∀ a, ContDiff ℝ (⊤ : ℕ∞) (hP H a)) ∧ ∀ X, 0 < vol (gM (TT M S) (FF M)) X) := by
  obtain ⟨ε₀, K, h0, hK, X⟩ := exists_smooth_gravitating
  refine ⟨ε₀, K, h0, hK, fun ε he he1 => ?_⟩
  obtain ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, -, a3, a4, a5, a6⟩ := X ε he he1
  have l := a3.limits (by positivity)
  exact ⟨W, W1, h, h1, m, σ, U, H, M, S, a1, a3, a4, ⟨l.2.1, l.2.2, a5⟩, a6, fun X => cart_of_radial a6 a1 X, cart_smooth a6⟩

end CFT.MonopoleCartesian -- XI.7-B
