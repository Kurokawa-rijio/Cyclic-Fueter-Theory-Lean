/-
  II.5 の見出し：C2 枠における 2 段目の両立条件と、係数行列の階数 12（`ii5_headline`）。

  C2 枠：正規直交枠で、Ric = diag(λ₀, λ₁, λ₂) は Codazzi テンソル、λ は相異なり、tr Ric と σ₂ は一定。
  x = (λ₀, λ₁, λ₂, α, β, γ, η)、f = e₂(α, β, γ, η)、E k j = e_k f_j（12 個の未知数）。
  1. C2 枠の点（標数 0 の体 K への環準同型 φ : R → K）での値 (x, f, E) は、λ が相異なり、B = 0、e_k B = 0 と、21 本の式 A(x)E + b(x, f) = 0 をみたす。
  2. λ が相異なるとき、係数行列 A(x) は x だけで決まり、階数 12 ⇔ Δ(x) ≠ 0。
  3. 階数 12 の点は、λ が相異なる B = 0 の実の点の中で開かつ稠密（一般の点で階数 12）。
  4. 式が E について解ける ⇔ すべての左核の元 w で w·b(x, f) = 0（両立条件）。階数 12 なら E は高々一つ（解があることは含まない）。
  5. B = 0 で階数 12 の点では、左核は 9 次元で、e_k B = 0 の上で独立な両立条件は高々 2 本。
  6. 実数の λ が相異なるとき、B = 0 から S(λ) < 0（(α, β, γ, η) ≠ 0 のとき）。

  1 の「e_k B」「e_k(e_m B)」は、式 `Lw`・`Rw` のこと。これが枠の導分による微分に等しいことも 1 に含む（連鎖律）。
  証明では B = 0 を使わないが、仮定の C2 枠では B = 0 なので、型の上では両辺とも 0 になる。
  「捩れの式」が [e_k, e_m]v − Σ br_x e_x v の分子であることは `SecondStageJetTorsionC` の `T_0`〜`T_11`。
  5 の「独立」は、e_k B = 0 をみたす f の上の関数としての、K の上の一次独立の意味。

  断り：階数はどの点でも 12 というわけではない（Δ = 0 の点では落ちる。例は `xdrop`）。「一般の点」は実の点についての開かつ稠密の意味。
  5 の「高々 2 本」が実際に 2 本であること、両立条件をすべてみたす f があること、C2 枠が存在することは含まない。
  1・4・5 の「式」「両立条件」は、この 21 本についてのもの。2 段目の E を縛る条件がこの 21 本で尽くされることは、定理に含まない。
  複素数の C2 枠の例はある（`CFT.NonemptyII5`）。実の点をもつ C2 枠があるかどうかは、ここでは未解決。
  C2 枠の点の値がいつも階数 12 の点に入ることは示していない。
  そのため、系「実の点では Ricci の固有値の少なくとも一つは負」（`c2_not_nonneg`）は見出しに入れない。
-/
import CFT.Cartan.SecondStageConditions
import CFT.Cartan.SecondStageDensity
import CFT.Cartan.SecondStageJetFrame
import CFT.Cartan.TorsionRows0To2
import CFT.Cartan.TorsionRow3
import CFT.Cartan.TorsionRows4To5
import CFT.Cartan.TorsionRow6
import CFT.Cartan.TorsionRows7To8
import CFT.Cartan.TorsionRows9To11

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section Frame

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F : Frame R} {lam : Fin 3 → R} {K : Type*} [Field K] [CharZero K]

/-- 点（環準同型 φ）での x の値（定義） -/
noncomputable def xv (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Fin 7 → K := fun v => φ (co F lam v)
noncomputable def fv (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Fin 4 → K := fun j => φ (fF F lam j)
noncomputable def Ev (F : Frame R) (lam : Fin 3 → R) (φ : R →+* K) : Fin 3 → Fin 4 → K := fun k j => φ (F.e k (fF F lam j))

/-- 点のデータの像 -/
def mapPt (φ : R →+* K) (P : Pt R) : Pt K :=
  ⟨φ P.h, φ P.p, φ P.q, φ P.r, φ P.ip, φ P.iq, φ P.ir, φ P.l2, φ P.al, φ P.be, φ P.ga, φ P.et, φ P.f0, φ P.f1, φ P.f2, φ P.f3⟩

variable (H : C2 F lam)

theorem X_map (φ : R →+* K) (P : Pt R) (k : Fin 3) (v : Fin 7) : φ (X P k v) = X (mapPt φ P) k v := by
  fin_cases k <;> fin_cases v <;> simp only [X, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

theorem DX_map (φ : R →+* K) (P : Pt R) (d : Fin 7 → R) (e : Fin 4 → R) (k : Fin 3) (v : Fin 7) :
    φ (DX P d e k v) = DX (mapPt φ P) (fun i => φ (d i)) (fun j => φ (e j)) k v := by
  fin_cases k <;> fin_cases v <;> simp only [DX, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

theorem GB_map (φ : R →+* K) (P : Pt R) (v : Fin 7) : φ (GB P v) = GB (mapPt φ P) v := by
  fin_cases v <;> simp only [GB, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one]

theorem dGB_map (φ : R →+* K) (P : Pt R) (d : Fin 7 → R) (v : Fin 7) : φ (dGB P d v) = dGB (mapPt φ P) (fun i => φ (d i)) v := by
  fin_cases v <;> simp only [dGB, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one]

theorem Lw_map (φ : R →+* K) (P : Pt R) (k : Fin 3) : φ (Lw P k) = Lw (mapPt φ P) k := by
  unfold Lw
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_mul, GB_map, X_map]

theorem Rw_map (φ : R →+* K) (P : Pt R) (E : Fin 3 → Fin 4 → R) (k m : Fin 3) :
    φ (Rw P E k m) = Rw (mapPt φ P) (fun k j => φ (E k j)) k m := by
  unfold Rw
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_add, map_mul, map_mul, GB_map, X_map, dGB_map, DX_map]
  simp only [X_map]

omit [CharZero K] in
theorem nm_0 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n0 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n0 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n0, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_1 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n1 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n1 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n1, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_2 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n2 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n2 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n2, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_3 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n3 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n3 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n3, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_4 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n4 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n4 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n4, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_5 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n5 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n5 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n5, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_6 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n6 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n6 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n6, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_7 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n7 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n7 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n7, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_8 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n8 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n8 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n8, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_9 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n9 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n9 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n9, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_10 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n10 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n10 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n10, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

omit [CharZero K] in
theorem nm_11 [Algebra ℚ K] (φ : R →+* K) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 : R) : φ (n11 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22) = n11 (φ z0) (φ z1) (φ z2) (φ z3) (φ z4) (φ z5) (φ z6) (φ z7) (φ z8) (φ z9) (φ z10) (φ z11) (φ z12) (φ z13) (φ z14) (φ z15) (φ z16) (φ z17) (φ z18) (φ z19) (φ z20) (φ z21) (φ z22) := by
  simp only [n11, map_add, map_neg, map_mul, map_pow, map_ofNat, map_one]

include H

theorem dist_frame (φ : R →+* K) : Dist (xv F lam φ) := by
  have k : ∀ {a b : R}, IsUnit (a - b) → φ a - φ b ≠ 0 := fun u => by
    rw [← map_sub]
    exact (u.map φ).ne_zero
  exact ⟨k H.u01, k H.u02, k H.u12⟩

theorem pt_frame (φ : R →+* K) : mapPt φ (ptF F lam) = pt (xv F lam φ) (fv F lam φ) := by
  have i : ∀ {a b : R}, a * b = 1 → φ b = (φ a)⁻¹ := fun {a b} h => by
    have := congrArg φ h
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  have hh : φ half = 1 / 2 := by
    have := congrArg φ (H.hhf)
    rw [map_mul, map_ofNat, map_one] at this
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact this
  show (⟨φ half, φ (lam 0 - lam 1), φ (lam 0 - lam 2), φ (lam 1 - lam 2), φ (inv01 lam), φ (inv02 lam), φ (inv12 lam), _, _, _, _, _, _, _, _, _⟩ : Pt K) = _
  rw [hh, i H.h01, i H.h02, i H.h12, map_sub, map_sub, map_sub]
  rfl

theorem B_frame [Algebra ℚ K] (φ : R →+* K) : BjX (xv F lam φ) = 0 := Bj_point H φ

theorem L_frame (φ : R →+* K) (k : Fin 3) : Lw (pt (xv F lam φ) (fv F lam φ)) k = 0 := by
  rw [← pt_frame H, ← Lw_map, Lw_frame H, map_zero]

/-- 種類：定理。C2 枠の点での値は 21 本の式をみたす -/
theorem Sys_frame [Algebra ℚ K] (φ : R →+* K) (ρ : Row) : Sys (xv F lam φ) (fv F lam φ) (Ev F lam φ) ρ = 0 := by
  rcases ρ with i | ⟨k, m⟩
  · fin_cases i
    · exact ((nm_0 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row0)).trans (map_zero φ)
    · exact ((nm_1 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row1)).trans (map_zero φ)
    · exact ((nm_2 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row2)).trans (map_zero φ)
    · exact ((nm_3 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row3)).trans (map_zero φ)
    · exact ((nm_4 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row4)).trans (map_zero φ)
    · exact ((nm_5 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row5)).trans (map_zero φ)
    · exact ((nm_6 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row6)).trans (map_zero φ)
    · exact ((nm_7 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row7)).trans (map_zero φ)
    · exact ((nm_8 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row8)).trans (map_zero φ)
    · exact ((nm_9 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row9)).trans (map_zero φ)
    · exact ((nm_10 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row10)).trans (map_zero φ)
    · exact ((nm_11 φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans (congrArg φ H.row11)).trans (map_zero φ)
  · show Rw (pt _ _) _ k m = 0
    rw [← pt_frame H]
    exact ((Rw_map φ _ _ k m).symm.trans (congrArg φ (Rw_frame H k m))).trans (map_zero φ)

end Frame

/-! ### 例と、階数が落ちる点 -/

/-- B = 0 で階数 12 の有理点 -/
def xstar : Fin 7 → ℚ := ![0, -4, -2, -1 / 32, -1 / 32, -1 / 16, 3 / 32]

theorem xstar_spec : Dist xstar ∧ BjX xstar = 0 ∧ (Amat xstar).rank = 12 := by
  have d : Dist xstar := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℚ) - -4 ≠ 0
      norm_num
    · show (0 : ℚ) - -2 ≠ 0
      norm_num
    · show (-4 : ℚ) - -2 ≠ 0
      norm_num
  have v0 : xstar 0 = 0 := rfl
  have v1 : xstar 1 = -4 := rfl
  have v2 : xstar 2 = -2 := rfl
  have v3 : xstar 3 = -1 / 32 := rfl
  have v4 : xstar 4 = -1 / 32 := rfl
  have v5 : xstar 5 = -1 / 16 := rfl
  have v6 : xstar 6 = 3 / 32 := rfl
  refine ⟨d, ?_, (rank_iff d).mpr ?_⟩
  · unfold BjX
    rw [v0, v1, v2, v3, v4, v5, v6, Bj_quad]
    unfold schur
    norm_num
  unfold Dlt gA gB gC gD
  rw [v0, v1, v2, v3, v4, v5, v6]
  unfold Dl
  norm_num

/-- B = 0 で階数が 12 より小さい有理点 -/
def xdrop : Fin 7 → ℚ := ![-125 / 3, -128 / 3, -131 / 3, 1, 0, 1, 0]

theorem xdrop_spec : Dist xdrop ∧ BjX xdrop = 0 ∧ (Amat xdrop).rank ≠ 12 := by
  have d : Dist xdrop := by
    refine ⟨?_, ?_, ?_⟩
    · show (-125 / 3 : ℚ) - -128 / 3 ≠ 0
      norm_num
    · show (-125 / 3 : ℚ) - -131 / 3 ≠ 0
      norm_num
    · show (-128 / 3 : ℚ) - -131 / 3 ≠ 0
      norm_num
  have v0 : xdrop 0 = -125 / 3 := rfl
  have v1 : xdrop 1 = -128 / 3 := rfl
  have v2 : xdrop 2 = -131 / 3 := rfl
  have v3 : xdrop 3 = 1 := rfl
  have v4 : xdrop 4 = 0 := rfl
  have v5 : xdrop 5 = 1 := rfl
  have v6 : xdrop 6 = 0 := rfl
  refine ⟨d, ?_, fun h => (rank_iff d).mp h ?_⟩
  · unfold BjX
    rw [v0, v1, v2, v3, v4, v5, v6, Bj_quad]
    unfold schur
    norm_num
  · unfold Dlt gA gB gC gD
    rw [v0, v1, v2, v3, v4, v5, v6]
    unfold Dl
    norm_num

/-- 階数 12 なら解 E は高々一つ -/
theorem E_unique {K : Type*} [Field K] [CharZero K] {x : Fin 7 → K} (hx : Dist x) (h12 : (Amat x).rank = 12) (f : Fin 4 → K)
    {E E' : Fin 3 → Fin 4 → K} (h : ∀ ρ, Sys x f E ρ = 0) (h' : ∀ ρ, Sys x f E' ρ = 0) : E = E' := by
  have lin : ∀ ρ, AE x (E - E') ρ = AE x E ρ - AE x E' ρ := fun ρ => by
    rw [← Amat_mulVec, ← Amat_mulVec, ← Amat_mulVec]
    have := congrFun (Matrix.mulVec_sub (Amat x) (fun c => E c.1 c.2) (fun c => E' c.1 c.2)) ρ
    exact this
  refine sub_eq_zero.mp ((inj_iff hx).mpr ((rank_iff hx).mp h12) (E - E') fun ρ => ?_)
  have a := Sys_affine hx f E ρ
  have b := Sys_affine hx f E' ρ
  rw [h] at a
  rw [h'] at b
  rw [lin]
  linear_combination b - a

open scoped Matrix
universe u v

/-- 種類：定理（II.5 の見出し） -/
theorem ii5_headline :
    -- 1. e_k B = Lw、e_k(Lw m) = Rw（連鎖律）。C2 枠の点での値は、B = 0、e_k B = 0 と 21 本の式をみたす
    (∀ (R : Type u) [CommRing R] [Algebra ℚ R] (F : Frame R) (lam : Fin 3 → R), C2 F lam →
      (∀ k, F.e k (BB (ptF F lam)) = Lw (ptF F lam) k)
      ∧ (∀ k m, F.e k (Lw (ptF F lam) m) = Rw (ptF F lam) (fun k j => F.e k (fF F lam j)) k m)
      ∧ ∀ (K : Type v) [Field K] [CharZero K] [Algebra ℚ K] (φ : R →+* K),
        Dist (xv F lam φ) ∧ BjX (xv F lam φ) = 0 ∧ (∀ k, Lw (pt (xv F lam φ) (fv F lam φ)) k = 0)
        ∧ ∀ ρ, Sys (xv F lam φ) (fv F lam φ) (Ev F lam φ) ρ = 0)
    -- 2. λ が相異なるとき、係数行列は x だけで決まり、階数 12 ⇔ Δ ≠ 0
    ∧ (∀ (K : Type v) [Field K] [CharZero K] [Algebra ℚ K] (x : Fin 7 → K), Dist x →
        (∀ f E ρ, Sys x f E ρ = (Amat x *ᵥ fun c => E c.1 c.2) ρ + Sys x f 0 ρ) ∧ ((Amat x).rank = 12 ↔ Dlt x ≠ 0))
    -- 3. 実の点では、階数 12 の点は B = 0 の中で開かつ稠密。階数が落ちる有理点もある
    ∧ (IsOpen {y : Fin 7 → ℝ | Dist y ∧ (Amat y).rank = 12}
      ∧ (∀ x : Fin 7 → ℝ, Dist x → BjX x = 0 → x ∈ closure {y | Dist y ∧ BjX y = 0 ∧ (Amat y).rank = 12})
      ∧ ∃ x : Fin 7 → ℚ, Dist x ∧ BjX x = 0 ∧ (Amat x).rank ≠ 12)
    -- 4. 解ける ⇔ 両立条件。階数 12 なら解は高々一つ
    ∧ (∀ (K : Type v) [Field K] [CharZero K] [Algebra ℚ K] (x : Fin 7 → K), Dist x → ∀ f : Fin 4 → K,
        ((∃ E, ∀ ρ, Sys x f E ρ = 0) ↔ ∀ w ∈ LK x, dt w (Sys x f 0) = 0)
        ∧ ((Amat x).rank = 12 → ∀ E E', (∀ ρ, Sys x f E ρ = 0) → (∀ ρ, Sys x f E' ρ = 0) → E = E'))
    -- 5. 左核は 9 次元、独立な両立条件は高々 2 本
    ∧ (∀ (K : Type v) [Field K] [CharZero K] [Algebra ℚ K] (x : Fin 7 → K), Dist x → BjX x = 0 → (Amat x).rank = 12 →
        Module.finrank K (LK x) = 9 ∧ LinearIndependent K (Wv x) ∧ (∀ s, Wv x s ∈ LK x)
        ∧ (∀ s f, (∀ k, Lw (pt x f) k = 0) → dt (Wv x s) (Sys x f 0) = 0)
        ∧ Module.finrank K (LinearMap.range (cond x)) ≤ 2)
    -- 6. S(λ) の符号
    ∧ (∀ l0 l1 l2 al be ga et : ℝ, l0 ≠ l1 → l0 ≠ l2 → l1 ≠ l2 → Bj l0 l1 l2 al be ga et = 0 →
          (al ≠ 0 ∨ be ≠ 0 ∨ ga ≠ 0 ∨ et ≠ 0) → schur l0 l1 l2 < 0) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro R _ _ F lam H
    exact ⟨e_BB_Lw H, e_Lw H, fun K _ _ _ φ => ⟨dist_frame H φ, B_frame H φ, L_frame H φ, Sys_frame H φ⟩⟩
  · intro K _ _ _ x hx
    exact ⟨fun f E ρ => by rw [Amat_mulVec]; exact Sys_affine hx f E ρ, rank_iff hx⟩
  · have e : {y : Fin 7 → ℝ | Dist y ∧ (Amat y).rank = 12} = {y | y 0 - y 1 ≠ 0} ∩ ({y | y 0 - y 2 ≠ 0} ∩ {y | y 1 - y 2 ≠ 0}) ∩ {y | Dlt y ≠ 0} := by
      ext y
      constructor
      · rintro ⟨d, h⟩
        exact ⟨⟨d.1, d.2.1, d.2.2⟩, (rank_iff d).mp h⟩
      · rintro ⟨⟨a, b, c⟩, h⟩
        exact ⟨⟨a, b, c⟩, (rank_iff ⟨a, b, c⟩).mpr h⟩
    rw [e]
    have o : ∀ i j : Fin 7, IsOpen {y : Fin 7 → ℝ | y i - y j ≠ 0} := fun i j =>
      isOpen_ne.preimage ((continuous_apply i).sub (continuous_apply j))
    exact ((o 0 1).inter ((o 0 2).inter (o 1 2))).inter gen_open
  · intro x hx hB
    have sub : Gen12 ⊆ {y : Fin 7 → ℝ | Dist y ∧ BjX y = 0 ∧ (Amat y).rank = 12} := by
      rintro y ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (rank_iff h1).mpr h3⟩
    exact closure_mono sub (gen_dense hx hB)
  · exact ⟨xdrop, xdrop_spec⟩
  · intro K _ _ _ x hx f
    exact ⟨solvable_iff hx f, fun h E E' a b => E_unique hx h f a b⟩
  · intro K _ _ _ x hx hB h
    have hD := (rank_iff hx).mp h
    exact ⟨leftker_finrank hx hD, Wv_li hx, Wv_mem hx, fun s f hL => Wv_auto hx hB hL 0 s, cond_rank hx hB hD⟩
  · intro l0 l1 l2 al be ga et h1 h2 h3 hB nz
    exact schur_neg h1 h2 h3 hB nz

end CFT.Cartan.Jet
