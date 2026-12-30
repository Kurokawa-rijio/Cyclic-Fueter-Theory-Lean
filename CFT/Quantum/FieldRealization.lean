/-
  XV.13 の部品（B）：左右の振動子から正準交換関係をみたす場の係数を作り、左右両方の拘束を得る具体例。

  互いに交換する左右の組 (j, k, w)、(j′, k′, w′) から場の係数 P_i(n), d_i(n) を作ると、正準交換関係 `Can` をみたし（`can_real`）、
  そこから σ = 1 と σ = −1 で作ったモードは、もとの左右の組に戻る（`back_left`、`back_right`）。
  `TwoSided` の具体例に使うと、`field_central` の仮定（真空の選び方）は、一つの空間の上で σ = ±1 の両方についてみたされ、
  しかも左右の拘束は交換する（`both_sides`）。
  この例では d_i(0) = 0 で（定理の文には含めていない）、P_i(0) は一つの整数に連動する。U は含まない。
-/
import CFT.Quantum.ConstraintAssembly
import CFT.Quantum.TwoSided

set_option maxHeartbeats 1000000

namespace CFT.FieldR -- 再++

open CFT.Vir CFT.GravC CFT.CanM CFT.ConA CFT.VertW CFT.TwoS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 場 i（X, ρ, φ）の相手のモード（定義） -/
def st : Fin 3 → Fin 3 := ![1, 0, 2]

/-- 係数（定義） -/
noncomputable def pc (lam mu nu : ℂ) : Fin 3 → ℂ := ![-(Real.pi * mu), Real.pi * lam, 2 * Real.pi * h2 * nu]
noncomputable def qc (lam mu nu : ℂ) : Fin 3 → ℂ := ![lam / 2, -(mu / 2), -(h2 * nu)]

/-- 場の係数（定義）。X = ![k, j, w] が左、Y が右 -/
noncomputable def Pr (lam mu nu : ℂ) (X Y : Fin 3 → ℤ → Module.End ℂ V) (i : Fin 3) (m : ℤ) : Module.End ℂ V :=
  pc lam mu nu i • (X i (-m) + Y i m)
noncomputable def dr (lam mu nu : ℂ) (X Y : Fin 3 → ℤ → Module.End ℂ V) (i : Fin 3) (m : ℤ) : Module.End ℂ V :=
  qc lam mu nu i • (Y (st i) m - X (st i) (-m))

/-- 三つのモードの交換関係をまとめた形（定義） -/
def Tri (X : Fin 3 → ℤ → Module.End ℂ V) : Prop :=
  ∀ a b m n, X a m * X b n = X b n * X a m + (if a = st b ∧ m + n = 0 then (m : ℂ) else 0) • (1 : Module.End ℂ V)

theorem tri_of {j k w : ℤ → Module.End ℂ V} (h : Grav j k w) : Tri ![k, j, w] := by
  intro a b m n
  fin_cases a <;> fin_cases b <;> simp [st]
  · exact h.kk m n
  · simpa using h.kj m n
  · exact h.kw m n
  · simpa using h.jk m n
  · exact h.jj m n
  · exact h.jw m n
  · exact (h.kw n m).symm
  · exact (h.jw n m).symm
  · simpa using h.ww.comm m n

theorem st_st (a b : Fin 3) : st a = st b ↔ a = b := by revert a b; decide
theorem st_inv (a : Fin 3) : st (st a) = a := by revert a; decide
theorem st_sw (a b : Fin 3) : a = st b ↔ b = st a := by revert a b; decide

theorem dl (a b : Fin 3) (m n : ℤ) : (if a = st b ∧ -m + -n = 0 then ((-m : ℤ) : ℂ) else 0)
    = -(if a = st b ∧ m + n = 0 then (m : ℂ) else 0) := by
  by_cases h : a = st b ∧ m + n = 0
  · rw [if_pos h, if_pos ⟨h.1, by omega⟩]; push_cast; rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by omega⟩), neg_zero]

/-- 和どうし、差どうしは交換し、差と和は 2m δ になる -/
theorem plus_plus {X Y : Fin 3 → ℤ → Module.End ℂ V} (hX : Tri X) (hY : Tri Y) (c : ∀ a b m n, X a m * Y b n = Y b n * X a m)
    (s t : ℂ) (a b : Fin 3) (m n : ℤ) : (Y a m + s • X a (-m)) * (Y b n + t • X b (-n))
      = (Y b n + t • X b (-n)) * (Y a m + s • X a (-m)) + ((1 - s * t) * (if a = st b ∧ m + n = 0 then (m : ℂ) else 0)) • 1 := by
  have e1 := hY a b m n
  have e2 := hX a b (-m) (-n)
  rw [dl] at e2
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e1, e2, c a b, ← c b a]
  module

theorem can_real {lam mu nu hb : ℂ} (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi))
    {X Y : Fin 3 → ℤ → Module.End ℂ V} (hX : Tri X) (hY : Tri Y) (c : ∀ a b m n, X a m * Y b n = Y b n * X a m) :
    Can hb (Pr lam mu nu X Y) (dr lam mu nu X Y) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have eP : ∀ i m, Pr lam mu nu X Y i m = pc lam mu nu i • (Y i m + (1 : ℂ) • X i (-m)) := fun i m => by
    unfold Pr; rw [one_smul, add_comm]
  have ed : ∀ i m, dr lam mu nu X Y i m = qc lam mu nu i • (Y (st i) m + (-1 : ℂ) • X (st i) (-m)) := fun i m => by
    unfold dr; rw [neg_one_smul, sub_eq_add_neg]
  have hq : ∀ i, qc lam mu nu i * pc lam mu nu i * 2 = -hb := fun i => by
    have h1 : Real.pi * (lam * mu) = hb := by rw [hl]; field_simp
    have h2' : 2 * Real.pi * (nu * nu) = hb := by rw [hn]; field_simp
    fin_cases i
    · show lam / 2 * -(Real.pi * mu) * 2 = -hb
      linear_combination -h1
    · show -(mu / 2) * (Real.pi * lam) * 2 = -hb
      linear_combination -h1
    · show -(h2 * nu) * (2 * Real.pi * h2 * nu) * 2 = -hb
      linear_combination -h2' - (4 * Real.pi * nu * nu) * h2_sq
  refine ⟨fun i j m n => ?_, fun i j m n => ?_, fun i j m n => ?_⟩
  · rw [eP, eP]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [plus_plus hX hY c 1 1]
    module
  · rw [ed, ed]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [plus_plus hX hY c (-1) (-1)]
    module
  · rw [ed, eP]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [plus_plus hX hY c (-1) 1]
    have e : (if st i = st j ∧ m + n = 0 then (m : ℂ) else 0) = if i = j ∧ m + n = 0 then (m : ℂ) else 0 :=
      if_congr (by rw [st_st]) rfl rfl
    rw [e]
    by_cases h : i = j ∧ m + n = 0
    · obtain ⟨rfl, h0⟩ := h
      rw [if_pos ⟨rfl, h0⟩, if_pos ⟨rfl, h0⟩]
      have := hq i
      have h3 : -(hb * (m : ℂ)) = qc lam mu nu i * pc lam mu nu i * 2 * m := by rw [this]; ring
      rw [h3]
      module
    · rw [if_neg h, if_neg h]
      module

theorem back {lam mu nu : ℂ} (h1 : lam ≠ 0) (h2n : mu ≠ 0) (h3 : nu ≠ 0) (X Y : Fin 3 → ℤ → Module.End ℂ V) :
    (jj (Pr lam mu nu X Y) (dr lam mu nu X Y) lam 1 = X 1 ∧ kk (Pr lam mu nu X Y) (dr lam mu nu X Y) mu 1 = X 0 ∧
      ww (Pr lam mu nu X Y) (dr lam mu nu X Y) nu 1 = X 2) ∧
    (jj (Pr lam mu nu X Y) (dr lam mu nu X Y) lam (-1) = Y 1 ∧ kk (Pr lam mu nu X Y) (dr lam mu nu X Y) mu (-1) = Y 0 ∧
      ww (Pr lam mu nu X Y) (dr lam mu nu X Y) nu (-1) = Y 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh := h2_sq
  have p1 : (1 / (2 * Real.pi) : ℂ) * (Real.pi * lam) = lam / 2 := by field_simp; ring
  have p0 : (1 / (2 * Real.pi) : ℂ) * -(Real.pi * mu) = -(mu / 2) := by field_simp; ring
  have p2 : (1 / (2 * Real.pi) : ℂ) * (2 * Real.pi * h2 * nu) = h2 * nu := by field_simp; ring
  have c1 : lam⁻¹ * (lam / 2) = 1 / 2 := by field_simp
  have c0 : (-mu⁻¹) * -(mu / 2) = 1 / 2 := by field_simp
  have c2 : nu⁻¹ * h2 * (h2 * nu) = 1 / 2 := by
    rw [show nu⁻¹ * h2 * (h2 * nu) = (nu * nu⁻¹) * (h2 * h2) by ring, mul_inv_cancel₀ h3, hh, one_mul]
  have P0 : ∀ m, Pr lam mu nu X Y 0 m = (-(Real.pi * mu) : ℂ) • (X 0 (-m) + Y 0 m) := fun _ => rfl
  have P1 : ∀ m, Pr lam mu nu X Y 1 m = (Real.pi * lam : ℂ) • (X 1 (-m) + Y 1 m) := fun _ => rfl
  have P2 : ∀ m, Pr lam mu nu X Y 2 m = (2 * Real.pi * h2 * nu : ℂ) • (X 2 (-m) + Y 2 m) := fun _ => rfl
  have d0 : ∀ m, dr lam mu nu X Y 0 m = (lam / 2 : ℂ) • (Y 1 m - X 1 (-m)) := fun _ => rfl
  have d1 : ∀ m, dr lam mu nu X Y 1 m = (-(mu / 2) : ℂ) • (Y 0 m - X 0 (-m)) := fun _ => rfl
  have d2 : ∀ m, dr lam mu nu X Y 2 m = (-(h2 * nu) : ℂ) • (Y 2 m - X 2 (-m)) := fun _ => rfl
  refine ⟨⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩, ⟨funext fun n => ?_, funext fun n => ?_, funext fun n => ?_⟩⟩
  · unfold jj lc
    rw [P1, d0, smul_smul, p1, show -(1 * n) = -n by ring, neg_neg]
    have : lam⁻¹ • ((lam / 2) • (X 1 n + Y 1 (-n)) + (-((1 : ℤ) : ℂ)) • (lam / 2) • (Y 1 (-n) - X 1 n))
        = (lam⁻¹ * (lam / 2) * 2) • X 1 n := by push_cast; module
    rw [this, c1]; module
  · unfold kk lc
    rw [P0, d1, smul_smul, p0, show -(1 * n) = -n by ring, neg_neg]
    have : (-mu⁻¹) • ((-(mu / 2)) • (X 0 n + Y 0 (-n)) + (-((1 : ℤ) : ℂ)) • (-(mu / 2)) • (Y 0 (-n) - X 0 n))
        = ((-mu⁻¹) * -(mu / 2) * 2) • X 0 n := by push_cast; module
    rw [this, c0]; module
  · unfold ww lc
    rw [P2, d2, smul_smul, p2, show -(1 * n) = -n by ring, neg_neg]
    have : (nu⁻¹ * h2) • ((h2 * nu) • (X 2 n + Y 2 (-n)) + (((1 : ℤ) : ℂ)) • (-(h2 * nu)) • (Y 2 (-n) - X 2 n))
        = (nu⁻¹ * h2 * (h2 * nu) * 2) • X 2 n := by push_cast; module
    rw [this, c2]; module
  · unfold jj lc
    rw [P1, d0, smul_smul, p1, show -(-1 * n) = n by ring]
    have : lam⁻¹ • ((lam / 2) • (X 1 (-n) + Y 1 n) + (-((-1 : ℤ) : ℂ)) • (lam / 2) • (Y 1 n - X 1 (-n)))
        = (lam⁻¹ * (lam / 2) * 2) • Y 1 n := by push_cast; module
    rw [this, c1]; module
  · unfold kk lc
    rw [P0, d1, smul_smul, p0, show -(-1 * n) = n by ring]
    have : (-mu⁻¹) • ((-(mu / 2)) • (X 0 (-n) + Y 0 n) + (-((-1 : ℤ) : ℂ)) • (-(mu / 2)) • (Y 0 n - X 0 (-n)))
        = ((-mu⁻¹) * -(mu / 2) * 2) • Y 0 n := by push_cast; module
    rw [this, c0]; module
  · unfold ww lc
    rw [P2, d2, smul_smul, p2, show -(-1 * n) = n by ring]
    have : (nu⁻¹ * h2) • ((h2 * nu) • (X 2 (-n) + Y 2 n) + (((-1 : ℤ) : ℂ)) • (-(h2 * nu)) • (Y 2 n - X 2 (-n)))
        = (nu⁻¹ * h2 * (h2 * nu) * 2) • Y 2 n := by push_cast; module
    rw [this, c2]; module

/-- XV.13 の部品：一つの空間の上に、正準交換関係をみたす場の係数があって、左右両方の向きのモードが `Grav` をみたし、
    互いに交換する -/
theorem both_sides {lam mu nu hb : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi)) :
    ∃ P d : Fin 3 → ℤ → Module.End ℂ S2, Can hb P d ∧
      ∃ (gL : Grav (jj P d lam 1) (kk P d mu 1) (ww P d nu 1)) (gR : Grav (jj P d lam (-1)) (kk P d mu (-1)) (ww P d nu (-1))),
        ∀ p q s p' q' s' : ℂ, ∀ m n, T gL p q s m * T gR p' q' s' n = T gR p' q' s' n * T gL p q s m := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlm : lam * mu ≠ 0 := by rw [hl]; exact div_ne_zero hh hpi
  have hnn : nu * nu ≠ 0 := by rw [hn]; exact div_ne_zero hh (mul_ne_zero two_ne_zero hpi)
  have cc : ∀ a b m n, (![JL 1 0 1, JL 0 1 1, JL 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) a m
      * (![JRt 1 0 1, JRt 0 1 1, JRt 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) b n
      = (![JRt 1 0 1, JRt 0 1 1, JRt 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) b n
        * (![JL 1 0 1, JL 0 1 1, JL 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) a m := by
    intro a b m n
    fin_cases a <;> fin_cases b <;> exact JL_JR _ _ _ _ _ _ _ _
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := back (left_ne_zero_of_mul hlm) (right_ne_zero_of_mul hlm) (left_ne_zero_of_mul hnn)
    (![JL 1 0 1, JL 0 1 1, JL 2 2 1] : Fin 3 → ℤ → Module.End ℂ S2) ![JRt 1 0 1, JRt 0 1 1, JRt 2 2 1]
  refine ⟨_, _, can_real hl hn (tri_of (gravL 1 1 1)) (tri_of (gravR 1 1 1)) cc, ?_⟩
  rw [a1, a2, a3, b1, b2, b3]
  refine ⟨gravL 1 1 1, gravR 1 1 1, fun p q s p' q' s' m n => ?_⟩
  refine left_right (gravL 1 1 1) (gravR 1 1 1) ?_ p q s p' q' s' m n
  intro x hx y hy m n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact JL_JR _ _ _ _ _ _ _ _

end CFT.FieldR
