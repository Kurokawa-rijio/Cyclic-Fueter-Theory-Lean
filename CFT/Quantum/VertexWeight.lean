/-
  XV.13 の部品（B）：相互作用 U の「重みの式」を、無限個のモードの代数から導く。

  U_s（s ∈ ℤ）は、振動子と [j_n, U_s] = A U_{s+n}、[k_n, U_s] = B U_{s+n}、[w_n, U_s] = D U_{s+n} の関係にあり、
  どの v でも十分大きい s で U_s v = 0 とする（`GVert`）。このとき、拘束のモード T_n（`GravC.T`）について
    [T_m, U_{t+n}] − [T_n, U_{t+m}] = (m − n)·h·U_{t+m+n}、  h = AB + pA + qB + D²/2 （`closure_eq`）。
  したがって、片方の向きの拘束 T_n に gU を足したものどうしが、t ごとに g の 1 次まで同じ代数で閉じるのは、
  U ≠ 0 なら、ちょうど h = 1 のとき（`closure_iff`）。
  左右の拘束の間の 1 次の条件は、U が x の平行移動で正しく変わること（[T_0 − T'_0, U_{s,t}] = (t − s)U_{s,t}）を加えると
  (m − n)(h − 1)U となり、同じ h = 1 で 0 になる（`cross_eq`）。
  指数関数の一つの成分 U = e^{aρ + kX + κφ} の A, B, D を入れると、h = 1 は
    (∂_ρ + α∂_X)U + (ħ/4π)(2∂_ρ∂_X − ∂_φ²)U = 2U
  と同じである（`weight_from_modes`）。

  範囲と約束：
  - A, B, D, p, q, λμ, ν² の値は、ここでは仮定として置く。Fourier 係数の交換関係からの導出は `CanonicalModes`、
    `cross_eq` の仮定をみたす具体例は `TwoSided` にある。
  - t は反対の向きの番号で、全体の U は t についての無限和になる。ここで示すのは t ごとの等式である。
  - 指数関数の重ね合わせ（実際の U）については示していない。
  - g の 1 次だけ。2 次以上（U どうしの交換関係）は扱わない。
-/
import CFT.Quantum.GravityCentral
import CFT.Quantum.EntropyPole

set_option maxHeartbeats 1000000

namespace CFT.VertW -- 再

open Function CFT.Vir CFT.GravC

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 振動子 a について電荷 β をもつモードの族（定義） -/
structure Vert (a U : ℤ → Module.End ℂ V) (β : ℂ) : Prop where
  comm : ∀ n s, a n * U s = U s * a n + β • U (s + n)
  fin : ∀ v, ∃ N : ℤ, ∀ s, N ≤ s → U s v = 0

/-- 負の番号を左、0 以上の番号を右に置いた積（定義） -/
def O (a U : ℤ → Module.End ℂ V) (r l : ℤ) : Module.End ℂ V := if l < 0 then a l * U (r - l) else U (r - l) * a l

/-- 並べかえで出る数（定義） -/
def cr (i l : ℤ) : ℂ := if 0 ≤ i ∧ 0 ≤ l then 1 else if i < 0 ∧ l < 0 then -1 else 0

theorem cr_symm (i l : ℤ) : cr i l = cr l i := by
  unfold cr
  split_ifs <;> first | rfl | (exfalso; omega)

variable {a U : ℤ → Module.End ℂ V} {β : ℂ}

theorem left_O (hU : Vert a U β) {i t r : ℤ} (hr : r = t + i) :
    a i * U t = O a U r i + (if 0 ≤ i then β else 0) • U r := by
  subst hr
  unfold O
  rw [show t + i - i = t by ring]
  by_cases h : i < 0
  · rw [if_pos h, if_neg (not_le.mpr h), zero_smul, add_zero]
  · rw [if_neg h, if_pos (not_lt.mp h), hU.comm]

theorem right_O (hU : Vert a U β) {l t r : ℤ} (hr : r = t + l) :
    U t * a l = O a U r l - (if l < 0 then β else 0) • U r := by
  subst hr
  unfold O
  rw [show t + l - l = t by ring]
  by_cases h : l < 0
  · rw [if_pos h, if_pos h, hU.comm, add_sub_cancel_right]
  · rw [if_neg h, if_neg h, zero_smul, sub_zero]

theorem No_U_le (hU : Vert a U β) {i l : ℤ} (hil : i ≤ l) {s r : ℤ} (hr : r = s + i + l) :
    No a i l * U s = U s * No a i l + (β • (O a U r i + O a U r l) + (β ^ 2 * cr i l) • U r) := by
  have e : No a i l = a i * a l := by unfold No; rw [if_pos hil]
  have e1 : a i * a l * U s = U s * (a i * a l) + β • (a i * U (s + l)) + β • (U (s + i) * a l) := by
    rw [mul_assoc, hU.comm l s, mul_add, ← mul_assoc, hU.comm i s, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  have hc : β * (if 0 ≤ i then β else 0) - β * (if l < 0 then β else 0) = β ^ 2 * cr i l := by
    unfold cr
    split_ifs <;> first | (exfalso; omega) | ring
  rw [e, e1, left_O hU (show r = s + l + i by omega), right_O hU (show r = s + i + l by omega), ← hc]
  module

theorem No_U (hU : Vert a U β) (i l : ℤ) {s r : ℤ} (hr : r = s + i + l) :
    No a i l * U s = U s * No a i l + (β • (O a U r i + O a U r l) + (β ^ 2 * cr i l) • U r) := by
  rcases le_total i l with h | h
  · exact No_U_le hU h hr
  · rw [No_symm a i l, No_U_le hU h (show r = s + l + i by omega), cr_symm l i, add_comm (O a U r l)]

theorem O_supp (h : Osc a) (hU : Vert a U β) (r : ℤ) (v : V) : (support fun l => O a U r l v).Finite := by
  obtain ⟨N, hN⟩ := h.fin v
  obtain ⟨M, hM⟩ := hU.fin v
  refine (Set.finite_Ioo (r - M) (max N 0)).subset fun l hl => ?_
  by_contra hc
  apply hl
  have hc' : ¬(r - M < l ∧ l < max N 0) := hc
  show O a U r l v = 0
  unfold O
  by_cases h0 : l < 0
  · rw [if_pos h0, LinearMap.mul_apply, hM (r - l) (by omega), map_zero]
  · by_cases h1 : N ≤ l
    · rw [if_neg h0, LinearMap.mul_apply, hN l h1, map_zero]
    · rw [if_neg h0]
      have e := LinearMap.congr_fun (hU.comm l (r - l)) v
      have e0 : U (r - l) v = 0 := hM _ (by omega)
      have e1 : U (r - l + l) v = 0 := hM _ (by omega)
      simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e ⊢
      rw [e0, e1, map_zero, smul_zero, add_zero] at e
      exact e.symm

theorem cr_supp (n : ℤ) : (support fun l => cr (n - l) l).Finite := by
  refine (Set.finite_Icc (min 0 n) (max 0 n)).subset fun l hl => ?_
  by_contra hc
  apply hl
  have hc' : ¬(min 0 n ≤ l ∧ l ≤ max 0 n) := hc
  show cr (n - l) l = 0
  unfold cr
  split_ifs <;> first | (exfalso; omega) | rfl

theorem cr_sum (n : ℤ) : ∑ᶠ l, cr (n - l) l = n + 1 := by
  by_cases hn : 0 ≤ n
  · have hs : (support fun l => cr (n - l) l) ⊆ (Finset.Icc 0 n : Finset ℤ) := fun l hl => by
      by_contra hc
      apply hl
      have hc' : ¬(0 ≤ l ∧ l ≤ n) := fun h => hc (Finset.mem_coe.mpr (Finset.mem_Icc.mpr h))
      show cr (n - l) l = 0
      unfold cr
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun l hl => by
      have := Finset.mem_Icc.mp hl
      unfold cr
      rw [if_pos (by omega)])]
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have : ((n + 1 - 0).toNat : ℤ) = n + 1 := by omega
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  · have hs : (support fun l => cr (n - l) l) ⊆ (Finset.Icc (n + 1) (-1) : Finset ℤ) := fun l hl => by
      by_contra hc
      apply hl
      have hc' : ¬(n + 1 ≤ l ∧ l ≤ -1) := fun h => hc (Finset.mem_coe.mpr (Finset.mem_Icc.mpr h))
      show cr (n - l) l = 0
      unfold cr
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_congr rfl (g := fun _ => (-1 : ℂ)) (fun l hl => by
      have := Finset.mem_Icc.mp hl
      unfold cr
      rw [if_neg (by omega), if_pos (by omega)])]
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have : ((-1 + 1 - (n + 1)).toNat : ℤ) = -(n + 1) := by omega
    have h2 : (((-1 + 1 - (n + 1)).toNat : ℕ) : ℂ) = -((n : ℂ) + 1) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
    rw [h2]; ring

/-- [L_n, U_s]：番号の和 s + n だけによる部分と、n に比例する部分 -/
theorem L_U (h : Osc a) (hU : Vert a U β) (n s : ℤ) (v : V) :
    L h n (U s v) = U s (L h n v) + β • ∑ᶠ l, O a U (s + n) l v + (((n : ℂ) + 1) * β ^ 2 / 2) • U (s + n) v := by
  have pt : ∀ l, No a (n - l) l (U s v) = U s (No a (n - l) l v)
      + ((β • O a U (s + n) (n - l) v + β • O a U (s + n) l v) + cr (n - l) l • (β ^ 2 • U (s + n) v)) := fun l => by
    have := LinearMap.congr_fun (No_U hU (n - l) l (show s + n = s + (n - l) + l by ring)) v
    simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at this
    rw [this]
    module
  have f0 := O_supp h hU (s + n) v
  have f1 : (support fun l => U s (No a (n - l) l v)).Finite := (No_supp h n v).subset fun l hl hz => hl (by
    have : No a (n - l) l v = 0 := hz
    show U s (No a (n - l) l v) = 0
    rw [this, map_zero])
  have f2 : (support fun l => β • O a U (s + n) l v).Finite := f0.subset fun l hl hz => hl (by
    have : O a U (s + n) l v = 0 := hz
    show β • O a U (s + n) l v = 0
    rw [this, smul_zero])
  have f3 : (support fun l => β • O a U (s + n) (n - l) v).Finite := by
    refine (f2.preimage (f := fun l => n - l) (fun x _ y _ hxy => by
      have : n - x = n - y := hxy
      omega)).subset fun l hl => hl
  have f4 : (support fun l => cr (n - l) l • (β ^ 2 • U (s + n) v)).Finite := (cr_supp n).subset fun l hl hz => hl (by
    have : cr (n - l) l = 0 := hz
    show cr (n - l) l • (β ^ 2 • U (s + n) v) = 0
    rw [this, zero_smul])
  have t3 : ∑ᶠ l, β • O a U (s + n) (n - l) v = ∑ᶠ l, β • O a U (s + n) l v :=
    finsum_comp_equiv (Equiv.subLeft n) (f := fun l => β • O a U (s + n) l v)
  have f32 := (f3.union f2).subset (support_add _ _)
  rw [L_apply, finsum_congr pt, finsum_add_distrib f1 ((f32.union f4).subset (support_add _ _)),
    finsum_add_distrib f32 f4, finsum_add_distrib f3 f2, t3, ← smul_finsum' β f0, ← finsum_smul' (cr_supp n), cr_sum,
    L_apply, map_smul, lin_finsum (U s) (No_supp h n v)]
  module

/-! ### 重力の拘束 -/

/-- 重力の組 j, k, w について電荷 A, B, D をもつ族（定義） -/
structure GVert (j k w U : ℤ → Module.End ℂ V) (A B D : ℂ) : Prop where
  cj : ∀ n s, j n * U s = U s * j n + A • U (s + n)
  ck : ∀ n s, k n * U s = U s * k n + B • U (s + n)
  cw : ∀ n s, w n * U s = U s * w n + D • U (s + n)
  fin : ∀ v, ∃ N : ℤ, ∀ s, N ≤ s → U s v = 0

variable {j k w : ℤ → Module.End ℂ V} {A B D : ℂ}

theorem vert_bp (hU : GVert j k w U A B D) : Vert (bp j k) U (h2 * (A + B)) := by
  refine ⟨fun n s => ?_, hU.fin⟩
  unfold bp
  rw [smul_mul_assoc, add_mul, hU.cj, hU.ck, mul_smul_comm, mul_add]
  module

theorem vert_bm (hU : GVert j k w U A B D) : Vert (bm j k) U (Complex.I * h2 * (A - B)) := by
  refine ⟨fun n s => ?_, hU.fin⟩
  unfold bm
  rw [smul_mul_assoc, sub_mul, hU.cj, hU.ck, mul_smul_comm, mul_sub]
  module

/-- 重み（定義） -/
noncomputable def wt (p q A B D : ℂ) : ℂ := A * B + p * A + q * B + D ^ 2 / 2

/-- [T_n, U_s] = （s + n だけによる部分）+ n·h·U_{s+n} -/
theorem T_U (h : Grav j k w) (hU : GVert j k w U A B D) (p q c : ℂ) :
    ∃ S : ℤ → V → V, ∀ n s v, T h p q c n (U s v) = U s (T h p q c n v) + S (s + n) v
      + ((n : ℂ) * wt p q A B D) • U (s + n) v := by
  refine ⟨fun r v => (h2 * (A + B)) • ∑ᶠ l, O (bp j k) U r l v + (Complex.I * h2 * (A - B)) • ∑ᶠ l, O (bm j k) U r l v
    + D • ∑ᶠ l, O w U r l v + (A * B + D ^ 2 / 2) • U r v, fun n s v => ?_⟩
  have e1 := L_U (osc_bp h) (vert_bp hU) n s v
  have e2 := L_U (osc_bm h) (vert_bm hU) n s v
  have e3 := L_U h.ww ⟨hU.cw, hU.fin⟩ n s v
  have e4 := LinearMap.congr_fun (hU.cj n s) v
  have e5 := LinearMap.congr_fun (hU.ck n s) v
  simp only [LinearMap.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e4 e5
  have hc : (((n : ℂ) + 1) * (h2 * (A + B)) ^ 2 / 2) + (((n : ℂ) + 1) * (Complex.I * h2 * (A - B)) ^ 2 / 2)
      = ((n : ℂ) + 1) * (A * B) := by
    linear_combination (((n : ℂ) + 1) * (A + B) ^ 2 / 2) * h2_sq + (((n : ℂ) + 1) * (A - B) ^ 2 / 2) * ih_sq
  have hc' : (((n : ℂ) + 1) * (h2 * (A + B)) ^ 2 / 2)
      = ((n : ℂ) + 1) * (A * B) - (((n : ℂ) + 1) * (Complex.I * h2 * (A - B)) ^ 2 / 2) := by rw [← hc]; ring
  unfold T wt
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.one_apply, map_add, map_smul]
  rw [e1, e2, e3, e4, e5, hc']
  module

/-- XV.13 の部品：[T_m, U_{t+n}] − [T_n, U_{t+m}] = (m − n)·h·U_{t+m+n} -/
theorem closure_eq (h : Grav j k w) (hU : GVert j k w U A B D) (p q c : ℂ) (m n t : ℤ) :
    (T h p q c m * U (t + n) - U (t + n) * T h p q c m) - (T h p q c n * U (t + m) - U (t + m) * T h p q c n)
      = (((m : ℂ) - n) * wt p q A B D) • U (t + m + n) := by
  obtain ⟨S, hS⟩ := T_U h hU p q c
  ext v
  simp only [LinearMap.sub_apply, LinearMap.mul_apply, LinearMap.smul_apply]
  rw [hS m (t + n) v, hS n (t + m) v, show t + n + m = t + m + n by ring]
  module

/-- [T_n, U_s] − n·h·U_{s+n} は [T_0, U_{s+n}] に等しい -/
theorem T_U_zero (h : Grav j k w) (hU : GVert j k w U A B D) (p q c : ℂ) (n s : ℤ) :
    T h p q c n * U s - U s * T h p q c n = T h p q c 0 * U (s + n) - U (s + n) * T h p q c 0
      + ((n : ℂ) * wt p q A B D) • U (s + n) := by
  obtain ⟨S, hS⟩ := T_U h hU p q c
  ext v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mul_apply, LinearMap.smul_apply]
  rw [hS n s v, hS 0 (s + n) v, add_zero, Int.cast_zero]
  module

/-- 左右の拘束の間の 1 次の条件：[T_m, U_{a,a+n}] − [T'_n, U_{a+m,a}] = (m − n)(h − 1)U_{a+m,a+n} -/
theorem cross_eq {j' k' w' : ℤ → Module.End ℂ V} {W : ℤ → ℤ → Module.End ℂ V} (h : Grav j k w) (h' : Grav j' k' w')
    (hL : ∀ t, GVert j k w (fun s => W s t) A B D) (hR : ∀ s, GVert j' k' w' (fun t => W s t) A B D) (p q c : ℂ)
    (cov : ∀ s t, (T h p q c 0 - T h' p q c 0) * W s t - W s t * (T h p q c 0 - T h' p q c 0) = ((t : ℂ) - s) • W s t)
    (a m n : ℤ) :
    (T h p q c m * W a (a + n) - W a (a + n) * T h p q c m) - (T h' p q c n * W (a + m) a - W (a + m) a * T h' p q c n)
      = (((m : ℂ) - n) * (wt p q A B D - 1)) • W (a + m) (a + n) := by
  have e1 := T_U_zero h (hL (a + n)) p q c m a
  have e2 := T_U_zero h' (hR (a + m)) p q c n a
  have e3 := cov (a + m) (a + n)
  beta_reduce at e1 e2
  rw [e1, e2]
  rw [sub_mul, mul_sub] at e3
  have e4 : T h p q c 0 * W (a + m) (a + n) - W (a + m) (a + n) * T h p q c 0
      = T h' p q c 0 * W (a + m) (a + n) - W (a + m) (a + n) * T h' p q c 0 + ((n : ℂ) - m) • W (a + m) (a + n) := by
    have : ((n : ℂ) - m) = (((a + n : ℤ) : ℂ) - ((a + m : ℤ) : ℂ)) := by push_cast; ring
    rw [this, ← e3]
    abel
  rw [e4]
  module

/-- 1 次まで代数が閉じるのは、ちょうど重みが 1 のとき -/
theorem closure_iff (h : Grav j k w) (hU : GVert j k w U A B D) (hne : ∃ r, U r ≠ 0) (p q c : ℂ) :
    (∀ m n t : ℤ, (T h p q c m * U (t + n) - U (t + n) * T h p q c m)
        - (T h p q c n * U (t + m) - U (t + m) * T h p q c n) = ((m : ℂ) - n) • U (t + m + n))
      ↔ wt p q A B D = 1 := by
  constructor
  · intro H
    obtain ⟨r, hr⟩ := hne
    have e := H 1 0 (r - 1)
    rw [closure_eq h hU, show r - 1 + 1 + 0 = r by ring] at e
    have e' : (wt p q A B D - 1) • U r = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      simpa using e
    rcases smul_eq_zero.mp e' with e' | e'
    · exact sub_eq_zero.mp e'
    · exact absurd e' hr
  · intro H m n t
    rw [closure_eq h hU, H, mul_one]

/-- すべての振動子と交換する作用素は T_n と交換する。反対の向きの拘束どうしが交換することは、これを 2 回使えば出る -/
theorem T_commute (h : Grav j k w) (p q c : ℂ) (Y : Module.End ℂ V) (hj : ∀ l, Y * j l = j l * Y)
    (hk : ∀ l, Y * k l = k l * Y) (hw : ∀ l, Y * w l = w l * Y) (n : ℤ) : Y * T h p q c n = T h p q c n * Y := by
  have e1 := L_commute (osc_bp h) Y (fun l => by unfold bp; rw [mul_smul_comm, mul_add, hj, hk, smul_mul_assoc, add_mul]) n
  have e2 := L_commute (osc_bm h) Y (fun l => by unfold bm; rw [mul_smul_comm, mul_sub, hj, hk, smul_mul_assoc, sub_mul]) n
  have e3 := L_commute h.ww Y hw n
  unfold T
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [e1, e2, e3, hj, hk]

/-- 左右の二組が交換すれば、左右の拘束も交換する -/
theorem left_right {j' k' w' : ℤ → Module.End ℂ V} (h : Grav j k w) (h' : Grav j' k' w')
    (c1 : ∀ x ∈ ({j, k, w} : Set (ℤ → Module.End ℂ V)), ∀ y ∈ ({j', k', w'} : Set (ℤ → Module.End ℂ V)),
      ∀ m n, x m * y n = y n * x m) (p q c p' q' c' : ℂ) (m n : ℤ) :
    T h p q c m * T h' p' q' c' n = T h' p' q' c' n * T h p q c m := by
  have key : ∀ y ∈ ({j', k', w'} : Set (ℤ → Module.End ℂ V)), ∀ l, T h p q c m * y l = y l * T h p q c m :=
    fun y hy l => (T_commute h p q c (y l) (fun i => (c1 j (by simp) y hy i l).symm)
      (fun i => (c1 k (by simp) y hy i l).symm) (fun i => (c1 w (by simp) y hy i l).symm) m).symm
  exact T_commute h' p' q' c' _ (key j' (by simp)) (key k' (by simp)) (key w' (by simp)) n

/-! ### 重みの式 -/

theorem f1 (i h a k P l m : ℂ) : (-(i * h * a / (2 * P * l))) * (i * h * k / (2 * P * m))
    = -(i * i) * h ^ 2 * a * k / (4 * P ^ 2 * (l * m)) := by
  rw [← neg_div, div_mul_div_comm]
  congr 1 <;> ring

theorem f2 (i a : ℂ) {P l h : ℂ} (hP : P ≠ 0) (hl : l ≠ 0) (hh : h ≠ 0) :
    (i * P * l / h) * (-(i * h * a / (2 * P * l))) = -(i * i) * a / 2 := by
  field_simp
  ring

theorem f3 (i al k : ℂ) {P m h : ℂ} (hP : P ≠ 0) (hm : m ≠ 0) (hh : h ≠ 0) :
    (-(i * P * al * m / h)) * (i * h * k / (2 * P * m)) = -(i * i) * al * k / 2 := by
  field_simp
  ring

theorem f4 (i h x s P n : ℂ) : (-(i * h * x * s / (2 * P * n))) ^ 2
    = (i * i) * (s * s) * h ^ 2 * x ^ 2 / (4 * P ^ 2 * (n * n)) := by
  rw [neg_sq, div_pow]
  congr 1 <;> ring

theorem f5 (x : ℂ) {h P : ℂ} (hh : h ≠ 0) (hP : P ≠ 0) :
    -1 * (1 / 2) * h ^ 2 * x ^ 2 / (4 * P ^ 2 * (h / (2 * P))) = -(h * x ^ 2) / (4 * P) := by
  have e : 4 * P ^ 2 * (h / (2 * P)) = 2 * P * h := by
    field_simp
    ring
  rw [e, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hP) hh) (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hP)]
  ring

/-- 指数関数の成分 e^{aρ + kX + κφ} の電荷を入れた重みは、重みの式の左辺の半分 -/
theorem wt_value {hb al a k κ : ℝ} {lam mu nu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) :
    2 * wt (Complex.I * Real.pi * lam / hb) (-(Complex.I * Real.pi * al * mu / hb))
        (-(Complex.I * hb * a / (2 * Real.pi * lam))) (Complex.I * hb * k / (2 * Real.pi * mu))
        (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu)))
      = ((a + al * k + hb / (4 * Real.pi) * (2 * a * k - κ ^ 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh' : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hlm : lam * mu ≠ 0 := by rw [hl]; exact div_ne_zero hh' hpi
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hlm
  have hmu : mu ≠ 0 := right_ne_zero_of_mul hlm
  have e1 : (-(Complex.I * hb * a / (2 * Real.pi * lam))) * (Complex.I * hb * k / (2 * Real.pi * mu))
      = hb * a * k / (4 * Real.pi) := by
    have : (-(Complex.I * hb * a / (2 * Real.pi * lam))) * (Complex.I * hb * k / (2 * Real.pi * mu))
        = -(Complex.I * Complex.I) * hb ^ 2 * a * k / (4 * Real.pi ^ 2 * (lam * mu)) :=
      f1 _ _ _ _ _ _ _
    rw [this, hl, Complex.I_mul_I]
    field_simp; ring
  have e2 : (Complex.I * Real.pi * lam / hb) * (-(Complex.I * hb * a / (2 * Real.pi * lam))) = a / 2 := by
    have : (Complex.I * Real.pi * lam / hb) * (-(Complex.I * hb * a / (2 * Real.pi * lam)))
        = -(Complex.I * Complex.I) * a / 2 := f2 _ _ hpi hlam hh'
    rw [this, Complex.I_mul_I]; ring
  have e3 : (-(Complex.I * Real.pi * al * mu / hb)) * (Complex.I * hb * k / (2 * Real.pi * mu)) = al * k / 2 := by
    have : (-(Complex.I * Real.pi * al * mu / hb)) * (Complex.I * hb * k / (2 * Real.pi * mu))
        = -(Complex.I * Complex.I) * al * k / 2 := f3 _ _ _ hpi hmu hh'
    rw [this, Complex.I_mul_I]; ring
  have e4 : (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu))) ^ 2 = -(hb * κ ^ 2) / (4 * Real.pi) := by
    have : (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu))) ^ 2
        = (Complex.I * Complex.I) * (h2 * h2) * hb ^ 2 * κ ^ 2 / (4 * Real.pi ^ 2 * (nu * nu)) :=
      f4 _ _ _ _ _ _
    rw [this, hn, Complex.I_mul_I, h2_sq]
    exact f5 _ hh' hpi
  unfold wt
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-- XV.13 の部品：拘束が 1 次まで閉じること ⇔ 指数関数の成分についての重みの式 -/
theorem weight_from_modes {hb al a k κ : ℝ} {lam mu nu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) {j k' w U : ℤ → Module.End ℂ V} (h : Grav j k' w)
    (hU : GVert j k' w U (-(Complex.I * hb * a / (2 * Real.pi * lam))) (Complex.I * hb * k / (2 * Real.pi * mu))
      (-(Complex.I * hb * κ * h2 / (2 * Real.pi * nu)))) (hne : ∃ r, U r ≠ 0) (c : ℂ) (ρ X φ : ℝ) :
    let T := T h (Complex.I * Real.pi * lam / hb) (-(Complex.I * Real.pi * al * mu / hb)) c
    (∀ m n t : ℤ, (T m * U (t + n) - U (t + n) * T m) - (T n * U (t + m) - U (t + m) * T n)
        = ((m : ℂ) - n) • U (t + m + n)) ↔ EntropyPole.WeightEq al hb (EntropyPole.ex a k κ) ρ X φ := by
  intro T
  rw [closure_iff h hU hne, EntropyPole.weight_iff]
  have e := wt_value (al := al) (a := a) (k := k) (κ := κ) hh hl hn
  constructor
  · intro H
    rw [H, mul_one] at e
    exact_mod_cast e.symm
  · intro H
    rw [H, Complex.ofReal_ofNat] at e
    linear_combination e / 2

end CFT.VertW
