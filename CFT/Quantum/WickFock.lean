/-
  XV.13 の部品（B）：`ShiftMatter` の性質 `Wick` の、0 でない具体的な実例（質量 0 の自由場の Fock 空間）。

  周期 1 の円の上の質量 0 の自由場 W(y) = γ(X₀ + Σ_{n≠0} (a_n e^{2πiny} + b_n e^{−2πiny})/n) を、無限変数の多項式の空間 `Fk` の上に作る。
  左の状態は、番号の十分小さい a_n, b_n を右からかけると 0 になる線形汎関数 `Lam`。行列要素はすべて有限和（近似なし）。
  * `wick`：γ² = 2β なら、三角多項式の試験関数 `TP` について `Wick TP Lam Fk` の性質がすべて成り立ち、z = i/(24π)。
  * `phys`：β = −ħ/(16πℓ²)（γ = i√(ħ/8πℓ²)）の場合。`phys_ne`：:W⁰: の行列要素に 1 のものがある（真空の期待値）。`phys_two`：:W²: にも 0 でない行列要素がある。
  * `phys_gpp`・`phys_gmm`・`phys_gpm`・`phys_central`・`phys_central_minus`：実際の U の係数 `CU` について、g¹ と g⁰ の交換子が閉じる。
    E の上の行列要素での式で、積 U·T₊E は定義 `UTE`（`ShiftMatter`）による。`phys_gpm0`：g⁰ の [T₊ + t₊, T₋ + t₋] = 0。
  * `tp_cos`：1 − cos 2πx は試験関数 `TP`（0 でない例）。
  約束：零モードは運動量を右に置く順序。微分の行列要素 j± は、零モードの順序から出る数 ∓πiγ²k(k−1):Wᵏ⁻²: を含む（j₊ + j₋ では消える）。
  規格化：γ² = −ħ/(8πℓ²) は β に合わせて選んだ値で、作用から導いたのではない。ℓ = 0 は除く（`phys` の仮定）。
  範囲：試験関数は、x = 0 で 1 階微分まで 0 の三角多項式だけ（台が (0,1) の中の `TS` は扱わない）。行列要素ごとの式で、内積、完備化、W の実性、
  U どうしの積（g²）は扱わない（W の積の極限は `WickProduct`）。
-/
import CFT.Quantum.WickModes
import CFT.Quantum.ShiftMatterModel

set_option maxHeartbeats 400000

namespace CFT.WickF

open Function Finset CFT.Vir

/-! ### 有限和の曲線の微分 -/

section dv

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ]

/-- u は、微分できる関数を係数とする有限和で、u′ はその微分（定義） -/
inductive DV : (ℝ → V) → (ℝ → V) → Prop
  | zero : DV (fun _ => 0) (fun _ => 0)
  | smul {c c' : ℝ → ℂ} (h : ∀ y, HasDerivAt c (c' y) y) (v : V) : DV (fun y => c y • v) (fun y => c' y • v)
  | add {u u' w w' : ℝ → V} (h : DV u u') (k : DV w w') : DV (fun y => u y + w y) (fun y => u' y + w' y)

theorem DV.const (v : V) : DV (fun _ => v) (fun _ => 0) := by
  have := DV.smul (c := fun _ => 1) (c' := fun _ => 0) (fun y => hasDerivAt_const y (1 : ℂ)) v
  simpa using this

theorem DV.sum {ι : Type*} (s : Finset ι) {u u' : ι → ℝ → V} (h : ∀ i, DV (u i) (u' i)) : DV (fun y => ∑ i ∈ s, u i y) (fun y => ∑ i ∈ s, u' i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DV.zero
  | insert hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

theorem DV.scal {u u' : ℝ → V} (h : DV u u') {d d' : ℝ → ℂ} (hd : ∀ y, HasDerivAt d (d' y) y) : DV (fun y => d y • u y) (fun y => d' y • u y + d y • u' y) := by
  induction h with
  | zero => simpa using DV.zero
  | smul hc v =>
    have := DV.smul (fun y => (hd y).mul (hc y)) v
    simpa only [mul_smul, add_smul] using this
  | add _ _ i1 i2 =>
    have := i1.add i2
    convert this using 2 <;> module

/-- 作用素の族 P と、その微分 P′（定義） -/
def DO (P P' : ℝ → Module.End ℂ V) : Prop := ∀ u u' : ℝ → V, DV u u' → DV (fun y => P y (u y)) (fun y => P' y (u y) + P y (u' y))

theorem DO.const (A : Module.End ℂ V) : DO (fun _ => A) (fun _ => 0) := by
  intro u u' h
  induction h with
  | zero => simpa using DV.zero
  | smul hc v => simpa using DV.smul hc (A v)
  | add _ _ i1 i2 => simpa using i1.add i2

theorem DO.add {P P' R R' : ℝ → Module.End ℂ V} (h : DO P P') (k : DO R R') : DO (fun y => P y + R y) (fun y => P' y + R' y) := by
  intro u u' hu
  have := (h u u' hu).add (k u u' hu)
  convert this using 2
  simp only [LinearMap.add_apply]
  abel

theorem DO.smul {P P' : ℝ → Module.End ℂ V} (h : DO P P') (r : ℂ) : DO (fun y => r • P y) (fun y => r • P' y) := by
  intro u u' hu
  have := (h u u' hu).scal (d := fun _ => r) (d' := fun _ => 0) fun y => hasDerivAt_const y r
  convert this using 2
  simp only [LinearMap.smul_apply]
  module

theorem DO.S {A : ℕ → Module.End ℂ V} (h : LF A) {c c' : ℝ → ℕ → ℂ} (hc : ∀ k y, HasDerivAt (fun y => c y k) (c' y k) y) :
    DO (fun y => S h (c y)) (fun y => S h (c' y)) := by
  intro u u' hu
  induction hu with
  | zero => simpa using DV.zero
  | @smul d d' hd v =>
    obtain ⟨N, hN⟩ := h v
    have := DV.sum (range N) fun k => DV.smul (fun y => (hd y).mul (hc k y)) (A k v)
    convert this using 2
    · rw [map_smul, S_sum h _ hN, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (mul_smul _ _ _).symm
    · rw [map_smul, map_smul, S_sum h _ hN, S_sum h _ hN, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      module
  | add _ _ i1 i2 =>
    have := i1.add i2
    convert this using 2
    · rw [map_add]
    · rw [map_add, map_add]
      abel

/-- 組の微分 -/
theorem DV.pair (B : Λ →ₗ[ℂ] V →ₗ[ℂ] ℂ) {l l' : ℝ → Λ} {u u' : ℝ → V} (hl : DV l l') (hu : DV u u') (y : ℝ) :
    HasDerivAt (fun y => B (l y) (u y)) (B (l' y) (u y) + B (l y) (u' y)) y := by
  induction hl with
  | zero => simpa using hasDerivAt_const y (0 : ℂ)
  | @smul c c' hc l =>
    induction hu with
    | zero => simpa using hasDerivAt_const y (0 : ℂ)
    | @smul d d' hd v =>
      have := ((hc y).mul (hd y)).mul_const (B l v)
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      convert this using 1
      · funext y
        ring
      · ring
    | add _ _ i1 i2 =>
      have := i1.add i2
      simp only [map_add]
      convert this using 1
      ring
  | add _ _ i1 i2 =>
    have := i1.add i2
    simp only [map_add, LinearMap.add_apply]
    convert this using 1
    ring

theorem Af_DO {a : ℤ → Module.End ℂ V} (h : Osc a) : DO (Af h) (fun y => tpi • Hf h 1 y) := by
  have := DO.S (LFo h 1) (c := fun y k => ex (1 + k) y * ((1 + k : ℤ) : ℂ)⁻¹) (c' := fun y k => tpi * ex (1 + k) y) fun k y => by
    refine ((ex_deriv (1 + k) y).mul_const _).congr_deriv ?_
    have hk := k_ne k
    rw [mul_assoc, mul_assoc, mul_comm (ex (1 + k) y), ← mul_assoc ((1 + k : ℤ) : ℂ), mul_inv_cancel₀ hk, one_mul]
  simp only [S_smul] at this
  exact this

theorem Hf_DO {a : ℤ → Module.End ℂ V} (h : Osc a) (m : ℤ) : ∃ R, DO (Hf h m) R :=
  ⟨_, DO.S (LFo h m) (c := fun y k => ex (m + k) y) fun k y => ex_deriv (m + k) y⟩

theorem DO.neg {P P' : ℝ → Module.End ℂ V} (h : DO P P') : DO (fun y => P (-y)) (fun y => -P' (-y)) := by
  have rv : ∀ u u' : ℝ → V, DV u u' → DV (fun y => u (-y)) (fun y => -u' (-y)) := fun u u' hu => by
    induction hu with
    | zero => simpa using DV.zero
    | @smul c c' hc v =>
      have := DV.smul (c := fun y => c (-y)) (c' := fun y => -c' (-y)) (fun y => by
        refine ((hc (-y)).scomp y (hasDerivAt_neg y)).congr_deriv ?_
        simp) v
      simpa only [neg_smul] using this
    | add _ _ i1 i2 =>
      have := i1.add i2
      simpa only [neg_add] using this
  intro u u' hu
  have := rv _ _ (h _ _ (rv u u' hu))
  convert this using 2
  · rw [neg_neg]
  · simp only [neg_neg, LinearMap.neg_apply, map_neg, neg_add]

end dv

namespace Two

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ : Type*} [AddCommGroup Λ] [Module ℂ Λ] (D : Two V Λ)

/-- 右の状態の上で W′ = 2πi(a の側 − b の側)（零モードは消える） -/
theorem P_DO (γ : ℂ) : DO (D.P γ) (fun y => (tpi * γ) • (Hf D.ha 0 y - Hf D.hb 0 (-y))) := by
  have h := ((Af_DO D.ha).add (Af_DO D.hb).neg).smul γ
  have e : (fun y => (tpi * γ) • (Hf D.ha 0 y - Hf D.hb 0 (-y))) = fun y => γ • (tpi • Hf D.ha 1 y + -(tpi • Hf D.hb 1 (-y))) := funext fun y => by
    rw [Hf_step D.ha 0 y, Hf_step D.hb 0 (-y), ex_zero, ex_zero, D.z0, zero_add]
    module
  rw [e]
  exact h

theorem Q_DO (γ : ℂ) : DO (D.Q γ) (fun y => (tpi * γ) • (Hf D.ha' 1 (-y) - Hf D.hb' 1 y)) := by
  have h := (((DO.const D.X').add ((Af_DO D.ha').neg.smul (-1))).add ((Af_DO D.hb').smul (-1))).smul γ
  have e1 : D.Q γ = fun y => γ • (D.X' + (-1 : ℂ) • Af D.ha' (-y) + (-1 : ℂ) • Af D.hb' y) := funext fun y => by
    unfold Q
    module
  have e2 : (fun y => (tpi * γ) • (Hf D.ha' 1 (-y) - Hf D.hb' 1 y))
      = fun y => γ • (0 + (-1 : ℂ) • -(tpi • Hf D.ha' 1 (-y)) + (-1 : ℂ) • (tpi • Hf D.hb' 1 y)) := funext fun y => by module
  rw [e1, e2]
  exact h

/-- a の側の微分 -/
noncomputable def jw (γ : ℂ) (y : ℝ) : Fin 3 → Λ → V → ℂ :=
  ![fun _ _ => 0, fun l v => tpi * γ * N1 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v - tpi * γ ^ 2 * D.B l v,
    fun l v => tpi * γ * N2 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v - 6 * tpi * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v]

/-- b の側の微分 -/
noncomputable def jv (γ : ℂ) (y : ℝ) : Fin 3 → Λ → V → ℂ :=
  ![fun _ _ => 0, fun l v => -(tpi * γ * N1 D.B (D.P γ y) (Hf D.hb 0 (-y)) (D.Q γ y) (Hf D.hb' 1 y) l v) + tpi * γ ^ 2 * D.B l v,
    fun l v => -(tpi * γ * N2 D.B (D.P γ y) (Hf D.hb 0 (-y)) (D.Q γ y) (Hf D.hb' 1 y) l v) + 6 * tpi * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v]

/-- :W²ⁱ:(y) の行列要素（定義） -/
noncomputable def ww (γ : ℂ) (y : ℝ) : Fin 3 → Λ → V → ℂ := ![fun l v => D.B l v, W2 D.B (D.P γ y) (D.Q γ y), W4 D.B (D.P γ y) (D.Q γ y)]

theorem Jb_P (γ : ℂ) (y : ℝ) : D.P γ y * Hf D.hb 0 (-y) = Hf D.hb 0 (-y) * D.P γ y := by
  have := D.swap.J_P γ (-y)
  rwa [P_swap] at this

theorem Jb_Q (γ : ℂ) (y : ℝ) : D.Q γ y * Hf D.hb' 1 y = Hf D.hb' 1 y * D.Q γ y := by
  have := D.swap.J_Q γ (-y)
  rw [Q_swap, neg_neg] at this
  exact this

theorem ww_deriv (γ : ℂ) (i : Fin 3) (y : ℝ) (l : Λ) (v : V) : HasDerivAt (fun y => D.ww γ y i l v) (D.jw γ y i l v + D.jv γ y i l v) y := by
  have p0 := DV.const v
  have p1 := D.P_DO γ _ _ p0
  have p2 := D.P_DO γ _ _ p1
  have p3 := D.P_DO γ _ _ p2
  have p4 := D.P_DO γ _ _ p3
  have q0 := DV.const l
  have q1 := D.Q_DO γ _ _ q0
  have q2 := D.Q_DO γ _ _ q1
  have q3 := D.Q_DO γ _ _ q2
  have q4 := D.Q_DO γ _ _ q3
  have b1 : ∀ v, D.P γ y (Hf D.ha 0 y v) = Hf D.ha 0 y (D.P γ y v) := fun v => LinearMap.congr_fun (D.J_P γ y) v
  have b2 : ∀ v, D.P γ y (Hf D.hb 0 (-y) v) = Hf D.hb 0 (-y) (D.P γ y v) := fun v => LinearMap.congr_fun (D.Jb_P γ y) v
  have b3 : ∀ v, D.Q γ y (Hf D.ha' 1 (-y) v) = Hf D.ha' 1 (-y) (D.Q γ y v) := fun v => LinearMap.congr_fun (D.J_Q γ y) v
  have b4 : ∀ v, D.Q γ y (Hf D.hb' 1 y v) = Hf D.hb' 1 y (D.Q γ y v) := fun v => LinearMap.congr_fun (D.Jb_Q γ y) v
  fin_cases i
  · show HasDerivAt (fun _ => D.B l v) (0 + 0) y
    simpa using hasDerivAt_const y (D.B l v)
  · refine (((q0.pair D.B p2 y).add ((q1.pair D.B p1 y).const_mul 2)).add (q2.pair D.B p0 y)).congr_deriv ?_
    show _ = tpi * γ * N1 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v - tpi * γ ^ 2 * D.B l v
      + (-(tpi * γ * N1 D.B (D.P γ y) (Hf D.hb 0 (-y)) (D.Q γ y) (Hf D.hb' 1 y) l v) + tpi * γ ^ 2 * D.B l v)
    unfold N1
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_sub, map_smul, map_zero, LinearMap.add_apply, LinearMap.zero_apply, smul_eq_mul, b1, b2, b3, b4]
    ring
  · refine (((((q0.pair D.B p4 y).add ((q1.pair D.B p3 y).const_mul 4)).add ((q2.pair D.B p2 y).const_mul 6)).add
      ((q3.pair D.B p1 y).const_mul 4)).add (q4.pair D.B p0 y)).congr_deriv ?_
    show _ = tpi * γ * N2 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v - 6 * tpi * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v
      + (-(tpi * γ * N2 D.B (D.P γ y) (Hf D.hb 0 (-y)) (D.Q γ y) (Hf D.hb' 1 y) l v) + 6 * tpi * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v)
    unfold N2
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_sub, map_smul, map_zero, LinearMap.add_apply, LinearMap.zero_apply, smul_eq_mul, b1, b2, b3, b4]
    ring

theorem jw_cont (γ : ℂ) (i : Fin 3) (l : Λ) (v : V) : Continuous fun y => D.jw γ y i l v := by
  obtain ⟨R, hR⟩ := Hf_DO D.ha 0
  obtain ⟨R', hR'⟩ := Hf_DO D.ha' 1
  have hR'' := hR'.neg
  have ct : ∀ {l l' : ℝ → Λ} {u u' : ℝ → V}, DV l l' → DV u u' → Continuous fun y => D.B (l y) (u y) := fun hl hu =>
    continuous_iff_continuousAt.mpr fun y => (hl.pair D.B hu y).continuousAt
  have p0 := DV.const v
  have p1 := D.P_DO γ _ _ p0
  have p2 := D.P_DO γ _ _ p1
  have p3 := D.P_DO γ _ _ p2
  have q0 := DV.const l
  have q1 := D.Q_DO γ _ _ q0
  have q2 := D.Q_DO γ _ _ q1
  have q3 := D.Q_DO γ _ _ q2
  have cw : Continuous fun y => W2 D.B (D.P γ y) (D.Q γ y) l v :=
    continuous_iff_continuousAt.mpr fun y => (D.ww_deriv γ 1 y l v).continuousAt
  fin_cases i
  · exact continuous_const
  · have c : Continuous fun y => N1 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v :=
      continuous_const.mul (((((ct q0 (hR _ _ p1)).add (ct q1 (hR _ _ p0))).add (ct (hR'' _ _ q0) p1)).add (ct (hR'' _ _ q1) p0)))
    exact (continuous_const.mul c).sub continuous_const
  · have c : Continuous fun y => N2 D.B (D.P γ y) (Hf D.ha 0 y) (D.Q γ y) (Hf D.ha' 1 (-y)) l v :=
      continuous_const.mul (((((((ct q0 (hR _ _ p3)).add (continuous_const.mul (ct q1 (hR _ _ p2)))).add (continuous_const.mul (ct q2 (hR _ _ p1)))).add
        (ct q3 (hR _ _ p0))).add (ct (hR'' _ _ q0) p3)).add (continuous_const.mul (ct (hR'' _ _ q1) p2))).add
        (continuous_const.mul (ct (hR'' _ _ q2) p1)) |>.add (ct (hR'' _ _ q3) p0))
    exact (continuous_const.mul c).sub (continuous_const.mul cw)

theorem jv_cont (γ : ℂ) (i : Fin 3) (l : Λ) (v : V) : Continuous fun y => D.jv γ y i l v := by
  have h : (fun y => D.jv γ y i l v) = fun y => -D.swap.jw γ (-y) i l v := by
    funext y
    unfold jw jv
    rw [P_swap, Q_swap, neg_neg]
    fin_cases i
    · show (0 : ℂ) = -0
      rw [neg_zero]
    · show -(tpi * γ * _) + _ = -(tpi * γ * _ - _)
      rw [neg_sub, sub_eq_neg_add]
      rfl
    · show -(tpi * γ * _) + _ = -(tpi * γ * _ - _)
      rw [neg_sub, sub_eq_neg_add]
      rfl
  rw [h]
  exact ((D.swap.jw_cont γ i l v).comp continuous_neg).neg

/-- t₊[ξ] と :W²:, :W⁴: -/
theorem comm_p (γ : ℂ) (y : ℝ) (c : ℤ →₀ ℂ) (l : Λ) (v : V) :
    W2 D.B (D.P γ y) (D.Q γ y) (TF D.ha' (-1) (-c) l) v - W2 D.B (D.P γ y) (D.Q γ y) l (TF D.ha 1 c v)
        = evk 0 y c * D.jw γ y 1 l v + evk 1 y c * (γ ^ 2 * D.B l v) ∧
      W4 D.B (D.P γ y) (D.Q γ y) (TF D.ha' (-1) (-c) l) v - W4 D.B (D.P γ y) (D.Q γ y) l (TF D.ha 1 c v)
        = evk 0 y c * D.jw γ y 2 l v + evk 1 y c * (6 * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v) := by
  have h := D.rel_TF γ (e := 1) (by norm_num) (x := y) (y := y) (fun n => by rw [one_mul]) c
  constructor
  · rw [core2 h (D.J_P γ y) (D.J_Q γ y)]
    show _ = evk 0 y c * (tpi * γ * _ - tpi * γ ^ 2 * D.B l v) + _
    push_cast
    ring
  · rw [core4 h (D.J_P γ y) (D.J_Q γ y)]
    show _ = evk 0 y c * (tpi * γ * _ - 6 * tpi * γ ^ 2 * _) + _
    push_cast
    ring

/-- t₋[ξ] と :W²:, :W⁴: -/
theorem comm_m (γ : ℂ) (y : ℝ) (c : ℤ →₀ ℂ) (l : Λ) (v : V) :
    W2 D.B (D.P γ y) (D.Q γ y) (TF D.hb' 1 (-c) l) v - W2 D.B (D.P γ y) (D.Q γ y) l (TF D.hb (-1) c v)
        = evk 0 y c * D.jv γ y 1 l v + evk 1 y c * (γ ^ 2 * D.B l v) ∧
      W4 D.B (D.P γ y) (D.Q γ y) (TF D.hb' 1 (-c) l) v - W4 D.B (D.P γ y) (D.Q γ y) l (TF D.hb (-1) c v)
        = evk 0 y c * D.jv γ y 2 l v + evk 1 y c * (6 * γ ^ 2 * W2 D.B (D.P γ y) (D.Q γ y) l v) := by
  have h := D.swap.rel_TF γ (e := -1) (by norm_num) (x := -y) (y := y) (fun n => by rw [ex_neg]; congr 1; ring) c
  rw [P_swap, Q_swap, neg_neg, neg_neg] at h
  have h' : Rel D.B (D.P γ y) (Hf D.hb 0 (-y)) (D.Q γ y) (Hf D.hb' 1 y) (TF D.hb (-1) c) (TF D.hb' 1 (-c)) _ _ := h
  constructor
  · rw [core2 h' (D.Jb_P γ y) (D.Jb_Q γ y)]
    show _ = evk 0 y c * (-(tpi * γ * _) + tpi * γ ^ 2 * D.B l v) + _
    push_cast
    ring
  · rw [core4 h' (D.Jb_P γ y) (D.Jb_Q γ y)]
    show _ = evk 0 y c * (-(tpi * γ * _) + 6 * tpi * γ ^ 2 * _) + _
    push_cast
    ring

end Two

/-! ### 試験関数の係数 -/

open ShiftRep ShiftMatter

/-- 三角多項式の係数（三角多項式でなければ 0、定義） -/
noncomputable def cf (ξ : ℝ → ℂ) : ℤ →₀ ℂ := by
  classical exact if h : ∃ c : ℤ →₀ ℂ, ∀ x : ℝ, ξ x = evk 0 x c then h.choose else 0

theorem cf_eq {ξ : ℝ → ℂ} {c : ℤ →₀ ℂ} (h : ∀ x : ℝ, ξ x = evk 0 x c) : cf ξ = c := by
  have h' : ∃ c : ℤ →₀ ℂ, ∀ x : ℝ, ξ x = evk 0 x c := ⟨c, h⟩
  unfold cf
  rw [dif_pos h']
  exact evk_inj fun x => by rw [← h'.choose_spec x, h x]

theorem tp_ev {ξ ξ1 ξ2 ξ3 : ℝ → ℂ} (h : TP ξ ξ1 ξ2 ξ3) (x : ℝ) :
    ξ x = evk 0 x (cf ξ) ∧ ξ1 x = evk 1 x (cf ξ) ∧ ξ2 x = evk 2 x (cf ξ) ∧ ξ3 x = evk 3 x (cf ξ) := by
  obtain ⟨c, hc⟩ := h.trig
  have h0 : ∀ x, ξ x = evk 0 x c := fun x => by
    rw [hc x]
    unfold evk
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [pow_zero, one_mul]
    rfl
  rw [cf_eq h0]
  have st : ∀ {f g : ℝ → ℂ} {j : ℕ}, (∀ x, HasDerivAt f (g x) x) → (∀ x, f x = evk j x c) → ∀ x, g x = evk (j + 1) x c := fun {f g j} hd he x => by
    have hf : f = fun x => evk j x c := funext he
    subst hf
    exact (hd x).unique (evk_deriv j c x)
  have h1 := st h.d0 h0
  have h2 := st h.d1 h1
  exact ⟨h0 x, h1 x, h2 x, st h.d2 h2 x⟩

theorem cf_br {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ} (h : TP ξ ξ1 ξ2 ξ3) (k : TP η η1 η2 η3) :
    cf (fun x => η x * ξ1 x - ξ x * η1 x) = br (cf ξ) (cf η) :=
  cf_eq fun x => by rw [br_ev, (tp_ev h x).1, (tp_ev h x).2.1, (tp_ev k x).1, (tp_ev k x).2.1]

theorem int_K0 {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ} (h : TP ξ ξ1 ξ2 ξ3) (k : TP η η1 η2 η3) :
    ∫ x in (0 : ℝ)..1, η x * ξ3 x = K0 (cf ξ) (cf η) := by
  rw [← K0_int]
  exact intervalIntegral.integral_congr fun x _ => by
    beta_reduce
    rw [(tp_ev h x).2.2.2, (tp_ev k x).1]

section wick

variable {V Λ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Λ] [Module ℂ Λ]

theorem Two.tr_TF (D : Two V Λ) (c : ℤ →₀ ℂ) (l : Λ) (v : V) : D.B (TF D.ha' (-1) (-c) l) v = D.B l (TF D.ha 1 c v) := by
  obtain ⟨F, F', p, q, _, _, _, _, _, _, a7⟩ := D.rel_TF 0 (e := 1) (by norm_num) (x := 0) (y := 0) (fun n => by rw [one_mul]) c
  exact a7 l v

theorem Two.tr_TF' (D : Two V Λ) (c : ℤ →₀ ℂ) (l : Λ) (v : V) : D.B (TF D.hb' 1 (-c) l) v = D.B l (TF D.hb (-1) c v) := by
  obtain ⟨F, F', p, q, _, _, _, _, _, _, a7⟩ := D.swap.rel_TF 0 (e := -1) (by norm_num) (x := -0) (y := 0) (fun n => by rw [ex_neg]; congr 1; ring) c
  rw [neg_neg] at a7
  exact a7 l v

theorem tt_aux {a : ℤ → Module.End ℂ V} (h : Osc a) {e : ℤ} (he : e * e = 1) (f : V →ₗ[ℂ] ℂ) {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ} (hξ : TP ξ ξ1 ξ2 ξ3)
    (hη : TP η η1 η2 η3) (v : V) : f (TF h e (cf ξ) (TF h e (cf η) v)) - f (TF h e (cf η) (TF h e (cf ξ) v))
      = f (TF h e (cf fun x => η x * ξ1 x - ξ x * η1 x) v) + e * z0 * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * f v := by
  have k : TF h e (cf ξ) (TF h e (cf η) v) = TF h e (cf η) (TF h e (cf ξ) v) + TF h e (br (cf ξ) (cf η)) v + (e * z0 * K0 (cf ξ) (cf η)) • v :=
    LinearMap.congr_fun (TF_comm h he (cf ξ) (cf η)) v
  rw [cf_br hξ hη, int_K0 hξ hη, k, map_add, map_add, map_smul, smul_eq_mul]
  ring

theorem Two.ww0 (D : Two V Λ) (γ : ℂ) (y : ℝ) (l : Λ) (v : V) : D.ww γ y 0 l v = D.B l v := rfl

theorem Two.ww1 (D : Two V Λ) (γ : ℂ) (y : ℝ) (l : Λ) (v : V) : D.ww γ y 1 l v = W2 D.B (D.P γ y) (D.Q γ y) l v := rfl

theorem Two.ww2 (D : Two V Λ) (γ : ℂ) (y : ℝ) (l : Λ) (v : V) : D.ww γ y 2 l v = W4 D.B (D.P γ y) (D.Q γ y) l v := rfl

theorem Two.jw0 (D : Two V Λ) (γ : ℂ) (y : ℝ) (l : Λ) (v : V) : D.jw γ y 0 l v = 0 ∧ D.jv γ y 0 l v = 0 := ⟨rfl, rfl⟩

section fields

variable (D : Two V Λ) {γ β z : ℂ} {ξ ξ1 ξ2 ξ3 η η1 η2 η3 : ℝ → ℂ}

theorem Two.f_p1 (hβ : γ ^ 2 = 2 * β) (h : TP ξ ξ1 ξ2 ξ3) (y : ℝ) (l : Λ) (v : V) :
    D.ww γ y 1 (TF D.ha' (-1) (-cf ξ) l) v - D.ww γ y 1 l (TF D.ha 1 (cf ξ) v) = ξ y * D.jw γ y 1 l v + ξ1 y * (2 * β * D.ww γ y 0 l v) := by
  rw [Two.ww1, Two.ww1, Two.ww0, (tp_ev h y).1, (tp_ev h y).2.1, ← hβ]
  exact (D.comm_p γ y (cf ξ) l v).1

theorem Two.f_p2 (hβ : γ ^ 2 = 2 * β) (h : TP ξ ξ1 ξ2 ξ3) (y : ℝ) (l : Λ) (v : V) :
    D.ww γ y 2 (TF D.ha' (-1) (-cf ξ) l) v - D.ww γ y 2 l (TF D.ha 1 (cf ξ) v) = ξ y * D.jw γ y 2 l v + ξ1 y * (12 * β * D.ww γ y 1 l v) := by
  rw [Two.ww2, Two.ww2, Two.ww1, (tp_ev h y).1, (tp_ev h y).2.1, show 12 * β = 6 * γ ^ 2 by rw [hβ]; ring]
  exact (D.comm_p γ y (cf ξ) l v).2

theorem Two.f_m1 (hβ : γ ^ 2 = 2 * β) (h : TP ξ ξ1 ξ2 ξ3) (y : ℝ) (l : Λ) (v : V) :
    D.ww γ y 1 (TF D.hb' 1 (-cf ξ) l) v - D.ww γ y 1 l (TF D.hb (-1) (cf ξ) v) = ξ y * D.jv γ y 1 l v + ξ1 y * (2 * β * D.ww γ y 0 l v) := by
  rw [Two.ww1, Two.ww1, Two.ww0, (tp_ev h y).1, (tp_ev h y).2.1, ← hβ]
  exact (D.comm_m γ y (cf ξ) l v).1

theorem Two.f_m2 (hβ : γ ^ 2 = 2 * β) (h : TP ξ ξ1 ξ2 ξ3) (y : ℝ) (l : Λ) (v : V) :
    D.ww γ y 2 (TF D.hb' 1 (-cf ξ) l) v - D.ww γ y 2 l (TF D.hb (-1) (cf ξ) v) = ξ y * D.jv γ y 2 l v + ξ1 y * (12 * β * D.ww γ y 1 l v) := by
  rw [Two.ww2, Two.ww2, Two.ww1, (tp_ev h y).1, (tp_ev h y).2.1, show 12 * β = 6 * γ ^ 2 by rw [hβ]; ring]
  exact (D.comm_m γ y (cf ξ) l v).2

theorem Two.f_tt (hz : z = CFT.WickF.z0) (h : TP ξ ξ1 ξ2 ξ3) (k : TP η η1 η2 η3) (l : Λ) (v : V) :
    D.ww γ 0 0 l (TF D.ha 1 (cf ξ) (TF D.ha 1 (cf η) v)) - D.ww γ 0 0 l (TF D.ha 1 (cf η) (TF D.ha 1 (cf ξ) v))
      = D.ww γ 0 0 l (TF D.ha 1 (cf fun x => η x * ξ1 x - ξ x * η1 x) v) + z * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * D.ww γ 0 0 l v := by
  rw [Two.ww0, Two.ww0, Two.ww0, Two.ww0, tt_aux D.ha (e := 1) (by norm_num) (D.B l) h k v, hz, Int.cast_one, one_mul]

theorem Two.f_ttm (hz : z = CFT.WickF.z0) (h : TP ξ ξ1 ξ2 ξ3) (k : TP η η1 η2 η3) (l : Λ) (v : V) :
    D.ww γ 0 0 l (TF D.hb (-1) (cf ξ) (TF D.hb (-1) (cf η) v)) - D.ww γ 0 0 l (TF D.hb (-1) (cf η) (TF D.hb (-1) (cf ξ) v))
      = D.ww γ 0 0 l (TF D.hb (-1) (cf fun x => η x * ξ1 x - ξ x * η1 x) v) - z * (∫ x in (0 : ℝ)..1, η x * ξ3 x) * D.ww γ 0 0 l v := by
  rw [Two.ww0, Two.ww0, Two.ww0, Two.ww0, tt_aux D.hb (e := -1) (by norm_num) (D.B l) h k v, hz, Int.cast_neg, Int.cast_one]
  ring

theorem Two.f_tc (ξ η : ℝ → ℂ) (l : Λ) (v : V) :
    D.ww γ 0 0 l (TF D.ha 1 (cf ξ) (TF D.hb (-1) (cf η) v)) = D.ww γ 0 0 l (TF D.hb (-1) (cf η) (TF D.ha 1 (cf ξ) v)) := by
  have h : TF D.ha 1 (cf ξ) (TF D.hb (-1) (cf η) v) = TF D.hb (-1) (cf η) (TF D.ha 1 (cf ξ) v) :=
    LinearMap.congr_fun (TF_commute D.ha D.hb D.ab 1 (-1) (cf ξ) (cf η)) v
  rw [h]

theorem Two.f_ap (ξ : ℝ → ℂ) (l : Λ) (v : V) : D.ww γ 0 0 (TF D.ha' (-1) (-cf ξ) l) v = D.ww γ 0 0 l (TF D.ha 1 (cf ξ) v) := by
  rw [Two.ww0, Two.ww0, D.tr_TF]

theorem Two.f_am (ξ : ℝ → ℂ) (l : Λ) (v : V) : D.ww γ 0 0 (TF D.hb' 1 (-cf ξ) l) v = D.ww γ 0 0 l (TF D.hb (-1) (cf ξ) v) := by
  rw [Two.ww0, Two.ww0, D.tr_TF']

theorem Two.f_w0 (y y' : ℝ) (l : Λ) (v : V) : D.ww γ y 0 l v = D.ww γ y' 0 l v := by
  rw [Two.ww0, Two.ww0]

end fields

/-- 自由場は `Wick` の性質をみたす（β = γ²/2、z = i/24π） -/
noncomputable def Two.wick (D : Two V Λ) (γ β z : ℂ) (hβ : γ ^ 2 = 2 * β) (hz : z = CFT.WickF.z0) : Wick TP V Λ β z where
  tst := fun h => h.toTst
  w := fun i y l v => D.ww γ y i l v
  jp := fun i y l v => D.jw γ y i l v
  jm := fun i y l v => D.jv γ y i l v
  tp := fun ξ v => TF D.ha 1 (cf ξ) v
  tm := fun ξ v => TF D.hb (-1) (cf ξ) v
  tp' := fun ξ l => TF D.ha' (-1) (-cf ξ) l
  tm' := fun ξ l => TF D.hb' 1 (-cf ξ) l
  w0 := fun y y' l v => D.f_w0 y y' l v
  deriv_w := fun i y l v => D.ww_deriv γ i y l v
  adj_p := fun ξ l v => D.f_ap ξ l v
  adj_m := fun ξ l v => D.f_am ξ l v
  j0 := fun y l v => D.jw0 γ y l v
  cp1 := fun h y _ l v => D.f_p1 hβ h y l v
  cp2 := fun h y _ l v => D.f_p2 hβ h y l v
  cm1 := fun h y _ l v => D.f_m1 hβ h y l v
  cm2 := fun h y _ l v => D.f_m2 hβ h y l v
  tt := fun h k l v => D.f_tt hz h k l v
  ttm := fun h k l v => D.f_ttm hz h k l v
  tc := fun ξ η l v => D.f_tc ξ η l v

end wick

/-! ### 具体的な空間 -/

/-- 右の状態：無限変数の多項式（変数 (0, n), (1, n) が二つの向きのモード、(2, 1) が W の零モード。定義） -/
abbrev Fk : Type := MvPolynomial (Fin 3 × ℕ) ℂ

open GravC (op op_comm op_fin)

/-- 符号を外に出す（抽象的な空間で示して、`Fk` での重い単一化を避ける） -/
theorem ng_c {V : Type*} [AddCommGroup V] [Module ℂ V] {A C : Module.End ℂ V} (h : A * C = C * A) : -A * C = C * -A := by
  rw [neg_mul, mul_neg, h]

theorem ng_X {V : Type*} [AddCommGroup V] [Module ℂ V] {X A : Module.End ℂ V} {r : ℂ} (h : X * A = A * X + r • (1 : Module.End ℂ V)) (hr : r = -1) :
    X * -A = -A * X + (1 : ℂ) • (1 : Module.End ℂ V) := by
  rw [mul_neg, neg_mul, h, hr]
  module

/-- 向き A の振動子。番号 0 は共有の運動量（定義） -/
noncomputable def am (A : Fin 3) (n : ℤ) : Module.End ℂ Fk := if n = 0 then -op 2 2 1 else op A A n

theorem op_c {A C : Fin 3} (h : A ≠ C) (m n : ℤ) : op A A m * op C C n = op C C n * op A A m := by
  rw [op_comm, if_neg, zero_smul, add_zero]
  rintro ⟨-, ⟨-, h'⟩ | ⟨-, h'⟩⟩ <;> exact h h'

theorem op_s (A : Fin 3) (m n : ℤ) : op A A m * op A A n = op A A n * op A A m + (if m + n = 0 then (m : ℂ) else 0) • (1 : Module.End ℂ Fk) := by
  rw [op_comm]
  congr 2
  rcases lt_trichotomy m 0 with h | h | h
  · exact if_congr ⟨fun e => e.1, fun e => ⟨e, Or.inr ⟨h, rfl⟩⟩⟩ rfl rfl
  · subst h
    simp
  · exact if_congr ⟨fun e => e.1, fun e => ⟨e, Or.inl ⟨h, rfl⟩⟩⟩ rfl rfl

theorem am_osc {A : Fin 3} (hA : A ≠ 2) : Osc (am A) := by
  refine ⟨fun m n => ?_, fun v => ?_⟩
  · unfold am
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm hn
        simp
      · subst hm
        rw [if_pos rfl, if_neg hn, if_neg (by omega), zero_smul, add_zero]
        exact ng_c (op_c hA.symm 1 n)
    · by_cases hn : n = 0
      · subst hn
        rw [if_pos rfl, if_neg hm, if_neg (by omega), zero_smul, add_zero]
        exact (ng_c (op_c hA.symm 1 m)).symm
      · rw [if_neg hm, if_neg hn, op_s]
  · obtain ⟨N, hN⟩ := op_fin A A v
    refine ⟨max N 1, fun k hk => ?_⟩
    unfold am
    rw [if_neg (by omega)]
    exact hN k (by omega)

theorem am_ab (m n : ℤ) : am 0 m * am 1 n = am 1 n * am 0 m := by
  unfold am
  split_ifs
  · rfl
  · exact ng_c (op_c (show (2 : Fin 3) ≠ 1 by decide) 1 n)
  · exact (ng_c (op_c (show (2 : Fin 3) ≠ 0 by decide) 1 m)).symm
  · exact op_c (by decide) _ _

/-- 零モード X₀ との交換関係 -/
theorem am_X {A : Fin 3} (hA : A ≠ 2) (n : ℤ) : op 2 2 (-1) * am A n = am A n * op 2 2 (-1) + (if n = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ Fk) := by
  unfold am
  by_cases h : n = 0
  · rw [if_pos h, if_pos h]
    exact ng_X (op_s 2 (-1) 1) (by norm_num)
  · rw [if_neg h, if_neg h, zero_smul, add_zero, op_c hA.symm]

/-- 左の状態：番号の十分小さい a_n, b_n を右からかけると 0 になる線形汎関数（定義） -/
noncomputable def Lam : Submodule ℂ (Module.Dual ℂ Fk) where
  carrier := {l | ∃ N : ℤ, ∀ k, N ≤ k → ∀ v, l (op 0 0 (-k) v) = 0 ∧ l (op 1 1 (-k) v) = 0}
  zero_mem' := ⟨0, fun k _ v => ⟨rfl, rfl⟩⟩
  add_mem' := by
    rintro l l' ⟨N, h⟩ ⟨N', h'⟩
    refine ⟨max N N', fun k hk v => ?_⟩
    have h1 := h k (by omega) v
    have h2 := h' k (by omega) v
    simp only [LinearMap.add_apply, h1.1, h1.2, h2.1, h2.2, add_zero, and_self]
  smul_mem' := by
    rintro c l ⟨N, h⟩
    refine ⟨N, fun k hk v => ?_⟩
    have h1 := h k hk v
    simp only [LinearMap.smul_apply, h1.1, h1.2, smul_zero, and_self]

theorem lam_op (A : Fin 3) (m : ℤ) {l : Module.Dual ℂ Fk} (hl : l ∈ Lam) : l.comp (op A A m) ∈ Lam := by
  obtain ⟨N, h⟩ := hl
  refine ⟨max N (m + 1), fun k hk v => ?_⟩
  have key : ∀ C : Fin 3, op A A m * op C C (-k) = op C C (-k) * op A A m := fun C => by
    by_cases hc : A = C
    · subst hc
      rw [op_s, if_neg (by omega), zero_smul, add_zero]
    · exact op_c hc _ _
  have k0 := LinearMap.congr_fun (key 0) v
  have k1 := LinearMap.congr_fun (key 1) v
  have h1 := h k (by omega) (op A A m v)
  constructor
  · show l ((op A A m * op 0 0 (-k)) v) = 0
    rw [k0]
    exact h1.1
  · show l ((op A A m * op 1 1 (-k)) v) = 0
    rw [k1]
    exact h1.2

theorem lam_am (A : Fin 3) (m : ℤ) {l : Module.Dual ℂ Fk} (hl : l ∈ Lam) : l.comp (am A m) ∈ Lam := by
  unfold am
  split_ifs
  · rw [LinearMap.comp_neg]
    exact Lam.neg_mem (lam_op 2 1 hl)
  · exact lam_op A m hl

/-- 転置（定義） -/
noncomputable def tr (E : Module.End ℂ Fk) (h : ∀ l ∈ Lam, LinearMap.comp l E ∈ Lam) : Module.End ℂ Lam where
  toFun l := ⟨l.1.comp E, h _ l.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tr_ap (E : Module.End ℂ Fk) (h : ∀ l ∈ Lam, LinearMap.comp l E ∈ Lam) (l : Lam) (v : Fk) : (tr E h l).1 v = l.1 (E v) := rfl

/-- a_{−n} の転置（定義） -/
noncomputable def am' (A : Fin 3) (n : ℤ) : Module.End ℂ Lam := tr (am A (-n)) fun _ h => lam_am A (-n) h

theorem end_ext {E G : Module.End ℂ Lam} (h : ∀ (l : Lam) v, (E l).1 v = (G l).1 v) : E = G :=
  LinearMap.ext fun l => Subtype.ext (LinearMap.ext (h l))

theorem am'_osc {A : Fin 3} (hA : A = 0 ∨ A = 1) : Osc (am' A) := by
  have hA2 : A ≠ 2 := by rcases hA with rfl | rfl <;> decide
  refine ⟨fun m n => end_ext fun l v => ?_, fun l => ?_⟩
  · have := LinearMap.congr_fun ((am_osc hA2).comm (-n) (-m)) v
    show l.1 ((am A (-n) * am A (-m)) v) = l.1 (am A (-m) (am A (-n) v)) + (if m + n = 0 then (m : ℂ) else 0) * l.1 v
    rw [this]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mul_apply, LinearMap.one_apply, map_add, map_smul, smul_eq_mul]
    congr 2
    by_cases h : m + n = 0
    · rw [if_pos h, if_pos (by omega), show -n = m by omega]
    · rw [if_neg h, if_neg (by omega)]
  · obtain ⟨N, h⟩ := l.2
    refine ⟨max N 1, fun k hk => Subtype.ext (LinearMap.ext fun v => ?_)⟩
    show l.1 (am A (-k) v) = 0
    unfold am
    rw [if_neg (by omega)]
    rcases hA with rfl | rfl
    · exact (h k (by omega) v).1
    · exact (h k (by omega) v).2

/-- X₀ の転置（定義） -/
noncomputable def X0' : Module.End ℂ Lam := tr (op 2 2 (-1)) fun _ h => lam_op 2 (-1) h

theorem am'_X {A : Fin 3} (hA : A ≠ 2) (k : ℤ) : am' A k * X0' = X0' * am' A k + (if k = 0 then (1 : ℂ) else 0) • (1 : Module.End ℂ Lam) :=
  end_ext fun l v => by
    have := LinearMap.congr_fun (am_X hA (-k)) v
    show l.1 ((op 2 2 (-1) * am A (-k)) v) = l.1 (am A (-k) (op 2 2 (-1) v)) + (if k = 0 then (1 : ℂ) else 0) * l.1 v
    rw [this]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mul_apply, LinearMap.one_apply, map_add, map_smul, smul_eq_mul, neg_eq_zero]

/-- 具体的な二組の振動子（定義） -/
noncomputable def fock : Two Fk Lam where
  a := am 0
  b := am 1
  a' := am' 0
  b' := am' 1
  X' := X0'
  B := Lam.subtype
  ha := am_osc (by decide)
  hb := am_osc (by decide)
  ha' := am'_osc (Or.inl rfl)
  hb' := am'_osc (Or.inr rfl)
  ab := am_ab
  ab' m n := end_ext fun l v => congrArg l.1 (LinearMap.congr_fun (am_ab (-m) (-n)) v).symm
  z0 := by unfold am; rw [if_pos rfl, if_pos rfl]
  aX := am'_X (by decide)
  bX := am'_X (by decide)
  tra _ _ _ := rfl
  trb _ _ _ := rfl

theorem vac_op (A : Fin 3) {k : ℤ} (hk : 1 ≤ k) (v : Fk) : MvPolynomial.lcoeff ℂ 0 (op A A (-k) v) = 0 := by
  unfold op
  rw [if_neg (by omega), if_pos (by omega), LinearMap.mulLeft_apply, MvPolynomial.lcoeff_apply, ← MvPolynomial.constantCoeff_eq, map_mul,
    MvPolynomial.constantCoeff_X, zero_mul]

/-- 真空（左）：定数項をとる汎関数（定義） -/
noncomputable def vac : Lam := ⟨MvPolynomial.lcoeff ℂ 0, 1, fun k hk v => ⟨vac_op 0 hk v, vac_op 1 hk v⟩⟩

theorem vac_one : vac.1 (1 : Fk) = 1 := by
  show MvPolynomial.lcoeff ℂ 0 (1 : Fk) = 1
  rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_zero_one]

/-- 左の真空には、W の零モードと生成部分は 0 -/
theorem Q_vac (γ : ℂ) (y : ℝ) : fock.Q γ y vac = 0 := by
  have hA : ∀ (A : Fin 3) (k : ℕ), 0 ≤ k → am' A (1 + k) vac = 0 := fun A k _ => Subtype.ext (LinearMap.ext fun v => by
    show MvPolynomial.lcoeff ℂ 0 (am A (-(1 + k)) v) = 0
    unfold am
    rw [if_neg (by omega)]
    exact vac_op A (by omega) v)
  have h1 : Af fock.ha' (-y) vac = 0 := (S_sum _ _ (N := 0) (hA 0)).trans (Finset.sum_range_zero _)
  have h2 : Af fock.hb' y vac = 0 := (S_sum _ _ (N := 0) (hA 1)).trans (Finset.sum_range_zero _)
  have h3 : fock.X' vac = 0 := Subtype.ext (LinearMap.ext fun v => vac_op 2 le_rfl v)
  show γ • (fock.X' vac - Af fock.ha' (-y) vac - Af fock.hb' y vac) = 0
  rw [h1, h2, h3, sub_zero, sub_zero, smul_zero]

/-- 右の真空には、消滅部分は 0 -/
theorem P_one (γ : ℂ) (y : ℝ) : fock.P γ y (1 : Fk) = 0 := by
  have hA : ∀ (A : Fin 3) (k : ℕ), 0 ≤ k → am A (1 + k) (1 : Fk) = 0 := fun A k _ => by
    unfold am op
    rw [if_neg (by omega), if_pos (by omega), LinearMap.smul_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero, smul_zero]
  have h1 : Af fock.ha y (1 : Fk) = 0 := (S_sum _ _ (N := 0) (hA 0)).trans (Finset.sum_range_zero _)
  have h2 : Af fock.hb (-y) (1 : Fk) = 0 := (S_sum _ _ (N := 0) (hA 1)).trans (Finset.sum_range_zero _)
  show γ • (Af fock.ha y (1 : Fk) + Af fock.hb (-y) (1 : Fk)) = 0
  rw [h1, h2, add_zero, smul_zero]

/-- P が e を、Q が o を消すとき、:W²: の o と a₋₁b₋₁e の間の行列要素は 2γ²⟨o, e⟩（抽象的な空間で） -/
theorem Two.ww_two_gen {V Λ : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Λ] [Module ℂ Λ] (D : Two V Λ) (γ : ℂ) (y : ℝ) {o : Λ} {e : V}
    (hQ : D.Q γ y o = 0) (hP : D.P γ y e = 0) : D.ww γ y 1 o (D.a (-1) (D.b (-1) e)) = 2 * γ ^ 2 * D.B o e := by
  have ea : ∀ u, D.P γ y (D.a (-1) u) = D.a (-1) (D.P γ y u) + (γ * ex 1 y) • u := fun u => by
    have h0 := D.a_P γ y (-1)
    rw [if_pos (by norm_num), neg_neg] at h0
    have h : D.a (-1) (D.P γ y u) = D.P γ y (D.a (-1) u) + (γ * -ex 1 y) • u := LinearMap.congr_fun h0 u
    rw [h]
    module
  have eb : ∀ u, D.P γ y (D.b (-1) u) = D.b (-1) (D.P γ y u) + (γ * ex (-1) y) • u := fun u => by
    have h0 := D.swap.a_P γ (-y) (-1)
    rw [Two.P_swap, if_pos (by norm_num), neg_neg, ex_neg] at h0
    have h : D.b (-1) (D.P γ y u) = D.P γ y (D.b (-1) u) + (γ * -ex (-1) y) • u := LinearMap.congr_fun h0 u
    rw [h]
    module
  have e1 := ex_inv 1 y
  show W2 D.B (D.P γ y) (D.Q γ y) o _ = _
  unfold W2
  simp only [hQ, ea, eb, hP, map_zero, LinearMap.zero_apply, mul_zero, zero_add, add_zero, map_add, map_smul, smul_add, smul_smul, smul_eq_mul]
  linear_combination 2 * γ ^ 2 * D.B o e * e1

/-- :W²: も 0 でない：真空と a₋₁b₋₁|0⟩ の間の行列要素は 2γ² -/
theorem ww_two (γ : ℂ) (y : ℝ) : fock.ww γ y 1 vac (fock.a (-1) (fock.b (-1) (1 : Fk))) = 2 * γ ^ 2 := by
  have hv : fock.B vac (1 : Fk) = 1 := vac_one
  have h := fock.ww_two_gen γ y (Q_vac γ y) (P_one γ y)
  rw [hv, mul_one] at h
  exact h

/-- 物理の値の自由場：β = −ħ/(16πℓ²)、z = i/(24π)（定義） -/
noncomputable def phys {hb : ℝ} (hh : 0 < hb) {l : ℝ} (_ : l ≠ 0) : Wick TP Fk Lam (-(hb / (16 * Real.pi * l ^ 2))) (Complex.I / (24 * Real.pi)) :=
  fock.wick (Complex.I * (Real.sqrt (hb / (8 * Real.pi * l ^ 2)) : ℝ)) _ _ (by
    have h : (0 : ℝ) ≤ hb / (8 * Real.pi * l ^ 2) := by positivity
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h]
    push_cast
    ring) rfl

theorem beta_ne {hb : ℝ} (hh : 0 < hb) {l : ℝ} (hl : l ≠ 0) : (-(hb / (16 * Real.pi * l ^ 2)) : ℂ) ≠ 0 := by
  have h1 : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  exact neg_ne_zero.mpr (div_ne_zero h1 (mul_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero 2 h3)))

theorem z_ne : (Complex.I / (24 * Real.pi) : ℂ) ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- 真空の期待値は 1（0 でない） -/
theorem phys_ne {hb : ℝ} (hh : 0 < hb) {l : ℝ} (hl : l ≠ 0) (y : ℝ) : (phys hh hl).w 0 y vac 1 = 1 := by
  exact vac_one

/-- :W²: の行列要素の例：−ħ/(4πℓ²)（0 でない） -/
theorem phys_two {hb : ℝ} (hh : 0 < hb) {l : ℝ} (hl : l ≠ 0) (y : ℝ) :
    (phys hh hl).w 1 y vac (fock.a (-1) (fock.b (-1) (1 : Fk))) = -(hb / (4 * Real.pi * l ^ 2)) := by
  have h : (0 : ℝ) ≤ hb / (8 * Real.pi * l ^ 2) := by positivity
  refine (ww_two _ y).trans ?_
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h]
  push_cast
  ring

/-! ### 拘束の代数（仮定なし） -/

section final

open Set

variable {f f1 f2 g g1 g2 ξ ξ1 ξ2 ξ3 η η1 η2 η3 a a1 a2 b b1 b2 : ℝ → ℂ} {hb : ℝ} {l : ℝ}

theorem phys_jp (hh : 0 < hb) (hl : l ≠ 0) (i : Fin 3) (L : Lam) (v : Fk) : Continuous fun y => (phys hh hl).jp i y L v := fock.jw_cont _ i L v

theorem phys_jm (hh : 0 < hb) (hl : l ≠ 0) (i : Fin 3) (L : Lam) (v : Fk) : Continuous fun y => (phys hh hl).jm i y L v := fock.jv_cont _ i L v

/-- g¹、+ の向き：実際の U と自由場で、[H₊[ξ], U[η]] + [U[ξ], H₊[η]] = U[ηξ′ − ξη′] -/
theorem phys_gpp (hh : 0 < hb) (hl : l ≠ 0) (q : ℂ) (hf : Sm f f1 f2) (hg : Continuous g) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (ha : Sm a a1 a2)
    (hb' : Continuous b) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (ShiftRep.hh (Complex.I * hb) f g y / 2, a y + b y) ∈ Om hb) (L : Lam) (v : Fk) :
    Cp (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f f1 g ξ ξ1 ξ2 η L v (a, b)
        - Cp (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f f1 g η η1 η2 ξ L v (a, b)
      = UE (Complex.I * hb) (CU hb l q) (fun i y => (phys hh hl).w i y L v) (fun x => η x * ξ1 x - ξ x * η1 x) f g (a, b) :=
  gpp (phys hh hl) (phys_jp hh hl) hf hg hξ hη ha hb' (om_open hb) (cu_diff hb l q) (z_value hh.ne').2 (cu_weight hl hb q) hm L v

/-- g¹、− の向き -/
theorem phys_gmm (hh : 0 < hb) (hl : l ≠ 0) (q : ℂ) (hf : Continuous f) (hg : Sm g g1 g2) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (ha : Continuous a)
    (hb' : Sm b b1 b2) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (ShiftRep.hh (Complex.I * hb) f g y / 2, a y + b y) ∈ Om hb) (L : Lam) (v : Fk) :
    Cm (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f g g1 ξ ξ1 ξ2 η L v (a, b)
        - Cm (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f g g1 η η1 η2 ξ L v (a, b)
      = UE (Complex.I * hb) (CU hb l q) (fun i y => (phys hh hl).w i y L v) (fun x => η x * ξ1 x - ξ x * η1 x) f g (a, b) :=
  gmm (phys hh hl) (phys_jm hh hl) hf hg hξ hη ha hb' (om_open hb) (cu_diff hb l q) (z_value hh.ne').2 (cu_weight hl hb q) hm L v

/-- g¹、反対の向き：0 -/
theorem phys_gpm (hh : 0 < hb) (hl : l ≠ 0) (q : ℂ) (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (ha : Sm a a1 a2)
    (hb' : Sm b b1 b2) (hm : ∀ y ∈ Icc (0 : ℝ) 1, (ShiftRep.hh (Complex.I * hb) f g y / 2, a y + b y) ∈ Om hb) (L : Lam) (v : Fk) :
    Cp (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f f1 g ξ ξ1 ξ2 η L v (a, b)
        + Cm (phys hh hl) (Complex.I * hb) (Complex.I / hb) (hb / (48 * Real.pi)) (CU hb l q) f g g1 η η1 η2 ξ L v (a, b) = 0 :=
  gpm (phys hh hl) (phys_jp hh hl) (phys_jm hh hl) hf hg hξ hη ha hb' (om_open hb) (cu_diff hb l q) (z_value hh.ne').2 (cu_weight hl hb q) hm L v

/-- g⁰、+ の向き：重力の余分な項と自由場の余分な項は消し合う -/
theorem phys_central (hh : 0 < hb) (hl : l ≠ 0) (hf : Sm f f1 f2) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (ha : Sm a a1 a2) (L : Lam) (v : Fk) :
    G0 (phys hh hl) (Complex.I / hb) (hb / (48 * Real.pi)) f f1 g ξ ξ1 ξ2 η η1 η2 L v (a, b)
        - G0 (phys hh hl) (Complex.I / hb) (hb / (48 * Real.pi)) f f1 g η η1 η2 ξ ξ1 ξ2 L v (a, b)
      = TEq (Complex.I / hb) (hb / (48 * Real.pi)) f f1 g (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (a, b) * (phys hh hl).w 0 0 L v
        + E f g (a, b) * (phys hh hl).w 0 0 L ((phys hh hl).tp (fun x => η x * ξ1 x - ξ x * η1 x) v) :=
  central_cancels (phys hh hl) hf hξ hη ha (z_value hh.ne').1.symm L v

/-- g⁰、− の向き -/
theorem phys_central_minus (hh : 0 < hb) (hl : l ≠ 0) (hg : Sm g g1 g2) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (hb' : Sm b b1 b2) (L : Lam) (v : Fk) :
    G0 (phys hh hl).flip (-(Complex.I / hb)) (hb / (48 * Real.pi)) g g1 f ξ ξ1 ξ2 η η1 η2 L v (b, a)
        - G0 (phys hh hl).flip (-(Complex.I / hb)) (hb / (48 * Real.pi)) g g1 f η η1 η2 ξ ξ1 ξ2 L v (b, a)
      = TEq (-(Complex.I / hb)) (hb / (48 * Real.pi)) g g1 f (fun x => η x * ξ1 x - ξ x * η1 x) (fun x => η x * ξ2 x - ξ x * η2 x)
          (fun x => η1 x * ξ2 x + η x * ξ3 x - (ξ1 x * η2 x + ξ x * η3 x)) (b, a) * (phys hh hl).w 0 0 L v
        + E g f (b, a) * (phys hh hl).w 0 0 L ((phys hh hl).tm (fun x => η x * ξ1 x - ξ x * η1 x) v) :=
  central_minus (phys hh hl) hg hξ hη hb' (z_value hh.ne').1.symm L v

/-- (T₊[ξ] + t₊[ξ])(T₋[η] + t₋[η]) の行列要素（展開した形、定義） -/
noncomputable def Gpm {V Λ : Type} {β z : ℂ} (W : Wick TP V Λ β z) (s μ : ℂ) (f f1 g g1 ξ ξ1 ξ2 η η1 η2 : ℝ → ℂ) (L : Λ) (v : V) (a b : ℝ → ℂ) : ℂ :=
  Tq s μ ξ ξ1 ξ2 (fun φ => TEq (-s) μ g g1 f η η1 η2 φ.swap) (a, b) * W.w 0 0 L v + TEq s μ f f1 g ξ ξ1 ξ2 (a, b) * W.w 0 0 L (W.tm η v)
    + TEq (-s) μ g g1 f η η1 η2 (b, a) * W.w 0 0 L (W.tp ξ v) + E f g (a, b) * W.w 0 0 L (W.tp ξ (W.tm η v))

/-- (T₋[η] + t₋[η])(T₊[ξ] + t₊[ξ]) の行列要素（展開した形、定義） -/
noncomputable def Gmp {V Λ : Type} {β z : ℂ} (W : Wick TP V Λ β z) (s μ : ℂ) (f f1 g g1 ξ ξ1 ξ2 η η1 η2 : ℝ → ℂ) (L : Λ) (v : V) (a b : ℝ → ℂ) : ℂ :=
  Tq (-s) μ η η1 η2 (fun φ => TEq s μ f f1 g ξ ξ1 ξ2 φ.swap) (b, a) * W.w 0 0 L v + TEq (-s) μ g g1 f η η1 η2 (b, a) * W.w 0 0 L (W.tp ξ v)
    + TEq s μ f f1 g ξ ξ1 ξ2 (a, b) * W.w 0 0 L (W.tm η v) + E f g (a, b) * W.w 0 0 L (W.tm η (W.tp ξ v))

/-- g⁰、反対の向き：[T₊[ξ] + t₊[ξ], T₋[η] + t₋[η]] = 0 -/
theorem phys_gpm0 (hh : 0 < hb) (hl : l ≠ 0) (hf : Sm f f1 f2) (hg : Sm g g1 g2) (hξ : TP ξ ξ1 ξ2 ξ3) (hη : TP η η1 η2 η3) (ha : Sm a a1 a2)
    (hb' : Sm b b1 b2) (L : Lam) (v : Fk) :
    Gpm (phys hh hl) (Complex.I / hb) (hb / (48 * Real.pi)) f f1 g g1 ξ ξ1 ξ2 η η1 η2 L v a b
      - Gmp (phys hh hl) (Complex.I / hb) (hb / (48 * Real.pi)) f f1 g g1 ξ ξ1 ξ2 η η1 η2 L v a b = 0 := by
  have h1 := tpmq hf hg hξ.toTst hη.toTst ha hb' (Complex.I / hb) (-(Complex.I / hb)) (hb / (48 * Real.pi))
  have h2 := (phys hh hl).tc ξ η L v
  unfold Gpm Gmp
  rw [h1, h2]
  ring

end final

/-! ### 試験関数の例 -/

theorem evk_one (j : ℕ) (c : ℤ →₀ ℂ) : evk j 1 c = evk j 0 c := by
  have h : ∀ n : ℤ, ex n 1 = ex n 0 := fun n => by
    unfold ex
    rw [show (2 * Real.pi * Complex.I * n * ((1 : ℝ) : ℂ) : ℂ) = n * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp
  unfold evk
  simp only [h]

theorem tp_evk {c : ℤ →₀ ℂ} (h0 : evk 0 0 c = 0) (h1 : evk 1 0 c = 0) : TP (fun x => evk 0 x c) (fun x => evk 1 x c) (fun x => evk 2 x c) (fun x => evk 3 x c) where
  d0 := evk_deriv 0 c
  d1 := evk_deriv 1 c
  d2 := evk_deriv 2 c
  c3 := evk_cont 3 c
  a0 := h0
  b0 := (evk_one 0 c).trans h0
  a1 := h1
  b1 := (evk_one 1 c).trans h1
  trig := ⟨c, fun x => by
    show evk 0 x c = _
    unfold evk
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [pow_zero, one_mul]
    rfl⟩

/-- 1 − cos 2πx は試験関数 -/
theorem tp_cos : ∃ ξ1 ξ2 ξ3 : ℝ → ℂ, TP (fun x => 1 - Complex.cos (2 * Real.pi * x)) ξ1 ξ2 ξ3 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ →₀ ℂ, c = Finsupp.single 0 1 + Finsupp.single 1 (-1 / 2) + Finsupp.single (-1) (-1 / 2) := ⟨_, rfl⟩
  have e : ∀ x : ℝ, evk 0 x c = 1 - Complex.cos (2 * Real.pi * x) := fun x => by
    rw [hc, map_add, map_add, evk_single, evk_single, evk_single, ex_zero, Complex.cos]
    unfold ex
    rw [show (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * x : ℂ) = 2 * Real.pi * x * Complex.I by push_cast; ring,
      show (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * x : ℂ) = -(2 * Real.pi * x) * Complex.I by push_cast; ring]
    ring
  have h := tp_evk (c := c) (by rw [e]; simp) (by
    rw [hc, map_add, map_add, evk_single, evk_single, evk_single]
    simp [ex]
    )
  rw [show (fun x => evk 0 x c) = fun x : ℝ => 1 - Complex.cos (2 * Real.pi * x) from funext e] at h
  exact ⟨_, _, _, h⟩

end CFT.WickF
