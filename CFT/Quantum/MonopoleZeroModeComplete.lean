/-
  鍵 K2（VII.7）：S² の単極子の Dirac 作用素のゼロモードの空間と、その次元（部品 6）。

  `IsZeroMode q ψ`：ψ : ℝ × ℝ → ℂ² が
    帯 0 < θ < π の外で 0（値の約束。帯の上の関数と同一視するため）、帯で微分可能、
    切断の条件 ψ(θ, φ + 2π) = e^{2πi(q+1/2)}ψ(θ, φ)、Dψ = 0、∫₀^{2π}∫₀^π |ψ|² sin θ dθdφ < ∞。
  `zeroModes q` はその全体（ℂ 部分空間）。極での連続性・有界性は仮定しないので、S² 全体のなめらかな切断より広い空間で
  完全性を示すことになり、見つかる解はすべて極までなめらかに延びる（`MonopoleZeroModePoles`）。

  示すこと（ε = ±1 は成分の符号、2εq = N ≥ 0 とする）：
  1. mode i q j（j < N）はゼロモードで、一次独立（`mode_isZeroMode`・`mode_linearIndependent`）。
  2. どのゼロモードもその線形結合（`zeroModes_eq_span`）。符号が逆の成分は 0（`comp_vanish`）。
  3. したがって次元は N = 2|q|（`zeroModes_finrank`）。
-/
import CFT.Quantum.MonopoleZeroModePoles
import CFT.Quantum.MonopoleModeAnalysis

namespace CFT.MonopoleDirac -- VII.7 部品 6

open Real Set MeasureTheory

/-! ### 1. 数え上げ -/

/-- 補題（軽）：成分の番号は 0 か 1 -/
theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 補題（軽）：上の成分の符号 -/
theorem sgn_zero : sgn 0 = 1 := rfl

/-- 補題（軽）：下の成分の符号 -/
theorem sgn_one : sgn 1 = -1 := rfl

/-- 補題（軽）：ほかの成分の符号は逆 -/
theorem sgn_ne {i k : Fin 2} (h : k ≠ i) : sgn k = -sgn i := by
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · exact absurd rfl h
  · rw [sgn_zero, sgn_one]
  · rw [sgn_zero, sgn_one, neg_neg]
  · exact absurd rfl h

/-- 補題（中）：j < N なら |a_j| < εq + 1/2。仮定：2εq = N -/
theorem adm_abs {p : ℝ} {N : ℕ} (hN : 2 * p = N) {j : ℕ} (hj : j < N) : |-p + 1 / 2 + (j : ℝ)| < p + 1 / 2 := by
  have h1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [abs_lt]
  constructor <;> linarith

/-- 補題（中）：m_j ∈ q + 1/2 + ℤ。仮定：2εq = N -/
theorem adm_class {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) (j : ℕ) :
    ∃ k : ℤ, sgn i * (-(sgn i * q) + 1 / 2 + (j : ℝ)) = q + 1 / 2 + k := by
  rcases fin_two_cases i with rfl | rfl
  · refine ⟨(j : ℤ) - N, ?_⟩
    rw [sgn_zero] at hN ⊢
    push_cast
    linarith
  · refine ⟨(N : ℤ) - 1 - j, ?_⟩
    rw [sgn_one] at hN ⊢
    push_cast
    linarith

/-- 補題（重）：|εm| < εq + 1/2 をみたす m ∈ q + 1/2 + ℤ は m_j（j < N）だけ。仮定：2εq = N -/
theorem adm_exists {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) (k : ℤ)
    (h : |sgn i * (q + 1 / 2 + k)| < sgn i * q + 1 / 2) :
    ∃ j : Fin N, sgn i * (q + 1 / 2 + k) = -(sgn i * q) + 1 / 2 + ((j : ℕ) : ℝ) := by
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rcases fin_two_cases i with rfl | rfl
  · rw [sgn_zero] at hN h1 h2 ⊢
    have a1 : -((N : ℤ) : ℝ) - 1 < (k : ℝ) := by
      push_cast
      linarith
    have a2 : (k : ℝ) < 0 := by linarith
    have b1 : -(N : ℤ) - 1 < k := by exact_mod_cast a1
    have b2 : k < 0 := by exact_mod_cast a2
    refine ⟨⟨((N : ℤ) + k).toNat, by omega⟩, ?_⟩
    have c : ((((N : ℤ) + k).toNat : ℕ) : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg (by omega)
    have c' : ((((N : ℤ) + k).toNat : ℕ) : ℝ) = (N : ℝ) + k := by exact_mod_cast c
    show 1 * (q + 1 / 2 + (k : ℝ)) = -(1 * q) + 1 / 2 + ((((N : ℤ) + k).toNat : ℕ) : ℝ)
    rw [c']
    linarith
  · rw [sgn_one] at hN h1 h2 ⊢
    have a1 : (k : ℝ) < ((N : ℤ) : ℝ) := by
      push_cast
      linarith
    have a2 : (-1 : ℝ) < (k : ℝ) := by linarith
    have b1 : k < (N : ℤ) := by exact_mod_cast a1
    have b2 : -1 < k := by exact_mod_cast a2
    refine ⟨⟨((N : ℤ) - 1 - k).toNat, by omega⟩, ?_⟩
    have c : ((((N : ℤ) - 1 - k).toNat : ℕ) : ℤ) = (N : ℤ) - 1 - k := Int.toNat_of_nonneg (by omega)
    have c' : ((((N : ℤ) - 1 - k).toNat : ℕ) : ℝ) = (N : ℝ) - 1 - k := by exact_mod_cast c
    show -1 * (q + 1 / 2 + (k : ℝ)) = -(-1 * q) + 1 / 2 + ((((N : ℤ) - 1 - k).toNat : ℕ) : ℝ)
    rw [c']
    linarith

/-- 補題（中）：2εq = −N ≤ 0 なら、条件をみたす m はない -/
theorem adm_none {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = -(N : ℝ)) (k : ℤ) :
    ¬ |sgn i * (q + 1 / 2 + k)| < sgn i * q + 1 / 2 := by
  intro h
  have h0 := lt_of_le_of_lt (abs_nonneg _) h
  have hN1 : (N : ℝ) < 1 := by linarith
  have hN2 : N < 1 := by exact_mod_cast hN1
  have hN3 : N = 0 := by omega
  rw [hN3, Nat.cast_zero] at hN
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  rcases fin_two_cases i with rfl | rfl
  · rw [sgn_zero] at hN h1 h2
    have a1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have a2 : (k : ℝ) < 0 := by linarith
    have b1 : -1 < k := by exact_mod_cast a1
    have b2 : k < 0 := by exact_mod_cast a2
    omega
  · rw [sgn_one] at hN h1 h2
    have a1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have a2 : (k : ℝ) < 0 := by linarith
    have b1 : -1 < k := by exact_mod_cast a1
    have b2 : k < 0 := by exact_mod_cast a2
    omega

/-! ### 2. ゼロモードの空間 -/

/-- 面積の重みをつけた密度 |ψ|² sin θ（定義） -/
noncomputable def dens (ψ : ℝ × ℝ → Fin 2 → ℂ) (x : ℝ × ℝ) : ℝ := (‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2) * sin x.1

/-- 単極子の Dirac 作用素の L² のゼロモード（定義）。順に：帯の外で 0、帯で微分可能、切断の条件、Dψ = 0、
    一周期の上の ∫|ψ|² sin θ dθdφ が有限 -/
structure IsZeroMode (q : ℝ) (ψ : ℝ × ℝ → Fin 2 → ℂ) : Prop where
  supp : ∀ x : ℝ × ℝ, x.1 ∉ Ioo 0 π → ψ x = 0
  diff : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ ψ x
  sect : ∀ t p : ℝ, t ∈ Ioo 0 π → ψ (t, p + 2 * π) = em (q + 1 / 2) (2 * π) • ψ (t, p)
  eqn : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → diracMonopole q ψ x = 0
  sqint : IntegrableOn (dens ψ) (Ioo 0 π ×ˢ Ioc 0 (2 * π))

/-- 補題（軽）：積分する領域は可測 -/
theorem region_measurable : MeasurableSet (Ioo 0 π ×ˢ Ioc 0 (2 * π) : Set (ℝ × ℝ)) :=
  measurableSet_Ioo.prod measurableSet_Ioc

/-- 補題（軽）：密度は領域で連続 -/
theorem dens_continuousOn {ψ : ℝ × ℝ → Fin 2 → ℂ} (hd : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ ψ x) :
    ContinuousOn (dens ψ) (Ioo 0 π ×ˢ Ioc 0 (2 * π)) := by
  intro x hx
  have c := fun i => continuousAt_pi.1 (hd x hx.1).continuousAt i
  have s : ContinuousAt (fun y : ℝ × ℝ => sin y.1) x := (Real.continuous_sin.comp continuous_fst).continuousAt
  exact ((((c 0).norm.pow 2).add ((c 1).norm.pow 2)).mul s).continuousWithinAt

/-- 補題（軽）：密度は領域で 0 以上 -/
theorem dens_nonneg (ψ : ℝ × ℝ → Fin 2 → ℂ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) : 0 ≤ dens ψ x :=
  mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sin_pos_of_mem_Ioo hx).le

/-- 補題（中）：ゼロモードの和 -/
theorem IsZeroMode.add {q : ℝ} {ψ χ : ℝ × ℝ → Fin 2 → ℂ} (h : IsZeroMode q ψ) (g : IsZeroMode q χ) :
    IsZeroMode q (ψ + χ) := by
  have hd : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ (ψ + χ) x := fun x hx => (h.diff x hx).add (g.diff x hx)
  refine ⟨fun x hx => ?_, hd, fun t p ht => ?_, fun x hx => ?_, ?_⟩
  · show ψ x + χ x = 0
    rw [h.supp x hx, g.supp x hx, add_zero]
  · show ψ (t, p + 2 * π) + χ (t, p + 2 * π) = em (q + 1 / 2) (2 * π) • (ψ (t, p) + χ (t, p))
    rw [h.sect t p ht, g.sect t p ht, smul_add]
  · refine (monopole_eq_zero_iff hx (hd x hx)).2 fun i => ?_
    have a := (monopole_eq_zero_iff hx (h.diff x hx)).1 (h.eqn x hx) i
    have b := (monopole_eq_zero_iff hx (g.diff x hx)).1 (g.eqn x hx) i
    have e : fderiv ℝ (fun y => (ψ + χ) y i) x = fderiv ℝ (fun y => ψ y i) x + fderiv ℝ (fun y => χ y i) x :=
      fderiv_add (differentiableAt_pi.1 (h.diff x hx) i) (differentiableAt_pi.1 (g.diff x hx) i)
    rw [e]
    show opc (sgn i) q x (fderiv ℝ (fun y => ψ y i) x (1, 0) + fderiv ℝ (fun y => χ y i) x (1, 0))
      (fderiv ℝ (fun y => ψ y i) x (0, 1) + fderiv ℝ (fun y => χ y i) x (0, 1)) (ψ x i + χ x i) = 0
    unfold opc opb at a b ⊢
    linear_combination a + b
  · have h1 : Integrable (dens ψ) (volume.restrict (Ioo 0 π ×ˢ Ioc 0 (2 * π))) := h.sqint
    have h2 : Integrable (dens χ) (volume.restrict (Ioo 0 π ×ˢ Ioc 0 (2 * π))) := g.sqint
    refine Integrable.mono' ((h1.add h2).const_mul 2)
      ((dens_continuousOn hd).aestronglyMeasurable region_measurable) ?_
    refine (ae_restrict_iff' region_measurable).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dens_nonneg _ hx.1)]
    have hs := (sin_pos_of_mem_Ioo hx.1).le
    have key : ∀ i, ‖ψ x i + χ x i‖ ^ 2 ≤ 2 * (‖ψ x i‖ ^ 2 + ‖χ x i‖ ^ 2) := by
      intro i
      have k1 : ‖ψ x i + χ x i‖ ^ 2 ≤ (‖ψ x i‖ + ‖χ x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have k2 := sq_nonneg (‖ψ x i‖ - ‖χ x i‖)
      linarith
    have k3 := mul_le_mul_of_nonneg_right (add_le_add (key 0) (key 1)) hs
    show (‖ψ x 0 + χ x 0‖ ^ 2 + ‖ψ x 1 + χ x 1‖ ^ 2) * sin x.1
      ≤ 2 * ((‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2) * sin x.1 + (‖χ x 0‖ ^ 2 + ‖χ x 1‖ ^ 2) * sin x.1)
    linarith

/-- 補題（中）：ゼロモードの定数倍 -/
theorem IsZeroMode.smul {q : ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} (c : ℂ) (h : IsZeroMode q ψ) : IsZeroMode q (c • ψ) := by
  have hd : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ (c • ψ) x := fun x hx => (h.diff x hx).const_smul c
  refine ⟨fun x hx => ?_, hd, fun t p ht => ?_, fun x hx => ?_, ?_⟩
  · show c • ψ x = 0
    rw [h.supp x hx, smul_zero]
  · show c • ψ (t, p + 2 * π) = em (q + 1 / 2) (2 * π) • (c • ψ (t, p))
    rw [h.sect t p ht, smul_comm]
  · refine (monopole_eq_zero_iff hx (hd x hx)).2 fun i => ?_
    have a := (monopole_eq_zero_iff hx (h.diff x hx)).1 (h.eqn x hx) i
    have e : fderiv ℝ (fun y => (c • ψ) y i) x = c • fderiv ℝ (fun y => ψ y i) x :=
      fderiv_const_mul (differentiableAt_pi.1 (h.diff x hx) i) c
    rw [e]
    show opc (sgn i) q x (c * fderiv ℝ (fun y => ψ y i) x (1, 0)) (c * fderiv ℝ (fun y => ψ y i) x (0, 1))
      (c * ψ x i) = 0
    unfold opc opb at a ⊢
    linear_combination c * a
  · have e : dens (c • ψ) = fun x => ‖c‖ ^ 2 * dens ψ x := by
      funext x
      show (‖c * ψ x 0‖ ^ 2 + ‖c * ψ x 1‖ ^ 2) * sin x.1 = ‖c‖ ^ 2 * ((‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2) * sin x.1)
      rw [norm_mul, norm_mul]
      ring1
    have h1 : Integrable (dens ψ) (volume.restrict (Ioo 0 π ×ˢ Ioc 0 (2 * π))) := h.sqint
    rw [e]
    exact h1.const_mul (‖c‖ ^ 2)

/-- 補題（軽）：0 はゼロモードの条件をみたす -/
theorem isZeroMode_zero (q : ℝ) : IsZeroMode q (0 : ℝ × ℝ → Fin 2 → ℂ) := by
  have hd : ∀ x : ℝ × ℝ, DifferentiableAt ℝ (0 : ℝ × ℝ → Fin 2 → ℂ) x := fun x => differentiableAt_const 0
  refine ⟨fun _ _ => rfl, fun x _ => hd x, fun _ _ _ => (smul_zero _).symm, fun x hx => ?_, ?_⟩
  · refine (monopole_eq_zero_iff hx (hd x)).2 fun i => ?_
    have e : fderiv ℝ (fun y : ℝ × ℝ => (0 : ℝ × ℝ → Fin 2 → ℂ) y i) x = 0 := fderiv_const_apply (0 : ℂ)
    rw [e]
    show opc (sgn i) q x 0 0 0 = 0
    unfold opc opb
    ring1
  · have e : dens (0 : ℝ × ℝ → Fin 2 → ℂ) = fun _ => (0 : ℝ) := by
      funext x
      show (‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) * sin x.1 = 0
      rw [norm_zero]
      ring1
    rw [e]
    exact integrableOn_zero

/-- L² のゼロモードの空間（ℂ 部分空間、定義） -/
noncomputable def zeroModes (q : ℝ) : Submodule ℂ (ℝ × ℝ → Fin 2 → ℂ) where
  carrier := {ψ | IsZeroMode q ψ}
  add_mem' := fun ha hb => IsZeroMode.add ha hb
  zero_mem' := isZeroMode_zero q
  smul_mem' := fun c _ h => IsZeroMode.smul c h

/-! ### 3. モードはゼロモード -/

/-- 補題（中）：モードの密度は (tan(θ/2)^a (sin θ)^p)² -/
theorem mode_dens (i : Fin 2) (q : ℝ) (j : ℕ) {x : ℝ × ℝ} (hx : x.1 ∈ Ioo 0 π) :
    dens (mode i q j) x = (tan (x.1 / 2) ^ aexp i q j * sin x.1 ^ (sgn i * q)) ^ 2 := by
  have hs : ‖sol i q j x‖ ^ 2 = prof (aexp i q j) (sgn i * q) x.1 ^ 2 := by
    unfold sol
    rw [norm_mul, em_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hz : ‖(0 : ℂ)‖ ^ 2 = 0 := by
    rw [norm_zero]
    norm_num
  rw [← prof_sq_sin _ _ hx, ← hs]
  unfold dens
  rcases fin_two_cases i with rfl | rfl
  · rw [mode_same 0 q j hx, mode_other (by decide : (1 : Fin 2) ≠ 0), hz, add_zero]
  · rw [mode_same 1 q j hx, mode_other (by decide : (0 : Fin 2) ≠ 1), hz, zero_add]

/-- 定理（重）：j < N = 2εq のモードは L² のゼロモード（実際の微分で Dψ = 0） -/
theorem mode_isZeroMode {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) {j : ℕ} (hj : j < N) :
    IsZeroMode q (mode i q j) := by
  have hd : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 π → DifferentiableAt ℝ (mode i q j) x := fun x hx =>
    (mode_contDiffAt (n := 1) i q j hx).differentiableAt le_rfl
  refine ⟨fun x hx => mode_out i q j hx, hd, fun t p ht => ?_, fun x hx => ?_, ?_⟩
  · funext k
    show mode i q j (t, p + 2 * π) k = em (q + 1 / 2) (2 * π) * mode i q j (t, p) k
    by_cases hk : k = i
    · subst hk
      have ht1 : ((t, p + 2 * π) : ℝ × ℝ).1 ∈ Ioo 0 π := ht
      have ht2 : ((t, p) : ℝ × ℝ).1 ∈ Ioo 0 π := ht
      rw [mode_same k q j ht1, mode_same k q j ht2]
      obtain ⟨l, hl⟩ := adm_class hN j
      have hl' : mexp k q j = q + 1 / 2 + l := hl
      show em (mexp k q j) (p + 2 * π) * ((prof (aexp k q j) (sgn k * q) t : ℝ) : ℂ)
        = em (q + 1 / 2) (2 * π) * (em (mexp k q j) p * ((prof (aexp k q j) (sgn k * q) t : ℝ) : ℂ))
      have e : em (mexp k q j) (2 * π) = em (q + 1 / 2) (2 * π) := by
        rw [hl', em_class]
      rw [em_add_right, e]
      ring1
    · rw [mode_other hk, mode_other hk, mul_zero]
  · refine (monopole_eq_zero_iff hx (hd x hx)).2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      rw [(mode_eventually k q j hx).fderiv_eq, mode_same k q j hx]
      exact sep_opc hx (sgn_mexp k q j)
    · have e : (fun y => mode i q j y k) = fun _ => (0 : ℂ) := funext fun y => mode_other hk q j y
      rw [e, mode_other hk, fderiv_const_apply]
      show opc (sgn k) q x 0 0 0 = 0
      unfold opc opb
      ring1
  · have h1 : IntegrableOn (fun t => (tan (t / 2) ^ aexp i q j * sin t ^ (sgn i * q)) ^ 2) (Ioo 0 π) :=
      (U_sq_integrable_iff _ _).2 (adm_abs hN hj)
    exact (strip_integrable h1).congr_fun (fun x hx => (mode_dens i q j hx.1).symm) region_measurable

/-- 定理（重）：モードは一次独立 -/
theorem mode_linearIndependent (i : Fin 2) (q : ℝ) {N : ℕ} :
    LinearIndependent ℂ fun j : Fin N => mode i q (j : ℕ) := by
  have hm : π / 2 ∈ Ioo 0 π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sgn_sq i
  rw [Fintype.linearIndependent_iff]
  intro c hc j0
  have hz : ∀ p : ℝ, ∑ j : Fin N, (c j * ((prof (aexp i q (j : ℕ)) (sgn i * q) (π / 2) : ℝ) : ℂ))
      * em (mexp i q (j : ℕ)) p = 0 := by
    intro p
    have h1 := congrFun (congrFun hc (π / 2, p)) i
    rw [Finset.sum_apply, Finset.sum_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    show _ = c j * mode i q (j : ℕ) (π / 2, p) i
    have hm' : ((π / 2, p) : ℝ × ℝ).1 ∈ Ioo 0 π := hm
    rw [mode_same i q (j : ℕ) hm']
    show _ = c j * (em (mexp i q (j : ℕ)) p * ((prof (aexp i q (j : ℕ)) (sgn i * q) (π / 2) : ℝ) : ℂ))
    ring1
  have hinj : Function.Injective fun j : Fin N => mexp i q (j : ℕ) := by
    intro a b hab
    have h1 : sgn i * mexp i q (a : ℕ) = sgn i * mexp i q (b : ℕ) := congrArg (fun z => sgn i * z) hab
    rw [sgn_mexp, sgn_mexp] at h1
    unfold aexp at h1
    have h2 : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h2)
  have hk : ∀ a b : Fin N, ∃ k : ℤ, mexp i q (b : ℕ) - mexp i q (a : ℕ) = k := by
    intro a b
    rcases fin_two_cases i with rfl | rfl
    · refine ⟨((b : ℕ) : ℤ) - ((a : ℕ) : ℤ), ?_⟩
      unfold mexp aexp
      rw [sgn_zero]
      push_cast
      ring1
    · refine ⟨((a : ℕ) : ℤ) - ((b : ℕ) : ℤ), ?_⟩
      unfold mexp aexp
      rw [sgn_one]
      push_cast
      ring1
  have h2 : c j0 * ((prof (aexp i q (j0 : ℕ)) (sgn i * q) (π / 2) : ℝ) : ℂ) = 0 :=
    trig_independent (c := fun j : Fin N => c j * ((prof (aexp i q (j : ℕ)) (sgn i * q) (π / 2) : ℝ) : ℂ))
      (μ := fun j : Fin N => mexp i q (j : ℕ)) hk hinj hz j0
  exact (mul_eq_zero.1 h2).resolve_right (Complex.ofReal_ne_zero.2 (prof_pos _ _ hm).ne')

/-! ### 4. 完全性と次元 -/

/-- 補題（中）：ゼロモードの成分は成分の方程式をみたす -/
theorem IsZeroMode.comp {q : ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} (h : IsZeroMode q ψ) (i : Fin 2) :
    ModeEq (sgn i) q fun y => ψ y i :=
  ⟨fun x hx => differentiableAt_pi.1 (h.diff x hx) i,
    fun x hx => (monopole_eq_zero_iff hx (h.diff x hx)).1 (h.eqn x hx) i,
    fun t p ht => congrFun (h.sect t p ht) i⟩

/-- 補題（中）：ゼロモードの成分は二乗可積分 -/
theorem IsZeroMode.comp_sqint {q : ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} (h : IsZeroMode q ψ) (i : Fin 2) :
    IntegrableOn (fun x : ℝ × ℝ => ‖ψ x i‖ ^ 2 * sin x.1) (Ioo 0 π ×ˢ Ioc 0 (2 * π)) := by
  have h1 : Integrable (dens ψ) (volume.restrict (Ioo 0 π ×ˢ Ioc 0 (2 * π))) := h.sqint
  have hc : ContinuousOn (fun x : ℝ × ℝ => ‖ψ x i‖ ^ 2 * sin x.1) (Ioo 0 π ×ˢ Ioc 0 (2 * π)) := by
    intro x hx
    have c := continuousAt_pi.1 (h.diff x hx.1).continuousAt i
    have s : ContinuousAt (fun y : ℝ × ℝ => sin y.1) x := (Real.continuous_sin.comp continuous_fst).continuousAt
    exact ((c.norm.pow 2).mul s).continuousWithinAt
  refine Integrable.mono' h1 (hc.aestronglyMeasurable region_measurable) ?_
  refine (ae_restrict_iff' region_measurable).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hs := (sin_pos_of_mem_Ioo hx.1).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs)]
  have k : ‖ψ x i‖ ^ 2 ≤ ‖ψ x 0‖ ^ 2 + ‖ψ x 1‖ ^ 2 := by
    rcases fin_two_cases i with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right k hs

/-- 定理（重）：2εq = −N ≤ 0 の成分は 0（逆のカイラリティにはゼロモードがない） -/
theorem comp_vanish {q : ℝ} {ψ : ℝ × ℝ → Fin 2 → ℂ} (h : IsZeroMode q ψ) {i : Fin 2} {N : ℕ}
    (hN : 2 * (sgn i * q) = -(N : ℝ)) (x : ℝ × ℝ) : ψ x i = 0 := by
  by_cases hx : x.1 ∈ Ioo 0 π
  · obtain ⟨c, hc⟩ := mode_expansion (N := 0) (h.comp i) (h.comp_sqint i) (sgn_sq i)
      (fun k hk => absurd hk (adm_none hN k)) (fun j => j.elim0) (fun j => j.elim0)
    refine (hc x hx).trans ?_
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  · exact congrFun (h.supp x hx) i

/-- 定理（重）：完全性。2εq = N ≥ 0 なら、ゼロモードの空間は N 個のモードで張られる -/
theorem zeroModes_eq_span {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) :
    zeroModes q = Submodule.span ℂ (Set.range fun j : Fin N => mode i q (j : ℕ)) := by
  apply le_antisymm
  · intro ψ hψ
    have h : IsZeroMode q ψ := hψ
    obtain ⟨c, hc⟩ := mode_expansion (N := N) (h.comp i) (h.comp_sqint i) (sgn_sq i) (adm_exists hN)
      (fun j => adm_class hN (j : ℕ)) (fun j => adm_abs hN j.2)
    have e : ψ = ∑ j : Fin N, c j • mode i q (j : ℕ) := by
      funext x
      funext k
      rw [Finset.sum_apply, Finset.sum_apply]
      by_cases hk : k = i
      · subst hk
        by_cases hx : x.1 ∈ Ioo 0 π
        · refine (hc x hx).trans (Finset.sum_congr rfl fun j _ => ?_)
          show _ = c j * mode k q (j : ℕ) x k
          rw [mode_same k q (j : ℕ) hx]
          rfl
        · rw [h.supp x hx]
          refine (Finset.sum_eq_zero fun j _ => ?_).symm
          show c j * mode k q (j : ℕ) x k = 0
          rw [mode_out k q (j : ℕ) hx]
          exact mul_zero _
      · have hk' : 2 * (sgn k * q) = -(N : ℝ) := by
          rw [sgn_ne hk, ← hN]
          ring1
        rw [comp_vanish h hk' x]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        show c j * mode i q (j : ℕ) x k = 0
        rw [mode_other hk, mul_zero]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mode_isZeroMode hN j.2

/-- 定理（重）：次元は N = 2εq -/
theorem zeroModes_finrank {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) :
    Module.finrank ℂ (zeroModes q) = N := by
  rw [zeroModes_eq_span hN, finrank_span_eq_card (mode_linearIndependent i q), Fintype.card_fin]

/-- 補題（軽）：ゼロモードの空間は有限次元 -/
theorem zeroModes_finite {i : Fin 2} {q : ℝ} {N : ℕ} (hN : 2 * (sgn i * q) = N) : Module.Finite ℂ (zeroModes q) := by
  rw [zeroModes_eq_span hN]
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

end CFT.MonopoleDirac
