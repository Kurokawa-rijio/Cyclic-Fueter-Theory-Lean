/-
  位相空間の関数 b に対応する作用素を、集まった波束にかける（VI.8-B の道具）。

  (T_bψ)(q) = ∫b(q + εy/2, y)ψ(q + εy)dy、b̂(γ) = ∫b((x0, f0), y)e^{i(Py₁ + P′y₂)}dy。
  定理（`op_bound`）：∫|T_bψ − b̂(γ)ψ|² ≤ m²Qε（m は y の範囲の面積、Q は波束の点 γ によらない）。
-/
import CFT.Quantum.PacketPosition
import CFT.Foundations.SquareFubini

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function

/-- 有界で Lipschitz 連続な記号（定義） -/
structure Sym (M L : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) : Prop where
  L0 : 0 ≤ L
  c : Continuous b
  bd : ∀ p, ‖b p‖ ≤ M
  lip : ∀ q q' y, ‖b (q, y) - b (q', y)‖ ≤ L * (|q.1 - q'.1| + |q.2 - q'.2|)

/-- y の範囲（定義） -/
def Box (Y : ℝ) : Set (ℝ × ℝ) := Icc (-Y, -Y) (Y, Y)

theorem Box_abs {Y : ℝ} {y : ℝ × ℝ} (h : y ∈ Box Y) : |y.1| ≤ Y ∧ |y.2| ≤ Y := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨abs_le.2 ⟨h1, h3⟩, abs_le.2 ⟨h2, h4⟩⟩

instance (Y : ℝ) : IsFiniteMeasure (volume.restrict (Box Y)) := ⟨by
  rw [Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top⟩

/-- y の範囲の面積（定義） -/
noncomputable def mB (Y : ℝ) : ℝ := (volume.restrict (Box Y) univ).toReal

/-- 作用素 T_b（定義） -/
noncomputable def opT (ε Y : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (W : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  ∫ y in Box Y, b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * W (q.1 + ε * y.1, q.2 + ε * y.2)

/-- b̂（定義） -/
noncomputable def bh (Y : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (x0 f0 P P' : ℝ) : ℂ := ∫ y in Box Y, b ((x0, f0), y) * cexp (I * (P * y.1 + P' * y.2 : ℝ))

/-- 評価の定数（定義） -/
def Qc (M L Y K K' : ℝ) : ℝ := 2 * L ^ 2 * (4 * (K + K') + 2 * Y ^ 2) + 4 * M ^ 2 * Y ^ 2 * (K + K')

variable {C ε K x0 P : ℝ} {w w1 : ℝ → ℂ} {C' K' f0 P' : ℝ} {u u1 : ℝ → ℂ} {M L Y : ℝ} {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

/-- 差の核（定義） -/
noncomputable def ker (ε x0 f0 P P' : ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (w u : ℝ → ℂ) (y q : ℝ × ℝ) : ℂ :=
  b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * (w (q.1 + ε * y.1) * u (q.2 + ε * y.2))
    - b ((x0, f0), y) * cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2)

theorem ker_cont (hb : Sym M L b) (cw : Continuous w) (cu : Continuous u) : Continuous (uncurry (ker ε x0 f0 P P' b w u)) := by
  have := hb.c
  unfold ker
  simp only [uncurry_def]
  fun_prop

/-- 補題（中）：e^{−|x|} の平行移動 -/
theorem Loc.sh_le (h : Loc C ε K x0 P w w1) (x a : ℝ) : ‖w (x + a)‖ ≤ C * (Real.exp |a| * Real.exp (-|x|)) := by
  refine (h.b0 _).trans (mul_le_mul_of_nonneg_left ?_ h.C0)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := abs_sub_abs_le_abs_sub x (-a)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

theorem ker_le (hb : Sym M L b) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (y q : ℝ × ℝ) :
    ‖ker ε x0 f0 P P' b w u y q‖ ≤ 2 * M * (C * C') * (Real.exp |ε * y.1| * Real.exp |ε * y.2|) * (Real.exp (-|q.1|) * Real.exp (-|q.2|)) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd ((x0, f0), y))
  have n1 : ‖cexp (I * (P * y.1 + P' * y.2 : ℝ))‖ = 1 := by rw [Complex.norm_eq_abs, mul_comm, abs_exp_ofReal_mul_I]
  unfold ker
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n1, mul_one]
  have C0 := h.C0
  have C0' := h'.C0
  have a1 := mul_le_mul (h.sh_le q.1 (ε * y.1)) (h'.sh_le q.2 (ε * y.2)) (norm_nonneg _) (by positivity)
  have a2 := mul_le_mul (h.b0 q.1) (h'.b0 q.2) (norm_nonneg _) (by positivity)
  have e1 : 1 ≤ Real.exp |ε * y.1| := Real.one_le_exp (abs_nonneg _)
  have e2 : 1 ≤ Real.exp |ε * y.2| := Real.one_le_exp (abs_nonneg _)
  have e3 : 1 ≤ Real.exp |ε * y.1| * Real.exp |ε * y.2| := one_le_mul_of_one_le_of_one_le e1 e2
  have c1 := mul_le_mul (hb.bd ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y)) a1 (by positivity) M0
  have c2 := mul_le_mul (hb.bd ((x0, f0), y)) a2 (by positivity) M0
  have c3 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ M * (C * Real.exp (-|q.1|) * (C' * Real.exp (-|q.2|))))
  linarith

/-- 補題（中）：核の 2 乗の可積分性 -/
theorem ker_int (hb : Sym M L b) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) :
    Integrable (uncurry fun y q => ‖ker ε x0 f0 P P' b w u y q‖ ^ 2) ((volume.restrict (Box Y)).prod volume) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hb.bd 0)
  have C0 := h.C0
  have C0' := h'.C0
  have i1 : Integrable (fun y : ℝ × ℝ => (2 * M * (C * C') * (Real.exp |ε * y.1| * Real.exp |ε * y.2|)) ^ 2) (volume.restrict (Box Y)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  have i2 : Integrable fun q : ℝ × ℝ => Real.exp (-|q.1|) * Real.exp (-|q.2|) := CFT.ModEnergy.exp_abs_int.prod_mul CFT.ModEnergy.exp_abs_int
  refine Integrable.mono' (i1.prod_mul i2) ((ker_cont hb h.cont h'.cont).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  obtain ⟨y, q⟩ := z
  show ‖‖ker ε x0 f0 P P' b w u y q‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]
  have k := pow_le_pow_left₀ (norm_nonneg _) (ker_le hb h h' y q) 2
  have e1 : Real.exp (-|q.1|) * Real.exp (-|q.2|) ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith [abs_nonneg q.1, abs_nonneg q.2])
  have e0 : 0 ≤ Real.exp (-|q.1|) * Real.exp (-|q.2|) := by positivity
  rw [mul_pow] at k
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  nlinarith

/-- 定理（重）：核の、y ごとの 2 乗の積分 -/
theorem ker_sq (hb : Sym M L b) (hε : 0 < ε) (h1 : ε ≤ 1) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    {y : ℝ × ℝ} (hy : y ∈ Box Y) : ∫ q, ‖ker ε x0 f0 P P' b w u y q‖ ^ 2 ≤ Qc M L Y K K' * ε := by
  obtain ⟨by1, by2⟩ := Box_abs hy
  have s1 : y.1 ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.1 by1).1 (abs_le.1 by1).2
  have s2 : y.2 ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.1 by2).1 (abs_le.1 by2).2
  obtain ⟨iS, bS⟩ := shift2 h h' y.1 y.2
  obtain ⟨iP, bP⟩ := pos2 h h' y.1 y.2
  have iN : Integrable fun q : ℝ × ℝ => ‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2 :=
    (h.int0.comp_add_right (ε * y.1)).prod_mul (h'.int0.comp_add_right (ε * y.2))
  have bN : ∫ q : ℝ × ℝ, ‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2 ≤ 1 := by
    have v : ∫ q : ℝ × ℝ, ‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2 = (∫ x, ‖w (x + ε * y.1)‖ ^ 2) * ∫ f, ‖u (f + ε * y.2)‖ ^ 2 :=
      integral_prod_mul (fun x => ‖w (x + ε * y.1)‖ ^ 2) fun f => ‖u (f + ε * y.2)‖ ^ 2
    rw [v, integral_add_right_eq_self (fun x => ‖w x‖ ^ 2), integral_add_right_eq_self (fun x => ‖u x‖ ^ 2)]
    exact mul_le_one₀ h.m0 (integral_nonneg fun x => sq_nonneg _) h'.m0
  have le : ∀ q : ℝ × ℝ, ‖ker ε x0 f0 P P' b w u y q‖ ^ 2
      ≤ 8 * L ^ 2 * (((q.1 + ε * y.1 - x0) ^ 2 + (q.2 + ε * y.2 - f0) ^ 2) * ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2)‖ ^ 2)
        + 4 * L ^ 2 * (ε ^ 2 * Y ^ 2) * (‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2)
        + 2 * M ^ 2 * ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2) - cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2 := fun q => by
    set W := w (q.1 + ε * y.1) * u (q.2 + ε * y.2) with hW
    have eW : ‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2 = ‖W‖ ^ 2 := by rw [hW, norm_mul, mul_pow]
    set S := W - cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2) with hS
    have e : ker ε x0 f0 P P' b w u y q = (b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) - b ((x0, f0), y)) * W + b ((x0, f0), y) * S := by
      unfold ker; rw [hS, ← hW]; ring
    have l := hb.lip (q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2) (x0, f0) y
    have m := hb.bd ((x0, f0), y)
    simp only at l
    have l2 := pow_le_pow_left₀ (norm_nonneg _) l 2
    have m2 := pow_le_pow_left₀ (norm_nonneg _) m 2
    have g : (|q.1 + ε / 2 * y.1 - x0| + |q.2 + ε / 2 * y.2 - f0|) ^ 2 ≤ 4 * ((q.1 + ε * y.1 - x0) ^ 2 + (q.2 + ε * y.2 - f0) ^ 2) + 2 * (ε ^ 2 * Y ^ 2) := by
      have g1 : (|q.1 + ε / 2 * y.1 - x0| + |q.2 + ε / 2 * y.2 - f0|) ^ 2 ≤ 2 * ((q.1 + ε / 2 * y.1 - x0) ^ 2 + (q.2 + ε / 2 * y.2 - f0) ^ 2) := by
        rw [← _root_.sq_abs (q.1 + ε / 2 * y.1 - x0), ← _root_.sq_abs (q.2 + ε / 2 * y.2 - f0)]
        nlinarith [sq_nonneg (|q.1 + ε / 2 * y.1 - x0| - |q.2 + ε / 2 * y.2 - f0|)]
      have g2 : (q.1 + ε / 2 * y.1 - x0) ^ 2 ≤ 2 * (q.1 + ε * y.1 - x0) ^ 2 + ε ^ 2 * y.1 ^ 2 / 2 := by nlinarith [sq_nonneg (q.1 + ε * y.1 - x0 + ε / 2 * y.1)]
      have g3 : (q.2 + ε / 2 * y.2 - f0) ^ 2 ≤ 2 * (q.2 + ε * y.2 - f0) ^ 2 + ε ^ 2 * y.2 ^ 2 / 2 := by nlinarith [sq_nonneg (q.2 + ε * y.2 - f0 + ε / 2 * y.2)]
      have g4 := mul_le_mul_of_nonneg_left s1 (sq_nonneg ε)
      have g5 := mul_le_mul_of_nonneg_left s2 (sq_nonneg ε)
      linarith
    rw [e, eW]
    have t := norm_add_le ((b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) - b ((x0, f0), y)) * W) (b ((x0, f0), y) * S)
    rw [norm_mul, norm_mul] at t
    set β := ‖b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) - b ((x0, f0), y)‖
    have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    refine t2.trans ?_
    have t3 : (β * ‖W‖ + ‖b ((x0, f0), y)‖ * ‖S‖) ^ 2 ≤ 2 * (β ^ 2 * ‖W‖ ^ 2) + 2 * (‖b ((x0, f0), y)‖ ^ 2 * ‖S‖ ^ 2) := by
      nlinarith [sq_nonneg (β * ‖W‖ - ‖b ((x0, f0), y)‖ * ‖S‖)]
    have t4 : β ^ 2 ≤ L ^ 2 * (4 * ((q.1 + ε * y.1 - x0) ^ 2 + (q.2 + ε * y.2 - f0) ^ 2) + 2 * (ε ^ 2 * Y ^ 2)) := by
      refine l2.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left g (sq_nonneg _)
    have t5 := mul_le_mul_of_nonneg_right t4 (sq_nonneg ‖W‖)
    have t6 := mul_le_mul_of_nonneg_right m2 (sq_nonneg ‖S‖)
    linarith
  have j1 := iP.const_mul (8 * L ^ 2)
  have j2 := iN.const_mul (4 * L ^ 2 * (ε ^ 2 * Y ^ 2))
  have j3 := iS.const_mul (2 * M ^ 2)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _) ((j1.add j2).add j3) (Eventually.of_forall le)).trans ?_
  have v : ∫ q : ℝ × ℝ, (((fun q : ℝ × ℝ => 8 * L ^ 2 * (((q.1 + ε * y.1 - x0) ^ 2 + (q.2 + ε * y.2 - f0) ^ 2) * ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2)‖ ^ 2))
      + fun q : ℝ × ℝ => 4 * L ^ 2 * (ε ^ 2 * Y ^ 2) * (‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2))
      + fun q : ℝ × ℝ => 2 * M ^ 2 * ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2) - cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2) q
      = 8 * L ^ 2 * (∫ q : ℝ × ℝ, ((q.1 + ε * y.1 - x0) ^ 2 + (q.2 + ε * y.2 - f0) ^ 2) * ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2)‖ ^ 2)
        + 4 * L ^ 2 * (ε ^ 2 * Y ^ 2) * (∫ q : ℝ × ℝ, ‖w (q.1 + ε * y.1)‖ ^ 2 * ‖u (q.2 + ε * y.2)‖ ^ 2)
        + 2 * M ^ 2 * ∫ q : ℝ × ℝ, ‖w (q.1 + ε * y.1) * u (q.2 + ε * y.2) - cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2)‖ ^ 2 := by
    rw [integral_add' (j1.add j2) j3, integral_add' j1 j2, integral_mul_left, integral_mul_left, integral_mul_left]
  refine (le_of_eq v).trans ?_
  have r1 := mul_le_mul_of_nonneg_left bP (by positivity : 0 ≤ 8 * L ^ 2)
  have r2 := mul_le_mul_of_nonneg_left bN (by positivity : 0 ≤ 4 * L ^ 2 * (ε ^ 2 * Y ^ 2))
  have r3 := mul_le_mul_of_nonneg_left bS (by positivity : 0 ≤ 2 * M ^ 2)
  have r4 := mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ 4 * M ^ 2 * (K * ε))
  have r5 := mul_le_mul_of_nonneg_right s2 (by positivity : 0 ≤ 4 * M ^ 2 * (K' * ε))
  have r6 := mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ ε) (by positivity : 0 ≤ 4 * L ^ 2 * Y ^ 2)
  unfold Qc
  linarith

/-- 定理（重・主）：T_bψ はほぼ b̂(γ)ψ -/
theorem op_bound (hb : Sym M L b) (hε : 0 < ε) (h1 : ε ≤ 1) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    ∫ q : ℝ × ℝ, ‖opT ε Y b (fun q => w q.1 * u q.2) q - bh Y b x0 f0 P P' * (w q.1 * u q.2)‖ ^ 2 ≤ mB Y ^ 2 * (Qc M L Y K K' * ε) := by
  have ck := ker_cont (ε := ε) (x0 := x0) (f0 := f0) (P := P) (P' := P') hb h.cont h'.cont
  have cq : ∀ q, Continuous fun y => ker ε x0 f0 P P' b w u y q := fun q => ck.comp (continuous_id.prod_mk continuous_const)
  have k := (CFT.Superpose.cs_fubini ck.stronglyMeasurable (ker_int (Y := Y) hb h h')
    (fun q => (cq q).norm.continuousOn.integrableOn_compact isCompact_Icc) (fun q => ((cq q).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ker_sq (Y := Y) hb hε h1 h h' hK hK' hy)).2
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun q => ?_))) k
  have cb := hb.c
  have cw := h.cont
  have cu := h'.cont
  have i1 : Integrable (fun y : ℝ × ℝ => b ((q.1 + ε / 2 * y.1, q.2 + ε / 2 * y.2), y) * (w (q.1 + ε * y.1) * u (q.2 + ε * y.2))) (volume.restrict (Box Y)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  have i2 : Integrable (fun y : ℝ × ℝ => b ((x0, f0), y) * cexp (I * (P * y.1 + P' * y.2 : ℝ)) * (w q.1 * u q.2)) (volume.restrict (Box Y)) :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  have e : opT ε Y b (fun q => w q.1 * u q.2) q - bh Y b x0 f0 P P' * (w q.1 * u q.2) = ∫ y in Box Y, ker ε x0 f0 P P' b w u y q := by
    unfold opT bh ker
    rw [integral_sub i1 i2, integral_mul_right]
  show ‖_‖ ^ 2 = _
  rw [e]

end CFT.WavePacket
