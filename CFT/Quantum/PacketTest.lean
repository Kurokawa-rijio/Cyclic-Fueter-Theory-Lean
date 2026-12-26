/-
  試験関数 b ∈ C_c^∞((x > 0) × ℝ²) は、VI.8-B の記号の条件をみたす（VI.8-B の道具）。

  有界・Lipschitz 連続で（`test_sym`）、x ≥ x0 > 0、y ∈ Box Y の外で 0（`test_supp`）。b̂ は `bh` と一致する（`hat_bh`）。
-/
import CFT.Quantum.PacketLimit
import CFT.Quantum.PacketOrbit

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy CFT.Semiclassical

variable {b : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

/-- x > 0 の領域（定義） -/
def Opos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)

theorem Opos_open : IsOpen Opos := isOpen_Ioi.prod isOpen_univ

/-- 定理（中）：有界で Lipschitz 連続 -/
theorem test_sym {O : Set (ℝ × ℝ)} (h : Test O b) : ∃ M L : ℝ, Sym M L b := by
  have c1 : ContDiff ℝ 1 b := by exact_mod_cast h.smooth 1
  obtain ⟨M, hM⟩ := h.cpt.exists_bound_of_continuous c1.continuous
  obtain ⟨L, hL⟩ := c1.lipschitzWith_of_hasCompactSupport h.cpt le_rfl
  refine ⟨M, L, L.2, c1.continuous, hM, fun q q' y => ?_⟩
  have k := hL.dist_le_mul (q, y) (q', y)
  rw [dist_eq_norm] at k
  refine k.trans (mul_le_mul_of_nonneg_left ?_ L.2)
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- 定理（中）：台 -/
theorem test_supp (h : Test Opos b) : ∃ Y x0 : ℝ, Supp Y x0 b := by
  have K : IsCompact (tsupport b) := h.cpt
  have z : ∀ p, p ∉ tsupport b → b p = 0 := fun p hp => image_eq_zero_of_nmem_tsupport hp
  obtain ⟨Y1, h1⟩ := K.exists_bound_of_continuousOn (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) (by fun_prop)
  obtain ⟨Y2, h2⟩ := K.exists_bound_of_continuousOn (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) (by fun_prop)
  have hy : ∀ q y, y ∉ Box (max Y1 Y2) → b (q, y) = 0 := fun q y hy => by
    refine z _ fun hp => hy ?_
    have a1 := abs_le.1 ((h1 _ hp).trans (le_max_left Y1 Y2))
    have a2 := abs_le.1 ((h2 _ hp).trans (le_max_right Y1 Y2))
    exact ⟨⟨a1.1, a2.1⟩, a1.2, a2.2⟩
  rcases (tsupport b).eq_empty_or_nonempty with e | e
  · exact ⟨max Y1 Y2, 1, hy, fun q y _ => z _ (by rw [e]; exact not_mem_empty _), one_pos⟩
  · obtain ⟨p0, hp0, hm⟩ := K.exists_isMinOn e (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) (by fun_prop)
    have hpos : 0 < p0.1.1 := (h.sub hp0).1.1
    refine ⟨max Y1 Y2, p0.1.1, hy, fun q y hq => z _ fun hp => ?_, hpos⟩
    have := hm hp
    simp only [mem_setOf_eq] at this
    linarith

/-- 補題（中）：b̂ は `bh` と同じ -/
theorem hat_bh {Y x0 : ℝ} (hs : Supp Y x0 b) (q : ℝ × ℝ) (P : ℝ × ℝ →L[ℝ] ℝ) : hat volume b q P = bh Y b q.1 q.2 (P (1, 0)) (P (0, 1)) := by
  unfold hat bh
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Box Y) fun y hy => by rw [hs.y _ _ hy, zero_mul]]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : P y = P (1, 0) * y.1 + P (0, 1) * y.2 := by
    have : y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [e, Prod.mk.eta]

/-- 定理（中・主）：軌道に沿った積分の書き換え -/
theorem bo_hat {Y x0 R η0 : ℝ} (hs : Supp Y x0 b) {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (hx : ∀ η, (q η).1 = R * Real.cos (η - η0))
    (hP : ∀ η, P η (1, 0) = R * Real.sin (η - η0)) :
    ∫ η, bo' R Y b (fun η => (q (η0 - η)).2) (fun η => P (η0 - η) (0, 1)) η ∂nu0 = ∫ η in (η0 - Real.pi / 2)..(η0 + Real.pi / 2), hat volume b (q η) (P η) := by
  have hp := Real.pi_pos
  have e : ∀ η, bo R Y b (fun η => (q (η0 - η)).2) (fun η => P (η0 - η) (0, 1)) η = hat volume b (q (η0 - η)) (P (η0 - η)) := fun η => by
    rw [hat_bh hs, hx, hP]
    unfold bo
    rw [show η0 - η - η0 = -η by ring, Real.cos_neg, Real.sin_neg, mul_neg]
  have sub : {η : ℝ | |η| ≤ Real.pi / 2} ∩ Ioc (-Real.pi) Real.pi = Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    ext η
    simp only [mem_inter_iff, mem_setOf_eq, abs_le, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1], by linarith [h.2]⟩
  unfold bo' nu0
  rw [integral_indicator hset, Measure.restrict_restrict hset, sub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun η => hat volume b (q η) (P η)), sub_neg_eq_add]

end CFT.WavePacket

