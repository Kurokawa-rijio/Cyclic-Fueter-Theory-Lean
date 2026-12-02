import CFT.Foundations.GoursatExistence

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第11段 (E2-2c-11) (2026-11-23 日中): (u, v) 依存の `goursat_exists` の一般化。

  `CFT.Goursat.goursat_exists` (4-9) は右辺 F が (u, v) に依らない自律系を
  仮定する。微分した系 E2-2c-5/6 の係数は背景場 (r, W, Ω) を通して (u, v)
  に依存するため、そのままでは適用できない。この段では存在定理の
  (u, v) 依存への一般化を証明する。右辺は 5 つ組
    F i (u, v, U, ∂_u U, ∂_v U)
  の形で与え、仮定は (i) (u, v) を固定して (U, ∂_u U, ∂_v U) について
  大域的にリプシッツ (定数 L、(u, v) について一様)、(ii) 5 変数について
  同時連続、の二つ。

  証明は `goursat_exists` の不動点論証をそのまま使う。縮小性の評価は各点
  (u, v) でのリプシッツ評価だけを使うので、(u, v) 依存でも変わらない。
  変わるのは右辺の連続性だけで、ここでは `cont_of_lip` の代わりに F の
  同時連続性 `hFcont` から `GofUV_cont` で取る (微分した系への適用で
  要るのは、係数が (u, v) について連続なこと — 背景場が C² なので
  係数の連続性は E2-2c-12 で示す)。

  この段で閉じたのは存在定理の一般化そのもの:
  (a) 右辺の連続性 (GofUV_cont)。[PROVED]
  (b) 存在定理 `goursat_exists_uv`。[PROVED]
  残り: 具体形への適用 (係数の連続性とリプシッツ評価の組立て、E2-2c-12)、
  特性データの C¹ 性、適用と同一視による C² 性の導出、内部での D̃ < 0 の
  符号の解析的な証明。
-/

open Real Set
open CFT.Goursat

namespace CFT.E2

/-- (u, v) 依存の右辺を点の関数として: F i (u, v, U, ∂_u U, ∂_v U)。 -/
noncomputable def GofUV {n : ℕ}
    (F : Fin n → (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (φ ψ φ' ψ' : Fin n → ℝ → ℝ) (w : Fin n → ℝ → ℝ → ℝ) (i : Fin n) (q : ℝ × ℝ) : ℝ :=
  F i (q.1, q.2, fun j => Uof φ ψ w j q.1 q.2, fun j => Uuof φ' w j q.1 q.2,
    fun j => Uvof ψ' w j q.1 q.2)

/-- GofUV の連続性: F の同時連続性と Uof/Uuof/Uvof の連続性から。 -/
theorem GofUV_cont {n : ℕ}
    {F : Fin n → (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ}
    (hFcont : ∀ i, Continuous (F i))
    (φ ψ φ' ψ' : Fin n → ℝ → ℝ) {w : Fin n → ℝ → ℝ → ℝ}
    (hC2 : ∀ j, GlobalC2 (Uof φ ψ w j) (Uuof φ' w j) (Uvof ψ' w j) (w j))
    (i : Fin n) :
    Continuous (GofUV F φ ψ φ' ψ' w i) := by
  have htuple : Continuous fun q : ℝ × ℝ =>
      (q.1, q.2, fun j => Uof φ ψ w j q.1 q.2, fun j => Uuof φ' w j q.1 q.2,
        fun j => Uvof ψ' w j q.1 q.2) := by
    apply Continuous.prod_mk continuous_fst
    apply Continuous.prod_mk continuous_snd
    apply Continuous.prod_mk (continuous_pi fun j => (hC2 j).cont)
    exact Continuous.prod_mk (continuous_pi fun j => (hC2 j).cont_u)
      (continuous_pi fun j => (hC2 j).cont_v)
  show Continuous fun q : ℝ × ℝ => F i (q.1, q.2, fun j => Uof φ ψ w j q.1 q.2,
    fun j => Uuof φ' w j q.1 q.2, fun j => Uvof ψ' w j q.1 q.2)
  exact (hFcont i).comp htuple

/-- 特性初期値問題(Goursat 問題)の存在 (u, v) 依存版:
F が (u, v) を固定して (U, ∂_u U, ∂_v U) について大域的にリプシッツで、
(u, v, U, ∂_u U, ∂_v U) について連続なら、長方形 [0,a]×[0,b] の上で
∂_u∂_v U = F(u, v, U, ∂_u U, ∂_v U)、U(u,0) = φ(u)、U(0,v) = ψ(v) の解がある。
解は平面全体で C² 級に定義され、方程式は長方形の上でみたす。
証明は `CFT.Goursat.goursat_exists` (4-9) と同じ不動点論証:
縮小性の評価は各点 (u, v) でのリプシッツ評価だけを使い、
右辺の連続性だけが (u, v) 依存の場合に `cont_of_lip` の代わりに
F の同時連続性 `hFcont` から取る。 -/
theorem goursat_exists_uv {n : ℕ} {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (F : Fin n → (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (hF : ∀ i u v x1 y1 z1 x2 y2 z2,
      |F i (u, v, x1, y1, z1) - F i (u, v, x2, y2, z2)|
        ≤ L * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|))
    (hFcont : ∀ i, Continuous (F i))
    (φ ψ φ' ψ' : Fin n → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hψ : ∀ i x, HasDerivAt (ψ i) (ψ' i x) x)
    (hφc : ∀ i, Continuous (φ' i)) (hψc : ∀ i, Continuous (ψ' i))
    (h00 : ∀ i, φ i 0 = ψ i 0) :
    ∃ U Uu Uv Uuv : Fin n → ℝ → ℝ → ℝ,
      (∀ i, GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i u, U i u 0 = φ i u) ∧ (∀ i v, U i 0 v = ψ i v)
      ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        Uuv i u v = F i (u, v, fun j => U j u v, fun j => Uu j u v, fun j => Uv j u v) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 6 * L * n + 1 := ⟨_, rfl⟩
  have hLn : 0 ≤ L * n := mul_nonneg hL (Nat.cast_nonneg n)
  have hlam1 : 1 ≤ lam := by rw [hlam]; nlinarith
  have hl : 0 < lam := by linarith
  have hw : ∀ (z : Fin n → C(Rect a b, ℝ)) i, Continuous (Function.uncurry (wz ha hb lam z i)) :=
    fun z i => wz_cont ha hb lam z i
  have hC2 : ∀ (z : Fin n → C(Rect a b, ℝ)) i,
      GlobalC2 (Uof φ ψ (wz ha hb lam z) i) (Uuof φ' (wz ha hb lam z) i)
        (Uvof ψ' (wz ha hb lam z) i) (wz ha hb lam z i) :=
    fun z i => Uof_C2 hφ hψ hφc hψc (hw z i)
  have hG : ∀ (z : Fin n → C(Rect a b, ℝ)) i, Continuous (GofUV F φ ψ φ' ψ' (wz ha hb lam z) i) :=
    fun z i => GofUV_cont hFcont φ ψ φ' ψ' (fun j => hC2 z j) i
  have h1 : Continuous fun p : Rect a b => ((p.1 : ℝ), (p.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prod_mk (continuous_subtype_val.comp continuous_snd)
  let T : (Fin n → C(Rect a b, ℝ)) → (Fin n → C(Rect a b, ℝ)) := fun z i =>
    ⟨fun p => exp (-(lam * ((p.1 : ℝ) + (p.2 : ℝ))))
        * GofUV F φ ψ φ' ψ' (wz ha hb lam z) i ((p.1 : ℝ), (p.2 : ℝ)),
      (Real.continuous_exp.comp (continuous_const.mul (h1.fst.add h1.snd)).neg).mul
        ((hG z i).comp h1)⟩
  -- 縮小性
  have hTlip : ∀ z1 z2, dist (T z1) (T z2) ≤ 2⁻¹ * dist z1 z2 := by
    intro z1 z2
    rw [dist_eq_norm, dist_eq_norm]
    have hδ0 : 0 ≤ ‖z1 - z2‖ := norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun p => ?_)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    rw [Pi.sub_apply, ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hD : ∀ j t s, |wz ha hb lam z1 j t s - wz ha hb lam z2 j t s|
        ≤ ‖z1 - z2‖ * exp (lam * (t + s)) := by
      intro j t s
      have e : wz ha hb lam z1 j t s - wz ha hb lam z2 j t s
          = exp (lam * (t + s)) * ((z1 - z2) j (projIcc 0 a ha t, projIcc 0 b hb s)) := by
        simp only [wz, extR, Pi.sub_apply, ContinuousMap.sub_apply]
        ring
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc |(z1 - z2) j (projIcc 0 a ha t, projIcc 0 b hb s)| ≤ ‖(z1 - z2) j‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousMap.norm_coe_le_norm _ _
        _ ≤ ‖z1 - z2‖ := norm_le_pi_norm (z1 - z2) j
    have hB : ∀ j, |Uof φ ψ (wz ha hb lam z1) j u v - Uof φ ψ (wz ha hb lam z2) j u v|
        + |Uuof φ' (wz ha hb lam z1) j u v - Uuof φ' (wz ha hb lam z2) j u v|
        + |Uvof ψ' (wz ha hb lam z1) j u v - Uvof ψ' (wz ha hb lam z2) j u v|
        ≤ 3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam) := by
      intro j
      have hDc : Continuous (Function.uncurry
          (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s)) :=
        (hw z1 j).sub (hw z2 j)
      have e1 : Uof φ ψ (wz ha hb lam z1) j u v - Uof φ ψ (wz ha hb lam z2) j u v
          = primUV (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s) u v := by
        rw [← primUV_sub (hw z1 j) (hw z2 j)]
        simp only [Uof]
        ring
      have e2 : Uuof φ' (wz ha hb lam z1) j u v - Uuof φ' (wz ha hb lam z2) j u v
          = primV (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s) u v := by
        rw [← primV_sub (hw z1 j) (hw z2 j)]
        simp only [Uuof]
        ring
      have e3 : Uvof ψ' (wz ha hb lam z1) j u v - Uvof ψ' (wz ha hb lam z2) j u v
          = primU (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s) u v := by
        rw [← primU_sub (hw z1 j) (hw z2 j)]
        simp only [Uvof]
        ring
      have b1 := primUV_bound (f := (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s)) hl hδ0 hu.1 hv.1 hDc (fun t _ s _ => hD j t s)
      have b2 := primV_bound (f := (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s)) (u := u) hl hδ0 hv.1 (slice_v hDc u)
        (fun s _ => hD j u s)
      have b3 := primU_bound (f := (fun t s => wz ha hb lam z1 j t s - wz ha hb lam z2 j t s)) (v := v) hl hδ0 hu.1 (slice_u hDc v)
        (fun t _ => hD j t v)
      have hq : 0 ≤ ‖z1 - z2‖ * exp (lam * (u + v)) / lam := by positivity
      have b1' : ‖z1 - z2‖ * exp (lam * (u + v)) / lam / lam
          ≤ ‖z1 - z2‖ * exp (lam * (u + v)) / lam := div_le_self hq hlam1
      rw [e1, e2, e3]
      linarith
    have hsum : ∑ j, (|Uof φ ψ (wz ha hb lam z1) j u v - Uof φ ψ (wz ha hb lam z2) j u v|
        + |Uuof φ' (wz ha hb lam z1) j u v - Uuof φ' (wz ha hb lam z2) j u v|
        + |Uvof ψ' (wz ha hb lam z1) j u v - Uvof ψ' (wz ha hb lam z2) j u v|)
        ≤ n * (3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam)) := by
      calc _ ≤ ∑ _j : Fin n, 3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam) :=
            Finset.sum_le_sum (fun j _ => hB j)
        _ = n * (3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hGd : |GofUV F φ ψ φ' ψ' (wz ha hb lam z1) i (u, v) - GofUV F φ ψ φ' ψ' (wz ha hb lam z2) i (u, v)|
        ≤ L * (n * (3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam))) :=
      (hF i u v _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hsum hL)
    have hinv : exp (-(lam * (u + v))) * exp (lam * (u + v)) = 1 := by
      rw [← Real.exp_add]
      simp
    show |exp (-(lam * (u + v))) * GofUV F φ ψ φ' ψ' (wz ha hb lam z1) i (u, v)
        - exp (-(lam * (u + v))) * GofUV F φ ψ φ' ψ' (wz ha hb lam z2) i (u, v)| ≤ 2⁻¹ * ‖z1 - z2‖
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc exp (-(lam * (u + v)))
          * |GofUV F φ ψ φ' ψ' (wz ha hb lam z1) i (u, v) - GofUV F φ ψ φ' ψ' (wz ha hb lam z2) i (u, v)|
        ≤ exp (-(lam * (u + v))) * (L * (n * (3 * (‖z1 - z2‖ * exp (lam * (u + v)) / lam)))) :=
          mul_le_mul_of_nonneg_left hGd (Real.exp_pos _).le
      _ = (exp (-(lam * (u + v))) * exp (lam * (u + v))) * (3 * (L * n) * ‖z1 - z2‖ / lam) := by
          ring
      _ = 3 * (L * n) * ‖z1 - z2‖ / lam := by rw [hinv, one_mul]
      _ ≤ 2⁻¹ * ‖z1 - z2‖ := by
          rw [div_le_iff₀ hl, hlam]
          nlinarith [mul_nonneg hLn hδ0]
  have hT : ContractingWith (2⁻¹ : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z1 z2 => ?_⟩
    push_cast
    exact hTlip z1 z2
  haveI : Nonempty (Fin n → C(Rect a b, ℝ)) := ⟨0⟩
  obtain ⟨z, hz⟩ : ∃ z, T z = z := ⟨_, hT.fixedPoint_isFixedPt⟩
  refine ⟨Uof φ ψ (wz ha hb lam z), Uuof φ' (wz ha hb lam z), Uvof ψ' (wz ha hb lam z),
    wz ha hb lam z, fun i => hC2 z i, fun i u => ?_, fun i v => ?_, fun i u hu v hv => ?_⟩
  · simp only [Uof, primUV_zero_right, h00 i]
    ring
  · simp only [Uof, primUV_zero_left]
    ring
  · have e1 : z i (⟨u, hu⟩, ⟨v, hv⟩) = T z i (⟨u, hu⟩, ⟨v, hv⟩) := by rw [hz]
    have e2 : T z i (⟨u, hu⟩, ⟨v, hv⟩)
        = exp (-(lam * (u + v))) * GofUV F φ ψ φ' ψ' (wz ha hb lam z) i (u, v) := rfl
    have e3 : wz ha hb lam z i u v = exp (lam * (u + v)) * z i (⟨u, hu⟩, ⟨v, hv⟩) := by
      simp only [wz, extR, projIcc_of_mem ha hu, projIcc_of_mem hb hv]
    rw [e3, e1, e2, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rfl


end CFT.E2
