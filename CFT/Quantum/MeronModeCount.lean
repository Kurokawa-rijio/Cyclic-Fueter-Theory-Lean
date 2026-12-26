import CFT.Quantum.MeronSpectrum
import CFT.Quantum.MeronModeSum

/-!
# メロンの重複度の並べ直し（V.7′ の部品）

水準 k（右の重複 k + 1）のモードの和 Σ_k (k+1) Σ_j g(λ_j)（λ = ½k(k+2) + ½n(n+2) − 2）を、n = √(λ + 定数) で並べ直して
`MeronModeSum.B` の重みにする。g は固有値の任意の関数で、和は k < K の有限和で比べ、境界の項を残す。
-/

namespace CFT.MeronModeCount

open CFT.Sl2Strings CFT.MeronSpectrum Finset

/-- 固有値（定義、実数）：λ(k, n) = ½k(k+2) + ½n(n+2) − 2 -/
noncomputable def lam (k n : ℕ) : ℝ := (k : ℝ) * (k + 2) / 2 + (n : ℝ) * (n + 2) / 2 - 2

/-- 水準 k の寄与（定義）：重さ b の成分についての、固有ベクトル全部の和 -/
noncomputable def lev (g : ℝ → ℝ) (k b : ℕ) : ℝ := ∑ s : Fin (min k b + 1), ((k + b - 2 * (s : ℕ) + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s))

/-- 定理（中）：固有ベクトルの添字 Idx の上の和 = Σ_q lev -/
theorem idx_sum {Q : Type*} [Fintype Q] (g : ℝ → ℝ) (k : ℕ) (b : Q → ℕ) : ∑ j : Idx k b, g (lam k (wt k b j)) = ∑ q, lev g k (b q) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 並べ直した λ = x² + β（定義） -/
noncomputable def G (g : ℝ → ℝ) (x β : ℝ) : ℝ := g (x ^ 2 + β)

theorem lev_range (g : ℝ → ℝ) (k b : ℕ) :
    lev g k b = ∑ s ∈ range (min k b + 1), ((k + b - 2 * s + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s)) :=
  Fin.sum_univ_eq_sum_range (fun s => ((k + b - 2 * s + 1 : ℕ) : ℝ) * g (lam k (k + b - 2 * s))) (min k b + 1)

/-- 補題（易）：λ の値 -/
theorem lam_eq (g : ℝ → ℝ) (k n : ℕ) {x β : ℝ} (h : (k : ℝ) * (k + 2) / 2 + (n : ℝ) * (n + 2) / 2 - 2 = x ^ 2 + β) : g (lam k n) = G g x β := by
  unfold lam G; rw [h]

theorem lev_zero (g : ℝ → ℝ) (k : ℕ) : lev g k 0 = ((k : ℝ) + 1) * G g ((k : ℝ) + 1) (-3) := by
  rw [lev_range, Nat.min_zero, sum_range_succ, sum_range_zero, zero_add,
    lam_eq g k (k + 0 - 2 * 0) (x := (k : ℝ) + 1) (β := -3) (by push_cast [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]; ring)]
  push_cast [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
  ring

/-- 補題（中）：b = 4 の成分（二つの随伴表現の合成のうち重さ 4）。小さい k では、足りない成分がちょうど打ち消し合う -/
theorem lev_four (g : ℝ → ℝ) (k : ℕ) :
    lev g k 4 = ((k : ℝ) - 3) * G g ((k : ℝ) - 1) 1 + ((k : ℝ) - 1) * G g k (-2) + ((k : ℝ) + 1) * G g ((k : ℝ) + 1) (-3)
      + ((k : ℝ) + 3) * G g ((k : ℝ) + 2) (-2) + ((k : ℝ) + 5) * G g ((k : ℝ) + 3) 1 := by
  rw [lev_range]
  rcases k with _ | _ | _ | _ | k
  · simp only [G, lam]; norm_num [sum_range_succ]
  · simp only [G, lam]; norm_num [sum_range_succ]; ring
  · simp only [G, lam]; norm_num [sum_range_succ]; ring
  · simp only [G, lam]; norm_num [sum_range_succ]; ring
  · have h2 : min (k + 1 + 1 + 1 + 1) 4 = 4 := by omega
    rw [h2, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, show k + 1 + 1 + 1 + 1 + 4 - 2 * 0 = k + 8 by omega,
      show k + 1 + 1 + 1 + 1 + 4 - 2 * 1 = k + 6 by omega, show k + 1 + 1 + 1 + 1 + 4 - 2 * 2 = k + 4 by omega, show k + 1 + 1 + 1 + 1 + 4 - 2 * 3 = k + 2 by omega,
      show k + 1 + 1 + 1 + 1 + 4 - 2 * 4 = k by omega,
      lam_eq g (k + 1 + 1 + 1 + 1) (k + 8) (x := (k : ℝ) + 7) (β := 1) (by push_cast; ring), lam_eq g (k + 1 + 1 + 1 + 1) (k + 6) (x := (k : ℝ) + 6) (β := -2) (by push_cast; ring),
      lam_eq g (k + 1 + 1 + 1 + 1) (k + 4) (x := (k : ℝ) + 5) (β := -3) (by push_cast; ring), lam_eq g (k + 1 + 1 + 1 + 1) (k + 2) (x := (k : ℝ) + 4) (β := -2) (by push_cast; ring),
      lam_eq g (k + 1 + 1 + 1 + 1) k (x := (k : ℝ) + 3) (β := 1) (by push_cast; ring)]
    push_cast
    rw [show (k : ℝ) + 1 + 1 + 1 + 1 - 1 = k + 3 by ring, show (k : ℝ) + 1 + 1 + 1 + 1 = k + 4 by ring, show (k : ℝ) + 4 + 1 = k + 5 by ring,
      show (k : ℝ) + 4 + 2 = k + 6 by ring, show (k : ℝ) + 4 + 3 = k + 7 by ring]
    ring

/-- 揺らぎのエネルギーの重み（定義）：水準 k までの和。右の重複 k + 1 をかけ、ベクトル（b = 4, 2, 0）からスカラー（b = 2）を引く -/
noncomputable def modes (g : ℝ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ range K, ((k : ℝ) + 1) * ((lev g k 4 + lev g k 2 + lev g k 0) - lev g k 2)

/-- 並べ直した項（定義） -/
noncomputable def R (g : ℝ → ℝ) (x : ℝ) : ℝ := 2 * (x ^ 2 - 4) * G g x 1 + 2 * (x ^ 2 - 1) * G g x (-2) + 2 * x ^ 2 * G g x (-3)

/-- 定理（重・主）：重複度の並べ直し。どの g でも、K までの和は Σ_{n=1}^K R(n) − 4g(1) − g(−2) と、K の近くの項の和 -/
theorem reindex (g : ℝ → ℝ) (K : ℕ) : modes g K = ∑ m ∈ range K, R g ((m : ℝ) + 1) - 4 * g 1 - g (-2)
    + (-(((K : ℝ) - 1) ^ 2 - 4) * G g ((K : ℝ) - 1) 1 - ((K : ℝ) ^ 2 - 4) * G g K 1 - ((K : ℝ) ^ 2 - 1) * G g K (-2)
      + (((K : ℝ) + 1) ^ 2 - 1) * G g ((K : ℝ) + 1) (-2) + (((K : ℝ) + 1) ^ 2 - 4) * G g ((K : ℝ) + 1) 1
      + (((K : ℝ) + 2) ^ 2 - 4) * G g ((K : ℝ) + 2) 1) := by
  induction K with
  | zero =>
    simp only [modes, range_zero, sum_empty, G, CharP.cast_eq_zero]
    norm_num
    ring
  | succ K ih =>
    have e1 : modes g (K + 1) = modes g K + ((K : ℝ) + 1) * ((lev g K 4 + lev g K 2 + lev g K 0) - lev g K 2) := by
      rw [modes, sum_range_succ]; rfl
    rw [e1, ih, sum_range_succ, lev_four, lev_zero]
    push_cast
    rw [show (K : ℝ) + 1 - 1 = K by ring, show (K : ℝ) + 1 + 1 = K + 2 by ring, show (K : ℝ) + 1 + 2 = K + 3 by ring]
    unfold R
    ring

/-! ### 無限和 -/

open Filter Topology MeronModeSum

/-- 補題（中）：K の近くの項は 0 に近づく -/
theorem edge {ε : ℝ} (hε : 0 < ε) (c β : ℝ) : Tendsto (fun x : ℝ => (x ^ 2 + c) * h ε (x ^ 2 + β)) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => x ^ 2 + β) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have hy : Tendsto (fun x : ℝ => ε * √(x ^ 2 + β)) atTop atTop := (show Tendsto (fun x : ℝ => √(x ^ 2 + β)) atTop atTop from tendsto_atTop.mpr fun c => by
    filter_upwards [hl.eventually_ge_atTop (c ^ 2)] with x hx using Real.le_sqrt_of_sq_le hx).const_mul_atTop hε
  have k3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hy
  have k1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hy
  have k := (k3.const_mul (1 / ε ^ 3)).add (k1.const_mul ((c - β) / ε))
  rw [mul_zero, mul_zero, add_zero] at k
  refine k.congr' ?_
  filter_upwards [hl.eventually_ge_atTop 0] with x hx
  have h2 := Real.sq_sqrt hx
  simp only [Function.comp_apply, h]
  have e : x ^ 2 + c = √(x ^ 2 + β) ^ 2 + (c - β) := by rw [h2]; ring
  rw [e]
  generalize √(x ^ 2 + β) = y
  have := hε.ne'
  field_simp
  ring

/-- メロンの背景の揺らぎのエネルギー（定義）：水準 K までの ½Σ√λ e^{−ε√λ} の K → ∞ の値 -/
noncomputable def Emer (ε : ℝ) : ℝ := 1 / 2 * ∑' m : ℕ, B ε (m + 1) + 3 * VectorStressCap.zsum ε - 2 * h ε 1

/-- 定理（重）：水準ごとの和は `Emer` に収束する。負のモード（λ = −2、k = 0、J = 0 の 1 個）は √λ = 0 なので入らない -/
theorem Emer_lim {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : Tendsto (fun K => 1 / 2 * modes (h ε) K) atTop (𝓝 (Emer ε)) := by
  obtain ⟨-, hB, -⟩ := meron_log
  have sB := (hB ε hε hε1).hasSum
  have sV : HasSum (fun m : ℕ => 6 * (((m : ℝ) + 1) ^ 2 - 1) * h ε (((m : ℝ) + 1) ^ 2 + 0)) (6 * VectorStressCap.zsum ε) := by
    have s3 := CasimirAbel.hasSum_cube (Real.exp_pos (-ε)).le (by rw [Real.exp_lt_one_iff]; linarith)
    have e3 : (fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-ε) ^ n) = fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-(ε * n)) := by
      funext n; rw [← Real.exp_nat_mul]; congr 2; ring
    rw [e3] at s3
    have s1 := VectorStressCap.tsum_id hε
    have hs : Summable fun n : ℕ => 2 * ((n : ℝ) ^ 2 - 1) * (n / 2) * Real.exp (-(ε * n)) :=
      (s3.sub s1).summable.congr fun n => by ring
    have h0 := ((hasSum_nat_add_iff' 1).mpr hs.hasSum).mul_left 6
    have z : ∑ i ∈ range 1, 2 * (((i : ℕ) : ℝ) ^ 2 - 1) * (((i : ℕ) : ℝ) / 2) * Real.exp (-(ε * ((i : ℕ) : ℝ))) = 0 := by simp
    rw [z, sub_zero] at h0
    convert h0 using 1
    funext m
    unfold MeronModeSum.h
    rw [add_zero, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have sR : HasSum (fun m : ℕ => R (h ε) ((m : ℝ) + 1)) (∑' m : ℕ, B ε (m + 1) + 6 * VectorStressCap.zsum ε) := by
    convert sB.add sV using 1
    funext m
    unfold R G B
    ring
  have hK : ∀ c : ℝ, Tendsto (fun K : ℕ => (K : ℝ) + c) atTop atTop := fun c => tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have t1 := (edge hε (-4) 1).comp (hK (-1))
  have t2 := (edge hε (-4) 1).comp (hK 0)
  have t3 := (edge hε (-1) (-2)).comp (hK 0)
  have t4 := (edge hε (-1) (-2)).comp (hK 1)
  have t5 := (edge hε (-4) 1).comp (hK 1)
  have t6 := (edge hε (-4) 1).comp (hK 2)
  have t := (((((t1.neg.sub t2).sub t3).add t4).add t5).add t6)
  have hm2 : h ε (-2) = 0 := by unfold MeronModeSum.h; rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)]; simp
  have tt := (((sR.tendsto_sum_nat.sub_const (4 * h ε 1)).sub_const (h ε (-2))).add t).const_mul (1 / 2)
  convert tt using 1
  · funext K
    rw [reindex]
    simp only [Function.comp_apply, G]
    rw [show (K : ℝ) + -1 = K - 1 by ring, show (K : ℝ) + 0 = K by ring]
    ring
  · rw [hm2]
    unfold Emer
    congr 1
    ring

/-- 定理（重・主）：メロンの揺らぎのエネルギー − 真空の自由なゲージ場 3 本（`VectorStressCap.zsum`）= (11/4) ln ε + 定数 -/
theorem meron_energy : ∃ C : ℝ, Tendsto (fun ε : ℝ => Emer ε - 3 * VectorStressCap.zsum ε - 11 / 4 * Real.log ε) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨C, -, hC⟩ := meron_log
  have h1 : Tendsto (fun ε : ℝ => 2 * h ε 1) (𝓝[>] 0) (𝓝 (2 * h 0 1)) := by
    have : Continuous fun ε : ℝ => 2 * h ε 1 := by unfold MeronModeSum.h; fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨_, (hC.sub h1).congr fun ε => ?_⟩
  unfold Emer
  ring

end CFT.MeronModeCount
