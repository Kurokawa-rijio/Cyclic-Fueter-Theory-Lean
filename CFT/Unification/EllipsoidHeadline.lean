/-
  X.10-C：見出しの組立て。S⁹ の楕円体（k 本の軸の長さが α、10 − k 本の軸の長さが β）の、体積で規格化した全スカラー曲率
    E = ∫R√g / (∫√g)^{7/9}
  曲率は、楕円体の誘導計量の座標の成分の偏微分（Christoffel 記号）から作ったもの（X.10-B の `scalFr`）。
  * E = 2F((β/α)²)（`ell_energy`）。F は 1 次元の変数 t の関数（`EllipsoidMonotone`）
  * 軸の長さが二種類の楕円体の中で、停留点は丸い球面だけで、その両側で E は増える
  * 二次の係数は 77/540、三次の係数は −11/540
-/
import CFT.Unification.EllipsoidScalar
import CFT.Unification.EllipsoidCubic
import CFT.Unification.CubicInvariant
import CFT.Unification.SphereShapeCurvatureHeadline

namespace CFT.SphereVar

open Finset MeasureTheory Filter Topology

set_option maxHeartbeats 1000000

/-- 軸の組 s の指示関数（定義） -/
noncomputable def ind {N : ℕ} (s : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ s then 1 else 0

theorem ind_01 {N : ℕ} (s : Finset (Fin N)) (i : Fin N) : ind s i = 0 ∨ ind s i = 1 := by
  unfold ind
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem ind_sum {N : ℕ} (s : Finset (Fin N)) : ∑ i, ind s i = (s.card : ℝ) := by
  unfold ind
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- 軸の長さ（定義）：s の軸は α、ほかは β -/
noncomputable def axes {N : ℕ} (s : Finset (Fin N)) (α β : ℝ) (i : Fin N) : ℝ := if i ∈ s then α else β

section reduce

variable {n : ℕ} {s : Finset (Fin (n + 1))} {α β : ℝ}

theorem axes_pos (hα : 0 < α) (hβ : 0 < β) (i : Fin (n + 1)) : 0 < axes s α β i := by
  unfold axes
  split_ifs <;> assumption

/-- 補題（軽）：軸の逆数の 2 乗 -/
theorem axes_inv (hα : 0 < α) (hβ : 0 < β) (i : Fin (n + 1)) :
    (axes s α β i ^ 2)⁻¹ = (β ^ 2)⁻¹ * (1 + ((β / α) ^ 2 - 1) * ind s i) := by
  have h1 := hα.ne'
  have h2 := hβ.ne'
  unfold axes ind
  split_ifs
  · field_simp
  · ring

/-- 補題（中）：指示関数の一次式と ω² の和 -/
theorem sum_w (x : V (n + 1)) (hx : ‖x‖ = 1) (r : ℝ) : ∑ i, (1 + r * ind s i) * (x i * x i) = 1 + r * qq (ind s) x := by
  have h : ∑ i, x i * x i = 1 := by rw [sum_sq, hx, one_pow]
  have e : ∀ i, (1 + r * ind s i) * (x i * x i) = x i * x i + r * (ind s i * (x i * x i)) := fun i => by ring
  simp only [e]
  rw [sum_add_distrib, h, ← mul_sum]
  rfl

/-- 定理（重）：曲率と体積の密度を q = Σ_{i∈s} ω_i² で書いたもの -/
theorem ell_density (hα : 0 < α) (hβ : 0 < β) {ω : V (n + 1)} {b : Fin n → V (n + 1)} (hb : IsFr ω b) :
    scalFr (ellG (axes s α β)) ω b = 2 * (β ^ 2)⁻¹ * (eE2 s.card n ((β / α) ^ 2)
        + eE1 s.card n ((β / α) ^ 2) * (β / α) ^ 2 / (1 + ((β / α) ^ 2 - 1) * qq (ind s) ω)) / (1 + ((β / α) ^ 2 - 1) * qq (ind s) ω) ∧
    volFr (ellG (axes s α β)) ω b = Real.sqrt ((∏ i, axes s α β i ^ 2) * (β ^ 2)⁻¹) * (1 + ((β / α) ^ 2 - 1) * qq (ind s) ω) ^ (1 / 2 : ℝ) := by
  obtain ⟨r1, r2⟩ := ell_curvature (a := axes s α β) (axes_pos hα hβ) hb
  set t := (β / α) ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have hw := w_pos (ind_01 s) ht0 hb.unit
  set q := qq (ind s) ω with hq
  set B := (β ^ 2)⁻¹ with hB
  have hB0 : 0 < B := by positivity
  have cc : ∀ i, ind s i * ind s i = ind s i := fun i => by rcases ind_01 s i with h | h <;> rw [h] <;> norm_num
  have D : ∀ i, (axes s α β i ^ 2)⁻¹ = B * (1 + (t - 1) * ind s i) := axes_inv hα hβ
  have D2 : ∀ i, (axes s α β i ^ 2)⁻¹ ^ 2 = B ^ 2 * (1 + (t ^ 2 - 1) * ind s i) := fun i => by
    rw [D]
    linear_combination (B ^ 2 * (t - 1) ^ 2) * cc i
  have D3 : ∀ i, (axes s α β i ^ 2)⁻¹ ^ 3 = B ^ 3 * (1 + (t ^ 3 - 1) * ind s i) := fun i => by
    rw [D]
    linear_combination (B ^ 3 * (3 * (t - 1) ^ 2 + (t - 1) ^ 3 * (ind s i + 1))) * cc i
  have U : eU (fun i => axes s α β i ^ 2) ω = B * (1 + (t - 1) * q) := by
    unfold eU dg
    simp only [D, mul_assoc]
    rw [← mul_sum, sum_w ω hb.unit]
  have cN : ∀ r : ℝ, ∑ i : Fin (n + 1), (1 + r * ind s i) = (n + 1) + r * s.card := fun r => by
    rw [sum_add_distrib, ← mul_sum, ind_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have w0 := hw.ne'
  have L : ∀ k l, eL (fun i => axes s α β i ^ 2) ω (e k) (e l) = (if k = l then (axes s α β k ^ 2)⁻¹ else 0)
      - ((axes s α β k ^ 2)⁻¹ * ω k) * ((axes s α β l ^ 2)⁻¹ * ω l) / (B * (1 + (t - 1) * q)) := fun k l => by
    unfold eL
    rw [U, dg_e, dg_e, dg_e, e_apply]
    by_cases h : k = l
    · subst h
      simp
    · have h' : ¬l = k := fun x => h x.symm
      simp [h, h']
  have T : ∑ k, eL (fun i => axes s α β i ^ 2) ω (e k) (e k)
      = B * ((n + 1) + (t - 1) * s.card) - B * (1 + (t ^ 2 - 1) * q) / (1 + (t - 1) * q) := by
    have e1 : ∀ k, eL (fun i => axes s α β i ^ 2) ω (e k) (e k) = B * (1 + (t - 1) * ind s k)
        - B / (1 + (t - 1) * q) * ((1 + (t ^ 2 - 1) * ind s k) * (ω k * ω k)) := fun k => by
      rw [L, if_pos rfl]
      have h : ((axes s α β k ^ 2)⁻¹ * ω k) * ((axes s α β k ^ 2)⁻¹ * ω k)
          = B ^ 2 * (1 + (t ^ 2 - 1) * ind s k) * (ω k * ω k) := by rw [← D2]; ring
      rw [h, D]
      field_simp
      ring
    simp only [e1]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, cN, sum_w ω hb.unit]
    ring
  have S : ∑ k, ∑ l, eL (fun i => axes s α β i ^ 2) ω (e k) (e l) ^ 2
      = B ^ 2 * ((n + 1) + (t ^ 2 - 1) * s.card) - 2 * B ^ 2 * (1 + (t ^ 3 - 1) * q) / (1 + (t - 1) * q)
        + B ^ 2 * (1 + (t ^ 2 - 1) * q) ^ 2 / (1 + (t - 1) * q) ^ 2 := by
    have e1 : ∀ k, ∑ l, eL (fun i => axes s α β i ^ 2) ω (e k) (e l) ^ 2 = B ^ 2 * (1 + (t ^ 2 - 1) * ind s k)
        - 2 * B ^ 2 / (1 + (t - 1) * q) * ((1 + (t ^ 3 - 1) * ind s k) * (ω k * ω k))
        + B ^ 2 * (1 + (t ^ 2 - 1) * q) / (1 + (t - 1) * q) ^ 2 * ((1 + (t ^ 2 - 1) * ind s k) * (ω k * ω k)) := fun k => by
      have e2 : ∀ l, eL (fun i => axes s α β i ^ 2) ω (e k) (e l) ^ 2
          = (if k = l then (axes s α β k ^ 2)⁻¹ ^ 2 - 2 * ((axes s α β k ^ 2)⁻¹ ^ 3 * (ω k * ω k)) / (B * (1 + (t - 1) * q)) else 0)
            + (axes s α β k ^ 2)⁻¹ ^ 2 * (ω k * ω k) / (B * (1 + (t - 1) * q)) ^ 2 * ((axes s α β l ^ 2)⁻¹ ^ 2 * (ω l * ω l)) := fun l => by
        rw [L]
        by_cases h : k = l
        · subst h
          rw [if_pos rfl, if_pos rfl]
          generalize B * (1 + (t - 1) * q) = M
          ring
        · rw [if_neg h, if_neg h]
          generalize B * (1 + (t - 1) * q) = M
          ring
      simp only [e2]
      rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ k), ← mul_sum]
      simp only [D2, D3, mul_assoc]
      rw [← mul_sum, sum_w ω hb.unit]
      field_simp
      ring
    simp only [e1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, cN, sum_w ω hb.unit, sum_w ω hb.unit]
    ring
  constructor
  · rw [r1, U, T, S]
    unfold eE1 eE2
    field_simp
    ring
  · rw [r2, U, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (1 + (t - 1) * q)]

/-- 体積の定数 Z（定義） -/
noncomputable def zZ (s : Finset (Fin (n + 1))) (α β : ℝ) : ℝ := Real.sqrt ((∏ i, axes s α β i ^ 2) * (β ^ 2)⁻¹)

/-- 定理（重）：∫R√g と ∫√g -/
theorem ell_totals (hα : 0 < α) (hβ : 0 < β) :
    totScal n (ellG (axes s α β)) = 2 * (β ^ 2)⁻¹ * zZ s α β * SS (ind s) s.card n ((β / α) ^ 2) ∧
    totVol n (ellG (axes s α β)) = zZ s α β * JJ (ind s) 0 (1 / 2) ((β / α) ^ 2) := by
  have ht0 : 0 < (β / α) ^ 2 := by positivity
  constructor
  · unfold totScal SS JJ
    rw [← sint_cmul, ← sint_cmul, ← sint_add ((JJ_cs (ind_01 s) ht0 0 _).cmul _) ((JJ_cs (ind_01 s) ht0 0 _).cmul _),
      ← sint_cmul]
    refine sint_congr fun x hx => ?_
    obtain ⟨h1, h2⟩ := ell_density (s := s) hα hβ (isFr_frameAt hx)
    have hw := w_pos (ind_01 s) ht0 hx
    rw [h1, h2]
    show _ * (zZ s α β * _) = _
    set w := 1 + ((β / α) ^ 2 - 1) * qq (ind s) x with hwd
    have e1 : w ^ (-(1 / 2) : ℝ) = w ^ (-(3 / 2) : ℝ) * w := by
      rw [← Real.rpow_add_one hw.ne']
      norm_num
    have e2 : w ^ (1 / 2 : ℝ) = w ^ (-(3 / 2) : ℝ) * w * w := by
      rw [← e1, ← Real.rpow_add_one hw.ne']
      norm_num
    rw [e1, e2]
    have := hw.ne'
    field_simp
    ring
  · unfold totVol JJ
    rw [← sint_cmul]
    refine sint_congr fun x hx => ?_
    rw [(ell_density (s := s) hα hβ (isFr_frameAt hx)).2, pow_zero, one_mul]
    rfl

/-- 補題（中）：Z² = β^{2n}(α/β)^{2k} -/
theorem zZ_sq (hα : 0 < α) (hβ : 0 < β) : zZ s α β = β ^ n * (α / β) ^ s.card := by
  have h : ∏ i, axes s α β i ^ 2 = (β ^ (n + 1) * (α / β) ^ s.card) ^ 2 := by
    rw [prod_pow]
    congr 1
    have e : ∀ i, axes s α β i = β * (if i ∈ s then α / β else 1) := fun i => by
      unfold axes
      split_ifs
      · field_simp
      · ring
    simp only [e]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter, prod_const]
  unfold zZ
  rw [h]
  have e : (β ^ (n + 1) * (α / β) ^ s.card) ^ 2 * (β ^ 2)⁻¹ = (β ^ n * (α / β) ^ s.card) ^ 2 := by
    rw [pow_succ β n]
    field_simp
    ring
  rw [e]
  exact Real.sqrt_sq (by positivity)

/-- 体積で規格化した全スカラー曲率（定義） -/
noncomputable def ellE (n : ℕ) (a : Fin (n + 1) → ℝ) : ℝ :=
  totScal n (ellG a) * totVol n (ellG a) ^ (-(((n : ℝ) - 2) / n))

/-- 定理（重）：E = 2F((β/α)²) -/
theorem ell_energy (hn : 1 ≤ n) (hα : 0 < α) (hβ : 0 < β) :
    ellE n (axes s α β) = 2 * FF (ind s) s.card n ((β / α) ^ 2) := by
  have ht0 : 0 < (β / α) ^ 2 := by positivity
  have hV := J0_pos (ind_01 s) ht0 (Nat.succ_le_succ (Nat.zero_le n)) (1 / 2)
  have hZ : 0 < zZ s α β := by rw [zZ_sq hα hβ]; positivity
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨h1, h2⟩ := ell_totals (s := s) hα hβ
  unfold ellE FF
  rw [h1, h2, Real.mul_rpow hZ.le hV.le]
  have e : (β ^ 2)⁻¹ * (zZ s α β * zZ s α β ^ (-(((n : ℝ) - 2) / n))) = ((β / α) ^ 2) ^ (-((s.card : ℝ) / n)) := by
    have hq : 0 < α / β := by positivity
    have a1 : zZ s α β * zZ s α β ^ (-(((n : ℝ) - 2) / n)) = zZ s α β ^ (2 / (n : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (zZ s α β)]
      rw [Real.rpow_one, ← Real.rpow_one_add' hZ.le]
      · congr 1
        field_simp
      · have : 1 + -(((n : ℝ) - 2) / n) = 2 / n := by field_simp
        rw [this]
        positivity
    rw [a1, zZ_sq hα hβ, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast β n, ← Real.rpow_mul hβ.le,
      ← Real.rpow_natCast (α / β) s.card, ← Real.rpow_mul hq.le]
    have a2 : (n : ℝ) * (2 / n) = ((2 : ℕ) : ℝ) := by
      push_cast
      field_simp
    have a3 : ((β / α) ^ 2) ^ (-((s.card : ℝ) / n)) = (α / β) ^ ((s.card : ℝ) * (2 / n)) := by
      rw [← Real.rpow_natCast (β / α) 2, ← Real.rpow_mul (by positivity), show β / α = (α / β)⁻¹ by rw [inv_div],
        Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
      congr 1
      push_cast
      ring
    rw [a2, Real.rpow_natCast, a3, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← e]
  ring

end reduce

/-- 見出し X.10-C（定理・重）。S⁹ の楕円体で、軸の組 s（k 本、1 ≤ k ≤ 9）の長さが α、残りが β のとき
    (1) E は α/β だけの関数で、β を固定した α の関数として、実際の微分は α < β で負、α > β で正。だから丸い球面 α = β のほかに
        停留点はなく、その両側で増える
    (2) 丸い球面からの、トレースのない対数の変形 α = e^{ε/k}、β = e^{−ε/(10−k)} について、E(ε)/E(0) の ε = 0 での 1、2、3 階の微分は
        0、2!·(77/540)·tr φ²/ε²、−3!·(11/540)·tr φ³/ε³。係数 77/540、−11/540 は k によらない
    (3) 三次の不変量 tr φ³/ε³ = 1/k² − 1/(10−k)² の大きさは 80/81 以下で、等号は k = 1、9 に限る。6 + 4（k = 4、6）でも丸い球面以外の
        停留点はない（(1)）
    (4) 二次の係数の縮退：54 の全方向（2 次の調和関数の全体）で、∫(R − 56)√g の第二変分は同じ係数 112·11·∫f²（X.10-B の `x10b_curvature_S9`。
        規格化した E の第二変分そのものではない）
    (5) 三次の不変量は一つ：対称トレースレス行列の上の SO(10) で不変な三次の形式は c·tr(A³) だけ -/
theorem x10c_headline (s : Finset (Fin 10)) (h1 : 1 ≤ s.card) (h9 : s.card ≤ 9) :
    (∀ α β c, 0 < α → 0 < β → 0 < c → ellE 9 (axes s (c * α) (c * β)) = ellE 9 (axes s α β)) ∧
    (∀ α β, 0 < α → 0 < β → ∃ d : ℝ, HasDerivAt (fun x => ellE 9 (axes s x β)) d α ∧
      (α < β → d < 0) ∧ (β < α → 0 < d) ∧ (d = 0 ↔ α = β)) ∧
    (∃ g : ℝ → ℝ, (∀ ε, HasDerivAt (fun ε : ℝ => ellE 9 (axes s (Real.exp (ε / s.card)) (Real.exp (-(ε / (10 - s.card))))) / ellE 9 (axes s 1 1))
        (g ε) ε) ∧ J2 g 0 0 (2 * (77 / 540) * (1 / (s.card : ℝ) + 1 / (10 - s.card)))
          (6 * -(11 / 540) * (1 / (s.card : ℝ) ^ 2 - 1 / (10 - s.card) ^ 2))) ∧
    (|1 / (s.card : ℝ) ^ 2 - 1 / (10 - s.card) ^ 2| ≤ 80 / 81 ∧
      (|1 / (s.card : ℝ) ^ 2 - 1 / (10 - s.card) ^ 2| = 80 / 81 ↔ s.card = 1 ∨ s.card = 9)) ∧
    (type_of% x10b_curvature_S9) ∧
    (∀ B : Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] ℝ,
      (∀ R : Matrix (Fin 10) (Fin 10) ℝ, R * R.transpose = 1 → R.det = 1 →
        ∀ A A' A'' : Matrix (Fin 10) (Fin 10) ℝ, A.transpose = A → A.trace = 0 → A'.transpose = A' → A'.trace = 0 →
          A''.transpose = A'' → A''.trace = 0 → B (R * A * R.transpose) (R * A' * R.transpose) (R * A'' * R.transpose) = B A A' A'') →
      ∃ c : ℝ, ∀ A : Matrix (Fin 10) (Fin 10) ℝ, A.transpose = A → A.trace = 0 → B A A A = c * (A * A * A).trace) := by
  have hc := ind_01 s
  have hκ := ind_sum s
  have k1 : (1 : ℝ) ≤ s.card := by exact_mod_cast h1
  have k9 : (s.card : ℝ) ≤ 9 := by exact_mod_cast h9
  have E := fun {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) => ell_energy (n := 9) (s := s) (by norm_num) hα hβ
  simp only [Nat.cast_ofNat] at E
  refine ⟨fun α β c hα hβ h => ?_, fun α β hα hβ => ?_, ?_, ?_, x10b_curvature_S9, so_invariant_cubic (by norm_num)⟩
  · rw [E (mul_pos h hα) (mul_pos h hβ), E hα hβ, mul_div_mul_left _ _ h.ne']
  · have ht : 0 < (β / α) ^ 2 := by positivity
    set t := (β / α) ^ 2 with htd
    obtain ⟨p1, p2, -⟩ := eE_pos (n := 9) h1 h9 (by norm_num) ht
    simp only [Nat.cast_ofNat] at p1 p2
    have a := J0_pos hc ht (by norm_num) (-(1 / 2))
    have b := J0_pos hc ht (by norm_num) (-(3 / 2))
    have hV := J0_pos hc ht (by norm_num) (1 / 2)
    have hS : 0 < SS (ind s) s.card 9 t := by
      unfold SS
      have := mul_pos p2 a
      have := mul_nonneg (mul_nonneg p1 ht.le) b.le
      linarith
    have hF : 0 < FF (ind s) s.card 9 t := mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) hS) (Real.rpow_pos_of_pos hV _)
    have d1 : HasDerivAt (fun x : ℝ => (β / x) ^ 2) (-(2 * t / α)) α := by
      have h := ((hasDerivAt_const α β).div (hasDerivAt_id' α) hα.ne').pow 2
      refine h.congr_deriv ?_
      rw [htd]
      push_cast
      field_simp
      ring
    have hd := ((F_deriv hc ht (by norm_num) hκ (by norm_num) hS.ne' hV).comp α d1).const_mul 2
    set Δ := W3 (ind s) s.card 9 t 1 / W3 (ind s) s.card 9 t 0 - W1 (ind s) s.card 9 t 1 / W1 (ind s) s.card 9 t 0 with hΔ
    have hd' : HasDerivAt (fun x => ellE 9 (axes s x β)) (14 * FF (ind s) s.card 9 t / α * Δ) α := by
      refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds hα] with x hx
        exact E hx hβ
      · have := ht.ne'
        have := hα.ne'
        field_simp
        ring
    have cP : 0 < 14 * FF (ind s) s.card 9 t / α := by positivity
    have sg : t ≠ 1 → 0 < (1 - t) * Δ := fun h => by
      have := (cheb hc ht h h1 h9 (by norm_num) hκ (by norm_num)).2.2
      simpa only [Nat.cast_ofNat] using this
    have s1 : α < β → 14 * FF (ind s) s.card 9 t / α * Δ < 0 := fun h => by
      have r1 : 1 < β / α := (one_lt_div hα).2 h
      have t1 : 1 < t := by nlinarith
      have := sg t1.ne'
      exact mul_neg_of_pos_of_neg cP (by nlinarith)
    have s2 : β < α → 0 < 14 * FF (ind s) s.card 9 t / α * Δ := fun h => by
      have r1 : β / α < 1 := (div_lt_one hα).2 h
      have r0 : 0 < β / α := by positivity
      have t1 : t < 1 := by nlinarith
      have := sg t1.ne
      exact mul_pos cP (by nlinarith)
    refine ⟨_, hd', s1, s2, fun h => ?_, fun h => ?_⟩
    · rcases lt_trichotomy α β with h' | h' | h'
      · exact absurd h (s1 h').ne
      · exact h'
      · exact absurd h (s2 h').ne'
    · have t1 : t = 1 := by rw [htd, h, div_self hβ.ne', one_pow]
      obtain ⟨b, d, ⟨_, -, z, -, -⟩, -⟩ := DD_jet hc h1 h9 hκ
      have : Δ = 0 := by
        rw [hΔ, t1]
        unfold DD at z
        rw [div_eq_mul_inv, div_eq_mul_inv]
        linarith
      rw [this, mul_zero]
  · obtain ⟨g, g1, g2⟩ := cubic_coeff hc h1 h9 hκ
    refine ⟨g, fun ε => ?_, g2⟩
    have e : (fun ε : ℝ => ellE 9 (axes s (Real.exp (ε / s.card)) (Real.exp (-(ε / (10 - s.card))))) / ellE 9 (axes s 1 1))
        = fun ε : ℝ => FF (ind s) s.card 9 (Real.exp (-2 * (1 / (s.card : ℝ) + 1 / (10 - s.card)) * ε)) / FF (ind s) s.card 9 1 := by
      funext ε
      rw [E (Real.exp_pos _) (Real.exp_pos _), E one_pos one_pos, mul_div_mul_left _ _ two_ne_zero, ← Real.exp_sub, ← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    rw [e]
    exact g1 ε
  · have hk : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 5 ∨ s.card = 6 ∨ s.card = 7 ∨ s.card = 8 ∨ s.card = 9 := by
      omega
    rcases hk with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num [abs_of_pos, abs_of_neg]

end CFT.SphereVar
