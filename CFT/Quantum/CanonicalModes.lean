/-
  XV.13 の部品（B）：場 X, ρ, φ と運動量の Fourier 係数から、拘束のモード j, k, w を作る。

  円（長さ 2π）の上で、場の微分 q_i′ の係数を d_i(n)、運動量 P_i の係数を (1/2π)P_i(n) と書く（i = 0, 1, 2 は X, ρ, φ）。
  正準交換関係 [q_i(x), P_j(y)] = iħδ_{ij}δ(x − y) は、係数では [d_i(m), P_j(n)] = −ħm δ_{ij}δ_{m+n,0} である（`Can`）。
  ここから、二つの向き σ = ±1 について次を示す。
  * J = P_ρ − σX′、K = P_X − σρ′、C = (P_φ + σφ′)/√2 の係数を λj、−μk、νw とおくと、λμ = ħ/π、ν² = ħ/2π で
    j, k, w は `Grav` の交換関係をみたす（`jk_can` など）。反対の向きどうしは交換する（`opposite`）。
  * 拘束 (ΛH + σH_x)/2 は、点ごとに −½JK + ½C² − (σ/2)(J′ + αK′) に等しく（`split`）、
    その係数の 2π 倍は ħ(jk + ½ww) + ħn(p j + q k)、p = iπλ/ħ、q = −iπαμ/ħ（`mode_quad`・`mode_lin`）。
  * [P_i(n), U_s] = −iħe_i U_{s+n}、[d_i(n), U_s] = 0 なら、j, k, w との交換関係の係数は
    A = −iħe_1/(2πλ)、B = iħe_0/(2πμ)、D = −iħe_2/(2√2πν)（`charge_j` など）。
  `GravityCentral` と `VertexWeight` に入れた値は、正準交換関係 `Can` と、U との交換関係 `CU`（仮定）から出る。
  範囲：Fourier 係数の間の代数。場から係数への移しかえ（超関数）と、`CU` を `Can` から導くこと、項を足しあわせて T_n を組み立てること
  （順序と L_0 の定数を含む）は示していない。周期的な場では d_i(0) = 0 だが、`Can` では要求していない。
-/
import CFT.Quantum.GravityCentral

set_option maxHeartbeats 1000000

namespace CFT.CanM -- 再

open CFT.GravC

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 正準交換関係の係数の形（定義） -/
structure Can (hb : ℂ) (P d : Fin 3 → ℤ → Module.End ℂ V) : Prop where
  pp : ∀ i j m n, P i m * P j n = P j n * P i m
  dd : ∀ i j m n, d i m * d j n = d j n * d i m
  dp : ∀ i j m n, d i m * P j n = P j n * d i m + (if i = j ∧ m + n = 0 then -(hb * m) else 0) • (1 : Module.End ℂ V)

variable {hb : ℂ} {P d : Fin 3 → ℤ → Module.End ℂ V}

/-- (1/2π)P_i ∓ q_j′ の係数（定義）。e^{−iσnx} の係数 -/
noncomputable def lc (P d : Fin 3 → ℤ → Module.End ℂ V) (i j : Fin 3) (σ : ℤ) (s : ℂ) (n : ℤ) : Module.End ℂ V :=
  (1 / (2 * Real.pi) : ℂ) • P i (-(σ * n)) + s • d j (-(σ * n))

theorem lc_comm (h : Can hb P d) (i j i' j' : Fin 3) (σ σ' : ℤ) (s s' : ℂ) (m n : ℤ) :
    lc P d i j σ s m * lc P d i' j' σ' s' n = lc P d i' j' σ' s' n * lc P d i j σ s m
      + ((1 / (2 * Real.pi) : ℂ) * (s * (if j = i' ∧ σ * m + σ' * n = 0 then hb * (σ * m) else 0)
        - s' * (if j' = i ∧ σ * m + σ' * n = 0 then hb * (σ' * n) else 0))) • 1 := by
  have e1 := h.dp j i' (-(σ * m)) (-(σ' * n))
  have e2 := h.dp j' i (-(σ' * n)) (-(σ * m))
  have c1 : (if j = i' ∧ -(σ * m) + -(σ' * n) = 0 then -(hb * ((-(σ * m) : ℤ) : ℂ)) else 0)
      = if j = i' ∧ σ * m + σ' * n = 0 then hb * (σ * m) else 0 := by
    refine (if_congr ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩ ?_ rfl)
    push_cast; ring
  have c2 : (if j' = i ∧ -(σ' * n) + -(σ * m) = 0 then -(hb * ((-(σ' * n) : ℤ) : ℂ)) else 0)
      = if j' = i ∧ σ * m + σ' * n = 0 then hb * (σ' * n) else 0 := by
    refine (if_congr ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩ ?_ rfl)
    push_cast; ring
  rw [c1] at e1
  rw [c2] at e2
  have e3 : P i (-(σ * m)) * d j' (-(σ' * n)) = d j' (-(σ' * n)) * P i (-(σ * m))
      - (if j' = i ∧ σ * m + σ' * n = 0 then hb * (σ' * n) else 0) • 1 := by rw [e2]; abel
  unfold lc
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [h.pp i i', h.dd j j', e1, e3]
  module

/-- J, K, C の係数を規格化した j, k, w（定義） -/
noncomputable def jj (P d : Fin 3 → ℤ → Module.End ℂ V) (lam : ℂ) (σ : ℤ) (n : ℤ) : Module.End ℂ V :=
  lam⁻¹ • lc P d 1 0 σ (-σ) n
noncomputable def kk (P d : Fin 3 → ℤ → Module.End ℂ V) (mu : ℂ) (σ : ℤ) (n : ℤ) : Module.End ℂ V :=
  (-mu⁻¹) • lc P d 0 1 σ (-σ) n
noncomputable def ww (P d : Fin 3 → ℤ → Module.End ℂ V) (nu : ℂ) (σ : ℤ) (n : ℤ) : Module.End ℂ V :=
  (nu⁻¹ * h2) • lc P d 2 2 σ σ n

theorem smul_two (a b : ℂ) (X Y Z : Module.End ℂ V) (t : ℂ) (h : X * Y = Y * X + t • 1) :
    (a • X) * (b • Y) = (b • Y) * (a • X) + (a * b * t) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [h]
  module

theorem sig {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) : σ * m + σ * n = 0 ↔ m + n = 0 := by
  rcases hσ with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem jk_can (h : Can hb P d) {lam mu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (m n : ℤ) : jj P d lam σ m * kk P d mu σ n = kk P d mu σ n * jj P d lam σ m
      + (if m + n = 0 then (m : ℂ) else 0) • 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold jj kk
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 1 0 0 1 σ σ (-σ) (-σ) m n)]
  congr 2
  simp only [true_and, sig hσ]
  by_cases h0 : m + n = 0
  · have hn : (n : ℂ) = -m := by
      have : n = -m := by omega
      rw [this]; push_cast; rfl
    have hs : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hi : lam⁻¹ * mu⁻¹ = Real.pi / hb := by rw [← mul_inv, hl, inv_div]
    simp only [if_pos h0, hn]
    have : lam⁻¹ * -mu⁻¹ * (1 / (2 * Real.pi) * (-σ * (hb * (σ * m)) - -σ * (hb * (σ * -m))))
        = (lam⁻¹ * mu⁻¹) * (σ * σ) * (hb * m / Real.pi) := by
      field_simp
      ring
    rw [this, hi, hs]
    field_simp
    ring
  · simp only [if_neg h0]
    ring

theorem jj_can (h : Can hb P d) (lam : ℂ) (σ σ' m n : ℤ) :
    jj P d lam σ m * jj P d lam σ' n = jj P d lam σ' n * jj P d lam σ m := by
  unfold jj
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 1 0 1 0 σ σ' (-σ) (-σ') m n)]
  simp

theorem kk_can (h : Can hb P d) (mu : ℂ) (σ σ' m n : ℤ) :
    kk P d mu σ m * kk P d mu σ' n = kk P d mu σ' n * kk P d mu σ m := by
  unfold kk
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 0 1 0 1 σ σ' (-σ) (-σ') m n)]
  simp

theorem jw_can (h : Can hb P d) (lam nu : ℂ) (σ σ' m n : ℤ) :
    jj P d lam σ m * ww P d nu σ' n = ww P d nu σ' n * jj P d lam σ m := by
  unfold jj ww
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 1 0 2 2 σ σ' (-σ) σ' m n)]
  simp

theorem kw_can (h : Can hb P d) (mu nu : ℂ) (σ σ' m n : ℤ) :
    kk P d mu σ m * ww P d nu σ' n = ww P d nu σ' n * kk P d mu σ m := by
  unfold kk ww
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 0 1 2 2 σ σ' (-σ) σ' m n)]
  simp

theorem ww_can (h : Can hb P d) {nu : ℂ} (hh : hb ≠ 0) (hn : nu * nu = hb / (2 * Real.pi)) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) : ww P d nu σ m * ww P d nu σ n = ww P d nu σ n * ww P d nu σ m
      + (if m + n = 0 then (m : ℂ) else 0) • 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold ww
  rw [smul_two _ _ _ _ 0 _ (lc_comm h 2 2 2 2 σ σ σ σ m n)]
  congr 2
  simp only [true_and, sig hσ]
  by_cases h0 : m + n = 0
  · have hn' : (n : ℂ) = -m := by
      have : n = -m := by omega
      rw [this]; push_cast; rfl
    have hs : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hi : nu⁻¹ * nu⁻¹ = 2 * Real.pi / hb := by rw [← mul_inv, hn, inv_div]
    simp only [if_pos h0, hn']
    have : nu⁻¹ * h2 * (nu⁻¹ * h2) * (1 / (2 * Real.pi) * (σ * (hb * (σ * m)) - σ * (hb * (σ * -m))))
        = (nu⁻¹ * nu⁻¹) * (h2 * h2) * (σ * σ) * (hb * m / Real.pi) := by
      field_simp
      ring
    rw [this, hi, hs, h2_sq]
    field_simp
    ring
  · simp only [if_neg h0]
    ring

/-- 反対の向きの j と k、w と w は交換する -/
theorem opposite (h : Can hb P d) (lam mu nu : ℂ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) :
    jj P d lam σ m * kk P d mu (-σ) n = kk P d mu (-σ) n * jj P d lam σ m ∧
    ww P d nu σ m * ww P d nu (-σ) n = ww P d nu (-σ) n * ww P d nu σ m := by
  have hi : σ * m + -σ * n = 0 ↔ m = n := by
    rcases hσ with rfl | rfl <;> constructor <;> intro h <;> linarith
  constructor
  · unfold jj kk
    rw [smul_two _ _ _ _ 0 _ (lc_comm h 1 0 0 1 σ (-σ) (-σ) (-((-σ : ℤ) : ℂ)) m n)]
    simp only [true_and, hi]
    by_cases h0 : m = n
    · subst h0
      simp only [if_true]
      refine add_right_eq_self.mpr ?_
      convert zero_smul ℂ _
      push_cast
      ring
    · simp [h0]
  · unfold ww
    rw [smul_two _ _ _ _ 0 _ (lc_comm h 2 2 2 2 σ (-σ) σ ((-σ : ℤ) : ℂ) m n)]
    simp only [true_and, hi]
    by_cases h0 : m = n
    · subst h0
      simp only [if_true]
      refine add_right_eq_self.mpr ?_
      convert zero_smul ℂ _
      push_cast
      ring
    · simp [h0]

/-- 点ごとの分解：(ΛH + σH_x)/2 = −½JK + ½C² − (σ/2)(J′ + αK′)。U の項は除く。
    引数は P_X, P_ρ, P_φ, X′, ρ′, φ′ と、二階の量 X″, ρ″, P_X′, P_ρ′ の値 -/
theorem split (pX pr pf dX dr df ddX ddr pX' pr' al σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ((-pr * pX - dX * dr + ddX + al * ddr + pf ^ 2 / 2 + df ^ 2 / 2)
      + σ * (pX * dX + pr * dr + pf * df - pr' - al * pX')) / 2
      = -(1 / 2) * ((pr - σ * dX) * (pX - σ * dr)) + (1 / 2) * ((pf + σ * df) ^ 2 / 2)
        - σ / 2 * ((pr' - σ * ddX) + al * (pX' - σ * ddr)) := by
  rcases hσ with rfl | rfl <;> ring

/-- 二次の部分の係数：2π(−½·λj·(−μk) + ½·νw·νw) = ħ(jk + ½ww) -/
theorem mode_quad {lam mu nu : ℂ} (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi))
    (j k w w' : Module.End ℂ V) :
    (2 * Real.pi : ℂ) • ((-(1 / 2) : ℂ) • ((lam • j) * ((-mu) • k)) + (1 / 2 : ℂ) • ((nu • w) * (nu • w')))
      = hb • (j * k + (1 / 2 : ℂ) • (w * w')) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 : (2 * Real.pi : ℂ) * (-(1 / 2) * (lam * -mu)) = hb := by
    have : (2 * Real.pi : ℂ) * (-(1 / 2) * (lam * -mu)) = Real.pi * (lam * mu) := by ring
    rw [this, hl]; field_simp
  have e2 : (2 * Real.pi : ℂ) * (1 / 2 * (nu * nu)) = hb * (1 / 2) := by rw [hn]; field_simp; ring
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  congr 1
  · congr 1 <;> linear_combination e1
  · congr 1 <;> linear_combination e2

/-- 一次の部分の係数：e^{−iσnx} の微分は −iσn 倍なので、−(σ/2)(J′ + αK′) の 2π 倍は ħn(p j + q k) -/
theorem mode_lin {lam mu al : ℂ} (hh : hb ≠ 0) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℤ) (j k : Module.End ℂ V) :
    (2 * Real.pi : ℂ) • ((-(σ / 2) : ℂ) • ((-(Complex.I * σ * n)) • (lam • j) + al • ((-(Complex.I * σ * n)) • ((-mu) • k))))
      = (hb * n) • ((Complex.I * Real.pi * lam / hb) • j + (-(Complex.I * Real.pi * al * mu / hb)) • k) := by
  have hs : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e1 : (2 * Real.pi : ℂ) * (-(σ / 2) * (-(Complex.I * σ * n) * lam)) = hb * n * (Complex.I * Real.pi * lam / hb) := by
    have : hb * n * (Complex.I * Real.pi * lam / hb) = n * (Complex.I * Real.pi * lam) := by field_simp; ring
    rw [this]
    linear_combination (Real.pi * Complex.I * n * lam) * hs
  have e2 : (2 * Real.pi : ℂ) * (-(σ / 2) * (al * (-(Complex.I * σ * n) * -mu)))
      = hb * n * -(Complex.I * Real.pi * al * mu / hb) := by
    have : hb * n * -(Complex.I * Real.pi * al * mu / hb) = -(n * (Complex.I * Real.pi * al * mu)) := by field_simp; ring
    rw [this]
    linear_combination (-(Real.pi * Complex.I * n * al * mu)) * hs
  simp only [smul_smul, smul_add]
  congr 1
  · congr 1 <;> linear_combination e1
  · congr 1 <;> linear_combination e2

/-! ### 相互作用との交換関係 -/

/-- 指数関数の成分 e^{e_0X + e_1ρ + e_2φ} の係数と、場の交換関係（定義） -/
structure CU (hb : ℂ) (P d : Fin 3 → ℤ → Module.End ℂ V) (U : ℤ → Module.End ℂ V) (e : Fin 3 → ℂ) : Prop where
  p : ∀ i n s, P i n * U s = U s * P i n + (-(Complex.I * hb * e i)) • U (s + n)
  d : ∀ i n s, d i n * U s = U s * d i n

variable {U : ℤ → Module.End ℂ V} {e : Fin 3 → ℂ}

theorem lc_U (h : CU hb P d U e) (i j : Fin 3) (σ : ℤ) (s : ℂ) (n r : ℤ) :
    lc P d i j σ s n * U (-(σ * r)) = U (-(σ * r)) * lc P d i j σ s n
      + (-(Complex.I * hb * e i / (2 * Real.pi))) • U (-(σ * (r + n))) := by
  unfold lc
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, h.p, h.d, show -(σ * r) + -(σ * n) = -(σ * (r + n)) by ring]
  simp only [mul_add, mul_smul_comm, smul_add]
  module

/-- [j_n, U] の係数は −iħe_1/(2πλ)。U の番号は e^{−iσrx} の係数を r とする -/
theorem charge_j (h : CU hb P d U e) (lam : ℂ) (σ n r : ℤ) :
    jj P d lam σ n * U (-(σ * r)) = U (-(σ * r)) * jj P d lam σ n
      + (-(Complex.I * hb * e 1 / (2 * Real.pi * lam))) • U (-(σ * (r + n))) := by
  unfold jj
  rw [smul_mul_assoc, lc_U h, mul_smul_comm, smul_add, smul_smul]
  congr 2
  rw [mul_neg, inv_mul_eq_div, div_div]

theorem charge_k (h : CU hb P d U e) (mu : ℂ) (σ n r : ℤ) :
    kk P d mu σ n * U (-(σ * r)) = U (-(σ * r)) * kk P d mu σ n
      + (Complex.I * hb * e 0 / (2 * Real.pi * mu)) • U (-(σ * (r + n))) := by
  unfold kk
  rw [smul_mul_assoc, lc_U h, mul_smul_comm, smul_add, smul_smul]
  congr 2
  rw [neg_mul_neg, inv_mul_eq_div, div_div]

theorem charge_w (h : CU hb P d U e) (nu : ℂ) (σ n r : ℤ) :
    ww P d nu σ n * U (-(σ * r)) = U (-(σ * r)) * ww P d nu σ n
      + (-(Complex.I * hb * e 2 * h2 / (2 * Real.pi * nu))) • U (-(σ * (r + n))) := by
  unfold ww
  rw [smul_mul_assoc, lc_U h, mul_smul_comm, smul_add, smul_smul]
  congr 2
  rw [mul_neg, mul_assoc, inv_mul_eq_div, ← mul_div_assoc, div_div]
  congr 2
  ring

end CFT.CanM
