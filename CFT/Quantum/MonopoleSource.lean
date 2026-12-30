/-
  XI.7-B の重力の部分、3 段目:重力から来る源の評価

  結合を α² = ε² とし、平坦な解からのずれを
    W = W₀ + ε w̃、h = h₀ + ε k̃、F = W' + Wh = ε p̃、K = r²h' − (1 − W²) = ε q̃、質量関数 m = ε² m̃
  とおく。X = √r、Z = √(1 + r)、e = e^{−r/2} として、五つの数 v₀ … v₄(|v_i| ≤ R)で
    w̃ = X³e v₀、k̃ = X Z⁻³ v₁、p̃ = X²e v₂、q̃ = X⁴Z⁻⁴ v₃、m̃ = X⁴Z⁻⁴ v₄
  と書く。このとき
    mass  = N W'² + (1 − W²)²/(2r²) + N (r²h')²/(2r²) + W²h²(m̃' = mass)
    src1  = [F' − (h₀F + W₀K/r²)]/ε² = k̃p̃ + w̃q̃/r² + s₁/ε²
    src2  = [K'/2 − W₀F]/ε² = w̃p̃ + s₂/(2ε²)
  (s₁、s₂ は MonopoleGravityLinear の重力の項。割った後の方程式は p̃' = h₀p̃ + W₀q̃/r² + ε src1、(q̃/2)' = W₀p̃ + ε src2)
  の大きさと、v についての Lipschitz の評価を示す。

  定理:
    * cl_mass:|mass| ≤ C r/ρ³、差は C ε r/ρ³ |v − v'|
    * cl_src1:|src1| ≤ C √r e、差は C √r e |v − v'|
    * cl_src2:|src2| ≤ C X³Z⁻⁷、差は C X³Z⁻⁷ |v − v'|
  C は R だけによる(ε、r によらない)。条件は 0 < ε ≤ 1、εR ≤ 1。|v − v'| は成分の差の最大値。

  断り:mass と pee(N'/N + σ'/σ)は、Einstein の方程式の m'、σ'/σ の式を定義に書き込んだもので、4 次元からは導いていない
  (α² = 4πG、ゲージ結合 1、Higgs の遠方の値 1)。源の評価だけ。重力を入れた解の存在はこのファイルでは示していない(`MonopoleGravity`)。
-/
import CFT.Quantum.MonopoleGreen

namespace CFT.PsMonopole

open Real Set

/-! ### 重み X^a Z^b e^c -/

/-- X = √r -/
noncomputable def xx (r : ℝ) : ℝ := √r
/-- Z = √(1 + r) -/
noncomputable def zz (r : ℝ) : ℝ := √(1 + r)

variable {r : ℝ}

theorem xx_pos (hr : 0 < r) : 0 < xx r := sqrt_pos.mpr hr
theorem zz_pos (hr : 0 < r) : 0 < zz r := sqrt_pos.mpr (by linarith)
theorem xx_sq (hr : 0 < r) : xx r ^ 2 = r := sq_sqrt hr.le
theorem zz_sq (hr : 0 < r) : zz r ^ 2 = 1 + r := sq_sqrt (by linarith)
theorem one_le_zz (hr : 0 < r) : 1 ≤ zz r := one_le_sqrt.mpr (by linarith)
theorem xx_le_zz (r : ℝ) : xx r ≤ zz r := sqrt_le_sqrt (by linarith)

/-- Z⁸ e ≤ 4096 -/
theorem zz8 (hr : 0 < r) : zz r ^ 8 * ee r ≤ 4096 := by
  have h1 : 1 + r ≤ 8 * exp (r / 8) := by linarith [add_one_le_exp (r / 8)]
  have h2 : (1 + r) ^ 4 ≤ (8 * exp (r / 8)) ^ 4 := by gcongr
  have h3 : exp (r / 8) ^ 4 * ee r = 1 := by
    rw [ee, ← exp_nat_mul, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
  have e : zz r ^ 8 = (1 + r) ^ 4 := by rw [← zz_sq hr]; ring
  calc zz r ^ 8 * ee r ≤ (8 * exp (r / 8)) ^ 4 * ee r := by
        rw [e]; exact mul_le_mul_of_nonneg_right h2 (ee_pos r).le
    _ = 4096 * (exp (r / 8) ^ 4 * ee r) := by ring
    _ = 4096 := by rw [h3, mul_one]

/-- 重み -/
noncomputable def wz (a b : ℤ) (c : ℕ) (r : ℝ) : ℝ := xx r ^ a * zz r ^ b * ee r ^ c

theorem wz_pos (hr : 0 < r) (a b : ℤ) (c : ℕ) : 0 < wz a b c r := by
  have h1 := xx_pos hr
  have h2 := zz_pos hr
  have h3 := ee_pos r
  unfold wz; positivity

theorem wz_mul (hr : 0 < r) (a b a' b' : ℤ) (c c' : ℕ) :
    wz a b c r * wz a' b' c' r = wz (a + a') (b + b') (c + c') r := by
  unfold wz
  rw [zpow_add₀ (xx_pos hr).ne', zpow_add₀ (zz_pos hr).ne', pow_add]; ring

/-- 重みの比較 -/
theorem wz_mono (hr : 0 < r) {a b a' b' : ℤ} {c c' : ℕ} (ha : a' ≤ a) (hc : c' ≤ c)
    (h : a - a' + b - b' ≤ 8 * ((c : ℤ) - c')) :
    wz a b c r ≤ 4096 ^ (c - c') * wz a' b' c' r := by
  have hX := xx_pos hr
  have hZ := zz_pos hr
  have he := ee_pos r
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = a' + n := ⟨(a - a').toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = c' + m := ⟨c - c', by omega⟩
  have h1 : xx r ^ (n : ℤ) ≤ zz r ^ (n : ℤ) := by
    rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ hX.le (xx_le_zz r) n
  have h2 : zz r ^ ((n : ℤ) + b - b') ≤ zz r ^ (8 * m : ℤ) :=
    zpow_le_zpow_right₀ (one_le_zz hr) (by push_cast at h; omega)
  have h3 : zz r ^ (8 * m : ℤ) * ee r ^ m ≤ 4096 ^ m := by
    have e : zz r ^ (8 * m : ℤ) * ee r ^ m = (zz r ^ 8 * ee r) ^ m := by
      rw [mul_pow, ← pow_mul, ← zpow_natCast (zz r) (8 * m)]; push_cast; rfl
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (zz8 hr) m
  have h4 : 0 < wz a' b' c' r := wz_pos hr _ _ _
  have e1 : wz (a' + n) b (c' + m) r
      = wz a' b' c' r * (xx r ^ (n : ℤ) * zz r ^ (b - b') * ee r ^ m) := by
    unfold wz
    rw [zpow_add₀ hX.ne', pow_add, zpow_sub₀ hZ.ne']; field_simp; ring
  have e2 : xx r ^ (n : ℤ) * zz r ^ (b - b') * ee r ^ m ≤ 4096 ^ m := by
    calc _ ≤ zz r ^ (n : ℤ) * zz r ^ (b - b') * ee r ^ m := by gcongr
      _ = zz r ^ ((n : ℤ) + b - b') * ee r ^ m := by
          rw [← zpow_add₀ hZ.ne']; congr 2; ring
      _ ≤ zz r ^ (8 * m : ℤ) * ee r ^ m := by gcongr
      _ ≤ _ := h3
  rw [e1, Nat.add_sub_cancel_left, mul_comm (4096 ^ m) _]
  exact mul_le_mul_of_nonneg_left e2 h4.le

/-! ### 評価のための述語 -/

/-- ε の範囲 -/
structure Adm (R ε : ℝ) : Prop where
  pos : 0 < ε
  le1 : ε ≤ 1
  leR : ε * R ≤ 1

/-- |F| ≤ C X^a Z^b e^c、|F(v) − F(v')| ≤ C ε^n X^a Z^b e^c |v − v'|、連続な v を入れると r について連続 -/
structure Cl (R : ℝ) (n : ℕ) (a b : ℤ) (c : ℕ) (F : ℝ → ℝ → (Fin 5 → ℝ) → ℝ) : Prop where
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm R ε → 0 < r →
    (∀ i, |v i| ≤ R) → (∀ i, |v' i| ≤ R) → (∀ i, |v i - v' i| ≤ D) →
    |F ε r v| ≤ C * wz a b c r ∧ |F ε r v - F ε r v'| ≤ C * (ε ^ n * wz a b c r * D)
  cont : ∀ (ε : ℝ) (V : Fin 5 → ℝ → ℝ), Adm R ε → (∀ i, ContinuousOn (V i) (Ioi 0)) →
    (∀ i r, 0 < r → |V i r| ≤ R) → ContinuousOn (fun r => F ε r fun i => V i r) (Ioi 0)

variable {R : ℝ} {n : ℕ} {a b a' b' : ℤ} {c c' : ℕ} {F G : ℝ → ℝ → (Fin 5 → ℝ) → ℝ}

theorem D_nonneg {v v' : Fin 5 → ℝ} {D : ℝ} (h : ∀ i, |v i - v' i| ≤ D) : 0 ≤ D :=
  (abs_nonneg _).trans (h 0)

theorem Cl.add (hF : Cl R n a b c F) (hG : Cl R n a b c G) :
    Cl R n a b c (fun ε r v => F ε r v + G ε r v) := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  obtain ⟨C2, h2, H2⟩ := hG.bd
  refine ⟨⟨C1 + C2, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩,
    fun ε V hε hV hb => (hF.cont ε V hε hV hb).add (hG.cont ε V hε hV hb)⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  obtain ⟨b1, b2⟩ := H2 ε r v v' D hε hr hv hv' hD
  constructor
  · refine (abs_add _ _).trans ?_
    linarith
  · have e : F ε r v + G ε r v - (F ε r v' + G ε r v') = (F ε r v - F ε r v') + (G ε r v - G ε r v') := by ring
    rw [e]
    refine (abs_add _ _).trans ?_
    linarith

theorem Cl.neg (hF : Cl R n a b c F) : Cl R n a b c (fun ε r v => -F ε r v) := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  refine ⟨⟨C1, h1, fun ε r v v' D hε hr hv hv' hD => ?_⟩, fun ε V hε hV hb => (hF.cont ε V hε hV hb).neg⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  refine ⟨by rwa [abs_neg], ?_⟩
  rw [neg_sub_neg, abs_sub_comm]; exact a2

theorem Cl.sub (hF : Cl R n a b c F) (hG : Cl R n a b c G) :
    Cl R n a b c (fun ε r v => F ε r v - G ε r v) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Cl.mul (hF : Cl R n a b c F) (hG : Cl R n a' b' c' G) :
    Cl R n (a + a') (b + b') (c + c') (fun ε r v => F ε r v * G ε r v) := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  obtain ⟨C2, h2, H2⟩ := hG.bd
  refine ⟨⟨2 * C1 * C2, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩,
    fun ε V hε hV hb => (hF.cont ε V hε hV hb).mul (hG.cont ε V hε hV hb)⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  obtain ⟨b1, b2⟩ := H2 ε r v v' D hε hr hv hv' hD
  obtain ⟨a3, -⟩ := H1 ε r v' v' 0 hε hr hv' hv' (by simp)
  have hD0 := D_nonneg hD
  have hw := wz_pos hr a b c
  have hw' := wz_pos hr a' b' c'
  have hε0 := pow_pos hε.pos n
  rw [← wz_mul hr]
  constructor
  · rw [abs_mul]
    calc |F ε r v| * |G ε r v| ≤ C1 * wz a b c r * (C2 * wz a' b' c' r) := by gcongr
      _ = C1 * C2 * (wz a b c r * wz a' b' c' r) := by ring
      _ ≤ 2 * C1 * C2 * (wz a b c r * wz a' b' c' r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg h1 h2]
  · have e : F ε r v * G ε r v - F ε r v' * G ε r v'
        = (F ε r v - F ε r v') * G ε r v + F ε r v' * (G ε r v - G ε r v') := by ring
    rw [e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ C1 * (ε ^ n * wz a b c r * D) * (C2 * wz a' b' c' r)
          + C1 * wz a b c r * (C2 * (ε ^ n * wz a' b' c' r * D)) := by gcongr
      _ = _ := by ring

theorem Cl.mono (hF : Cl R n a b c F) (ha : a' ≤ a) (hc : c' ≤ c)
    (h : a - a' + b - b' ≤ 8 * ((c : ℤ) - c')) : Cl R n a' b' c' F := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  refine ⟨⟨C1 * 4096 ^ (c - c'), by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩, hF.cont⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  have hm := wz_mono hr ha hc h
  have hD0 := D_nonneg hD
  have hε0 := pow_pos hε.pos n
  constructor
  · calc _ ≤ _ := a1
      _ ≤ C1 * (4096 ^ (c - c') * wz a' b' c' r) := mul_le_mul_of_nonneg_left hm h1
      _ = _ := by ring
  · calc _ ≤ _ := a2
      _ ≤ C1 * (ε ^ n * (4096 ^ (c - c') * wz a' b' c' r) * D) := by gcongr
      _ = _ := by ring

/-- ε を掛けると、差の評価に ε がつく -/
theorem Cl.eps (hF : Cl R 0 a b c F) : Cl R 1 a b c (fun ε r v => ε * F ε r v) := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  refine ⟨⟨C1, h1, fun ε r v v' D hε hr hv hv' hD => ?_⟩,
    fun ε V hε hV hb => continuousOn_const.mul (hF.cont ε V hε hV hb)⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  have h0 := hε.pos
  constructor
  · rw [abs_mul, abs_of_pos h0]
    calc ε * |F ε r v| ≤ 1 * |F ε r v| := mul_le_mul_of_nonneg_right hε.le1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact a1
  · rw [← mul_sub, abs_mul, abs_of_pos h0]
    calc _ ≤ ε * (C1 * (ε ^ 0 * wz a b c r * D)) := mul_le_mul_of_nonneg_left a2 h0.le
      _ = _ := by ring

theorem Cl.weak (hF : Cl R 1 a b c F) : Cl R 0 a b c F := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  refine ⟨⟨C1, h1, fun ε r v v' D hε hr hv hv' hD => ?_⟩, hF.cont⟩
  obtain ⟨a1, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
  refine ⟨a1, a2.trans ?_⟩
  have hw := wz_pos hr a b c
  have hD0 := D_nonneg hD
  have h2 : ε ^ 1 ≤ ε ^ 0 := by simpa using hε.le1
  gcongr

/-- v によらない関数 -/
theorem Cl.fn {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r, 0 < r → |φ r| ≤ C * wz a b c r) : Cl R n a b c (fun _ r _ => φ r) := by
  refine ⟨⟨C, hC, fun ε r v v' D hε hr hv hv' hD => ⟨h r hr, ?_⟩⟩, fun _ _ _ _ _ => hφ⟩
  have hw := wz_pos hr a b c
  have hD0 := D_nonneg hD
  have hε0 := pow_pos hε.pos n
  rw [sub_self, abs_zero]; positivity

/-- v の成分 -/
theorem Cl.var (i : Fin 5) : Cl R 0 0 0 0 (fun _ _ v => v i) := by
  refine ⟨⟨|R| + 1, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩, fun _ V _ hV _ => hV i⟩
  have hD0 := D_nonneg hD
  have e : wz 0 0 0 r = 1 := by simp [wz]
  rw [e]
  constructor
  · linarith [hv i, le_abs_self R]
  · have h2 : D ≤ (|R| + 1) * D := by nlinarith [abs_nonneg R]
    simpa using (hD i).trans h2

/-- 重みそのもの -/
theorem Cl.wt (a b : ℤ) (c : ℕ) : Cl R n a b c (fun _ r _ => wz a b c r) := by
  refine Cl.fn ?_ zero_le_one fun r hr => by rw [one_mul, abs_of_pos (wz_pos hr a b c)]
  have h1 : ContinuousOn xx (Ioi 0) := continuous_sqrt.continuousOn
  have h2 : ContinuousOn zz (Ioi 0) := (continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
  have h3 : ContinuousOn ee (Ioi 0) := fun x _ => (ee_hasDerivAt x).continuousAt.continuousWithinAt
  exact ((h1.zpow₀ a fun x hx => Or.inl (xx_pos hx).ne').mul
    (h2.zpow₀ b fun x hx => Or.inl (zz_pos hx).ne')).mul (h3.pow c)

/-- 定数 -/
theorem Cl.const (k : ℝ) : Cl R n 0 0 0 (fun _ _ _ => k) :=
  Cl.fn continuousOn_const (abs_nonneg k) fun r _ => by simp [wz]

theorem Cl.smul (k : ℝ) (hF : Cl R n a b c F) : Cl R n a b c (fun ε r v => k * F ε r v) := by
  simpa using (Cl.const (R := R) (n := n) k).mul hF

/-- 1/r^j -/
theorem Cl.rinv (j : ℕ) : Cl R n (-(2 * j)) 0 0 (fun _ r _ => 1 / r ^ j) := by
  refine Cl.fn ?_ zero_le_one fun r hr => ?_
  · exact continuousOn_const.div (continuousOn_id.pow j) fun x hx => pow_ne_zero j (ne_of_gt hx)
  · have h0 := xx_pos hr
    rw [abs_of_pos (by positivity), one_mul, wz, zpow_neg, zpow_zero, pow_zero, mul_one, mul_one,
      one_div]
    refine le_of_eq ?_
    congr 1
    rw [← xx_sq hr, ← pow_mul, ← zpow_natCast]
    congr 1
    rw [xx_sq hr]

/-- 逆数(F ≥ 1/2) -/
theorem Cl.inv (hF : Cl R n 0 0 0 F)
    (h : ∀ (ε r : ℝ) (v : Fin 5 → ℝ), Adm R ε → 0 < r → (∀ i, |v i| ≤ R) → 1 / 2 ≤ F ε r v) :
    Cl R n 0 0 0 (fun ε r v => (F ε r v)⁻¹) := by
  obtain ⟨C1, h1, H1⟩ := hF.bd
  refine ⟨⟨4 * C1 + 2, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩, fun ε V hε hV hb => ?_⟩
  · obtain ⟨-, a2⟩ := H1 ε r v v' D hε hr hv hv' hD
    have e : wz 0 0 0 r = 1 := by simp [wz]
    have p1 := h ε r v hε hr hv
    have p2 := h ε r v' hε hr hv'
    have hD0 := D_nonneg hD
    have hε0 := pow_pos hε.pos n
    rw [e] at a2 ⊢
    generalize F ε r v = x at *
    generalize F ε r v' = y at *
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    constructor
    · rw [abs_of_pos (inv_pos.mpr hx)]
      have : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx two_pos]; linarith
      linarith
    · have e2 : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by field_simp
      have hx2 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx two_pos]; linarith
      have hy2 : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy two_pos]; linarith
      have hx3 := inv_pos.mpr hx
      have hy3 := inv_pos.mpr hy
      rw [e2, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hx3 hy3)]
      have h4 : x⁻¹ * y⁻¹ ≤ 2 * 2 := by gcongr
      have h5 : 0 ≤ ε ^ n * 1 * D := by positivity
      calc |x - y| * (x⁻¹ * y⁻¹) ≤ C1 * (ε ^ n * 1 * D) * (2 * 2) := by gcongr
        _ ≤ _ := by nlinarith
  · refine (hF.cont ε V hε hV hb).inv₀ fun x hx => ?_
    have := h ε x (fun i => V i x) hε hx fun i => hb i x hx
    linarith

/-! ### 平坦な解の大きさ -/

theorem wz_even (hr : 0 < r) (i j c : ℕ) :
    wz (2 * i) (-(2 * j)) c r = r ^ i / (1 + r) ^ j * ee r ^ c := by
  have h1 : xx r ^ (2 * (i : ℤ)) = r ^ i := by
    have e : (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) := by push_cast; rfl
    rw [e, zpow_natCast, pow_mul, xx_sq hr]
  have h2 : zz r ^ (2 * (j : ℤ)) = (1 + r) ^ j := by
    have e : (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) := by push_cast; rfl
    rw [e, zpow_natCast, pow_mul, zz_sq hr]
  rw [wz, zpow_neg, h1, h2, div_eq_mul_inv]

theorem cl_W0 : Cl R n 0 3 1 (fun _ r _ => psW r) := by
  have h : Cl R n 0 2 2 (fun _ r _ => psW r) := by
    refine Cl.fn psW_contDiff.continuous.continuousOn zero_le_two fun r hr => ?_
    have e : wz 0 2 2 r = (1 + r) * ee r ^ 2 := by
      have e1 : zz r ^ (2 : ℤ) = 1 + r := by
        have e2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
        rw [e2, zpow_natCast, zz_sq hr]
      rw [wz, e1, zpow_zero, one_mul]
    rw [e, abs_of_pos (ps_bounds hr).1.1, ← ee_sq]
    linarith [bd_W hr]
  exact h.mono (by omega) (by omega) (by omega)

theorem cl_h0 : Cl R n 1 (-1) 0 (fun _ r _ => psh r) := by
  have h : Cl R n (2 * (1 : ℕ)) (-(2 * (1 : ℕ))) 0 (fun _ r _ => psh r) := by
    refine Cl.fn psh_contDiff.continuous.continuousOn zero_le_two fun r hr => ?_
    rw [wz_even hr, abs_of_nonneg (h_nonneg hr)]
    refine (bd_h hr).trans (le_of_eq ?_)
    simp; ring
  exact h.mono (by omega) (by omega) (by omega)

/-- 1 − W ≤ r² -/
theorem one_sub_W (hr : 0 < r) : 1 - psW r ≤ r ^ 2 := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have hc := cosh_pos r
  have h1 := sinh_le_mul_cosh hr
  have h2 := cs r
  have h3 : cosh r - 1 ≤ r * sinh r := by
    have h4 : (cosh r - 1) * (cosh r + 1) ≤ r * sinh r * (cosh r + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hs.le, mul_pos hr hs]
    exact le_of_mul_le_mul_right h4 (by linarith)
  rw [psW_eq hr.ne', sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]

theorem cl_U0 : Cl R n 3 (-3) 0 (fun _ r _ => 1 - psW r ^ 2) := by
  have h : Cl R n (2 * (2 : ℕ)) (-(2 * (2 : ℕ))) 0 (fun _ r _ => 1 - psW r ^ 2) := by
    refine Cl.fn (continuous_const.sub (psW_contDiff.continuous.pow 2)).continuousOn
      (show (0 : ℝ) ≤ 8 by norm_num) fun r hr => ?_
    have h0 := (ps_bounds hr).1
    have h1 := one_sub_W hr
    have h2 : 1 - psW r ^ 2 ≤ 2 * (1 - psW r) := by nlinarith
    have h3 : 0 ≤ 1 - psW r ^ 2 := by nlinarith
    rw [wz_even hr, abs_of_nonneg h3, pow_zero, mul_one, mul_div_assoc', le_div_iff₀ (by positivity)]
    rcases le_total r 1 with h4 | h4
    · have h5 : (1 + r) ^ 2 ≤ 4 := by nlinarith
      calc _ ≤ 2 * r ^ 2 * 4 := by gcongr; linarith
        _ = _ := by ring
    · have h5 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      calc _ ≤ 2 * (4 * r ^ 2) := by gcongr; linarith [h0.1]
        _ = _ := by ring
  exact h.mono (by omega) (by omega) (by omega)

/-! ### 重力を入れた場 -/

/-- w̃ -/
noncomputable def tW (_ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := wz 3 0 1 r * v 0
/-- k̃ -/
noncomputable def tK (_ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := wz 1 (-3) 0 r * v 1
/-- p̃ -/
noncomputable def tP (_ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := wz 2 0 1 r * v 2
/-- q̃ -/
noncomputable def tQ (_ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := wz 4 (-4) 0 r * v 3
/-- m̃ -/
noncomputable def tM (_ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := wz 4 (-4) 0 r * v 4

/-- W = W₀ + εw̃ -/
noncomputable def gW (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := psW r + ε * tW ε r v
/-- h = h₀ + εk̃ -/
noncomputable def gH (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := psh r + ε * tK ε r v
/-- W' = εp̃ − Wh -/
noncomputable def gW1 (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := ε * tP ε r v - gW ε r v * gH ε r v
/-- 1 − W² を、小さい部分を分けて書いた形(gU_eq) -/
noncomputable def gU (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  (1 - psW r ^ 2) - ε * (tW ε r v * (2 * psW r + ε * tW ε r v))
/-- r²h' = εq̃ + (1 − W²) -/
noncomputable def gR (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := ε * tQ ε r v + gU ε r v
/-- N = 1 − 2m/r -/
noncomputable def gN (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := 1 - ε * (ε * (2 * (tM ε r v * (1 / r ^ 1))))
/-- m'/α² = N W'² + (1 − W²)²/(2r²) + N(r²h')²/(2r²) + W²h² -/
noncomputable def mass (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  gN ε r v * (gW1 ε r v * gW1 ε r v) + 1 / 2 * (gU ε r v * gU ε r v * (1 / r ^ 2))
    + 1 / 2 * (gN ε r v * (gR ε r v * gR ε r v * (1 / r ^ 2)))
    + gW ε r v * gW ε r v * (gH ε r v * gH ε r v)
/-- (N'/N + σ'/σ)/α²、σ'/σ = α²(2W'²/r + (r²h')²/r³) -/
noncomputable def pee (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  (2 * (tM ε r v * (1 / r ^ 2)) - 2 * (mass ε r v * (1 / r ^ 1))) * (gN ε r v)⁻¹
    + (2 * (gW1 ε r v * gW1 ε r v * (1 / r ^ 1)) + gR ε r v * gR ε r v * (1 / r ^ 3))
/-- (1/N − 1)/α² -/
noncomputable def gG (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ := 2 * (tM ε r v * (1 / r ^ 1)) * (gN ε r v)⁻¹
/-- F' の式の残り -/
noncomputable def src1 (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  tK ε r v * tP ε r v + tW ε r v * tQ ε r v * (1 / r ^ 2)
    - gG ε r v * (gW ε r v * gU ε r v * (1 / r ^ 2)) + gG ε r v * (gW ε r v * (gH ε r v * gH ε r v))
    - pee ε r v * gW1 ε r v
/-- K'/2 の式の残り -/
noncomputable def src2 (ε r : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  tW ε r v * tP ε r v + gG ε r v * (gW ε r v * gW ε r v * gH ε r v)
    - 1 / 2 * (pee ε r v * gR ε r v)

theorem gU_eq (ε r : ℝ) (v : Fin 5 → ℝ) : gU ε r v = 1 - gW ε r v ^ 2 := by
  unfold gU gW; ring

theorem cl_tW : Cl R 0 3 0 1 tW := (Cl.wt 3 0 1).mul (Cl.var 0)
theorem cl_tK : Cl R 0 1 (-3) 0 tK := (Cl.wt 1 (-3) 0).mul (Cl.var 1)
theorem cl_tP : Cl R 0 2 0 1 tP := (Cl.wt 2 0 1).mul (Cl.var 2)
theorem cl_tQ : Cl R 0 4 (-4) 0 tQ := (Cl.wt 4 (-4) 0).mul (Cl.var 3)
theorem cl_tM : Cl R 0 4 (-4) 0 tM := (Cl.wt 4 (-4) 0).mul (Cl.var 4)

theorem cl_gW : Cl R 1 0 3 1 gW :=
  cl_W0.add (cl_tW.eps.mono (by omega) (by omega) (by omega))

theorem cl_gH : Cl R 1 1 (-1) 0 gH :=
  cl_h0.add (cl_tK.eps.mono (by omega) (by omega) (by omega))

theorem cl_gW1 : Cl R 1 1 2 1 gW1 :=
  (cl_tP.eps.mono (by omega) (by omega) (by omega)).sub
    ((cl_gW.mul cl_gH).mono (by omega) (by omega) (by omega))

theorem cl_gU : Cl R 1 3 (-3) 0 gU :=
  cl_U0.sub (((cl_tW.mul ((cl_W0.smul 2).add
    (cl_tW.eps.weak.mono (by omega) (by omega) (by omega)))).eps).mono (by omega) (by omega) (by omega))

theorem cl_gR : Cl R 1 3 (-3) 0 gR :=
  (cl_tQ.eps.mono (by omega) (by omega) (by omega)).add cl_gU

theorem cl_gN : Cl R 1 0 0 0 gN :=
  (Cl.const 1).sub ((((cl_tM.mul (Cl.rinv 1)).smul 2).eps.weak.eps).mono
    (by omega) (by omega) (by omega))

/-- N ≥ 1/2 -/
theorem gN_ge {ε : ℝ} {v : Fin 5 → ℝ} (hε : Adm R ε) (hr : 0 < r) (hv : ∀ i, |v i| ≤ R) :
    1 / 2 ≤ gN ε r v := by
  have h0 := hε.pos
  have e : wz 4 (-4) 0 r = r ^ 2 / (1 + r) ^ 2 := by
    have h := wz_even hr 2 2 0
    simpa using h
  have h1 : ε * v 4 ≤ 1 := by
    calc ε * v 4 ≤ ε * R := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv 4)) h0.le
      _ ≤ 1 := hε.leR
  have h2 : r / (1 + r) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (r - 1)]
  have h3 : ε * (ε * (2 * (tM ε r v * (1 / r ^ 1)))) = 2 * ε * (ε * v 4) * (r / (1 + r) ^ 2) := by
    rw [tM, e]; field_simp; ring
  have h4 : 0 ≤ r / (1 + r) ^ 2 := by positivity
  have h5 : 2 * ε * (ε * v 4) * (r / (1 + r) ^ 2) ≤ 2 * 1 * 1 * (1 / 4) := by
    calc _ ≤ 2 * ε * 1 * (r / (1 + r) ^ 2) := by gcongr
      _ ≤ _ := by have := hε.le1; gcongr
  rw [gN, h3]; linarith

theorem cl_gNi : Cl R 1 0 0 0 (fun ε r v => (gN ε r v)⁻¹) :=
  cl_gN.inv fun _ _ _ hε hr hv => gN_ge hε hr hv

/-- m' の評価:差に ε がつく -/
theorem cl_mass : Cl R 1 2 (-6) 0 mass :=
  ((((cl_gN.mul (cl_gW1.mul cl_gW1)).mono (by omega) (by omega) (by omega)).add
    ((((cl_gU.mul cl_gU).mul (Cl.rinv 2)).smul (1 / 2)).mono
      (by omega) (by omega) (by omega))).add
    (((cl_gN.mul ((cl_gR.mul cl_gR).mul (Cl.rinv 2))).smul (1 / 2)).mono
      (by omega) (by omega) (by omega))).add
    (((cl_gW.mul cl_gW).mul (cl_gH.mul cl_gH)).mono (by omega) (by omega) (by omega))

theorem cl_pee : Cl R 0 0 (-4) 0 pee :=
  (((((cl_tM.mul (Cl.rinv 2)).smul 2).mono (a' := 0) (b' := -4) (c' := 0)
      (by omega) (by omega) (by omega)).sub
    (((cl_mass.weak.mul (Cl.rinv 1)).smul 2).mono
      (by omega) (by omega) (by omega))).mul cl_gNi.weak).add
    ((((cl_gW1.mul cl_gW1).mul (Cl.rinv 1)).smul 2).weak.mono
      (by omega) (by omega) (by omega) |>.add
    (((cl_gR.mul cl_gR).mul (Cl.rinv 3)).weak.mono
      (by omega) (by omega) (by omega)))

theorem cl_gG : Cl R 0 2 (-4) 0 gG :=
  (((cl_tM.mul (Cl.rinv 1)).smul 2).mul cl_gNi.weak).mono
    (by omega) (by omega) (by omega)

/-- F' の式の残りの評価 -/
theorem cl_src1 : Cl R 0 1 0 1 src1 :=
  ((((cl_tK.mul cl_tP).mono (a' := 1) (b' := 0) (c' := 1) (by omega) (by omega) (by omega)).add
    (((cl_tW.mul cl_tQ).mul (Cl.rinv 2)).mono (by omega) (by omega) (by omega))).sub
    ((cl_gG.mul ((cl_gW.weak.mul cl_gU.weak).mul (Cl.rinv 2))).mono
      (by omega) (by omega) (by omega))).add
    ((cl_gG.mul (cl_gW.weak.mul (cl_gH.weak.mul cl_gH.weak))).mono (by omega) (by omega) (by omega)) |>.sub
    ((cl_pee.mul cl_gW1.weak).mono (by omega) (by omega) (by omega))

/-- K'/2 の式の残りの評価 -/
theorem cl_src2 : Cl R 0 3 (-7) 0 src2 :=
  (((cl_tW.mul cl_tP).mono (a' := 3) (b' := -7) (c' := 0) (by omega) (by omega) (by omega)).add
    ((cl_gG.mul ((cl_gW.weak.mul cl_gW.weak).mul cl_gH.weak)).mono (by omega) (by omega) (by omega))).sub
    (((cl_pee.mul cl_gR.weak).smul (1 / 2)).mono (by omega) (by omega) (by omega))

end CFT.PsMonopole
