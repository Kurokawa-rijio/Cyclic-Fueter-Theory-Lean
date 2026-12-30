/-
  XI.7-B の重力の部分、3 段目:重力から来る源の評価

  結合を α² = ε² とし、平坦な解からのずれを
    W = W₀ + ε w̃、h = h₀ + ε k̃、F = W' + Wh = ε p̃、K = r²h' − (1 − W²) = ε q̃、質量関数 m = ε² m̃
  とおく。X = √r、Z = √(1 + r)、e = e^{−r/2} として、五つの数 v₀ … v₄(|v_i| ≤ R)で
    w̃ = X³e v₀、k̃ = X Z⁻³ v₁、p̃ = X²e v₂、q̃ = X⁴Z⁻⁴ v₃、m̃ = X⁴Z⁻⁴ v₄
  と書く。このとき
    mass  = N W'² + (1 − W²)²/(2r²) + N (r²h')²/(2r²) + W²h²(m̃' = mass)
    src1  = s₁/ε²(F' = hF + W K/r² + … を h₀、W₀ の線形の部分と残りに分けたときの残り)
    src2  = 同じく K'/2 の残り
  の大きさと、v についての Lipschitz の評価を示す。

  定理:
    * cl_mass:|mass| ≤ C r/ρ³、差は C ε r/ρ³ |v − v'|
    * cl_src1:|src1| ≤ C √r e、差は C √r e |v − v'|
    * cl_src2:|src2| ≤ C X³Z⁻⁷、差は C X³Z⁻⁷ |v − v'|
  C は R だけによる(ε、r によらない)。条件は 0 < ε ≤ 1、εR ≤ 1。

  断り:源の評価だけ。重力を入れた解の存在はまだ示していない。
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
    rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_left hX.le (xx_le_zz r) n
  have h2 : zz r ^ ((n : ℤ) + b - b') ≤ zz r ^ (8 * m : ℤ) :=
    zpow_le_zpow_right₀ (one_le_zz hr) (by push_cast at h; omega)
  have h3 : zz r ^ (8 * m : ℤ) * ee r ^ m ≤ 4096 ^ m := by
    have e : zz r ^ (8 * m : ℤ) * ee r ^ m = (zz r ^ 8 * ee r) ^ m := by
      rw [mul_pow, ← pow_mul, ← zpow_natCast (zz r) (8 * m)]; push_cast; rfl
    rw [e]
    exact pow_le_pow_left (by positivity) (zz8 hr) m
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

end CFT.PsMonopole
