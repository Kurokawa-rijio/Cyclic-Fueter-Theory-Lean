/-
  XI.7-B の補い:評価の定数を具体的な数で書く

  MonopoleSource の評価(定数は「ある数 C」)を、数のついた形でやり直す。述語
    Ce n a b c B L F : |F| ≤ B·X^a Z^b e^c、|F(v) − F(v')| ≤ L ε^n X^a Z^b e^c |v − v'|(ε ≤ 1/9、|v_i| ≤ 9)
  について、和・積・逆数・重みの比較で B と L がどう変わるかを示し、源の項に順にあてる。

  定理:
    * con_nine:R = 9 のとき、評価の定数は C = 10⁶ でよい

  断り:最良の定数ではない。ここで X = √r、Z = √(1 + r)、e = e^{−r/2}。
-/
import CFT.Quantum.MonopoleFixedPoint
import Mathlib.Data.Complex.ExponentialBounds

namespace CFT.PsMonopole

open Real Set

/-- 大きさ B と変化率 L のついた評価(R = 9) -/
structure Ce (n : ℕ) (a b : ℤ) (c : ℕ) (B L : ℝ) (F : ℝ → ℝ → (Fin 5 → ℝ) → ℝ) : Prop where
  B0 : 0 ≤ B
  L0 : 0 ≤ L
  bd : ∀ (ε r : ℝ) (v v' : Fin 5 → ℝ) (D : ℝ), Adm 9 ε → 0 < r → (∀ i, |v i| ≤ 9) → (∀ i, |v' i| ≤ 9) →
    (∀ i, |v i - v' i| ≤ D) → |F ε r v| ≤ B * wz a b c r ∧ |F ε r v - F ε r v'| ≤ L * (ε ^ n * wz a b c r * D)

variable {n : ℕ} {a b a' b' : ℤ} {c c' : ℕ} {B L B' L' : ℝ} {F G : ℝ → ℝ → (Fin 5 → ℝ) → ℝ} {r : ℝ}

theorem Adm.ninth {ε : ℝ} (h : Adm 9 ε) : ε ≤ 1 / 9 := by linarith [h.leR]

namespace Ce

theorem le (h : Ce n a b c B L F) (hB : B ≤ B') (hL : L ≤ L') : Ce n a b c B' L' F := by
  refine ⟨h.B0.trans hB, h.L0.trans hL, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := h.bd ε r v v' D hε hr hv hv' hD
  have hw := (wz_pos hr a b c).le
  have hD0 := D_nonneg hD
  have hε0 := pow_pos hε.pos n
  exact ⟨a1.trans (mul_le_mul_of_nonneg_right hB hw), a2.trans (mul_le_mul_of_nonneg_right hL (by positivity))⟩

/-- 添字を整える -/
theorem cast (h : Ce n a b c B L F) (ha : a = a') (hb : b = b') (hc : c = c') (hB : B ≤ B') (hL : L ≤ L') :
    Ce n a' b' c' B' L' F := by
  subst ha hb hc; exact h.le hB hL

theorem add (hF : Ce n a b c B L F) (hG : Ce n a b c B' L' G) :
    Ce n a b c (B + B') (L + L') (fun ε r v => F ε r v + G ε r v) := by
  refine ⟨add_nonneg hF.B0 hG.B0, add_nonneg hF.L0 hG.L0, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  obtain ⟨b1, b2⟩ := hG.bd ε r v v' D hε hr hv hv' hD
  constructor
  · refine (abs_add _ _).trans ?_
    linarith
  · have e : F ε r v + G ε r v - (F ε r v' + G ε r v') = (F ε r v - F ε r v') + (G ε r v - G ε r v') := by ring
    rw [e]
    refine (abs_add _ _).trans ?_
    linarith

theorem neg (hF : Ce n a b c B L F) : Ce n a b c B L (fun ε r v => -F ε r v) := by
  refine ⟨hF.B0, hF.L0, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  refine ⟨by rwa [abs_neg], ?_⟩
  rw [neg_sub_neg, abs_sub_comm]; exact a2

theorem sub (hF : Ce n a b c B L F) (hG : Ce n a b c B' L' G) :
    Ce n a b c (B + B') (L + L') (fun ε r v => F ε r v - G ε r v) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem mul (hF : Ce n a b c B L F) (hG : Ce n a' b' c' B' L' G) :
    Ce n (a + a') (b + b') (c + c') (B * B') (L * B' + B * L') (fun ε r v => F ε r v * G ε r v) := by
  have h1 := hF.B0
  have h2 := hG.B0
  have h3 := hF.L0
  have h4 := hG.L0
  refine ⟨by positivity, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  obtain ⟨b1, b2⟩ := hG.bd ε r v v' D hε hr hv hv' hD
  obtain ⟨a3, -⟩ := hF.bd ε r v' v' 0 hε hr hv' hv' (by simp)
  have hD0 := D_nonneg hD
  have hw := wz_pos hr a b c
  have hw' := wz_pos hr a' b' c'
  have hε0 := pow_pos hε.pos n
  rw [← wz_mul hr]
  constructor
  · rw [abs_mul]
    calc |F ε r v| * |G ε r v| ≤ B * wz a b c r * (B' * wz a' b' c' r) := by gcongr
      _ = _ := by ring
  · have e : F ε r v * G ε r v - F ε r v' * G ε r v'
        = (F ε r v - F ε r v') * G ε r v + F ε r v' * (G ε r v - G ε r v') := by ring
    rw [e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ L * (ε ^ n * wz a b c r * D) * (B' * wz a' b' c' r)
          + B * wz a b c r * (L' * (ε ^ n * wz a' b' c' r * D)) := by gcongr
      _ = _ := by ring

/-- ε を掛ける(n = 0 → 1) -/
theorem eps (hF : Ce 0 a b c B L F) : Ce 1 a b c (B / 9) L (fun ε r v => ε * F ε r v) := by
  have h1 := hF.B0
  refine ⟨by positivity, hF.L0, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  have h0 := hε.pos
  have hw := wz_pos hr a b c
  constructor
  · rw [abs_mul, abs_of_pos h0]
    calc ε * |F ε r v| ≤ 1 / 9 * (B * wz a b c r) :=
          mul_le_mul hε.ninth a1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [← mul_sub, abs_mul, abs_of_pos h0]
    calc _ ≤ ε * (L * (ε ^ 0 * wz a b c r * D)) := mul_le_mul_of_nonneg_left a2 h0.le
      _ = _ := by ring

theorem weak (hF : Ce 1 a b c B L F) : Ce 0 a b c B (L / 9) F := by
  have h1 := hF.L0
  refine ⟨hF.B0, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  refine ⟨a1, a2.trans ?_⟩
  have hw := wz_pos hr a b c
  have hD0 := D_nonneg hD
  have h2 := hε.ninth
  calc L * (ε ^ 1 * wz a b c r * D) = ε * (L * (wz a b c r * D)) := by ring
    _ ≤ 1 / 9 * (L * (wz a b c r * D)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- v によらない関数 -/
theorem fn {φ : ℝ → ℝ} (hB : 0 ≤ B) (h : ∀ r, 0 < r → |φ r| ≤ B * wz a b c r) :
    Ce n a b c B 0 (fun _ r _ => φ r) := by
  refine ⟨hB, le_rfl, fun ε r v v' D hε hr hv hv' hD => ⟨h r hr, ?_⟩⟩
  rw [sub_self, abs_zero, zero_mul]

theorem wt (a b : ℤ) (c : ℕ) : Ce n a b c 1 0 (fun _ r _ => wz a b c r) :=
  fn zero_le_one fun r hr => by rw [one_mul, abs_of_pos (wz_pos hr a b c)]

theorem var (i : Fin 5) : Ce 0 0 0 0 9 1 (fun _ _ v => v i) := by
  refine ⟨by norm_num, zero_le_one, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  have e : wz 0 0 0 r = 1 := by simp [wz]
  rw [e]
  exact ⟨by simpa using hv i, by simpa using hD i⟩

theorem const {k : ℝ} (hk : 0 ≤ k) : Ce n 0 0 0 k 0 (fun _ _ _ => k) :=
  fn hk fun r _ => by simp [wz, abs_of_nonneg hk]

theorem smul {k : ℝ} (hk : 0 ≤ k) (hF : Ce n a b c B L F) : Ce n a b c (k * B) (k * L) (fun ε r v => k * F ε r v) := by
  have h := (const (n := n) hk).mul hF
  simpa using h

theorem rinv (j : ℕ) : Ce n (-(2 * j)) 0 0 1 0 (fun _ r _ => 1 / r ^ j) := by
  refine fn zero_le_one fun r hr => ?_
  have h0 := xx_pos hr
  rw [abs_of_pos (by positivity), one_mul, wz, zpow_neg, zpow_zero, pow_zero, mul_one, mul_one, one_div]
  refine le_of_eq ?_
  congr 1
  rw [← xx_sq hr, ← pow_mul, ← zpow_natCast]
  congr 1
  rw [xx_sq hr]

/-- 逆数(F ≥ 1/2) -/
theorem inv (hF : Ce n 0 0 0 B L F)
    (h : ∀ (ε r : ℝ) (v : Fin 5 → ℝ), Adm 9 ε → 0 < r → (∀ i, |v i| ≤ 9) → 1 / 2 ≤ F ε r v) :
    Ce n 0 0 0 2 (4 * L) (fun ε r v => (F ε r v)⁻¹) := by
  have h1 := hF.L0
  refine ⟨by norm_num, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨-, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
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
  have hx2 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx two_pos]; linarith
  have hy2 : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy two_pos]; linarith
  have hx3 := inv_pos.mpr hx
  have hy3 := inv_pos.mpr hy
  constructor
  · rw [abs_of_pos hx3]; linarith
  · have e2 : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by field_simp
    rw [e2, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hx3 hy3)]
    have h4 : x⁻¹ * y⁻¹ ≤ 2 * 2 := by gcongr
    calc |x - y| * (x⁻¹ * y⁻¹) ≤ L * (ε ^ n * 1 * D) * (2 * 2) := by gcongr
      _ = _ := by ring

/-! ### 重みの比較 -/

/-- Z^j e^m ≤ f なら、重みを取り替えられる -/
theorem mono {f : ℝ} (j m : ℕ) (hz : ∀ r, 0 < r → zz r ^ j * ee r ^ m ≤ f) (hF : Ce n a b c B L F)
    (ha : a' ≤ a) (hc : c = c' + m) (hk : a - a' + b - b' ≤ j) : Ce n a' b' c' (B * f) (L * f) F := by
  have h1 := hF.B0
  have h2 := hF.L0
  have f0 : 0 ≤ f := by
    refine le_trans ?_ (hz 1 one_pos)
    have := zz_pos one_pos
    have := ee_pos 1
    positivity
  refine ⟨by positivity, by positivity, fun ε r v v' D hε hr hv hv' hD => ?_⟩
  obtain ⟨a1, a2⟩ := hF.bd ε r v v' D hε hr hv hv' hD
  have hD0 := D_nonneg hD
  have hε0 := pow_pos hε.pos n
  have hX := xx_pos hr
  have hZ := zz_pos hr
  have he := ee_pos r
  have hw' := wz_pos hr a' b' c'
  have cmp : wz a b c r ≤ f * wz a' b' c' r := by
    subst hc
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, a = a' + i := ⟨(a - a').toNat, by omega⟩
    have h3 : xx r ^ (i : ℤ) ≤ zz r ^ (i : ℤ) := by
      rw [zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ hX.le (xx_le_zz r) i
    have h4 : zz r ^ ((i : ℤ) + b - b') ≤ zz r ^ (j : ℤ) :=
      zpow_le_zpow_right₀ (one_le_zz hr) (by omega)
    have e1 : wz (a' + i) b (c' + m) r = wz a' b' c' r * (xx r ^ (i : ℤ) * zz r ^ (b - b') * ee r ^ m) := by
      unfold wz
      rw [zpow_add₀ hX.ne', pow_add, zpow_sub₀ hZ.ne']; field_simp; ring
    have e2 : xx r ^ (i : ℤ) * zz r ^ (b - b') * ee r ^ m ≤ f := by
      calc _ ≤ zz r ^ (i : ℤ) * zz r ^ (b - b') * ee r ^ m := by gcongr
        _ = zz r ^ ((i : ℤ) + b - b') * ee r ^ m := by rw [← zpow_add₀ hZ.ne']; congr 2; ring
        _ ≤ zz r ^ (j : ℤ) * ee r ^ m := by gcongr
        _ ≤ f := by rw [zpow_natCast]; exact hz r hr
    rw [e1, mul_comm f _]
    exact mul_le_mul_of_nonneg_left e2 hw'.le
  constructor
  · calc _ ≤ _ := a1
      _ ≤ B * (f * wz a' b' c' r) := mul_le_mul_of_nonneg_left cmp h1
      _ = _ := by ring
  · calc _ ≤ _ := a2
      _ ≤ L * (ε ^ n * (f * wz a' b' c' r) * D) := by gcongr
      _ = _ := by ring

theorem zee (hr : 0 < r) : zz r * ee r ≤ 1 := by
  have h1 := zz_pos hr
  have h2 := ee_pos r
  have h3 : (zz r * ee r) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, zz_sq hr, one_pow]
    exact rho_ee2 r
  exact le_of_sq_le_sq h3 zero_le_one
  where le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := (abs_le_of_sq_le_sq' h hy).2

/-- a − a' + b − b' ≤ c − c' のときは、定数は変わらない(Z e ≤ 1) -/
theorem m1 (hF : Ce n a b c B L F) (ha : a' ≤ a) (hc : c' ≤ c) (hk : a - a' + b - b' ≤ (c : ℤ) - c') :
    Ce n a' b' c' B L F := by
  have h := mono (f := 1) (c' := c') (a' := a') (b' := b') (c - c') (c - c') (fun r hr => ?_) hF ha (by omega)
    (by omega)
  · simpa only [mul_one] using h
  · rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (zz_pos hr).le (ee_pos r).le) (zee hr)

/-- (1 + r)^k e^{−r} ≤ (k/e)^k e -/
theorem poly (k : ℕ) (hk : 0 < k) (hr : 0 < r) :
    zz r ^ (2 * k) * ee r ^ 2 ≤ (k : ℝ) ^ k * exp (1 - k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + r ≤ k * exp ((1 + r) / k - 1) := by
    have h := add_one_le_exp ((1 + r) / k - 1)
    calc 1 + r = k * ((1 + r) / k - 1 + 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hk'.le
  rw [pow_mul, zz_sq hr, ← ee_sq]
  calc (1 + r) ^ k * exp (-r) ≤ (k * exp ((1 + r) / k - 1)) ^ k * exp (-r) := by gcongr
    _ = (k : ℝ) ^ k * exp (1 - k) := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2; field_simp; ring

theorem e_lb : (2.718 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9

theorem exp_neg_le {k : ℕ} {q : ℝ} (hq : 0 < q) (h : 1 ≤ q * 2.718 ^ k) : exp (-(k : ℝ)) ≤ q := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) hq]
  have e : exp (k : ℝ) = exp 1 ^ k := by rw [← exp_nat_mul, mul_one]
  rw [e]
  have h1 : (2.718 : ℝ) ^ k ≤ exp 1 ^ k := pow_le_pow_left₀ (by norm_num) e_lb.le k
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀' hq]; exact h

theorem z6 (hr : 0 < r) : zz r ^ 6 * ee r ^ 2 ≤ 4 := by
  have h := poly 3 (by norm_num) hr
  have e : exp (1 - ((3 : ℕ) : ℝ)) = exp (-((2 : ℕ) : ℝ)) := by congr 1; norm_num
  have h2 := exp_neg_le (k := 2) (q := 4 / 27) (by norm_num) (by norm_num)
  rw [e] at h
  norm_num at h h2 ⊢
  linarith

theorem z8 (hr : 0 < r) : zz r ^ 8 * ee r ^ 2 ≤ 13 := by
  have h := poly 4 (by norm_num) hr
  have e : exp (1 - ((4 : ℕ) : ℝ)) = exp (-((3 : ℕ) : ℝ)) := by congr 1; norm_num
  have h2 := exp_neg_le (k := 3) (q := 13 / 256) (by norm_num) (by norm_num)
  rw [e] at h
  norm_num at h h2 ⊢
  linarith

theorem z10 (hr : 0 < r) : zz r ^ 10 * ee r ^ 2 ≤ 58 := by
  have h := poly 5 (by norm_num) hr
  have e : exp (1 - ((5 : ℕ) : ℝ)) = exp (-((4 : ℕ) : ℝ)) := by congr 1; norm_num
  have h2 := exp_neg_le (k := 4) (q := 58 / 3125) (by norm_num) (by norm_num)
  rw [e] at h
  norm_num at h h2 ⊢
  linarith

theorem m6 (hF : Ce n a b c B L F) (ha : a' ≤ a) (hc : c = c' + 2) (hk : a - a' + b - b' ≤ 6) :
    Ce n a' b' c' (B * 4) (L * 4) F := mono 6 2 (fun _ hr => z6 hr) hF ha hc (by exact_mod_cast hk)
theorem m8 (hF : Ce n a b c B L F) (ha : a' ≤ a) (hc : c = c' + 2) (hk : a - a' + b - b' ≤ 8) :
    Ce n a' b' c' (B * 13) (L * 13) F := mono 8 2 (fun _ hr => z8 hr) hF ha hc (by exact_mod_cast hk)
theorem m10 (hF : Ce n a b c B L F) (ha : a' ≤ a) (hc : c = c' + 2) (hk : a - a' + b - b' ≤ 10) :
    Ce n a' b' c' (B * 58) (L * 58) F := mono 10 2 (fun _ hr => z10 hr) hF ha hc (by exact_mod_cast hk)

/-! ### 平坦な解 -/

theorem W0 : Ce n 0 3 1 2 0 (fun _ r _ => psW r) := by
  have h : Ce n 0 2 2 2 0 (fun _ r _ => psW r) := by
    refine fn zero_le_two fun r hr => ?_
    have e : wz 0 2 2 r = (1 + r) * ee r ^ 2 := by
      have e1 : zz r ^ (2 : ℤ) = 1 + r := by
        have e2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
        rw [e2, zpow_natCast, zz_sq hr]
      rw [wz, e1, zpow_zero, one_mul]
    rw [e, abs_of_pos (ps_bounds hr).1.1, ← ee_sq]
    linarith [bd_W hr]
  exact h.m1 (by omega) (by omega) (by omega)

theorem h0 : Ce n 1 (-1) 0 2 0 (fun _ r _ => psh r) := by
  have h : Ce n (2 * (1 : ℕ)) (-(2 * (1 : ℕ))) 0 2 0 (fun _ r _ => psh r) := by
    refine fn zero_le_two fun r hr => ?_
    rw [wz_even hr, abs_of_nonneg (h_nonneg hr)]
    refine (bd_h hr).trans (le_of_eq ?_)
    simp; ring
  exact h.m1 (by omega) (by omega) (by omega)

/-- 0 ≤ 1 − W² ≤ 8r²/(1 + r)² -/
theorem U0_le (hr : 0 < r) : 0 ≤ 1 - psW r ^ 2 ∧ 1 - psW r ^ 2 ≤ 8 * (r ^ 2 / (1 + r) ^ 2) := by
  have h0 := (ps_bounds hr).1
  have h1 := one_sub_W hr
  have h2 : 1 - psW r ^ 2 ≤ 2 * (1 - psW r) := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  rcases le_total r 1 with h4 | h4
  · have h5 : (1 + r) ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ 2 * r ^ 2 * 4 := by gcongr; linarith
      _ = _ := by ring
  · have h5 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    calc _ ≤ 2 * (4 * r ^ 2) := by gcongr; linarith [h0.1]
      _ = _ := by ring

theorem U0 : Ce n 3 (-3) 0 8 0 (fun _ r _ => 1 - psW r ^ 2) := by
  have h : Ce n (2 * (2 : ℕ)) (-(2 * (2 : ℕ))) 0 8 0 (fun _ r _ => 1 - psW r ^ 2) := by
    refine fn (by norm_num) fun r hr => ?_
    rw [wz_even hr, abs_of_nonneg (U0_le hr).1, pow_zero, mul_one]
    exact (U0_le hr).2
  exact h.m1 (by omega) (by omega) (by omega)

/-! ### 重力を入れた場と源 -/

theorem ctW : Ce 0 3 0 1 9 1 tW := ((wt 3 0 1).mul (var 0)).le (by norm_num) (by norm_num)
theorem ctK : Ce 0 1 (-3) 0 9 1 tK := ((wt 1 (-3) 0).mul (var 1)).cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem ctP : Ce 0 2 0 1 9 1 tP := ((wt 2 0 1).mul (var 2)).le (by norm_num) (by norm_num)
theorem ctQ : Ce 0 4 (-4) 0 9 1 tQ := ((wt 4 (-4) 0).mul (var 3)).cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem ctM : Ce 0 4 (-4) 0 9 1 tM := ((wt 4 (-4) 0).mul (var 4)).cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cgW : Ce 1 0 3 1 3 1 gW :=
  (W0.add (ctW.eps.m1 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cgH : Ce 1 1 (-1) 0 3 1 gH :=
  (h0.add (ctK.eps.m1 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cgW1 : Ce 1 1 2 1 10 7 gW1 :=
  ((ctP.eps.m1 (by omega) (by omega) (by omega)).sub
    ((cgW.mul cgH).m1 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cgU : Ce 1 3 (-3) 0 28 24 gU :=
  (U0.sub (((ctW.mul ((W0.smul zero_le_two).add
    (ctW.eps.weak.m1 (by omega) (by omega) (by omega)))).eps).m6 (by omega) (by omega) (by omega))).le
    (by norm_num) (by norm_num)

theorem cgR : Ce 1 3 (-3) 0 29 25 gR :=
  ((ctQ.eps.m1 (by omega) (by omega) (by omega)).add cgU).le (by norm_num) (by norm_num)

theorem cgN : Ce 1 0 0 0 (11 / 9) (2 / 9) gN :=
  ((const zero_le_one).sub ((((ctM.mul (rinv 1)).smul zero_le_two).eps.weak.eps).m1
    (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cgNi : Ce 1 0 0 0 2 (8 / 9) (fun ε r v => (gN ε r v)⁻¹) :=
  (cgN.inv fun _ _ _ hε hr hv => gN_ge hε hr hv).le (by norm_num) (by norm_num)

theorem cmass : Ce 1 2 (-6) 0 13000 20000 mass :=
  (((((cgN.mul (cgW1.mul cgW1)).m10 (by omega) (by omega) (by omega)).add
    ((((cgU.mul cgU).mul (rinv 2)).smul one_half_pos.le).m1
      (by omega) (by omega) (by omega))).add
    (((cgN.mul ((cgR.mul cgR).mul (rinv 2))).smul one_half_pos.le).m1
      (by omega) (by omega) (by omega))).add
    (((cgW.mul cgW).mul (cgH.mul cgH)).m10 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cpee : Ce 0 0 (-4) 0 57000 13000 pee :=
  ((((((ctM.mul (rinv 2)).smul zero_le_two).m1 (a' := 0) (b' := -4) (c' := 0)
      (by omega) (by omega) (by omega)).sub
    (((cmass.weak.mul (rinv 1)).smul zero_le_two).m1
      (by omega) (by omega) (by omega))).mul cgNi.weak).add
    (((((cgW1.mul cgW1).mul (rinv 1)).smul zero_le_two).weak.m8
      (by omega) (by omega) (by omega)).add
    (((cgR.mul cgR).mul (rinv 3)).weak.m1
      (by omega) (by omega) (by omega)))).cast (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cgG : Ce 0 2 (-4) 0 36 6 gG :=
  ((((ctM.mul (rinv 1)).smul zero_le_two).mul cgNi.weak).m1
    (by omega) (by omega) (by omega)).le (by norm_num) (by norm_num)

theorem csrc1 : Ce 0 1 0 1 1000000 1000000 src1 :=
  (((((ctK.mul ctP).m1 (a' := 1) (b' := 0) (c' := 1) (by omega) (by omega) (by omega)).add
    (((ctW.mul ctQ).mul (rinv 2)).m1 (by omega) (by omega) (by omega))).sub
    ((cgG.mul ((cgW.weak.mul cgU.weak).mul (rinv 2))).m1
      (by omega) (by omega) (by omega))).add
    ((cgG.mul (cgW.weak.mul (cgH.weak.mul cgH.weak))).m1 (by omega) (by omega) (by omega)) |>.sub
    ((cpee.mul cgW1.weak).m1 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem csrc2 : Ce 0 3 (-7) 0 1000000 1000000 src2 :=
  ((((ctW.mul ctP).m10 (a' := 3) (b' := -7) (c' := 0) (by omega) (by omega) (by omega)).add
    ((cgG.mul ((cgW.weak.mul cgW.weak).mul cgH.weak)).m8 (by omega) (by omega) (by omega))).sub
    (((cpee.mul cgR.weak).smul one_half_pos.le).m1 (by omega) (by omega) (by omega))).le (by norm_num) (by norm_num)

theorem cwk : Ce 0 2 0 1 1000000 1000000 (fun ε r v => tW ε r v * tK ε r v) :=
  ((ctW.mul ctK).m1 (by omega) (by omega) (by omega)).le (by norm_num) (by norm_num)

theorem cww : Ce 0 0 (-4) 0 1000000 1000000 (fun ε r v => tW ε r v * tW ε r v * (1 / r ^ 2)) :=
  (((ctW.mul ctW).mul (rinv 2)).m6 (by omega) (by omega) (by omega)).le (by norm_num) (by norm_num)

end Ce

/-- R = 9 の評価の定数は 10⁶ でよい -/
theorem con_nine : Con 9 1000000 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ε r v v' D hε hr hv hv' hD
  · obtain ⟨a1, a2⟩ := Ce.csrc1.bd ε r v v' D hε hr hv hv' hD
    rw [w101] at a1 a2
    exact ⟨a1, a2.trans (le_of_eq (by ring))⟩
  · obtain ⟨a1, a2⟩ := Ce.csrc2.bd ε r v v' D hε hr hv hv' hD
    rw [w370 hr] at a1 a2
    exact ⟨a1, a2.trans (le_of_eq (by ring))⟩
  · obtain ⟨a1, a2⟩ := Ce.cwk.bd ε r v v' D hε hr hv hv' hD
    rw [w201 hr] at a1 a2
    exact ⟨a1, a2.trans (le_of_eq (by ring))⟩
  · obtain ⟨a1, a2⟩ := Ce.cww.bd ε r v v' D hε hr hv hv' hD
    rw [w040 hr] at a1 a2
    exact ⟨a1, a2.trans (le_of_eq (by ring))⟩
  · obtain ⟨a1, a2⟩ := (Ce.cmass.le (B' := 1000000) (L' := 1000000) (by norm_num) (by norm_num)).bd
      ε r v v' D hε hr hv hv' hD
    rw [w260 hr] at a1 a2
    exact ⟨a1, a2.trans (le_of_eq (by ring))⟩

end CFT.PsMonopole
