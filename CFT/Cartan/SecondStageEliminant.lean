/-
  II.5・II.4（一般の点を通る C2 枠はない、1）：2 段目の式から E と f を消去した、点 x だけの式。

  R_km = e_k(e_m B)、T_km,v = 交換子の行（どちらも E = 0 とおいたもの）、g_v = ∂B/∂v とおくと、
      C₁ = pR₀₀ − rR₂₂ + (T₀₂ の行の一次結合)、C₂ = pR₁₁ + qR₂₂ + (T₁₂ の行の一次結合)
  は E を含まない（`elim1`・`elim2`）。だから 2 段目の式が解ければ C₁ = C₂ = 0（`Cc1_zero`・`Cc2_zero`）。
  e_k B = 0（3 本）は f について一次で、D = `Dd` ≠ 0 なら f₀, f₁, f₂ が f₃ の一次式に決まる（`gs`、Cramer の公式）。
  この直線の上で C₁, C₂ は f₃ の 2 次以下の式なので（`Cc1_line`・`Cc2_line`）、共通の零点があれば終結式 `FF` は 0（`eliminant_zero`）。
-/
import CFT.Cartan.SecondStageHeadline

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section Ring

variable {A : Type*} [CommRing A]

/-- f を取り替えた点のデータ（定義） -/
def sf (P : Pt A) (a b c d : A) : Pt A := ⟨P.h, P.p, P.q, P.r, P.ip, P.iq, P.ir, P.l2, P.al, P.be, P.ga, P.et, a, b, c, d⟩

/-- 交換子の行 (0, 2)、(1, 2)（E = 0、定義） -/
def T02 (P : Pt A) (v : Fin 7) : A :=
  DX P (X P 0) (fun _ => 0) 2 v - DX P (X P 2) (fun _ => 0) 0 v - (-(P.ga*P.r^2) * X P 0 v + P.et*P.q^2 * X P 1 v + P.al*P.p^2 * X P 2 v)
def T12 (P : Pt A) (v : Fin 7) : A :=
  DX P (X P 1) (fun _ => 0) 2 v - DX P (X P 2) (fun _ => 0) 1 v - (-(P.et*P.r^2) * X P 0 v + P.ga*P.q^2 * X P 1 v + P.be*P.p^2 * X P 2 v)

/-- E を含まない両立条件 C₁、C₂（定義） -/
def Cc1 (P : Pt A) : A :=
  P.p * Rw P (fun _ _ => 0) 0 0 - P.r * Rw P (fun _ _ => 0) 2 2 + P.p*P.ip^2*P.r^2 * GB P 3 * T02 P 5 - P.q * GB P 4 * T02 P 6
    + P.ir*P.p^2 * GB P 5 * T02 P 3 - P.p*P.iq*P.r * GB P 6 * T02 P 4
def Cc2 (P : Pt A) : A :=
  P.p * Rw P (fun _ _ => 0) 1 1 + P.q * Rw P (fun _ _ => 0) 2 2 - P.r * GB P 3 * T12 P 6 - P.ip*P.q^2 * GB P 4 * T12 P 5
    + P.iq*P.p^2 * GB P 5 * T12 P 4 + P.ir*P.q*P.p * GB P 6 * T12 P 3

/-- e_k B の f によらない部分と、f_j の係数（定義） -/
def Lm (P : Pt A) (k : Fin 3) : A := Lw (sf P 0 0 0 0) k
def M0 (P : Pt A) (k : Fin 3) : A := Lw (sf P 1 0 0 0) k - Lm P k
def M1 (P : Pt A) (k : Fin 3) : A := Lw (sf P 0 1 0 0) k - Lm P k
def M2 (P : Pt A) (k : Fin 3) : A := Lw (sf P 0 0 1 0) k - Lm P k
def M3 (P : Pt A) (k : Fin 3) : A := Lw (sf P 0 0 0 1) k - Lm P k

/-- 3 次の行列式（定義） -/
def dt3 (a b c : Fin 3 → A) : A :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - b 0 * (a 1 * c 2 - a 2 * c 1) + c 0 * (a 1 * b 2 - a 2 * b 1)

/-- f₀, f₁, f₂ を決める行列式 D（定義） -/
def Dd (P : Pt A) : A := dt3 (M0 P) (M1 P) (M2 P)

/-- 右辺 −(m + sM₃)（定義） -/
def wv (P : Pt A) (s : A) (k : Fin 3) : A := -(Lm P k + s * M3 P k)

/-- e_k B = 0 の解の直線の上の点（s = f₃、i は D の逆数、定義） -/
def gs (P : Pt A) (i s : A) : Pt A := sf P (i * dt3 (wv P s) (M1 P) (M2 P)) (i * dt3 (M0 P) (wv P s) (M2 P)) (i * dt3 (M0 P) (M1 P) (wv P s)) s

/-- 2 次式 a + bs + cs² と a′ + b′s + c′s² の終結式（定義） -/
def res6 (a b c a' b' c' : A) : A := (a * c' - a' * c) ^ 2 - (a * b' - a' * b) * (b * c' - b' * c)

/-- 消去の結果（定義）：直線の上の C₁、C₂（f₃ の 2 次式）を 2 倍したものの終結式（もとの終結式の 16 倍） -/
def FF (P : Pt A) (i : A) : A :=
  res6 (2 * Cc1 (gs P i 0)) (Cc1 (gs P i 1) - Cc1 (gs P i (-1))) (Cc1 (gs P i 1) + Cc1 (gs P i (-1)) - 2 * Cc1 (gs P i 0))
    (2 * Cc2 (gs P i 0)) (Cc2 (gs P i 1) - Cc2 (gs P i (-1))) (Cc2 (gs P i 1) + Cc2 (gs P i (-1)) - 2 * Cc2 (gs P i 0))

theorem res6_zero {a b c a' b' c' t : A} (h : a + b * t + c * t ^ 2 = 0) (h' : a' + b' * t + c' * t ^ 2 = 0) : res6 a b c a' b' c' = 0 := by
  have v : a * c' - a' * c = -(b * c' - b' * c) * t := by linear_combination c' * h - c * h'
  have u : a * b' - a' * b = (b * c' - b' * c) * t ^ 2 := by linear_combination b' * h - b * h'
  unfold res6
  rw [v, u]
  ring

/-! ### 1. f についての次数 -/

/-- 1 次以下、2 次以下（定義） -/
def Af (g : A → A) : Prop := ∃ a b, ∀ t, g t = a + b * t
def Q2 (g : A → A) : Prop := ∃ a b c, ∀ t, g t = a + b * t + c * t ^ 2

theorem Q2.add {g g' : A → A} (h : Q2 g) (h' : Q2 g') : Q2 fun t => g t + g' t := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  exact ⟨a + a', b + b', c + c', fun t => by beta_reduce; rw [h, h']; ring⟩

theorem Q2.sub {g g' : A → A} (h : Q2 g) (h' : Q2 g') : Q2 fun t => g t - g' t := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  exact ⟨a - a', b - b', c - c', fun t => by beta_reduce; rw [h, h']; ring⟩

theorem Q2.cm {g : A → A} (k : A) (h : Q2 g) : Q2 fun t => k * g t := by
  obtain ⟨a, b, c, h⟩ := h
  exact ⟨k * a, k * b, k * c, fun t => by beta_reduce; rw [h]; ring⟩

theorem Af.mul {g g' : A → A} (h : Af g) (h' : Af g') : Q2 fun t => g t * g' t := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  exact ⟨a * a', a * b' + b * a', b * b', fun t => by beta_reduce; rw [h, h']; ring⟩

theorem Af.q {g : A → A} (h : Af g) : Q2 g := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, 0, fun t => by beta_reduce; rw [h]; ring⟩

theorem Q2.sum7 {g : Fin 7 → A → A} (h : ∀ v, Q2 (g v)) : Q2 fun t => ∑ v, g v t := by
  have e : (fun t => ∑ v, g v t) = fun t => g 0 t + g 1 t + g 2 t + g 3 t + g 4 t + g 5 t + g 6 t := funext fun t => Fin.sum_univ_seven _
  rw [e]
  exact ((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).add (h 6)

theorem Q2.interp {g : A → A} (h : Q2 g) (t : A) : 2 * g t = 2 * g 0 + (g 1 - g (-1)) * t + (g 1 + g (-1) - 2 * g 0) * t ^ 2 := by
  obtain ⟨a, b, c, h⟩ := h
  rw [h, h, h, h]
  ring

/-- 直線の上の点のデータ（定義） -/
def ln (P : Pt A) (a b : Fin 4 → A) (t : A) : Pt A := sf P (a 0 + b 0 * t) (a 1 + b 1 * t) (a 2 + b 2 * t) (a 3 + b 3 * t)
def lv (P : Pt A) (a : Fin 4 → A) : Pt A := sf P (a 0) (a 1) (a 2) (a 3)

theorem X_ln (P : Pt A) (a b : Fin 4 → A) (t : A) (k : Fin 3) (v : Fin 7) :
    X (ln P a b t) k v = X (lv P a) k v + (X (lv P b) k v - X (sf P 0 0 0 0) k v) * t := by
  fin_cases k <;> fin_cases v <;> simp only [X, ln, lv, sf] <;> ring

theorem GB_sf (P : Pt A) (a b c d : A) (v : Fin 7) : GB (sf P a b c d) v = GB P v := by
  fin_cases v <;> rfl

theorem dGB_sf (P : Pt A) (a b c d : A) (u : Fin 7 → A) (v : Fin 7) : dGB (sf P a b c d) u v = dGB P u v := by
  fin_cases v <;> rfl

theorem dGB_lin (P : Pt A) (u w : Fin 7 → A) (t : A) (v : Fin 7) : dGB P (fun i => u i + w i * t) v = dGB P u v + dGB P w v * t := by
  fin_cases v <;> simp only [dGB] <;> ring

theorem DX_ln (P : Pt A) (a b : Fin 4 → A) (u w : Fin 7 → A) (t : A) (k : Fin 3) (v : Fin 7) :
    DX (ln P a b t) (fun i => u i + w i * t) (fun _ => 0) k v = DX (lv P a) u (fun _ => 0) k v
      + (DX (lv P b) u (fun _ => 0) k v - DX (sf P 0 0 0 0) u (fun _ => 0) k v + DX (lv P a) w (fun _ => 0) k v) * t
      + (DX (lv P b) w (fun _ => 0) k v - DX (sf P 0 0 0 0) w (fun _ => 0) k v) * t ^ 2 := by
  fin_cases k <;> fin_cases v <;> simp only [DX, ln, lv, sf] <;> ring

theorem X_af (P : Pt A) (a b : Fin 4 → A) (k : Fin 3) (v : Fin 7) : Af fun t => X (ln P a b t) k v := ⟨_, _, fun t => X_ln P a b t k v⟩

theorem X_fun (P : Pt A) (a b : Fin 4 → A) (t : A) (k : Fin 3) :
    X (ln P a b t) k = fun i => X (lv P a) k i + (X (lv P b) k i - X (sf P 0 0 0 0) k i) * t := funext fun v => X_ln P a b t k v

theorem DX_q (P : Pt A) (a b : Fin 4 → A) (k m : Fin 3) (v : Fin 7) : Q2 fun t => DX (ln P a b t) (X (ln P a b t) k) (fun _ => 0) m v :=
  ⟨_, _, _, fun t => by
    beta_reduce
    rw [X_fun]
    exact DX_ln P a b _ _ t m v⟩

theorem Rw_q (P : Pt A) (a b : Fin 4 → A) (k m : Fin 3) : Q2 fun t => Rw (ln P a b t) (fun _ _ => 0) k m := by
  refine Q2.sum7 (g := fun v t => dGB (ln P a b t) (X (ln P a b t) k) v * X (ln P a b t) m v + GB (ln P a b t) v * DX (ln P a b t) (X (ln P a b t) k) (fun _ => 0) m v)
    fun v => Q2.add ?_ ?_
  · refine Af.mul ⟨dGB P (fun i => X (lv P a) k i) v, dGB P (fun i => X (lv P b) k i - X (sf P 0 0 0 0) k i) v, fun t => ?_⟩ (X_af P a b m v)
    beta_reduce
    rw [X_fun]
    exact (dGB_sf P _ _ _ _ _ v).trans (dGB_lin P _ _ t v)
  · have e : (fun t => GB (ln P a b t) v * DX (ln P a b t) (X (ln P a b t) k) (fun _ => 0) m v)
        = fun t => GB P v * DX (ln P a b t) (X (ln P a b t) k) (fun _ => 0) m v := funext fun t => by
      rw [show GB (ln P a b t) v = GB P v from GB_sf P _ _ _ _ v]
    rw [e]
    exact (DX_q P a b k m v).cm _

theorem T02_q (P : Pt A) (a b : Fin 4 → A) (v : Fin 7) : Q2 fun t => T02 (ln P a b t) v :=
  ((DX_q P a b 0 2 v).sub (DX_q P a b 2 0 v)).sub ((((X_af P a b 0 v).q.cm (-(P.ga*P.r^2))).add ((X_af P a b 1 v).q.cm (P.et*P.q^2))).add ((X_af P a b 2 v).q.cm (P.al*P.p^2)))

theorem T12_q (P : Pt A) (a b : Fin 4 → A) (v : Fin 7) : Q2 fun t => T12 (ln P a b t) v :=
  ((DX_q P a b 1 2 v).sub (DX_q P a b 2 1 v)).sub ((((X_af P a b 0 v).q.cm (-(P.et*P.r^2))).add ((X_af P a b 1 v).q.cm (P.ga*P.q^2))).add ((X_af P a b 2 v).q.cm (P.be*P.p^2)))

/-- 補題（中）：直線の上で C₁ は 2 次以下 -/
theorem Cc1_line (P : Pt A) (a b : Fin 4 → A) : Q2 fun t => Cc1 (ln P a b t) := by
  have e : (fun t => Cc1 (ln P a b t)) = fun t => P.p * Rw (ln P a b t) (fun _ _ => 0) 0 0 - P.r * Rw (ln P a b t) (fun _ _ => 0) 2 2
      + P.p*P.ip^2*P.r^2 * GB P 3 * T02 (ln P a b t) 5 - P.q * GB P 4 * T02 (ln P a b t) 6
      + P.ir*P.p^2 * GB P 5 * T02 (ln P a b t) 3 - P.p*P.iq*P.r * GB P 6 * T02 (ln P a b t) 4 := rfl
  rw [e]
  exact (((((Rw_q P a b 0 0).cm _).sub ((Rw_q P a b 2 2).cm _)).add ((T02_q P a b 5).cm _)).sub ((T02_q P a b 6).cm _)).add ((T02_q P a b 3).cm _) |>.sub ((T02_q P a b 4).cm _)

theorem Cc2_line (P : Pt A) (a b : Fin 4 → A) : Q2 fun t => Cc2 (ln P a b t) := by
  have e : (fun t => Cc2 (ln P a b t)) = fun t => P.p * Rw (ln P a b t) (fun _ _ => 0) 1 1 + P.q * Rw (ln P a b t) (fun _ _ => 0) 2 2
      - P.r * GB P 3 * T12 (ln P a b t) 6 - P.ip*P.q^2 * GB P 4 * T12 (ln P a b t) 5
      + P.iq*P.p^2 * GB P 5 * T12 (ln P a b t) 4 + P.ir*P.q*P.p * GB P 6 * T12 (ln P a b t) 3 := rfl
  rw [e]
  exact (((((Rw_q P a b 1 1).cm _).add ((Rw_q P a b 2 2).cm _)).sub ((T12_q P a b 6).cm _)).sub ((T12_q P a b 5).cm _)).add ((T12_q P a b 4).cm _) |>.add ((T12_q P a b 3).cm _)

/-- 解の直線は `ln` の形 -/
theorem gs_ln (P : Pt A) (i s : A) : gs P i s
    = ln P ![i * dt3 (fun k => -Lm P k) (M1 P) (M2 P), i * dt3 (M0 P) (fun k => -Lm P k) (M2 P), i * dt3 (M0 P) (M1 P) (fun k => -Lm P k), 0]
        ![i * dt3 (fun k => -M3 P k) (M1 P) (M2 P), i * dt3 (M0 P) (fun k => -M3 P k) (M2 P), i * dt3 (M0 P) (M1 P) (fun k => -M3 P k), 1] s := by
  have e : ∀ {a b c d a' b' c' d' : A}, a = a' → b = b' → c = c' → d = d' → sf P a b c d = sf P a' b' c' d' := by
    rintro a b c d _ _ _ _ rfl rfl rfl rfl
    rfl
  refine e ?_ ?_ ?_ ?_
  · show i * dt3 (wv P s) (M1 P) (M2 P) = i * dt3 (fun k => -Lm P k) (M1 P) (M2 P) + i * dt3 (fun k => -M3 P k) (M1 P) (M2 P) * s
    unfold dt3 wv
    ring
  · show i * dt3 (M0 P) (wv P s) (M2 P) = i * dt3 (M0 P) (fun k => -Lm P k) (M2 P) + i * dt3 (M0 P) (fun k => -M3 P k) (M2 P) * s
    unfold dt3 wv
    ring
  · show i * dt3 (M0 P) (M1 P) (wv P s) = i * dt3 (M0 P) (M1 P) (fun k => -Lm P k) + i * dt3 (M0 P) (M1 P) (fun k => -M3 P k) * s
    unfold dt3 wv
    ring
  · show s = 0 + 1 * s
    ring

/-- 補題（中）：直線の上に C₁ = C₂ = 0 の点があれば、終結式は 0 -/
theorem FF_zero (P : Pt A) (i s : A) (h1 : Cc1 (gs P i s) = 0) (h2 : Cc2 (gs P i s) = 0) : FF P i = 0 := by
  have q1 : Q2 fun s => Cc1 (gs P i s) := by
    rw [show (fun s => Cc1 (gs P i s)) = _ from funext fun s => congrArg Cc1 (gs_ln P i s)]
    exact Cc1_line P _ _
  have q2 : Q2 fun s => Cc2 (gs P i s) := by
    rw [show (fun s => Cc2 (gs P i s)) = _ from funext fun s => congrArg Cc2 (gs_ln P i s)]
    exact Cc2_line P _ _
  have e1 := q1.interp s
  have e2 := q2.interp s
  beta_reduce at e1 e2
  rw [h1, mul_zero] at e1
  rw [h2, mul_zero] at e2
  exact res6_zero e1.symm e2.symm

/-- e_k B は f について一次 -/
theorem Lw_lin (P : Pt A) (a b c d : A) (k : Fin 3) : Lw (sf P a b c d) k = Lm P k + a * M0 P k + b * M1 P k + c * M2 P k + d * M3 P k := by
  have x : ∀ v, X (sf P a b c d) k v = X (sf P 0 0 0 0) k v + a * (X (sf P 1 0 0 0) k v - X (sf P 0 0 0 0) k v) + b * (X (sf P 0 1 0 0) k v - X (sf P 0 0 0 0) k v)
      + c * (X (sf P 0 0 1 0) k v - X (sf P 0 0 0 0) k v) + d * (X (sf P 0 0 0 1) k v - X (sf P 0 0 0 0) k v) := fun v => by
    fin_cases k <;> fin_cases v <;> simp only [X, sf] <;> ring
  unfold M0 M1 M2 M3 Lm Lw
  simp only [GB_sf, Fin.sum_univ_seven]
  rw [x 0, x 1, x 2, x 3, x 4, x 5, x 6]
  ring

/-! ### 2. E についての一次の部分 -/

/-- DX の E についての部分（定義） -/
def De (P : Pt A) (e : Fin 4 → A) : Fin 3 → Fin 7 → A
  | 0, 3 => -(P.ip^2*P.r^2)*e 2
  | 0, 4 => P.ip*P.q*e 3
  | 0, 5 => -(P.ir*P.p)*e 0
  | 0, 6 => P.iq*P.r*e 1
  | 1, 3 => P.ip*P.r*e 3
  | 1, 4 => P.ip^2*P.q^2*e 2
  | 1, 5 => -(P.iq*P.p)*e 1
  | 1, 6 => -(P.ir*P.q)*e 0
  | 2, 3 => e 0
  | 2, 4 => e 1
  | 2, 5 => e 2
  | 2, 6 => e 3
  | _, _ => 0

theorem DX_e (P : Pt A) (d : Fin 7 → A) (e : Fin 4 → A) (k : Fin 3) (v : Fin 7) : DX P d e k v = DX P d (fun _ => 0) k v + De P e k v := by
  fin_cases k <;> fin_cases v <;> simp only [DX, De] <;> ring

theorem Rw_e (P : Pt A) (E : Fin 3 → Fin 4 → A) (k m : Fin 3) : Rw P E k m = Rw P (fun _ _ => 0) k m
    + (GB P 0 * De P (E k) m 0 + GB P 1 * De P (E k) m 1 + GB P 2 * De P (E k) m 2 + GB P 3 * De P (E k) m 3 + GB P 4 * De P (E k) m 4
      + GB P 5 * De P (E k) m 5 + GB P 6 * De P (E k) m 6) := by
  unfold Rw
  simp only [Fin.sum_univ_seven]
  rw [DX_e P _ (E k) m 0, DX_e P _ (E k) m 1, DX_e P _ (E k) m 2, DX_e P _ (E k) m 3, DX_e P _ (E k) m 4, DX_e P _ (E k) m 5, DX_e P _ (E k) m 6]
  ring

end Ring

section Field

variable {K : Type*} [Field K]

theorem Tw_02 (P : Pt K) (E : Fin 3 → Fin 4 → K) (v : Fin 7) : Tw P E 0 2 v = T02 P v + (De P (E 0) 2 v - De P (E 2) 0 v) := by
  unfold Tw T02
  rw [DX_e P _ (E 0), DX_e P _ (E 2), Fin.sum_univ_three]
  simp only [brw]
  ring

theorem Tw_12 (P : Pt K) (E : Fin 3 → Fin 4 → K) (v : Fin 7) : Tw P E 1 2 v = T12 P v + (De P (E 1) 2 v - De P (E 2) 1 v) := by
  unfold Tw T12
  rw [DX_e P _ (E 1), DX_e P _ (E 2), Fin.sum_univ_three]
  simp only [brw]
  ring

/-- 計算（中）：C₁ では E が消える -/
theorem elim1 {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) {R0 R2 g3 g4 g5 g6 T3 T4 T5 T6 a0 a1 a2 a3 c0 c1 c2 c3 : K}
    (h0 : R0 + (g3 * (-(p⁻¹^2*r^2)*a2) + g4 * (p⁻¹*q*a3) + g5 * (-(r⁻¹*p)*a0) + g6 * (q⁻¹*r*a1)) = 0)
    (h2 : R2 + (g3 * c0 + g4 * c1 + g5 * c2 + g6 * c3) = 0)
    (h3 : T3 + (a0 - -(p⁻¹^2*r^2)*c2) = 0) (h4 : T4 + (a1 - p⁻¹*q*c3) = 0) (h5 : T5 + (a2 - -(r⁻¹*p)*c0) = 0) (h6 : T6 + (a3 - q⁻¹*r*c1) = 0) :
    p * R0 - r * R2 + p*p⁻¹^2*r^2 * g3 * T5 - q * g4 * T6 + r⁻¹*p^2 * g5 * T3 - p*q⁻¹*r * g6 * T4 = 0 := by
  have hP := mul_inv_cancel₀ hp
  have hQ := mul_inv_cancel₀ hq
  have hR := mul_inv_cancel₀ hr
  linear_combination p * h0 - r * h2 + p*p⁻¹^2*r^2 * g3 * h5 - q * g4 * h6 + r⁻¹*p^2 * g5 * h3 - p*q⁻¹*r * g6 * h4
    - (r * c0 * g3 + r * c2 * g5) * ((p*p⁻¹ + 1) * (r*r⁻¹) * hP + hR) - q * a3 * g4 * hP - r * c1 * g4 * hQ - r * c3 * g6 * ((q*q⁻¹) * hP + hQ)

/-- 計算（中）：C₂ では E が消える -/
theorem elim2 {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) {R1 R2 g3 g4 g5 g6 T3 T4 T5 T6 b0 b1 b2 b3 c0 c1 c2 c3 : K}
    (h1 : R1 + (g3 * (p⁻¹*r*b3) + g4 * (p⁻¹^2*q^2*b2) + g5 * (-(q⁻¹*p)*b1) + g6 * (-(r⁻¹*q)*b0)) = 0)
    (h2 : R2 + (g3 * c0 + g4 * c1 + g5 * c2 + g6 * c3) = 0)
    (h3 : T3 + (b0 - p⁻¹*r*c3) = 0) (h4 : T4 + (b1 - p⁻¹^2*q^2*c2) = 0) (h5 : T5 + (b2 - -(q⁻¹*p)*c1) = 0) (h6 : T6 + (b3 - -(r⁻¹*q)*c0) = 0) :
    p * R1 + q * R2 - r * g3 * T6 - p⁻¹*q^2 * g4 * T5 + q⁻¹*p^2 * g5 * T4 + r⁻¹*q*p * g6 * T3 = 0 := by
  have hP := mul_inv_cancel₀ hp
  have hQ := mul_inv_cancel₀ hq
  have hR := mul_inv_cancel₀ hr
  linear_combination p * h1 + q * h2 - r * g3 * h6 - p⁻¹*q^2 * g4 * h5 + q⁻¹*p^2 * g5 * h4 + r⁻¹*q*p * g6 * h3
    - r * b3 * g3 * hP + q * c0 * g3 * hR - p⁻¹*q^2 * b2 * g4 * hP + q * c1 * g4 * ((q*q⁻¹) * hP + hQ)
    + q * c2 * g5 * ((p*p⁻¹ + 1) * (q*q⁻¹) * hP + hQ) + q * c3 * g6 * ((r*r⁻¹) * hP + hR)

variable [CharZero K] [Algebra ℚ K]

section Sol

variable {x : Fin 7 → K} (hx : Dist x) {f : Fin 4 → K} {E : Fin 3 → Fin 4 → K} (h : ∀ ρ, Sys x f E ρ = 0)
include hx h

theorem Tw_zero : (∀ v : Fin 4, Tw (pt x f) E 0 2 (v.natAdd 3) = 0) ∧ ∀ v : Fin 4, Tw (pt x f) E 1 2 (v.natAdd 3) = 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have t := fun {c w : K} (hc : c ≠ 0) (e : c * w = 0) => (mul_eq_zero.mp e).resolve_left hc
  have two : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · intro v
    fin_cases v
    · exact t (mul_ne_zero two (pow_ne_zero 5 hp)) ((T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 1)))
    · exact t (mul_ne_zero (mul_ne_zero two (pow_ne_zero 4 hp)) (pow_ne_zero 2 hr)) ((T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 4)))
    · exact t hr ((T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 7)))
    · exact t (mul_ne_zero (pow_ne_zero 2 hq) hr) ((T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 10)))
  · intro v
    fin_cases v
    · exact t (mul_ne_zero two (pow_ne_zero 4 hp)) ((T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 2)))
    · exact t (mul_ne_zero (mul_ne_zero two (pow_ne_zero 5 hp)) (pow_ne_zero 2 hr)) ((T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 5)))
    · exact t hq ((T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 8)))
    · exact t (mul_ne_zero hq (pow_ne_zero 2 hr)) ((T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr).symm.trans (h (.inl 11)))

/-- 定理（重）：2 段目の式が解ければ C₁ = 0 -/
theorem Cc1_zero : Cc1 (pt x f) = 0 := by
  obtain ⟨t, -⟩ := Tw_zero hx h
  obtain ⟨hp, hq, hr⟩ := hx
  have R0 : Rw (pt x f) E 0 0 = 0 := h (.inr (0, 0))
  have R2 : Rw (pt x f) E 2 2 = 0 := h (.inr (2, 2))
  have t3 : Tw (pt x f) E 0 2 3 = 0 := t 0
  have t4 : Tw (pt x f) E 0 2 4 = 0 := t 1
  have t5 : Tw (pt x f) E 0 2 5 = 0 := t 2
  have t6 : Tw (pt x f) E 0 2 6 = 0 := t 3
  rw [Rw_e] at R0 R2
  rw [Tw_02] at t3 t4 t5 t6
  simp only [De, mul_zero, zero_add] at R0 R2 t3 t4 t5 t6
  exact elim1 hp hq hr R0 R2 t3 t4 t5 t6

/-- 定理（重）：2 段目の式が解ければ C₂ = 0 -/
theorem Cc2_zero : Cc2 (pt x f) = 0 := by
  obtain ⟨-, t⟩ := Tw_zero hx h
  obtain ⟨hp, hq, hr⟩ := hx
  have R1 : Rw (pt x f) E 1 1 = 0 := h (.inr (1, 1))
  have R2 : Rw (pt x f) E 2 2 = 0 := h (.inr (2, 2))
  have t3 : Tw (pt x f) E 1 2 3 = 0 := t 0
  have t4 : Tw (pt x f) E 1 2 4 = 0 := t 1
  have t5 : Tw (pt x f) E 1 2 5 = 0 := t 2
  have t6 : Tw (pt x f) E 1 2 6 = 0 := t 3
  rw [Rw_e] at R1 R2
  rw [Tw_12] at t3 t4 t5 t6
  simp only [De, mul_zero, zero_add] at R1 R2 t3 t4 t5 t6
  exact elim2 hp hq hr R1 R2 t3 t4 t5 t6

/-- 種類：定理（重）。e_k B = 0 と 2 段目の 21 本の式が解 (f, E) をもつ点 x では、D(x) = 0 か、x だけの式 `FF` が 0 -/
theorem eliminant_zero (hL : ∀ k, Lw (pt x f) k = 0) : Dd (pt x 0) = 0 ∨ FF (pt x 0) (Dd (pt x 0))⁻¹ = 0 := by
  refine or_iff_not_imp_left.2 fun hD => ?_
  have l : ∀ k, Lm (pt x 0) k + f 0 * M0 (pt x 0) k + f 1 * M1 (pt x 0) k + f 2 * M2 (pt x 0) k + f 3 * M3 (pt x 0) k = 0 := fun k =>
    (Lw_lin (pt x 0) (f 0) (f 1) (f 2) (f 3) k).symm.trans (hL k)
  have w : wv (pt x 0) (f 3) = fun k => f 0 * M0 (pt x 0) k + f 1 * M1 (pt x 0) k + f 2 * M2 (pt x 0) k := funext fun k => by
    unfold wv
    linear_combination -(l k)
  have c : ∀ {z y : K}, y = z * Dd (pt x 0) → (Dd (pt x 0))⁻¹ * y = z := fun {z y} e => by
    rw [e, mul_comm z, inv_mul_cancel_left₀ hD]
  have g : gs (pt x 0) (Dd (pt x 0))⁻¹ (f 3) = pt x f := by
    unfold gs
    rw [w, c (z := f 0) (by unfold Dd dt3; ring), c (z := f 1) (by unfold Dd dt3; ring), c (z := f 2) (by unfold Dd dt3; ring)]
    rfl
  exact FF_zero _ _ (f 3) (by rw [g]; exact Cc1_zero hx h) (by rw [g]; exact Cc2_zero hx h)

end Sol

end Field

end CFT.Cartan.Jet
