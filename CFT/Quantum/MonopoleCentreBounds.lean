/-
  XI.7-B の重力の部分、7 段目の続き:動径の方程式の解から、中心の系 Sys の仮定を出す

  s = r² とし、s > 0 で
    U = (1 − W)/r²、H = h/r、M = m/r³、w = −(W'/r + 2U)/r²、z = (h' − H)/r²
  とおく。RadialEYMH から Sys の微分方程式が出る(raw_dU … raw_ez)。
  Near と Rough の粗い評価(U、H = O(s^{−1/4}) など)から出発し、方程式を使って五つとも 0 の近くで有界であることを示すための道具を用意する。

  定理:
    * bdd_lim:微分が O(s^{−3/4}) なら、0 の近くで有界で、極限をもつ
    * b_Fn、b_Gn、b_En:右辺の大きさ
  Sys の仮定がそろうこと(bounds、raw_sys)は MonopoleSmooth。
-/
import CFT.Quantum.MonopoleCentre
import CFT.Quantum.MonopoleEinstein

namespace CFT.MonopoleCentre

open Real Set Filter Topology CFT.SingularODE
open CFT.PsMonopole (RadialEYMH Near Rough psW psh)
open CFT.MonopoleFourDim (enE enS enN enW2 enH2 nn d_W1 d_h1)

/-! ### 代数 -/

/-- F の分子(まとめた形) -/
def Fn (al s U H M p : ℝ) : ℝ :=
  al * ((2 * U + p) * (2 * (H ^ 2 * (1 - s * U) ^ 2) + U ^ 2 * (2 - s * U) ^ 2)) - H ^ 2 * (1 - s * U)
    - U ^ 2 * (3 - s * U) - 2 * (M * p)
/-- G の分子(まとめた形) -/
def Gn (al s U H M q : ℝ) : ℝ :=
  al * ((H + q) * (2 * (H ^ 2 * (1 - s * U) ^ 2) + U ^ 2 * (2 - s * U) ^ 2)) + 2 * (M * H)
    - 2 * (H * U * (2 - s * U)) - 2 * (M * q)
/-- e(まとめた形) -/
noncomputable def En (s U H M p q : ℝ) : ℝ :=
  (1 - 2 * (s * M)) * (2 * U + p) ^ 2 + 1 / 2 * (U ^ 2 * (2 - s * U) ^ 2)
    + 1 / 2 * ((1 - 2 * (s * M)) * (H + q) ^ 2) + (1 - s * U) ^ 2 * H ^ 2

theorem F_split (al s U H M w : ℝ) (hn : pn s M ≠ 0) :
    F0 al U H + s * F1 al s U H M w = Fn al s U H M (s * w) / pn s M := by
  unfold F1
  rw [eq_div_iff hn, add_mul, mul_assoc, div_mul_cancel₀ _ hn]
  unfold F0 Fn B0 B1 pn; ring

theorem G_split (al s U H M z : ℝ) (hn : pn s M ≠ 0) :
    G0 al U H M + s * G1 al s U H M z = Gn al s U H M (s * z) / pn s M := by
  unfold G1
  rw [eq_div_iff hn, add_mul, mul_assoc, div_mul_cancel₀ _ hn]
  unfold G0 Gn B0 B1 pn; ring

theorem e_split (s U H M w z : ℝ) : e0 U H + s * e1 s U H M w z = En s U H M (s * w) (s * z) := by
  unfold e0 e1 En; ring

section alg
variable {r : ℝ} (al U H M w z : ℝ)

theorem alg_E (hr : r ≠ 0) :
    enE r (pn (r ^ 2) M) (1 - r ^ 2 * U) (-(r * (2 * U + r ^ 2 * w))) (r * H) (H + r ^ 2 * z)
      = r ^ 2 * (e0 U H + r ^ 2 * e1 (r ^ 2) U H M w z) := by
  unfold enE pn e0 e1; field_simp; ring

theorem alg_S (hr : r ≠ 0) : enS al r (-(r * (2 * U + r ^ 2 * w))) (H + r ^ 2 * z)
    = al * r * (2 * (2 * U + r ^ 2 * w) ^ 2 + (H + r ^ 2 * z) ^ 2) := by
  unfold enS; field_simp; ring

theorem alg_N (hr : r ≠ 0) :
    enN al r (pn (r ^ 2) M) (1 - r ^ 2 * U) (-(r * (2 * U + r ^ 2 * w))) (r * H) (H + r ^ 2 * z)
      = 2 * r * M - 2 * al * r * (e0 U H + r ^ 2 * e1 (r ^ 2) U H M w z) := by
  unfold enN; rw [alg_E U H M w z hr]; unfold pn; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem alg_W2 (hr : r ≠ 0) (hn : pn (r ^ 2) M ≠ 0) :
    enW2 al r (pn (r ^ 2) M) (1 - r ^ 2 * U) (-(r * (2 * U + r ^ 2 * w))) (r * H) (H + r ^ 2 * z)
      = -(2 * U) - r ^ 2 * (F0 al U H + r ^ 2 * F1 al (r ^ 2) U H M w) := by
  rw [F_split al (r ^ 2) U H M w hn]
  unfold enW2
  rw [alg_N al U H M w z hr, alg_S al U H w z hr, div_eq_iff hn]
  have e : (-(2 * U) - r ^ 2 * (Fn al (r ^ 2) U H M (r ^ 2 * w) / pn (r ^ 2) M)) * pn (r ^ 2) M
      = -(2 * U) * pn (r ^ 2) M - r ^ 2 * Fn al (r ^ 2) U H M (r ^ 2 * w) := by
    field_simp
  rw [e, e_split]
  unfold Fn En pn; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem alg_H2 (hr : r ≠ 0) (hn : pn (r ^ 2) M ≠ 0) :
    enH2 al r (pn (r ^ 2) M) (1 - r ^ 2 * U) (-(r * (2 * U + r ^ 2 * w))) (r * H) (H + r ^ 2 * z)
      = r * (G0 al U H M + r ^ 2 * G1 al (r ^ 2) U H M z - 2 * z) := by
  rw [G_split al (r ^ 2) U H M z hn]
  unfold enH2
  rw [alg_N al U H M w z hr, alg_S al U H w z hr, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr) hn)]
  have e : r * (Gn al (r ^ 2) U H M (r ^ 2 * z) / pn (r ^ 2) M - 2 * z) * (r ^ 2 * pn (r ^ 2) M)
      = r ^ 3 * (Gn al (r ^ 2) U H M (r ^ 2 * z) - 2 * z * pn (r ^ 2) M) := by
    field_simp; ring
  rw [e, e_split]
  unfold Gn En pn; ring

end alg

/-! ### s の関数 -/

section raw
variable {al : ℝ} {W W1 h h1 m σ : ℝ → ℝ} {s : ℝ}

noncomputable def uU (W : ℝ → ℝ) (s : ℝ) : ℝ := (1 - W √s) / s
noncomputable def uH (h : ℝ → ℝ) (s : ℝ) : ℝ := h √s / √s
noncomputable def uM (m : ℝ → ℝ) (s : ℝ) : ℝ := m √s / √s ^ 3
noncomputable def uw (W W1 : ℝ → ℝ) (s : ℝ) : ℝ := -(W1 √s / √s + 2 * uU W s) / s
noncomputable def uz (h h1 : ℝ → ℝ) (s : ℝ) : ℝ := (h1 √s - uH h s) / s

theorem W_of (hs : 0 < s) : W √s = 1 - √s ^ 2 * uU W s := by
  have h1 := hs.ne'
  rw [sq_sqrt hs.le, uU]; field_simp

theorem h_of (hs : 0 < s) : h √s = √s * uH h s := by
  have h1 := (sqrt_pos.mpr hs).ne'
  rw [uH]; field_simp

theorem W1_of (hs : 0 < s) : W1 √s = -(√s * (2 * uU W s + √s ^ 2 * uw W W1 s)) := by
  have h1 := (sqrt_pos.mpr hs).ne'
  have h2 := hs.ne'
  rw [sq_sqrt hs.le, uw]; field_simp; ring

theorem h1_of (hs : 0 < s) : h1 √s = uH h s + √s ^ 2 * uz h h1 s := by
  have h2 := hs.ne'
  rw [sq_sqrt hs.le, uz]; field_simp

theorem n_of (hs : 0 < s) : nn m √s = pn (√s ^ 2) (uM m s) := by
  have h1 := (sqrt_pos.mpr hs).ne'
  unfold nn pn uM
  generalize √s = r at *
  field_simp; ring

theorem d_sq (hs : 0 < s) : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √s)) s := hasDerivAt_sqrt hs.ne'

theorem comp_sq {f : ℝ → ℝ} {f' : ℝ} (hs : 0 < s) (hf : HasDerivAt f f' √s) :
    HasDerivAt (fun t => f √t) (f' * (1 / (2 * √s))) s :=
  HasDerivAt.comp (h₂ := f) s hf (d_sq hs)

variable (R : RadialEYMH al W W1 h h1 m σ)
include R

theorem raw_np (hs : 0 < s) : pn (√s ^ 2) (uM m s) ≠ 0 := by
  rw [← n_of hs]; exact (R.Npos _ (sqrt_pos.mpr hs)).ne'

theorem raw_dU (hs : 0 < s) : HasDerivAt (uU W) (uw W W1 s / 2) s := by
  have hr := sqrt_pos.mpr hs
  have hr' := hr.ne'
  have a := ((comp_sq hs (R.dW _ hr)).const_sub 1).div (hasDerivAt_id' s) hs.ne'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  convert a using 1
  unfold uw uU
  have hs' := hs.ne'
  field_simp; ring

theorem raw_dH (hs : 0 < s) : HasDerivAt (uH h) (uz h h1 s / 2) s := by
  have hr := sqrt_pos.mpr hs
  have hr' := hr.ne'
  have a := (comp_sq hs (R.dh _ hr)).div (d_sq hs) hr'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  convert a using 1
  unfold uz uH
  nth_rewrite 3 [← e]
  field_simp; left; ring

/-- s での E -/
theorem raw_E (hs : 0 < s) : enE √s (nn m √s) (W √s) (W1 √s) (h √s) (h1 √s)
    = s * (e0 (uU W s) (uH h s) + s * e1 s (uU W s) (uH h s) (uM m s) (uw W W1 s) (uz h h1 s)) := by
  have hr := (sqrt_pos.mpr hs).ne'
  have a := alg_E (uU W s) (uH h s) (uM m s) (uw W W1 s) (uz h h1 s) hr
  rw [← n_of hs, ← W_of hs, ← W1_of hs, ← h_of hs, ← h1_of hs, sq_sqrt hs.le] at a
  exact a

theorem raw_eM : Sol 3 (fun s => al * e0 (uU W s) (uH h s)
    + s * (al * e1 s (uU W s) (uH h s) (uM m s) (uw W W1 s) (uz h h1 s))) (uM m) := by
  intro s hs
  have hr := sqrt_pos.mpr hs
  have hr' := hr.ne'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  have dm : HasDerivAt m (al * enE √s (nn m √s) (W √s) (W1 √s) (h √s) (h1 √s)) √s := R.mass _ hr
  have a := (comp_sq hs dm).div ((d_sq hs).pow 3) (pow_ne_zero 3 hr')
  convert a using 1
  beta_reduce
  rw [raw_E R hs]
  unfold uM
  generalize e0 (uU W s) (uH h s) = x0
  generalize e1 s (uU W s) (uH h s) (m √s / √s ^ 3) (uw W W1 s) (uz h h1 s) = x1
  generalize m √s = mm
  simp only [Nat.cast_ofNat, show 3 - 1 = 2 from rfl]
  generalize √s = r at *
  subst e
  field_simp; ring

theorem raw_ew : Sol 5 (fun s => F0 al (uU W s) (uH h s)
    + s * F1 al s (uU W s) (uH h s) (uM m s) (uw W W1 s)) (uw W W1) := by
  intro s hs
  have hr := sqrt_pos.mpr hs
  have hr' := hr.ne'
  have hs' := hs.ne'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  have a := ((((comp_sq hs (d_W1 R hr)).div (d_sq hs) hr').add ((raw_dU R hs).const_mul 2)).neg).div
    (hasDerivAt_id' s) hs'
  have b := alg_W2 al (uU W s) (uH h s) (uM m s) (uw W W1 s) (uz h h1 s) hr' (raw_np R hs)
  rw [← n_of hs, ← W_of hs, ← W1_of hs, ← h_of hs, ← h1_of hs] at b
  have c := W1_of (W := W) (W1 := W1) hs
  convert a using 1
  beta_reduce
  rw [b, c, e]
  generalize F0 al (uU W s) (uH h s) = x0
  generalize F1 al s (uU W s) (uH h s) (uM m s) (uw W W1 s) = x1
  generalize uw W W1 s = ww
  generalize uU W s = uu
  generalize √s = r at *
  subst e
  field_simp; ring

theorem raw_ez : Sol 5 (fun s => G0 al (uU W s) (uH h s) (uM m s)
    + s * G1 al s (uU W s) (uH h s) (uM m s) (uz h h1 s)) (uz h h1) := by
  intro s hs
  have hr := sqrt_pos.mpr hs
  have hr' := hr.ne'
  have hs' := hs.ne'
  have e : √s ^ 2 = s := sq_sqrt hs.le
  have a := ((comp_sq hs (d_h1 R hr)).sub (raw_dH R hs)).div (hasDerivAt_id' s) hs'
  have b := alg_H2 al (uU W s) (uH h s) (uM m s) (uw W W1 s) (uz h h1 s) hr' (raw_np R hs)
  rw [← n_of hs, ← W_of hs, ← W1_of hs, ← h_of hs, ← h1_of hs] at b
  have c := h1_of (h := h) (h1 := h1) hs
  convert a using 1
  beta_reduce
  rw [b, c, e]
  generalize G0 al (uU W s) (uH h s) (uM m s) = x0
  generalize G1 al s (uU W s) (uH h s) (uM m s) (uz h h1 s) = x1
  generalize uz h h1 s = zz'
  generalize uH h s = uu
  generalize √s = r at *
  subst e
  field_simp; ring

end raw

/-! ### 有界性 -/

/-- 微分が O(s^{−3/4}) なら、0 の近くで有界で、極限をもつ -/
theorem bdd_lim {f g : ℝ → ℝ} (hd : ∀ s, 0 < s → HasDerivAt f (g s / 2) s) (hg : OO (-(3 / 4)) g) :
    OO 0 f ∧ ∃ l, Tendsto f (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨K, k0, k1⟩ := hg
  set φ : ℝ → ℝ := fun s => 2 * K * s ^ (1 / 4 : ℝ) with hφ
  have dφ : ∀ s, 0 < s → HasDerivAt φ (K / 2 * s ^ (-(3 / 4) : ℝ)) s := by
    intro s hs
    have a := (hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hs.ne')).const_mul (2 * K)
    convert a using 1
    rw [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num]; ring
  have mono : ∀ e : ℝ, |e| = 1 → MonotoneOn (fun s => φ s + e * f s) (Ioc 0 1) := by
    intro e he
    have hd2 : ∀ s, 0 < s → HasDerivAt (fun s => φ s + e * f s) (K / 2 * s ^ (-(3 / 4) : ℝ) + e * (g s / 2)) s :=
      fun s hs => (dφ s hs).add ((hd s hs).const_mul e)
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun s hs => (hd2 s hs.1).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ioc] at hs
      exact (hd2 s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      rw [(hd2 s hs.1).deriv]
      have a := k1 s hs.1 hs.2
      have b : |e * (g s / 2)| ≤ K / 2 * s ^ (-(3 / 4) : ℝ) := by
        rw [abs_mul, he, one_mul, abs_div, abs_two]; linarith
      linarith [(abs_le.mp b).1]
  have mp := mono 1 (by norm_num)
  have mm := mono (-1) (by norm_num)
  have φ0 : ∀ s, 0 < s → 0 ≤ φ s := fun s hs => by
    have := rpow_pos_of_pos hs (1 / 4 : ℝ); rw [hφ]; positivity
  have φ1 : φ 1 = 2 * K := by rw [hφ]; simp
  have bd : ∀ s, 0 < s → s ≤ 1 → |f s| ≤ |f 1| + 2 * K := by
    intro s h0 h1
    have a := mp ⟨h0, h1⟩ ⟨one_pos, le_rfl⟩ h1
    have b := mm ⟨h0, h1⟩ ⟨one_pos, le_rfl⟩ h1
    simp only [one_mul, φ1] at a b
    have c := φ0 s h0
    rw [abs_le]
    constructor <;> linarith [le_abs_self (f 1), neg_abs_le (f 1)]
  refine ⟨⟨|f 1| + 2 * K, by positivity, fun s h0 h1 => by
    rw [rpow_zero, mul_one]; exact bd s h0 h1.le⟩, ?_⟩
  have m2 : MonotoneOn (fun s => φ s + 1 * f s) (Ioo 0 1) := mp.mono Ioo_subset_Ioc_self
  have hb : BddBelow ((fun s => φ s + 1 * f s) '' Ioo 0 1) := by
    refine ⟨-(|f 1| + 2 * K), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have a := (abs_le.mp (bd s hs.1 hs.2.le)).1
    have b := φ0 s hs.1
    show _ ≤ φ s + 1 * f s
    linarith
  have lim := m2.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr one_pos) hb
  have lφ : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [zero_rpow (by norm_num)] at h
    have h2 := (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (2 * K)
    rw [mul_zero] at h2
    exact h2
  refine ⟨_, (lim.sub lφ).congr fun s => ?_⟩
  ring

theorem OO.sq {θ θ' : ℝ} {f : ℝ → ℝ} (hf : OO θ f) (h : θ' ≤ 2 * θ) : OO θ' (fun s => f s ^ 2) :=
  ((hf.mul hf).mono (by linarith)).congr fun s _ _ => by ring

/-- まとめた形の評価。U、H、p、q = O(s^β)、M = O(s^{2β}) -/
theorem b_BB {β : ℝ} (hβ : -(1 / 4) ≤ β) (hβ0 : β ≤ 0) {U H : ℝ → ℝ} (hU : OO β U) (hH : OO β H) :
    OO 0 (fun s => 1 - s * U s) ∧ OO 0 (fun s => 2 - s * U s) ∧ OO 0 (fun s => 3 - s * U s) ∧
    OO (2 * β) (fun s => 2 * (H s ^ 2 * (1 - s * U s) ^ 2) + U s ^ 2 * (2 - s * U s) ^ 2) := by
  have sU : OO 0 (fun s => s * U s) := (OO.id.mul hU).mono (by linarith)
  have a1 := (OO.const 1).sub sU
  have a2 := (OO.const 2).sub sU
  refine ⟨a1, a2, (OO.const 3).sub sU, ?_⟩
  exact ((((hH.sq le_rfl).mul (a1.pow 2)).mono (by linarith)).smul 2).add
    (((hU.sq le_rfl).mul (a2.pow 2)).mono (by linarith))

theorem b_Fn {al β : ℝ} (hβ : -(1 / 4) ≤ β) (hβ0 : β ≤ 0) {U H M p : ℝ → ℝ} (hU : OO β U) (hH : OO β H)
    (hM : OO (2 * β) M) (hp : OO β p) : OO (3 * β) (fun s => Fn al s (U s) (H s) (M s) (p s)) := by
  obtain ⟨a1, -, a3, b⟩ := b_BB hβ hβ0 hU hH
  exact ((((((hU.smul 2).add hp).mul b).mono (by linarith)).smul al).sub
    (((hH.sq le_rfl).mul a1).mono (by linarith))).sub (((hU.sq le_rfl).mul a3).mono (by linarith)) |>.sub
    (((hM.mul hp).mono (by linarith)).smul 2)

theorem b_Gn {al β : ℝ} (hβ : -(1 / 4) ≤ β) (hβ0 : β ≤ 0) {U H M q : ℝ → ℝ} (hU : OO β U) (hH : OO β H)
    (hM : OO (2 * β) M) (hq : OO β q) : OO (3 * β) (fun s => Gn al s (U s) (H s) (M s) (q s)) := by
  obtain ⟨-, a2, -, b⟩ := b_BB hβ hβ0 hU hH
  exact (((((hH.add hq).mul b).mono (by linarith)).smul al).add
    (((hM.mul hH).mono (by linarith)).smul 2)).sub ((((hH.mul hU).mul a2).mono (by linarith)).smul 2) |>.sub
    (((hM.mul hq).mono (by linarith)).smul 2)

theorem b_En {U H M p q : ℝ → ℝ} (hU : OO 0 U) (hH : OO 0 H) (hM : OO (-(1 / 2)) M) (hp : OO 0 p) (hq : OO 0 q) :
    OO 0 (fun s => En s (U s) (H s) (M s) (p s) (q s)) := by
  obtain ⟨a1, a2, -, -⟩ := b_BB (β := 0) (by norm_num) le_rfl hU hH
  have sM : OO 0 (fun s => s * M s) := (OO.id.mul hM).mono (by norm_num)
  have n := (OO.const 1).sub (sM.smul 2)
  exact (((n.mul0 (((hU.smul 2).add hp).pow 2)).add (((hU.pow 2).mul0 (a2.pow 2)).smul (1 / 2))).add
    ((n.mul0 ((hH.add hq).pow 2)).smul (1 / 2))).add ((a1.pow 2).mul0 (hH.pow 2))

/-- 極限の値で延ばす -/
noncomputable def ex (l : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := if s = 0 then l else f s

theorem ex_pos (l : ℝ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) : ex l f s = f s := if_neg hs.ne'
theorem ex_zero (l : ℝ) (f : ℝ → ℝ) : ex l f 0 = l := if_pos rfl

theorem ex_ev (l : ℝ) (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) : ex l f =ᶠ[𝓝 s] f := by
  filter_upwards [Ioi_mem_nhds hs] with t ht using ex_pos l f ht

theorem ex_cont {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) :
    ContinuousOn (ex l f) (Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
  · subst h
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    show Tendsto _ _ (𝓝 (ex l f 0))
    rw [ex_zero]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (ex_pos l f ht).symm
  · exact ((hf.continuousAt (Ioi_mem_nhds h)).congr (ex_ev l f h).symm).continuousWithinAt

theorem ex_OO {θ l : ℝ} {f : ℝ → ℝ} (hf : OO θ f) : OO θ (ex l f) :=
  hf.congr fun _ h0 _ => ex_pos l f h0

end CFT.MonopoleCentre
