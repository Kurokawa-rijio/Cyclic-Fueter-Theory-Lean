/-
  XI.7-B の重力の部分、7 段目:中心での滑らかさ(s = r² の方程式の系)

  W = 1 − r²U(r²)、h = rH(r²)、m = r³M(r²)、dU/ds = w/2、dH/ds = z/2 と書くと、動径の方程式は s = r² > 0 で
    2s M' + 3M = α² e、     e = n(2U + sw)² + U²(2 − sU)²/2 + n(H + sz)²/2 + (1 − sU)²H²
    2s w' + 5w = F、        n F = α²(2U + sw)B − H²(1 − sU) − U²(3 − sU) − 2sMw
    2s z' + 5z = G、        n G = α²(H + sz)B + 2HM − 2HU(2 − sU) − 2sMz
    B = 2H²(1 − sU)² + U²(2 − sU)²、n = 1 − 2sM
  となる。どれも SingularODE の形で、右辺の w、z、M のうち微分の階数を下げるものには s がかかっている。

  定理:
    * Sys.reg:Sys をみたす U、H、M、w、z(U、H は 0 で連続、M、w、z は 0 の近くで有界、n ≥ 1/2、0 での値は方程式の決める値)は、すべての k について [0, ∞) の上で C^k

  断り:動径の方程式からこの系の仮定(Sys)を出すところは MonopoleCentreBounds と MonopoleSmooth。
-/
import CFT.Quantum.MonopoleRegularODE

namespace CFT.MonopoleCentre

open Real Set Filter Topology CFT.SingularODE

/-! ### 0 の近くの大きさ -/

/-- |f| ≤ K s^θ(0 < s < 1) -/
def OO (θ : ℝ) (f : ℝ → ℝ) : Prop := ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → s < 1 → |f s| ≤ K * s ^ θ

variable {θ θ' : ℝ} {f g : ℝ → ℝ}

theorem OO.add (hf : OO θ f) (hg : OO θ g) : OO θ (fun s => f s + g s) := by
  obtain ⟨K, k0, k1⟩ := hf
  obtain ⟨L, l0, l1⟩ := hg
  refine ⟨K + L, by positivity, fun s h0 h1 => (abs_add _ _).trans ?_⟩
  linarith [k1 s h0 h1, l1 s h0 h1]

theorem OO.neg (hf : OO θ f) : OO θ (fun s => -f s) := by
  obtain ⟨K, k0, k1⟩ := hf
  exact ⟨K, k0, fun s h0 h1 => by rw [abs_neg]; exact k1 s h0 h1⟩

theorem OO.sub (hf : OO θ f) (hg : OO θ g) : OO θ (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem OO.mono (hf : OO θ f) (h : θ' ≤ θ) : OO θ' f := by
  obtain ⟨K, k0, k1⟩ := hf
  refine ⟨K, k0, fun s h0 h1 => (k1 s h0 h1).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h0 h1.le h) k0

theorem OO.mul (hf : OO θ f) (hg : OO θ' g) : OO (θ + θ') (fun s => f s * g s) := by
  obtain ⟨K, k0, k1⟩ := hf
  obtain ⟨L, l0, l1⟩ := hg
  refine ⟨K * L, by positivity, fun s h0 h1 => ?_⟩
  rw [abs_mul, rpow_add h0]
  have a := rpow_pos_of_pos h0 θ
  have b := rpow_pos_of_pos h0 θ'
  calc |f s| * |g s| ≤ K * s ^ θ * (L * s ^ θ') :=
        mul_le_mul (k1 s h0 h1) (l1 s h0 h1) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem OO.const (k : ℝ) : OO 0 (fun _ => k) :=
  ⟨|k|, abs_nonneg k, fun s _ _ => by rw [rpow_zero, mul_one]⟩

theorem OO.id : OO 1 (fun s => s) :=
  ⟨1, zero_le_one, fun s h0 _ => by rw [rpow_one, one_mul, abs_of_pos h0]⟩

theorem OO.smul (k : ℝ) (hf : OO θ f) : OO θ (fun s => k * f s) := by
  simpa using (OO.const k).mul hf

theorem OO.congr (hf : OO θ f) (h : ∀ s, 0 < s → s < 1 → g s = f s) : OO θ g := by
  obtain ⟨K, k0, k1⟩ := hf
  exact ⟨K, k0, fun s h0 h1 => by rw [h s h0 h1]; exact k1 s h0 h1⟩

/-- 分母 n ≥ 1/2 -/
theorem OO.div {n : ℝ → ℝ} (hf : OO θ f) (hn : ∀ s, 0 < s → 1 / 2 ≤ n s) : OO θ (fun s => f s / n s) := by
  obtain ⟨K, k0, k1⟩ := hf
  refine ⟨2 * K, by positivity, fun s h0 h1 => ?_⟩
  have h := hn s h0
  have hp : 0 < n s := by linarith
  have a := rpow_pos_of_pos h0 θ
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |f s| ≤ K * s ^ θ := k1 s h0 h1
    _ = 2 * K * s ^ θ * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- 正の次数なら 0 に行く -/
theorem OO.tendsto (hf : OO θ f) (hθ : 0 < θ) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, k0, k1⟩ := hf
  have a1 : Tendsto (fun t : ℝ => K * t ^ θ) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto
    rw [zero_rpow hθ.ne'] at h
    simpa using (h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
  refine squeeze_zero_norm' ?_ a1
  filter_upwards [Ioo_mem_nhdsGT_of_mem (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, one_pos⟩)] with s hs
  rw [Real.norm_eq_abs]; exact k1 s hs.1 hs.2

theorem OO.van {c : ℝ} (hf : OO θ f) (h : 0 < c / 2 + θ) : Van c f := by
  have h1 : OO (c / 2) (fun s : ℝ => s ^ (c / 2)) :=
    ⟨1, zero_le_one, fun s h0 _ => by rw [one_mul, abs_of_pos (rpow_pos_of_pos h0 _)]⟩
  exact (h1.mul hf).tendsto h

/-- s φ は 0 で連続(φ が 0 の近くで有界) -/
theorem cont_smul {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0)) (hb : OO 0 φ) :
    ContinuousOn (fun s => s * φ s) (Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
  · subst h
    have h1 : Tendsto (fun s => s * φ s) (𝓝[>] 0) (𝓝 0) :=
      ((OO.id.mul hb).mono (θ' := 1) (by linarith)).tendsto one_pos
    have h2 : ContinuousWithinAt (fun s => s * φ s) (Ioi 0) 0 := by
      show Tendsto _ _ (𝓝 (0 * φ 0)); rw [zero_mul]; exact h1
    exact continuousWithinAt_Ioi_iff_Ici.mp h2
  · exact ((continuousOn_id.mul hc).continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-! ### 右辺 -/

/-- n = 1 − 2sM -/
def pn (s M : ℝ) : ℝ := 1 - 2 * s * M
def B0 (U H : ℝ) : ℝ := 2 * H ^ 2 + 4 * U ^ 2
def B1 (s U H : ℝ) : ℝ := -4 * H ^ 2 * U + 2 * s * H ^ 2 * U ^ 2 - 4 * U ^ 3 + s * U ^ 4
/-- e = e0 + s e1 -/
noncomputable def e0 (U H : ℝ) : ℝ := 6 * U ^ 2 + 3 / 2 * H ^ 2
noncomputable def e1 (s U H M w z : ℝ) : ℝ :=
  -2 * M * (2 * U + s * w) ^ 2 + 4 * U * w + s * w ^ 2 + (-2 * U ^ 3 + s * U ^ 4 / 2)
    + (-M * (H + s * z) ^ 2 + H * z + s * z ^ 2 / 2) + (-2 * U * H ^ 2 + s * U ^ 2 * H ^ 2)
/-- F = F0 + s F1 -/
def F0 (al U H : ℝ) : ℝ := al * (2 * U * B0 U H) - H ^ 2 - 3 * U ^ 2
noncomputable def F1 (al s U H M w : ℝ) : ℝ :=
  (al * (2 * U * B1 s U H + w * (B0 U H + s * B1 s U H)) + H ^ 2 * U + U ^ 3 - 2 * M * w
    + 2 * M * F0 al U H) / pn s M
/-- G = G0 + s G1 -/
def G0 (al U H M : ℝ) : ℝ := al * (H * B0 U H) + 2 * H * M - 4 * H * U
noncomputable def G1 (al s U H M z : ℝ) : ℝ :=
  (al * (H * B1 s U H + z * (B0 U H + s * B1 s U H)) + 2 * H * U ^ 2 - 2 * M * z
    + 2 * M * G0 al U H M) / pn s M

/-! ### 系 -/

/-- 中心の方程式の系 -/
structure Sys (al : ℝ) (U H M w z : ℝ → ℝ) : Prop where
  cU : ContinuousOn U (Ici 0)
  cH : ContinuousOn H (Ici 0)
  dU : ∀ s, 0 < s → HasDerivAt U (w s / 2) s
  dH : ∀ s, 0 < s → HasDerivAt H (z s / 2) s
  np : ∀ s, 0 ≤ s → 1 / 2 ≤ pn s (M s)
  eM : Sol 3 (fun s => al * e0 (U s) (H s) + s * (al * e1 s (U s) (H s) (M s) (w s) (z s))) M
  ew : Sol 5 (fun s => F0 al (U s) (H s) + s * F1 al s (U s) (H s) (M s) (w s)) w
  ez : Sol 5 (fun s => G0 al (U s) (H s) (M s) + s * G1 al s (U s) (H s) (M s) (z s)) z
  bM : OO 0 M
  bw : OO 0 w
  bz : OO 0 z
  M0 : M 0 = (al * e0 (U 0) (H 0) + 0 * (al * e1 0 (U 0) (H 0) (M 0) (w 0) (z 0))) / 3
  w0 : w 0 = (F0 al (U 0) (H 0) + 0 * F1 al 0 (U 0) (H 0) (M 0) (w 0)) / 5
  z0 : z 0 = (G0 al (U 0) (H 0) (M 0) + 0 * G1 al 0 (U 0) (H 0) (M 0) (z 0)) / 5

/-- 連続なら 0 の近くで有界 -/
theorem OO.of_cont {φ : ℝ → ℝ} (h : ContinuousOn φ (Ici 0)) : OO 0 φ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.mono Icc_subset_Ici_self)
  refine ⟨|C|, abs_nonneg C, fun s h0 h1 => ?_⟩
  rw [rpow_zero, mul_one]
  exact (hC s ⟨h0.le, h1.le⟩).trans (le_abs_self C)

section smooth
variable {n : WithTop ℕ∞} {S : Set ℝ} {al : ℝ} {U H M w z : ℝ → ℝ}

theorem s_B0 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) :
    ContDiffOn ℝ n (fun s => B0 (U s) (H s)) S :=
  (contDiffOn_const.mul (hH.pow 2)).add (contDiffOn_const.mul (hU.pow 2))

theorem s_B1 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) :
    ContDiffOn ℝ n (fun s => B1 s (U s) (H s)) S :=
  ((((contDiffOn_const.mul (hH.pow 2)).mul hU).add
    (((contDiffOn_const.mul contDiffOn_id).mul (hH.pow 2)).mul (hU.pow 2))).sub
    (contDiffOn_const.mul (hU.pow 3))).add (contDiffOn_id.mul (hU.pow 4))

theorem s_e0 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) :
    ContDiffOn ℝ n (fun s => e0 (U s) (H s)) S :=
  (contDiffOn_const.mul (hU.pow 2)).add (contDiffOn_const.mul (hH.pow 2))

theorem s_e1 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) (hM : ContDiffOn ℝ n M S)
    (hw : ContDiffOn ℝ n w S) (hz : ContDiffOn ℝ n z S) :
    ContDiffOn ℝ n (fun s => e1 s (U s) (H s) (M s) (w s) (z s)) S := by
  have i : ContDiffOn ℝ n (fun s : ℝ => s) S := contDiffOn_id
  have k : ∀ c : ℝ, ContDiffOn ℝ n (fun _ : ℝ => c) S := fun c => contDiffOn_const
  exact (((((k (-2)).mul hM).mul ((((k 2).mul hU).add (i.mul hw)).pow 2)).add (((k 4).mul hU).mul hw)).add
    (i.mul (hw.pow 2))).add (((k (-2)).mul (hU.pow 3)).add ((i.mul (hU.pow 4)).div_const 2)) |>.add
    (((hM.neg.mul ((hH.add (i.mul hz)).pow 2)).add (hH.mul hz)).add ((i.mul (hz.pow 2)).div_const 2)) |>.add
    ((((k (-2)).mul hU).mul (hH.pow 2)).add ((i.mul (hU.pow 2)).mul (hH.pow 2)))

theorem s_F0 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) :
    ContDiffOn ℝ n (fun s => F0 al (U s) (H s)) S :=
  ((contDiffOn_const.mul ((contDiffOn_const.mul hU).mul (s_B0 hU hH))).sub (hH.pow 2)).sub
    (contDiffOn_const.mul (hU.pow 2))

theorem s_G0 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) (hM : ContDiffOn ℝ n M S) :
    ContDiffOn ℝ n (fun s => G0 al (U s) (H s) (M s)) S :=
  ((contDiffOn_const.mul (hH.mul (s_B0 hU hH))).add ((contDiffOn_const.mul hH).mul hM)).sub
    ((contDiffOn_const.mul hH).mul hU)

theorem s_pn (hM : ContDiffOn ℝ n M S) : ContDiffOn ℝ n (fun s => pn s (M s)) S :=
  contDiffOn_const.sub ((contDiffOn_const.mul contDiffOn_id).mul hM)

theorem s_F1 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) (hM : ContDiffOn ℝ n M S)
    (hw : ContDiffOn ℝ n w S) (hn : ∀ s ∈ S, pn s (M s) ≠ 0) :
    ContDiffOn ℝ n (fun s => F1 al s (U s) (H s) (M s) (w s)) S := by
  have i : ContDiffOn ℝ n (fun s : ℝ => s) S := contDiffOn_id
  have k : ∀ c : ℝ, ContDiffOn ℝ n (fun _ : ℝ => c) S := fun c => contDiffOn_const
  have b0 := s_B0 hU hH
  have b1 := s_B1 hU hH
  exact (((((k al).mul ((((k 2).mul hU).mul b1).add (hw.mul (b0.add (i.mul b1))))).add
    ((hH.pow 2).mul hU)).add (hU.pow 3)).sub (((k 2).mul hM).mul hw) |>.add
    (((k 2).mul hM).mul (s_F0 hU hH))).div (s_pn hM) hn

theorem s_G1 (hU : ContDiffOn ℝ n U S) (hH : ContDiffOn ℝ n H S) (hM : ContDiffOn ℝ n M S)
    (hz : ContDiffOn ℝ n z S) (hn : ∀ s ∈ S, pn s (M s) ≠ 0) :
    ContDiffOn ℝ n (fun s => G1 al s (U s) (H s) (M s) (z s)) S := by
  have i : ContDiffOn ℝ n (fun s : ℝ => s) S := contDiffOn_id
  have k : ∀ c : ℝ, ContDiffOn ℝ n (fun _ : ℝ => c) S := fun c => contDiffOn_const
  have b0 := s_B0 hU hH
  have b1 := s_B1 hU hH
  exact ((((k al).mul ((hH.mul b1).add (hz.mul (b0.add (i.mul b1))))).add
    (((k 2).mul hH).mul (hU.pow 2))).sub (((k 2).mul hM).mul hz) |>.add
    (((k 2).mul hM).mul (s_G0 hU hH hM))).div (s_pn hM) hn

end smooth

/-! ### 有界性 -/

section bounded
variable {al : ℝ} {U H M w z : ℝ → ℝ}

theorem OO.pow {f : ℝ → ℝ} (hf : OO 0 f) (k : ℕ) : OO 0 (fun s => f s ^ k) := by
  induction k with
  | zero => simpa using OO.const 1
  | succ k ih =>
    refine ((ih.mul hf).mono (θ' := 0) (by linarith)).congr fun s _ _ => ?_
    rw [pow_succ]

theorem OO.mul0 {f g : ℝ → ℝ} (hf : OO 0 f) (hg : OO 0 g) : OO 0 (fun s => f s * g s) :=
  (hf.mul hg).mono (by linarith)

theorem b_B0 (hU : OO 0 U) (hH : OO 0 H) : OO 0 (fun s => B0 (U s) (H s)) :=
  ((hH.pow 2).smul 2).add ((hU.pow 2).smul 4)

theorem id0 : OO 0 (fun s : ℝ => s) := OO.id.mono zero_le_one

theorem b_B1 (hU : OO 0 U) (hH : OO 0 H) : OO 0 (fun s => B1 s (U s) (H s)) :=
  (((((hH.pow 2).smul (-4)).mul0 hU).add (((id0.smul 2).mul0 (hH.pow 2)).mul0 (hU.pow 2))).sub
    ((hU.pow 3).smul 4)).add (id0.mul0 (hU.pow 4))

theorem b_e1 (hU : OO 0 U) (hH : OO 0 H) (hM : OO 0 M) (hw : OO 0 w) (hz : OO 0 z) :
    OO 0 (fun s => e1 s (U s) (H s) (M s) (w s) (z s)) := by
  have d2 : ∀ {f : ℝ → ℝ}, OO 0 f → OO 0 (fun s => f s / 2) := fun {f} hf =>
    (hf.smul (1 / 2)).congr fun s _ _ => by ring
  exact ((((((hM.smul (-2)).mul0 (((hU.smul 2).add (id0.mul0 hw)).pow 2)).add ((hU.smul 4).mul0 hw)).add
    (id0.mul0 (hw.pow 2))).add (((hU.pow 3).smul (-2)).add (d2 (id0.mul0 (hU.pow 4))))).add
    (((hM.neg.mul0 ((hH.add (id0.mul0 hz)).pow 2)).add (hH.mul0 hz)).add (d2 (id0.mul0 (hz.pow 2))))).add
    (((hU.smul (-2)).mul0 (hH.pow 2)).add ((id0.mul0 (hU.pow 2)).mul0 (hH.pow 2)))

theorem b_F0 (hU : OO 0 U) (hH : OO 0 H) : OO 0 (fun s => F0 al (U s) (H s)) :=
  ((((hU.smul 2).mul0 (b_B0 hU hH)).smul al).sub (hH.pow 2)).sub ((hU.pow 2).smul 3)

theorem b_G0 (hU : OO 0 U) (hH : OO 0 H) (hM : OO 0 M) : OO 0 (fun s => G0 al (U s) (H s) (M s)) :=
  (((hH.mul0 (b_B0 hU hH)).smul al).add ((hH.smul 2).mul0 hM)).sub ((hH.smul 4).mul0 hU)

theorem b_F1 (hU : OO 0 U) (hH : OO 0 H) (hM : OO 0 M) (hw : OO 0 w) (hn : ∀ s, 0 < s → 1 / 2 ≤ pn s (M s)) :
    OO 0 (fun s => F1 al s (U s) (H s) (M s) (w s)) := by
  have b0 := b_B0 hU hH
  have b1 := b_B1 hU hH
  exact OO.div ((((((((hU.smul 2).mul0 b1).add (hw.mul0 (b0.add (id0.mul0 b1)))).smul al).add
    ((hH.pow 2).mul0 hU)).add (hU.pow 3)).sub ((hM.smul 2).mul0 hw)).add ((hM.smul 2).mul0 (b_F0 hU hH))) hn

theorem b_G1 (hU : OO 0 U) (hH : OO 0 H) (hM : OO 0 M) (hz : OO 0 z) (hn : ∀ s, 0 < s → 1 / 2 ≤ pn s (M s)) :
    OO 0 (fun s => G1 al s (U s) (H s) (M s) (z s)) := by
  have b0 := b_B0 hU hH
  have b1 := b_B1 hU hH
  exact OO.div (((((((hH.mul0 b1).add (hz.mul0 (b0.add (id0.mul0 b1)))).smul al).add
    ((hH.smul 2).mul0 (hU.pow 2))).sub ((hM.smul 2).mul0 hz)).add ((hM.smul 2).mul0 (b_G0 hU hH hM)))) hn

end bounded

/-! ### 滑らかさ -/

section main
variable {al : ℝ} {U H M w z : ℝ → ℝ}

/-- 微分が連続に延びる関数 -/
theorem ext_deriv {k : ℕ} {U w : ℝ → ℝ} (cU : ContinuousOn U (Ici 0))
    (dU : ∀ s, 0 < s → HasDerivAt U (w s / 2) s) (hw : ContDiffOn ℝ k w (Ici 0)) :
    ContDiffOn ℝ (k + 1) U (Ici 0) := by
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt U (w s / 2) (Ici 0) s := by
    intro s hs
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
    · subst h
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
        (fun t ht => (dU t ht).differentiableAt.differentiableWithinAt)
        ((cU 0 left_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
      have h1 : Tendsto (fun t => w t / 2) (𝓝[>] 0) (𝓝 (w 0 / 2)) :=
        ((hw.continuousOn 0 left_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).div_const 2
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (dU t ht).deriv.symm
    · exact (dU s h).hasDerivWithinAt
  rw [contDiffOn_succ_iff_derivWithin hU]
  exact ⟨fun s hs => (d s hs).differentiableWithinAt, by simp,
    (hw.div_const 2).congr fun s hs => (d s hs).derivWithin (hU s hs)⟩

theorem cont_of_sol {c : ℝ} {f g : ℝ → ℝ} (h : Sol c f g) : ContinuousOn g (Ioi 0) :=
  fun s hs => (h s hs).continuousAt.continuousWithinAt

/-- 中心の系の解は [0, ∞) で C^k -/
theorem Sys.reg (S : Sys al U H M w z) (k : ℕ) : ContDiffOn ℝ k U (Ici 0) ∧ ContDiffOn ℝ k H (Ici 0) ∧
    ContDiffOn ℝ k M (Ici 0) ∧ ContDiffOn ℝ k w (Ici 0) ∧ ContDiffOn ℝ k z (Ici 0) := by
  have np' : ∀ s, 0 < s → 1 / 2 ≤ pn s (M s) := fun s hs => S.np s hs.le
  have nne : ∀ s ∈ Ici (0 : ℝ), pn s (M s) ≠ 0 := fun s hs => by
    have := S.np s hs
    intro h; rw [h] at this; norm_num at this
  have nne' : ∀ s ∈ Ioi (0 : ℝ), pn s (M s) ≠ 0 := fun s hs => nne s (Ioi_subset_Ici_self hs)
  have vM : Van 3 M := S.bM.van (by norm_num)
  have vw : Van 5 w := S.bw.van (by norm_num)
  have vz : Van 5 z := S.bz.van (by norm_num)
  induction k with
  | zero =>
    have z0 : ∀ {f : ℝ → ℝ} {T : Set ℝ}, ContinuousOn f T → ContDiffOn ℝ 0 f T := fun h => contDiffOn_zero.mpr h
    have bU := OO.of_cont S.cU
    have bH := OO.of_cont S.cH
    have cU' := z0 (S.cU.mono Ioi_subset_Ici_self)
    have cH' := z0 (S.cH.mono Ioi_subset_Ici_self)
    have cM' := z0 (cont_of_sol S.eM)
    have cw' := z0 (cont_of_sol S.ew)
    have cz' := z0 (cont_of_sol S.ez)
    have cM : ContinuousOn M (Ici 0) := by
      refine reg_zero (by norm_num) ?_ S.eM vM S.M0
      refine (continuousOn_const.mul (s_e0 (z0 S.cU) (z0 S.cH)).continuousOn).add ?_
      exact cont_smul (continuousOn_const.mul (s_e1 cU' cH' cM' cw' cz').continuousOn)
        ((b_e1 bU bH S.bM S.bw S.bz).smul al)
    have cw : ContinuousOn w (Ici 0) := by
      refine reg_zero (by norm_num) ?_ S.ew vw S.w0
      exact (s_F0 (z0 S.cU) (z0 S.cH)).continuousOn.add
        (cont_smul (s_F1 cU' cH' cM' cw' nne').continuousOn (b_F1 bU bH S.bM S.bw np'))
    have cz : ContinuousOn z (Ici 0) := by
      refine reg_zero (by norm_num) ?_ S.ez vz S.z0
      exact (s_G0 (z0 S.cU) (z0 S.cH) (z0 cM)).continuousOn.add
        (cont_smul (s_G1 cU' cH' cM' cz' nne').continuousOn (b_G1 bU bH S.bM S.bz np'))
    simp only [Nat.cast_zero]
    exact ⟨z0 S.cU, z0 S.cH, z0 cM, z0 cw, z0 cz⟩
  | succ k ih =>
    obtain ⟨iU, iH, iM, iw, iz⟩ := ih
    push_cast
    have jU := ext_deriv S.cU S.dU iw
    have jH := ext_deriv S.cH S.dH iz
    have jM : ContDiffOn ℝ (k + 1) M (Ici 0) :=
      gain (by norm_num) (contDiffOn_const.mul (s_e0 jU jH)) (contDiffOn_const.mul (s_e1 iU iH iM iw iz))
        (fun s _ => rfl) S.eM vM S.M0
    exact ⟨jU, jH, jM,
      gain (by norm_num) (s_F0 jU jH) (s_F1 iU iH iM iw nne) (fun s _ => rfl) S.ew vw S.w0,
      gain (by norm_num) (s_G0 jU jH jM) (s_G1 iU iH iM iz nne) (fun s _ => rfl) S.ez vz S.z0⟩

end main

end CFT.MonopoleCentre
