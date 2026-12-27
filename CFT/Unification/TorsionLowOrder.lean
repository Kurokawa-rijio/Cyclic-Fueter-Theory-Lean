/-
  VIII.2 の補題の 3 段目:f = ∂φ、s ≠ 0 のとき、低次の方程式 E = 0 は
  計量の方程式(下の断りの意味)と H の方程式の組と同値である

  記号は BismutFrame.lean と TorsionYangMills.lean のとおり(任意次元、正規直交枠、Euclid 符号)。
    G_bd = R_bd + 2 (∇_d f)_b − s² Σ_ax H_bax H_dax          (metricEq)
    B_bd = Σ_a (∇_a H)_abd − 2 Σ_a f_a H_abd                  (fluxEq)
  s = 1/2、f = ∂φ のとき、G = R_bd + 2∇_b∇_dφ − (1/4)H²_bd、B = e^{2φ}∇^a(e^{−2φ}H_abd)
  (H²_bd = Σ_ax H_bax H_dax)。

  定理:
    * lowE_split:E_bd = G_bd + s B_bd(f は任意)
    * hess_symm:f = ∂φ なら (∇_d f)_b は対称
    * metricEq_symm, fluxEq_anti:f = ∂φ なら G は対称、B は(f によらず)反対称
    * lowE_zero_iff:f = ∂φ、s ≠ 0 なら、E = 0 ⇔ G = 0 かつ B = 0
    * ymTor_of_eqs:dH = 0、G = 0、B = 0 なら、Ω_{−s} のゲージ場の方程式が成り立つ

  断り:G と B が作用の変分から出ることは形式化していない。計量の変分だけから出る式は
  G_bd − (1/2) g_bd Φ = 0(Φ はディラトンの方程式の左辺)で、G = 0 はディラトンの方程式 Φ = 0 を使って
  Φ の項を消した形である。Φ = 0 そのものは E = 0 に含まれず、この段の定理では使わない。
-/
import CFT.Unification.TorsionYangMills

namespace CFT.BdR

namespace OFrame

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R] (F : OFrame ι R)

/-- 計量の方程式の左辺 G_bd -/
def metricEq (H : ι → ι → ι → R) (s : ℚ) (f : ι → R) (b d : ι) : R :=
  F.ricT F.Γ b d + 2 * F.D1 F.Γ f b d - algebraMap ℚ R s ^ 2 * ∑ a, ∑ x, H b a x * H d a x

/-- H の方程式の左辺 B_bd -/
def fluxEq (H : ι → ι → ι → R) (f : ι → R) (b d : ι) : R :=
  ∑ a, F.D3 H a a b d - 2 * ∑ a, f a * H a b d

/-- **低次の方程式の分解** E_bd = G_bd + s B_bd -/
theorem lowE_split {H : ι → ι → ι → R} (hH : Alt3 H) (s : ℚ) (f : ι → R) (b d : ι) :
    F.lowE H s f b d = F.metricEq H s f b d + algebraMap ℚ R s * F.fluxEq H f b d := by
  have z : ∀ a x, H a x a = 0 := by
    intro a x
    refine eq_zero_of_two_mul ?_
    have := hH.s13 a x a
    linear_combination this
  have zD : ∀ a, F.D3 H d a b a = 0 := by
    intro a
    refine eq_zero_of_two_mul ?_
    have h1 := F.D3_s12 hH d a b a
    have h2 := F.D3_s23 hH d b a a
    have h3 : F.D3 H d b a a = 0 := eq_zero_of_two_mul (by linear_combination h2)
    linear_combination 2 * h1 - 2 * h3
  have h1 : F.ricT (F.Om H s) b d
      = ∑ a, F.Riem a b a d + algebraMap ℚ R s * ∑ a, F.D3 H a a b d
        - algebraMap ℚ R s ^ 2 * ∑ a, ∑ x, H b a x * H d a x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hx : ∑ x, (H a x a * H x b d - H a x d * H x b a) = -∑ x, H b a x * H d a x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [z a x, hH.cyc d a x, ← hH.cyc x b a]; ring
    rw [F.curv_Om, zD a, hx]; ring
  have h2 : F.D1 (F.Om H s) f b d
      = F.D1 F.Γ f b d - algebraMap ℚ R s * ∑ a, f a * H a b d := by
    simp only [D1, Om, add_mul, Finset.sum_add_distrib]
    have : ∑ x, algebraMap ℚ R s * H x b d * f x = algebraMap ℚ R s * ∑ a, f a * H a b d := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]; ring
  have h3 : F.ricT F.Γ b d = ∑ a, F.Riem a b a d := rfl
  simp only [lowE, metricEq, fluxEq]
  rw [h1, h2, h3]; ring

/-- Levi-Civita の Ricci テンソルは対称 -/
theorem ric_symm (b d : ι) : F.ricT F.Γ b d = F.ricT F.Γ d b :=
  Finset.sum_congr rfl fun a _ => F.riem_pair a b a d

/-- スカラー場の Hesse 行列は対称 -/
theorem hess_symm (φ : R) (b d : ι) :
    F.D1 F.Γ (fun a => F.e a φ) b d = F.D1 F.Γ (fun a => F.e a φ) d b := by
  have h := F.torsion d b φ
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  simp only [D1]
  linear_combination h

theorem metricEq_symm (H : ι → ι → ι → R) (s : ℚ) (φ : R) (b d : ι) :
    F.metricEq H s (fun a => F.e a φ) b d = F.metricEq H s (fun a => F.e a φ) d b := by
  have h : ∑ a, ∑ x, H b a x * H d a x = ∑ a, ∑ x, H d a x * H b a x :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp only [metricEq]
  rw [F.ric_symm b d, F.hess_symm φ b d, h]

theorem fluxEq_anti {H : ι → ι → ι → R} (hH : Alt3 H) (f : ι → R) (b d : ι) :
    F.fluxEq H f b d = -F.fluxEq H f d b := by
  have h1 : ∑ a, F.D3 H a a b d = -∑ a, F.D3 H a a d b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => F.D3_s23 hH a a b d
  have h2 : ∑ a, f a * H a b d = -∑ a, f a * H a d b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hH.s23 a b d]; ring
  simp only [fluxEq]
  rw [h1, h2]; ring

/-- **E = 0 ⇔ 計量の方程式 かつ H の方程式**(f = ∂φ、s ≠ 0) -/
theorem lowE_zero_iff {H : ι → ι → ι → R} (hH : Alt3 H) {s : ℚ} (hs : s ≠ 0) (φ : R) :
    (∀ b d, F.lowE H s (fun a => F.e a φ) b d = 0)
      ↔ (∀ b d, F.metricEq H s (fun a => F.e a φ) b d = 0)
        ∧ (∀ b d, F.fluxEq H (fun a => F.e a φ) b d = 0) := by
  constructor
  · intro h
    have hG : ∀ b d, F.metricEq H s (fun a => F.e a φ) b d = 0 := by
      intro b d
      refine eq_zero_of_two_mul ?_
      have h1 := h b d
      have h2 := h d b
      rw [F.lowE_split hH] at h1 h2
      rw [← F.metricEq_symm H s φ b d] at h2
      have h3 := F.fluxEq_anti hH (fun a => F.e a φ) b d
      linear_combination h1 + h2 - algebraMap ℚ R s * h3
    refine ⟨hG, fun b d => ?_⟩
    have h1 := h b d
    rw [F.lowE_split hH, hG b d, zero_add] at h1
    have hu : algebraMap ℚ R s⁻¹ * algebraMap ℚ R s = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hs, map_one]
    linear_combination algebraMap ℚ R s⁻¹ * h1 - F.fluxEq H (fun a => F.e a φ) b d * hu
  · rintro ⟨hG, hB⟩ b d
    rw [F.lowE_split hH, hG, hB]; ring

/-- dH = 0 と、計量の方程式・H の方程式から、Ω_{−s} のゲージ場の方程式が従う(f は任意) -/
theorem ymTor_of_eqs {H : ι → ι → ι → R} (hH : Alt3 H) (hd : ∀ a b c d, F.dH H a b c d = 0)
    (s : ℚ) (f : ι → R) (hG : ∀ b d, F.metricEq H s f b d = 0) (hB : ∀ b d, F.fluxEq H f b d = 0)
    (b k d : ι) : F.ymTor H s f b k d = 0 :=
  F.ymTor_of_lowE hH hd s f (fun b d => by rw [F.lowE_split hH, hG, hB]; ring) b k d

end OFrame

end CFT.BdR
