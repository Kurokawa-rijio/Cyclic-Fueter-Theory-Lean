/-
  鍵 K3（XV.10-T の線形化）：重力波とゲージ場のテンソルのモードの 2 × 2 の連立方程式と、左右の対称性。

  計量 g_t = U(−dη² + (δ_ab + t h q_ab)θ^aθ^b)、ゲージ場 A^i = −(1 + f)θ^i + t φ q_ia θ^a、q は TT テンソルで Cq = cq、K = f² − 1。
  * `coupled_equations`：線形化した Einstein–Yang–Mills の方程式（G_μν = κT_μν と D_μF^{iμν} = 0 の全成分）⇔
      φ″ + (c² + 2cf + 1)φ + (f′h)′ + K(c + f)h = 0、
      h″ + (U′/U)h′ + (c² − 1)h = 2κU⁻¹[2f′φ′ − 2K(c + f)φ + (f′² − K²)h]。
    κ = 8πG/g²（T は結合定数 1 で書いた応力）。c² + 2cf + 1 = (c + f)² − K。
  * `parity_equations`：(f, c, φ) → (−f, −c, −φ) で連立は不変。帽子 f = 0 では c = n の解と c = −n の解が φ → −φ で移り合う。
  * `helicity_split`：f ≠ 0 では φ の係数が c = n と c = −n で 4nf だけ違う。
  * `parity_background`：反転 p → p⁻¹ と、ゲージ変換 g = p で、背景のゲージ場は f → −f に移る。帽子 f = 0 は不変。
  範囲：複素数値の摂動、計量とゲージ場の TT の部分だけ。宇宙項は入れない。一つの時刻 η ごとの主張。
-/
import CFT.Quantum.FrameStressLinear
import CFT.Quantum.GaugePerturbation
import CFT.Quantum.MixingSelection

set_option maxHeartbeats 1000000

namespace CFT.Coupled

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.FrameEin CFT.TensorPert CFT.GaugePert
open scoped DualNumber

/-! ### 応力の 1 次の微分 -/

section natural

variable {J : ℂ → Jet ℂ} {K : Jet ℂ[ε]} {B : ℂ → GJet ℂ} {L : GJet ℂ[ε]}

theorem J1_fl (h : JJ J K) (b : JG B L) (i a κ : Fin 4) : J1 (fun t => FrameEin.fl (J t) (B t) i a κ) (FrameEin.fl K L i a κ) := by
  unfold FrameEin.fl
  exact J1.sum fun l => (h.gi κ l).mul (J1_fs b i a l)

theorem J1_fsq (h : JJ J K) (b : JG B L) : J1 (fun t => fsq (J t) (B t)) (fsq K L) := by
  unfold fsq
  exact J1.sum fun i => J1.sum fun μ => J1.sum fun ν => (J1_fs b i μ ν).mul (J1_fu h b i μ ν)

theorem J1_tm (h : JJ J K) (b : JG B L) (hf : ℂ) (a c : Fin 4) :
    J1 (fun t => tm hf (J t) (B t) a c) (tm (TrivSqZeroExt.inl hf) K L a c) := by
  unfold tm
  exact (J1.sum fun i => J1.sum fun κ => (J1_fl h b i c κ).mul (J1_fs b i a κ)).sub
    ((((J1.inl hf).mul (J1.inl hf)).mul (h.g a c)).mul (J1_fsq h b))

end natural

/-- 計量 g、ゲージ場 A の Yang–Mills の応力 T_ab の枠での成分（定義、結合定数は 1） -/
noncomputable def tmT (g A : Fin 4 → Fin 4 → ℝ → S3 → ℂ) (a b : Fin 4) (η : ℝ) (p : S3) : ℂ :=
  tm (1 / 2) (jetOf g η p) (gjetOf A η p) a b

/-- 応力の対角成分の背景の係数（定義） -/
noncomputable def tb (Ui f1 K : ℂ) (a : Fin 4) : ℂ :=
  (![-(3 * (1 / 2) * Ui), 1 / 2 * Ui, 1 / 2 * Ui, 1 / 2 * Ui] : Fin 4 → ℂ) a * (f1 * f1 + K * K)

theorem anis_map {A B : Type*} [CommRing A] [CommRing B] (F : A →+* B) (al al1 : A) (P Q : Fin 6 → A) (G : Fin 4 → Fin 6 → A)
    (m : Fin 6) : anis (F al) (F al1) (fun m => F (P m)) (fun m => F (Q m)) (fun k m => F (G k m)) m = F (anis al al1 P Q G m) := by
  unfold anis
  rw [rotL_map]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]

section main

variable {U U1 U2 h h1 h2 al al1 al2 φ φ1 φ2 f f1 f2 : ℝ → ℂ} {q : Fin 3 → Fin 3 → S3 → ℂ}

/-- 種類：定理（重）。応力の t = 0 での値と微分 -/
theorem tmT_deriv (H : IsTT q) {η : ℝ} (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    (ha : ∀ᶠ s in nhds η, HasDerivAt al (al1 s) s) (ha1 : HasDerivAt al1 (al2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) (p : S3) (a b : Fin 4) :
    tmT (metric U h q 0) (gauge al φ q 0) a b η p
        = (mm a b : ℂ) * tb (U η)⁻¹ (al1 η) ((1 + al η) * (1 + al η) - 1) a ∧
      HasDerivAt (fun t => tmT (metric U h q t) (gauge al φ q t) a b η p)
        ((U η)⁻¹ * sy (fun m => 1 / 2 * (al1 η * al1 η + ((1 + al η) * (1 + al η) - 1) * ((1 + al η) * (1 + al η) - 1))
            * (h η * cm q m p) + anis (al η) (al1 η) (fun m => h η * cm q m p) (fun m => φ η * cm q m p) (dD (φ η) (φ1 η) q p) m) a b)
        0 := by
  haveI cd : Ctx (ι (U η)) (ι (U η)⁻¹) (DualNumber.eps : ℂ[ε]) (ι (1 / 2)) := ctx_dual hη
  have k := J1_tm (metric_JJ H hU hU1 hh hh1 hη p) (gauge_JG H ha ha1 hp hp1 p) (1 / 2) a b
  have r := ttrel_map ι (ttrel H (h η) (h1 η) (h2 η) p)
  have s := ttrel_map ι (ttrel H (φ η) (φ1 η) (φ2 η) p)
  have e := tm_all (U := ι (U η)) (Ui := ι (U η)⁻¹) (U1 := ι (U1 η)) (U2 := ι (U2 η)) (e := (DualNumber.eps : ℂ[ε]))
    (hf := ι (1 / 2)) (al := ι (al η)) (al1 := ι (al1 η)) (al2 := ι (al2 η)) r s a b
  have e1 : (![-(3 * ι (1 / 2) * ι (U η)⁻¹), ι (1 / 2) * ι (U η)⁻¹, ι (1 / 2) * ι (U η)⁻¹, ι (1 / 2) * ι (U η)⁻¹] : Fin 4 → ℂ[ε]) a
      * (ι (al1 η) * ι (al1 η) + ((1 + ι (al η)) * (1 + ι (al η)) - 1) * ((1 + ι (al η)) * (1 + ι (al η)) - 1))
      = ι (tb (U η)⁻¹ (al1 η) ((1 + al η) * (1 + al η) - 1) a) := by
    unfold tb
    have v : ∀ a : Fin 4, (![-(3 * ι (1 / 2) * ι (U η)⁻¹), ι (1 / 2) * ι (U η)⁻¹, ι (1 / 2) * ι (U η)⁻¹,
        ι (1 / 2) * ι (U η)⁻¹] : Fin 4 → ℂ[ε]) a
        = ι ((![-(3 * (1 / 2) * (U η)⁻¹), 1 / 2 * (U η)⁻¹, 1 / 2 * (U η)⁻¹, 1 / 2 * (U η)⁻¹] : Fin 4 → ℂ) a) := fun a => by
      rcases fin4 a with rfl | rfl | rfl | rfl
      · show -(3 * ι (1 / 2) * ι (U η)⁻¹) = ι (-(3 * (1 / 2) * (U η)⁻¹))
        simp only [map_neg, map_mul, map_ofNat]
      · exact (map_mul ι _ _).symm
      · exact (map_mul ι _ _).symm
      · exact (map_mul ι _ _).symm
    rw [v]
    simp only [map_add, map_sub, map_mul, map_one]
  have e2 : (fun m => ι (1 / 2) * (ι (al1 η) * ι (al1 η) + ((1 + ι (al η)) * (1 + ι (al η)) - 1) * ((1 + ι (al η)) * (1 + ι (al η)) - 1))
        * ι (h η * cm q m p) + anis (ι (al η)) (ι (al1 η)) (fun m => ι (h η * cm q m p)) (fun m => ι (φ η * cm q m p))
          (fun k m => ι (dD (φ η) (φ1 η) q p k m)) m)
      = fun m => ι (1 / 2 * (al1 η * al1 η + ((1 + al η) * (1 + al η) - 1) * ((1 + al η) * (1 + al η) - 1)) * (h η * cm q m p)
          + anis (al η) (al1 η) (fun m => h η * cm q m p) (fun m => φ η * cm q m p) (dD (φ η) (φ1 η) q p) m) := funext fun m => by
    rw [anis_map]
    simp only [map_add, map_sub, map_mul, map_one]
  rw [e1, e2, sy_map (fun x => ι x) (map_zero ι)] at e
  have k' : J1 (fun t => tmT (metric U h q t) (gauge al φ q t) a b η p) _ := e ▸ k
  have f1 : ∀ (z : ℤ) (u a b : ℂ), ((z : ℂ[ε]) * ι a + DualNumber.eps * (ι u * ι b)).fst = (z : ℂ) * a := fun z u a b => by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, DualNumber.fst_eps, ι_apply,
      TrivSqZeroExt.fst_inl]
    ring
  have f2 : ∀ (z : ℤ) (u a b : ℂ), ((z : ℂ[ε]) * ι a + DualNumber.eps * (ι u * ι b)).snd = u * b := fun z u a b => by
    simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_intCast,
      TrivSqZeroExt.fst_intCast, DualNumber.fst_eps, DualNumber.snd_eps, ι_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
    ring
  exact ⟨k'.1.trans (f1 _ _ _ _), k'.2.congr_deriv (f2 _ _ _ _)⟩

/-- 種類：定理。Cq = cq のとき、非等方な応力は [2f′φ′ − 2K(c + f)φ + (f′² − K²)h]q、K = f² − 1 -/
theorem anis_succ {c : ℂ} (hq : q ∈ eigC c) (f f1 x h φ φ1 : ℂ) (p : S3) (a b : Fin 3) :
    sy (fun m => x * (h * cm q m p) + anis (-(1 + f)) (-f1) (fun m => h * cm q m p) (fun m => φ * cm q m p) (dD φ φ1 q p) m)
        a.succ b.succ
      = (x * h + (2 * f1 * φ1 - 2 * (f ^ 2 - 1) * (c + f) * φ + (f1 ^ 2 - (f ^ 2 - 1) ^ 2) * h)) * q a b p := by
  have H := hq.1
  have key : ∀ (m : Fin 6) (a b : Fin 3), cm q m = q a b → rotL (dD φ φ1 q p) m = φ * dT q a b p →
      x * (h * cm q m p) + anis (-(1 + f)) (-f1) (fun m => h * cm q m p) (fun m => φ * cm q m p) (dD φ φ1 q p) m
        = (x * h + (2 * f1 * φ1 - 2 * (f ^ 2 - 1) * (c + f) * φ + (f1 ^ 2 - (f ^ 2 - 1) ^ 2) * h)) * q a b p := by
    intro m a b hm e2
    unfold anis
    rw [e2, eigC_dT hq]
    show x * (h * cm q m p) + (-2 * -f1 * (φ1 * cm q m p)
      - 2 * ((1 + -(1 + f)) * (1 + -(1 + f)) - 1) * (φ * ((c - 3) * q a b p) + (2 - -(1 + f)) * (φ * cm q m p))
      + (-f1 * -f1 - ((1 + -(1 + f)) * (1 + -(1 + f)) - 1) * ((1 + -(1 + f)) * (1 + -(1 + f)) - 1)) * (h * cm q m p)) = _
    rw [hm]
    ring
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := rotL_cm H φ φ1 p
  have t : ∀ a b, dT q a b p = dT q b a p := fun a b => congrFun ((dT_tt H).symm a b) p
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  · exact key 0 0 0 rfl v0
  · exact key 1 0 1 rfl v1
  · exact key 2 0 2 rfl v2
  · exact key 1 1 0 (H.symm 0 1) (by rw [v1, t])
  · exact key 3 1 1 rfl v3
  · exact key 4 1 2 rfl v4
  · exact key 2 2 0 (H.symm 0 2) (by rw [v2, t])
  · exact key 4 2 1 (H.symm 1 2) (by rw [v4, t])
  · exact key 5 2 2 rfl v5

/-! ### 連立方程式 -/

/-- 背景の Einstein 方程式 G = κT（時刻 η、定義） -/
def BackgroundE (κ : ℂ) (U h f φ : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (η : ℝ) : Prop :=
  ∀ μ ν p, einT (metric U h q 0) μ ν η p = κ * tmT (metric U h q 0) (gauge (fun s => -(1 + f s)) φ q 0) μ ν η p

/-- 線形化した Einstein–Yang–Mills の方程式（時刻 η、定義）：G_μν = κT_μν の全成分と、D_μF^{iμν} = 0（i = 1, 2, 3）の全成分の
    d/dt|₀ が 0 -/
def LinearEYM (κ : ℂ) (U h f φ : ℝ → ℂ) (q : Fin 3 → Fin 3 → S3 → ℂ) (η : ℝ) : Prop :=
  (∀ μ ν p, HasDerivAt (fun t => einT (metric U h q t) μ ν η p
    - κ * tmT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) μ ν η p) 0 0) ∧
  ∀ (a : Fin 3) (ν : Fin 4) (p : S3),
    HasDerivAt (fun t => ymT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) a.succ ν η p) 0 0

/-- ゲージ場の側の式（定義） -/
def eqφ (c f f1 f2 h h1 φ φ2 : ℂ) : ℂ :=
  φ2 + (c ^ 2 + 2 * c * f + 1) * φ + (f2 * h + f1 * h1) + (f ^ 2 - 1) * (c + f) * h

/-- 重力波の側の式（定義）、x = U′/U、y = 2κ/U -/
def eqh (c x y f f1 h h1 h2 φ φ1 : ℂ) : ℂ :=
  h2 + x * h1 + (c ^ 2 - 1) * h - y * (2 * f1 * φ1 - 2 * (f ^ 2 - 1) * (c + f) * φ + (f1 ^ 2 - (f ^ 2 - 1) ^ 2) * h)

/-- 種類：定理（重、2 × 2 の連立）。Cq = cq の TT テンソル q ≠ 0 について、背景の Einstein 方程式のもとで、
    線形化した Einstein–Yang–Mills の全成分 ⇔ 二つの式 -/
theorem coupled_equations {c κ : ℂ} (hq : q ∈ eigC c) (hne : ∃ a b p, q a b p ≠ 0) {η : ℝ}
    (hU : ∀ᶠ s in nhds η, HasDerivAt U (U1 s) s) (hU1 : HasDerivAt U1 (U2 η) η)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η) (hη : U η ≠ 0)
    (hf : ∀ᶠ s in nhds η, HasDerivAt f (f1 s) s) (hf1 : HasDerivAt f1 (f2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) (hbg : BackgroundE κ U h f φ q η) :
    LinearEYM κ U h f φ q η ↔ eqφ c (f η) (f1 η) (f2 η) (h η) (h1 η) (φ η) (φ2 η) = 0 ∧
      eqh c (U1 η / U η) (2 * κ / U η) (f η) (f1 η) (h η) (h1 η) (h2 η) (φ η) (φ1 η) = 0 := by
  have ha : ∀ᶠ s in nhds η, HasDerivAt (fun s => -(1 + f s)) (-(f1 s)) s := hf.mono fun s k => (k.const_add 1).neg
  have ha1 : HasDerivAt (fun s => -(f1 s)) ((fun s => -(f2 s)) η) η := hf1.neg
  have T := fun p μ ν => tmT_deriv (al2 := fun s => -(f2 s)) hq.1 hU hU1 hh hh1 hη ha ha1 hp hp1 p μ ν
  have E := fun p μ ν => einT_deriv hq.1 hU hU1 hh hh1 hη p μ ν
  have m11 : ((mm 1 1 : ℤ) : ℂ) = 1 := by rw [show mm 1 1 = 1 from by decide]; norm_num
  have bg : (3 * U1 η * U1 η * (U η)⁻¹ * (U η)⁻¹ * (U η)⁻¹ * (1 / 2) * (1 / 2) - U2 η * (U η)⁻¹ * (U η)⁻¹ - (U η)⁻¹) * U η
      = κ * (1 / 2 * (U η)⁻¹ * (-(f1 η) * -(f1 η) + ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1) * ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1))) := by
    have k := hbg 1 1 1
    rw [(E 1 1 1).1, (T 1 1 1).1, m11, one_mul, one_mul] at k
    exact k
  have hl : ∀ a b p, lapT q a b p = -(c ^ 2 - 3) * q a b p := fun a b p => eigC_sq hq a b p
  have z0 : ∀ (x : Fin 6 → ℂ) (ν : Fin 4), sy x 0 ν = 0 := fun x ν => by rcases fin4 ν with rfl | rfl | rfl | rfl <;> rfl
  have z1 : ∀ (x : Fin 6 → ℂ) (ν : Fin 4), sy x ν 0 = 0 := fun x ν => by rcases fin4 ν with rfl | rfl | rfl | rfl <;> rfl
  have D0 : ∀ μ ν p, (μ = 0 ∨ ν = 0) → HasDerivAt (fun t => einT (metric U h q t) μ ν η p
      - κ * tmT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) μ ν η p) 0 0 := fun μ ν p hz => by
    refine ((E p μ ν).2.sub ((T p μ ν).2.const_mul κ)).congr_deriv ?_
    rcases hz with rfl | rfl
    · rw [z0, z0, mul_zero, mul_zero, sub_zero]
    · rw [z1, z1, mul_zero, mul_zero, sub_zero]
  have Dab : ∀ a b p, HasDerivAt (fun t => einT (metric U h q t) (Fin.succ a) (Fin.succ b) η p
      - κ * tmT (metric U h q t) (gauge (fun s => -(1 + f s)) φ q t) (Fin.succ a) (Fin.succ b) η p)
      (1 / 2 * eqh c (U1 η / U η) (2 * κ / U η) (f η) (f1 η) (h η) (h1 η) (h2 η) (φ η) (φ1 η) * q a b p) 0 := fun a b p => by
    refine ((E p a.succ b.succ).2.sub ((T p a.succ b.succ).2.const_mul κ)).congr_deriv ?_
    rw [lin1_succ hq.1, hl, anis_succ hq, bg]
    unfold eqh
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  constructor
  · rintro ⟨K1, K2⟩
    refine ⟨(ym_tensor_iff hq hne hU hU1 hh hh1 hη hf hf1 hp hp1).mp K2, ?_⟩
    obtain ⟨a, b, p, hn⟩ := hne
    have k := (Dab a b p).unique (K1 a.succ b.succ p)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hn)).resolve_left (by norm_num)
  · rintro ⟨e1, e2⟩
    refine ⟨fun μ ν p => ?_, (ym_tensor_iff hq hne hU hU1 hh hh1 hη hf hf1 hp hp1).mpr e1⟩
    refine Fin.cases (D0 0 ν p (Or.inl rfl)) (fun a => ?_) μ
    refine Fin.cases (D0 _ 0 p (Or.inr rfl)) (fun b => ?_) ν
    exact (Dab a b p).congr_deriv (by rw [e2, mul_zero, zero_mul])

/-- 種類：定理（重、背景の方程式）。U = Ω² のとき、背景の Einstein 方程式 G = κT（全成分）⇔
    Ω″ = −Ω かつ Ω′² + Ω² = (κ/2)(f′² + (1 − f²)²)。`UniformEYM.uniform_eym_iff` の Einstein の部分と同じ形で、ℓ² = κ/2 -/
theorem background_iff {κ : ℂ} {O O1 O2 : ℝ → ℂ} (H : IsTT q) {η : ℝ} (hO : ∀ᶠ s in nhds η, HasDerivAt O (O1 s) s)
    (hO1 : HasDerivAt O1 (O2 η) η) (hη : O η ≠ 0) (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η)
    (hf : ∀ᶠ s in nhds η, HasDerivAt f (f1 s) s) (hf1 : HasDerivAt f1 (f2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) :
    BackgroundE κ (fun s => O s * O s) h f φ q η ↔
      O2 η = -O η ∧ O1 η ^ 2 + O η ^ 2 = κ / 2 * (f1 η ^ 2 + (1 - f η ^ 2) ^ 2) := by
  have ha : ∀ᶠ s in nhds η, HasDerivAt (fun s => -(1 + f s)) (-(f1 s)) s := hf.mono fun s k => (k.const_add 1).neg
  have ha1 : HasDerivAt (fun s => -(f1 s)) ((fun s => -(f2 s)) η) η := hf1.neg
  have hU : ∀ᶠ s in nhds η, HasDerivAt (fun s => O s * O s) (O1 s * O s + O s * O1 s) s := hO.mono fun s k => k.mul k
  have hU1 : HasDerivAt (fun s => O1 s * O s + O s * O1 s)
      ((fun s => O2 s * O s + O1 s * O1 s + (O1 s * O1 s + O s * O2 s)) η) η :=
    (hO1.mul hO.self_of_nhds).add (hO.self_of_nhds.mul hO1)
  have hη2 : O η * O η ≠ 0 := mul_ne_zero hη hη
  have T := fun p μ ν => (tmT_deriv (U2 := fun s => O2 s * O s + O1 s * O1 s + (O1 s * O1 s + O s * O2 s))
    (al2 := fun s => -(f2 s)) H hU hU1 hh hh1 hη2 ha ha1 hp hp1 p μ ν).1
  have E := fun p μ ν => (einT_deriv (U2 := fun s => O2 s * O s + O1 s * O1 s + (O1 s * O1 s + O s * O2 s))
    H hU hU1 hh hh1 hη2 p μ ν).1
  have m00 : ((mm 0 0 : ℤ) : ℂ) = -1 := by rw [show mm 0 0 = -1 from by decide]; norm_num
  have m11 : ((mm 1 1 : ℤ) : ℂ) = 1 := by rw [show mm 1 1 = 1 from by decide]; norm_num
  have ui : O η * (O η)⁻¹ = 1 := mul_inv_cancel₀ hη
  -- 00 成分と空間成分の式
  let S := f1 η ^ 2 + (1 - f η ^ 2) ^ 2
  have a0 : bgc (O η * O η) (O η * O η)⁻¹ (O1 η * O η + O η * O1 η) (O2 η * O η + O1 η * O1 η + (O1 η * O1 η + O η * O2 η)) (1 / 2) 0
      - κ * tb (O η * O η)⁻¹ (-(f1 η)) ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1) 0
      = -3 * ((O η)⁻¹ * (O η)⁻¹) * (O1 η ^ 2 + O η ^ 2 - κ / 2 * S) := by
    show -(3 + 3 * (O1 η * O η + O η * O1 η) * (O1 η * O η + O η * O1 η) * (O η * O η)⁻¹ * (O η * O η)⁻¹ * (1 / 2) * (1 / 2))
      - κ * (-(3 * (1 / 2) * (O η * O η)⁻¹) * (-(f1 η) * -(f1 η) + ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1)
        * ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1))) = _
    rw [mul_inv]
    linear_combination (-3 * O1 η ^ 2 * (O η)⁻¹ ^ 2 * (O η * (O η)⁻¹ + 1) - 0 + 3 * (O η * (O η)⁻¹ + 1)) * ui
  have as : ∀ a : Fin 3,
      bgc (O η * O η) (O η * O η)⁻¹ (O1 η * O η + O η * O1 η) (O2 η * O η + O1 η * O1 η + (O1 η * O1 η + O η * O2 η)) (1 / 2) a.succ
      - κ * tb (O η * O η)⁻¹ (-(f1 η)) ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1) a.succ
      = ((O η)⁻¹ * (O η)⁻¹) * ((O1 η ^ 2 + O η ^ 2 - κ / 2 * S) - 2 * O η * (O2 η + O η)) := by
    intro a
    have k : (3 * (O1 η * O η + O η * O1 η) * (O1 η * O η + O η * O1 η) * (O η * O η)⁻¹ * (O η * O η)⁻¹ * (O η * O η)⁻¹ * (1 / 2) * (1 / 2)
        - (O2 η * O η + O1 η * O1 η + (O1 η * O1 η + O η * O2 η)) * (O η * O η)⁻¹ * (O η * O η)⁻¹ - (O η * O η)⁻¹) * (O η * O η)
        - κ * (1 / 2 * (O η * O η)⁻¹ * (-(f1 η) * -(f1 η) + ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1)
          * ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1)))
        = ((O η)⁻¹ * (O η)⁻¹) * ((O1 η ^ 2 + O η ^ 2 - κ / 2 * S) - 2 * O η * (O2 η + O η)) := by
      show _ = ((O η)⁻¹ * (O η)⁻¹) * ((O1 η ^ 2 + O η ^ 2 - κ / 2 * (f1 η ^ 2 + (1 - f η ^ 2) ^ 2)) - 2 * O η * (O2 η + O η))
      rw [mul_inv]
      linear_combination (3 * O1 η ^ 2 * (O η)⁻¹ ^ 2 * (O η * (O η)⁻¹ + 1) * (O η ^ 2 * (O η)⁻¹ ^ 2 + 1)
        - (2 * O2 η * O η + 2 * O1 η ^ 2) * (O η)⁻¹ ^ 2 * (O η * (O η)⁻¹ + 1)) * ui
    rcases fin3 a with rfl | rfl | rfl <;> exact k
  have i0 : (O η)⁻¹ * (O η)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hη) (inv_ne_zero hη)
  constructor
  · intro K
    have k0 := K 0 0 1
    have k1 := K 1 1 1
    rw [E, T, m00] at k0
    rw [E, T, m11] at k1
    have x : O1 η ^ 2 + O η ^ 2 - κ / 2 * S = 0 := by
      have y : -3 * ((O η)⁻¹ * (O η)⁻¹) * (O1 η ^ 2 + O η ^ 2 - κ / 2 * S) = 0 := by
        rw [← a0]
        linear_combination -k0
      exact (mul_eq_zero.mp y).resolve_left (mul_ne_zero (by norm_num) i0)
    have y : ((O η)⁻¹ * (O η)⁻¹) * ((O1 η ^ 2 + O η ^ 2 - κ / 2 * S) - 2 * O η * (O2 η + O η)) = 0 := by
      rw [← as 0]
      have k1' : (1 : ℂ) * bgc (O η * O η) (O η * O η)⁻¹ (O1 η * O η + O η * O1 η)
          (O2 η * O η + O1 η * O1 η + (O1 η * O1 η + O η * O2 η)) (1 / 2) (Fin.succ 0)
          = κ * (1 * tb (O η * O η)⁻¹ (-(f1 η)) ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1) (Fin.succ 0)) := k1
      linear_combination k1'
    have z := (mul_eq_zero.mp y).resolve_left i0
    rw [x, zero_sub, neg_eq_zero] at z
    have w := (mul_eq_zero.mp z).resolve_left (mul_ne_zero two_ne_zero hη)
    exact ⟨eq_neg_of_add_eq_zero_left w, sub_eq_zero.mp x⟩
  · rintro ⟨e1, e2⟩ μ ν p
    rw [E, T]
    have x : O1 η ^ 2 + O η ^ 2 - κ / 2 * S = 0 := sub_eq_zero.mpr e2
    have w : ∀ μ : Fin 4, bgc (O η * O η) (O η * O η)⁻¹ (O1 η * O η + O η * O1 η)
        (O2 η * O η + O1 η * O1 η + (O1 η * O1 η + O η * O2 η)) (1 / 2) μ
        - κ * tb (O η * O η)⁻¹ (-(f1 η)) ((1 + -(1 + f η)) * (1 + -(1 + f η)) - 1) μ = 0 := fun μ => by
      refine Fin.cases ?_ (fun a => ?_) μ
      · rw [a0, x, mul_zero]
      · rw [as a, x, e1]
        ring
    linear_combination (mm μ ν : ℂ) * w μ

/-- 種類：定理（帽子の例）。f = 0、Ω = ℓcos η、κ = 2ℓ² は、cos η ≠ 0 のすべての時刻で背景の方程式をみたす -/
theorem cap_background {l : ℝ} (hl : l ≠ 0) (H : IsTT q) {η : ℝ} (hc : Real.cos η ≠ 0)
    (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) (hh1 : HasDerivAt h1 (h2 η) η)
    (hp : ∀ᶠ s in nhds η, HasDerivAt φ (φ1 s) s) (hp1 : HasDerivAt φ1 (φ2 η) η) :
    BackgroundE (2 * (l : ℂ) ^ 2) (fun s => ((l * Real.cos s : ℝ) : ℂ) * ((l * Real.cos s : ℝ) : ℂ)) h (fun _ => 0) φ q η := by
  refine (background_iff (O := fun s => ((l * Real.cos s : ℝ) : ℂ)) (O1 := fun s => ((l * -Real.sin s : ℝ) : ℂ))
    (O2 := fun s => ((l * -Real.cos s : ℝ) : ℂ)) (f := fun _ => 0) (f1 := fun _ => 0) (f2 := fun _ => 0) H
    (Filter.Eventually.of_forall fun s => ((Real.hasDerivAt_cos s).const_mul l).ofReal_comp)
    (((Real.hasDerivAt_sin η).neg.const_mul l).ofReal_comp) (Complex.ofReal_ne_zero.mpr (mul_ne_zero hl hc)) hh hh1
    (Filter.Eventually.of_forall fun s => hasDerivAt_const s 0) (hasDerivAt_const η 0) hp hp1).mpr ⟨?_, ?_⟩
  · push_cast
    ring
  · have k : ((l * -Real.sin η) ^ 2 + (l * Real.cos η) ^ 2 : ℝ) = l ^ 2 := by
      linear_combination l ^ 2 * Real.sin_sq_add_cos_sq η
    have k' := congrArg (fun x : ℝ => (x : ℂ)) k
    push_cast at k' ⊢
    linear_combination k'

end main

/-! ### 左右の対称性 -/

/-- 種類：定理。(f, c, φ) → (−f, −c, −φ) で、重力波の側の式は不変、ゲージ場の側の式は符号だけ変わる -/
theorem parity_equations (c x y f f1 f2 h h1 h2 φ φ1 φ2 : ℂ) :
    eqφ (-c) (-f) (-f1) (-f2) h h1 (-φ) (-φ2) = -eqφ c f f1 f2 h h1 φ φ2 ∧
      eqh (-c) x y (-f) (-f1) h h1 h2 (-φ) (-φ1) = eqh c x y f f1 h h1 h2 φ φ1 := by
  unfold eqφ eqh
  constructor <;> ring

/-- 種類：定理。帽子 f = 0（f′ = f″ = 0）では φ″ + (c² + 1)φ = ch、h″ + xh′ + (c² − 1)h = y(2cφ − h) で、
    (h, φ) が c の解 ⇔ (h, −φ) が −c の解：左右のヘリシティに差は出ない -/
theorem cap_symmetric (c x y h h1 h2 φ φ1 φ2 : ℂ) :
    eqφ c 0 0 0 h h1 φ φ2 = φ2 + (c ^ 2 + 1) * φ - c * h ∧
      eqh c x y 0 0 h h1 h2 φ φ1 = h2 + x * h1 + (c ^ 2 - 1) * h - y * (2 * c * φ - h) ∧
      ((eqφ c 0 0 0 h h1 φ φ2 = 0 ∧ eqh c x y 0 0 h h1 h2 φ φ1 = 0) ↔
        (eqφ (-c) 0 0 0 h h1 (-φ) (-φ2) = 0 ∧ eqh (-c) x y 0 0 h h1 h2 (-φ) (-φ1) = 0)) := by
  obtain ⟨p1, p2⟩ := parity_equations c x y 0 0 0 h h1 h2 φ φ1 φ2
  rw [neg_zero] at p1 p2
  refine ⟨by unfold eqφ; ring, by unfold eqh; ring, ?_⟩
  rw [p1, p2, neg_eq_zero]

/-- 種類：定理。φ の係数は (c + f)² − (f² − 1) で、c = n と c = −n の差は 4nf。n ≠ 0 なら、差がない ⇔ f = 0 -/
theorem helicity_split (n f : ℂ) (hn : n ≠ 0) :
    (n ^ 2 + 2 * n * f + 1 = (n + f) ^ 2 - (f ^ 2 - 1)) ∧
      (n ^ 2 + 2 * n * f + 1) - ((-n) ^ 2 + 2 * (-n) * f + 1) = 4 * n * f ∧
      (n ^ 2 + 2 * n * f + 1 = (-n) ^ 2 + 2 * (-n) * f + 1 ↔ f = 0) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · intro e
    have k : (4 * n) * f = 0 := by linear_combination e
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero (by norm_num) hn)
  · rintro rfl
    ring

/-- 種類：定理。連立の全体が左右対称（任意の (h, φ) について、c の式と、φ → −φ とした −c の式が符号を除いて一致）⇔ f = f′ = f″ = 0 -/
theorem symmetric_iff (c x y f f1 f2 : ℂ) (hc : c ≠ 0) :
    (∀ h h1 h2 φ φ1 φ2 : ℂ, eqφ (-c) f f1 f2 h h1 (-φ) (-φ2) = -eqφ c f f1 f2 h h1 φ φ2 ∧
      eqh (-c) x y f f1 h h1 h2 (-φ) (-φ1) = eqh c x y f f1 h h1 h2 φ φ1) ↔ f = 0 ∧ f1 = 0 ∧ f2 = 0 := by
  constructor
  · intro K
    have k1 := (K 0 0 0 1 0 0).1
    have k2 := (K 0 1 0 0 0 0).1
    have k3 := (K 1 0 0 0 0 0).1
    unfold eqφ at k1 k2 k3
    have f0 : f = 0 := by
      have e : (4 * c) * f = 0 := by linear_combination k1
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) hc)
    rw [f0] at k2 k3
    exact ⟨f0, by linear_combination (1 / 2 : ℂ) * k2, by linear_combination (1 / 2 : ℂ) * k3⟩
  · rintro ⟨rfl, rfl, rfl⟩ h h1 h2 φ φ1 φ2
    unfold eqφ eqh
    constructor <;> ring

/-- 種類：定理。真空 f = ±1（f′ = f″ = 0、K = 0）では二つの式は分かれ、重力波の式は c の符号によらない：
    φ″ + (c + f)²φ = 0、h″ + xh′ + (c² − 1)h = 0。f ≠ 0 でも、重力波そのものには左右の差は出ない -/
theorem vacuum_decouples (c x y f h h1 h2 φ φ1 φ2 : ℂ) (hf : f ^ 2 = 1) :
    eqφ c f 0 0 h h1 φ φ2 = φ2 + (c + f) ^ 2 * φ ∧ eqh c x y f 0 h h1 h2 φ φ1 = h2 + x * h1 + (c ^ 2 - 1) * h := by
  unfold eqφ eqh
  constructor
  · linear_combination (-φ + (c + f) * h) * hf
  · linear_combination (y * (2 * (c + f) * φ + (f ^ 2 - 1) * h)) * hf

/-- 種類：定理（帽子での対称な形、結合の強さ）。帽子 f = 0、U = ℓ²a²、a = cos η、κ = 2ℓ²（x = 2a′/a、y = 4/a²）で、
    μ = ah/s、s² = 8 とおくと φ″ + (c² + 1)φ = bμ、μ″ + (c² + 4/a²)μ = bφ、b = sc/a = 2√2 c/cos η。g にも G にもよらない。
    μ2 は a″ = −a のときの (ah/s)″ -/
theorem cap_normal_form (c a a1 h h1 h2 φ φ1 φ2 s : ℂ) (ha : a ≠ 0) (hs : s ^ 2 = 8) :
    let μ := a * h / s
    let μ2 := (-a * h + 2 * a1 * h1 + a * h2) / s
    (eqφ c 0 0 0 h h1 φ φ2 = 0 ↔ φ2 + (c ^ 2 + 1) * φ = s * c / a * μ) ∧
      (eqh c (2 * a1 / a) (4 / a ^ 2) 0 0 h h1 h2 φ φ1 = 0 ↔ μ2 + (c ^ 2 + 4 / a ^ 2) * μ = s * c / a * φ) := by
  intro μ μ2
  have s0 : s ≠ 0 := fun h => by
    rw [h] at hs
    norm_num at hs
  have e1 : s * μ = a * h := mul_div_cancel₀ _ s0
  have e2 : s * μ2 = -a * h + 2 * a1 * h1 + a * h2 := mul_div_cancel₀ _ s0
  have ai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  constructor
  · have k : s * c / a * μ = c * h := by
      rw [div_eq_mul_inv]
      linear_combination c * a⁻¹ * e1 + c * h * ai
    rw [k]
    unfold eqφ
    constructor <;> intro z <;> linear_combination z
  · have k : a * eqh c (2 * a1 / a) (4 / a ^ 2) 0 0 h h1 h2 φ φ1
        = s * (μ2 + (c ^ 2 + 4 / a ^ 2) * μ - s * c / a * φ) := by
      have r : s * (μ2 + (c ^ 2 + 4 / a ^ 2) * μ - s * c / a * φ)
          = s * μ2 + (c ^ 2 + 4 / a ^ 2) * (s * μ) - s ^ 2 * c / a * φ := by ring
      rw [r, e1, e2, hs]
      unfold eqh
      field_simp
      ring
    constructor
    · intro z
      rw [z, mul_zero] at k
      exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left s0)
    · intro z
      rw [sub_eq_zero.mpr z, mul_zero] at k
      exact (mul_eq_zero.mp k).resolve_left ha

/-- 背景のゲージ場（定義、Im ℍ 値の 1 形式）：点 p での接ベクトル v に ((1 + f)/2) p̄ v を対応させる。
    [e_i/2, e_j/2] = ε_ijk e_k/2 なので A = A^i e_i/2、X_a = −p e_a について A^i(X_a) = −(1 + f)δ_ia（`background_frame`） -/
noncomputable def bgA (f : ℝ) (p v : ℍ[ℝ]) : ℍ[ℝ] := ((1 + f) / 2) • (star p * v)

theorem background_frame (f : ℝ) (p : S3) (a : Fin 3) : bgA f p (fld a p) = (-(1 + f)) • ((1 / 2 : ℝ) • e a) := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    norm_num
  unfold bgA
  rw [fld_apply, mul_neg, ← mul_assoc, h, one_mul, smul_neg, smul_smul, ← neg_smul]
  congr 1
  ring

/-- 種類：定理。反転 p → p̄ = p⁻¹ で引き戻し、ゲージ変換 g = p（A → g⁻¹Ag + g⁻¹dg）をすると、f の背景は −f の背景になる。
    v は S³ の接ベクトル（p̄p = 1 の微分 v̄p + p̄v = 0）で、反転の微分は v → v̄ -/
theorem parity_background (f : ℝ) (p : S3) (v : ℍ[ℝ]) (hv : star v * (p : ℍ[ℝ]) + star (p : ℍ[ℝ]) * v = 0) :
    star (p : ℍ[ℝ]) * bgA f (star (p : ℍ[ℝ])) (star v) * p + star (p : ℍ[ℝ]) * v = bgA (-f) p v := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    norm_num
  have hs : star v * (p : ℍ[ℝ]) = -(star (p : ℍ[ℝ]) * v) := eq_neg_of_add_eq_zero_left hv
  unfold bgA
  rw [star_star, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h, one_mul, hs, smul_neg]
  module

end CFT.Coupled
