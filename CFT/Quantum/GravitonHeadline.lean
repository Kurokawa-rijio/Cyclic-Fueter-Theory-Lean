/-
  鍵 K3（XV.9 の見出し）：帽子の幾何（a″ = −a）の上の重力波と、その Fock 空間。

  * `TTTensorSpectrum`・`TTTensorMultiplicity`・`TTTensorReal`：S³ の TT テンソルの固有値 −(n² − 3)（n ≥ 3）と縮退度 2(n² − 4)。
  * `TensorPerturbation`：非等方な応力の摂動がないときの線形化した Einstein 方程式。
  * `GravitonFock`：振動子の組の Fock 空間。
  ここでは三つを結ぶ（`xv9_headline`）。
  範囲：
  * 非等方な応力の摂動がないことは仮定。Yang–Mills 場のある帽子では自動的には成り立たない（YM の揺らぎとの混合は台帳 XV.10）。
  * 量子化は、L² で正規直交な実のモードの振幅に正準交換関係と正のエネルギーを置いたもの。Einstein–Hilbert の作用の 2 次の項から
    規格化と符号を出すことは含まない。Fock 空間の完備化、零点のエネルギーの繰り込みも含まない。
  * 場はモードごとに扱い、無限個のモードの和と、固有テンソルによる展開の完全性は扱わない。
  * Yang–Mills の系列は振動数の式 √((m + 2)² − 3)（計量を止めた球対称・磁気的（実の W）な摂動、`TolmanMagneticModes`）との
    数の比較だけ。
-/
import CFT.Quantum.TensorPerturbation
import CFT.Quantum.TTTensorReal
import CFT.Quantum.GravitonFock
import CFT.Quantum.UniformActionWdw

set_option maxHeartbeats 1000000

namespace CFT.Graviton

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.FrameEin CFT.TensorPert CFT.GravFock CFT.F1Multi Module

/-- 計量の族（定義）：g_t = a²(−dη² + (δ_ab + t h q_ab)θ^aθ^b) -/
noncomputable def capMetric (a : ℝ → ℝ) (h : ℝ → ℂ) (q : T3) (t : ℂ) (i j : Fin 4) : ℝ → S3 → ℂ :=
  metric (fun s => (a s : ℂ) * (a s : ℂ)) h q t i j

/-- 背景の Einstein 方程式 G(g_0) = T(ρ₀, P₀)（時刻 η、定義） -/
def Background (a : ℝ → ℝ) (h : ℝ → ℂ) (q : T3) (η : ℝ) (ρ₀ P₀ : ℂ) : Prop :=
  ∀ i j p, einT (capMetric a h q 0) i j η p = fluid ρ₀ P₀ 0 (fun i j => capMetric a h q 0 i j η p) i j

/-- 線形化した Einstein 方程式（時刻 η、定義）：全成分で d/dt|₀ (G(g_t) − T_t) = 0。
    T_t は密度 ρ₀ + tδρ、圧力 P₀ + tδP、運動量 tδw の流体の応力（非等方な応力なし） -/
def LinearizedEinstein (a : ℝ → ℝ) (h : ℝ → ℂ) (q : T3) (η : ℝ) (ρ₀ P₀ : ℂ) (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ) : Prop :=
  ∀ i j p, HasDerivAt (fun t => einT (capMetric a h q t) i j η p
    - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun b => t * δw b p) (fun i j => capMetric a h q t i j η p) i j) 0 0

section cap

variable {a a1 : ℝ → ℝ} {h h1 : ℝ → ℂ} {q : T3}

/-- a² の微分（計算用） -/
theorem cap_data (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s) (η : ℝ) :
    (∀ᶠ s in nhds η, HasDerivAt (fun s => (a s : ℂ) * (a s : ℂ)) ((a1 s : ℂ) * (a s : ℂ) + (a s : ℂ) * (a1 s : ℂ)) s) ∧
      HasDerivAt (fun s => (a1 s : ℂ) * (a s : ℂ) + (a s : ℂ) * (a1 s : ℂ))
        ((((-a η : ℝ) : ℂ) * (a η : ℂ) + (a1 η : ℂ) * (a1 η : ℂ)) + ((a1 η : ℂ) * (a1 η : ℂ) + (a η : ℂ) * ((-a η : ℝ) : ℂ))) η := by
  have ca : ∀ s, HasDerivAt (fun s => (a s : ℂ)) (a1 s : ℂ) s := fun s => (ha s).ofReal_comp
  have cb : ∀ s, HasDerivAt (fun s => (a1 s : ℂ)) ((-a s : ℝ) : ℂ) s := fun s => (ha1 s).ofReal_comp
  exact ⟨Filter.Eventually.of_forall fun s => (ca s).mul (ca s), ((cb η).mul (ca η)).add ((ca η).mul (cb η))⟩

/-- 種類：定理。帽子の背景は、a(η) ≠ 0 の時刻で、ある ρ₀, P₀ の流体の方程式をみたす -/
theorem background_exists (H : IsTT q) (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    {η : ℝ} (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) {h2 : ℂ} (hh1 : HasDerivAt h1 h2 η) (hη : a η ≠ 0) :
    ∃ ρ₀ P₀ : ℂ, Background a h q η ρ₀ P₀ := by
  obtain ⟨d1, d2⟩ := cap_data ha ha1 η
  exact background_fluid (U2 := fun _ => _) (h2 := fun _ => _) H d1 d2 hh hh1
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr hη))

/-- 種類：定理（重）。帽子の幾何の上で、∇²q = −(n² − 3)q をみたす TT テンソル q ≠ 0 の摂動 h について、
    線形化した Einstein 方程式 ⇔ δρ = δP = 0、δw = 0 かつ h″ + 2(a′/a)h′ + (n² − 1)h = 0 -/
theorem tensor_equation (H : IsTT q) (hne : ∃ a b p, q a b p ≠ 0) {n : ℕ}
    (hl : ∀ a b p, lapT q a b p = -((n : ℂ) ^ 2 - 3) * q a b p)
    (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    {η : ℝ} (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) {h2 : ℂ} (hh1 : HasDerivAt h1 h2 η) (hη : a η ≠ 0)
    {ρ₀ P₀ : ℂ} (hbg : Background a h q η ρ₀ P₀) (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ) :
    LinearizedEinstein a h q η ρ₀ P₀ δρ δP δw
      ↔ ((∀ p, δρ p = 0) ∧ (∀ p, δP p = 0) ∧ ∀ b p, δw b p = 0) ∧
        h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η = 0 := by
  obtain ⟨d1, d2⟩ := cap_data ha ha1 η
  have hc : (a η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have k := linear_einstein (U2 := fun _ => _) (h2 := fun _ => h2) H hne hl d1 d2 hh hh1 (mul_ne_zero hc hc) hbg δρ δP δw
  refine k.trans (and_congr_right fun _ => ?_)
  have e : ((a1 η : ℂ) * (a η : ℂ) + (a η : ℂ) * (a1 η : ℂ)) / ((a η : ℂ) * (a η : ℂ)) = 2 * ((a1 η : ℂ) / (a η : ℂ)) := by
    rw [mul_comm (a1 η : ℂ) (a η : ℂ), ← mul_add, mul_div_mul_left _ _ hc]
    ring
  have m : h2 + ((a1 η : ℂ) * (a η : ℂ) + (a η : ℂ) * (a1 η : ℂ)) / ((a η : ℂ) * (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 3 + 2) * h η
      = h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η := by
    rw [e]
    ring
  exact ⟨fun z => m.symm.trans z, fun z => m.trans z⟩

/-- 種類：定理。μ = a h、a″ = −a のとき、μ の 1 階・2 階の微分と、
    h″ + 2(a′/a)h′ + (n² − 1)h = 0 ⇔ μ″ = −n²μ -/
theorem mu_equation (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    {η : ℝ} (hh : ∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) {h2 : ℂ} (hh1 : HasDerivAt h1 h2 η) (hη : a η ≠ 0) (n : ℕ) :
    ∃ μ1 : ℝ → ℂ, ∃ μ2 : ℂ, (∀ᶠ s in nhds η, HasDerivAt (fun s => (a s : ℂ) * h s) (μ1 s) s) ∧ HasDerivAt μ1 μ2 η ∧
      (h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η = 0 ↔ μ2 = -(n : ℂ) ^ 2 * ((a η : ℂ) * h η)) := by
  have ca : ∀ s, HasDerivAt (fun s => (a s : ℂ)) (a1 s : ℂ) s := fun s => (ha s).ofReal_comp
  have cb : ∀ s, HasDerivAt (fun s => (a1 s : ℂ)) ((-a s : ℝ) : ℂ) s := fun s => (ha1 s).ofReal_comp
  have hc : (a η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  refine ⟨fun s => (a1 s : ℂ) * h s + (a s : ℂ) * h1 s, _, hh.mono fun s k => (ca s).mul k,
    ((cb η).mul hh.self_of_nhds).add ((ca η).mul hh1), ?_⟩
  have m : (a η : ℂ) * (h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η)
      = ((-a η : ℝ) : ℂ) * h η + (a1 η : ℂ) * h1 η + ((a1 η : ℂ) * h1 η + (a η : ℂ) * h2) + (n : ℂ) ^ 2 * ((a η : ℂ) * h η) := by
    have d : (a η : ℂ) * ((a1 η : ℂ) / (a η : ℂ)) = (a1 η : ℂ) := mul_div_cancel₀ _ hc
    rw [Complex.ofReal_neg]
    linear_combination 2 * h1 η * d
  constructor
  · intro z
    rw [z, mul_zero] at m
    linear_combination -m
  · intro z
    refine (mul_eq_zero.mp (m.trans ?_)).resolve_left hc
    linear_combination z

/-- h = μ/a の微分のデータ（計算用） -/
theorem quotient_data {μ μ1 : ℝ → ℂ} (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    (hμ : ∀ s, HasDerivAt μ (μ1 s) s) {η : ℝ} {μ2 : ℂ} (hμ1 : HasDerivAt μ1 μ2 η) (hη : a η ≠ 0) :
    ∃ h1 : ℝ → ℂ, ∃ h2 : ℂ, (∀ᶠ s in nhds η, HasDerivAt (fun s => μ s / (a s : ℂ)) (h1 s) s) ∧ HasDerivAt h1 h2 η := by
  have ca : ∀ s, HasDerivAt (fun s => (a s : ℂ)) (a1 s : ℂ) s := fun s => (ha s).ofReal_comp
  have cb : ∀ s, HasDerivAt (fun s => (a1 s : ℂ)) ((-a s : ℝ) : ℂ) s := fun s => (ha1 s).ofReal_comp
  have ne : ∀ᶠ s in nhds η, a s ≠ 0 := (ha η).continuousAt.eventually_ne hη
  have hne : (a η : ℂ) * (a η : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr hη)
  refine ⟨fun s => (μ1 s * (a s : ℂ) - μ s * (a1 s : ℂ)) / ((a s : ℂ) * (a s : ℂ)), _, ne.mono fun s hs => ?_,
    ((hμ1.mul (ca η)).sub ((hμ η).mul (cb η))).div ((ca η).mul (ca η)) hne⟩
  have k := (hμ s).div (ca s) (Complex.ofReal_ne_zero.mpr hs)
  rwa [pow_two] at k

/-- 種類：定理（重）。μ″ = −n²μ をみたす μ から作った h = μ/a は、a(η) ≠ 0 の時刻で線形化した Einstein 方程式をみたす -/
theorem graviton_solution {μ μ1 : ℝ → ℂ} (H : IsTT q) (hne : ∃ a b p, q a b p ≠ 0) {n : ℕ}
    (hl : ∀ a b p, lapT q a b p = -((n : ℂ) ^ 2 - 3) * q a b p)
    (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s) (hμ : ∀ s, HasDerivAt μ (μ1 s) s)
    (hμ1 : ∀ s, HasDerivAt μ1 (-(n : ℂ) ^ 2 * μ s) s) {η : ℝ} (hη : a η ≠ 0) :
    (∃ ρ₀ P₀ : ℂ, Background a (fun s => μ s / (a s : ℂ)) q η ρ₀ P₀) ∧
      ∀ ρ₀ P₀ : ℂ, Background a (fun s => μ s / (a s : ℂ)) q η ρ₀ P₀ →
        LinearizedEinstein a (fun s => μ s / (a s : ℂ)) q η ρ₀ P₀ 0 0 0 := by
  obtain ⟨h1, h2, k1, k2⟩ := quotient_data ha ha1 hμ (hμ1 η) hη
  refine ⟨background_exists H ha ha1 k1 k2 hη, fun ρ₀ P₀ hbg => ?_⟩
  refine (tensor_equation H hne hl ha ha1 k1 k2 hη hbg 0 0 0).mpr ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  obtain ⟨m1, m2, l1, l2, l3⟩ := mu_equation ha ha1 k1 k2 hη n
  refine l3.mpr ?_
  have ne : ∀ᶠ s in nhds η, a s ≠ 0 := (ha η).continuousAt.eventually_ne hη
  -- a·(μ/a) = μ が η の近くで成り立つので、微分も一致する
  have e0 : ∀ s, a s ≠ 0 → (a s : ℂ) * (μ s / (a s : ℂ)) = μ s := fun s hs => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs)
  have e1 : m1 =ᶠ[nhds η] μ1 := by
    filter_upwards [l1, ne.eventually_nhds] with s hs hn
    exact hs.unique ((hμ s).congr_of_eventuallyEq (hn.mono fun t ht => e0 t ht))
  have e2 : m2 = -(n : ℂ) ^ 2 * μ η := l2.unique ((hμ1 η).congr_of_eventuallyEq e1)
  rw [e2, e0 η hη]

end cap

/-! ### 重力波のモード -/

/-- 重力波のモードの集合（定義）：殻 n = k + 3（k = 0, 1, …）と、その中の番号 1, …, 2(n² − 4) -/
abbrev GMode : Type := Σ k : ℕ, Fin (2 * ((k + 3) ^ 2 - 4))

/-- モードの振動数 n = k + 3（定義） -/
def gω (i : GMode) : ℝ := ((i.1 + 3 : ℕ) : ℝ)

theorem gω_pos (i : GMode) : 0 < gω i := Nat.cast_pos.mpr (Nat.succ_pos _)

/-- モード i の実数値の TT テンソル（定義）：∇² の固有空間の正規直交な基底の元 -/
noncomputable def gq (i : GMode) : Fin 3 → Fin 3 → S3 → ℝ := (modeBasis (n := i.1 + 3) (Nat.le_add_left 3 i.1) i.2).1

theorem gq_mem (i : GMode) : ofR (gq i) ∈ eigL ((((i.1 + 3 : ℕ) : ℝ) ^ 2 - 3 : ℝ) : ℂ) :=
  (modeBasis (n := i.1 + 3) (Nat.le_add_left 3 i.1) i.2).2

theorem gq_eig (i : GMode) (a b : Fin 3) (p : S3) :
    lapT (ofR (gq i)) a b p = -(((i.1 + 3 : ℕ) : ℂ) ^ 2 - 3) * ofR (gq i) a b p := by
  rw [(gq_mem i).2 a b p]
  congr 2
  push_cast
  ring

theorem gq_ne (i : GMode) : ∃ a b p, ofR (gq i) a b p ≠ 0 := by
  by_contra h
  push_neg at h
  refine (modeBasis (n := i.1 + 3) (Nat.le_add_left 3 i.1)).ne_zero i.2 (Subtype.ext ?_)
  funext a b p
  exact Complex.ofReal_eq_zero.mp (h a b p)

/-- 種類：定理。モードの正規直交性（すべての殻について） -/
theorem gq_orth (i j : GMode) : pr (ofR (gq i)) (ofR (gq j)) = if i = j then 1 else 0 := by
  obtain ⟨k, x⟩ := i
  obtain ⟨l, y⟩ := j
  by_cases hkl : k = l
  · subst hkl
    have e : pr (ofR (gq ⟨k, x⟩)) (ofR (gq ⟨k, y⟩)) = if x = y then 1 else 0 :=
      modeBasis_orth (n := k + 3) (Nat.le_add_left 3 k) x y
    rw [e]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hxy, if_neg]
      intro h
      exact hxy (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · rw [if_neg fun h => hkl (congrArg Sigma.fst h)]
    refine pr_eig_ne (fun h => hkl ?_) (gq_mem ⟨k, x⟩) (gq_mem ⟨l, y⟩)
    have h2 : ((k + 3 : ℕ) : ℝ) ^ 2 = ((l + 3 : ℕ) : ℝ) ^ 2 := by linarith
    have h3 : (k + 3) ^ 2 = (l + 3) ^ 2 := by exact_mod_cast h2
    have h4 := Nat.pow_left_injective (le_refl 2) h3
    omega

/-- 種類：定理（重）。量子化した重力波は線形化した Einstein 方程式をみたす：どのモード i、状態 p、占有数 s についても、
    行列要素 μ(η) = (μ̂_i(η) p)_s を入れた計量 g_t = a²(−dη² + (δ + t(μ/a)q_i)θθ) について成り立つ -/
theorem quantum_graviton (i : GMode) (p : Fock GMode) (s : GMode →₀ ℕ) {a a1 : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (a1 s) s)
    (ha1 : ∀ s, HasDerivAt a1 (-a s) s) {η : ℝ} (hη : a η ≠ 0) :
    (∃ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀) ∧
      ∀ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀ →
        LinearizedEinstein a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀ 0 0 0 :=
  graviton_solution (gq_mem i).1 (gq_ne i) (gq_eig i) ha ha1 (fun η => mu_deriv (ω := gω) i p s η)
    (fun η => pi_deriv (ω := gω) i p s η) hη

/-- 種類：定理。計量を止めた実の W の YM の系列の振動数 √((m + 2)² − 3)（m = 0, 1, …）は、重力波の振動数 n ≥ 3 のどれとも一致しない。
    （m = 0 だけは整数 1 で、Ω の振動数と同じ） -/
theorem frequencies (m : ℕ) {n : ℕ} (hn : 3 ≤ n) : Real.sqrt (((m : ℝ) + 2) ^ 2 - 3) ≠ n := by
  intro e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k : ((m : ℝ) + 2) ^ 2 - 3 = (n : ℝ) ^ 2 := by
    rw [← e, Real.sq_sqrt (by nlinarith)]
  have k' : (m + 2) ^ 2 = n ^ 2 + 3 := by
    have : ((m : ℝ) + 2) ^ 2 = (n : ℝ) ^ 2 + 3 := by linarith
    exact_mod_cast this
  have l : n < m + 2 := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_left hc 2
    omega
  have := Nat.pow_le_pow_left (Nat.succ_le_of_lt l) 2
  have e2 : (n.succ) ^ 2 = n ^ 2 + 2 * n + 1 := by rw [Nat.succ_eq_add_one]; ring
  omega

/-- 種類：定理（重、XV.9 の見出し）。
    (1) S³ の上のなめらかな TT テンソルの ∇² の固有値の全体は −(n² − 3)、n = 3, 4, …。
    (2) 実数値の固有テンソルの空間の次元は 2(n² − 4)（C = ±n がそれぞれ n² − 4 = (n − 2)(n + 2)）。
    (3) 帽子の幾何 a″ = −a の上で、流体の応力（非等方な応力の摂動なし）の線形化した Einstein 方程式は、
        δρ = δP = 0、δw = 0 かつ h″ + 2(a′/a)h′ + (n² − 1)h = 0 と同値。μ = a h ではこの式は μ″ = −n²μ。
        背景の方程式をみたす ρ₀, P₀ はいつもある。
    (4) L² で正規直交な実のモード i = (n, 1 ≤ j ≤ 2(n² − 4)) ごとの μ̂_i、π̂_i は Fock 空間の上のエルミートな演算子で、
        同時刻の交換関係 [μ̂_i, π̂_j] = iδ_ij、[μ̂_i, μ̂_j] = [π̂_i, π̂_j] = 0 をみたす。時間発展は μ̂_i′ = π̂_i = i[H, μ̂_i]、
        π̂_i′ = −n²μ̂_i = i[H, π̂_i]、1 モードのエネルギーは ½(π̂_i² + n²μ̂_i²) = n(a_i†a_i + ½)。h = μ̂_i/a の行列要素は
        線形化した Einstein 方程式の解になる。
    (5) 内積は正定値、真空は（定数倍を除いて）一つ、H = Σ_i n_i a_i†a_i、モード i の 1 粒子のエネルギー（共形時間の振動数）は整数 n。
    (6) ほかの系列：一様等方な部分 (Ω, f) では、作用は 4 次元の作用を S³ の上で積分して 3π²/g²·[(x² − x′²) + …] + 全微分、Ω = ℓx
        （Ω の運動項の符号は負）。4 次元の Einstein–Yang–Mills の方程式から Ω″ = −Ω（振動数 1）。計量を止めた球対称・磁気的
        （実の W）な YM の摂動の振動数 √((m + 2)² − 3)、m = 0, 1, … は、どれも n ≥ 3 と一致しない（数の比較。式の導出は
        `TolmanMagneticModes`。f の不安定なモードはこの系列に入らない） -/
theorem xv9_headline :
    (∀ κ : ℂ, (∃ q, IsTT q ∧ (∃ a b p, q a b p ≠ 0) ∧ ∀ a b p, lapT q a b p = -κ * q a b p)
      ↔ ∃ n : ℕ, 3 ≤ n ∧ κ = (n : ℂ) ^ 2 - 3) ∧
    (∀ n : ℕ, 3 ≤ n → finrank ℝ (eigR ((n : ℝ) ^ 2 - 3)) = 2 * (n ^ 2 - 4) ∧
      finrank ℂ (eigC (n : ℂ)) = n ^ 2 - 4 ∧ finrank ℂ (eigC (-(n : ℂ))) = n ^ 2 - 4 ∧ n ^ 2 - 4 = (n - 2) * (n + 2)) ∧
    (∀ (n : ℕ) (q : T3), IsTT q → (∃ a b p, q a b p ≠ 0) → (∀ a b p, lapT q a b p = -((n : ℂ) ^ 2 - 3) * q a b p) →
      ∀ (a a1 : ℝ → ℝ) (h h1 : ℝ → ℂ), (∀ s, HasDerivAt a (a1 s) s) → (∀ s, HasDerivAt a1 (-a s) s) →
      ∀ (η : ℝ) (h2 : ℂ), (∀ᶠ s in nhds η, HasDerivAt h (h1 s) s) → HasDerivAt h1 h2 η → a η ≠ 0 →
      (∃ ρ₀ P₀ : ℂ, Background a h q η ρ₀ P₀) ∧
      (∀ ρ₀ P₀ : ℂ, Background a h q η ρ₀ P₀ → ∀ (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ),
        (LinearizedEinstein a h q η ρ₀ P₀ δρ δP δw
          ↔ ((∀ p, δρ p = 0) ∧ (∀ p, δP p = 0) ∧ ∀ b p, δw b p = 0) ∧
            h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η = 0)) ∧
      ∃ μ1 : ℝ → ℂ, ∃ μ2 : ℂ, (∀ᶠ s in nhds η, HasDerivAt (fun s => (a s : ℂ) * h s) (μ1 s) s) ∧ HasDerivAt μ1 μ2 η ∧
        (h2 + 2 * ((a1 η : ℂ) / (a η : ℂ)) * h1 η + ((n : ℂ) ^ 2 - 1) * h η = 0 ↔ μ2 = -(n : ℂ) ^ 2 * ((a η : ℂ) * h η))) ∧
    ((∀ i j : GMode, pr (ofR (gq i)) (ofR (gq j)) = if i = j then 1 else 0) ∧
      (∀ (i : GMode) (η : ℝ) (p q : Fock GMode), bf (muOp gω i η p) q = bf p (muOp gω i η q) ∧
        bf (piOp gω i η p) q = bf p (piOp gω i η q)) ∧
      (∀ (i j : GMode) (η : ℝ) (p : Fock GMode),
        muOp gω i η (piOp gω j η p) - piOp gω j η (muOp gω i η p) = (if i = j then Complex.I else 0) • p ∧
        muOp gω i η (muOp gω j η p) - muOp gω j η (muOp gω i η p) = 0 ∧
        piOp gω i η (piOp gω j η p) - piOp gω j η (piOp gω i η p) = 0) ∧
      (∀ (i : GMode) (η : ℝ) (p : Fock GMode),
        Complex.I • (ham gω (muOp gω i η p) - muOp gω i η (ham gω p)) = piOp gω i η p ∧
        Complex.I • (ham gω (piOp gω i η p) - piOp gω i η (ham gω p)) = (-(gω i : ℂ) ^ 2) • muOp gω i η p ∧
        (∀ s, HasDerivAt (fun η => MvPolynomial.coeff s (muOp gω i η p)) (MvPolynomial.coeff s (piOp gω i η p)) η ∧
          HasDerivAt (fun η => MvPolynomial.coeff s (piOp gω i η p)) (-(gω i : ℂ) ^ 2 * MvPolynomial.coeff s (muOp gω i η p)) η) ∧
        (1 / 2 : ℂ) • (piOp gω i η (piOp gω i η p) + ((gω i : ℂ) ^ 2) • muOp gω i η (muOp gω i η p))
          = (gω i : ℂ) • (numOp i p + (1 / 2 : ℂ) • p)) ∧
      ∀ (i : GMode) (p : Fock GMode) (s : GMode →₀ ℕ) (a a1 : ℝ → ℝ), (∀ s, HasDerivAt a (a1 s) s) →
        (∀ s, HasDerivAt a1 (-a s) s) → ∀ η : ℝ, a η ≠ 0 →
        (∃ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀) ∧
        ∀ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀ →
          LinearizedEinstein a (fun η => MvPolynomial.coeff s (muOp gω i η p) / (a η : ℂ)) (ofR (gq i)) η ρ₀ P₀ 0 0 0) ∧
    ((∀ p : Fock GMode, ∃ r : ℝ, bf p p = (r : ℂ) ∧ 0 ≤ r ∧ (r = 0 → p = 0)) ∧
      (∀ p : Fock GMode, (∀ i, ann i p = 0) ↔ ∃ c : ℂ, p = MvPolynomial.C c) ∧
      (∀ (s : GMode →₀ ℕ) (T : Finset GMode), s.support ⊆ T →
        ham gω (MvPolynomial.monomial s 1) = ∑ i ∈ T, (gω i : ℂ) • numOp i (MvPolynomial.monomial s (1 : ℂ))) ∧
      ∀ i : GMode, gω i = ((i.1 + 3 : ℕ) : ℝ) ∧ ham gω (cre i 1) = (gω i : ℂ) • cre i 1) ∧
    ((∀ (G g l : ℝ), G ≠ 0 → g ≠ 0 → 0 < l → l ^ 2 = 4 * Real.pi * G / g ^ 2 → ∀ (x f : ℝ → ℝ), ContDiff ℝ 2 x → ContDiff ℝ 2 f →
        ∀ η : ℝ, 0 < x η → ∃ d : ℝ, HasDerivAt (fun η => 3 * Real.pi ^ 2 / g ^ 2 * (x η * deriv x η)) d η ∧
          CFT.UniformEYM.lagS3 G g (fun η => l * x η) f η
            = 3 * Real.pi ^ 2 / g ^ 2 * ((x η ^ 2 - deriv x η ^ 2) + (deriv f η ^ 2 - (1 - f η ^ 2) ^ 2)) + d) ∧
      (∀ (l : ℝ) (Om f : ℝ → ℝ), ContDiff ℝ 2 Om → ContDiff ℝ 2 f → ∀ η : ℝ, Om η ≠ 0 →
        (CFT.UniformEYM.UniformEYM l Om f η ↔
          (deriv (deriv f) η = 2 * f η * (1 - f η ^ 2) ∧ deriv (deriv Om) η = -Om η ∧
            deriv Om η ^ 2 + Om η ^ 2 = l ^ 2 * (deriv f η ^ 2 + (1 - f η ^ 2) ^ 2)))) ∧
      ∀ m n : ℕ, 3 ≤ n → Real.sqrt (((m : ℝ) + 2) ^ 2 - 3) ≠ n) := by
  refine ⟨lapT_spectrum, fun n hn => ?_, ?_, ⟨gq_orth, fun i η p q => ⟨mu_herm i η p q, pi_herm i η p q⟩, fun i j η p => ?_,
    fun i η p => ⟨heisenberg i η p, heisenberg_pi i η p, fun s => ⟨mu_deriv i p s η, pi_deriv i p s η⟩, mode_energy (gω_pos i) η p⟩,
    fun i p s a a1 ha ha1 η hη => quantum_graviton i p s ha ha1 hη⟩,
    ⟨bf_pos, vacuum_iff, fun s T hT => ham_number s hT, fun i => ⟨rfl, ham_one i⟩⟩,
    fun G g l hG hg hl hs x f hx hf η h0 => CFT.UniformEYM.uniform_action hG hg hl hs hx hf h0,
    fun l Om f hOm hf η hO => CFT.UniformEYM.uniform_eym_iff l hOm hf hO, fun m n hn => frequencies m hn⟩
  · obtain ⟨d1, d2, d3⟩ := finrank_eigC hn
    exact ⟨(finrank_eigR hn).2, d1, d2, d3⟩
  · intro n q H hne hl a a1 h h1 ha ha1 η h2 hh hh1 hη
    exact ⟨background_exists H ha ha1 hh hh1 hη, fun ρ₀ P₀ hbg δρ δP δw =>
      tensor_equation H hne hl ha ha1 hh hh1 hη hbg δρ δP δw, mu_equation ha ha1 hh hh1 hη n⟩
  · refine ⟨?_, mu_comm i j η p, pi_comm i j η p⟩
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      exact ccr_same (gω_pos i) η p
    · rw [if_neg h, zero_smul]
      exact ccr_diff h η p

end CFT.Graviton
