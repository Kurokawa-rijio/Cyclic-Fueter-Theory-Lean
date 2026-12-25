/-
  鍵 K3（XV.9 の見出し）：帽子の幾何（a″ = −a）の上の重力波と、その Fock 空間。

  * `TTTensorSpectrum`・`TTTensorMultiplicity`・`TTTensorReal`：S³ の TT テンソルの固有値 −(n² − 3)（n ≥ 3）と縮退度 2(n² − 4)。
  * `TensorPerturbation`：非等方な応力の摂動がないときの線形化した Einstein 方程式。
  * `GravitonFock`：振動子の組の Fock 空間。
  ここでは三つを結ぶ（`xv9_headline`）。
  範囲：非等方な応力の摂動がないことは仮定（YM の揺らぎとの混合は台帳 XV.10）。量子化は、見つけた独立な振動子の組に
    正準交換関係を置いたもの（作用の 2 次の項からの規格化、完備化、零点のエネルギーの繰り込みは含まない）。場はモードごとに扱い、
    無限個のモードの和は扱わない。
-/
import CFT.Quantum.TensorPerturbation
import CFT.Quantum.TTTensorReal
import CFT.Quantum.GravitonFock

set_option maxHeartbeats 1000000

namespace CFT.Graviton

open Quaternion CFT.S3Dirac CFT.S3Op CFT.TTS3 CFT.FrameEin CFT.TensorPert CFT.GravFock CFT.F1Multi Module

/-- 計量の族（定義）：g_t = a²(−dη² + (δ_ab + t(μ/a)q_ab)θ^aθ^b) -/
noncomputable def capMetric (a : ℝ → ℝ) (μ : ℝ → ℂ) (q : T3) (t : ℂ) (i j : Fin 4) : ℝ → S3 → ℂ :=
  metric (fun s => (a s : ℂ) * (a s : ℂ)) (fun s => μ s / (a s : ℂ)) q t i j

/-- 背景の Einstein 方程式 G(g_0) = T(ρ₀, P₀)（時刻 η、定義） -/
def Background (a : ℝ → ℝ) (μ : ℝ → ℂ) (q : T3) (η : ℝ) (ρ₀ P₀ : ℂ) : Prop :=
  ∀ i j p, einT (capMetric a μ q 0) i j η p = fluid ρ₀ P₀ 0 (fun i j => capMetric a μ q 0 i j η p) i j

/-- 線形化した Einstein 方程式（時刻 η、定義）：全成分で d/dt|₀ (G(g_t) − T_t) = 0。
    T_t は密度 ρ₀ + tδρ、圧力 P₀ + tδP、運動量 tδw の流体の応力（非等方な応力なし） -/
def LinearizedEinstein (a : ℝ → ℝ) (μ : ℝ → ℂ) (q : T3) (η : ℝ) (ρ₀ P₀ : ℂ) (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ) : Prop :=
  ∀ i j p, HasDerivAt (fun t => einT (capMetric a μ q t) i j η p
    - fluid (ρ₀ + t * δρ p) (P₀ + t * δP p) (fun b => t * δw b p) (fun i j => capMetric a μ q t i j η p) i j) 0 0

/-- 代数：h = μ/a、a″ = −a のとき h″ + 2(a′/a)h′ + (n² − 1)h = (μ″ + n²μ)/a -/
theorem mode_algebra {a a1 μ μ1 μ2 n : ℂ} (ha : a ≠ 0) :
    ((μ2 * a + μ1 * a1 - (μ1 * a1 + μ * -a)) * (a * a) - (μ1 * a - μ * a1) * (a1 * a + a * a1)) / (a * a) ^ 2
        + (a1 * a + a * a1) / (a * a) * ((μ1 * a - μ * a1) / (a * a)) + (n ^ 2 - 3 + 2) * (μ / a)
      = (μ2 + n ^ 2 * μ) / a := by
  have h1 : (a * a) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha ha)
  have h2 : a * a * (a * a) ≠ 0 := mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero ha ha)
  rw [div_mul_div_comm, ← mul_div_assoc, div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) ha,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) ha) ha]
  ring

section cap

variable {a a1 : ℝ → ℝ} {μ μ1 : ℝ → ℂ} {q : T3}

/-- 微分のデータ（計算用） -/
theorem cap_data (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    (hμ : ∀ s, HasDerivAt μ (μ1 s) s) {η : ℝ} {μ2 : ℂ} (hμ1 : HasDerivAt μ1 μ2 η) (hη : a η ≠ 0) :
    (∀ᶠ s in nhds η, HasDerivAt (fun s => (a s : ℂ) * (a s : ℂ)) ((a1 s : ℂ) * (a s : ℂ) + (a s : ℂ) * (a1 s : ℂ)) s) ∧
      HasDerivAt (fun s => (a1 s : ℂ) * (a s : ℂ) + (a s : ℂ) * (a1 s : ℂ))
        ((((-a η : ℝ) : ℂ) * (a η : ℂ) + (a1 η : ℂ) * (a1 η : ℂ)) + ((a1 η : ℂ) * (a1 η : ℂ) + (a η : ℂ) * ((-a η : ℝ) : ℂ))) η ∧
      (∀ᶠ s in nhds η, HasDerivAt (fun s => μ s / (a s : ℂ))
        ((μ1 s * (a s : ℂ) - μ s * (a1 s : ℂ)) / ((a s : ℂ) * (a s : ℂ))) s) ∧
      HasDerivAt (fun s => (μ1 s * (a s : ℂ) - μ s * (a1 s : ℂ)) / ((a s : ℂ) * (a s : ℂ)))
        (((μ2 * (a η : ℂ) + μ1 η * (a1 η : ℂ) - (μ1 η * (a1 η : ℂ) + μ η * -(a η : ℂ))) * ((a η : ℂ) * (a η : ℂ))
          - (μ1 η * (a η : ℂ) - μ η * (a1 η : ℂ)) * ((a1 η : ℂ) * (a η : ℂ) + (a η : ℂ) * (a1 η : ℂ)))
            / ((a η : ℂ) * (a η : ℂ)) ^ 2) η := by
  have ca : ∀ s, HasDerivAt (fun s => (a s : ℂ)) (a1 s : ℂ) s := fun s => (ha s).ofReal_comp
  have cb : ∀ s, HasDerivAt (fun s => (a1 s : ℂ)) ((-a s : ℝ) : ℂ) s := fun s => (ha1 s).ofReal_comp
  have ne : ∀ᶠ s in nhds η, a s ≠ 0 := (ha η).continuousAt.eventually_ne hη
  refine ⟨Filter.Eventually.of_forall fun s => (ca s).mul (ca s), ((cb η).mul (ca η)).add ((ca η).mul (cb η)), ?_, ?_⟩
  · refine ne.mono fun s hs => ?_
    have k := (hμ s).div (ca s) (Complex.ofReal_ne_zero.mpr hs)
    rwa [pow_two] at k
  · have hne : (a η : ℂ) * (a η : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr hη)
    have k := ((hμ1.mul (ca η)).sub ((hμ η).mul (cb η))).div ((ca η).mul (ca η)) hne
    rw [Complex.ofReal_neg] at k
    exact k

/-- 種類：定理。帽子の背景は、a(η) ≠ 0 の時刻で、ある ρ₀, P₀ の流体の方程式をみたす -/
theorem background_exists (H : IsTT q) (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s)
    (hμ : ∀ s, HasDerivAt μ (μ1 s) s) {η : ℝ} {μ2 : ℂ} (hμ1 : HasDerivAt μ1 μ2 η) (hη : a η ≠ 0) :
    ∃ ρ₀ P₀ : ℂ, Background a μ q η ρ₀ P₀ := by
  obtain ⟨d1, d2, d3, d4⟩ := cap_data ha ha1 hμ hμ1 hη
  exact background_fluid (U2 := fun _ => _) (h2 := fun _ => _) H d1 d2 d3 d4
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hη) (Complex.ofReal_ne_zero.mpr hη))

/-- 種類：定理（重）。帽子の幾何 a″ = −a の上で、∇²q = −(n² − 3)q をみたす TT テンソル q ≠ 0 の摂動 h = μ/a について、
    線形化した Einstein 方程式 ⇔ δρ = δP = 0、δw = 0 かつ μ″ = −n²μ -/
theorem graviton_equation (H : IsTT q) (hne : ∃ a b p, q a b p ≠ 0) {n : ℕ}
    (hl : ∀ a b p, lapT q a b p = -((n : ℂ) ^ 2 - 3) * q a b p)
    (ha : ∀ s, HasDerivAt a (a1 s) s) (ha1 : ∀ s, HasDerivAt a1 (-a s) s) (hμ : ∀ s, HasDerivAt μ (μ1 s) s)
    {η : ℝ} {μ2 : ℂ} (hμ1 : HasDerivAt μ1 μ2 η) (hη : a η ≠ 0) {ρ₀ P₀ : ℂ} (hbg : Background a μ q η ρ₀ P₀)
    (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ) :
    LinearizedEinstein a μ q η ρ₀ P₀ δρ δP δw
      ↔ ((∀ p, δρ p = 0) ∧ (∀ p, δP p = 0) ∧ ∀ b p, δw b p = 0) ∧ μ2 = -(n : ℂ) ^ 2 * μ η := by
  obtain ⟨d1, d2, d3, d4⟩ := cap_data ha ha1 hμ hμ1 hη
  have hc : (a η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have k := linear_einstein (U2 := fun _ => _) (h2 := fun _ => _) H hne hl d1 d2 d3 d4 (mul_ne_zero hc hc) hbg δρ δP δw
  refine k.trans (and_congr_right fun _ => ?_)
  have m := mode_algebra (a := (a η : ℂ)) (a1 := (a1 η : ℂ)) (μ := μ η) (μ1 := μ1 η) (μ2 := μ2) (n := (n : ℂ)) hc
  constructor
  · intro z
    have w := (div_eq_zero_iff.mp (m.symm.trans z)).resolve_right hc
    linear_combination w
  · intro z
    refine m.trans ?_
    rw [z, neg_mul, neg_add_cancel, zero_div]

end cap

/-! ### 重力波のモード -/

/-- 重力波のモードの集合（定義）：殻 n = k + 3（k = 0, 1, …）と、その中の番号 1, …, 2(n² − 4) -/
abbrev GMode : Type := Σ k : ℕ, Fin (2 * ((k + 3) ^ 2 - 4))

/-- モードの振動数 n = k + 3（定義） -/
def gω (i : GMode) : ℝ := ((i.1 + 3 : ℕ) : ℝ)

theorem gω_pos (i : GMode) : 0 < gω i := Nat.cast_pos.mpr (Nat.succ_pos _)

/-- モード i の実数値の TT テンソル（定義）：∇² の固有空間の基底の元 -/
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

/-- 種類：定理（重）。量子化した重力波は線形化した Einstein 方程式をみたす：どのモード i、状態 p、占有数 s についても、
    行列要素 μ(η) = (μ̂_i(η) p)_s を入れた計量 g_t = a²(−dη² + (δ + t(μ/a)q_i)θθ) について成り立つ -/
theorem quantum_graviton (i : GMode) (p : Fock GMode) (s : GMode →₀ ℕ) {a a1 : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (a1 s) s)
    (ha1 : ∀ s, HasDerivAt a1 (-a s) s) {η : ℝ} (hη : a η ≠ 0) :
    (∃ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀) ∧
      ∀ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀ →
        LinearizedEinstein a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀ 0 0 0 := by
  have h1 := fun η => mu_deriv (ω := gω) i p s η
  have h2 := pi_deriv (ω := gω) i p s η
  refine ⟨background_exists (gq_mem i).1 ha ha1 h1 h2 hη, fun ρ₀ P₀ hbg => ?_⟩
  refine (graviton_equation (gq_mem i).1 (gq_ne i) (gq_eig i) ha ha1 h1 h2 hη hbg 0 0 0).mpr
    ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rfl

/-- 三つの系列の振動数：Ω の 1 < 重力波の n、YM の √((n + 2)² − 3) は n + 1 と n + 2 の間 -/
theorem frequencies {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) < n ∧ (n : ℝ) + 1 < Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) ∧ Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) < (n : ℝ) + 2 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by linarith, Real.lt_sqrt_of_sq_lt (by nlinarith), ?_⟩
  rw [Real.sqrt_lt' (by linarith)]
  linarith

/-- 種類：定理（重、XV.9 の見出し）。
    (1) S³ の上のなめらかな TT テンソルの ∇² の固有値の全体は −(n² − 3)、n = 3, 4, …。
    (2) 実数値の固有テンソルの空間の次元は 2(n² − 4)（C = ±n がそれぞれ n² − 4 = (n − 2)(n + 2)）。
    (3) 帽子の幾何 a″ = −a の上で、流体の応力（非等方な応力の摂動なし）の線形化した Einstein 方程式は、h = μ/a について
        δρ = δP = 0、δw = 0 かつ μ″ = −n²μ と同値。背景の方程式をみたす ρ₀, P₀ はいつもある。
    (4) モード i = (n, 1 ≤ j ≤ 2(n² − 4)) ごとの μ̂_i、π̂_i は Fock 空間の上のエルミートな演算子で、同時刻の交換関係
        [μ̂_i, π̂_j] = iδ_ij、[μ̂_i, μ̂_j] = [π̂_i, π̂_j] = 0 と Heisenberg の運動方程式をみたし、
        線形化した Einstein 方程式の解になる。
    (5) 内積は正定値、真空は（定数倍を除いて）一つ、モード i の 1 粒子のエネルギー（共形時間の振動数）は整数 n。
    (6) 振動数は Ω の 1 より大きく、YM の √((n + 2)² − 3) と異なる -/
theorem xv9_headline :
    (∀ κ : ℂ, (∃ q, IsTT q ∧ (∃ a b p, q a b p ≠ 0) ∧ ∀ a b p, lapT q a b p = -κ * q a b p)
      ↔ ∃ n : ℕ, 3 ≤ n ∧ κ = (n : ℂ) ^ 2 - 3) ∧
    (∀ n : ℕ, 3 ≤ n → finrank ℝ (eigR ((n : ℝ) ^ 2 - 3)) = 2 * (n ^ 2 - 4) ∧
      finrank ℂ (eigC (n : ℂ)) = n ^ 2 - 4 ∧ finrank ℂ (eigC (-(n : ℂ))) = n ^ 2 - 4 ∧ n ^ 2 - 4 = (n - 2) * (n + 2)) ∧
    (∀ (n : ℕ) (q : T3), IsTT q → (∃ a b p, q a b p ≠ 0) → (∀ a b p, lapT q a b p = -((n : ℂ) ^ 2 - 3) * q a b p) →
      ∀ (a a1 : ℝ → ℝ) (μ μ1 : ℝ → ℂ), (∀ s, HasDerivAt a (a1 s) s) → (∀ s, HasDerivAt a1 (-a s) s) →
      (∀ s, HasDerivAt μ (μ1 s) s) → ∀ (η : ℝ) (μ2 : ℂ), HasDerivAt μ1 μ2 η → a η ≠ 0 →
      (∃ ρ₀ P₀ : ℂ, Background a μ q η ρ₀ P₀) ∧
      ∀ ρ₀ P₀ : ℂ, Background a μ q η ρ₀ P₀ → ∀ (δρ δP : S3 → ℂ) (δw : Fin 3 → S3 → ℂ),
        (LinearizedEinstein a μ q η ρ₀ P₀ δρ δP δw
          ↔ ((∀ p, δρ p = 0) ∧ (∀ p, δP p = 0) ∧ ∀ b p, δw b p = 0) ∧ μ2 = -(n : ℂ) ^ 2 * μ η)) ∧
    ((∀ (i : GMode) (η : ℝ) (p q : Fock GMode), bf (muOp gω i η p) q = bf p (muOp gω i η q) ∧
        bf (piOp gω i η p) q = bf p (piOp gω i η q)) ∧
      (∀ (i j : GMode) (η : ℝ) (p : Fock GMode),
        muOp gω i η (piOp gω j η p) - piOp gω j η (muOp gω i η p) = (if i = j then Complex.I else 0) • p ∧
        muOp gω i η (muOp gω j η p) - muOp gω j η (muOp gω i η p) = 0 ∧
        piOp gω i η (piOp gω j η p) - piOp gω j η (piOp gω i η p) = 0) ∧
      (∀ (i : GMode) (η : ℝ) (p : Fock GMode),
        Complex.I • (ham gω (muOp gω i η p) - muOp gω i η (ham gω p)) = piOp gω i η p) ∧
      ∀ (i : GMode) (p : Fock GMode) (s : GMode →₀ ℕ) (a a1 : ℝ → ℝ), (∀ s, HasDerivAt a (a1 s) s) →
        (∀ s, HasDerivAt a1 (-a s) s) → ∀ η : ℝ, a η ≠ 0 →
        (∃ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀) ∧
        ∀ ρ₀ P₀ : ℂ, Background a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀ →
          LinearizedEinstein a (fun η => MvPolynomial.coeff s (muOp gω i η p)) (ofR (gq i)) η ρ₀ P₀ 0 0 0) ∧
    ((∀ p : Fock GMode, ∃ r : ℝ, bf p p = (r : ℂ) ∧ 0 ≤ r ∧ (r = 0 → p = 0)) ∧
      (∀ p : Fock GMode, (∀ i, ann i p = 0) ↔ ∃ c : ℂ, p = MvPolynomial.C c) ∧
      ∀ i : GMode, ham gω (cre i 1) = ((i.1 + 3 : ℕ) : ℂ) • cre i 1) ∧
    ∀ n : ℕ, 3 ≤ n → (1 : ℝ) < n ∧ (n : ℝ) + 1 < Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) ∧
      Real.sqrt (((n : ℝ) + 2) ^ 2 - 3) < (n : ℝ) + 2 := by
  refine ⟨lapT_spectrum, fun n hn => ?_, ?_, ⟨fun i η p q => ⟨mu_herm i η p q, pi_herm i η p q⟩, fun i j η p => ?_,
    fun i η p => heisenberg i η p, fun i p s a a1 ha ha1 η hη => quantum_graviton i p s ha ha1 hη⟩,
    ⟨bf_pos, vacuum_iff, fun i => ?_⟩, fun n hn => frequencies hn⟩
  · obtain ⟨d1, d2, d3⟩ := finrank_eigC hn
    exact ⟨(finrank_eigR hn).2, d1, d2, d3⟩
  · intro n q H hne hl a a1 μ μ1 ha ha1 hμ η μ2 hμ1 hη
    exact ⟨background_exists H ha ha1 hμ hμ1 hη, fun ρ₀ P₀ hbg δρ δP δw =>
      graviton_equation H hne hl ha ha1 hμ hμ1 hη hbg δρ δP δw⟩
  · refine ⟨?_, mu_comm i j η p, pi_comm i j η p⟩
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      exact ccr_same (gω_pos i) η p
    · rw [if_neg h, zero_smul]
      exact ccr_diff h η p
  · have k := ham_one (ω := gω) i
    unfold gω at k
    rw [Complex.ofReal_natCast] at k
    exact k

end CFT.Graviton
