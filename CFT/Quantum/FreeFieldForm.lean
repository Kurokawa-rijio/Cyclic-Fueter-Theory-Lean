/-
  XV.13 の部品：球対称な EYM の拘束の、自由場の形（古典、点ごと）。

  X = r²/2、ρ = log Λ + ½ log r、P_ρ = ΛP_Λ、P_X = (P_r − ΛP_Λ/(2r))/r とおくと（Λ, r > 0）、
    ΛH = −P_ρP_X − X′ρ′ + X″ + P_W²/(4ℓ²) + ℓ²W′² + U(ρ, X, W)、
    H_x = P_X X′ + P_ρ ρ′ − P_ρ′ + P_W W′、
    U = (e^{2ρ}/√(2X))(−½ + ℓ²(1 − W²)²/(4X))。
  運動項には r も Λ も残らず、微分を含まない U だけが相互作用になる。
  運動項には、位置の 2 階微分の 1 次の項 X″ も含める。
  変換は、点ごとの 1-形式の一致 P_ΛδΛ + P_rδr = P_ρδρ + P_XδX の意味で正準（x の微分を含まない変換）。
  位置の変数 (Λ, r) と (ρ, X) は、(0, ∞)² と ℝ × (0, ∞) の間で一対一。X は正に限られる。
  範囲：実の W だけの磁気的な部分、r > 0（極 r = 0 は含めない）。量子化は扱わない。
  2 次元のディラトン重力で、変数を取り直して自由場にする方法（Cangemi–Jackiw–Zwiebach 1995、hep-th/9505161 など）と同じ種類の書き換え。
-/
import CFT.Quantum.ConstraintAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 400000

namespace CFT.FreeField -- 再+

open CFT.Canon CFT.XV12CanonicalMass

/-- X = r²/2（定義） -/
noncomputable def XF (z : Fld) (x : ℝ) : ℝ := z 1 x ^ 2 / 2

/-- ρ = log Λ + ½ log r（定義） -/
noncomputable def rhoF (z : Fld) (x : ℝ) : ℝ := Real.log (z 0 x) + Real.log (z 1 x) / 2

/-- P_ρ = ΛP_Λ（定義） -/
noncomputable def pRho (z : Fld) (x : ℝ) : ℝ := z 0 x * z 3 x

/-- P_X = (P_r − ΛP_Λ/(2r))/r（定義） -/
noncomputable def pX (z : Fld) (x : ℝ) : ℝ := (z 4 x - z 0 x * z 3 x / (2 * z 1 x)) / z 1 x

/-- 相互作用 U = (e^{2ρ}/√(2X))(−½ + ℓ²(1 − W²)²/(4X))（定義） -/
noncomputable def Upot (l ρ X W : ℝ) : ℝ :=
  Real.exp (2 * ρ) / √(2 * X) * (-(1 / 2) + l ^ 2 * (1 - W ^ 2) ^ 2 / (4 * X))

theorem exp_rho {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    Real.exp (2 * (Real.log L + Real.log r / 2)) = L ^ 2 * r := by
  have h : 2 * (Real.log L + Real.log r / 2) = Real.log L + Real.log L + Real.log r := by ring
  rw [h, Real.exp_add, Real.exp_add, Real.exp_log hL, Real.exp_log hr]; ring

theorem sqrt_X {r : ℝ} (hr : 0 < r) : √(2 * (r ^ 2 / 2)) = r := by
  rw [show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr.le]

/-- もとの変数での U：U = Λ²(−½ + ℓ²(1 − W²)²/(2r²)) -/
theorem Upot_eq (l W : ℝ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    Upot l (Real.log L + Real.log r / 2) (r ^ 2 / 2) W
      = L ^ 2 * (-(1 / 2) + l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) := by
  unfold Upot
  rw [exp_rho hL hr, sqrt_X hr]
  have := hr.ne'
  field_simp
  ring

/-- ジェットの恒等式 -/
theorem free_jet (r1 r2 L1 PL Pr PW W W1 : ℝ) {l r L : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) (hL : L ≠ 0) :
    L * (gravHamiltonianJet r r1 r2 L L1 PL Pr + matterHamiltonianJet r L PW W W1 l)
      = -(L * PL) * ((Pr - L * PL / (2 * r)) / r) - (r * r1) * (L1 / L + r1 / (2 * r)) + (r1 ^ 2 + r * r2)
        + PW ^ 2 / (4 * l ^ 2) + l ^ 2 * W1 ^ 2 + L ^ 2 * (-(1 / 2) + l ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)) := by
  unfold gravHamiltonianJet matterHamiltonianJet
  field_simp
  ring

theorem XF_deriv {z : Fld} (hz : ∀ k, C3 (z k)) (x : ℝ) : HasDerivAt (XF z) (z 1 x * deriv (z 1) x) x := by
  have h := (((jets (hz 1)).1 x).pow 2).div_const 2
  refine h.congr_deriv ?_
  norm_num
  ring

theorem XF_deriv2 {z : Fld} (hz : ∀ k, C3 (z k)) (x : ℝ) :
    deriv (deriv (XF z)) x = deriv (z 1) x ^ 2 + z 1 x * deriv (deriv (z 1)) x := by
  have e : deriv (XF z) = fun y => z 1 y * deriv (z 1) y := funext fun y => (XF_deriv hz y).deriv
  rw [e]
  refine ((((jets (hz 1)).1 x).mul ((jets (hz 1)).2.1 x)).congr_deriv ?_).deriv
  ring

theorem rhoF_deriv {z : Fld} (hz : ∀ k, C3 (z k)) {x : ℝ} (hL : 0 < z 0 x) (hr : 0 < z 1 x) :
    HasDerivAt (rhoF z) (deriv (z 0) x / z 0 x + deriv (z 1) x / (2 * z 1 x)) x := by
  have h := (((jets (hz 0)).1 x).log hL.ne').add ((((jets (hz 1)).1 x).log hr.ne').div_const 2)
  refine h.congr_deriv ?_
  have := hr.ne'
  field_simp
  ring

theorem pRho_deriv {z : Fld} (hz : ∀ k, C3 (z k)) (x : ℝ) :
    HasDerivAt (pRho z) (deriv (z 0) x * z 3 x + z 0 x * deriv (z 3) x) x :=
  ((jets (hz 0)).1 x).mul ((jets (hz 3)).1 x)

/-- ΛH は、自由な運動項と、微分を含まない U の和 -/
theorem hamiltonian_free {l : ℝ} (hl : l ≠ 0) {z : Fld} (hz : ∀ k, C3 (z k)) {x : ℝ} (hL : 0 < z 0 x)
    (hr : 0 < z 1 x) :
    z 0 x * Hd l z x = -pRho z x * pX z x - deriv (XF z) x * deriv (rhoF z) x + deriv (deriv (XF z)) x
      + z 5 x ^ 2 / (4 * l ^ 2) + l ^ 2 * deriv (z 2) x ^ 2 + Upot l (rhoF z x) (XF z x) (z 2 x) := by
  rw [(XF_deriv hz x).deriv, (rhoF_deriv hz hL hr).deriv, XF_deriv2 hz x]
  unfold Hd
  rw [free_jet _ _ _ _ _ _ _ _ hl hr.ne' hL.ne', show Upot l (rhoF z x) (XF z x) (z 2 x)
    = z 0 x ^ 2 * (-(1 / 2) + l ^ 2 * (1 - z 2 x ^ 2) ^ 2 / (2 * z 1 x ^ 2)) from Upot_eq l (z 2 x) hL hr]
  unfold pRho pX
  ring

/-- H_x は、自由場の運動量拘束 -/
theorem momentum_free {z : Fld} (hz : ∀ k, C3 (z k)) {x : ℝ} (hL : 0 < z 0 x) (hr : 0 < z 1 x) :
    Kd z x = pX z x * deriv (XF z) x + pRho z x * deriv (rhoF z) x - deriv (pRho z) x + z 5 x * deriv (z 2) x := by
  rw [(XF_deriv hz x).deriv, (rhoF_deriv hz hL hr).deriv, (pRho_deriv hz x).deriv]
  unfold Kd momentumConstraintJet pRho pX
  have h0 := hL.ne'
  have h1 := hr.ne'
  field_simp
  ring

/-- 変換は正準：変分 (δΛ, δr) に対する δρ, δX をとると P_ΛδΛ + P_rδr = P_ρδρ + P_XδX -/
theorem canonical {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (PL Pr dL dr : ℝ) :
    ∃ dρ dX : ℝ, HasDerivAt (fun e : ℝ => Real.log (L + e * dL) + Real.log (r + e * dr) / 2) dρ 0 ∧
      HasDerivAt (fun e : ℝ => (r + e * dr) ^ 2 / 2) dX 0 ∧
      PL * dL + Pr * dr = L * PL * dρ + (Pr - L * PL / (2 * r)) / r * dX := by
  have a : ∀ c d : ℝ, HasDerivAt (fun e : ℝ => c + e * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  refine ⟨dL / L + dr / r / 2, r * dr, ?_, ?_, ?_⟩
  · have h1 := (a L dL).log (by simpa using hL.ne')
    have h2 := ((a r dr).log (by simpa using hr.ne')).div_const 2
    simpa using h1.add h2
  · have h := ((a r dr).pow 2).div_const 2
    refine h.congr_deriv ?_
    norm_num
    ring
  · have h0 := hL.ne'
    have h1 := hr.ne'
    field_simp
    ring

/-- (Λ, r) ∈ (0, ∞)² と (ρ, X) ∈ ℝ × (0, ∞) は一対一に対応する -/
theorem range_iff (ρ X : ℝ) :
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ Real.log p.1 + Real.log p.2 / 2 = ρ ∧ p.2 ^ 2 / 2 = X) ↔ 0 < X := by
  constructor
  · rintro ⟨p, ⟨_, h, _, e⟩, _⟩
    rw [← e]; positivity
  · intro hX
    have hs : 0 < √(2 * X) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨(Real.exp (ρ - Real.log (√(2 * X)) / 2), √(2 * X)), ⟨Real.exp_pos _, hs, ?_, ?_⟩, ?_⟩
    · simp only [Real.log_exp]; ring
    · simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * X by linarith)]; ring
    · rintro ⟨L, r⟩ ⟨hL, hr, h1, h2⟩
      simp only at hL hr h1 h2
      have e : r = √(2 * X) := by rw [← h2, sqrt_X hr]
      refine Prod.ext ?_ e
      simp only
      rw [← e, ← h1, show Real.log L + Real.log r / 2 - Real.log r / 2 = Real.log L by ring, Real.exp_log hL]

/-- 見出し：場 z が C³ 級なら、Λ, r > 0 の点で、ΛH と H_x は自由場の形に等しい。変換は点ごとの 1-形式を保ち、値域は X > 0 -/
theorem free_field_headline {l : ℝ} (hl : l ≠ 0) :
    (∀ {z : Fld}, (∀ k, C3 (z k)) → ∀ {x : ℝ}, 0 < z 0 x → 0 < z 1 x →
      z 0 x * Hd l z x = -pRho z x * pX z x - deriv (XF z) x * deriv (rhoF z) x + deriv (deriv (XF z)) x
        + z 5 x ^ 2 / (4 * l ^ 2) + l ^ 2 * deriv (z 2) x ^ 2 + Upot l (rhoF z x) (XF z x) (z 2 x) ∧
      Kd z x = pX z x * deriv (XF z) x + pRho z x * deriv (rhoF z) x - deriv (pRho z) x + z 5 x * deriv (z 2) x) ∧
    (∀ {L r : ℝ}, 0 < L → 0 < r → ∀ PL Pr dL dr : ℝ, ∃ dρ dX : ℝ,
      HasDerivAt (fun e : ℝ => Real.log (L + e * dL) + Real.log (r + e * dr) / 2) dρ 0 ∧
      HasDerivAt (fun e : ℝ => (r + e * dr) ^ 2 / 2) dX 0 ∧
      PL * dL + Pr * dr = L * PL * dρ + (Pr - L * PL / (2 * r)) / r * dX) ∧
    (∀ ρ X : ℝ, (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ Real.log p.1 + Real.log p.2 / 2 = ρ ∧ p.2 ^ 2 / 2 = X) ↔ 0 < X) :=
  ⟨fun hz _ hL hr => ⟨hamiltonian_free hl hz hL hr, momentum_free hz hL hr⟩,
    fun hL hr PL Pr dL dr => canonical hL hr PL Pr dL dr, range_iff⟩

end CFT.FreeField
