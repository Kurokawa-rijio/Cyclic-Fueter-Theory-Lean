/-
  鍵 K2（XV.21）の組立て：作用の球面積分、帽子の準位と Weyl 方程式、ダンベルのただ一つのゼロモード。

  1. `action_sphere`：一つのカイラリティの密度 r² tr(Ψ†(i∂_ηΨ + iD_AΨ)) を半径 s の球面の上で実際に積分する（4 次元の作用の
     密度 −√−g ψ†γ⁰(iDψ) そのものからの縮約は `TwistDiracAction` の `action_sphere_4d`）（|x| = s の点は s(sin θ cos φ, sin θ sin φ, cos θ)）：
     ∫₀^π∫₀^{2π} r² sin θ tr(Ψ†(i∂_ηΨ + iD_AΨ)) dφdθ = 8π[ū i(u_η + v_ρ + mv) + v̄ i(v_η + u_ρ − mu)]。
  2. `cap_weyl_iff`：r = sin χ、W = cos χ（χ = 2 arctan|x|）で、Ψ = e^{−iEη}(uε + v x̂σε)/sin χ が Weyl 方程式 ∂_ηΨ = −D_AΨ をすべての点で
     みたす ⇔ u′ = iEv + cot χ·u、v′ = iEu − cot χ·v（`CapSol`）。
  3. `dumbbell_zero_mode_unique`：ダンベルの断面で、静的な解 u′ = mu、v′ = −mv のうち v が左の極で 0 に近づくものは u = c r、v = 0。
  4. `xv21_assembly`：4 次元の質量のない Dirac 方程式からの縮約（`spacetime_reduction`）と 1〜3、`xv21_headline` の準位をまとめたもの。
  注意：帽子の準位 E² = n² − 1 は、両方の極で正則な（S³ 全体の）帽子のもの。首のあるダンベルの準位は別で、ここでは求めていない。
  r = 1 は断面での首の半径。首では W = 0 なので、枠の取り方によらず m = 0。
-/
import CFT.Quantum.TwistDiracSpacetime
import CFT.Quantum.TwistDiracLevels

namespace CFT.TwistDirac -- XV.21 の組立て（鍵 K2）

open Set Filter Topology CFT.FrameDirac CFT.BridgeTwist CFT.LorentzDirac
open CFT.S3Op (sgn)

/-! ### 1. 作用の球面積分 -/

/-- 半径 s の球面の点（定義） -/
noncomputable def pt (s θ φ : ℝ) : Fin 3 → ℝ :=
  ![s * (Real.sin θ * Real.cos φ), s * (Real.sin θ * Real.sin φ), s * Real.cos θ]

/-- 補題（中）：|pt s θ φ| = s。仮定：s ≥ 0 -/
theorem nr_pt {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) : nr (pt s θ φ) = s := by
  have h : rr (pt s θ φ) = s ^ 2 := by
    show (s * (Real.sin θ * Real.cos φ)) ^ 2 + (s * (Real.sin θ * Real.sin φ)) ^ 2 + (s * Real.cos θ) ^ 2 = s ^ 2
    linear_combination (s ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq φ + s ^ 2 * Real.sin_sq_add_cos_sq θ
  unfold nr
  rw [h, Real.sqrt_sq hs]

/-- 計算（中）：∫₀^π∫₀^{2π} sin θ·K dφdθ = 4πK -/
theorem sphere_const (K : ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ((Real.sin θ : ℝ) : ℂ) * K = ((4 * Real.pi : ℝ) : ℂ) * K := by
  have h : ∀ θ : ℝ, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ((Real.sin θ : ℝ) : ℂ) * K
      = ((Real.sin θ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * K) := fun θ => by
    rw [intervalIntegral.integral_const, sub_zero, ← Complex.coe_smul, smul_eq_mul]
    ring1
  have hs : ∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  simp only [h]
  rw [intervalIntegral.integral_mul_const, hs]
  push_cast
  ring1

/-- 定理（重）：密度 r² tr(Ψ†(i∂_ηΨ + iD_AΨ)) の球面積分は、係数 8π の 2 次元の Dirac 場の作用の密度。仮定：s > 0、ほかは `DA_reduced` と同じ -/
theorem action_sphere {r P W : ℝ → ℝ} {u v : ℝ → ℂ} {s r1 : ℝ} {ut vt u1 v1 : ℂ} (hs : 0 < s) (hr0 : r (P s) ≠ 0)
    (hP : HasDerivAt P (r (P s) / s) s) (hr : HasDerivAt r r1 (P s)) (hu : HasDerivAt u u1 (P s)) (hv : HasDerivAt v v1 (P s)) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((r (P s) ^ 2 * Real.sin θ : ℝ) : ℂ) *
        trIn (sph r P u v (pt s θ φ))
          (Complex.I • ((((r (P s))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P s))⁻¹ : ℝ) * vt : ℂ) • xe (pt s θ φ))
            + Complex.I • DA r P W (sph r P u v) (pt s θ φ))
      = ((8 * Real.pi : ℝ) : ℂ) *
        ((starRingEnd ℂ) (u (P s)) * (Complex.I * (ut + v1 + ((W (P s) / r (P s) : ℝ) : ℂ) * v (P s)))
          + (starRingEnd ℂ) (v (P s)) * (Complex.I * (vt + u1 - ((W (P s) / r (P s) : ℝ) : ℂ) * u (P s)))) := by
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = (starRingEnd ℂ) (u (P s)) * (Complex.I * (ut + v1 + ((W (P s) / r (P s) : ℝ) : ℂ) * v (P s)))
      + (starRingEnd ℂ) (v (P s)) * (Complex.I * (vt + u1 - ((W (P s) / r (P s) : ℝ) : ℂ) * u (P s))) := ⟨_, rfl⟩
  have hπ : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have e : ∀ θ φ : ℝ, ((r (P s) ^ 2 * Real.sin θ : ℝ) : ℂ) *
        trIn (sph r P u v (pt s θ φ))
          (Complex.I • ((((r (P s))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P s))⁻¹ : ℝ) * vt : ℂ) • xe (pt s θ φ))
            + Complex.I • DA r P W (sph r P u v) (pt s θ φ)) = ((Real.sin θ : ℝ) : ℂ) * (2 * K) := by
    intro θ φ
    have n := nr_pt hs.le θ φ
    have k := action_reduced (r := r) (P := P) (W := W) (u := u) (v := v) (x := pt s θ φ) (r1 := r1) (ut := ut) (vt := vt)
      (u1 := u1) (v1 := v1) (by rw [n]; exact hs) (by rw [n]; exact hr0) (by rw [n]; exact hP) (by rw [n]; exact hr)
      (by rw [n]; exact hu) (by rw [n]; exact hv)
    rw [n, ← hK] at k
    refine mul_left_cancel₀ hπ ?_
    rw [Complex.ofReal_mul (4 * Real.pi), Complex.ofReal_mul 8] at k
    rw [Complex.ofReal_mul (r (P s) ^ 2), Complex.ofReal_mul 4]
    rw [Complex.ofReal_mul 4] at k
    push_cast at k ⊢
    linear_combination (Complex.sin (θ : ℂ)) * k
  simp only [e]
  rw [sphere_const, ← hK, Complex.ofReal_mul, Complex.ofReal_mul]
  push_cast
  ring1

/-! ### 2. 帽子の準位の式と Weyl 方程式 -/

/-- 補題（中）：0 < χ < π なら、ある s > 0 で 2 arctan s = χ -/
theorem two_arctan_surj {χ : ℝ} (h : χ ∈ Ioo 0 Real.pi) : ∃ s, 0 < s ∧ 2 * Real.arctan s = χ := by
  refine ⟨Real.tan (χ / 2), Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.1]) (by linarith [h.2]), ?_⟩
  rw [Real.arctan_tan (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])]
  ring1

/-- 補題（中）：s > 0 なら 0 < 2 arctan s < π -/
theorem two_arctan_mem {s : ℝ} (hs : 0 < s) : 2 * Real.arctan s ∈ Ioo 0 Real.pi := by
  have k := Real.arctan_strictMono hs
  rw [Real.arctan_zero] at k
  exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two s]⟩

/-- 時間の因子 e^{−iEη}（定義） -/
noncomputable def ph (E η : ℝ) : ℂ := Complex.exp (-(Complex.I * E * η))

/-- 補題（軽）：e^{−iEη} の微分 -/
theorem ph_deriv (E η : ℝ) : HasDerivAt (ph E) (-(Complex.I * E) * ph E η) η := by
  have k : HasDerivAt (fun t : ℝ => -(Complex.I * E * (t : ℂ))) (-(Complex.I * E * 1)) η :=
    ((Complex.ofRealCLM.hasDerivAt (x := η)).const_mul (Complex.I * E)).neg
  refine k.cexp.congr_deriv ?_
  unfold ph
  ring1

/-- 定理（重）：帽子（r = sin χ、W = cos χ、χ = 2 arctan|x|）で、Ψ = e^{−iEη}(uε + v x̂σε)/r が Weyl 方程式 ∂_ηΨ = −D_AΨ を
    すべての点（極を除く）と時刻でみたすことは、`CapSol E u v` と同値。仮定：u, v は (0, π) で微分可能 -/
theorem cap_weyl_iff (E : ℝ) {u v : ℝ → ℂ} (hu : ∀ χ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ u χ)
    (hv : ∀ χ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ v χ) :
    (∀ (η : ℝ) (x : Fin 3 → ℝ), 0 < nr x →
      HasDerivAt (fun τ => sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E τ * u ρ) (fun ρ => ph E τ * v ρ) x)
        (-DA Real.sin (fun s => 2 * Real.arctan s) Real.cos
          (sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E η * u ρ) (fun ρ => ph E η * v ρ)) x) η)
      ↔ CapSol E u v := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have red : ∀ (η : ℝ) (x : Fin 3 → ℝ), 0 < nr x →
      (HasDerivAt (fun τ => sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E τ * u ρ) (fun ρ => ph E τ * v ρ) x)
        (-DA Real.sin (fun s => 2 * Real.arctan s) Real.cos
          (sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E η * u ρ) (fun ρ => ph E η * v ρ)) x) η
        ↔ (deriv u (2 * Real.arctan (nr x)) = Complex.I * E * v (2 * Real.arctan (nr x))
              + ((Real.cos (2 * Real.arctan (nr x)) / Real.sin (2 * Real.arctan (nr x)) : ℝ) : ℂ) * u (2 * Real.arctan (nr x)) ∧
            deriv v (2 * Real.arctan (nr x)) = Complex.I * E * u (2 * Real.arctan (nr x))
              - ((Real.cos (2 * Real.arctan (nr x)) / Real.sin (2 * Real.arctan (nr x)) : ℝ) : ℂ)
                * v (2 * Real.arctan (nr x)))) := by
    intro η x hx
    obtain ⟨p1, p2, p3⟩ := round_slice_example hx
    have hm := two_arctan_mem hx
    have k := weyl_iff (r := Real.sin) (P := fun s => 2 * Real.arctan s) (W := Real.cos) (u := fun τ ρ => ph E τ * u ρ)
      (v := fun τ ρ => ph E τ * v ρ) (η := η) (x := x) hx p2 p1 p3
      ((ph_deriv E η).mul_const (u (2 * Real.arctan (nr x)))) ((ph_deriv E η).mul_const (v (2 * Real.arctan (nr x))))
      ((hu _ hm).hasDerivAt.const_mul (ph E η)) ((hv _ hm).hasDerivAt.const_mul (ph E η))
    refine k.trans ?_
    beta_reduce
    have hp : ph E η ≠ 0 := Complex.exp_ne_zero _
    generalize ((Real.cos (2 * Real.arctan (nr x)) / Real.sin (2 * Real.arctan (nr x)) : ℝ) : ℂ) = m
    generalize deriv u (2 * Real.arctan (nr x)) = u'
    generalize deriv v (2 * Real.arctan (nr x)) = v'
    generalize u (2 * Real.arctan (nr x)) = U
    generalize v (2 * Real.arctan (nr x)) = V
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_left_cancel₀ hp (by linear_combination h2), mul_left_cancel₀ hp (by linear_combination h1)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      constructor <;> ring1
  constructor
  · intro h χ hχ
    obtain ⟨s, hs, rfl⟩ := two_arctan_surj hχ
    have n := nr_axis hs.le
    have hx : 0 < nr ![s, 0, 0] := by rw [n]; exact hs
    have k := (red 0 _ hx).mp (h 0 _ hx)
    rw [n] at k
    exact ⟨(hu _ hχ).hasDerivAt.congr_deriv k.1, (hv _ hχ).hasDerivAt.congr_deriv k.2⟩
  · intro h η x hx
    have k := h _ (two_arctan_mem hx)
    exact (red η x hx).mpr ⟨k.1.deriv, k.2.deriv⟩

/-! ### 3. ダンベルのゼロモード -/

open Dumbbell in
/-- 定理（重）：長さ L ≥ 0 の首をもつダンベルの断面で、静的な解 u′ = mu、v′ = −mv（m = W/r）のうち v が左の極で 0 に近づくものは、
    u = c r、v = 0 に限る（ゼロモードは定数倍を除いて一つ） -/
theorem dumbbell_zero_mode_unique {L : ℝ} (hL : 0 ≤ L) (u v : ℝ → ℂ) :
    ((∀ ρ ∈ Ioo 0 (Real.pi + L), HasDerivAt u (((WD L ρ / rD L ρ : ℝ) : ℂ) * u ρ) ρ ∧
        HasDerivAt v (-(((WD L ρ / rD L ρ : ℝ) : ℂ) * v ρ)) ρ) ∧ Tendsto v (𝓝[>] 0) (𝓝 0)) ↔
      ∃ c : ℂ, ∀ ρ ∈ Ioo 0 (Real.pi + L), u ρ = c * ((rD L ρ : ℝ) : ℂ) ∧ v ρ = 0 := by
  have hpi : 0 < Real.pi + L := by linarith [Real.pi_pos]
  obtain ⟨S1, S2⟩ := static_solution (r := rD L) (W := WD L) (α := 0) (β := Real.pi + L) (fun ρ h => (rD_pos hL h).ne')
    (fun ρ _ => rD_deriv hL ρ) u v
  have mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (Real.pi + L) :=
    Ioo_mem_nhdsWithin_Ioi (⟨le_rfl, hpi⟩ : (0 : ℝ) ∈ Ico 0 (Real.pi + L))
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨c, hc⟩ := S1.mp fun ρ hρ => (h ρ hρ).1
    obtain ⟨d, hd⟩ := S2.mp fun ρ hρ => (h ρ hρ).2
    have r0 : rD L 0 = 0 := (if_pos (by linarith [Real.pi_pos])).trans Real.sin_zero
    have l1 : Tendsto (fun t => v t * ((rD L t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (0 * ((rD L 0 : ℝ) : ℂ))) :=
      hv.mul (((rD_deriv hL 0).ofReal_comp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    have l2 : Tendsto (fun t => v t * ((rD L t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 d) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem] with t ht
      rw [hd t ht, Complex.ofReal_inv, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr (rD_pos hL ht).ne')]
    have d0 : d = 0 := by
      have k := tendsto_nhds_unique l2 l1
      rwa [zero_mul] at k
    exact ⟨c, fun ρ hρ => ⟨hc ρ hρ, by rw [hd ρ hρ, d0, zero_mul]⟩⟩
  · rintro ⟨c, h⟩
    have a1 := S1.mpr ⟨c, fun ρ hρ => (h ρ hρ).1⟩
    have a2 := S2.mpr ⟨0, fun ρ hρ => by rw [(h ρ hρ).2, zero_mul]⟩
    refine ⟨fun ρ hρ => ⟨a1 ρ hρ, a2 ρ hρ⟩, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [mem] with t ht
    exact (h t ht).2.symm

/-! ### 4. まとめ -/

open Dumbbell in
/-- XV.21 の見出しの全体（組立て・重）。`xv21_headline` に、4 次元の作用素からの段を加えたもの。
    (1) 計量 Ω²(−dη² + dρ² + r²dΩ²)、ヘッジホッグの場 W の上の 4 次元の質量のない Dirac 方程式 D(Ω^{−3/2}(χ₁, χ₂)) = 0 は、
        χ₁ = (uε − v x̂σε)/r、χ₂ = (aε + b x̂σε)/r のとき、質量 m = W/r の 2 次元の Dirac 方程式二組と同値。
    (2) 密度 r² tr(Ψ†(i∂_ηΨ + iD_AΨ)) の球面積分は、係数 8π の 2 次元の Dirac 場の密度（4 次元の作用からは `action_sphere_4d`）。
    (3) 帽子 r = sin χ、W = cos χ（m = cot χ）で、e^{−iEη} の形の Weyl 方程式 ⇔ `CapSol`。
    (4) 両方の極で 0 に近づく 0 でない解があるのは E² = n² − 1（n = 1, 2, …）のときに限り、u = c sin nχ。
    (5) ダンベルの静的な解で v が左の極で 0 に近づくものは u = c r、v = 0 に限る。m は左の帽子で正、首で 0、右の帽子で負で、
        r は首の上で最大値 1 をとり一定（首がなければ接合の球面だけで最大） -/
theorem xv21_assembly :
    (∀ (r P W : ℝ → ℝ) (Ω : ℝ × (Fin 3 → ℝ) → ℝ) (u v a b : ℝ → ℝ → ℂ) (η : ℝ) (x : Fin 3 → ℝ) (r1 : ℝ), 0 < nr x →
      r (P (nr x)) ≠ 0 → HasDerivAt P (r (P (nr x)) / nr x) (nr x) → HasDerivAt r r1 (P (nr x)) →
      DifferentiableAt ℝ Ω (η, x) → 0 < Ω (η, x) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => u q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => v q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => a q.1 q.2) (η, P (nr x)) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.1 q.2) (η, P (nr x)) →
        (ldirac sgn (fun a y => (Ω y)⁻¹ • stE (cf r P) a y) (fun k y => Ω y • stT (cf r P) k y) gamW (hedA P W)
            (fun X => Ω X ^ (-(3 / 2) : ℝ) •
              ((sph r P (u X.1) (fun ρ => -v X.1 ρ) X.2, sph r P (a X.1) (b X.1) X.2) : V2 × V2)) (η, x) = 0
          ↔ Dirac2 (W (P (nr x)) / r (P (nr x))) u v η (P (nr x)) ∧
              Dirac2 (W (P (nr x)) / r (P (nr x))) a b η (P (nr x)))) ∧
    (∀ (r P W : ℝ → ℝ) (u v : ℝ → ℂ) (s r1 : ℝ) (ut vt u1 v1 : ℂ), 0 < s → r (P s) ≠ 0 → HasDerivAt P (r (P s) / s) s →
      HasDerivAt r r1 (P s) → HasDerivAt u u1 (P s) → HasDerivAt v v1 (P s) →
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((r (P s) ^ 2 * Real.sin θ : ℝ) : ℂ) *
            trIn (sph r P u v (pt s θ φ))
              (Complex.I • ((((r (P s))⁻¹ : ℝ) * ut : ℂ) • e2 + (((r (P s))⁻¹ : ℝ) * vt : ℂ) • xe (pt s θ φ))
                + Complex.I • DA r P W (sph r P u v) (pt s θ φ))
          = ((8 * Real.pi : ℝ) : ℂ) *
            ((starRingEnd ℂ) (u (P s)) * (Complex.I * (ut + v1 + ((W (P s) / r (P s) : ℝ) : ℂ) * v (P s)))
              + (starRingEnd ℂ) (v (P s)) * (Complex.I * (vt + u1 - ((W (P s) / r (P s) : ℝ) : ℂ) * u (P s))))) ∧
    (∀ (E : ℝ) (u v : ℝ → ℂ), (∀ χ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ u χ) → (∀ χ ∈ Ioo 0 Real.pi, DifferentiableAt ℝ v χ) →
      ((∀ (η : ℝ) (x : Fin 3 → ℝ), 0 < nr x →
        HasDerivAt (fun τ => sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E τ * u ρ) (fun ρ => ph E τ * v ρ) x)
          (-DA Real.sin (fun s => 2 * Real.arctan s) Real.cos
            (sph Real.sin (fun s => 2 * Real.arctan s) (fun ρ => ph E η * u ρ) (fun ρ => ph E η * v ρ)) x) η)
        ↔ CapSol E u v)) ∧
    (∀ E : ℝ, (∃ u v : ℝ → ℂ, CapSol E u v ∧ PoleZero u ∧ PoleZero v ∧ ∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) ↔
      ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1) ∧
    (∀ (E : ℝ) (u v : ℝ → ℂ), CapSol E u v → PoleZero u → PoleZero v → (∃ χ ∈ Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0) →
      ∃ n : ℕ, 1 ≤ n ∧ E ^ 2 = (n : ℝ) ^ 2 - 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ χ ∈ Ioo 0 Real.pi, u χ = c * ((Real.sin (n * χ) : ℝ) : ℂ)) ∧
    ∀ L : ℝ, 0 ≤ L →
      (∀ u v : ℝ → ℂ, ((∀ ρ ∈ Ioo 0 (Real.pi + L), HasDerivAt u (((WD L ρ / rD L ρ : ℝ) : ℂ) * u ρ) ρ ∧
          HasDerivAt v (-(((WD L ρ / rD L ρ : ℝ) : ℂ) * v ρ)) ρ) ∧ Tendsto v (𝓝[>] 0) (𝓝 0)) ↔
        ∃ c : ℂ, ∀ ρ ∈ Ioo 0 (Real.pi + L), u ρ = c * ((rD L ρ : ℝ) : ℂ) ∧ v ρ = 0) ∧
      (∀ ρ ∈ Ioo 0 (Real.pi / 2), 0 < WD L ρ / rD L ρ ∧ rD L ρ < 1) ∧
      (∀ ρ ∈ Icc (Real.pi / 2) (Real.pi / 2 + L), WD L ρ / rD L ρ = 0 ∧ rD L ρ = 1) ∧
      ∀ ρ ∈ Ioo (Real.pi / 2 + L) (Real.pi + L), WD L ρ / rD L ρ < 0 ∧ rD L ρ < 1 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ hs hr0 hP hr hΩ h0 hu hv ha hb => spacetime_reduction hs hr0 hP hr hΩ h0 hu hv ha hb,
    fun _ _ _ _ _ _ _ _ _ _ _ hs hr0 hP hr hu hv => action_sphere hs hr0 hP hr hu hv,
    fun E _ _ hu hv => cap_weyl_iff E hu hv, cap_levels_iff, fun _ _ _ h hu hv hne => cap_mode_unique h hu hv hne,
    fun _ hL => ⟨fun u v => dumbbell_zero_mode_unique hL u v, dumbbell_mass_and_mode hL⟩⟩

end CFT.TwistDirac
