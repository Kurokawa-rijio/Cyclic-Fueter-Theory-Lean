/-
  XV.22（9）：球面のゼロモードは、直交座標の枠では ε と (x̂·σ)ε。

  首の断面の一点 (η, ρ) を固定する。UΨ のどの成分（等スピン k、AdS₂ のスピン i）も球面のゼロモード（`zeroModes (qk k)`）であることと、
      z 軸の外（0 < θ < π）で Ψ = (α₁ε + β₁(x̂·σ)ε, α₂ε + β₂(x̂·σ)ε)（α, β は角度によらない複素数）
  であることは同値（`xv22_sphere_modes`）。V ε Vᵀ = ε（det V = 1）、V(x̂·σ)εVᵀ = −σ₃ε なので、右辺では UΨ の成分は定数になる。
  係数 (α₁, β₁, α₂, β₂) は Ψ からただ一つ決まる（`md_inj`）。4 個は、等スピン 2 × AdS₂ のスピン 2 の個数に等しい。
  式 ε、(x̂·σ)ε は z 軸の上でも定義されるが、そこでの Ψ の値については何も主張しない。
-/
import CFT.Quantum.NeckHedgehogFields
import CFT.Quantum.NeckReductionHeadline

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real CFT.TwistDirac CFT.BridgeTwist Matrix CFT.FrameDirac Set
open CFT.MonopoleDirac (zeroModes mode)

/-- αε + βx̂σε を回したもの（定義） -/
noncomputable def nab (α β : ℂ) : M2c := !![0, α - β; -α - β, 0]

theorem rt_csmul (V : M2c) (c : ℂ) (M : V2) : rt V (c • M) = c • rt V M := by
  show V * (c • tm M) * Vᵀ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- 計算（中）：V ε Vᵀ = ε、V(x̂·σ)ε Vᵀ = −σ₃ε -/
theorem rt_singlet (θ φ : ℝ) {s : ℝ} (hs : 0 < s) : rt (gV θ φ) e2 = eps ∧ rt (gV θ φ) (xe (Xs s θ φ)) = -s3 * eps := by
  have h1 : rt (gV θ φ) e2 = eps := by
    obtain ⟨-, -, d⟩ := gV_su2 θ φ
    show gV θ φ * eps * (gV θ φ)ᵀ = eps
    rw [Matrix.det_fin_two] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eps, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination d
    · linear_combination -d
    · ring
  refine ⟨h1, ?_⟩
  have n := nr_Xs hs θ φ
  have x : xh (Xs s θ φ) = xs (sin θ * cos φ) (sin θ * sin φ) (cos θ) := by
    unfold xh
    rw [n]
    show xs (s * (sin θ * cos φ) / s) (s * (sin θ * sin φ) / s) (s * cos θ / s) = _
    rw [mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne']
  show gV θ φ * (xh (Xs s θ φ) * eps) * (gV θ φ)ᵀ = _
  rw [x, ← Matrix.mul_assoc, gV_rotates, Matrix.mul_assoc, Matrix.mul_assoc]
  have h1' : gV θ φ * eps * (gV θ φ)ᵀ = eps := h1
  rw [← Matrix.mul_assoc (gV θ φ), h1']

/-- 球面のゼロモードにあたる直交座標の場（定義） -/
noncomputable def md (α₁ β₁ α₂ β₂ : ℂ) (x : Fin 3 → ℝ) : V2 × V2 := (α₁ • e2 + β₁ • xe x, α₂ • e2 + β₂ • xe x)

theorem rt_md (θ φ : ℝ) {s : ℝ} (hs : 0 < s) (α β : ℂ) : rt (gV θ φ) (α • e2 + β • xe (Xs s θ φ)) = nab α β := by
  obtain ⟨h1, h2⟩ := rt_singlet θ φ hs
  rw [rt_add, rt_csmul, rt_csmul, h1, h2]
  unfold nab
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eps, s3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- 計算（中）：U(md) は角度によらず、等スピン k の成分は球面のスピンの k 番目だけ -/
theorem Ut_md (θ φ : ℝ) {s : ℝ} (hs : 0 < s) (α₁ β₁ α₂ β₂ : ℂ) :
    Ut θ φ (md α₁ β₁ α₂ β₂ (Xs s θ φ)) = J (nab α₁ β₁, nab α₂ β₂) :=
  congrArg J (Prod.ext (rt_md θ φ hs α₁ β₁) (rt_md θ φ hs α₂ β₂))

/-- 補題（中）：係数はただ一つ -/
theorem md_inj (θ φ : ℝ) {s : ℝ} (hs : 0 < s) {α₁ β₁ α₂ β₂ a₁ b₁ a₂ b₂ : ℂ} (h : md α₁ β₁ α₂ β₂ (Xs s θ φ) = md a₁ b₁ a₂ b₂ (Xs s θ φ)) :
    α₁ = a₁ ∧ β₁ = b₁ ∧ α₂ = a₂ ∧ β₂ = b₂ := by
  have k : ∀ {α β a b : ℂ}, α • e2 + β • xe (Xs s θ φ) = a • e2 + b • xe (Xs s θ φ) → α = a ∧ β = b := fun {α β a b} e => by
    have n : nab α β = nab a b := by rw [← rt_md θ φ hs, ← rt_md θ φ hs, e]
    have n1 : α - β = a - b := congrFun (congrFun n 0) 1
    have n2 : -α - β = -a - b := congrFun (congrFun n 1) 0
    exact ⟨by linear_combination (n1 - n2) / 2, by linear_combination (-n1 - n2) / 2⟩
  obtain ⟨h1, h2⟩ := k (congrArg Prod.fst h)
  obtain ⟨h3, h4⟩ := k (congrArg Prod.snd h)
  exact ⟨h1, h2, h3, h4⟩

/-- 補題（中）：電荷 ±½ の球面のゼロモードは、帯の上で定数 -/
theorem zm_const (k : Fin 2) (ψ : ℝ × ℝ → Fin 2 → ℂ) :
    ψ ∈ zeroModes (qk k) ↔ ∃ c : ℂ, ψ = Set.indicator {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} fun _ => Pi.single k c := by
  have hN : 2 * (CFT.MonopoleDirac.sgn k * qk k) = ((1 : ℕ) : ℝ) := by
    fin_cases k
    · show 2 * ((1 : ℝ) * (1 / 2)) = ((1 : ℕ) : ℝ)
      norm_num
    · show 2 * ((-1 : ℝ) * -(1 / 2)) = ((1 : ℕ) : ℝ)
      norm_num
  have q : CFT.MonopoleDirac.sgn k * qk k = 1 / 2 := by
    have : 2 * (CFT.MonopoleDirac.sgn k * qk k) = 1 := by rw [hN, Nat.cast_one]
    linarith
  have a0 : CFT.MonopoleDirac.aexp k (qk k) 0 = 0 := by
    unfold CFT.MonopoleDirac.aexp
    rw [q, Nat.cast_zero]
    norm_num
  have so : ∀ x : ℝ × ℝ, CFT.MonopoleDirac.sol k (qk k) 0 x = 1 := fun x => by
    unfold CFT.MonopoleDirac.sol CFT.MonopoleDirac.mexp CFT.MonopoleDirac.prof
    rw [a0, q, mul_zero, CFT.MonopoleDirac.em_zero_left, Real.rpow_zero, sub_self, Real.rpow_zero, one_mul, one_mul, Complex.ofReal_one]
  have m : ∀ c : ℂ, c • mode k (qk k) 0 = Set.indicator {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} fun _ => Pi.single k c := fun c => by
    funext x
    unfold CFT.MonopoleDirac.mode
    by_cases hx : x ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π}
    · rw [Pi.smul_apply, indicator_of_mem hx, indicator_of_mem hx, so, ← Pi.single_smul, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, indicator_of_not_mem hx, indicator_of_not_mem hx, smul_zero]
  rw [CFT.MonopoleDirac.zeroModes_eq_span hN, Set.range_unique, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, m c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, m c⟩

/-- XV.22（定理・重・主）：首の断面の一点 (η, ρ) で、UΨ のすべての成分が球面のゼロモード ⇔ Ψ = (α₁ε + β₁(x̂·σ)ε, α₂ε + β₂(x̂·σ)ε)。
    帯 0 < θ < π の外の値は 0 とする（`zeroModes` の約束） -/
theorem xv22_sphere_modes {ρ : ℝ} (hρ : ρ ∈ Ioo 0 π) (η : ℝ) (Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2) :
    (∀ k i, (Set.indicator {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} fun z => UF Sn Ψ ((η, ρ), z) k i) ∈ zeroModes (qk k)) ↔
      ∃ α₁ β₁ α₂ β₂ : ℂ, ∀ θ ∈ Ioo 0 π, ∀ φ, Ψ (η, Xs (Sn ρ) θ φ) = md α₁ β₁ α₂ β₂ (Xs (Sn ρ) θ φ) := by
  have s0 : 0 < Sn ρ := (neck_radial one_pos hρ).1
  have U : ∀ θ φ, UF Sn Ψ ((η, ρ), (θ, φ)) = Ut θ φ (Ψ (η, Xs (Sn ρ) θ φ)) := fun _ _ => rfl
  constructor
  · intro h
    choose c hc using fun k i => (zm_const k _).1 (h k i)
    let a : Fin 2 → V4 := fun k i => Pi.single k (c k i)
    have ha : ∀ θ ∈ Ioo 0 π, ∀ φ, Ut θ φ (Ψ (η, Xs (Sn ρ) θ φ)) = a := fun θ hθ φ => by
      funext k i
      have e := congrFun (hc k i) (θ, φ)
      have hm : ((θ, φ) : ℝ × ℝ) ∈ {x : ℝ × ℝ | x.1 ∈ Ioo 0 π} := hθ
      rw [indicator_of_mem hm, indicator_of_mem hm] at e
      exact e
    have f : ∀ M : M2c, M 0 0 = 0 → M 1 1 = 0 → nab ((M 0 1 - M 1 0) / 2) (-(M 0 1 + M 1 0) / 2) = M := fun M h0 h1 => by
      unfold nab
      ext i j
      fin_cases i <;> fin_cases j
      · exact h0.symm
      · show (M 0 1 - M 1 0) / 2 - -(M 0 1 + M 1 0) / 2 = M 0 1
        ring
      · show -((M 0 1 - M 1 0) / 2) - -(M 0 1 + M 1 0) / 2 = M 1 0
        ring
      · exact h1.symm
    have z1 : ∀ i, a 0 i 1 = 0 := fun i => Pi.single_eq_of_ne (by decide) _
    have z2 : ∀ i, a 1 i 0 = 0 := fun i => Pi.single_eq_of_ne (by decide) _
    have g1 := f (Ji a).1 (by show -(Complex.I * (a 0 0 1 + a 0 1 1)) / 2 = 0; rw [z1, z1]; simp) (by show (a 1 0 0 - a 1 1 0) / 2 = 0; rw [z2, z2]; simp)
    have g2 := f (Ji a).2 (by show (a 0 1 1 - a 0 0 1) / 2 = 0; rw [z1, z1]; simp) (by show Complex.I * (a 1 0 0 + a 1 1 0) / 2 = 0; rw [z2, z2]; simp)
    refine ⟨((Ji a).1 0 1 - (Ji a).1 1 0) / 2, -((Ji a).1 0 1 + (Ji a).1 1 0) / 2, ((Ji a).2 0 1 - (Ji a).2 1 0) / 2, -((Ji a).2 0 1 + (Ji a).2 1 0) / 2,
      fun θ hθ φ => (Ut_bijective θ φ).1 ((ha θ hθ φ).trans ?_)⟩
    rw [Ut_md θ φ s0, g1, g2]
    exact (J_Ji a).symm
  · rintro ⟨α₁, β₁, α₂, β₂, h⟩ k i
    refine (zm_const k _).2 ⟨J (nab α₁ β₁, nab α₂ β₂) k i k, ?_⟩
    refine indicator_congr fun z hz => ?_
    obtain ⟨θ, φ⟩ := z
    show UF Sn Ψ ((η, ρ), (θ, φ)) k i = _
    rw [U, h θ hz φ, Ut_md θ φ s0]
    funext s
    fin_cases k <;> fin_cases i <;> fin_cases s <;> simp [J, nab]

theorem xv22_sphere_modes_nonempty : hyp% xv22_sphere_modes := ⟨1, ⟨one_pos, by linarith [pi_gt_three]⟩, 0, fun z => md 1 0 0 1 z.2, trivial⟩

end CFT.NeckDirac

