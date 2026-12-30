/-
  XV.13 の部品（B）：場の Fourier 係数を足しあわせると、拘束のモード T_n になること。

  正準交換関係 `Can` と、真空の選び方（大きい番号の j, k, w がどの v でも 0 になる）から `Grav` が出る（`grav_of_can`）。
  J = P_ρ − σX′、K = P_X − σρ′、C = (P_φ + σφ′)/√2 の係数を J_n, K_n, C_n とすると、どの v でも
    ħT_n v = 2π{Σ_l :−½J_{n−l}K_l: + Σ_l :½C_{n−l}C_l: − (σ/2)((J′)_n + α(K′)_n)} v + ħ s δ_{n,0} v
  が成り立つ（`assembly`）。右辺の { } は、点ごとの拘束 (ΛH + σH_x)/2（αρ″ の補正を足したもの）の U を除いた部分（`CanM.split`）の係数で、
  :…: は番号の大きいほうを右に置く順序。s は L_0 の定数。
  したがって、場から作った拘束は中心電荷 3 − 24πα/ħ の Virasoro 代数をみたす（`field_central`）。
  範囲：Fourier 係数についての等式。U は `VertexWeight`・`UCommute` で扱う。
-/
import CFT.Quantum.CanonicalModes

set_option maxHeartbeats 1000000

namespace CFT.ConA -- 再+

open Function CFT.Vir CFT.GravC CFT.CanM

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- 番号の大きいほうを右に置いた積（定義） -/
def No2 (X Y : ℤ → Module.End ℂ V) (r l : ℤ) : Module.End ℂ V := if r ≤ l then X r * Y l else Y l * X r

theorem No2_fin {X Y : ℤ → Module.End ℂ V} (hX : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → X l v = 0)
    (hY : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → Y l v = 0) (n : ℤ) (v : V) : (support fun l => No2 X Y (n - l) l v).Finite := by
  obtain ⟨N, hN⟩ := hX v
  obtain ⟨M, hM⟩ := hY v
  refine (Set.finite_Ioo (n - max N M) (max N M)).subset fun l hl => ?_
  by_contra hc
  apply hl
  have hc' : ¬(n - max N M < l ∧ l < max N M) := hc
  show No2 X Y (n - l) l v = 0
  unfold No2
  by_cases hp : n - l ≤ l
  · rw [if_pos hp, LinearMap.mul_apply, hM l (by omega), map_zero]
  · rw [if_neg hp, LinearMap.mul_apply, hN (n - l) (by omega), map_zero]

theorem NoJK_eq {j k w : ℤ → Module.End ℂ V} (h : Grav j k w) (r l : ℤ) :
    NoJK j k r l = (1 / 2 : ℂ) • (No2 j k r l + No2 j k l r) := by
  unfold NoJK No2
  rcases lt_trichotomy r l with hp | hp | hp
  · rw [if_pos hp.le, if_pos hp.le, if_neg (by omega)]
  · subst hp
    rw [if_pos le_rfl, if_pos le_rfl, h.kj r r]
    have : (if r + r = 0 then (r : ℂ) else 0) = 0 := by
      by_cases h0 : r + r = 0
      · have : r = 0 := by omega
        rw [this]; simp
      · rw [if_neg h0]
    rw [this, zero_smul, add_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_pos hp.le]
    congr 1
    exact add_comm _ _

/-- Σ:jk: の二つの書き方は同じ -/
theorem sum_jk {j k w : ℤ → Module.End ℂ V} (h : Grav j k w) (n : ℤ) (v : V) :
    ∑ᶠ l, NoJK j k (n - l) l v = ∑ᶠ l, No2 j k (n - l) l v := by
  have f1 := No2_fin h.finj h.fink n v
  have e2 : ∑ᶠ l, No2 j k l (n - l) v = ∑ᶠ l, No2 j k (n - l) l v := by
    rw [← finsum_comp_equiv (Equiv.subLeft n) (f := fun l => No2 j k (n - l) l v)]
    refine finsum_congr fun l => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have f2 : (support fun l => No2 j k l (n - l) v).Finite := by
    refine (f1.preimage (f := fun l => n - l) (fun x _ y _ hxy => by
      have : n - x = n - y := hxy
      omega)).subset fun l hl => ?_
    show No2 j k (n - (n - l)) (n - l) v ≠ 0
    rw [sub_sub_cancel]
    exact hl
  have pt : ∀ l, NoJK j k (n - l) l v = (1 / 2 : ℂ) • (No2 j k (n - l) l v + No2 j k l (n - l) v) := fun l => by
    rw [NoJK_eq h]; rfl
  rw [finsum_congr pt, ← smul_finsum' _ ((f1.union f2).subset (support_add _ _)), finsum_add_distrib f1 f2, e2]
  module

variable {hb : ℂ} {P d : Fin 3 → ℤ → Module.End ℂ V}

/-- 真空の選び方をみたす正準交換関係から、`Grav` が出る -/
theorem grav_of_can (h : Can hb P d) {lam mu nu : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (f1 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → jj P d lam σ l v = 0) (f2 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → kk P d mu σ l v = 0)
    (f3 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → ww P d nu σ l v = 0) : Grav (jj P d lam σ) (kk P d mu σ) (ww P d nu σ) :=
  ⟨jj_can h lam σ σ, kk_can h mu σ σ, jk_can h hh hl hσ, jw_can h lam nu σ σ, kw_can h mu nu σ σ, f1, f2, ww_can h hh hn hσ, f3⟩

/-- 係数を c 倍、c' 倍した積の順序 -/
theorem No2_smul (X Y : ℤ → Module.End ℂ V) (c c' : ℂ) (r l : ℤ) :
    No2 (fun n => c • X n) (fun n => c' • Y n) r l = (c * c') • No2 X Y r l := by
  unfold No2
  split_ifs
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c c']

theorem No_No2 (a : ℤ → Module.End ℂ V) (r l : ℤ) : No a r l = No2 a a r l := rfl

/-- XV.13 の部品：場の係数を足しあわせたものが、拘束のモード T_n である。
    J_n = λj_n、K_n = −μk_n、C_n = νw_n は、`CanM.lc` で定めた場の係数（`coef_J` など） -/
theorem assembly {lam mu nu al : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi) (hn : nu * nu = hb / (2 * Real.pi)) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {j k w : ℤ → Module.End ℂ V} (g : Grav j k w) (s : ℂ) (n : ℤ) (v : V) :
    hb • T g (Complex.I * Real.pi * lam / hb) (-(Complex.I * Real.pi * al * mu / hb)) s n v
      = (2 * Real.pi : ℂ) • ((-(1 / 2) : ℂ) • ∑ᶠ l, No2 (fun i => lam • j i) (fun i => (-mu) • k i) (n - l) l v
          + (1 / 2 : ℂ) • ∑ᶠ l, No2 (fun i => nu • w i) (fun i => nu • w i) (n - l) l v
          + (-(σ / 2) : ℂ) • ((-(Complex.I * σ * n)) • (lam • j n) + al • ((-(Complex.I * σ * n)) • ((-mu) • k n))) v)
        + (hb * (if n = 0 then s else 0)) • v := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e1 := L_lightcone g n v
  rw [sum_jk g] at e1
  have e2 := L_apply g.ww n v
  have m1 := LinearMap.congr_fun (mode_lin (hb := hb) (lam := lam) (mu := mu) (al := al) hh hσ n (j n) (k n)) v
  simp only [No2_smul, LinearMap.smul_apply] at *
  rw [← smul_finsum' _ (No2_fin g.finj g.fink n v), ← smul_finsum' _ (No2_fin g.ww.fin g.ww.fin n v)]
  have c1 : (2 * Real.pi : ℂ) * (-(1 / 2) * (lam * -mu)) = hb := by
    have : (2 * Real.pi : ℂ) * (-(1 / 2) * (lam * -mu)) = Real.pi * (lam * mu) := by ring
    rw [this, hl, mul_div_cancel₀ _ hpi]
  have c2 : (2 * Real.pi : ℂ) * (1 / 2 * (nu * nu)) = hb * (1 / 2) := by
    rw [hn]
    have : (2 * Real.pi : ℂ) * (1 / 2 * (hb / (2 * Real.pi))) = 1 / 2 * (2 * Real.pi * (hb / (2 * Real.pi))) := by ring
    rw [this, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hpi)]
    ring
  have t1 : ∀ x : V, (2 * Real.pi : ℂ) • ((-(1 / 2) : ℂ) • ((lam * -mu) • x)) = hb • x := fun x => by
    rw [smul_smul, smul_smul, ← c1]; congr 1; ring
  have t2 : ∀ x : V, (2 * Real.pi : ℂ) • ((1 / 2 : ℂ) • ((nu * nu) • x)) = (hb * (1 / 2)) • x := fun x => by
    rw [smul_smul, smul_smul, ← c2]; congr 1; ring
  rw [smul_add, smul_add, m1, t1, t2]
  unfold T
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, e1, e2]
  have e3 : ∑ᶠ l, No2 w w (n - l) l v = ∑ᶠ l, No w (n - l) l v := rfl
  rw [e3]
  simp only [LinearMap.smul_apply, LinearMap.one_apply]
  module

theorem coef_J {lam : ℂ} (h : lam ≠ 0) (σ n : ℤ) : lam • jj P d lam σ n = lc P d 1 0 σ (-σ) n := by
  unfold jj; rw [smul_smul, mul_inv_cancel₀ h, one_smul]
theorem coef_K {mu : ℂ} (h : mu ≠ 0) (σ n : ℤ) : (-mu) • kk P d mu σ n = lc P d 0 1 σ (-σ) n := by
  unfold kk; rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ h, one_smul]
theorem coef_C {nu : ℂ} (h : nu ≠ 0) (σ n : ℤ) : nu • ww P d nu σ n = h2 • lc P d 2 2 σ σ n := by
  unfold ww; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- 場から作った拘束は、中心電荷 c = 3 − 24πα/ħ の Virasoro 代数をみたす -/
theorem field_central (h : Can hb P d) {lam mu nu al : ℂ} (hh : hb ≠ 0) (hl : lam * mu = hb / Real.pi)
    (hn : nu * nu = hb / (2 * Real.pi)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (f1 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → jj P d lam σ l v = 0) (f2 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → kk P d mu σ l v = 0)
    (f3 : ∀ v, ∃ N : ℤ, ∀ l, N ≤ l → ww P d nu σ l v = 0) (m n : ℤ) :
    let p := Complex.I * Real.pi * lam / hb
    let q := -(Complex.I * Real.pi * al * mu / hb)
    let T := T (grav_of_can h hh hl hn hσ f1 f2 f3) p q (-(p * q))
    T m * T n = T n * T m + ((m : ℂ) - n) • T (m + n)
      + (if m + n = 0 then (3 - 24 * Real.pi * al / hb) / 12 * ((m : ℂ) ^ 3 - m) else 0) • (1 : Module.End ℂ V) := by
  intro p q T
  have := gravity_central (grav_of_can h hh hl hn hσ f1 f2 f3) p q m n
  rwa [(central_alpha hh hl (al := al)).1] at this

end CFT.ConA
