/-
  X.10-B の見出し：球面 Sⁿ の形の揺らぎの二次の項。

  単位球面 Sⁿ ⊂ ℝ^{n+1}（n ≥ 3）を k 次の斉次調和関数 f で法線の方向に変形する（X_ε(ω) = (1 + εf(ω))ω）。
  1. 一次では計量の共形な変化：d/dε|₀ g_ε = 2f·g₀
  2. −Δ_S f = k(k + n − 1) f（大円に沿う二階微分の和で書く）
  3. 共形の方向の第二変分の係数は λ_k − n = (k − 1)(k + n)。汎関数は二つ：
     * 宇宙項つきの作用 ∫(R − 2Λ)√g、2Λ = (n−1)(n−2)：すべての k ≥ 0
     * 体積で規格化した山辺の汎関数：k ≥ 1
  4. k = 0 は −n（宇宙項つきの作用。体積で規格化した汎関数は半径を変えても変わらず、0）、k = 1 は 0（平行移動・
     共形 Killing）、k = 2 は n + 2（楕円体）、S⁹ では 11
  5. k = 2 の空間は S⁹ で 54 次元。二次の項は c·tr(A²) で方向を選ばない。SO(N) の対称性だけからもこの形に限る。
  共形な計量 w^{4/(n−2)}g₀ の上の ∫R√g を ∫(a|∇w|² + n(n−1)w²) と書くこと（共形変換でのスカラー曲率の式）は、
  汎関数の定義（`yamNum`・`ehLam`・`yamabe`）に入っている。
-/
import CFT.Unification.SphereRadialDeformation
import CFT.Unification.SphereIsotropy

namespace CFT.SphereVar -- X.10-B の見出し。

open Finset

/-- 曲線 F(t) の t = 0 での 1 階微分が 0、2 階微分が c（定義） -/
def SecondVar (F : ℝ → ℝ) (c : ℝ) : Prop := HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) c 0

section

variable {n : ℕ}

/-- 定理（中）：大円に沿う二階微分の和で書いた固有値 k(k + n − 1) -/
theorem harm_eigen_geodesic {k : ℕ} {f : V (n + 1) → ℝ} (hf : Harm k f) {ω : V (n + 1)} (hω : ‖ω‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ) :
    ∑ i, deriv (deriv fun s : ℝ => f (Real.cos s • ω + Real.sin s • (b i : V (n + 1)))) 0
      = -((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) * f ω := by
  rw [← sphLap_eq_geodesic hf.smooth hω b, hf.eigen]
  push_cast
  ring

/-- 補題（軽）：固有値の形 -/
theorem harm_eigen' {k : ℕ} {f : V (n + 1) → ℝ} (hf : Harm k f) (x : V (n + 1)) :
    sphLap f x = -((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) * f x := by
  rw [hf.eigen]
  push_cast
  ring

/-- 定理（中）：k ≥ 1、n ≥ 1 なら球面の上の平均は 0 -/
theorem harm_mean_zero {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {f : V (n + 1) → ℝ} (hf : Harm k f) : sint f = 0 := by
  have h := sint_sphLap hf.smooth
  have h1 : sint (sphLap f) = -((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) * sint f := by
    rw [← sint_cmul]
    exact sint_congr fun x _ => harm_eigen' hf x
  rw [h1] at h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h2.ne')

/-- 定理（中）：∫|∇_S f|² = k(k + n − 1)∫f² -/
theorem harm_energy {k : ℕ} {f : V (n + 1) → ℝ} (hf : Harm k f) :
    sint (gradSq f) = (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) * sint fun x => f x ^ 2 := by
  have h1 : sint (fun x => f x * sphLap f x) = -((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) * sint fun x => f x ^ 2 := by
    rw [← sint_cmul]
    refine sint_congr fun x _ => ?_
    rw [harm_eigen' hf]
    ring
  rw [sint_ibp hf.smooth, h1]
  ring

/-- 定理（重）：宇宙項つきの作用の、共形の方向の第二変分（すべての k ≥ 0）。係数は λ_k − n。 -/
theorem ehLam_harm (hn : 3 ≤ n) {k : ℕ} {f : V (n + 1) → ℝ} (hf : Harm k f) (m : ℝ) :
    SecondVar (fun t => ehLam n (wCurve f m t))
      (2 * ya n * m ^ 2 * (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n) * sint fun x => f x ^ 2)) := by
  have h := ehLam_second hn hf.smooth m
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  rw [harm_energy hf]
  ring

/-- 定理（重）：体積で規格化した山辺の汎関数の第二変分（k ≥ 1）。係数は λ_k − n。 -/
theorem yamabe_harm (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k) {f : V (n + 1) → ℝ} (hf : Harm k f) (m : ℝ) :
    SecondVar (fun t => yamabe n (wCurve f m t))
      (2 * ya n * m ^ 2 * vol (n + 1) ^ (-(2 / yp n))
        * (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n) * sint fun x => f x ^ 2)) := by
  have h := yamabe_second hn hf.smooth (harm_mean_zero hk (by omega) hf) m
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  rw [harm_energy hf]
  ring

/-- 定理（中）：対称でトレースのない A の二次形式の二乗の積分は tr(A²) だけで決まる -/
theorem sint_quad_sq' {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.transpose = A) (ht : A.trace = 0) :
    (sint fun x => quad A x ^ 2) = 2 * vol (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (A * A).trace := by
  have h := sint_quad_sq hA ht
  push_cast at h
  have h1 : ((n : ℝ) + 1) * ((n : ℝ) + 3) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  linear_combination h

/-- 補題（軽）：a > 0 -/
theorem ya_pos (hn : 3 ≤ n) : 0 < ya n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ya
  exact div_pos (by linarith) (by linarith)

/-- X.10-B の見出し（組立て定理、すべての n ≥ 3）。外部の定理は仮定に入れない。
    (1) 法線の方向の変形は一次では共形な変化。(2) 固有値 k(k + n − 1)。(3) 第二変分の係数は λ_k − n = (k−1)(k+n)
    （宇宙項つきの作用で k ≥ 0、規格化した山辺の汎関数で k ≥ 1）、a > 0・Vol > 0 で、f が 0 でなければ ∫f² > 0。
    (4) k = 0 は −n（規格化した汎関数は半径によらない）。(5) k = 1 は 0 で、f = ⟨c,ω⟩ は平行移動・共形 Killing。
    (6) k = 2 は n + 2 で、f = ⟨ω,Aω⟩ は楕円体、二次の項は c·tr(A²)。(7) どの k にも 0 でない例がある。 -/
theorem x10b_headline (n : ℕ) (hn : 3 ≤ n) :
    -- (1) 一次では共形な変化
    (∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f → ∀ ω u v : V (n + 1), ‖ω‖ = 1 → ip ω u = 0 → ip ω v = 0 →
      HasDerivAt (fun ε => radMap f ε ω) (f ω • ω) 0
      ∧ (∀ ε, indMetric f ε ω u v = (1 + ε * f ω) ^ 2 * ip u v + ε ^ 2 * (fderiv ℝ f ω u * fderiv ℝ f ω v))
      ∧ HasDerivAt (fun ε => indMetric f ε ω u v) (2 * f ω * ip u v) 0)
    -- (2) 固有値
    ∧ (∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f → ∀ ω : V (n + 1), ‖ω‖ = 1 →
      ∀ b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ ω)ᗮ,
        ∑ i, deriv (deriv fun s : ℝ => f (Real.cos s • ω + Real.sin s • (b i : V (n + 1)))) 0
          = -((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1)) * f ω)
    -- (3) 第二変分
    ∧ (∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f → ∀ m : ℝ,
      SecondVar (fun t => ehLam n (wCurve f m t))
        (2 * ya n * m ^ 2 * (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n) * sint fun x => f x ^ 2))
      ∧ (1 ≤ k → SecondVar (fun t => yamabe n (wCurve f m t))
        (2 * ya n * m ^ 2 * vol (n + 1) ^ (-(2 / yp n))
          * (((k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n) * sint fun x => f x ^ 2)))
      ∧ ((∃ ω : V (n + 1), ‖ω‖ = 1 ∧ f ω ≠ 0) → 0 < sint fun x => f x ^ 2))
    ∧ (∀ k : ℕ, (k : ℝ) * ((k : ℝ) + (n : ℝ) - 1) - n = ((k : ℝ) - 1) * ((k : ℝ) + n))
    ∧ 0 < ya n ∧ 0 < vol (n + 1)
    -- (4) k = 0
    ∧ ((((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + (n : ℝ) - 1) - n = -n)
      ∧ (∀ f : V (n + 1) → ℝ, Harm 0 f ↔ ∃ c : ℝ, f = fun _ => c)
      ∧ ∀ u : ℝ, 0 < u → yamabe n (fun _ => u) = yamabe n (fun _ => 1))
    -- (5) k = 1
    ∧ ((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (n : ℝ) - 1) - n = 0)
      ∧ (∀ f : V (n + 1) → ℝ, Harm 1 f ↔ ∃ c : V (n + 1), f = ip c)
      ∧ ∀ c ω : V (n + 1), ‖ω‖ = 1 →
        (∀ ε : ℝ, ε ^ 2 * ‖c‖ ^ 2 ≤ 1 → ‖transRad c ω ε • ω - ε • c‖ = 1)
        ∧ transRad c ω 0 = 1 ∧ HasDerivAt (transRad c ω) (ip c ω) 0
        ∧ ∀ u v : V (n + 1), ip ω u = 0 → ip ω v = 0 → ip ω (ckv c ω) = 0
          ∧ ip (fderiv ℝ (ckv c) ω u) v + ip u (fderiv ℝ (ckv c) ω v) = -(2 * ip c ω * ip u v))
    -- (6) k = 2
    ∧ ((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + (n : ℝ) - 1) - n = n + 2)
      ∧ (∀ f : V (n + 1) → ℝ, Harm 2 f ↔
        ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, A.transpose = A ∧ A.trace = 0 ∧ f = quad A)
      ∧ ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, A.transpose = A → A.trace = 0 →
        (∀ ω : V (n + 1), ‖ω‖ = 1 →
          (∀ ε : ℝ, 0 < 1 - 2 * ε * quad A ω →
            ip ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω) ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω)
              - 2 * ε * quad A ((Real.sqrt (1 - 2 * ε * quad A ω))⁻¹ • ω) = 1)
          ∧ HasDerivAt (fun ε : ℝ => (Real.sqrt (1 - 2 * ε * quad A ω))⁻¹) (quad A ω) 0)
        ∧ ∀ m : ℝ,
          SecondVar (fun t => ehLam n (wCurve (quad A) m t))
            (2 * ya n * m ^ 2 * (((n : ℝ) + 2)
              * (2 * vol (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (A * A).trace)))
          ∧ SecondVar (fun t => yamabe n (wCurve (quad A) m t))
            (2 * ya n * m ^ 2 * vol (n + 1) ^ (-(2 / yp n)) * (((n : ℝ) + 2)
              * (2 * vol (n + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) * (A * A).trace))))
    -- (7) 空虚でない
    ∧ (∀ k : ℕ, ∃ f : V (n + 1) → ℝ, Harm k f ∧ 0 < sint fun x => f x ^ 2) := by
  have hc2 : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + (n : ℝ) - 1) - n = n + 2 := by
    push_cast
    ring
  have hpos : ∀ (k : ℕ) (f : V (n + 1) → ℝ), Harm k f → (∃ ω : V (n + 1), ‖ω‖ = 1 ∧ f ω ≠ 0) →
      0 < sint fun x => f x ^ 2 := fun k f hf ⟨_, h1, h2⟩ => sint_sq_pos hf.smooth.continuous hf.homog h1 h2
  refine ⟨?_, ?_, ?_, ?_, ya_pos hn, vol_pos (by omega), ⟨?_, harm0_iff, ?_⟩, ⟨?_, harm1_iff, ?_⟩,
    ⟨hc2, harm2_iff, ?_⟩, ?_⟩
  · intro k f hf ω u v hω hu hv
    have hd := hf.smooth.differentiable (by norm_num)
    exact ⟨radMap_normal f ω 0, fun ε => indMetric_eq hd ε hω hu hv, hasDerivAt_indMetric hd hω hu hv⟩
  · intro k f hf ω hω b
    exact harm_eigen_geodesic hf hω b
  · intro k f hf m
    exact ⟨ehLam_harm hn hf m, fun hk => yamabe_harm hn hk hf m, hpos k f hf⟩
  · intro k
    ring
  · push_cast
    ring
  · intro u hu
    rw [yamabe_const hn hu, yamabe_const hn one_pos]
  · push_cast
    ring
  · intro c ω hω
    obtain ⟨h1, h2, h3⟩ := translated_sphere c hω
    exact ⟨h1, h2, h3, fun u v hu hv => conformal_killing c hω hu hv⟩
  · intro A hA ht
    refine ⟨fun ω hω => ellipsoid_radius A hω, fun m => ⟨?_, ?_⟩⟩
    · have h := ehLam_harm hn (harm_quad ht) m
      rw [hc2, sint_quad_sq' hA ht] at h
      exact h
    · have h := yamabe_harm hn (by norm_num) (harm_quad ht) m
      rw [hc2, sint_quad_sq' hA ht] at h
      exact h
  · intro k
    obtain ⟨f, hf, h⟩ := exists_harm (N := n + 1) (by omega) k
    exact ⟨f, hf, hpos k f hf h⟩

/-- X.10-B の S⁹ の部分（組立て定理）。2 次の斉次調和関数の空間は 54 次元で、0 でないどの元 f でも二次の項の係数は
    同じ 11 である。係数が共通になる理由は SO(10) の対称性：作用は回転で不変で、54 次元の空間の上の SO(10) で不変な
    双線形形式は、対角の上で c·tr(A²) の形に限る。 -/
theorem x10b_S9 :
    Module.finrank ℝ ↥(harm2 10) = 54
    ∧ (∀ f ∈ harm2 10, ∀ m : ℝ,
      SecondVar (fun t => ehLam 9 (wCurve f m t)) (2 * ya 9 * m ^ 2 * (11 * sint fun x => f x ^ 2))
      ∧ SecondVar (fun t => yamabe 9 (wCurve f m t))
        (2 * ya 9 * m ^ 2 * vol 10 ^ (-(2 / yp 9)) * (11 * sint fun x => f x ^ 2)))
    ∧ (∀ (R : V 10 ≃ₗᵢ[ℝ] V 10) (w : V 10 → ℝ),
      ehLam 9 (fun y => w (R y)) = ehLam 9 w ∧ yamabe 9 (fun y => w (R y)) = yamabe 9 w)
    ∧ (∀ R : Matrix (Fin 10) (Fin 10) ℝ, R * R.transpose = 1 → ∀ A A' : Matrix (Fin 10) (Fin 10) ℝ,
      hessB 10 (R * A * R.transpose) (R * A' * R.transpose) = hessB 10 A A')
    ∧ (∀ B : Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] Matrix (Fin 10) (Fin 10) ℝ →ₗ[ℝ] ℝ,
      (∀ R : Matrix (Fin 10) (Fin 10) ℝ, R * R.transpose = 1 → R.det = 1 →
        ∀ A A' : Matrix (Fin 10) (Fin 10) ℝ, A.transpose = A → A.trace = 0 → A'.transpose = A' → A'.trace = 0 →
          B (R * A * R.transpose) (R * A' * R.transpose) = B A A') →
      ∃ c : ℝ, ∀ A : Matrix (Fin 10) (Fin 10) ℝ, A.transpose = A → A.trace = 0 → B A A = c * (A * A).trace) := by
  have hc : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + ((9 : ℕ) : ℝ) - 1) - ((9 : ℕ) : ℝ) = 11 := by norm_num
  refine ⟨finrank_harm2_ten, ?_, fun R w => ⟨ehLam_rot (n := 9) R w, yamabe_rot (n := 9) R w⟩,
    fun R hR A A' => hess_invariant hR A A', fun B hB => so_invariant_form (by norm_num) B hB⟩
  intro f hf m
  have hf2 : Harm 2 f := (mem_harm2 f).mp hf
  have h1 := ehLam_harm (n := 9) (by norm_num) hf2 m
  have h2 := yamabe_harm (n := 9) (by norm_num) (by norm_num) hf2 m
  rw [hc] at h1 h2
  exact ⟨h1, h2⟩

end

end CFT.SphereVar
