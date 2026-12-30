/-
  XI.7-B の 2 段目:Prasad–Sommerfield 解を ℝ³ の場として書く(中心でも滑らか)

  r² = ρ(x) = x₀² + x₁² + x₂²、T(s) = Σ sⁿ/(2n+1)!、E_3(s) = Σ sⁿ/(2n+3)! として
    P(s) = E_3/T、Q(s) = 2T'/T
    ゲージ場 A_i^a = Σ_j ε_{aij} x_j P(r²)、Higgs 場 φ^a = x_a Q(r²)
  r > 0 では P(r²) = (1 − W(r))/r²、r Q(r²) = h(r) で、W = r/sinh r、h = coth r − 1/r(1 段目)。

  定理:
    * gauA_contDiff, higgs_contDiff:場は原点も含めて ℝ³ 全体で C^∞
    * proP_eq, proQ_eq:W と h との関係
    * id1, id2:動径関数の恒等式(s ≥ 0)
    * covD_eq, magB_eq:Dφ と B の具体的な形
    * bogomolny:B_i^a = −(D_i φ)^a が ℝ³ のすべての点で成り立つ
        F_ij^a = ∂_i A_j^a − ∂_j A_i^a + ε_abc A_i^b A_j^c、B_i = (1/2) ε_ijk F_jk、
        (D_i φ)^a = ∂_i φ^a + ε_abc A_i^b φ^c
      (φ を −φ に変えれば B = +Dφ)

  断り:平坦な ℝ³、時間によらない場、Higgs のポテンシャルが 0(BPS の極限)、結合定数と Higgs の遠方の値は 1。
  2 階の場の方程式は次の段(MonopoleYangMills)。重力はまだ入っていない。
-/
import CFT.Quantum.MonopoleProfile
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CFT.PsMonopole

open Filter Topology Set
open scoped ContDiff

/-! ### 動径関数の恒等式 -/

theorem G_hasDerivAt (s : ℝ) :
    HasDerivAt (deriv (serE 1)) (deriv (deriv (serE 1)) s) s :=
  (T_deriv_contDiff.differentiable (by simp) s).hasDerivAt

theorem G_deriv_contDiff : ContDiff ℝ ∞ (deriv (deriv (serE 1))) :=
  ((contDiff_succ_iff_deriv (n := ∞)).mp T_deriv_contDiff).2.2

theorem E3_deriv_contDiff : ContDiff ℝ ∞ (deriv (serE 3)) :=
  ((contDiff_succ_iff_deriv (n := ∞)).mp (serE_contDiff 3)).2.2

/-- (T + 2sT')² − sT² = 1(cosh² − sinh² = 1) -/
theorem T_first {s : ℝ} (hs : 0 ≤ s) :
    (serE 1 s + 2 * s * deriv (serE 1) s) ^ 2 - s * serE 1 s ^ 2 = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, s = x ^ 2 := ⟨√s, (Real.sq_sqrt hs).symm⟩
  have h := Real.cosh_sq x
  rw [T_deriv_eq, sinh_eq] at h
  linear_combination h

/-- 4sT'' + 6T' = T(s > 0、sinh'' = sinh から) -/
theorem T_ode {s : ℝ} (hs : 0 < s) :
    4 * s * deriv (deriv (serE 1)) s + 6 * deriv (serE 1) s = serE 1 s := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ≠ 0 ∧ s = x ^ 2 :=
    ⟨√s, (Real.sqrt_pos.mpr hs).ne', (Real.sq_sqrt hs.le).symm⟩
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hG : HasDerivAt (fun y => deriv (serE 1) (y ^ 2))
      (deriv (deriv (serE 1)) (x ^ 2) * (2 * x)) x := 
    HasDerivAt.comp (h₂ := deriv (serE 1)) x (G_hasDerivAt (x ^ 2)) hp
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have h := (T_comp x).add ((hasDerivAt_id' x).mul (h2.mul hG))
  have h3 := h.congr_of_eventuallyEq (Eventually.of_forall T_deriv_eq)
  have h4 := (Real.hasDerivAt_cosh x).unique h3
  rw [sinh_eq] at h4
  have h5 : x * (4 * x ^ 2 * deriv (deriv (serE 1)) (x ^ 2) + 6 * deriv (serE 1) (x ^ 2)
      - serE 1 (x ^ 2)) = 0 := by linear_combination -h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd h6 hx
  · linarith

/-- P = E_3/T = (1 − W)/r² -/
noncomputable def proP (s : ℝ) : ℝ := serE 3 s / serE 1 s

/-- Q = 2T'/T = h/r -/
noncomputable def proQ (s : ℝ) : ℝ := 2 * deriv (serE 1) s / serE 1 s

/-- P の微分 -/
noncomputable def proP1 (s : ℝ) : ℝ :=
  (deriv (serE 3) s * serE 1 s - serE 3 s * deriv (serE 1) s) / serE 1 s ^ 2

/-- Q の微分 -/
noncomputable def proQ1 (s : ℝ) : ℝ :=
  (2 * deriv (deriv (serE 1)) s * serE 1 s - 2 * deriv (serE 1) s * deriv (serE 1) s)
    / serE 1 s ^ 2

theorem proP_hasDerivAt {s : ℝ} (hs : 0 ≤ s) : HasDerivAt proP (proP1 s) s :=
  (((serE_contDiff 3 (n := 1)).differentiable le_rfl s).hasDerivAt).div (T_hasDerivAt s)
    (T_pos hs).ne'

theorem proQ_hasDerivAt {s : ℝ} (hs : 0 ≤ s) : HasDerivAt proQ (proQ1 s) s :=
  ((G_hasDerivAt s).const_mul 2).div (T_hasDerivAt s) (T_pos hs).ne'

theorem T_eq (s : ℝ) : serE 1 s = 1 + s * serE 3 s := by
  have h := serE_shift 1 s
  have e1 : coE 1 0 = 1 := by simp [coE]
  rwa [e1] at h

/-- r > 0 では P(r²) = (1 − W)/r² -/
theorem proP_eq {r : ℝ} (hr : r ≠ 0) : proP (r ^ 2) = (1 - psW r) / r ^ 2 := by
  have h := T_sq_ne r
  have h2 := T_eq (r ^ 2)
  rw [proP, psW, div_eq_div_iff h (pow_ne_zero 2 hr), sub_mul, inv_mul_cancel₀ h]
  linear_combination -h2

/-- r Q(r²) = h -/
theorem proQ_eq (r : ℝ) : r * proQ (r ^ 2) = psh r := by
  rw [proQ, psh]; ring

/-- 2(P + sP') = (1 − sP)Q(W' = −Wh にあたる) -/
theorem id1 {s : ℝ} (hs : 0 ≤ s) :
    2 * (proP s + s * proP1 s) = (1 - s * proP s) * proQ s := by
  have h := (T_pos hs).ne'
  have hd := T_deriv_E3 s
  have e : 2 * (proP s + s * proP1 s) - (1 - s * proP s) * proQ s
      = 2 * (serE 3 s + s * deriv (serE 3) s - deriv (serE 1) s) / serE 1 s := by
    rw [proP, proP1, proQ]; field_simp; ring
  rw [← hd, sub_self, mul_zero, zero_div] at e
  linarith

/-- id2 の分子 -/
noncomputable def numN (s : ℝ) : ℝ :=
  2 * deriv (serE 3) s * serE 1 s + serE 3 s ^ 2 + 4 * deriv (deriv (serE 1)) s * serE 1 s
    - 4 * deriv (serE 1) s ^ 2

theorem numN_zero {s : ℝ} (hs : 0 ≤ s) : numN s = 0 := by
  have hpos : ∀ t : ℝ, 0 < t → numN t = 0 := by
    intro t ht
    have h1 := T_first ht.le
    have h2 := T_ode ht
    have h3 := T_deriv_E3 t
    have h4 := T_eq t
    have h5 : t ^ 2 * numN t = 0 := by
      unfold numN
      generalize serE 1 t = T at *
      generalize deriv (serE 1) t = G at *
      generalize deriv (deriv (serE 1)) t = G2 at *
      generalize serE 3 t = E at *
      generalize deriv (serE 3) t = E1 at *
      linear_combination (-1 : ℝ) * h1 + t * T * h2 - 2 * t * T * h3 + (T + 1 - t * E) * h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 (pow_ne_zero 2 ht.ne')
    · exact h6
  rcases hs.eq_or_lt with h0 | h0
  · subst h0
    have c1 := (serE_contDiff 1 (n := 1)).continuous
    have c3 := (serE_contDiff 3 (n := 1)).continuous
    have c1' := T_deriv_contDiff.continuous
    have c1'' := G_deriv_contDiff.continuous
    have c3' := E3_deriv_contDiff.continuous
    have hc : Continuous numN := by unfold numN; fun_prop
    have ht : Tendsto numN (𝓝[>] 0) (𝓝 (numN 0)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (hpos t ht').symm
  · exact hpos s h0

/-- 2P' + P² + 2Q' + PQ = 0(id1 と合わせると h' = (1 − W²)/r² にあたる) -/
theorem id2 {s : ℝ} (hs : 0 ≤ s) :
    2 * proP1 s + proP s ^ 2 + 2 * proQ1 s + proP s * proQ s = 0 := by
  have h := (T_pos hs).ne'
  have e : 2 * proP1 s + proP s ^ 2 + 2 * proQ1 s + proP s * proQ s
      = numN s / serE 1 s ^ 2 := by
    rw [proP, proP1, proQ, proQ1, numN]; field_simp; ring
  rw [e, numN_zero hs, zero_div]

/-! ### ℝ³ の場 -/

/-- 完全反対称の記号 ε_abc -/
def eps3 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- ρ = r² -/
def rsq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem rsq_nonneg (x : Fin 3 → ℝ) : 0 ≤ rsq x := by unfold rsq; positivity

/-- 基底ベクトル e_i -/
def ev (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem ev_apply (i j : Fin 3) : ev i j = if j = i then 1 else 0 := by simp [ev, Pi.single_apply]

/-- 偏微分 ∂_i f -/
noncomputable def pd (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (ev i)

/-- A_i^a = Σ_j ε_aij x_j P(r²) -/
noncomputable def gauA (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ := (∑ j, eps3 a i j * x j) * proP (rsq x)

/-- φ^a = x_a Q(r²) -/
noncomputable def higgs (a : Fin 3) (x : Fin 3 → ℝ) : ℝ := x a * proQ (rsq x)

/-- 場の強さ F_ij^a = ∂_i A_j^a − ∂_j A_i^a + ε_abc A_i^b A_j^c -/
noncomputable def fieldF (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (i j a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  pd i (A j a) x - pd j (A i a) x + ∑ b, ∑ c, eps3 a b c * A i b x * A j c x

/-- 磁場 B_i^a = (1/2) ε_ijk F_jk^a -/
noncomputable def magB (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * ∑ j, ∑ k, eps3 i j k * fieldF A j k a x

/-- 共変微分 (D_i φ)^a = ∂_i φ^a + ε_abc A_i^b φ^c -/
noncomputable def covD (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (φ : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  pd i (φ a) x + ∑ b, ∑ c, eps3 a b c * A i b x * φ c x

theorem rsq_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n rsq :=
  (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)).add ((contDiff_apply ℝ ℝ 2).pow 2)

theorem proP_smooth (x : Fin 3 → ℝ) : ContDiffAt ℝ ∞ (fun y => proP (rsq y)) x :=
  ((serE_contDiff 3).comp rsq_contDiff).contDiffAt.div
    ((serE_contDiff 1).comp rsq_contDiff).contDiffAt (T_pos (rsq_nonneg x)).ne'

theorem proQ_smooth (x : Fin 3 → ℝ) : ContDiffAt ℝ ∞ (fun y => proQ (rsq y)) x :=
  (contDiff_const.mul (T_deriv_contDiff.comp rsq_contDiff)).contDiffAt.div
    ((serE_contDiff 1).comp rsq_contDiff).contDiffAt (T_pos (rsq_nonneg x)).ne'

/-- ゲージ場は ℝ³ 全体で滑らか -/
theorem gauA_contDiff (i a : Fin 3) : ContDiff ℝ ∞ (gauA i a) := by
  have h : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => ∑ j, eps3 a i j * x j) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)
  exact h.mul (contDiff_iff_contDiffAt.mpr proP_smooth)

/-- Higgs 場は ℝ³ 全体で滑らか -/
theorem higgs_contDiff (a : Fin 3) : ContDiff ℝ ∞ (higgs a) := by
  have h : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => x a) := contDiff_apply ℝ ℝ a
  exact h.mul (contDiff_iff_contDiffAt.mpr proQ_smooth)

/-- 1 次式 Σ c_j x_j の、e_i の向きの直線に沿った微分 -/
theorem pd_line (i : Fin 3) (x : Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j, c j * (x + t • ev i) j) (c i) 0 := by
  have h : ∀ j, HasDerivAt (fun t : ℝ => c j * (x + t • ev i) j)
      (c j * ev i j) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => x j + t * ev i j)
        (1 * ev i j) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _
    rw [one_mul] at h1
    exact h1.const_mul (c j)
  have h2 := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => h j
  convert h2 using 1
  simp [ev_apply]

/-- 直線に沿った r² の微分 -/
theorem rsq_line (i : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => rsq (x + t • ev i)) (2 * x i) 0 := by
  have h : ∀ j, HasDerivAt (fun t : ℝ => (x + t • ev i) j)
      (ev i j) 0 := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => x j + t * ev i j)
        (1 * ev i j) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _
    rw [one_mul] at h1
    exact h1
  have h2 := (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)
  unfold rsq
  convert h2 using 1
  fin_cases i <;> simp [ev_apply]

/-- (1 次式)·F(r²) の偏微分 -/
theorem pd_rad {F : ℝ → ℝ} {F1 : ℝ} (c : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (hF : HasDerivAt F F1 (rsq x))
    (hd : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => (∑ j, c j * y j) * F (rsq y)) x) :
    pd i (fun y => (∑ j, c j * y j) * F (rsq y)) x
      = c i * F (rsq x) + (∑ j, c j * x j) * (F1 * (2 * x i)) := by
  have e0 : x + (0 : ℝ) • ev i = x := by simp
  have h1 := hd.hasFDerivAt.hasLineDerivAt (ev i)
  have h2 : HasDerivAt (fun t : ℝ => F (rsq (x + t • ev i))) (F1 * (2 * x i)) 0 := by
    refine HasDerivAt.comp (h₂ := F) 0 ?_ (rsq_line i x)
    rw [e0]; exact hF
  have h3 := (pd_line i x c).mul h2
  rw [e0] at h3
  exact HasDerivAt.unique h1 h3

theorem pd_gauA (k i a : Fin 3) (x : Fin 3 → ℝ) :
    pd k (gauA i a) x = eps3 a i k * proP (rsq x)
      + (∑ j, eps3 a i j * x j) * (proP1 (rsq x) * (2 * x k)) :=
  pd_rad (fun j => eps3 a i j) k x (proP_hasDerivAt (rsq_nonneg x))
    ((gauA_contDiff i a).differentiable (by simp) x)

theorem higgs_eq (a : Fin 3) :
    higgs a = fun y => (∑ j, ev a j * y j) * proQ (rsq y) := by
  funext y; simp [higgs, ev_apply]

theorem pd_higgs (k a : Fin 3) (x : Fin 3 → ℝ) :
    pd k (higgs a) x = ev a k * proQ (rsq x)
      + x a * (proQ1 (rsq x) * (2 * x k)) := by
  have hd := (higgs_contDiff a).differentiable (by simp) x
  rw [higgs_eq] at hd ⊢
  rw [pd_rad _ k x (proQ_hasDerivAt (rsq_nonneg x)) hd]
  simp [ev_apply]

/-- (D_i φ)^a = δ_ia (1 − r²P)Q + x_i x_a (2Q' + PQ) -/
theorem covD_eq (i a : Fin 3) (x : Fin 3 → ℝ) :
    covD gauA higgs i a x = ev a i
        * ((1 - rsq x * proP (rsq x)) * proQ (rsq x))
      + x i * x a * (2 * proQ1 (rsq x) + proP (rsq x) * proQ (rsq x)) := by
  unfold covD
  rw [pd_higgs]
  simp only [gauA, higgs]
  generalize proP (rsq x) = P
  generalize proQ (rsq x) = Q
  generalize proQ1 (rsq x) = Q1
  unfold rsq
  fin_cases i <;> fin_cases a <;> simp [eps3, ev_apply, Fin.sum_univ_three] <;> ring

/-- B_i^a = −δ_ia · 2(P + r²P') + x_i x_a (2P' + P²) -/
theorem magB_eq (i a : Fin 3) (x : Fin 3 → ℝ) :
    magB gauA i a x = -(ev a i
        * (2 * (proP (rsq x) + rsq x * proP1 (rsq x))))
      + x i * x a * (2 * proP1 (rsq x) + proP (rsq x) ^ 2) := by
  unfold magB fieldF
  simp only [pd_gauA]
  simp only [gauA]
  generalize proP (rsq x) = P
  generalize proP1 (rsq x) = P1
  unfold rsq
  fin_cases i <;> fin_cases a <;> simp [eps3, ev_apply, Fin.sum_univ_three] <;> ring

/-- Bogomolny の方程式 B = −Dφ(ℝ³ のすべての点) -/
theorem bogomolny (i a : Fin 3) (x : Fin 3 → ℝ) :
    magB gauA i a x = -covD gauA higgs i a x := by
  have h1 := id1 (rsq_nonneg x)
  have h2 := id2 (rsq_nonneg x)
  rw [magB_eq, covD_eq]
  linear_combination -ev a i * h1 + x i * x a * h2

end CFT.PsMonopole
