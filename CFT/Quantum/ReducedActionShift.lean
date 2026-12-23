/-
  鍵 K1（IX.0・IX.10）：シフト β のある球対称な計量での、4 次元の作用の密度と縮約したラグランジアン。

    g = −N²dt² + A²(dx + β dt)² + R²(dθ² + sin²θ dφ²)、ゲージ場 A¹ = W dθ、A² = W sin θ dφ、A³ = cos θ dφ
  N, A, β（Lean では b）, R, W は (t, x) の C² 級の実関数。
  * 成分 g_tt = −N² + A²β²、g_tx = A²β、g_xx = A² の実際の偏微分から、`CFT.WarpedSphere` の公式で
    スカラー曲率を計算する（`scal4s_eq`）。逆計量とその微分も成分から計算する（`ginv_shift`、`dginv_realized`）。
  * √(−det g) = NAR² sin θ（`det_block`、`sqrt_det_shift`）、F² = 4h^ab W_aW_b/R² + 2(1 − W²)²/R⁴（`ymFsq_shift`）。
  * 各点で、密度 = sin θ/(16πG) · (𝓛 + ∂_tP_t + ∂_xP_x)（`dens4s_eq`）。𝓛 は 1 階微分だけのラグランジアン
      𝓛 = 2AN + (2NR′² + 4RN′R′)/A − (2A/N)u² − (4R/N)uv − 4ℓ²{NW′²/A − Aw²/N + NA(1 − W²)²/(2R²)}、
      u = Ṙ − βR′、v = Ȧ − (Aβ)′、w = Ẇ − βW′
    で、`CFT.S2.Lag` と同じ式である。P_t = 2(R²v + 2ARu)/N、P_x = −2(N′R² + 2NRR′)/A − βP_t。
  証明書（linear_combination の係数）は SymPy で作った。種類：定理。
  仮定：C² 級、N, A, R > 0、ℓ² = 4πG/g²。
-/
import CFT.Geometry.WarpedSphereCurvature
import CFT.Quantum.SphericalReductionIntegral

namespace CFT.ReducedAction

open Real Set Filter Topology MeasureTheory CFT.Classical CFT.DiagonalMetricCurvature CFT.DAlembert
  CFT.NeckIsometry CFT.YMAnsatz CFT.WarpedSphere

variable {U : Set (ℝ × ℝ)}

/-! ### 偏微分の部品 -/

/-- 補題（中）：g_tt の形 −n² + a²b² の偏微分 -/
theorem part_E0 {n a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hn : DifferentiableAt ℝ n p) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    pE (fun q => ((-(n q * n q)) + ((a q * a q) * (b q * b q)))) p = 2*pE a p*a p*b p^2 + 2*pE b p*a p^2*b p - 2*pE n p*n p ∧
    pC (fun q => ((-(n q * n q)) + ((a q * a q) * (b q * b q)))) p = 2*a p^2*b p*pC b p + 2*a p*b p^2*pC a p - 2*n p*pC n p := by
  have hd : DifferentiableAt ℝ (fun q => ((-(n q * n q)) + ((a q * a q) * (b q * b q)))) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique (((((line_pE hn).mul (line_pE hn)).neg).add (((line_pE ha).mul (line_pE ha)).mul ((line_pE hb).mul (line_pE hb)))).congr_deriv (by ring1))
  · exact (line_pC hd).unique (((((line_pC hn).mul (line_pC hn)).neg).add (((line_pC ha).mul (line_pC ha)).mul ((line_pC hb).mul (line_pC hb)))).congr_deriv (by ring1))

/-- 補題（中）：g_tx の形 a²b の偏微分 -/
theorem part_F0 {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    pE (fun q => ((a q * a q) * b q)) p = 2*pE a p*a p*b p + pE b p*a p^2 ∧
    pC (fun q => ((a q * a q) * b q)) p = a p^2*pC b p + 2*a p*b p*pC a p := by
  have hd : DifferentiableAt ℝ (fun q => ((a q * a q) * b q)) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique ((((line_pE ha).mul (line_pE ha)).mul (line_pE hb)).congr_deriv (by ring1))
  · exact (line_pC hd).unique ((((line_pC ha).mul (line_pC ha)).mul (line_pC hb)).congr_deriv (by ring1))

/-- 補題（中）：g_xx の形 a² の偏微分 -/
theorem part_H0 {a : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) :
    pE (fun q => (a q * a q)) p = 2*pE a p*a p ∧
    pC (fun q => (a q * a q)) p = 2*a p*pC a p := by
  have hd : DifferentiableAt ℝ (fun q => (a q * a q)) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique (((line_pE ha).mul (line_pE ha)).congr_deriv (by ring1))
  · exact (line_pC hd).unique (((line_pC ha).mul (line_pC ha)).congr_deriv (by ring1))

/-- 補題（中）：∂g_tt の形の偏微分 -/
theorem part_E1 {n a b n1 a1 b1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hn : DifferentiableAt ℝ n p) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hn1 : DifferentiableAt ℝ n1 p) (ha1 : DifferentiableAt ℝ a1 p) (hb1 : DifferentiableAt ℝ b1 p) :
    pE (fun q => ((-(2 * (n q * n1 q))) + (((2 * (a q * a1 q)) * (b q * b q)) + ((2 * (a q * a q)) * (b q * b1 q))))) p = 4*pE a p*a p*b p*b1 p + 2*pE a p*a1 p*b p^2 + 2*pE a1 p*a p*b p^2 + 2*pE b p*a p^2*b1 p + 4*pE b p*a p*a1 p*b p + 2*pE b1 p*a p^2*b p - 2*pE n p*n1 p - 2*pE n1 p*n p ∧
    pC (fun q => ((-(2 * (n q * n1 q))) + (((2 * (a q * a1 q)) * (b q * b q)) + ((2 * (a q * a q)) * (b q * b1 q))))) p = 2*a p^2*b p*pC b1 p + 2*a p^2*b1 p*pC b p + 4*a p*a1 p*b p*pC b p + 2*a p*b p^2*pC a1 p + 4*a p*b p*b1 p*pC a p + 2*a1 p*b p^2*pC a p - 2*n p*pC n1 p - 2*n1 p*pC n p := by
  have hd : DifferentiableAt ℝ (fun q => ((-(2 * (n q * n1 q))) + (((2 * (a q * a1 q)) * (b q * b q)) + ((2 * (a q * a q)) * (b q * b1 q))))) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique ((((((line_pE hn).mul (line_pE hn1)).const_mul 2).neg).add (((((line_pE ha).mul (line_pE ha1)).const_mul 2).mul ((line_pE hb).mul (line_pE hb))).add ((((line_pE ha).mul (line_pE ha)).const_mul 2).mul ((line_pE hb).mul (line_pE hb1))))).congr_deriv (by ring1))
  · exact (line_pC hd).unique ((((((line_pC hn).mul (line_pC hn1)).const_mul 2).neg).add (((((line_pC ha).mul (line_pC ha1)).const_mul 2).mul ((line_pC hb).mul (line_pC hb))).add ((((line_pC ha).mul (line_pC ha)).const_mul 2).mul ((line_pC hb).mul (line_pC hb1))))).congr_deriv (by ring1))

/-- 補題（中）：∂g_tx の形の偏微分 -/
theorem part_F1 {a b a1 b1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (ha1 : DifferentiableAt ℝ a1 p) (hb1 : DifferentiableAt ℝ b1 p) :
    pE (fun q => (((2 * (a q * a1 q)) * b q) + ((a q * a q) * b1 q))) p = 2*pE a p*a p*b1 p + 2*pE a p*a1 p*b p + 2*pE a1 p*a p*b p + 2*pE b p*a p*a1 p + pE b1 p*a p^2 ∧
    pC (fun q => (((2 * (a q * a1 q)) * b q) + ((a q * a q) * b1 q))) p = a p^2*pC b1 p + 2*a p*a1 p*pC b p + 2*a p*b p*pC a1 p + 2*a p*b1 p*pC a p + 2*a1 p*b p*pC a p := by
  have hd : DifferentiableAt ℝ (fun q => (((2 * (a q * a1 q)) * b q) + ((a q * a q) * b1 q))) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique ((((((line_pE ha).mul (line_pE ha1)).const_mul 2).mul (line_pE hb)).add (((line_pE ha).mul (line_pE ha)).mul (line_pE hb1))).congr_deriv (by ring1))
  · exact (line_pC hd).unique ((((((line_pC ha).mul (line_pC ha1)).const_mul 2).mul (line_pC hb)).add (((line_pC ha).mul (line_pC ha)).mul (line_pC hb1))).congr_deriv (by ring1))

/-- 補題（中）：∂g_xx の形の偏微分 -/
theorem part_H1 {a a1 : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (ha1 : DifferentiableAt ℝ a1 p) :
    pE (fun q => (2 * (a q * a1 q))) p = 2*pE a p*a1 p + 2*pE a1 p*a p ∧
    pC (fun q => (2 * (a q * a1 q))) p = 2*a p*pC a1 p + 2*a1 p*pC a p := by
  have hd : DifferentiableAt ℝ (fun q => (2 * (a q * a1 q))) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique ((((line_pE ha).mul (line_pE ha1)).const_mul 2).congr_deriv (by ring1))
  · exact (line_pC hd).unique ((((line_pC ha).mul (line_pC ha1)).const_mul 2).congr_deriv (by ring1))

/-- 補題（中）：流れの t 成分の形の偏微分 -/
theorem part_PT {r a b rdt rdx adt adx bdx j : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r p) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hrdt : DifferentiableAt ℝ rdt p) (hrdx : DifferentiableAt ℝ rdx p) (hadt : DifferentiableAt ℝ adt p) (hadx : DifferentiableAt ℝ adx p) (hbdx : DifferentiableAt ℝ bdx p) (hj : DifferentiableAt ℝ j p) :
    pE (fun q => ((2 * (((r q * r q) * ((adt q - (adx q * b q)) - (a q * bdx q))) + ((2 * (a q * r q)) * (rdt q - (b q * rdx q))))) * j q)) p = -4*pE a p*b p*j p*r p*rdx p - 2*pE a p*bdx p*j p*r p^2 + 4*pE a p*j p*r p*rdt p + 2*pE adt p*j p*r p^2 - 2*pE adx p*b p*j p*r p^2 - 4*pE b p*a p*j p*r p*rdx p - 2*pE b p*adx p*j p*r p^2 - 2*pE bdx p*a p*j p*r p^2 - 4*pE j p*a p*b p*r p*rdx p - 2*pE j p*a p*bdx p*r p^2 + 4*pE j p*a p*r p*rdt p + 2*pE j p*adt p*r p^2 - 2*pE j p*adx p*b p*r p^2 - 4*pE r p*a p*b p*j p*rdx p - 4*pE r p*a p*bdx p*j p*r p + 4*pE r p*a p*j p*rdt p + 4*pE r p*adt p*j p*r p - 4*pE r p*adx p*b p*j p*r p + 4*pE rdt p*a p*j p*r p - 4*pE rdx p*a p*b p*j p*r p ∧
    pC (fun q => ((2 * (((r q * r q) * ((adt q - (adx q * b q)) - (a q * bdx q))) + ((2 * (a q * r q)) * (rdt q - (b q * rdx q))))) * j q)) p = -4*a p*b p*j p*r p*pC rdx p - 4*a p*b p*j p*rdx p*pC r p - 4*a p*b p*r p*rdx p*pC j p - 4*a p*bdx p*j p*r p*pC r p - 2*a p*bdx p*r p^2*pC j p - 2*a p*j p*r p^2*pC bdx p - 4*a p*j p*r p*rdx p*pC b p + 4*a p*j p*r p*pC rdt p + 4*a p*j p*rdt p*pC r p + 4*a p*r p*rdt p*pC j p + 4*adt p*j p*r p*pC r p + 2*adt p*r p^2*pC j p - 4*adx p*b p*j p*r p*pC r p - 2*adx p*b p*r p^2*pC j p - 2*adx p*j p*r p^2*pC b p - 2*b p*j p*r p^2*pC adx p - 4*b p*j p*r p*rdx p*pC a p - 2*bdx p*j p*r p^2*pC a p + 2*j p*r p^2*pC adt p + 4*j p*r p*rdt p*pC a p := by
  have hd : DifferentiableAt ℝ (fun q => ((2 * (((r q * r q) * ((adt q - (adx q * b q)) - (a q * bdx q))) + ((2 * (a q * r q)) * (rdt q - (b q * rdx q))))) * j q)) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique (((((((line_pE hr).mul (line_pE hr)).mul (((line_pE hadt).sub ((line_pE hadx).mul (line_pE hb))).sub ((line_pE ha).mul (line_pE hbdx)))).add ((((line_pE ha).mul (line_pE hr)).const_mul 2).mul ((line_pE hrdt).sub ((line_pE hb).mul (line_pE hrdx))))).const_mul 2).mul (line_pE hj)).congr_deriv (by ring1))
  · exact (line_pC hd).unique (((((((line_pC hr).mul (line_pC hr)).mul (((line_pC hadt).sub ((line_pC hadx).mul (line_pC hb))).sub ((line_pC ha).mul (line_pC hbdx)))).add ((((line_pC ha).mul (line_pC hr)).const_mul 2).mul ((line_pC hrdt).sub ((line_pC hb).mul (line_pC hrdx))))).const_mul 2).mul (line_pC hj)).congr_deriv (by ring1))

/-- 補題（中）：流れの x 成分の形の偏微分 -/
theorem part_PX {n r ndx rdx k : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hn : DifferentiableAt ℝ n p) (hr : DifferentiableAt ℝ r p) (hndx : DifferentiableAt ℝ ndx p) (hrdx : DifferentiableAt ℝ rdx p) (hk : DifferentiableAt ℝ k p) :
    pE (fun q => (-((2 * ((ndx q * (r q * r q)) + ((2 * (n q * r q)) * rdx q))) * k q))) p = -4*pE k p*n p*r p*rdx p - 2*pE k p*ndx p*r p^2 - 4*pE n p*k p*r p*rdx p - 2*pE ndx p*k p*r p^2 - 4*pE r p*k p*n p*rdx p - 4*pE r p*k p*ndx p*r p - 4*pE rdx p*k p*n p*r p ∧
    pC (fun q => (-((2 * ((ndx q * (r q * r q)) + ((2 * (n q * r q)) * rdx q))) * k q))) p = -4*k p*n p*r p*pC rdx p - 4*k p*n p*rdx p*pC r p - 4*k p*ndx p*r p*pC r p - 2*k p*r p^2*pC ndx p - 4*k p*r p*rdx p*pC n p - 4*n p*r p*rdx p*pC k p - 2*ndx p*r p^2*pC k p := by
  have hd : DifferentiableAt ℝ (fun q => (-((2 * ((ndx q * (r q * r q)) + ((2 * (n q * r q)) * rdx q))) * k q))) p := by fun_prop
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique (((((((line_pE hndx).mul ((line_pE hr).mul (line_pE hr))).add ((((line_pE hn).mul (line_pE hr)).const_mul 2).mul (line_pE hrdx))).const_mul 2).mul (line_pE hk)).neg).congr_deriv (by ring1))
  · exact (line_pC hd).unique (((((((line_pC hndx).mul ((line_pC hr).mul (line_pC hr))).add ((((line_pC hn).mul (line_pC hr)).const_mul 2).mul (line_pC hrdx))).const_mul 2).mul (line_pC hk)).neg).congr_deriv (by ring1))

/-- 補題（中）：逆数の偏微分。仮定：f(p) ≠ 0 -/
theorem part_inv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) :
    pE (fun q => (f q)⁻¹) p = -((f p)⁻¹ ^ 2 * pE f p) ∧ pC (fun q => (f q)⁻¹) p = -((f p)⁻¹ ^ 2 * pC f p) := by
  have hd : DifferentiableAt ℝ (fun q => (f q)⁻¹) p := hf.inv h0
  obtain ⟨t, x⟩ := p
  constructor
  · exact (line_pE hd).unique (((line_pE hf).inv h0).congr_deriv (by ring1))
  · exact (line_pC hd).unique (((line_pC hf).inv h0).congr_deriv (by ring1))

/-! ### 2 次元の計量の jet -/

/-- 2 × 2 の対称な表（定義） -/
def sym2 (P Q S : ℝ) : Fin 2 → Fin 2 → ℝ := ![![P, Q], ![Q, S]]

/-- 2 次元の計量の jet（定義）：逆計量 P, Q, S、成分 E, F, H の 1 階・2 階の偏微分の値から作る。
    逆計量の微分は ∂_e h^ab = −h^ac h^bd ∂_e h_cd で置く（実際の偏微分に等しいことは `dginv_realized`） -/
noncomputable def mkJet2 (P Q S e0 f0 h0 e1 f1 h1 e00 f00 h00 e01 f01 h01 e11 f11 h11 : ℝ) :
    MetricJet 2 where
  ginv := sym2 P Q S
  dginv := fun e a b =>
    -(sym2 P Q S a 0 * sym2 P Q S b 0 * (![sym2 e0 f0 h0, sym2 e1 f1 h1] : Fin 2 → Fin 2 → Fin 2 → ℝ) e 0 0
      + sym2 P Q S a 0 * sym2 P Q S b 1 * (![sym2 e0 f0 h0, sym2 e1 f1 h1] : Fin 2 → Fin 2 → Fin 2 → ℝ) e 0 1
      + sym2 P Q S a 1 * sym2 P Q S b 0 * (![sym2 e0 f0 h0, sym2 e1 f1 h1] : Fin 2 → Fin 2 → Fin 2 → ℝ) e 1 0
      + sym2 P Q S a 1 * sym2 P Q S b 1 * (![sym2 e0 f0 h0, sym2 e1 f1 h1] : Fin 2 → Fin 2 → Fin 2 → ℝ) e 1 1)
  dg := ![sym2 e0 f0 h0, sym2 e1 f1 h1]
  ddg := ![![sym2 e00 f00 h00, sym2 e01 f01 h01], ![sym2 e01 f01 h01, sym2 e11 f11 h11]]
  dg_symm := by
    intro e a b
    fin_cases e <;> fin_cases a <;> fin_cases b <;> rfl
  ddg_symm := by
    intro e f a b
    fin_cases e <;> fin_cases f <;> fin_cases a <;> fin_cases b <;> rfl

/-- 計量 E dt² + 2F dt dx + H dx² の点 p での jet（定義）。成分の実際の偏微分を使う -/
noncomputable def jet2F (E F H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : MetricJet 2 :=
  mkJet2 (H p / (E p * H p - F p * F p)) (-(F p) / (E p * H p - F p * F p)) (E p / (E p * H p - F p * F p))
    (pE E p) (pE F p) (pE H p) (pC E p) (pC F p) (pC H p)
    (pE (pE E) p) (pE (pE F) p) (pE (pE H) p) (pE (pC E) p) (pE (pC F) p) (pE (pC H) p)
    (pC (pC E) p) (pC (pC F) p) (pC (pC H) p)

/-- 定理（中）：逆計量の成分 H/D, −F/D, E/D（D = EH − F²）を曲線に沿って微分したものは −h^ac h^bd ∂h_cd。
    仮定：D ≠ 0 -/
theorem dginv_realized {E F H : ℝ → ℝ} {e f h τ : ℝ} (hE : HasDerivAt E e τ) (hF : HasDerivAt F f τ)
    (hH : HasDerivAt H h τ) (hD : E τ * H τ - F τ * F τ ≠ 0) :
    let P := H τ / (E τ * H τ - F τ * F τ)
    let Q := -(F τ) / (E τ * H τ - F τ * F τ)
    let S := E τ / (E τ * H τ - F τ * F τ)
    HasDerivAt (fun σ => H σ / (E σ * H σ - F σ * F σ)) (-(P * P * e + P * Q * f + Q * P * f + Q * Q * h)) τ ∧
    HasDerivAt (fun σ => -(F σ) / (E σ * H σ - F σ * F σ)) (-(P * Q * e + P * S * f + Q * Q * f + Q * S * h)) τ ∧
    HasDerivAt (fun σ => E σ / (E σ * H σ - F σ * F σ)) (-(Q * Q * e + Q * S * f + S * Q * f + S * S * h)) τ := by
  intro P Q S
  have dD := (hE.mul hH).sub (hF.mul hF)
  have e2 : ∀ x : ℝ, x / (E τ * H τ - F τ * F τ) ^ 2
      = x * (E τ * H τ - F τ * F τ)⁻¹ * (E τ * H τ - F τ * F τ)⁻¹ := by
    intro x
    rw [div_eq_mul_inv, sq, mul_inv, mul_assoc]
  refine ⟨(hH.div dD hD).congr_deriv ?_, (hF.neg.div dD hD).congr_deriv ?_, (hE.div dD hD).congr_deriv ?_⟩
  · show (h * (E τ * H τ - F τ * F τ) - H τ * (e * H τ + E τ * h - (f * F τ + F τ * f))) / (E τ * H τ - F τ * F τ) ^ 2
      = -(H τ / (E τ * H τ - F τ * F τ) * (H τ / (E τ * H τ - F τ * F τ)) * e
        + H τ / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * f
        + -(F τ) / (E τ * H τ - F τ * F τ) * (H τ / (E τ * H τ - F τ * F τ)) * f
        + -(F τ) / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * h)
    rw [e2]
    ring1
  · show (-f * (E τ * H τ - F τ * F τ) - -(F τ) * (e * H τ + E τ * h - (f * F τ + F τ * f)))
        / (E τ * H τ - F τ * F τ) ^ 2
      = -(H τ / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * e
        + H τ / (E τ * H τ - F τ * F τ) * (E τ / (E τ * H τ - F τ * F τ)) * f
        + -(F τ) / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * f
        + -(F τ) / (E τ * H τ - F τ * F τ) * (E τ / (E τ * H τ - F τ * F τ)) * h)
    rw [e2]
    ring1
  · show (e * (E τ * H τ - F τ * F τ) - E τ * (e * H τ + E τ * h - (f * F τ + F τ * f))) / (E τ * H τ - F τ * F τ) ^ 2
      = -(-(F τ) / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * e
        + -(F τ) / (E τ * H τ - F τ * F τ) * (E τ / (E τ * H τ - F τ * F τ)) * f
        + E τ / (E τ * H τ - F τ * F τ) * (-(F τ) / (E τ * H τ - F τ * F τ)) * f
        + E τ / (E τ * H τ - F τ * F τ) * (E τ / (E τ * H τ - F τ * F τ)) * h)
    rw [e2]
    ring1

/-- g_tt = −N² + A²β²（定義） -/
def sE (N A b : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => ((-(N q * N q)) + ((A q * A q) * (b q * b q)))

/-- g_tx = A²β（定義） -/
def sF (A b : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => ((A q * A q) * b q)

/-- g_xx = A²（定義） -/
def sH (A : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => (A q * A q)

/-- 補題（中）：成分の 1 階偏微分 -/
theorem shift_first {N A b : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hN : DifferentiableAt ℝ N q) (hA : DifferentiableAt ℝ A q)
    (hb : DifferentiableAt ℝ b q) :
    pE (sE N A b) q = ((-(2 * (N q * pE N q))) + (((2 * (A q * pE A q)) * (b q * b q)) + ((2 * (A q * A q)) * (b q * pE b q)))) ∧
    pC (sE N A b) q = ((-(2 * (N q * pC N q))) + (((2 * (A q * pC A q)) * (b q * b q)) + ((2 * (A q * A q)) * (b q * pC b q)))) ∧
    pE (sF A b) q = (((2 * (A q * pE A q)) * b q) + ((A q * A q) * pE b q)) ∧
    pC (sF A b) q = (((2 * (A q * pC A q)) * b q) + ((A q * A q) * pC b q)) ∧
    pE (sH A) q = (2 * (A q * pE A q)) ∧
    pC (sH A) q = (2 * (A q * pC A q)) := by
  refine ⟨(part_E0 hN hA hb).1.trans ?_, (part_E0 hN hA hb).2.trans ?_, (part_F0 hA hb).1.trans ?_,
    (part_F0 hA hb).2.trans ?_, (part_H0 hA).1.trans ?_, (part_H0 hA).2.trans ?_⟩ <;> ring1

/-- 補題（重）：成分の 2 階偏微分 ∂_t²、∂_t∂_x、∂_x²。仮定：開集合 U の上で C² 級 -/
theorem shift_second (hU : IsOpen U) {N A b : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) {p : ℝ × ℝ} (hp : p ∈ U) :
    
    pE (pE (sE N A b)) p = 2*A p^2*b p*pE (pE b) p + 2*A p^2*pE b p^2 + 8*A p*pE A p*b p*pE b p + 2*A p*pE (pE A) p*b p^2 + 2*pE A p^2*b p^2 - 2*N p*pE (pE N) p - 2*pE N p^2 ∧ 
    pE (pC (sE N A b)) p = 2*A p^2*b p*pE (pC b) p + 2*A p^2*pE b p*pC b p + 4*A p*pE A p*b p*pC b p + 2*A p*pE (pC A) p*b p^2 + 4*A p*pC A p*b p*pE b p + 2*pE A p*pC A p*b p^2 - 2*N p*pE (pC N) p - 2*pE N p*pC N p ∧ 
    pC (pC (sE N A b)) p = 2*A p^2*b p*pC (pC b) p + 2*A p^2*pC b p^2 + 8*A p*pC A p*b p*pC b p + 2*A p*pC (pC A) p*b p^2 + 2*pC A p^2*b p^2 - 2*N p*pC (pC N) p - 2*pC N p^2 ∧ 
    pE (pE (sF A b)) p = A p^2*pE (pE b) p + 4*A p*pE A p*pE b p + 2*A p*pE (pE A) p*b p + 2*pE A p^2*b p ∧ 
    pE (pC (sF A b)) p = A p^2*pE (pC b) p + 2*A p*pE A p*pC b p + 2*A p*pE (pC A) p*b p + 2*A p*pC A p*pE b p + 2*pE A p*pC A p*b p ∧ 
    pC (pC (sF A b)) p = A p^2*pC (pC b) p + 4*A p*pC A p*pC b p + 2*A p*pC (pC A) p*b p + 2*pC A p^2*b p ∧ 
    pE (pE (sH A)) p = 2*A p*pE (pE A) p + 2*pE A p^2 ∧ 
    pE (pC (sH A)) p = 2*A p*pE (pC A) p + 2*pE A p*pC A p ∧ 
    pC (pC (sH A)) p = 2*A p*pC (pC A) p + 2*pC A p^2 := by
  have ev : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  have fst := fun q (hq : q ∈ U) => shift_first (diff_of_C2 hU hN hq) (diff_of_C2 hU hA hq) (diff_of_C2 hU hb hq)
  have d0N := diff_of_C2 hU hN hp
  have d0A := diff_of_C2 hU hA hp
  have d0b := diff_of_C2 hU hb hp
  have dEN := diff_of_C1 hU (pE_C1 hU hN) hp
  have dEA := diff_of_C1 hU (pE_C1 hU hA) hp
  have dEb := diff_of_C1 hU (pE_C1 hU hb) hp
  have dCN := diff_of_C1 hU (pC_C1 hU hN) hp
  have dCA := diff_of_C1 hU (pC_C1 hU hA) hp
  have dCb := diff_of_C1 hU (pC_C1 hU hb) hp
  have e0 : pE (sE N A b) =ᶠ[𝓝 p] fun q => ((-(2 * (N q * pE N q))) + (((2 * (A q * pE A q)) * (b q * b q)) + ((2 * (A q * A q)) * (b q * pE b q)))) :=
    ev.mono fun q hq => (fst q hq).1
  have e1 : pC (sE N A b) =ᶠ[𝓝 p] fun q => ((-(2 * (N q * pC N q))) + (((2 * (A q * pC A q)) * (b q * b q)) + ((2 * (A q * A q)) * (b q * pC b q)))) :=
    ev.mono fun q hq => (fst q hq).2.1
  have e2 : pE (sF A b) =ᶠ[𝓝 p] fun q => (((2 * (A q * pE A q)) * b q) + ((A q * A q) * pE b q)) :=
    ev.mono fun q hq => (fst q hq).2.2.1
  have e3 : pC (sF A b) =ᶠ[𝓝 p] fun q => (((2 * (A q * pC A q)) * b q) + ((A q * A q) * pC b q)) :=
    ev.mono fun q hq => (fst q hq).2.2.2.1
  have e4 : pE (sH A) =ᶠ[𝓝 p] fun q => (2 * (A q * pE A q)) :=
    ev.mono fun q hq => (fst q hq).2.2.2.2.1
  have e5 : pC (sH A) =ᶠ[𝓝 p] fun q => (2 * (A q * pC A q)) :=
    ev.mono fun q hq => (fst q hq).2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pE_congr e0]
    refine (part_E1 d0N d0A d0b dEN dEA dEb).1.trans ?_
    ring1
  · rw [pE_congr e1]
    refine (part_E1 d0N d0A d0b dCN dCA dCb).1.trans ?_
    ring1
  · rw [pC_congr e1]
    refine (part_E1 d0N d0A d0b dCN dCA dCb).2.trans ?_
    ring1
  · rw [pE_congr e2]
    refine (part_F1 d0A d0b dEA dEb).1.trans ?_
    ring1
  · rw [pE_congr e3]
    refine (part_F1 d0A d0b dCA dCb).1.trans ?_
    ring1
  · rw [pC_congr e3]
    refine (part_F1 d0A d0b dCA dCb).2.trans ?_
    ring1
  · rw [pE_congr e4]
    refine (part_H1 d0A dEA).1.trans ?_
    ring1
  · rw [pE_congr e5]
    refine (part_H1 d0A dCA).1.trans ?_
    ring1
  · rw [pC_congr e5]
    refine (part_H1 d0A dCA).2.trans ?_
    ring1

/-- 補題（中）：逆計量の値 g^tt = −1/N²、g^tx = β/N²、g^xx = 1/A² − β²/N²。仮定：N, A ≠ 0 -/
theorem ginv_shift (N A b : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) :
    A * A / ((-(N * N) + A * A * (b * b)) * (A * A) - A * A * b * (A * A * b)) = -N⁻¹^2 ∧
    -(A * A * b) / ((-(N * N) + A * A * (b * b)) * (A * A) - A * A * b * (A * A * b)) = b*N⁻¹^2 ∧
    (-(N * N) + A * A * (b * b)) / ((-(N * N) + A * A * (b * b)) * (A * A) - A * A * b * (A * A * b))
      = -b^2*N⁻¹^2 + A⁻¹^2 := by
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hD : (-(N * N) + A * A * (b * b)) * (A * A) - A * A * b * (A * A * b) ≠ 0 := by
    have e : (-(N * N) + A * A * (b * b)) * (A * A) - A * A * b * (A * A * b) = -((N * A) ^ 2) := by ring1
    rw [e]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero hN0 hA0))
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_iff hD]
  · linear_combination (-A^2*N*N⁻¹ - A^2) * hN
  · linear_combination (A^2*N*b*N⁻¹ + A^2*b) * hN
  · linear_combination (-A^2*N*b^2*N⁻¹ - A^2*b^2) * hN + (A*N^2*A⁻¹ + N^2) * hA

/-- 補題（中）：シフトつきの計量の jet の値。仮定：C² 級、N, A ≠ 0 -/
theorem jet2F_shift (hU : IsOpen U) {N A b : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) :
    jet2F (sE N A b) (sF A b) (sH A) p = mkJet2 (-(N p)⁻¹^2) (b p*(N p)⁻¹^2) (-b p^2*(N p)⁻¹^2 + (A p)⁻¹^2) (2*A p^2*b p*pE b p + 2*A p*pE A p*b p^2 - 2*N p*pE N p) (A p^2*pE b p + 2*A p*pE A p*b p) (2*A p*pE A p) (2*A p^2*b p*pC b p + 2*A p*pC A p*b p^2 - 2*N p*pC N p) (A p^2*pC b p + 2*A p*pC A p*b p) (2*A p*pC A p) (2*A p^2*b p*pE (pE b) p + 2*A p^2*pE b p^2 + 8*A p*pE A p*b p*pE b p + 2*A p*pE (pE A) p*b p^2 + 2*pE A p^2*b p^2 - 2*N p*pE (pE N) p - 2*pE N p^2) (A p^2*pE (pE b) p + 4*A p*pE A p*pE b p + 2*A p*pE (pE A) p*b p + 2*pE A p^2*b p) (2*A p*pE (pE A) p + 2*pE A p^2) (2*A p^2*b p*pE (pC b) p + 2*A p^2*pE b p*pC b p + 4*A p*pE A p*b p*pC b p + 2*A p*pE (pC A) p*b p^2 + 4*A p*pC A p*b p*pE b p + 2*pE A p*pC A p*b p^2 - 2*N p*pE (pC N) p - 2*pE N p*pC N p) (A p^2*pE (pC b) p + 2*A p*pE A p*pC b p + 2*A p*pE (pC A) p*b p + 2*A p*pC A p*pE b p + 2*pE A p*pC A p*b p) (2*A p*pE (pC A) p + 2*pE A p*pC A p) (2*A p^2*b p*pC (pC b) p + 2*A p^2*pC b p^2 + 8*A p*pC A p*b p*pC b p + 2*A p*pC (pC A) p*b p^2 + 2*pC A p^2*b p^2 - 2*N p*pC (pC N) p - 2*pC N p^2) (A p^2*pC (pC b) p + 4*A p*pC A p*pC b p + 2*A p*pC (pC A) p*b p + 2*pC A p^2*b p) (2*A p*pC (pC A) p + 2*pC A p^2) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
    shift_first (diff_of_C2 hU hN hp) (diff_of_C2 hU hA hp) (diff_of_C2 hU hb hp)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := shift_second hU hN hA hb hp
  obtain ⟨c1, c2, c3⟩ := ginv_shift (N p) (A p) (b p) hN0 hA0
  have g1 : sH A p / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c1
  have g2 : -(sF A b p) / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c2
  have g3 : sE N A b p / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c3
  unfold jet2F
  rw [g1, g2, g3, b1, b2, b3, b4, b5, b6, b7, b8, b9, a1, a2, a3, a4, a5, a6]
  congr 1 <;> ring1

/-! ### 曲率 -/

set_option maxHeartbeats 1600000 in
/-- 計算（重）：シフトつきの 2 次元の計量のスカラー曲率
    ρ = (2/NA){∂_t(v/N) − ∂_x(βv/N + N′/A)}、v = Ȧ − (Aβ)′ の展開形。仮定：N, A ≠ 0 -/
theorem alg_rho (N A b Nt Nx At Ax bt bx Ntt Ntx Nxx Att Atx Axx btt btx bxx : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) :
    let J := mkJet2 (-N⁻¹^2) (b*N⁻¹^2) (-b^2*N⁻¹^2 + A⁻¹^2) (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) (A^2*bt + 2*A*At*b) (2*A*At) (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) (A^2*bx + 2*A*Ax*b) (2*A*Ax) (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) (2*A*Att + 2*At^2) (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) (2*A*Atx + 2*At*Ax) (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) (2*A*Axx + 2*Ax^2)
    scalarOf J.ginv (ricciOf J.chr2 J.dchr2) = 2*A*Nt*bx*A⁻¹*N⁻¹^3 - 2*A*Nx*b*bx*A⁻¹*N⁻¹^3 + 2*A*b*bxx*A⁻¹*N⁻¹^2 - 2*A*btx*A⁻¹*N⁻¹^2 + 2*A*bx^2*A⁻¹*N⁻¹^2 - 2*At*Nt*A⁻¹*N⁻¹^3 + 2*At*Nx*b*A⁻¹*N⁻¹^3 - 4*At*bx*A⁻¹*N⁻¹^2 + 2*Att*A⁻¹*N⁻¹^2 - 4*Atx*b*A⁻¹*N⁻¹^2 + 2*Ax*Nt*b*A⁻¹*N⁻¹^3 - 2*Ax*Nx*b^2*A⁻¹*N⁻¹^3 + 2*Ax*Nx*A⁻¹^3*N⁻¹ + 6*Ax*b*bx*A⁻¹*N⁻¹^2 - 2*Ax*bt*A⁻¹*N⁻¹^2 + 2*Axx*b^2*A⁻¹*N⁻¹^2 - 2*Nxx*A⁻¹^2*N⁻¹ := by
  intro J
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  unfold scalarOf
  simp only [Fin.sum_univ_two, ricci_two, dchr2_two, chr2_two]
  show ((-N⁻¹^2) * ((((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-N⁻¹^2) * (((2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) + (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) - (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2) + (b*N⁻¹^2) * (((A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) + (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) - (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) + (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) - (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2)) / 2)))) - (((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-N⁻¹^2) * (((2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) + (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) - (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2) + (b*N⁻¹^2) * (((A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) + (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) - (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) + (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) - (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Att + 2*At^2) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2)))) + ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)))) - ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2))))) + (b*N⁻¹^2) * ((((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-N⁻¹^2) * (((A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) + (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) - (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2) + (b*N⁻¹^2) * (((2*A*Att + 2*At^2) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Atx + 2*At*Ax) + (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) - (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b)) / 2)))) - (((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-N⁻¹^2) * (((2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) + (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) - (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Atx + 2*At*Ax) + (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) - (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b)) / 2)))) + ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)))) - ((((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) + ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)))))) + ((b*N⁻¹^2) * ((((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-N⁻¹^2) * (((2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) + (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) - (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (2*A*Att + 2*At^2) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) + (2*A*Atx + 2*At*Ax) - (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b)) / 2)))) - (((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-N⁻¹^2) * (((2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) + (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) - (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (2*A*Att + 2*At^2) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (2*A*Att + 2*At^2)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Atx + 2*At*Ax) + (2*A*Atx + 2*At*Ax) - (2*A*Atx + 2*At*Ax)) / 2)))) + ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)))) - ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) + ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2))))) + (-b^2*N⁻¹^2 + A⁻¹^2) * ((((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*At)) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-N⁻¹^2) * (((A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (2*A*Att + 2*At^2)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bt + 2*A*At*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*At)) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2) + (b*N⁻¹^2) * (((2*A*Atx + 2*At*Ax) + (2*A*Atx + 2*At*Ax) - (2*A*Atx + 2*At*Ax)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) + (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) - (2*A*Atx + 2*At*Ax)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Axx + 2*Ax^2) + (2*A*Axx + 2*Ax^2) - (2*A*Axx + 2*Ax^2)) / 2)))) - (((-((-N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (-N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-N⁻¹^2) * (((2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) + (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) - (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b)) / 2)) + (-((-N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (-N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2) + (b*N⁻¹^2) * (((A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) + (2*A*Atx + 2*At*Ax) - (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b)) / 2))) + ((-((b*N⁻¹^2) * (-N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (2*A*Ax)) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) + (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) - (2*A*Atx + 2*At*Ax)) / 2)) + (-((b*N⁻¹^2) * (b*N⁻¹^2) * (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (b*N⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (b*N⁻¹^2) * (A^2*bx + 2*A*Ax*b) + (-b^2*N⁻¹^2 + A⁻¹^2) * (-b^2*N⁻¹^2 + A⁻¹^2) * (2*A*Ax)) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Axx + 2*Ax^2) + (2*A*Axx + 2*Ax^2) - (2*A*Axx + 2*Ax^2)) / 2)))) + ((((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) + ((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)))) - ((((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) + ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2))) + (((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * ((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)))))) = 2*A*Nt*bx*A⁻¹*N⁻¹^3 - 2*A*Nx*b*bx*A⁻¹*N⁻¹^3 + 2*A*b*bxx*A⁻¹*N⁻¹^2 - 2*A*btx*A⁻¹*N⁻¹^2 + 2*A*bx^2*A⁻¹*N⁻¹^2 - 2*At*Nt*A⁻¹*N⁻¹^3 + 2*At*Nx*b*A⁻¹*N⁻¹^3 - 4*At*bx*A⁻¹*N⁻¹^2 + 2*Att*A⁻¹*N⁻¹^2 - 4*Atx*b*A⁻¹*N⁻¹^2 + 2*Ax*Nt*b*A⁻¹*N⁻¹^3 - 2*Ax*Nx*b^2*A⁻¹*N⁻¹^3 + 2*Ax*Nx*A⁻¹^3*N⁻¹ + 6*Ax*b*bx*A⁻¹*N⁻¹^2 - 2*Ax*bt*A⁻¹*N⁻¹^2 + 2*Axx*b^2*A⁻¹*N⁻¹^2 - 2*Nxx*A⁻¹^2*N⁻¹
  linear_combination (A^2*A⁻¹^2*N⁻¹^3*(2*Nt*bx - 2*Nx*b*bx) + 2*A*Ax*Nx*A⁻¹^4*N⁻¹ + A*A⁻¹^2*N⁻¹^3*(-2*At*Nt + 2*At*Nx*b + 2*Ax*Nt*b
      - 2*Ax*Nx*b^2) + 2*N*Nx^2*A⁻¹^2*N⁻¹^3 + 2*Nx^2*A⁻¹^2*N⁻¹^2 - 2*Nxx*A⁻¹^2*N⁻¹) * hN + (A^2*A⁻¹^3*N⁻¹^2*(-2*Ax*b*bx + 2*Ax*bt) + A*A⁻¹^3*N⁻¹^2*(-2*At^2 + 4*At*Ax*b - 2*Ax^2*b^2) +
      A*A⁻¹^2*N⁻¹^2*(-2*Ax*b*bx + 2*Ax*bt) + A*A⁻¹*N⁻¹^3*(2*Nt*bx - 2*Nx*b*bx) + A*A⁻¹*N⁻¹^2*(2*b*bxx - 2*btx +
      2*bx^2) + 2*Ax*Nx*A⁻¹^3*N⁻¹ + A⁻¹^2*N⁻¹^2*(-2*At^2 + 4*At*Ax*b - 2*Ax^2*b^2) + A⁻¹*N⁻¹^3*(-2*At*Nt + 2*At*Nx*b
      + 2*Ax*Nt*b - 2*Ax*Nx*b^2) + A⁻¹*N⁻¹^2*(-4*At*bx + 2*Att - 4*Atx*b + 6*Ax*b*bx - 2*Ax*bt + 2*Axx*b^2)) * hA

/-- 計算（重）：□R = h^ab(∂_a∂_bR − γ^c_ab ∂_cR) の値。仮定：N, A ≠ 0 -/
theorem alg_box (N A b Nt Nx At Ax bt bx Ntt Ntx Nxx Att Atx Axx btt btx bxx Rt Rx Rtt Rtx Rxx : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) :
    let J := mkJet2 (-N⁻¹^2) (b*N⁻¹^2) (-b^2*N⁻¹^2 + A⁻¹^2) (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) (A^2*bt + 2*A*At*b) (2*A*At) (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) (A^2*bx + 2*A*Ax*b) (2*A*Ax) (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) (2*A*Att + 2*At^2) (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) (2*A*Atx + 2*At*Ax) (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) (2*A*Axx + 2*Ax^2)
    (J.ginv 0 0 * (Rtt - (J.chr2 0 0 0 * Rt + J.chr2 1 0 0 * Rx)) + J.ginv 0 1 * (Rtx - (J.chr2 0 0 1 * Rt + J.chr2 1 0 1 * Rx)) + J.ginv 1 0 * (Rtx - (J.chr2 0 1 0 * Rt + J.chr2 1 1 0 * Rx)) + J.ginv 1 1 * (Rxx - (J.chr2 0 1 1 * Rt + J.chr2 1 1 1 * Rx)))
      = -Ax*Rx*A⁻¹^3 + Nx*Rx*A⁻¹^2*N⁻¹ + Rxx*A⁻¹^2 + A⁻¹*N⁻¹^2*(-At*Rt + At*Rx*b + Ax*Rt*b - Ax*Rx*b^2) + N⁻¹^3*(Nt*Rt - Nt*Rx*b - Nx*Rt*b + Nx*Rx*b^2) + N⁻¹^2*(Rt*bx - Rtt + 2*Rtx*b - 2*Rx*b*bx + Rx*bt - Rxx*b^2) := by
  intro J
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  simp only [chr2_two]
  show ((-N⁻¹^2) * (Rtt - (((-N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * Rt + ((b*N⁻¹^2) * (((2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) + (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) - (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bt + 2*A*At*b) + (A^2*bt + 2*A*At*b) - (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx)) / 2)) * Rx)) + (b*N⁻¹^2) * (Rtx - (((-N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * Rt + ((b*N⁻¹^2) * (((A^2*bt + 2*A*At*b) + (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*At) + (A^2*bx + 2*A*Ax*b) - (A^2*bx + 2*A*Ax*b)) / 2)) * Rx)) + (b*N⁻¹^2) * (Rtx - (((-N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * Rt + ((b*N⁻¹^2) * (((2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) + (A^2*bt + 2*A*At*b) - (A^2*bt + 2*A*At*b)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (2*A*At) - (A^2*bx + 2*A*Ax*b)) / 2)) * Rx)) + (-b^2*N⁻¹^2 + A⁻¹^2) * (Rxx - (((-N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (b*N⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * Rt + ((b*N⁻¹^2) * (((A^2*bx + 2*A*Ax*b) + (A^2*bx + 2*A*Ax*b) - (2*A*At)) / 2) + (-b^2*N⁻¹^2 + A⁻¹^2) * (((2*A*Ax) + (2*A*Ax) - (2*A*Ax)) / 2)) * Rx))) = -Ax*Rx*A⁻¹^3 + Nx*Rx*A⁻¹^2*N⁻¹ + Rxx*A⁻¹^2 + A⁻¹*N⁻¹^2*(-At*Rt + At*Rx*b + Ax*Rt*b - Ax*Rx*b^2) + N⁻¹^3*(Nt*Rt - Nt*Rx*b - Nx*Rt*b + Nx*Rx*b^2) + N⁻¹^2*(Rt*bx - Rtt + 2*Rtx*b - 2*Rx*b*bx + Rx*bt - Rxx*b^2)
  linear_combination (Nx*Rx*A⁻¹^2*N⁻¹ + N⁻¹^3*(Nt*Rt - Nt*Rx*b - Nx*Rt*b + Nx*Rx*b^2)) * hN + (A*A⁻¹*N⁻¹^2*(Rt*bx - 2*Rx*b*bx + Rx*bt) - Ax*Rx*A⁻¹^3 + A⁻¹*N⁻¹^2*(-At*Rt + At*Rx*b + Ax*Rt*b - Ax*Rx*b^2) +
      N⁻¹^2*(Rt*bx - 2*Rx*b*bx + Rx*bt)) * hA

/-- 計算（中）：|∇R|² = −(Ṙ − βR′)²/N² + R′²/A² -/
theorem alg_grad (N A b Nt Nx At Ax bt bx Ntt Ntx Nxx Att Atx Axx btt btx bxx Rt Rx : ℝ) :
    let J := mkJet2 (-N⁻¹^2) (b*N⁻¹^2) (-b^2*N⁻¹^2 + A⁻¹^2) (2*A^2*b*bt + 2*A*At*b^2 - 2*N*Nt) (A^2*bt + 2*A*At*b) (2*A*At) (2*A^2*b*bx + 2*A*Ax*b^2 - 2*N*Nx) (A^2*bx + 2*A*Ax*b) (2*A*Ax) (2*A^2*b*btt + 2*A^2*bt^2 + 8*A*At*b*bt + 2*A*Att*b^2 + 2*At^2*b^2 - 2*N*Ntt - 2*Nt^2) (A^2*btt + 4*A*At*bt + 2*A*Att*b + 2*At^2*b) (2*A*Att + 2*At^2) (2*A^2*b*btx + 2*A^2*bt*bx + 4*A*At*b*bx + 2*A*Atx*b^2 + 4*A*Ax*b*bt + 2*At*Ax*b^2 - 2*N*Ntx - 2*Nt*Nx) (A^2*btx + 2*A*At*bx + 2*A*Atx*b + 2*A*Ax*bt + 2*At*Ax*b) (2*A*Atx + 2*At*Ax) (2*A^2*b*bxx + 2*A^2*bx^2 + 8*A*Ax*b*bx + 2*A*Axx*b^2 + 2*Ax^2*b^2 - 2*N*Nxx - 2*Nx^2) (A^2*bxx + 4*A*Ax*bx + 2*A*Axx*b + 2*Ax^2*b) (2*A*Axx + 2*Ax^2)
    (J.ginv 0 0 * Rt * Rt + J.ginv 0 1 * Rt * Rx + J.ginv 1 0 * Rx * Rt + J.ginv 1 1 * Rx * Rx) = -(N⁻¹ ^ 2 * (Rt - b * Rx) ^ 2) + A⁻¹ ^ 2 * Rx ^ 2 := by
  intro J
  show ((-N⁻¹^2) * Rt * Rt + (b*N⁻¹^2) * Rt * Rx + (b*N⁻¹^2) * Rx * Rt + (-b^2*N⁻¹^2 + A⁻¹^2) * Rx * Rx) = -(N⁻¹ ^ 2 * (Rt - b * Rx) ^ 2) + A⁻¹ ^ 2 * Rx ^ 2
  ring1

/-- 4 次元のスカラー曲率（定義）。成分の実際の偏微分から計算する -/
noncomputable def scal4s (N A b R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  let W := warpJet (jet2F (sE N A b) (sF A b) (sH A) p) (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p)
    (pC (pC R) p) (sin θ) (cos θ)
  scalarOf W.ginv (ricciOf W.chr2 W.dchr2)

/-- 定理（重）：4 次元のスカラー曲率の値。仮定：C² 級、N, A, R, sin θ ≠ 0 -/
theorem scal4s_eq (hU : IsOpen U) {N A b R : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) (hR0 : R p ≠ 0)
    (θ : ℝ) (hs : sin θ ≠ 0) :
    scal4s N A b R p θ = (2*A p*pE N p*pC b p*(A p)⁻¹*(N p)⁻¹^3 - 2*A p*pC N p*b p*pC b p*(A p)⁻¹*(N p)⁻¹^3 + 2*A p*b p*pC (pC b) p*(A p)⁻¹*(N p)⁻¹^2 - 2*A p*pE (pC b) p*(A p)⁻¹*(N p)⁻¹^2 + 2*A p*pC b p^2*(A p)⁻¹*(N p)⁻¹^2 - 2*pE A p*pE N p*(A p)⁻¹*(N p)⁻¹^3 + 2*pE A p*pC N p*b p*(A p)⁻¹*(N p)⁻¹^3 - 4*pE A p*pC b p*(A p)⁻¹*(N p)⁻¹^2 + 2*pE (pE A) p*(A p)⁻¹*(N p)⁻¹^2 - 4*pE (pC A) p*b p*(A p)⁻¹*(N p)⁻¹^2 + 2*pC A p*pE N p*b p*(A p)⁻¹*(N p)⁻¹^3 - 2*pC A p*pC N p*b p^2*(A p)⁻¹*(N p)⁻¹^3 + 2*pC A p*pC N p*(A p)⁻¹^3*(N p)⁻¹ + 6*pC A p*b p*pC b p*(A p)⁻¹*(N p)⁻¹^2 - 2*pC A p*pE b p*(A p)⁻¹*(N p)⁻¹^2 + 2*pC (pC A) p*b p^2*(A p)⁻¹*(N p)⁻¹^2 - 2*pC (pC N) p*(A p)⁻¹^2*(N p)⁻¹)
      - 4 * (-pC A p*pC R p*(A p)⁻¹^3 + pC N p*pC R p*(A p)⁻¹^2*(N p)⁻¹ + pC (pC R) p*(A p)⁻¹^2 + (A p)⁻¹*(N p)⁻¹^2*(-pE A p*pE R p + pE A p*pC R p*b p + pC A p*pE R p*b p - pC A p*pC R p*b p^2) + (N p)⁻¹^3*(pE N p*pE R p - pE N p*pC R p*b p - pC N p*pE R p*b p + pC N p*pC R p*b p^2) + (N p)⁻¹^2*(pE R p*pC b p - pE (pE R) p + 2*pE (pC R) p*b p - 2*pC R p*b p*pC b p + pC R p*pE b p - pC (pC R) p*b p^2)) * (R p)⁻¹
      - 2 * (-((N p)⁻¹ ^ 2 * (pE R p - b p * pC R p) ^ 2) + (A p)⁻¹ ^ 2 * pC R p ^ 2) * (R p)⁻¹ ^ 2
      + 2 * (R p)⁻¹ ^ 2 := by
  unfold scal4s
  dsimp only
  rw [jet2F_shift hU hN hA hb hp hN0 hA0]
  have h := warp_scalar (mkJet2 (-(N p)⁻¹^2) (b p*(N p)⁻¹^2) (-b p^2*(N p)⁻¹^2 + (A p)⁻¹^2) (2*A p^2*b p*pE b p + 2*A p*pE A p*b p^2 - 2*N p*pE N p) (A p^2*pE b p + 2*A p*pE A p*b p) (2*A p*pE A p) (2*A p^2*b p*pC b p + 2*A p*pC A p*b p^2 - 2*N p*pC N p) (A p^2*pC b p + 2*A p*pC A p*b p) (2*A p*pC A p) (2*A p^2*b p*pE (pE b) p + 2*A p^2*pE b p^2 + 8*A p*pE A p*b p*pE b p + 2*A p*pE (pE A) p*b p^2 + 2*pE A p^2*b p^2 - 2*N p*pE (pE N) p - 2*pE N p^2) (A p^2*pE (pE b) p + 4*A p*pE A p*pE b p + 2*A p*pE (pE A) p*b p + 2*pE A p^2*b p) (2*A p*pE (pE A) p + 2*pE A p^2) (2*A p^2*b p*pE (pC b) p + 2*A p^2*pE b p*pC b p + 4*A p*pE A p*b p*pC b p + 2*A p*pE (pC A) p*b p^2 + 4*A p*pC A p*b p*pE b p + 2*pE A p*pC A p*b p^2 - 2*N p*pE (pC N) p - 2*pE N p*pC N p) (A p^2*pE (pC b) p + 2*A p*pE A p*pC b p + 2*A p*pE (pC A) p*b p + 2*A p*pC A p*pE b p + 2*pE A p*pC A p*b p) (2*A p*pE (pC A) p + 2*pE A p*pC A p) (2*A p^2*b p*pC (pC b) p + 2*A p^2*pC b p^2 + 8*A p*pC A p*b p*pC b p + 2*A p*pC (pC A) p*b p^2 + 2*pC A p^2*b p^2 - 2*N p*pC (pC N) p - 2*pC N p^2) (A p^2*pC (pC b) p + 4*A p*pC A p*pC b p + 2*A p*pC (pC A) p*b p + 2*pC A p^2*b p) (2*A p*pC (pC A) p + 2*pC A p^2))
    (R p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p) (pC (pC R) p) (sin θ) (cos θ) hR0 hs
    (sin_sq_add_cos_sq θ) rfl (fun _ _ _ => rfl)
  refine h.trans ?_
  have r1 := alg_rho (N p) (A p) (b p) (pE N p) (pC N p) (pE A p) (pC A p) (pE b p) (pC b p) (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE b) p) (pE (pC b) p) (pC (pC b) p) hN0 hA0
  have r2 := alg_box (N p) (A p) (b p) (pE N p) (pC N p) (pE A p) (pC A p) (pE b p) (pC b p) (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE b) p) (pE (pC b) p) (pC (pC b) p) (pE R p) (pC R p) (pE (pE R) p) (pE (pC R) p)
    (pC (pC R) p) hN0 hA0
  have r3 := alg_grad (N p) (A p) (b p) (pE N p) (pC N p) (pE A p) (pC A p) (pE b p) (pC b p) (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE b) p) (pE (pC b) p) (pC (pC b) p) (pE R p) (pC R p)
  dsimp only at r1 r2 r3
  rw [r1, r2, r3]

/-! ### F² と体積要素 -/

/-- 4 次元の逆計量の表（定義） -/
noncomputable def gT4 (P Q S R u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![P, Q, 0, 0], ![Q, S, 0, 0], ![0, 0, R⁻¹ ^ 2, 0], ![0, 0, 0, R⁻¹ ^ 2 * u⁻¹ ^ 2]]

/-- 計算（重）：F² = 4(PW_t² + 2QW_tW_x + SW_x²)/R² + 2(1 − W²)²/R⁴。仮定：sin θ ≠ 0 -/
theorem ymFsq_block (P Q S R W We Wc u v : ℝ) (hu0 : u ≠ 0) :
    ymFsq (gT4 P Q S R u) (ymF W We Wc u v)
      = 4 * (P * We ^ 2 + 2 * Q * We * Wc + S * Wc ^ 2) * R⁻¹ ^ 2 + 2 * (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4 := by
  have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hF : ymF W We Wc u v = ymFt W We Wc u := by
    funext a i j
    exact ymF_eq W We Wc u v a i j
  rw [hF]
  have k00 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 0 = 2 * We ^ 2 * R⁻¹ ^ 2 := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (We) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (We) + (0) * (0) * (0)) + ((0) * (We) * (0) + (0) * (We) * (0) + (R⁻¹ ^ 2) * (We) * (We) + (0) * (We) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We * u)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We * u)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (We * u)) + ((0) * (We * u) * (0) + (0) * (We * u) * (0) + (0) * (We * u) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (We * u) * (We * u))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) = 2 * We ^ 2 * R⁻¹ ^ 2
    linear_combination (We^2*R⁻¹^2*(u⁻¹*u + 1)) * hu
  have k01 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 1 = 2 * We * Wc * R⁻¹ ^ 2 := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (Wc) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (Wc) + (0) * (0) * (0)) + ((0) * (We) * (0) + (0) * (We) * (0) + (R⁻¹ ^ 2) * (We) * (Wc) + (0) * (We) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc * u)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc * u)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (Wc * u)) + ((0) * (We * u) * (0) + (0) * (We * u) * (0) + (0) * (We * u) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (We * u) * (Wc * u))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) = 2 * We * Wc * R⁻¹ ^ 2
    linear_combination (Wc*We*R⁻¹^2*(u⁻¹*u + 1)) * hu
  have k10 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 0 = 2 * We * Wc * R⁻¹ ^ 2 := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (We) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (We) + (0) * (0) * (0)) + ((0) * (Wc) * (0) + (0) * (Wc) * (0) + (R⁻¹ ^ 2) * (Wc) * (We) + (0) * (Wc) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We * u)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (We * u)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (We * u)) + ((0) * (Wc * u) * (0) + (0) * (Wc * u) * (0) + (0) * (Wc * u) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (Wc * u) * (We * u))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) = 2 * We * Wc * R⁻¹ ^ 2
    linear_combination (Wc*We*R⁻¹^2*(u⁻¹*u + 1)) * hu
  have k11 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 1 = 2 * Wc ^ 2 * R⁻¹ ^ 2 := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (Wc) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (Wc) + (0) * (0) * (0)) + ((0) * (Wc) * (0) + (0) * (Wc) * (0) + (R⁻¹ ^ 2) * (Wc) * (Wc) + (0) * (Wc) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc * u)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (Wc * u)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (Wc * u)) + ((0) * (Wc * u) * (0) + (0) * (Wc * u) * (0) + (0) * (Wc * u) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (Wc * u) * (Wc * u))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) = 2 * Wc ^ 2 * R⁻¹ ^ 2
    linear_combination (Wc^2*R⁻¹^2*(u⁻¹*u + 1)) * hu
  have k22 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 2 2 = (P * We ^ 2 + 2 * Q * We * Wc + S * Wc ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2) := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (-We) * (-We) + (Q) * (-We) * (-Wc) + (0) * (-We) * (0) + (0) * (-We) * (0)) + ((Q) * (-Wc) * (-We) + (S) * (-Wc) * (-Wc) + (0) * (-Wc) * (0) + (0) * (-Wc) * (0)) + ((0) * (0) * (-We) + (0) * (0) * (-Wc) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (-We) + (0) * (0) * (-Wc) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (-((1 - W ^ 2) * u))) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (-((1 - W ^ 2) * u))) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (-((1 - W ^ 2) * u))) + ((0) * (-((1 - W ^ 2) * u)) * (0) + (0) * (-((1 - W ^ 2) * u)) * (0) + (0) * (-((1 - W ^ 2) * u)) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (-((1 - W ^ 2) * u)) * (-((1 - W ^ 2) * u)))) = (P * We ^ 2 + 2 * Q * We * Wc + S * Wc ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2)
    linear_combination (R⁻¹^2*(W - 1)^2*(W + 1)^2*(u⁻¹*u + 1)) * hu
  have k33 : ymK (gT4 P Q S R u) (ymFt W We Wc u) 3 3 = u ^ 2 * (P * We ^ 2 + 2 * Q * We * Wc + S * Wc ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2) := by
    unfold ymK
    simp only [Fin.sum_univ_three, Fin.sum_univ_four]
    show (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (-(We * u)) * (-(We * u)) + (Q) * (-(We * u)) * (-(Wc * u)) + (0) * (-(We * u)) * (0) + (0) * (-(We * u)) * (0)) + ((Q) * (-(Wc * u)) * (-(We * u)) + (S) * (-(Wc * u)) * (-(Wc * u)) + (0) * (-(Wc * u)) * (0) + (0) * (-(Wc * u)) * (0)) + ((0) * (0) * (-(We * u)) + (0) * (0) * (-(Wc * u)) + (R⁻¹ ^ 2) * (0) * (0) + (0) * (0) * (0)) + ((0) * (0) * (-(We * u)) + (0) * (0) * (-(Wc * u)) + (0) * (0) * (0) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) + (((P) * (0) * (0) + (Q) * (0) * (0) + (0) * (0) * ((1 - W ^ 2) * u) + (0) * (0) * (0)) + ((Q) * (0) * (0) + (S) * (0) * (0) + (0) * (0) * ((1 - W ^ 2) * u) + (0) * (0) * (0)) + ((0) * ((1 - W ^ 2) * u) * (0) + (0) * ((1 - W ^ 2) * u) * (0) + (R⁻¹ ^ 2) * ((1 - W ^ 2) * u) * ((1 - W ^ 2) * u) + (0) * ((1 - W ^ 2) * u) * (0)) + ((0) * (0) * (0) + (0) * (0) * (0) + (0) * (0) * ((1 - W ^ 2) * u) + (R⁻¹ ^ 2 * u⁻¹ ^ 2) * (0) * (0))) = u ^ 2 * (P * We ^ 2 + 2 * Q * We * Wc + S * Wc ^ 2 + (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2)
    ring1
  unfold ymFsq
  simp only [Fin.sum_univ_four]
  show (P * ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 0 + Q * ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 1
      + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 2 + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 0 3)
    + (Q * ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 0 + S * ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 1
      + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 2 + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 1 3)
    + (0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 2 0 + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 2 1
      + R⁻¹ ^ 2 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 2 2 + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 2 3)
    + (0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 3 0 + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 3 1
      + 0 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 3 2
      + R⁻¹ ^ 2 * u⁻¹ ^ 2 * ymK (gT4 P Q S R u) (ymFt W We Wc u) 3 3) = _
  rw [k00, k01, k10, k11, k22, k33]
  linear_combination (R⁻¹^2*(u⁻¹*u + 1)*(P*We^2 + 2*Q*Wc*We + S*Wc^2 + W^4*R⁻¹^2 - 2*W^2*R⁻¹^2 + R⁻¹^2)) * hu

/-- 4 次元の計量の成分（定義） -/
def gm4 (E F H r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![E, F, 0, 0], ![F, H, 0, 0], ![0, 0, r ^ 2, 0], ![0, 0, 0, r ^ 2 * s ^ 2]]

/-- 計算（中）：det g = (EH − F²)R⁴ sin²θ -/
theorem det_block (E F H r s : ℝ) : (gm4 E F H r s).det = (E * H - F * F) * (r ^ 2 * (r ^ 2 * s ^ 2)) := by
  refine (Matrix.det_succ_row_zero _).trans ((Fin.sum_univ_four _).trans ?_)
  simp only [Matrix.det_fin_three]
  show (-1 : ℝ) ^ 0 * E * (H * r ^ 2 * (r ^ 2 * s ^ 2) - H * 0 * 0 - 0 * 0 * (r ^ 2 * s ^ 2) + 0 * 0 * 0
        + 0 * 0 * 0 - 0 * r ^ 2 * 0)
      + (-1 : ℝ) ^ 1 * F * (F * r ^ 2 * (r ^ 2 * s ^ 2) - F * 0 * 0 - 0 * 0 * (r ^ 2 * s ^ 2) + 0 * 0 * 0
        + 0 * 0 * 0 - 0 * r ^ 2 * 0)
      + (-1 : ℝ) ^ 2 * 0 * _ + (-1 : ℝ) ^ 3 * 0 * _ = _
  ring1

/-- 計算（中）：√(−det g) = NAR² sin θ。仮定：N, A, R > 0、sin θ ≥ 0 -/
theorem sqrt_det_shift (N A b R s : ℝ) (hN : 0 < N) (hA : 0 < A) (hR : 0 < R) (hs : 0 ≤ s) :
    √(-(gm4 (-(N * N) + A * A * (b * b)) (A * A * b) (A * A) R s).det) = N * A * R ^ 2 * s := by
  have h : -(gm4 (-(N * N) + A * A * (b * b)) (A * A * b) (A * A) R s).det = (N * A * R ^ 2 * s) ^ 2 := by
    rw [det_block]
    ring1
  rw [h]
  exact Real.sqrt_sq (mul_nonneg (mul_pos (mul_pos hN hA) (pow_pos hR 2)).le hs)

/-! ### 作用の密度 -/

/-- 4 次元の作用の密度 √(−det g)(R₄/(16πG) − F²/(4g²))（定義、シフトつき） -/
noncomputable def dens4s (G g : ℝ) (N A b R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  √(-(gm4 (sE N A b p) (sF A b p) (sH A p) (R p) (sin θ)).det)
    * (scal4s N A b R p θ / (16 * π * G)
      - ymFsq (gT4 (sH A p / (sE N A b p * sH A p - sF A b p * sF A b p))
          (-(sF A b p) / (sE N A b p * sH A p - sF A b p * sF A b p))
          (sE N A b p / (sE N A b p * sH A p - sF A b p * sF A b p)) (R p) (sin θ))
          (ymF (W p) (pE W p) (pC W p) (sin θ) (cos θ)) / (4 * g ^ 2))

/-- 縮約したラグランジアン 𝓛（定義、1 階微分だけ。`CFT.S2.Lag` と同じ式） -/
noncomputable def LagR (l N A b R W Nx At Ax bx Rt Rx Wt Wx : ℝ) : ℝ :=
  2 * A * N + (2 * N * Rx ^ 2 + 4 * R * Nx * Rx) * A⁻¹ - 2 * A * (Rt - b * Rx) ^ 2 * N⁻¹
      - 4 * R * (Rt - b * Rx) * (At - Ax * b - A * bx) * N⁻¹
      - 4 * l ^ 2 * (N * Wx ^ 2 * A⁻¹ - A * (Wt - b * Wx) ^ 2 * N⁻¹ + N * A * (1 - W ^ 2) ^ 2 * R⁻¹ ^ 2 / 2)

/-- 実関数に対する縮約したラグランジアン（定義） -/
noncomputable def lagS (l : ℝ) (N A b R W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  LagR l (N p) (A p) (b p) (R p) (W p) (pC N p) (pE A p) (pC A p) (pC b p) (pE R p) (pC R p) (pE W p) (pC W p)

/-- 全微分の t 成分 P_t = 2(R²v + 2ARu)/N（定義） -/
noncomputable def flT (N A b R : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => ((2 * (((R q * R q) * ((pE A q - (pC A q * b q)) - (A q * pC b q))) + ((2 * (A q * R q)) * (pE R q - (b q * pC R q))))) * (N q)⁻¹)

/-- 全微分の x 成分の一部 −2(N′R² + 2NRR′)/A（定義） -/
noncomputable def flX0 (N A R : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => (-((2 * ((pC N q * (R q * R q)) + ((2 * (N q * R q)) * pC R q))) * (A q)⁻¹))

/-- 全微分の x 成分 P_x = −2(N′R² + 2NRR′)/A − βP_t（定義） -/
noncomputable def flX (N A b R : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => flX0 N A R q - b q * flT N A b R q

set_option maxHeartbeats 1600000 in
/-- 計算（重）：NAR²(R₄ − ℓ²F²) = 𝓛 + ∂_tP_t + ∂_xP_x の代数。仮定：N, A, R ≠ 0 -/
theorem alg_density (l N A b Nt Nx At Ax bt bx Ntt Ntx Nxx Att Atx Axx btt btx bxx R Rt Rx Rtt Rtx Rxx W Wt Wx : ℝ) (hN0 : N ≠ 0) (hA0 : A ≠ 0) (hR0 : R ≠ 0) :
    N * A * R ^ 2 * ((2*A*Nt*bx*A⁻¹*N⁻¹^3 - 2*A*Nx*b*bx*A⁻¹*N⁻¹^3 + 2*A*b*bxx*A⁻¹*N⁻¹^2 - 2*A*btx*A⁻¹*N⁻¹^2 + 2*A*bx^2*A⁻¹*N⁻¹^2 - 2*At*Nt*A⁻¹*N⁻¹^3 + 2*At*Nx*b*A⁻¹*N⁻¹^3 - 4*At*bx*A⁻¹*N⁻¹^2 + 2*Att*A⁻¹*N⁻¹^2 - 4*Atx*b*A⁻¹*N⁻¹^2 + 2*Ax*Nt*b*A⁻¹*N⁻¹^3 - 2*Ax*Nx*b^2*A⁻¹*N⁻¹^3 + 2*Ax*Nx*A⁻¹^3*N⁻¹ + 6*Ax*b*bx*A⁻¹*N⁻¹^2 - 2*Ax*bt*A⁻¹*N⁻¹^2 + 2*Axx*b^2*A⁻¹*N⁻¹^2 - 2*Nxx*A⁻¹^2*N⁻¹) - 4 * (-Ax*Rx*A⁻¹^3 + Nx*Rx*A⁻¹^2*N⁻¹ + Rxx*A⁻¹^2 + A⁻¹*N⁻¹^2*(-At*Rt + At*Rx*b + Ax*Rt*b - Ax*Rx*b^2) + N⁻¹^3*(Nt*Rt - Nt*Rx*b - Nx*Rt*b + Nx*Rx*b^2) + N⁻¹^2*(Rt*bx - Rtt + 2*Rtx*b - 2*Rx*b*bx + Rx*bt - Rxx*b^2)) * R⁻¹
      - 2 * (-(N⁻¹ ^ 2 * (Rt - b * Rx) ^ 2) + A⁻¹ ^ 2 * Rx ^ 2) * R⁻¹ ^ 2 + 2 * R⁻¹ ^ 2
      - l ^ 2 * (4 * (-(N⁻¹ ^ 2 * (Wt - b * Wx) ^ 2) + A⁻¹ ^ 2 * Wx ^ 2) * R⁻¹ ^ 2 + 2 * (1 - W ^ 2) ^ 2 * R⁻¹ ^ 4))
      = LagR l N A b R W Nx At Ax bx Rt Rx Wt Wx + (2*A*Nt*R^2*bx*N⁻¹^2 - 4*A*Nt*R*Rt*N⁻¹^2 + 4*A*Nt*R*Rx*b*N⁻¹^2 - 2*A*R^2*btx*N⁻¹ - 4*A*R*Rt*bx*N⁻¹ + 4*A*R*Rtt*N⁻¹ - 4*A*R*Rtx*b*N⁻¹ - 4*A*R*Rx*bt*N⁻¹ + 4*A*Rt^2*N⁻¹ - 4*A*Rt*Rx*b*N⁻¹ - 2*At*Nt*R^2*N⁻¹^2 - 2*At*R^2*bx*N⁻¹ + 8*At*R*Rt*N⁻¹ - 4*At*R*Rx*b*N⁻¹ + 2*Att*R^2*N⁻¹ - 2*Atx*R^2*b*N⁻¹ + 2*Ax*Nt*R^2*b*N⁻¹^2 - 2*Ax*R^2*bt*N⁻¹ - 4*Ax*R*Rt*b*N⁻¹) + (-2*A*Nx*R^2*b*bx*N⁻¹^2 + 4*A*Nx*R*Rt*b*N⁻¹^2 - 4*A*Nx*R*Rx*b^2*N⁻¹^2 + 2*A*R^2*b*bxx*N⁻¹ + 2*A*R^2*bx^2*N⁻¹ - 4*A*R*Rt*bx*N⁻¹ - 4*A*R*Rtx*b*N⁻¹ + 12*A*R*Rx*b*bx*N⁻¹ + 4*A*R*Rxx*b^2*N⁻¹ - 4*A*Rt*Rx*b*N⁻¹ + 4*A*Rx^2*b^2*N⁻¹ + 2*At*Nx*R^2*b*N⁻¹^2 - 2*At*R^2*bx*N⁻¹ - 4*At*R*Rx*b*N⁻¹ - 2*Atx*R^2*b*N⁻¹ + 4*Ax*N*R*Rx*A⁻¹^2 - 2*Ax*Nx*R^2*b^2*N⁻¹^2 + 2*Ax*Nx*R^2*A⁻¹^2 + 6*Ax*R^2*b*bx*N⁻¹ - 4*Ax*R*Rt*b*N⁻¹ + 8*Ax*R*Rx*b^2*N⁻¹ + 2*Axx*R^2*b^2*N⁻¹ - 4*N*R*Rxx*A⁻¹ - 4*N*Rx^2*A⁻¹ - 8*Nx*R*Rx*A⁻¹ - 2*Nxx*R^2*A⁻¹) := by
  have hN : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
  have hA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  have hR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  unfold LagR
  linear_combination (A^2*R^2*A⁻¹*N⁻¹^2*(2*Nt*bx - 2*Nx*b*bx) + A^2*R^2*A⁻¹*N⁻¹*(2*b*bxx - 2*btx + 2*bx^2) + 2*A*Ax*Nx*R^2*A⁻¹^3 -
      4*A*Nx*R^2*Rx*A⁻¹^2*R⁻¹ - 2*A*Nxx*R^2*A⁻¹^2 + A*R^2*A⁻¹*N⁻¹^2*(-2*At*Nt + 2*At*Nx*b + 2*Ax*Nt*b - 2*Ax*Nx*b^2)
      + A*R^2*A⁻¹*N⁻¹*R⁻¹*(4*At*Rt - 4*At*Rx*b - 4*Ax*Rt*b + 4*Ax*Rx*b^2) + A*R^2*A⁻¹*N⁻¹*(-4*At*bx + 2*Att -
      4*Atx*b + 6*Ax*b*bx - 2*Ax*bt + 2*Axx*b^2) + A*R^2*N⁻¹^2*R⁻¹*(-4*Nt*Rt + 4*Nt*Rx*b + 4*Nx*Rt*b - 4*Nx*Rx*b^2)
      + A*R^2*N⁻¹*R⁻¹^2*(2*Rt^2 - 4*Rt*Rx*b + 2*Rx^2*b^2 + 4*Wt^2*l^2 - 8*Wt*Wx*b*l^2 + 4*Wx^2*b^2*l^2) +
      A*R^2*N⁻¹*R⁻¹*(-4*Rt*bx + 4*Rtt - 8*Rtx*b + 8*Rx*b*bx - 4*Rx*bt + 4*Rxx*b^2)) * hN + (A*R^2*N⁻¹^2*(2*Nt*bx - 2*Nx*b*bx) + A*R^2*N⁻¹*(2*b*bxx - 2*btx + 2*bx^2) + 4*Ax*N*R^2*Rx*A⁻¹^2*R⁻¹ +
      2*Ax*Nx*R^2*A⁻¹^2 - 4*N*R^2*Rxx*A⁻¹*R⁻¹ + N*R^2*A⁻¹*R⁻¹^2*(-2*Rx^2 - 4*Wx^2*l^2) - 4*Nx*R^2*Rx*A⁻¹*R⁻¹ -
      2*Nxx*R^2*A⁻¹ + R^2*N⁻¹^2*(-2*At*Nt + 2*At*Nx*b + 2*Ax*Nt*b - 2*Ax*Nx*b^2) + R^2*N⁻¹*R⁻¹*(4*At*Rt - 4*At*Rx*b
      - 4*Ax*Rt*b + 4*Ax*Rx*b^2) + R^2*N⁻¹*(-4*At*bx + 2*Att - 4*Atx*b + 6*Ax*b*bx - 2*Ax*bt + 2*Axx*b^2)) * hA + (A*N*R*R⁻¹^3*(-2*W^4*l^2 + 4*W^2*l^2 - 2*l^2) + 2*A*N*R*R⁻¹ + A*N*R⁻¹^2*(-2*W^4*l^2 + 4*W^2*l^2 - 2*l^2) +
      2*A*N + A*R*N⁻¹^2*(-4*Nt*Rt + 4*Nt*Rx*b + 4*Nx*Rt*b - 4*Nx*Rx*b^2) + A*R*N⁻¹*R⁻¹*(2*Rt^2 - 4*Rt*Rx*b +
      2*Rx^2*b^2 + 4*Wt^2*l^2 - 8*Wt*Wx*b*l^2 + 4*Wx^2*b^2*l^2) + A*R*N⁻¹*(-4*Rt*bx + 4*Rtt - 8*Rtx*b + 8*Rx*b*bx -
      4*Rx*bt + 4*Rxx*b^2) + A*N⁻¹*(2*Rt^2 - 4*Rt*Rx*b + 2*Rx^2*b^2 + 4*Wt^2*l^2 - 8*Wt*Wx*b*l^2 + 4*Wx^2*b^2*l^2) +
      4*Ax*N*R*Rx*A⁻¹^2 - 4*N*R*Rxx*A⁻¹ + N*R*A⁻¹*R⁻¹*(-2*Rx^2 - 4*Wx^2*l^2) + N*A⁻¹*(-2*Rx^2 - 4*Wx^2*l^2) -
      4*Nx*R*Rx*A⁻¹ + R*N⁻¹*(4*At*Rt - 4*At*Rx*b - 4*Ax*Rt*b + 4*Ax*Rx*b^2)) * hR

/-- 補題（重）：流れ P_t, P_x の発散の値。仮定：C² 級、N, A ≠ 0 -/
theorem fl_partials (hU : IsOpen U) {N A b R : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : N p ≠ 0) (hA0 : A p ≠ 0) :
    pE (flT N A b R) p = 2*A p*pE N p*R p^2*pC b p*(N p)⁻¹^2 - 4*A p*pE N p*R p*pE R p*(N p)⁻¹^2 + 4*A p*pE N p*R p*pC R p*b p*(N p)⁻¹^2 - 2*A p*R p^2*pE (pC b) p*(N p)⁻¹ - 4*A p*R p*pE R p*pC b p*(N p)⁻¹ + 4*A p*R p*pE (pE R) p*(N p)⁻¹ - 4*A p*R p*pE (pC R) p*b p*(N p)⁻¹ - 4*A p*R p*pC R p*pE b p*(N p)⁻¹ + 4*A p*pE R p^2*(N p)⁻¹ - 4*A p*pE R p*pC R p*b p*(N p)⁻¹ - 2*pE A p*pE N p*R p^2*(N p)⁻¹^2 - 2*pE A p*R p^2*pC b p*(N p)⁻¹ + 8*pE A p*R p*pE R p*(N p)⁻¹ - 4*pE A p*R p*pC R p*b p*(N p)⁻¹ + 2*pE (pE A) p*R p^2*(N p)⁻¹ - 2*pE (pC A) p*R p^2*b p*(N p)⁻¹ + 2*pC A p*pE N p*R p^2*b p*(N p)⁻¹^2 - 2*pC A p*R p^2*pE b p*(N p)⁻¹ - 4*pC A p*R p*pE R p*b p*(N p)⁻¹ ∧
    pC (flX N A b R) p = -2*A p*pC N p*R p^2*b p*pC b p*(N p)⁻¹^2 + 4*A p*pC N p*R p*pE R p*b p*(N p)⁻¹^2 - 4*A p*pC N p*R p*pC R p*b p^2*(N p)⁻¹^2 + 2*A p*R p^2*b p*pC (pC b) p*(N p)⁻¹ + 2*A p*R p^2*pC b p^2*(N p)⁻¹ - 4*A p*R p*pE R p*pC b p*(N p)⁻¹ - 4*A p*R p*pE (pC R) p*b p*(N p)⁻¹ + 12*A p*R p*pC R p*b p*pC b p*(N p)⁻¹ + 4*A p*R p*pC (pC R) p*b p^2*(N p)⁻¹ - 4*A p*pE R p*pC R p*b p*(N p)⁻¹ + 4*A p*pC R p^2*b p^2*(N p)⁻¹ + 2*pE A p*pC N p*R p^2*b p*(N p)⁻¹^2 - 2*pE A p*R p^2*pC b p*(N p)⁻¹ - 4*pE A p*R p*pC R p*b p*(N p)⁻¹ - 2*pE (pC A) p*R p^2*b p*(N p)⁻¹ + 4*pC A p*N p*R p*pC R p*(A p)⁻¹^2 - 2*pC A p*pC N p*R p^2*b p^2*(N p)⁻¹^2 + 2*pC A p*pC N p*R p^2*(A p)⁻¹^2 + 6*pC A p*R p^2*b p*pC b p*(N p)⁻¹ - 4*pC A p*R p*pE R p*b p*(N p)⁻¹ + 8*pC A p*R p*pC R p*b p^2*(N p)⁻¹ + 2*pC (pC A) p*R p^2*b p^2*(N p)⁻¹ - 4*N p*R p*pC (pC R) p*(A p)⁻¹ - 4*N p*pC R p^2*(A p)⁻¹ - 8*pC N p*R p*pC R p*(A p)⁻¹ - 2*pC (pC N) p*R p^2*(A p)⁻¹ := by
  have d0N := diff_of_C2 hU hN hp
  have d0A := diff_of_C2 hU hA hp
  have d0b := diff_of_C2 hU hb hp
  have d0R := diff_of_C2 hU hR hp
  have dEA := diff_of_C1 hU (pE_C1 hU hA) hp
  have dER := diff_of_C1 hU (pE_C1 hU hR) hp
  have dCN := diff_of_C1 hU (pC_C1 hU hN) hp
  have dCA := diff_of_C1 hU (pC_C1 hU hA) hp
  have dCb := diff_of_C1 hU (pC_C1 hU hb) hp
  have dCR := diff_of_C1 hU (pC_C1 hU hR) hp
  have dj : DifferentiableAt ℝ (fun q => (N q)⁻¹) p := d0N.inv hN0
  have dk : DifferentiableAt ℝ (fun q => (A q)⁻¹) p := d0A.inv hA0
  have jN := part_inv d0N hN0
  have jA := part_inv d0A hA0
  have mA : pC (pE A) p = pE (pC A) p := (mixed_symm_open hU hA hp).symm
  have mR : pC (pE R) p = pE (pC R) p := (mixed_symm_open hU hR hp).symm
  have hT := part_PT d0R d0A d0b dER dCR dEA dCA dCb dj
  have hX := part_PX d0N d0R dCN dCR dk
  have dT : DifferentiableAt ℝ (flT N A b R) p := by
    have h : ∀ {r a b rdt rdx adt adx bdx j : ℝ × ℝ → ℝ}, DifferentiableAt ℝ r p → DifferentiableAt ℝ a p →
        DifferentiableAt ℝ b p → DifferentiableAt ℝ rdt p → DifferentiableAt ℝ rdx p → DifferentiableAt ℝ adt p →
        DifferentiableAt ℝ adx p → DifferentiableAt ℝ bdx p → DifferentiableAt ℝ j p →
        DifferentiableAt ℝ (fun q => ((2 * (((r q * r q) * ((adt q - (adx q * b q)) - (a q * bdx q))) + ((2 * (a q * r q)) * (rdt q - (b q * rdx q))))) * j q)) p := by
      intros
      fun_prop
    exact h d0R d0A d0b dER dCR dEA dCA dCb dj
  have dX : DifferentiableAt ℝ (flX0 N A R) p := by
    have h : ∀ {n r ndx rdx k : ℝ × ℝ → ℝ}, DifferentiableAt ℝ n p → DifferentiableAt ℝ r p →
        DifferentiableAt ℝ ndx p → DifferentiableAt ℝ rdx p → DifferentiableAt ℝ k p →
        DifferentiableAt ℝ (fun q => (-((2 * ((ndx q * (r q * r q)) + ((2 * (n q * r q)) * rdx q))) * k q))) p := by
      intros
      fun_prop
    exact h d0N d0R dCN dCR dk
  constructor
  · have h : pE (flT N A b R) p = _ := hT.1
    rw [h, jN.1]
    ring1
  · have h1 : pC (flT N A b R) p = _ := hT.2
    have h2 : pC (flX0 N A R) p = _ := hX.2
    have h3 : pC (flX N A b R) p = pC (flX0 N A R) p - (pC b p * flT N A b R p + b p * pC (flT N A b R) p) := by
      have hd : DifferentiableAt ℝ (flX N A b R) p := dX.sub (d0b.mul dT)
      obtain ⟨t, x⟩ := p
      exact (line_pC hd).unique ((line_pC dX).sub ((line_pC d0b).mul (line_pC dT)))
    rw [h3, h1, h2, jN.2, jA.2, mA, mR]
    unfold flT
    ring1

/-- 定理（重）：シフトつきの 4 次元の作用の密度は sin θ · (𝓛 + ∂_tP_t + ∂_xP_x)/(16πG)。
    仮定：C² 級、N, A, R > 0、0 ≤ θ ≤ π、ℓ² = 4πG/g² -/
theorem dens4s_eq (hU : IsOpen U) (G g l : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) (hl : l ^ 2 = 4 * π * G / g ^ 2)
    {N A b R : ℝ × ℝ → ℝ} (W : ℝ × ℝ → ℝ) (hN : ContDiffOn ℝ 2 N U) (hA : ContDiffOn ℝ 2 A U)
    (hb : ContDiffOn ℝ 2 b U) (hR : ContDiffOn ℝ 2 R U) {p : ℝ × ℝ} (hp : p ∈ U) (hN0 : 0 < N p) (hA0 : 0 < A p)
    (hR0 : 0 < R p) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    dens4s G g N A b R W p θ = sin θ * (1 / (4 * π) * (1 / (4 * G) * (lagS l N A b R W p
      + (pE (flT N A b R) p + pC (flX N A b R) p)))) := by
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  unfold dens4s
  have hdet : √(-(gm4 (sE N A b p) (sF A b p) (sH A p) (R p) (sin θ)).det) = N p * A p * R p ^ 2 * sin θ :=
    sqrt_det_shift (N p) (A p) (b p) (R p) (sin θ) hN0 hA0 hR0 hs0
  rw [hdet]
  by_cases hs : sin θ = 0
  · rw [hs]
    ring1
  obtain ⟨c1, c2, c3⟩ := ginv_shift (N p) (A p) (b p) hN0.ne' hA0.ne'
  have g1 : sH A p / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c1
  have g2 : -(sF A b p) / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c2
  have g3 : sE N A b p / (sE N A b p * sH A p - sF A b p * sF A b p) = _ := c3
  rw [g1, g2, g3, ymFsq_block _ _ _ _ _ _ _ _ _ hs, scal4s_eq hU hN hA hb hp hN0.ne' hA0.ne' hR0.ne' θ hs]
  obtain ⟨f1, f2⟩ := fl_partials hU hN hA hb hR hp hN0.ne' hA0.ne'
  rw [f1, f2]
  have k := alg_density l (N p) (A p) (b p) (pE N p) (pC N p) (pE A p) (pC A p) (pE b p) (pC b p) (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p) (pE (pE b) p) (pE (pC b) p) (pC (pC b) p) (R p) (pE R p) (pC R p) (pE (pE R) p)
    (pE (pC R) p) (pC (pC R) p) (W p) (pE W p) (pC W p) hN0.ne' hA0.ne' hR0.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have key : l ^ 2 / (16 * π * G) = 1 / (4 * g ^ 2) := by
    rw [hl, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hg) (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hG))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hg))]
    ring1
  unfold lagS
  linear_combination (sin θ / (16 * π * G)) * k
    + (sin θ * (N p * A p * R p ^ 2) * (2*(R p)⁻¹^4*(1 - W p^2)^2 + (R p)⁻¹^2*(4*pC W p^2*(A p)⁻¹^2 - 4*(N p)⁻¹^2*(pE W p - pC W p*b p)^2))) * key

end CFT.ReducedAction
