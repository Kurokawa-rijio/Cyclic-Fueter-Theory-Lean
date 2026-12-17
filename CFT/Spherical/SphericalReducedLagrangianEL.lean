/-
  XV.11 の小命題 (b)(c)(d)：共形ゲージの縮約ラグランジアンから Euler–Lagrange の式を計算する。

  ラグランジアン（G = 1、h = −2Ω du dv、ω = ln Ω。`CFT.CAN` の冒頭の注記と同じ形）：
    𝓛 = ¼[2r²ω_uv − 4r_u r_v + 2Ω + 8ℓ²W_u W_v − 2ℓ²Ω(1 − W²)²/r²]

  場の値とその微分（ジェットの変数 r, r_u, r_v, Ω, W, W_u, W_v, ω_uv）を独立な実数として扱い、
  各変数についての偏微分を `HasDerivAt` で実際に計算する。全微分 D_u, D_v は、ジェットの変数の
  置き換え（D_u W_v = W_uv、D_u D_v(r²/2) = r r_uv + r_u r_v など）として扱う。

  示すこと：三つの Euler–Lagrange の式（の 4 倍）が、`CFT.CAN.can_el_W_of`・`can_el_r_of`・
  `can_el_Om_of` に現れる式と一致する。

  示していないこと（小命題 (a)）：共変な作用 ¼∫√−h {r²R_h + …} から、共形ゲージでこの 𝓛 に
  縮約されること（√−h R_h = 2ω_uv、部分積分による境界項の扱いなど）。
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace CFT.CANEL

/-- 共形ゲージでの縮約ラグランジアン（定義）。引数はジェットの変数で、wuv は ω_uv。 -/
noncomputable def lag (r ru rv Om W Wu Wv l wuv : ℝ) : ℝ :=
  (1 / 4) * (2 * r ^ 2 * wuv - 4 * ru * rv + 2 * Om + 8 * l ^ 2 * Wu * Wv
    - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2)

/-! ### 補題：一変数の導関数 -/

/-- 補題（計算・軽）：a x + c の導関数は a。仮定なし -/
theorem deriv_linear (a c x : ℝ) : HasDerivAt (fun x => a * x + c) a x := by
  have h := ((hasDerivAt_id' x).const_mul a).add_const c
  exact h.congr_deriv (by ring1)

/-- 補題（計算・軽）：k x⁴ + b x² + c の導関数は 4k x³ + 2b x。仮定なし -/
theorem deriv_quartic (k b c x : ℝ) :
    HasDerivAt (fun x => k * x ^ 4 + b * x ^ 2 + c) (4 * k * x ^ 3 + 2 * b * x) x := by
  have h := (((hasDerivAt_pow 4 x).const_mul k).add ((hasDerivAt_pow 2 x).const_mul b)).add_const c
  exact h.congr_deriv (by first | ring1 | (norm_num; done) | (norm_num; ring1))

/-- 補題（計算・軽）：(x²)⁻¹ の導関数は −2/x³。仮定：x ≠ 0 -/
theorem deriv_inv_sq (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x => (x ^ 2)⁻¹) (-2 / x ^ 3) x := by
  have h := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
  exact h.congr_deriv (by
    first
      | (field_simp; ring1)
      | (norm_num; field_simp; ring1)
      | (norm_num; field_simp; done)
      | (field_simp; done))

/-- 補題（計算・軽）：a x² + b (x²)⁻¹ + c の導関数は 2a x + b(−2/x³)。仮定：x ≠ 0 -/
theorem deriv_sq_invsq (a b c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x => a * x ^ 2 + b * (x ^ 2)⁻¹ + c) (2 * a * x + b * (-2 / x ^ 3)) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul a).add ((deriv_inv_sq x hx).const_mul b)).add_const c
  exact h.congr_deriv (by first | ring1 | (norm_num; done) | (norm_num; ring1))

/-! ### 各ジェット変数についての偏微分 -/

/-- 計算（中）：∂𝓛/∂W = ¼·8ℓ²ΩW(1 − W²)/r²。仮定なし（r = 0 でも Lean の割り算の規約で成り立つ） -/
theorem lag_dW (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun W => lag r ru rv Om W Wu Wv l wuv)
      ((1 / 4) * (8 * l ^ 2 * Om * W * (1 - W ^ 2) / r ^ 2)) W := by
  have hf : (fun W => lag r ru rv Om W Wu Wv l wuv)
      = fun W => (-(1 / 2) * l ^ 2 * Om / r ^ 2) * W ^ 4 + (l ^ 2 * Om / r ^ 2) * W ^ 2
          + ((1 / 4) * (2 * r ^ 2 * wuv - 4 * ru * rv + 2 * Om + 8 * l ^ 2 * Wu * Wv)
            - (1 / 2) * l ^ 2 * Om / r ^ 2) := by
    funext W; simp only [lag]; ring1
  rw [hf]
  exact (deriv_quartic _ _ _ W).congr_deriv (by ring1)

/-- 計算（軽）：∂𝓛/∂W_u = 2ℓ²W_v。仮定なし -/
theorem lag_dWu (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun Wu => lag r ru rv Om W Wu Wv l wuv) (2 * l ^ 2 * Wv) Wu := by
  have hf : (fun Wu => lag r ru rv Om W Wu Wv l wuv)
      = fun Wu => (2 * l ^ 2 * Wv) * Wu
          + (1 / 4) * (2 * r ^ 2 * wuv - 4 * ru * rv + 2 * Om
            - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2) := by
    funext Wu; simp only [lag]; ring1
  rw [hf]
  exact deriv_linear _ _ Wu

/-- 計算（軽）：∂𝓛/∂W_v = 2ℓ²W_u。仮定なし -/
theorem lag_dWv (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun Wv => lag r ru rv Om W Wu Wv l wuv) (2 * l ^ 2 * Wu) Wv := by
  have hf : (fun Wv => lag r ru rv Om W Wu Wv l wuv)
      = fun Wv => (2 * l ^ 2 * Wu) * Wv
          + (1 / 4) * (2 * r ^ 2 * wuv - 4 * ru * rv + 2 * Om
            - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2) := by
    funext Wv; simp only [lag]; ring1
  rw [hf]
  exact deriv_linear _ _ Wv

/-- 計算（軽）：∂𝓛/∂r_u = −r_v。仮定なし -/
theorem lag_dru (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun ru => lag r ru rv Om W Wu Wv l wuv) (-rv) ru := by
  have hf : (fun ru => lag r ru rv Om W Wu Wv l wuv)
      = fun ru => (-rv) * ru
          + (1 / 4) * (2 * r ^ 2 * wuv + 2 * Om + 8 * l ^ 2 * Wu * Wv
            - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2) := by
    funext ru; simp only [lag]; ring1
  rw [hf]
  exact deriv_linear _ _ ru

/-- 計算（軽）：∂𝓛/∂r_v = −r_u。仮定なし -/
theorem lag_drv (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun rv => lag r ru rv Om W Wu Wv l wuv) (-ru) rv := by
  have hf : (fun rv => lag r ru rv Om W Wu Wv l wuv)
      = fun rv => (-ru) * rv
          + (1 / 4) * (2 * r ^ 2 * wuv + 2 * Om + 8 * l ^ 2 * Wu * Wv
            - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2) := by
    funext rv; simp only [lag]; ring1
  rw [hf]
  exact deriv_linear _ _ rv

/-- 計算（軽）：∂𝓛/∂ω_uv = r²/2。仮定なし -/
theorem lag_dwuv (r ru rv Om W Wu Wv l wuv : ℝ) :
    HasDerivAt (fun wuv => lag r ru rv Om W Wu Wv l wuv) ((1 / 2) * r ^ 2) wuv := by
  have hf : (fun wuv => lag r ru rv Om W Wu Wv l wuv)
      = fun wuv => ((1 / 2) * r ^ 2) * wuv
          + (1 / 4) * (-4 * ru * rv + 2 * Om + 8 * l ^ 2 * Wu * Wv
            - 2 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 2) := by
    funext wuv; simp only [lag]; ring1
  rw [hf]
  exact deriv_linear _ _ wuv

/-- 計算（中）：∂𝓛/∂r = ¼(4rω_uv + 4ℓ²Ω(1 − W²)²/r³)。仮定：r ≠ 0 -/
theorem lag_dr (r ru rv Om W Wu Wv l wuv : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => lag r ru rv Om W Wu Wv l wuv)
      ((1 / 4) * (4 * r * wuv + 4 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 3)) r := by
  have hf : (fun r => lag r ru rv Om W Wu Wv l wuv)
      = fun r => (wuv / 2) * r ^ 2 + (-(1 / 2) * l ^ 2 * Om * (1 - W ^ 2) ^ 2) * (r ^ 2)⁻¹
          + (1 / 4) * (-4 * ru * rv + 2 * Om + 8 * l ^ 2 * Wu * Wv) := by
    funext r; simp only [lag]; ring1
  rw [hf]
  exact (deriv_sq_invsq _ _ _ r hr).congr_deriv (by ring1)

/-- 計算（中）：Ω = e^ω として ∂𝓛/∂ω = ¼(2e^ω − 2ℓ²e^ω(1 − W²)²/r²)。仮定なし -/
theorem lag_domega (r ru rv W Wu Wv l wuv ω : ℝ) :
    HasDerivAt (fun ω => lag r ru rv (Real.exp ω) W Wu Wv l wuv)
      ((1 / 4) * (2 * Real.exp ω - 2 * l ^ 2 * Real.exp ω * (1 - W ^ 2) ^ 2 / r ^ 2)) ω := by
  have hf : (fun ω => lag r ru rv (Real.exp ω) W Wu Wv l wuv)
      = fun ω => ((1 / 4) * (2 - 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)) * Real.exp ω
          + (1 / 4) * (2 * r ^ 2 * wuv - 4 * ru * rv + 8 * l ^ 2 * Wu * Wv) := by
    funext ω; simp only [lag]; ring1
  rw [hf]
  exact (((Real.hasDerivAt_exp ω).const_mul _).add_const _).congr_deriv (by ring1)

/-! ### 三つの Euler–Lagrange の式 -/

/-- XV.11 (c)（組立て定理・中）：W の Euler–Lagrange の式。
    ∂𝓛/∂W、∂𝓛/∂W_u = 2ℓ²W_v、∂𝓛/∂W_v = 2ℓ²W_u を計算し、全微分 D_u(2ℓ²W_v) = D_v(2ℓ²W_u) = 2ℓ²W_uv
    （ジェットの置き換え）を使うと、4(∂𝓛/∂W − D_u ∂𝓛/∂W_u − D_v ∂𝓛/∂W_v) は
    `CFT.CAN.can_el_W_of` の式 −16ℓ²W_uv + 8ℓ²ΩW(1 − W²)/r² に一致する。仮定なし -/
theorem el_W_from_lag (r ru rv Om W Wu Wv Wuv l wuv : ℝ) :
    HasDerivAt (fun W => lag r ru rv Om W Wu Wv l wuv)
        ((1 / 4) * (8 * l ^ 2 * Om * W * (1 - W ^ 2) / r ^ 2)) W
      ∧ HasDerivAt (fun Wu => lag r ru rv Om W Wu Wv l wuv) (2 * l ^ 2 * Wv) Wu
      ∧ HasDerivAt (fun Wv => lag r ru rv Om W Wu Wv l wuv) (2 * l ^ 2 * Wu) Wv
      ∧ 4 * ((1 / 4) * (8 * l ^ 2 * Om * W * (1 - W ^ 2) / r ^ 2)
            - 2 * l ^ 2 * Wuv - 2 * l ^ 2 * Wuv)
          = -16 * l ^ 2 * Wuv + 8 * l ^ 2 * Om * W * (1 - W ^ 2) / r ^ 2 :=
  ⟨lag_dW r ru rv Om W Wu Wv l wuv, lag_dWu r ru rv Om W Wu Wv l wuv,
    lag_dWv r ru rv Om W Wu Wv l wuv, by ring1⟩

/-- XV.11 (d)（組立て定理・中）：r の Euler–Lagrange の式。
    ∂𝓛/∂r、∂𝓛/∂r_u = −r_v、∂𝓛/∂r_v = −r_u を計算し、D_u(−r_v) = D_v(−r_u) = −r_uv を使うと、
    4(∂𝓛/∂r − D_u ∂𝓛/∂r_u − D_v ∂𝓛/∂r_v) は、ω_uv = Ω_uv/Ω − Ω_uΩ_v/Ω² のもとで
    `CFT.CAN.can_el_r_of` の式に一致する。仮定：r ≠ 0、ω_uv の式（ω = ln Ω の 2 階微分、ジェットの関係として置く） -/
theorem el_r_from_lag (r ru rv ruv Om Omu Omv Omuv W Wu Wv l wuv : ℝ) (hr : r ≠ 0)
    (hw : wuv = Omuv / Om - Omu * Omv / Om ^ 2) :
    HasDerivAt (fun r => lag r ru rv Om W Wu Wv l wuv)
        ((1 / 4) * (4 * r * wuv + 4 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 3)) r
      ∧ HasDerivAt (fun ru => lag r ru rv Om W Wu Wv l wuv) (-rv) ru
      ∧ HasDerivAt (fun rv => lag r ru rv Om W Wu Wv l wuv) (-ru) rv
      ∧ 4 * ((1 / 4) * (4 * r * wuv + 4 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 3)
            - (-ruv) - (-ruv))
          = 4 * r * (Omuv / Om - Omu * Omv / Om ^ 2) + 8 * ruv
            + 4 * l ^ 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 3 :=
  ⟨lag_dr r ru rv Om W Wu Wv l wuv hr, lag_dru r ru rv Om W Wu Wv l wuv,
    lag_drv r ru rv Om W Wu Wv l wuv, by rw [hw]; ring1⟩

/-- XV.11 (b)（組立て定理・中）：ω（Ω = e^ω）の Euler–Lagrange の式。
    𝓛 は ω_uv を含むので 2 階の式 ∂𝓛/∂ω + D_uD_v(∂𝓛/∂ω_uv) を使う。∂𝓛/∂ω_uv = r²/2 を計算し、
    D_uD_v(r²/2) = r r_uv + r_u r_v（ジェットの置き換え）を使うと、その 4 倍は
    `CFT.CAN.can_el_Om_of` の式 2(2r r_uv + 2r_u r_v) + 2Ω − 2ℓ²Ω(1 − W²)²/r²（Ω = e^ω）に一致する。仮定なし -/
theorem el_omega_from_lag (r ru rv ruv W Wu Wv l wuv ω : ℝ) :
    HasDerivAt (fun ω => lag r ru rv (Real.exp ω) W Wu Wv l wuv)
        ((1 / 4) * (2 * Real.exp ω - 2 * l ^ 2 * Real.exp ω * (1 - W ^ 2) ^ 2 / r ^ 2)) ω
      ∧ HasDerivAt (fun wuv => lag r ru rv (Real.exp ω) W Wu Wv l wuv) ((1 / 2) * r ^ 2) wuv
      ∧ 4 * ((1 / 4) * (2 * Real.exp ω - 2 * l ^ 2 * Real.exp ω * (1 - W ^ 2) ^ 2 / r ^ 2)
            + (r * ruv + ru * rv))
          = 2 * (2 * r * ruv + 2 * ru * rv) + 2 * Real.exp ω
            - 2 * l ^ 2 * Real.exp ω * (1 - W ^ 2) ^ 2 / r ^ 2 :=
  ⟨lag_domega r ru rv W Wu Wv l wuv ω, lag_dwuv r ru rv (Real.exp ω) W Wu Wv l wuv, by ring1⟩

/-! ### 小命題 (a)：共変な作用から共形ゲージの 𝓛 への縮約（曲率の段を除く） -/

/-- XV.11 (a1)(a2)(a4)（計算・中）：2 次元の計量 h = −2Ω du dv（成分 h_uu = h_vv = 0、h_uv = h_vu = −Ω、Ω > 0）では
    逆計量の成分は h^{uv} = −1/Ω（h_uv h^{uv} = 1）、√(−det h) = Ω であり、
    (∇f)² = 2h^{uv} f_u f_v を使うと、共変な作用の密度
    ¼√−h {r²R_h + 2(∇r)² + 2 − 4ℓ²(∇W)² − 2ℓ²(1 − W²)²/r²}
    は、√−h R_h = 2ω_uv のもとで縮約ラグランジアン `lag` に一致する。
    仮定：Ω > 0、Ω R = 2ω_uv（2 次元の曲率の式。小命題 (a3) として未証明のまま仮定に置く） -/
theorem cov_density_eq_lag (r ru rv Om W Wu Wv l wuv R : ℝ) (hO : 0 < Om)
    (hR : Om * R = 2 * wuv) :
    (-Om) * (-1 / Om) = 1
      ∧ Real.sqrt (-((0 : ℝ) * 0 - (-Om) * (-Om))) = Om
      ∧ (1 / 4) * Real.sqrt (-((0 : ℝ) * 0 - (-Om) * (-Om)))
          * (r ^ 2 * R + 2 * (2 * (-1 / Om) * ru * rv) + 2
            - 4 * l ^ 2 * (2 * (-1 / Om) * Wu * Wv) - 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)
        = lag r ru rv Om W Wu Wv l wuv := by
  have hO0 : Om ≠ 0 := hO.ne'
  have hsq : Real.sqrt (-((0 : ℝ) * 0 - (-Om) * (-Om))) = Om := by
    rw [show -((0 : ℝ) * 0 - (-Om) * (-Om)) = Om ^ 2 by ring1]
    exact Real.sqrt_sq hO.le
  have hinv : Om * (-1 / Om) = -1 := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by linear_combination -hinv, hsq, ?_⟩
  rw [hsq]
  simp only [lag]
  linear_combination (1 / 4) * r ^ 2 * hR + (ru * rv - 2 * l ^ 2 * Wu * Wv) * hinv

/-! ### 小命題 (a3)：2 次元の曲率 Ω R_h = 2ω_uv（h = −2Ω du dv、座標 0 = u、1 = v） -/

/-- 共形ゲージの逆計量の成分（定義）：h^{uu} = h^{vv} = 0、h^{uv} = h^{vu} = −1/Ω -/
noncomputable def ginvC (Om : ℝ) (i j : Fin 2) : ℝ := if i = j then 0 else -1 / Om

/-- 計量の成分の微分 ∂_e h_ij（定義）：h_uv = h_vu = −Ω なので ∂_u h_uv = −Ω_u、∂_v h_uv = −Ω_v、対角は 0 -/
def dgC (Ou Ov : ℝ) (e i j : Fin 2) : ℝ := if i = j then 0 else -(if e = 0 then Ou else Ov)

/-- Christoffel 記号（定義）：Γ^a_bc = ½ Σ_d h^{ad}(∂_b h_dc + ∂_c h_db − ∂_d h_bc) -/
noncomputable def chr (ginv : Fin 2 → Fin 2 → ℝ) (dg : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (a b c : Fin 2) : ℝ :=
  (1 / 2) * ∑ d, ginv a d * (dg b d c + dg c d b - dg d b c)

/-- 共形ゲージの Christoffel 記号の閉じた形（定義）：Γ^u_uu = Ω_u/Ω、Γ^v_vv = Ω_v/Ω、ほかは 0 -/
noncomputable def chrC (Ou Ov Om : ℝ) (a b c : Fin 2) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then Ou / Om else if a = 1 ∧ b = 1 ∧ c = 1 then Ov / Om else 0

/-- XV.11 (a3-1)（計算・中）：一般の公式で計算した Christoffel 記号は閉じた形 `chrC` に一致する。
    仮定：Ω ≠ 0 -/
theorem chr_conformal (Ou Ov Om : ℝ) (hO : Om ≠ 0) :
    chr (ginvC Om) (dgC Ou Ov) = chrC Ou Ov Om := by
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [chr, chrC, ginvC, dgC, Fin.sum_univ_two] <;>
    first | (field_simp; done) | (field_simp; ring1) | ring1

/-- Christoffel 記号の微分 ∂_e Γ^a_bc（ジェットの変数、定義）：
    ∂_u Γ^u_uu = A、∂_v Γ^u_uu = ω_uv、∂_u Γ^v_vv = ω_uv、∂_v Γ^v_vv = B、ほかは 0。
    ∂_v(Ω_u/Ω) = ∂_u(Ω_v/Ω) = ω_uv であることは `dchr_quotient` で示す -/
def dchrC (A B wuv : ℝ) (e a b c : Fin 2) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then (if e = 0 then A else wuv)
  else if a = 1 ∧ b = 1 ∧ c = 1 then (if e = 0 then wuv else B) else 0

/-- Ricci テンソル（定義）：R_bd = Σ_a ∂_aΓ^a_bd − Σ_a ∂_dΓ^a_ba + Σ_{a,e} Γ^a_ae Γ^e_bd − Σ_{a,e} Γ^a_de Γ^e_ba -/
def ric (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ) (dΓ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (b d : Fin 2) : ℝ :=
  ∑ a, dΓ a a b d - ∑ a, dΓ d a b a + ∑ a, ∑ e, Γ a a e * Γ e b d - ∑ a, ∑ e, Γ a d e * Γ e b a

/-- スカラー曲率（定義）：R = Σ_{b,d} h^{bd} R_bd -/
def scal (ginv : Fin 2 → Fin 2 → ℝ) (Ric : Fin 2 → Fin 2 → ℝ) : ℝ := ∑ b, ∑ d, ginv b d * Ric b d

/-- XV.11 (a3-2)（計算・中）：共形ゲージの Ricci テンソルは R_uu = R_vv = 0、R_uv = R_vu = −ω_uv。
    仮定なし（A, B は ∂_uΓ^u_uu, ∂_vΓ^v_vv で、打ち消し合う） -/
theorem ric_conformal (Ou Ov Om A B wuv : ℝ) :
    ric (chrC Ou Ov Om) (dchrC A B wuv) 0 0 = 0
      ∧ ric (chrC Ou Ov Om) (dchrC A B wuv) 1 1 = 0
      ∧ ric (chrC Ou Ov Om) (dchrC A B wuv) 0 1 = -wuv
      ∧ ric (chrC Ou Ov Om) (dchrC A B wuv) 1 0 = -wuv := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ric, chrC, dchrC, Fin.sum_univ_two] <;>
    first | ring1 | (field_simp; done) | (field_simp; ring1)

/-- XV.11 (a3)（組立て定理・中）：h = −2Ω du dv のスカラー曲率は Ω R_h = 2ω_uv。
    Christoffel 記号を一般の公式から計算し（`chr_conformal`）、Ricci テンソル（`ric_conformal`）を経て縮約する。
    仮定：Ω ≠ 0（Christoffel 記号の微分はジェットの変数 `dchrC` で与える） -/
theorem scal_conformal (Ou Ov Om A B wuv : ℝ) (hO : Om ≠ 0) :
    Om * scal (ginvC Om) (ric (chr (ginvC Om) (dgC Ou Ov)) (dchrC A B wuv)) = 2 * wuv := by
  rw [chr_conformal Ou Ov Om hO]
  obtain ⟨h00, h11, h01, h10⟩ := ric_conformal Ou Ov Om A B wuv
  simp only [scal, Fin.sum_univ_two, h00, h11, h01, h10, ginvC]
  all_goals try simp
  all_goals first | (field_simp; done) | (field_simp; ring1) | ring1

/-- XV.11 (a3-3)（計算・軽）：Γ^u_uu = Ω_u/Ω の v 微分は Ω_uv/Ω − Ω_uΩ_v/Ω²（= ω_uv、商の微分）。
    実関数 v ↦ Ω_u(v)/Ω(v) について示す。仮定：Ω(v) ≠ 0、Ω_u と Ω が v で微分可能 -/
theorem dchr_quotient (Ou Om : ℝ → ℝ) (Ouv Ov v : ℝ) (h1 : HasDerivAt Ou Ouv v)
    (h2 : HasDerivAt Om Ov v) (h0 : Om v ≠ 0) :
    HasDerivAt (fun v => Ou v / Om v) (Ouv / Om v - Ou v * Ov / Om v ^ 2) v :=
  (h1.div h2 h0).congr_deriv (by first | (field_simp; ring1) | (field_simp; done) | ring1)

/-- XV.11 (a)（組立て定理・中）：共変な作用の密度 ¼√−h{r²R_h + …} は、一般の公式で計算したスカラー曲率
    R_h（`scal_conformal`）を入れると、仮定なしに縮約ラグランジアン `lag` に一致する。仮定：Ω > 0 -/
theorem cov_density_eq_lag_computed (r ru rv Om Ou Ov A B W Wu Wv l wuv : ℝ) (hO : 0 < Om) :
    (1 / 4) * Real.sqrt (-((0 : ℝ) * 0 - (-Om) * (-Om)))
        * (r ^ 2 * scal (ginvC Om) (ric (chr (ginvC Om) (dgC Ou Ov)) (dchrC A B wuv))
          + 2 * (2 * (-1 / Om) * ru * rv) + 2
          - 4 * l ^ 2 * (2 * (-1 / Om) * Wu * Wv) - 2 * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)
      = lag r ru rv Om W Wu Wv l wuv :=
  (cov_density_eq_lag r ru rv Om W Wu Wv l wuv _ hO (scal_conformal Ou Ov Om A B wuv hO.ne')).2.2

/-! ### 小命題 (e)：全微分を実関数で確かめる（切り口 u ↦ f(u, v₀)、v ↦ f(u₀, v) の 1 変数の微分） -/

/-- XV.11 (e1)（計算・軽）：W の EL の全微分。切り口 u ↦ W_v(u, v₀) が u₀ で W_uv を微分に持てば、
    u ↦ 2ℓ²W_v(u, v₀) の微分は 2ℓ²W_uv（`el_W_from_lag` の D_u(2ℓ²W_v) = 2ℓ²W_uv）。仮定：その微分可能性 -/
theorem total_deriv_W (l : ℝ) (Wv : ℝ → ℝ) (Wuv u0 : ℝ) (h : HasDerivAt Wv Wuv u0) :
    HasDerivAt (fun u => 2 * l ^ 2 * Wv u) (2 * l ^ 2 * Wuv) u0 :=
  h.const_mul _

/-- XV.11 (e2)（計算・軽）：r の EL の全微分。u ↦ −r_v(u, v₀) の微分は −r_uv（`el_r_from_lag` の D_u(−r_v)）。
    仮定：切り口 u ↦ r_v(u, v₀) の微分可能性 -/
theorem total_deriv_r (rv : ℝ → ℝ) (ruv u0 : ℝ) (h : HasDerivAt rv ruv u0) :
    HasDerivAt (fun u => -rv u) (-ruv) u0 :=
  h.neg

/-- XV.11 (e3)（計算・軽）：ω の EL の 2 階の全微分 D_uD_v(r²/2) = r_u r_v + r r_uv。
    v の切り口で ∂_v(r²/2) = r r_v、u の切り口で ∂_u(r r_v) = r_u r_v + r r_uv（積の微分）。
    仮定：r(u₀, ·) が v₀ で、r(·, v₀) と r_v(·, v₀) が u₀ で微分可能 -/
theorem total_deriv_omega (r : ℝ → ℝ → ℝ) (rv : ℝ → ℝ) (ru ruv rv0 u0 v0 : ℝ)
    (hv : HasDerivAt (fun v => r u0 v) rv0 v0)
    (hu : HasDerivAt (fun u => r u v0) ru u0)
    (huv : HasDerivAt rv ruv u0) :
    HasDerivAt (fun v => (1 / 2) * r u0 v ^ 2) (r u0 v0 * rv0) v0
      ∧ HasDerivAt (fun u => r u v0 * rv u) (ru * rv u0 + r u0 v0 * ruv) u0 := by
  refine ⟨((hv.pow 2).const_mul (1 / 2)).congr_deriv ?_, hu.mul huv⟩
  first | ring1 | (norm_num; done) | (norm_num; ring1)

end CFT.CANEL
