/-
  外部定理依存の幾何学内閉鎖・軽い葉の一束。
  外部依存のうち軽い葉を、この幾何学の言語で閉じる。

  (1) C4-1・C4-2（Gleason の入口）：枠関数の2次形式表示の逆向き。
      対称行列 A の2次形式 n ↦ nᵀAn は、任意の直交基底で和が tr A になり、
      tr A = 1 なら枠関数の公理（直交基底で和1、f(−n) = f(n)）をみたす。
      Gleason 本体（逆：枠関数が2次形式で書けること、連続性 C4-3）は残る。
      監査結果：命題帳で dim ≥ 3 の Born 規則を実際に使う項目は Q5 自身と
      土台リストの該当葉のみで、対称な場合の状態空間 CP¹ では ℂ² の
      冪の一意性まで自前で閉じている（Q5-1）。多モードで要る場面が
      特定されるまでは C4-3 の解析は後段に置ける。
  (2) C5-2（スピン統計の位相的入口）：交換＝相対方向に垂直な軸の π 回転の
      具体構成。単位虚四元数 u について rotQ u π = u、その二乗は −1
      （2π 回転の元）。共役作用は u 自身を固定し、u と反交換する虚方向 v を
      −v に送る。交換の道のホモトピー（C5-3）と局所性からの導出（C5-6、
      要否判定つき）は残る。
  (3) B10-1・B10-2（指数の直接計算の入口）：既存の Lichnerowicz 型自前計算
      （`CFT.Foundations.LichnerowiczIndexZero` の index_zero・no_zero_mode、
      `CFT.Quantum.QG12Lichnerowicz`）に加え、端点幾何（S⁴ 型）の
      ディラック・スペクトルの重複度算術 4·C(k+3,3) = 4,16,40,80 と
      固有値 ±(k+2)（二乗 ≥ 4、零モードなし）を記録する。
      スペクトルそのものの S³ 調和解析からの導出と、真の鞍点での
      L² 零モード（QG18 依存）は残る。
  (4) C1-2 の核・C1-5 の判定（Lovelock 完全版）：4次元で反対称化が
      5指標で消えることの組合せ論的核（Fin 5 → Fin 4 は単射でない）。
      C1-5 の判定：統合作用の一意性に要るのは対称な場合の作用の分類であり、
      線形曲率の場合（自前化済み）と対称な場合の Utiyama・不変テンソル分類
      （核は自前化済み）で足りる。一般の Lovelock 完全版は非対称な場合の
      課題として切り分ける。Gauss–Bonnet 項の変分消滅の成分計算は残る。
  (5) B-13（R4 鏡像の輸送核）：拘束 C_v の伝播 ∂_u C_v = −(r_u/r)C_v の
      積分因子形（C_v·r は u-定数）と、首データでの C_v = 0 の代数核、
      初期値 0 から内部で C_v = 0 が従う組立て。局所化の鎖の鏡像
      （R4 段取り (d)）は残る。文献（Rendall・Luk）は枠組みの参照であり、
      証明はこのくさび系の内部で閉じる。
  (6) B-6（QG15 同定の算術核）：n = 2 の殻の縮退 2(n²−1) = 6 = 3+3
      （左不変3＋右不変3）、一様モード 9 = 3×3 のうち J = 0 の1モードの
      調和零点 ½ω = 1（ω = 2）、二重数えの差し引き E_tot = E₀ + (Σ − 1)
      の算術。規格化照合は QG15-8.2/8.3 で確定済み（命題帳）。
  (7) C-10/C-13/C-14/C-15（解析の格上げの核）：
      C-10 モードごとの有限次元化（有限モード和の変分はモードごとの和）、
      C-13 完備化の有限段（可和な重みの部分和の収束、有限台では最終的に定数）、
      C-14 作用素極限の有限次元核（有限集合上の点別収束は一様収束＝強収束）、
      C-15 誤差評価（|1/(1+x) − (1−x)| ≤ x²、1/c² → 0）。
      連続体一般の解析（無限モードの完備化そのもの等）は残る。
  B-5（Ashtekar 接続ミニ超空間の文献確認）は判定として記録する：
  dc/dη = i(c²−2c) 自体はこの幾何学側で導出済み（FND-033）であり、
  残るのは k = 1 の文献 [10,11] の確認という読む作業で、導出対象ではない。
-/
import Mathlib
import CFT.Geometry.F8SpinStatistics

namespace CFT.ExternalLight

open Matrix Filter Topology Quaternion

/-! ## (1) C4-1・C4-2：枠関数の2次形式表示（逆向き） -/

/-- 対称行列（密度行列の実形）の2次形式。枠関数の候補。 -/
noncomputable def frameQuad (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : ℝ :=
  n ⬝ᵥ (A *ᵥ n)

theorem frameQuad_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    frameQuad A (-n) = frameQuad A n := by
  simp [frameQuad, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]

theorem frameQuad_std_basis_sum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, frameQuad A (Pi.single i 1) = Matrix.trace A := by
  simp [frameQuad, Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec,
    Finset.sum_apply, Pi.single_apply]

/-- 直交基底（直交行列 P の列）での和はトレースに等しい。 -/
theorem frameQuad_orthonormal_sum (A P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : Pᵀ * P = 1) :
    ∑ i, frameQuad A (fun j => P j i) = Matrix.trace A := by
  have hPP : P * Pᵀ = 1 := Matrix.mul_eq_one_comm.mp hP
  have hentry : ∀ i, frameQuad A (fun j => P j i) = (Pᵀ * A * P) i i := by
    intro i
    simp [frameQuad, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl (fun i _ => hentry i)]
  have : ∑ i, (Pᵀ * A * P) i i = Matrix.trace (Pᵀ * A * P) := rfl
  rw [this, Matrix.trace_mul_cycle, hPP, Matrix.one_mul]

/-- tr A = 1 なら2次形式は枠関数の公理（直交基底で和1）をみたす。 -/
theorem frameQuad_is_frame_function (A P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : Pᵀ * P = 1) (htr : Matrix.trace A = 1) :
    ∑ i, frameQuad A (fun j => P j i) = 1 := by
  rw [frameQuad_orthonormal_sum A P hP, htr]

/-! ## (2) C5-2：交換＝π 回転の具体構成 -/

/-- π 回転の元 u の二乗は −1（2π 回転の元）。 -/
theorem exchange_pi_sq (u : ℍ[ℝ]) (hre : u.re = 0) (hu : u * u = -1) :
    CFT.F8.rotQ u Real.pi * CFT.F8.rotQ u Real.pi = -1 := by
  rw [CFT.F8.rotQ_pi u hre]
  exact hu

/-- 共役作用は軸 u 自身を固定する（u² = −1 のとき u⁻¹ = −u）。 -/
theorem exchange_conj_axis (u : ℍ[ℝ]) (hu : u * u = -1) :
    u * u * (-u) = u := by
  have : u * u * (-u) = -(u * u * u) := by noncomm_ring
  rw [this, mul_assoc, hu]
  simp

/-- 共役作用は u と反交換する方向 v を −v に送る：
    相対方向の反転が π 回転で実現される。 -/
theorem exchange_conj_perp (u v : ℍ[ℝ]) (hu : u * u = -1)
    (hanti : u * v = - (v * u)) :
    u * v * (-u) = -v := by
  have h1 : u * v * (-u) = - (u * v * u) := by noncomm_ring
  rw [h1, hanti]
  have h2 : - (v * u) * u = - (v * (u * u)) := by noncomm_ring
  rw [h2, hu]
  simp

/-! ## (3) B10-2：端点幾何のディラック・スペクトルの算術 -/

/-- S⁴ 型端点でのディラック固有値 ±(k+2) の重複度 4·C(k+3,3)。 -/
def endpointMult (k : ℕ) : ℕ := 4 * Nat.choose (k + 3) 3

theorem endpointMult_values :
    endpointMult 0 = 4 ∧ endpointMult 1 = 16 ∧
    endpointMult 2 = 40 ∧ endpointMult 3 = 80 := by
  decide

theorem endpointMult_pos (k : ℕ) : 0 < endpointMult k := by
  unfold endpointMult
  apply Nat.mul_pos (by norm_num)
  exact Nat.choose_pos (by omega)

/-- 固有値の二乗は 4 以上。端点では零モードなし。 -/
theorem endpoint_eigenvalue_sq_ge (k : ℕ) :
    (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 ∧ ((k : ℝ) + 2) ≠ 0 := by
  constructor
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity

/-! ## (4) C1-2 の核：4次元で5指標の反対称化は消える -/

/-- 5つの指標を4次元に割り当てると必ず重複する。
    Gauss–Bonnet 型の高階項が4次元で全微分になる組合せ論的核。 -/
theorem five_indices_repeat (f : Fin 5 → Fin 4) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  exact Fintype.exists_ne_map_eq_of_card_lt f (by decide)

theorem antisym_two_form_count : Nat.choose 4 2 = 6 := by decide

/-! ## (5) B-13：R4 鏡像の輸送核 -/

/-- 拘束 C_v の式：r_vv − (Ω_v/Ω) r_v + 2 W_v²/r。 -/
noncomputable def cvFormula (rvv Ωv Ω rv Wv r : ℝ) : ℝ :=
  rvv - (Ωv / Ω) * rv + 2 * Wv ^ 2 / r

/-- 首データ（r 定数・W 定数）では C_v = 0。R4 段取り (b) の代数核。 -/
theorem cv_neck_zero (Ωv Ω r : ℝ) : cvFormula 0 Ωv Ω 0 0 r = 0 := by
  simp [cvFormula]

/-- 輸送方程式 ∂_u C_v = −(r_u/r) C_v の積分因子形：
    C_v·r の微分は消える。R4 段取り (c) の核（R1 の鏡像）。 -/
theorem cv_transport_integrating_factor (cv r : ℝ → ℝ) (u : ℝ)
    (hcv : DifferentiableAt ℝ cv u) (hr : DifferentiableAt ℝ r u)
    (hr0 : r u ≠ 0)
    (htransport : deriv cv u = - (deriv r u / r u) * cv u) :
    deriv (fun x => cv x * r x) u = 0 := by
  rw [deriv_mul hcv hr, htransport]
  field_simp
  ring

/-- 初期値 C_v = 0 と積 C_v·r の定数性から内部で C_v = 0。 -/
theorem cv_zero_of_initial (cv r : ℝ → ℝ) (u u₀ : ℝ)
    (hconst : cv u * r u = cv u₀ * r u₀) (hinit : cv u₀ = 0)
    (hr0 : r u ≠ 0) : cv u = 0 := by
  rw [hinit, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right hr0

/-! ## (6) B-6：QG15 同定の算術核 -/

theorem qg15_shell_two_degeneracy : 2 * (2 ^ 2 - 1) = 6 ∧ (3 : ℕ) + 3 = 6 := by
  decide

theorem qg15_uniform_modes : (3 : ℕ) * 3 = 9 := by decide

/-- J = 0 の1モードの調和零点 ½ω = 1（ω = 2、単位 ħ/ℓ）。 -/
theorem qg15_zero_point_subtract : (1 : ℝ) / 2 * 2 = 1 := by norm_num

/-- 二重数えの差し引き：E_tot = E₀ + (Σ − 1)。 -/
theorem qg15_double_counting (E₀ S : ℝ) :
    E₀ + S - 1 = E₀ + (S - 1) := by ring

/-! ## (7) C-10/C-13/C-14/C-15：解析の格上げの核 -/

/-- C-10：有限モード和の変分はモードごとの変分の和。
    連続体ディラック作用も対称な場合にはモードごとに有限次元化される。 -/
theorem finite_mode_variation {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (x : ι → ℝ) (h : ι → ℝ) :
    (∑ i ∈ s, f i (x i + h i)) - (∑ i ∈ s, f i (x i))
      = ∑ i ∈ s, (f i (x i + h i) - f i (x i)) := by
  rw [Finset.sum_sub_distrib]

/-- C-13：可和な重みの部分和は収束する（完備化の有限段）。 -/
theorem completion_partial_sums {w : ℕ → ℝ} {s : ℝ} (h : HasSum w s) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, w i) atTop (𝓝 s) :=
  h.tendsto_sum_nat

/-- C-13：有限台の重みでは部分和は最終的に定数（代数的 Fock の段）。 -/
theorem completion_finite_support {w : ℕ → ℝ} {N : ℕ} (hw : ∀ i ≥ N, w i = 0) :
    ∀ n ≥ N, (∑ i ∈ Finset.range n, w i) = ∑ i ∈ Finset.range N, w i := by
  intro n hn
  exact Finset.sum_range_add_sum_Ico w hn ▸ by
    rw [Finset.sum_eq_zero (fun i hi => hw i (Finset.mem_Ico.mp hi).1), add_zero]

/-- C-14：有限集合上の点別収束は一様収束（有限次元では強収束と一致）。
    作用素レベルの非相対論極限の有限次元核。 -/
theorem finite_dim_operator_limit {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun c => f c i) atTop (𝓝 (g i))) :
    Tendsto f atTop (𝓝 g) :=
  tendsto_pi_nhds.mpr h

/-- C-15：誤差評価 |1/(1+x) − (1−x)| ≤ x²（x ≥ 0）。 -/
theorem limit_error_bound {x : ℝ} (hx : 0 ≤ x) :
    |1 / (1 + x) - (1 - x)| ≤ x ^ 2 := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have heq : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos h1]
  rw [div_le_iff₀ h1]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx]

/-- C-15：補正項 1/c² は c → ∞ で消える。 -/
theorem limit_inv_sq_tendsto :
    Tendsto (fun c : ℝ => 1 / c ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  simpa [one_div] using h

end CFT.ExternalLight
