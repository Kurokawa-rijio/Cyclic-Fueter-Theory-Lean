/-
  土台①の 5 段目：球対称の重力と SU(2) のゲージ場を、q ∈ S³ の一つの接続から出す（C² 級の実関数、実際の偏微分）。

  q(θ, φ) = e^{iφ/2} e^{kθ/2}、θ = q̄ dq。接続の形は一つで、
    𝒜 = θ_i + i(α_t dt + α_r dr) + (U + V̂ i) θ_⊥
    * ゲージ場：U = W（実数）、V̂ = 0、α = 0
    * 重力：U = R_r/A、V̂ = −I R_t/N、α_t = I N_r/(2A)、α_r = I A_t/(2N)（I は i, j, k と可換な虚数単位）
  示すこと：
    1. `qs_deriv`・`theta_th`・`theta_ph`・`conA_section`：q̄∂_θq = k/2、q̄∂_φq = (cos θ i − sin θ j)/2。
       `QSlice.conA` をこの q で引き戻したものが、下の成分 `cp`（α = 0、V̂ = 0）である
    2. `curv_table`：実際の偏微分で作った曲率 F = d𝒜 + 𝒜∧𝒜（`FP`・`FQ`）は表 `pT`・`qT`
       `gravity_table`：上の重力の値を入れたときの表
    3. `einSph_master`：球対称の Einstein テンソルの表 `einSph` は、その曲率から作った `QEinstein.G` に枠の成分を掛けたもの
    4. `ymF_color`：ゲージ場の強さ `YMAnsatz.ymF` は、同じ曲率の色の成分
    5. `einstein_master`：G_ij = κT_ij の 16 成分 ⇔ ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†（d = 0,…,3）
  台帳の式への適用は `SphericalConnectionLedger.lean`。

  断り：
    * 球対称の形と、U・V̂・α の値は入力。この値で捩れ 0 になることは `SphericalMatter.lean` の `spherical_torsion_free`
    * `QEin` と `einstein_master` は、微分の値についての代数の式。値が実際の偏微分のとき、F が接続の曲率であることは
      `gravity_table`、𝔉 の元の F^a については `gauge_curvature`、合わせた形は `SphericalFieldEquations.lean` の `einQ_iff` による。
      q からの引き戻しを定理にしたのは U の部分（`conA_section`）だけで、V̂・α の部分は `cq` の定義
    * Einstein の式そのものと κ は入力。Yang–Mills の方程式は次の段。極 θ = 0, π と R = 0 は含まない
-/
import CFT.Foundations.QuaternionSphericalBridge
import CFT.Junction.SliceFromQuaternions
import CFT.Spherical.EYMDCurvature

set_option maxHeartbeats 4000000

namespace CFT.QSphere

open Real Quaternion CFT.QEinstein CFT.EYMD CFT.DiagonalMetricCurvature CFT.YMAnsatz

/-! ### 切断 q(θ, φ) と θ = q̄ dq -/

/-- q = e^{iφ/2} e^{kθ/2} -/
noncomputable def qs (θ φ : ℝ) : ℍ[ℝ] :=
  ⟨cos (φ / 2) * cos (θ / 2), sin (φ / 2) * cos (θ / 2), -(sin (φ / 2) * sin (θ / 2)), cos (φ / 2) * sin (θ / 2)⟩

/-- ∂_θ q -/
noncomputable def qth (θ φ : ℝ) : ℍ[ℝ] :=
  ⟨-(cos (φ / 2) * sin (θ / 2)) / 2, -(sin (φ / 2) * sin (θ / 2)) / 2, -(sin (φ / 2) * cos (θ / 2)) / 2, cos (φ / 2) * cos (θ / 2) / 2⟩

/-- ∂_φ q -/
noncomputable def qph (θ φ : ℝ) : ℍ[ℝ] :=
  ⟨-(sin (φ / 2) * cos (θ / 2)) / 2, cos (φ / 2) * cos (θ / 2) / 2, -(cos (φ / 2) * sin (θ / 2)) / 2, -(sin (φ / 2) * sin (θ / 2)) / 2⟩

theorem half_cos (y : ℝ) : HasDerivAt (fun y => cos (y / 2)) (-sin (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).cos
theorem half_sin (y : ℝ) : HasDerivAt (fun y => sin (y / 2)) (cos (y / 2) * (1 / 2)) y := ((hasDerivAt_id y).div_const 2).sin

/-- `qth`・`qph` は q の成分の本当の偏微分 -/
theorem qs_deriv (θ φ : ℝ) :
    (HasDerivAt (fun y => (qs y φ).re) (qth θ φ).re θ ∧ HasDerivAt (fun y => (qs y φ).imI) (qth θ φ).imI θ ∧
      HasDerivAt (fun y => (qs y φ).imJ) (qth θ φ).imJ θ ∧ HasDerivAt (fun y => (qs y φ).imK) (qth θ φ).imK θ) ∧
    (HasDerivAt (fun y => (qs θ y).re) (qph θ φ).re φ ∧ HasDerivAt (fun y => (qs θ y).imI) (qph θ φ).imI φ ∧
      HasDerivAt (fun y => (qs θ y).imJ) (qph θ φ).imJ φ ∧ HasDerivAt (fun y => (qs θ y).imK) (qph θ φ).imK φ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((half_cos θ).const_mul (cos (φ / 2))).congr_deriv (by simp [qth]; ring)
  · exact ((half_cos θ).const_mul (sin (φ / 2))).congr_deriv (by simp [qth]; ring)
  · exact ((half_sin θ).const_mul (sin (φ / 2))).neg.congr_deriv (by simp [qth]; ring)
  · exact ((half_sin θ).const_mul (cos (φ / 2))).congr_deriv (by simp [qth]; ring)
  · exact ((half_cos φ).mul_const (cos (θ / 2))).congr_deriv (by simp [qph]; ring)
  · exact ((half_sin φ).mul_const (cos (θ / 2))).congr_deriv (by simp [qph]; ring)
  · exact ((half_sin φ).mul_const (sin (θ / 2))).neg.congr_deriv (by simp [qph]; ring)
  · exact ((half_cos φ).mul_const (sin (θ / 2))).congr_deriv (by simp [qph]; ring)

theorem trig2 (θ : ℝ) : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 ∧ sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
  have h : θ = 2 * (θ / 2) := by ring
  constructor
  · conv_lhs => rw [h, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  · conv_lhs => rw [h, sin_two_mul]

theorem qs_unit (θ φ : ℝ) : star (qs θ φ) * qs θ φ = 1 := by
  have h1 := sin_sq_add_cos_sq (θ / 2)
  have h2 := sin_sq_add_cos_sq (φ / 2)
  ext <;> simp [qs]
  · linear_combination (cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2) * h2 + h1
  · ring
  · ring
  · ring

/-- q̄ ∂_θ q = k/2 -/
theorem theta_th (θ φ : ℝ) : star (qs θ φ) * qth θ φ = ⟨0, 0, 0, 1 / 2⟩ := by
  have h1 := sin_sq_add_cos_sq (θ / 2)
  have h2 := sin_sq_add_cos_sq (φ / 2)
  ext <;> simp [qs, qth]
  · ring
  · ring
  · ring
  · linear_combination (cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2) / 2 * h2 + 1 / 2 * h1

/-- q̄ ∂_φ q = (cos θ i − sin θ j)/2 -/
theorem theta_ph (θ φ : ℝ) : star (qs θ φ) * qph θ φ = ⟨0, cos θ / 2, -(sin θ) / 2, 0⟩ := by
  have h2 := sin_sq_add_cos_sq (φ / 2)
  rw [(trig2 θ).1, (trig2 θ).2]
  ext <;> simp [qs, qph]
  · ring
  · linear_combination (cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2) / 2 * h2
  · linear_combination -(sin (θ / 2) * cos (θ / 2)) * h2
  · ring

/-! ### 接続の成分と曲率 -/

/-- 接続の成分（I を含まない側）の (t, r) の部分。添字は m = t, r, θ, φ と i, j, k -/
noncomputable def hP (U : ℝ × ℝ → ℝ) : Fin 4 → Fin 3 → ℝ × ℝ → ℝ :=
  ![![fun _ => 0, fun _ => 0, fun _ => 0], ![fun _ => 0, fun _ => 0, fun _ => 0],
    ![fun _ => 0, fun _ => 0, fun q => 1 / 2 * U q], ![fun _ => 1 / 2, fun q => -1 / 2 * U q, fun _ => 0]]
/-- その θ の部分 -/
noncomputable def kP : Fin 4 → Fin 3 → ℝ → ℝ := ![![k1, k1, k1], ![k1, k1, k1], ![k1, k1, k1], ![cos, sin, k1]]
/-- 接続の成分（I の係数の側）の (t, r) の部分。V̂ = −I V、α = I a -/
noncomputable def hQ (V a0 a1 : ℝ × ℝ → ℝ) : Fin 4 → Fin 3 → ℝ × ℝ → ℝ :=
  ![![a0, fun _ => 0, fun _ => 0], ![a1, fun _ => 0, fun _ => 0],
    ![fun _ => 0, fun q => 1 / 2 * V q, fun _ => 0], ![fun _ => 0, fun _ => 0, fun q => 1 / 2 * V q]]
/-- その θ の部分 -/
noncomputable def kQ : Fin 4 → Fin 3 → ℝ → ℝ := ![![k1, k1, k1], ![k1, k1, k1], ![k1, k1, k1], ![k1, k1, sin]]

/-- 接続 𝒜_m = (cp + I cq)·(i, j, k) -/
noncomputable def cp (U : ℝ × ℝ → ℝ) (x : X4) (m : Fin 4) (k : Fin 3) : ℝ := sep (hP U m k) (kP m k) x
noncomputable def cq (V a0 a1 : ℝ × ℝ → ℝ) (x : X4) (m : Fin 4) (k : Fin 3) : ℝ := sep (hQ V a0 a1 m k) (kQ m k) x

/-- 切り口の接続 `QSlice.conA` を q(θ, φ) で引き戻したものが `cp` -/
theorem conA_section (U : ℝ × ℝ → ℝ) (x : X4) (φ : ℝ) :
    CFT.QSlice.conA (fun _ => U (uv x)) 0 (qs (x 2) φ) (0, qth (x 2) φ) = ⟨0, cp U x 2 0, cp U x 2 1, cp U x 2 2⟩ ∧
    CFT.QSlice.conA (fun _ => U (uv x)) 0 (qs (x 2) φ) (0, qph (x 2) φ) = ⟨0, cp U x 3 0, cp U x 3 1, cp U x 3 2⟩ := by
  unfold CFT.QSlice.conA
  simp only [theta_th, theta_ph]
  constructor <;> ext <;> simp [CFT.QSlice.Pi, CFT.QSlice.Pp, cp, sep, hP, kP, k1] <;> ring

/-- 曲率 F_mn = ∂_m𝒜_n − ∂_n𝒜_m + [𝒜_m, 𝒜_n] の成分（I を含まない側、実際の偏微分） -/
noncomputable def FP (U V a0 a1 : ℝ × ℝ → ℝ) (x : X4) (m n : Fin 4) (k : Fin 3) : ℝ :=
  pd m (fun y => cp U y n k) x - pd n (fun y => cp U y m k) x
    + 2 * (cross (cp U x m) (cp U x n) k - cross (cq V a0 a1 x m) (cq V a0 a1 x n) k)
/-- 曲率の成分（I の係数の側） -/
noncomputable def FQ (U V a0 a1 : ℝ × ℝ → ℝ) (x : X4) (m n : Fin 4) (k : Fin 3) : ℝ :=
  pd m (fun y => cq V a0 a1 y n k) x - pd n (fun y => cq V a0 a1 y m k) x
    + 2 * (cross (cp U x m) (cq V a0 a1 x n) k + cross (cq V a0 a1 x m) (cp U x n) k)

/-- 曲率の表（I を含まない側）。x0, x1 = U_t − 2a₀V、U_r − 2a₁V、K = 1 − U² + V²、s = sin θ -/
noncomputable def pT (x0 x1 K s : ℝ) : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 0], ![0, 0, x0 / 2], ![0, -(s * x0) / 2, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, x1 / 2], ![0, -(s * x1) / 2, 0]],
    ![![0, 0, -x0 / 2], ![0, 0, -x1 / 2], ![0, 0, 0], ![-(s * K) / 2, 0, 0]],
    ![![0, s * x0 / 2, 0], ![0, s * x1 / 2, 0], ![s * K / 2, 0, 0], ![0, 0, 0]]]
/-- 曲率の表（I の係数の側）。y0, y1 = V_t − 2a₀U、V_r − 2a₁U、D = ∂_t a₁ − ∂_r a₀ -/
noncomputable def qT (y0 y1 D s : ℝ) : Fin 4 → Fin 4 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![D, 0, 0], ![0, y0 / 2, 0], ![0, 0, s * y0 / 2]],
    ![![-D, 0, 0], ![0, 0, 0], ![0, y1 / 2, 0], ![0, 0, s * y1 / 2]],
    ![![0, -y0 / 2, 0], ![0, -y1 / 2, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, -(s * y0) / 2], ![0, 0, -(s * y1) / 2], ![0, 0, 0], ![0, 0, 0]]]

theorem D1_smul (c : ℝ) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ} (h : D1 f p a b) : D1 (fun q => c * f q) p (c * a) (c * b) :=
  h.comp (k := fun y => c * y) (by simpa using (hasDerivAt_id (f p)).const_mul c)

/-- `hP` の微分の表 -/
noncomputable def hPd (u : ℝ) : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1 / 2 * u], ![0, -1 / 2 * u, 0]]
/-- `hQ` の微分の表 -/
noncomputable def hQd (v b0 b1 : ℝ) : Fin 4 → Fin 3 → ℝ := ![![b0, 0, 0], ![b1, 0, 0], ![0, 1 / 2 * v, 0], ![0, 0, 1 / 2 * v]]
noncomputable def kPd (θ : ℝ) : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![-sin θ, cos θ, 0]]
noncomputable def kQd (θ : ℝ) : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, cos θ]]

theorem k1_has (θ : ℝ) : HasDerivAt k1 0 θ := hasDerivAt_const θ 1

theorem cp_pd {U : ℝ × ℝ → ℝ} {x : X4} {Ut Ur : ℝ} (hU : D1 U (uv x) Ut Ur) (m n : Fin 4) (k : Fin 3) :
    pd m (fun y => cp U y n k) x
      = (![hPd Ut n k * kP n k (x 2), hPd Ur n k * kP n k (x 2), hP U n k (uv x) * kPd (x 2) n k, 0] : Fin 4 → ℝ) m := by
  refine pd_of_sep (Filter.EventuallyEq.refl _ _) ?_ ?_ m
  · fin_cases n <;> fin_cases k
    exacts [D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1.const 0 _,
      D1_smul (1 / 2) hU, D1.const (1 / 2) _, D1_smul (-1 / 2) hU, D1.const 0 _]
  · fin_cases n <;> fin_cases k
    exacts [k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, hasDerivAt_cos _, hasDerivAt_sin _, k1_has _]

theorem cq_pd {V a0 a1 : ℝ × ℝ → ℝ} {x : X4} {Vt Vr a00 a01 a10 a11 : ℝ} (hV : D1 V (uv x) Vt Vr) (h0 : D1 a0 (uv x) a00 a01)
    (h1 : D1 a1 (uv x) a10 a11) (m n : Fin 4) (k : Fin 3) :
    pd m (fun y => cq V a0 a1 y n k) x
      = (![hQd Vt a00 a10 n k * kQ n k (x 2), hQd Vr a01 a11 n k * kQ n k (x 2), hQ V a0 a1 n k (uv x) * kQd (x 2) n k, 0] : Fin 4 → ℝ) m := by
  refine pd_of_sep (Filter.EventuallyEq.refl _ _) ?_ ?_ m
  · fin_cases n <;> fin_cases k
    exacts [h0, D1.const 0 _, D1.const 0 _, h1, D1.const 0 _, D1.const 0 _, D1.const 0 _, D1_smul (1 / 2) hV, D1.const 0 _,
      D1.const 0 _, D1.const 0 _, D1_smul (1 / 2) hV]
  · fin_cases n <;> fin_cases k
    exacts [k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, k1_has _, hasDerivAt_sin _]

/-- 実際の偏微分で作った曲率の表 -/
theorem curv_table {U V a0 a1 : ℝ × ℝ → ℝ} {x : X4} {Ut Ur Vt Vr a00 a01 a10 a11 : ℝ} (hU : D1 U (uv x) Ut Ur)
    (hV : D1 V (uv x) Vt Vr) (h0 : D1 a0 (uv x) a00 a01) (h1 : D1 a1 (uv x) a10 a11) (m n : Fin 4) (k : Fin 3) :
    FP U V a0 a1 x m n k = pT (Ut - 2 * a0 (uv x) * V (uv x)) (Ur - 2 * a1 (uv x) * V (uv x)) (1 - U (uv x) ^ 2 + V (uv x) ^ 2) (sin (x 2)) m n k ∧
    FQ U V a0 a1 x m n k = qT (Vt - 2 * a0 (uv x) * U (uv x)) (Vr - 2 * a1 (uv x) * U (uv x)) (a10 - a01) (sin (x 2)) m n k := by
  have sc := sin_sq_add_cos_sq (x 2)
  unfold FP FQ
  rw [cp_pd hU, cp_pd hU, cq_pd hV h0 h1, cq_pd hV h0 h1]
  unfold cp cq
  constructor <;> fin_cases m <;> fin_cases n <;> fin_cases k <;>
    simp [sep, hP, kP, hQ, kQ, hPd, hQd, kPd, kQd, cross, pT, qT, k1] <;> ring

/-! ### 重力の値を入れた表 -/

/-- 重力の値での U_t − 2a₀V など。引数は N, A と、R・N・A の微分の値 -/
noncomputable def gx0 (N A At Nr Rt Rr Rtr : ℝ) : ℝ := (Rtr * A - Rr * At) / A ^ 2 - Nr / A * (Rt / N)
noncomputable def gx1 (N A At Ar Rt Rr Rrr : ℝ) : ℝ := (Rrr * A - Rr * Ar) / A ^ 2 - At / N * (Rt / N)
noncomputable def gK (N A Rt Rr : ℝ) : ℝ := 1 - (Rr / A) ^ 2 + (Rt / N) ^ 2
noncomputable def gy0 (N A Nt Nr Rt Rr Rtt : ℝ) : ℝ := (Rtt * N - Rt * Nt) / N ^ 2 - Nr / A * (Rr / A)
noncomputable def gy1 (N A At Nr Rt Rr Rtr : ℝ) : ℝ := (Rtr * N - Rt * Nr) / N ^ 2 - At / N * (Rr / A)
noncomputable def gD (N A Nt Nr At Ar Nrr Att : ℝ) : ℝ := (Att * N - At * Nt) / (2 * N ^ 2) - (Nrr * A - Nr * Ar) / (2 * A ^ 2)

theorem D1_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b c d : ℝ} (hf : D1 f p a b) (hg : D1 g p c d) (h0 : g p ≠ 0) :
    D1 (fun q => f q / g q) p ((a * g p - f p * c) / g p ^ 2) ((b * g p - f p * d) / g p ^ 2) := by
  have h := hf.mul (hg.inv h0)
  refine (h.congr ?_ ?_) <;> field_simp <;> ring

/-- N, A, R_t, R_r, N_r, A_t が点で微分でき、∂_r R_t = ∂_t R_r（= Rtr）で、N, A ≠ 0 のとき、重力の接続の曲率は表のとおり
（R が C² 級なら混合微分は一致する） -/
theorem gravity_table {N A R : ℝ × ℝ → ℝ} {x : X4} {Nt Nr At Ar Rtt Rtr Rrr Nrt Nrr Att Atr : ℝ} (hN : D1 N (uv x) Nt Nr) (hA : D1 A (uv x) At Ar)
    (hRt : D1 (du R) (uv x) Rtt Rtr) (hRr : D1 (dv R) (uv x) Rtr Rrr) (hNr : D1 (dv N) (uv x) Nrt Nrr) (hAt : D1 (du A) (uv x) Att Atr)
    (N0 : N (uv x) ≠ 0) (A0 : A (uv x) ≠ 0) (m n : Fin 4) (k : Fin 3) :
    let U := fun q => dv R q / A q
    let V := fun q => du R q / N q
    let a0 := fun q => 1 / 2 * (dv N q / A q)
    let a1 := fun q => 1 / 2 * (du A q / N q)
    FP U V a0 a1 x m n k = pT (gx0 (N (uv x)) (A (uv x)) At Nr (du R (uv x)) (dv R (uv x)) Rtr)
        (gx1 (N (uv x)) (A (uv x)) At Ar (du R (uv x)) (dv R (uv x)) Rrr) (gK (N (uv x)) (A (uv x)) (du R (uv x)) (dv R (uv x))) (sin (x 2)) m n k ∧
    FQ U V a0 a1 x m n k = qT (gy0 (N (uv x)) (A (uv x)) Nt Nr (du R (uv x)) (dv R (uv x)) Rtt)
        (gy1 (N (uv x)) (A (uv x)) At Nr (du R (uv x)) (dv R (uv x)) Rtr) (gD (N (uv x)) (A (uv x)) Nt Nr At Ar Nrr Att) (sin (x 2)) m n k := by
  intro U V a0 a1
  have h := curv_table (D1_div hRr hA A0) (D1_div hRt hN N0) (D1_smul (1 / 2) (D1_div hNr hA A0)) (D1_smul (1 / 2) (D1_div hAt hN N0)) m n k
  have e1 : dv N (uv x) = Nr := hN.2.2
  have e2 : du A (uv x) = At := hA.2.1
  rw [e1, e2] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · unfold gx0 gx1 gK
    congr 1 <;> ring
  · unfold gy0 gy1 gD
    congr 1 <;> ring

/-! ### Einstein テンソル -/

/-- 枠の成分 (N, A, R, R sin θ) -/
def ev (N A R s : ℝ) : Fin 4 → ℝ := ![N, A, R, R * s]

/-- 曲率の表を枠の成分にする -/
noncomputable def fT (N A R s : ℝ) (c : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b : Fin 4) (k : Fin 3) : ℝ := c a b k / (ev N A R s a * ev N A R s b)

theorem pT_anti (x0 x1 K s : ℝ) (a b : Fin 4) (k : Fin 3) : pT x0 x1 K s a b k = -pT x0 x1 K s b a k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [pT] <;> ring
theorem qT_anti (y0 y1 D s : ℝ) (a b : Fin 4) (k : Fin 3) : qT y0 y1 D s a b k = -qT y0 y1 D s b a k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [qT] <;> ring

theorem fT_anti (N A R s : ℝ) {c : Fin 4 → Fin 4 → Fin 3 → ℝ} (h : ∀ a b k, c a b k = -c b a k) (a b : Fin 4) (k : Fin 3) :
    fT N A R s c a b k = -fT N A R s c b a k := by
  unfold fT
  rw [h a b k, mul_comm, neg_div]

/-- 曲率の表から作った Einstein テンソル（一般の x0,…,D） -/
theorem G_table {N A R s : ℝ} (N0 : N ≠ 0) (A0 : A ≠ 0) (R0 : R ≠ 0) (s0 : s ≠ 0) (x0 x1 K y0 y1 D : ℝ) (a b : Fin 4) :
    G (fT N A R s (pT x0 x1 K s)) (fT N A R s (qT y0 y1 D s)) a b
      = (![![K / R ^ 2 - 2 * x1 / (A * R), -(2 * y1) / (A * R), 0, 0],
           ![-(2 * x0) / (N * R), -(K / R ^ 2) - 2 * y0 / (N * R), 0, 0],
           ![0, 0, x1 / (A * R) - y0 / (N * R) - 2 * D / (N * A), 0],
           ![0, 0, 0, x1 / (A * R) - y0 / (N * R) - 2 * D / (N * A)]] : Fin 4 → Fin 4 → ℝ) a b := by
  fin_cases a <;> fin_cases b <;> simp [G, Sc, Ric, CFT.QEinstein.Om, eta, fT, ev, pT, qT, Fin.sum_univ_four] <;> field_simp <;> ring

/-- 球対称の Einstein テンソルの表は、四元数の曲率から作った G に枠の成分を掛けたもの（値だけの式） -/
theorem einSph_master {N A R s : ℝ} (N0 : N ≠ 0) (A0 : A ≠ 0) (R0 : R ≠ 0) (s0 : s ≠ 0)
    (c Nt Nr At Ar Rt Rr Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr : ℝ) (b d : Fin 4) :
    einSph N A R s c Nt Nr At Ar Rt Rr Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr b d
      = ev N A R s b * ev N A R s d
        * G (fT N A R s (pT (gx0 N A At Nr Rt Rr Rtr) (gx1 N A At Ar Rt Rr Rrr) (gK N A Rt Rr) s))
            (fT N A R s (qT (gy0 N A Nt Nr Rt Rr Rtt) (gy1 N A At Nr Rt Rr Rtr) (gD N A Nt Nr At Ar Nrr Att) s)) b d := by
  rw [G_table N0 A0 R0 s0]
  fin_cases b <;> fin_cases d <;> simp [einSph, ev, gx0, gx1, gK, gy0, gy1, gD] <;> field_simp <;> ring

/-- F∧E − E∧F* を実数の成分で書いたもの -/
theorem FE_sub (p q : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b c : Fin 4) :
    FE p q a b c - EF p q a b c = vec (fun i => CFT.QEinstein.Om (p a b) (q a b) i c + CFT.QEinstein.Om (p b c) (q b c) i a
      + CFT.QEinstein.Om (p c a) (q c a) i b) := by
  rw [← vec_add, ← vec_add, ← act, ← act, ← act]
  unfold FE EF
  abel

theorem FE_eq {p q : Fin 4 → Fin 4 → Fin 3 → ℝ} {a b c : Fin 4} (h : ∀ i, CFT.QEinstein.Om (p a b) (q a b) i c
    + CFT.QEinstein.Om (p b c) (q b c) i a + CFT.QEinstein.Om (p c a) (q c a) i b = 0) : FE p q a b c = EF p q a b c := by
  rw [← sub_eq_zero, FE_sub, ← vec_zero]
  exact congrArg vec (funext h)

/-- 第 1 Bianchi の式は、四つの組 (1,2,3)、(0,2,3)、(0,1,3)、(0,1,2) で足りる -/
theorem dual_eq {p q : Fin 4 → Fin 4 → Fin 3 → ℝ}
    (h0 : ∀ i, CFT.QEinstein.Om (p 1 2) (q 1 2) i 3 + CFT.QEinstein.Om (p 2 3) (q 2 3) i 1 + CFT.QEinstein.Om (p 3 1) (q 3 1) i 2 = 0)
    (h1 : ∀ i, CFT.QEinstein.Om (p 0 2) (q 0 2) i 3 + CFT.QEinstein.Om (p 2 3) (q 2 3) i 0 + CFT.QEinstein.Om (p 3 0) (q 3 0) i 2 = 0)
    (h2 : ∀ i, CFT.QEinstein.Om (p 0 1) (q 0 1) i 3 + CFT.QEinstein.Om (p 1 3) (q 1 3) i 0 + CFT.QEinstein.Om (p 3 0) (q 3 0) i 1 = 0)
    (h3 : ∀ i, CFT.QEinstein.Om (p 0 1) (q 0 1) i 2 + CFT.QEinstein.Om (p 1 2) (q 1 2) i 0 + CFT.QEinstein.Om (p 2 0) (q 2 0) i 1 = 0)
    (d : Fin 4) : dual (FE p q) d = dual (EF p q) d := by
  fin_cases d
  · exact FE_eq h0
  · exact congrArg Neg.neg (FE_eq h1)
  · exact FE_eq h2
  · exact congrArg Neg.neg (FE_eq h3)

/-- 第 1 Bianchi の式 -/
theorem master_bianchi {N A R s : ℝ} (N0 : N ≠ 0) (A0 : A ≠ 0) (R0 : R ≠ 0) (s0 : s ≠ 0) {x0 x1 K y0 y1 D : ℝ} (h : x0 * A = y1 * N) (d : Fin 4) :
    dual (FE (fT N A R s (pT x0 x1 K s)) (fT N A R s (qT y0 y1 D s))) d = dual (EF (fT N A R s (pT x0 x1 K s)) (fT N A R s (qT y0 y1 D s))) d := by
  have h' : x0 = y1 * N / A := by field_simp; linarith
  subst h'
  refine dual_eq (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) d <;>
    fin_cases i <;> simp [CFT.QEinstein.Om, fT, ev, pT, qT] <;> field_simp <;> ring

/-! ### ゲージ場 -/

/-- 色の成分：X₁ = k/2、X₂ = −j/2、X₃ = i/2（[X₁, X₂] = X₃ など） -/
def color (a : Fin 3) (v : Fin 3 → ℝ) : ℝ := (![2 * v 2, -(2 * v 1), 2 * v 0] : Fin 3 → ℝ) a

/-- ゲージ場の強さは、同じ曲率の色の成分（U = W、V = 0、α = 0） -/
theorem ymF_color (W We Wc u v : ℝ) (a : Fin 3) (i j : Fin 4) : ymF W We Wc u v a i j = color a (pT We Wc (1 - W ^ 2) u i j) := by
  rw [ymF_eq]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [ymFt, color, pT] <;> ring

/-- ゲージ場の曲率（実際の偏微分）の色の成分は `ymF` -/
theorem gauge_curvature {W : ℝ × ℝ → ℝ} {x : X4} {We Wc : ℝ} (hW : D1 W (uv x) We Wc) (v : ℝ) (a : Fin 3) (i j : Fin 4) :
    color a (FP W (fun _ => 0) (fun _ => 0) (fun _ => 0) x i j) = ymF (W (uv x)) We Wc (sin (x 2)) v a i j := by
  rw [ymF_color]
  congr 1
  funext k
  rw [(curv_table hW (D1.const 0 _) (D1.const 0 _) (D1.const 0 _) i j k).1]
  simp

/-- 枠で見た電場 -/
noncomputable def El (N R We : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, -We / (N * R), 0], ![0, 0, -We / (N * R)], ![0, 0, 0]]
/-- 枠で見た磁場 -/
noncomputable def Bl (A R W Wc : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, 0, Wc / (A * R)], ![0, -Wc / (A * R), 0], ![-(1 - W ^ 2) / R ^ 2, 0, 0]]

open Matrix in
theorem ymT_master {N A R s : ℝ} (N0 : N ≠ 0) (A0 : A ≠ 0) (R0 : R ≠ 0) (s0 : s ≠ 0) (W We Wc c : ℝ) (i j : Fin 4) :
    ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (ymF W We Wc s c) i j
      = ev N A R s i * ev N A R s j * ∑ a, T (El N R We a) (Bl A R W Wc a) i j := by
  have e0 : ∀ i, ev N A R s i ≠ 0 := by
    intro i; fin_cases i
    · exact N0
    · exact A0
    · exact R0
    · exact mul_ne_zero R0 s0
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (ev N A R s)
  let K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => (ev N A R s i)⁻¹
  have MK : M * K = 1 := by
    show Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (e0 i))
  have g1 : diagMetric (sphH N A R s) = met M := by
    funext i j
    show _ = met (Matrix.diagonal _) i j
    rw [met_diag]
    unfold diagMetric
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, if_pos rfl]
      fin_cases i <;> simp [sphH, ev] <;> ring
    · rw [Matrix.diagonal_apply_ne _ h, if_neg h]
  have g2 : diagInv (sphH N A R s) = imet K := by
    funext i j
    show _ = imet (Matrix.diagonal _) i j
    rw [imet_diag]
    unfold diagInv
    by_cases h : i = j
    · subst h
      rw [Matrix.diagonal_apply_eq, if_pos rfl]
      fin_cases i <;> simp [sphH, ev] <;> field_simp <;> ring
    · rw [Matrix.diagonal_apply_ne _ h, if_neg h]
  have g3 : ymF W We Wc s c = fun a => Fc M (El N R We a) (Bl A R W Wc a) := by
    funext a i j
    show _ = ((Matrix.diagonal (ev N A R s))ᵀ * Fh _ _ * Matrix.diagonal (ev N A R s) : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [ymF_eq, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [ymFt, Fh, El, Bl, ev] <;> field_simp <;> ring
  rw [g1, g2, g3, ymT_frame MK]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · show Matrix.diagonal _ i i * Matrix.diagonal _ j j * _ = _
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · intro y _ hy
    show _ * Matrix.diagonal _ y j * _ = _
    rw [Matrix.diagonal_apply_ne _ hy]; ring
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    show Matrix.diagonal _ x i * _ * _ = _
    rw [Matrix.diagonal_apply_ne _ hx]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 16 成分 ⇔ 四元数の式 -/

/-- 四元数の Einstein の式 ⋆(F∧E)_d = −(Iκ/4) η_d Σ_色 𝔉 B_d 𝔉†（d = 0,…,3）。F は重力の接続の曲率、𝔉 はゲージ場の E + IB -/
def QEin (κ N A R s Nt Nr At Ar Rt Rr Nrr Att Rtt Rtr Rrr W We Wc : ℝ) : Prop :=
  ∀ d, dual (FE (fT N A R s (pT (gx0 N A At Nr Rt Rr Rtr) (gx1 N A At Ar Rt Rr Rrr) (gK N A Rt Rr) s))
      (fT N A R s (qT (gy0 N A Nt Nr Rt Rr Rtt) (gy1 N A At Nr Rt Rr Rtr) (gD N A Nt Nr At Ar Nrr Att) s))) d
    = (-(Complex.I * κ / 4) * (eta d : ℝ)) • ∑ a, CFT.QEinstein.im (El N R We a) (Bl A R W Wc a) * B d * dag (CFT.QEinstein.im (El N R We a) (Bl A R W Wc a))

theorem einstein_master {N A R s : ℝ} (N0 : N ≠ 0) (A0 : A ≠ 0) (R0 : R ≠ 0) (s0 : s ≠ 0)
    (κ c Nt Nr At Ar Rt Rr Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr W We Wc : ℝ) :
    (∀ i j, einSph N A R s c Nt Nr At Ar Rt Rr Ntt Ntr Nrr Att Atr Arr Rtt Rtr Rrr i j
        = κ * ymT (diagMetric (sphH N A R s)) (diagInv (sphH N A R s)) (ymF W We Wc s c) i j) ↔
      QEin κ N A R s Nt Nr At Ar Rt Rr Nrr Att Rtt Rtr Rrr W We Wc := by
  have e0 : ∀ i, ev N A R s i ≠ 0 := by
    intro i; fin_cases i
    · exact N0
    · exact A0
    · exact R0
    · exact mul_ne_zero R0 s0
  have hb : gx0 N A At Nr Rt Rr Rtr * A = gy1 N A At Nr Rt Rr Rtr * N := by
    unfold gx0 gy1; field_simp; ring
  unfold QEin
  rw [← einstein_iff (fT_anti N A R s (pT_anti _ _ _ s)) (fT_anti N A R s (qT_anti _ _ _ s)) (master_bianchi N0 A0 R0 s0 hb) κ]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [einSph_master N0 A0 R0 s0, ymT_master N0 A0 R0 s0]
  constructor
  · intro h
    refine mul_left_cancel₀ (mul_ne_zero (e0 i) (e0 j)) (h.trans ?_)
    ring
  · intro h
    rw [h]
    ring

end CFT.QSphere
