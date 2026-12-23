/-
  鍵 K1（共通の土台）：曲率の計算に使う微分の表が、実際の計量の成分の偏微分であること。

  球対称な計量 g = −N²dt² + A²dx² + R²(dθ² + sin²θ dφ²)（N, A, R は (t, x) の関数）の曲率は、
  `CFT.DiagonalMetricCurvature.sphJet` の表（成分 `sphH`、1 階微分 `sphDh`、2 階微分 `sphDdh`）から計算する。
  表の中身は手で書いた式なので、それが成分の関数を座標で微分したものに等しいことをここで確かめる。
  * `sphDh_realized`：∂_e h_i（e = t, x, θ, φ）は `sphDh` の e 行 i 列。
  * `sphDdh_realized`：1 階微分の表をもう一度 ∂_e で微分したものは `sphDdh` の値。
  混合偏微分は対称性 ∂_t∂_x f = ∂_x∂_t f（C² 級）で一つの値にまとめる（`mixed_symm_open`）。
  種類：定理。仮定：N, A, R は開集合 U の上で C² 級。
-/
import CFT.Geometry.DiagonalMetricCurvature
import CFT.Quantum.NeckKillingFields

namespace CFT.ReducedAction -- 球対称の縮約（実関数）

open Real Set Filter Topology CFT.DiagonalMetricCurvature CFT.DAlembert CFT.NeckIsometry

variable {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-! ### 開集合の上の偏微分 -/

/-- 補題（軽）：C² 級なら各点で微分可能 -/
theorem diff_of_C2 (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)

/-- 補題（軽）：C¹ 級なら各点で微分可能 -/
theorem diff_of_C1 (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt le_rfl

/-- 補題（軽）：C² 級関数の ∂_t は C¹ 級 -/
theorem pE_C1 (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (pE f) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- 補題（軽）：C² 級関数の ∂_x は C¹ 級 -/
theorem pC_C1 (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (pC f) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- 補題（軽）：C¹ 級関数の ∂_t は連続 -/
theorem pE_cont (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (pE f) U :=
  (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-- 補題（軽）：C¹ 級関数の ∂_x は連続 -/
theorem pC_cont (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (pC f) U :=
  (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-- 補題（軽）：t 方向の直線に沿った微分は ∂_t f -/
theorem line_pE {t x : ℝ} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s : ℝ => f (s, x)) (pE f (t, x)) t :=
  HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) t hf.hasFDerivAt (line_E x t)

/-- 補題（軽）：x 方向の直線に沿った微分は ∂_x f -/
theorem line_pC {t x : ℝ} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s : ℝ => f (t, s)) (pC f (t, x)) x :=
  HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s : ℝ => ((t, s) : ℝ × ℝ)) x hf.hasFDerivAt (line_C t x)

/-- 補題（中）：混合偏微分の対称性 ∂_t∂_x f = ∂_x∂_t f。仮定：f は開集合 U の上で C² 級 -/
theorem mixed_symm_open (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    pE (pC f) p = pC (pE f) p := by
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    (hf.contDiffAt (hU.mem_nhds hp)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := (hC1.differentiableAt le_rfl).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 p, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact (diff_of_C2 hU hf hy).hasFDerivAt
  have hs := second_derivative_symmetric_of_eventually hev hd (1, 0) (0, 1)
  have key : ∀ a b : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q a) p b = fderiv ℝ (fderiv ℝ f) p b a := by
    intro a b
    have h1 := hd.clm_apply (hasFDerivAt_const a p)
    rw [h1.fderiv]
    simp
  show fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [key, key]
  exact hs

/-! ### 微分の表 -/

/-- 1 階微分の表を曲線に沿って微分した値（定義）。' のついた引数は各成分の微分 -/
def dhRate (N A R s c Nt Nx At Ax Rt Rx N' A' R' s' c' Nt' Nx' At' Ax' Rt' Rx' : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  ![![-2 * (N' * Nt + N * Nt'), 2 * (A' * At + A * At'), 2 * (R' * Rt + R * Rt'),
      2 * (R' * Rt + R * Rt') * s ^ 2 + 4 * R * Rt * s * s'],
    ![-2 * (N' * Nx + N * Nx'), 2 * (A' * Ax + A * Ax'), 2 * (R' * Rx + R * Rx'),
      2 * (R' * Rx + R * Rx') * s ^ 2 + 4 * R * Rx * s * s'],
    ![0, 0, 0, 4 * R * R' * s * c + 2 * R ^ 2 * (s' * c + s * c')],
    ![0, 0, 0, 0]]

/-- 補題（軽）：4 成分の表の等号 -/
theorem vec4 {a b c d a' b' c' d' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') :
    (![a, b, c, d] : Fin 4 → ℝ) = ![a', b', c', d'] := by rw [h0, h1, h2, h3]

/-- 補題（軽）：4 行の表の等号 -/
theorem row4 {a b c d a' b' c' d' : Fin 4 → ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') :
    (![a, b, c, d] : Fin 4 → Fin 4 → ℝ) = ![a', b', c', d'] := by rw [h0, h1, h2, h3]

section Tables

variable (N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx : ℝ)

/-- 計算（軽）：`sphDh` の 0 行 -/
theorem sphDh_row0 : (![-2 * N * Nt, 2 * A * At, 2 * R * Rt, 2 * R * Rt * s ^ 2 + 2 * R ^ 2 * s * 0] : Fin 4 → ℝ)
    = sphDh N A R s c Nt Nx At Ax Rt Rx 0 := by
  have h : sphDh N A R s c Nt Nx At Ax Rt Rx 0 = ![-2 * N * Nt, 2 * A * At, 2 * R * Rt, 2 * R * Rt * s ^ 2] := rfl
  rw [h]
  exact vec4 (by ring1) (by ring1) (by ring1) (by ring1)

/-- 計算（軽）：`sphDh` の 1 行 -/
theorem sphDh_row1 : (![-2 * N * Nx, 2 * A * Ax, 2 * R * Rx, 2 * R * Rx * s ^ 2 + 2 * R ^ 2 * s * 0] : Fin 4 → ℝ)
    = sphDh N A R s c Nt Nx At Ax Rt Rx 1 := by
  have h : sphDh N A R s c Nt Nx At Ax Rt Rx 1 = ![-2 * N * Nx, 2 * A * Ax, 2 * R * Rx, 2 * R * Rx * s ^ 2] := rfl
  rw [h]
  exact vec4 (by ring1) (by ring1) (by ring1) (by ring1)

/-- 計算（軽）：`sphDh` の 2 行 -/
theorem sphDh_row2 : (![-2 * N * 0, 2 * A * 0, 2 * R * 0, 2 * R * 0 * s ^ 2 + 2 * R ^ 2 * s * c] : Fin 4 → ℝ)
    = sphDh N A R s c Nt Nx At Ax Rt Rx 2 := by
  have h : sphDh N A R s c Nt Nx At Ax Rt Rx 2 = ![0, 0, 0, 2 * R ^ 2 * s * c] := rfl
  rw [h]
  exact vec4 (by ring1) (by ring1) (by ring1) (by ring1)

/-- 計算（中）：`sphDdh` の 0 番目の表 -/
theorem sphDdh_tab0 : dhRate N A R s c Nt Nx At Ax Rt Rx Nt At Rt 0 0 Ntt Ntx Att Atx Rtt Rtx
    = sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 0 := by
  have h : sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 0
      = ![![-2 * (Nt ^ 2 + N * Ntt), 2 * (At ^ 2 + A * Att), 2 * (Rt ^ 2 + R * Rtt), 2 * (Rt ^ 2 + R * Rtt) * s ^ 2],
        ![-2 * (Nt * Nx + N * Ntx), 2 * (At * Ax + A * Atx), 2 * (Rt * Rx + R * Rtx), 2 * (Rt * Rx + R * Rtx) * s ^ 2],
        ![0, 0, 0, 4 * R * Rt * s * c],
        ![0, 0, 0, 0]] := rfl
  rw [h]
  unfold dhRate
  exact row4 (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))

/-- 計算（中）：`sphDdh` の 1 番目の表 -/
theorem sphDdh_tab1 : dhRate N A R s c Nt Nx At Ax Rt Rx Nx Ax Rx 0 0 Ntx Nxx Atx Axx Rtx Rxx
    = sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 1 := by
  have h : sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 1
      = ![![-2 * (Nt * Nx + N * Ntx), 2 * (At * Ax + A * Atx), 2 * (Rt * Rx + R * Rtx), 2 * (Rt * Rx + R * Rtx) * s ^ 2],
        ![-2 * (Nx ^ 2 + N * Nxx), 2 * (Ax ^ 2 + A * Axx), 2 * (Rx ^ 2 + R * Rxx), 2 * (Rx ^ 2 + R * Rxx) * s ^ 2],
        ![0, 0, 0, 4 * R * Rx * s * c],
        ![0, 0, 0, 0]] := rfl
  rw [h]
  unfold dhRate
  exact row4 (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))

/-- 計算（中）：`sphDdh` の 2 番目の表 -/
theorem sphDdh_tab2 : dhRate N A R s c Nt Nx At Ax Rt Rx 0 0 0 c (-s) 0 0 0 0 0 0
    = sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 2 := by
  have h : sphDdh N A R s c Nt Nx At Ax Rt Rx Ntt Ntx Nxx Att Atx Axx Rtt Rtx Rxx 2
      = ![![0, 0, 0, 4 * R * Rt * s * c],
        ![0, 0, 0, 4 * R * Rx * s * c],
        ![0, 0, 0, 2 * R ^ 2 * (c ^ 2 - s ^ 2)],
        ![0, 0, 0, 0]] := rfl
  rw [h]
  unfold dhRate
  exact row4 (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))
    (vec4 (by ring1) (by ring1) (by ring1) (by ring1))

end Tables

/-! ### 成分の 1 階微分 -/

/-- 補題（中）：曲線に沿った成分 −N², A², R², R²s² の微分 -/
theorem sphH_line {n a r s : ℝ → ℝ} {n' a' r' s' τ : ℝ} (hn : HasDerivAt n n' τ) (ha : HasDerivAt a a' τ)
    (hr : HasDerivAt r r' τ) (hs : HasDerivAt s s' τ) (i : Fin 4) :
    HasDerivAt (fun σ => sphH (n σ) (a σ) (r σ) (s σ) i)
      ((![-2 * n τ * n', 2 * a τ * a', 2 * r τ * r',
        2 * r τ * r' * s τ ^ 2 + 2 * r τ ^ 2 * s τ * s'] : Fin 4 → ℝ) i) τ := by
  have sq' : ∀ {u : ℝ → ℝ} {u' : ℝ}, HasDerivAt u u' τ → HasDerivAt (fun σ => u σ ^ 2) (2 * u τ * u') τ := by
    intro u u' hu
    have e : (fun σ => u σ ^ 2) = fun σ => u σ * u σ := funext fun σ => sq (u σ)
    rw [e]
    exact (hu.mul hu).congr_deriv (by ring1)
  fin_cases i
  · show HasDerivAt (fun σ => -n σ ^ 2) (-2 * n τ * n') τ
    exact (sq' hn).neg.congr_deriv (by ring1)
  · show HasDerivAt (fun σ => a σ ^ 2) (2 * a τ * a') τ
    exact sq' ha
  · show HasDerivAt (fun σ => r σ ^ 2) (2 * r τ * r') τ
    exact sq' hr
  · show HasDerivAt (fun σ => r σ ^ 2 * s σ ^ 2) (2 * r τ * r' * s τ ^ 2 + 2 * r τ ^ 2 * s τ * s') τ
    exact ((sq' hr).mul (sq' hs)).congr_deriv (by ring1)

/-- 定理（中）：表 `sphDh` は計量の成分の偏微分 ∂_t, ∂_x, ∂_θ, ∂_φ に等しい。
    仮定：N, A, R は (t, x) で微分可能 -/
theorem sphDh_realized (N A R : ℝ × ℝ → ℝ) (t x θ φ : ℝ) (hN : DifferentiableAt ℝ N (t, x))
    (hA : DifferentiableAt ℝ A (t, x)) (hR : DifferentiableAt ℝ R (t, x)) (i : Fin 4) :
    let D := sphDh (N (t, x)) (A (t, x)) (R (t, x)) (sin θ) (cos θ) (pE N (t, x)) (pC N (t, x))
      (pE A (t, x)) (pC A (t, x)) (pE R (t, x)) (pC R (t, x))
    HasDerivAt (fun σ => sphH (N (σ, x)) (A (σ, x)) (R (σ, x)) (sin θ) i) (D 0 i) t ∧
    HasDerivAt (fun σ => sphH (N (t, σ)) (A (t, σ)) (R (t, σ)) (sin θ) i) (D 1 i) x ∧
    HasDerivAt (fun σ => sphH (N (t, x)) (A (t, x)) (R (t, x)) (sin σ) i) (D 2 i) θ ∧
    HasDerivAt (fun _ : ℝ => sphH (N (t, x)) (A (t, x)) (R (t, x)) (sin θ) i) (D 3 i) φ := by
  intro D
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sphH_line (line_pE hN) (line_pE hA) (line_pE hR) (hasDerivAt_const t (sin θ)) i).congr_deriv ?_
    exact congrFun (sphDh_row0 _ _ _ _ _ _ _ _ _ _ _) i
  · refine (sphH_line (line_pC hN) (line_pC hA) (line_pC hR) (hasDerivAt_const x (sin θ)) i).congr_deriv ?_
    exact congrFun (sphDh_row1 _ _ _ _ _ _ _ _ _ _ _) i
  · refine (sphH_line (hasDerivAt_const θ (N (t, x))) (hasDerivAt_const θ (A (t, x)))
      (hasDerivAt_const θ (R (t, x))) (Real.hasDerivAt_sin θ) i).congr_deriv ?_
    exact congrFun (sphDh_row2 _ _ _ _ _ _ _ _ _ _ _) i
  · refine (hasDerivAt_const φ _).congr_deriv ?_
    fin_cases i <;> rfl

/-! ### 成分の 2 階微分 -/

/-- 補題（中）：曲線に沿った 1 階微分の表の微分 -/
theorem sphDh_line {N A R s c Nt Nx At Ax Rt Rx : ℝ → ℝ} {N' A' R' s' c' Nt' Nx' At' Ax' Rt' Rx' τ : ℝ}
    (hN : HasDerivAt N N' τ) (hA : HasDerivAt A A' τ) (hR : HasDerivAt R R' τ) (hs : HasDerivAt s s' τ)
    (hc : HasDerivAt c c' τ) (hNt : HasDerivAt Nt Nt' τ) (hNx : HasDerivAt Nx Nx' τ)
    (hAt : HasDerivAt At At' τ) (hAx : HasDerivAt Ax Ax' τ) (hRt : HasDerivAt Rt Rt' τ)
    (hRx : HasDerivAt Rx Rx' τ) (e i : Fin 4) :
    HasDerivAt (fun σ => sphDh (N σ) (A σ) (R σ) (s σ) (c σ) (Nt σ) (Nx σ) (At σ) (Ax σ) (Rt σ) (Rx σ) e i)
      (dhRate (N τ) (A τ) (R τ) (s τ) (c τ) (Nt τ) (Nx τ) (At τ) (Ax τ) (Rt τ) (Rx τ)
        N' A' R' s' c' Nt' Nx' At' Ax' Rt' Rx' e i) τ := by
  have pr : ∀ {u v : ℝ → ℝ} {u' v' : ℝ} (k : ℝ), HasDerivAt u u' τ → HasDerivAt v v' τ →
      HasDerivAt (fun σ => k * u σ * v σ) (k * (u' * v τ + u τ * v')) τ := by
    intro u v u' v' k hu hv
    exact ((hu.const_mul k).mul hv).congr_deriv (by ring1)
  have ss : HasDerivAt (fun σ => s σ ^ 2) (2 * s τ * s') τ := by
    have e : (fun σ => s σ ^ 2) = fun σ => s σ * s σ := funext fun σ => sq (s σ)
    rw [e]
    exact (hs.mul hs).congr_deriv (by ring1)
  have rr : HasDerivAt (fun σ => 2 * R σ ^ 2) (4 * R τ * R') τ := by
    have e : (fun σ => 2 * R σ ^ 2) = fun σ => 2 * (R σ * R σ) := funext fun σ => by rw [sq (R σ)]
    rw [e]
    exact ((hR.mul hR).const_mul 2).congr_deriv (by ring1)
  have z : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 τ := hasDerivAt_const τ 0
  fin_cases e <;> fin_cases i
  · exact pr (-2) hN hNt
  · exact pr 2 hA hAt
  · exact pr 2 hR hRt
  · exact ((pr 2 hR hRt).mul ss).congr_deriv
      (by show _ = 2 * (R' * Rt τ + R τ * Rt') * s τ ^ 2 + 4 * R τ * Rt τ * s τ * s'; ring1)
  · exact pr (-2) hN hNx
  · exact pr 2 hA hAx
  · exact pr 2 hR hRx
  · exact ((pr 2 hR hRx).mul ss).congr_deriv
      (by show _ = 2 * (R' * Rx τ + R τ * Rx') * s τ ^ 2 + 4 * R τ * Rx τ * s τ * s'; ring1)
  · exact z
  · exact z
  · exact z
  · exact ((rr.mul hs).mul hc).congr_deriv
      (by show _ = 4 * R τ * R' * s τ * c τ + 2 * R τ ^ 2 * (s' * c τ + s τ * c'); ring1)
  · exact z
  · exact z
  · exact z
  · exact z

/-- 定理（重）：表 `sphDdh` は、1 階微分の表を ∂_t, ∂_x, ∂_θ, ∂_φ で微分したものに等しい。
    仮定：N, A, R は開集合 U の上で C² 級、(t, x) ∈ U -/
theorem sphDdh_realized (hU : IsOpen U) (N A R : ℝ × ℝ → ℝ) (hN : ContDiffOn ℝ 2 N U)
    (hA : ContDiffOn ℝ 2 A U) (hR : ContDiffOn ℝ 2 R U) (t x θ φ : ℝ) (hp : ((t, x) : ℝ × ℝ) ∈ U)
    (e i : Fin 4) :
    let D := fun (p : ℝ × ℝ) (ϑ : ℝ) => sphDh (N p) (A p) (R p) (sin ϑ) (cos ϑ) (pE N p) (pC N p)
      (pE A p) (pC A p) (pE R p) (pC R p)
    let p : ℝ × ℝ := (t, x)
    let DD := sphDdh (N p) (A p) (R p) (sin θ) (cos θ) (pE N p) (pC N p) (pE A p) (pC A p) (pE R p) (pC R p)
      (pE (pE N) p) (pE (pC N) p) (pC (pC N) p) (pE (pE A) p) (pE (pC A) p) (pC (pC A) p)
      (pE (pE R) p) (pE (pC R) p) (pC (pC R) p)
    HasDerivAt (fun σ => D (σ, x) θ e i) (DD 0 e i) t ∧
    HasDerivAt (fun σ => D (t, σ) θ e i) (DD 1 e i) x ∧
    HasDerivAt (fun σ => D (t, x) σ e i) (DD 2 e i) θ ∧
    HasDerivAt (fun _ : ℝ => D (t, x) θ e i) (DD 3 e i) φ := by
  intro D p DD
  have dE : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → DifferentiableAt ℝ (pE f) (t, x) := fun hf =>
    diff_of_C1 hU (pE_C1 hU hf) hp
  have dC : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → DifferentiableAt ℝ (pC f) (t, x) := fun hf =>
    diff_of_C1 hU (pC_C1 hU hf) hp
  have d0 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f U → DifferentiableAt ℝ f (t, x) := fun hf =>
    diff_of_C2 hU hf hp
  have mN := mixed_symm_open hU hN hp
  have mA := mixed_symm_open hU hA hp
  have mR := mixed_symm_open hU hR hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sphDh_line (line_pE (d0 hN)) (line_pE (d0 hA)) (line_pE (d0 hR)) (hasDerivAt_const t (sin θ))
      (hasDerivAt_const t (cos θ)) (line_pE (dE hN)) (line_pE (dC hN)) (line_pE (dE hA)) (line_pE (dC hA))
      (line_pE (dE hR)) (line_pE (dC hR)) e i).congr_deriv ?_
    exact congrFun (congrFun (sphDdh_tab0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) e) i
  · refine (sphDh_line (line_pC (d0 hN)) (line_pC (d0 hA)) (line_pC (d0 hR)) (hasDerivAt_const x (sin θ))
      (hasDerivAt_const x (cos θ)) (line_pC (dE hN)) (line_pC (dC hN)) (line_pC (dE hA)) (line_pC (dC hA))
      (line_pC (dE hR)) (line_pC (dC hR)) e i).congr_deriv ?_
    rw [← mN, ← mA, ← mR]
    exact congrFun (congrFun (sphDdh_tab1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) e) i
  · refine (sphDh_line (hasDerivAt_const θ (N (t, x))) (hasDerivAt_const θ (A (t, x)))
      (hasDerivAt_const θ (R (t, x))) (Real.hasDerivAt_sin θ) (Real.hasDerivAt_cos θ)
      (hasDerivAt_const θ (pE N (t, x))) (hasDerivAt_const θ (pC N (t, x))) (hasDerivAt_const θ (pE A (t, x)))
      (hasDerivAt_const θ (pC A (t, x))) (hasDerivAt_const θ (pE R (t, x)))
      (hasDerivAt_const θ (pC R (t, x))) e i).congr_deriv ?_
    exact congrFun (congrFun (sphDdh_tab2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) e) i
  · refine (hasDerivAt_const φ _).congr_deriv ?_
    fin_cases e <;> fin_cases i <;> rfl

end CFT.ReducedAction
