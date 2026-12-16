import CFT.Spherical.R2SJointBound

/-
  命題帳 R2（地平線の分類の対応仮説）第17段:
  R2-L18-leaf-B1-step-4 —— joint S 上界の鋭い化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための帯の見積もり。
  e = (1−W²)² − r² の方程式 e_uv + (Ω/r²)e = S の右辺 S の上界が、
  前段までの joint bound（T1 ≤ 0.256、T2 ≤ 0.471、[0,0.6]²）では
  帯の反復写像の固定点を 0.65 で殺していた（E3 = 0.144 対 閾値 0.140、
  判別式 −0.0073）。この段は joint 上界そのものを鋭くする。

  このモジュールの内容（すべて sympy で厳密に照合済み。
  数値の照合は 検証記録）:
  * (K1) submodular 補題：混合偏微分 ≤ 0 なら
    G(u,v) ≤ G(u,0) + G(0,v) − G(0,0)。二段の antitone 論法
    （v 方向の単調性から u 微分の符号、u 方向の単調性から結論）。
    数値解では Ωr² について max(Ωr² / submodular) = 1.000000（帽子・首で等号）。
  * (K2) 応用：G = Ωr² が帽子で cos⁶(u/√2)、首で sech²(v/√2)、
    角で 1 なら、G(u,v) ≤ cos⁶(u/√2)·sech²(v/√2)。
    (log Ωr²)_uv = −2r_u r_v/r² − Ω(1−W²)²/r⁴ ≤ 0（恒等式は
    R2BootstrapIdentities の log_Om_r2_algebra、符号の鎖は R2SignChain）
    から混合偏微分 ≤ 0 が出る——この橋渡し（log の微分の計算）は別葉に残し、
    ここでは混合偏微分の符号を仮説として取る。
  * (K3) T1 のプロファイル化：W_u ≤ U(u)（u について減少するプロファイル、
    U(u) = cos(u/√2)/√2 + a·Wuvmax）、W_v ≤ P(u)、W ≥ sin(u/√2) なら
    4W_uW_v(1−3W²) ≤ 4U(u)P(u)(1−3sin²(u/√2))。単調な積の補題。
  * (K4) g の鋭い化：W ≥ sinθ ≥ 0 なら W(1−W²) ≤ W·cos²θ。
    P(u) の被積分関数 sin·cos² の積分は (√2/3)(1−cos³)（K6）。
  * (K5) f = Ω/(2r²) の鋭い化：Ωr² ≤ S なら Ω/(2r²) ≤ S/(2r⁴)。
    T2 のセル上界：Ωr² ≤ Csub、r ≥ rmin、W ≤ Whi ≤ 1/√3 なら
    (2Ω/r²)W²(1−W²)² ≤ 2·Csub/rmin⁴·Whi²(1−Whi²)²。
  * (K6) 積分の閉形式：∫₀^u sin(s/√2)cos²(s/√2)ds = (√2/3)(1−cos³(u/√2))、
    ∫₀^u s·cos²(s/√2)ds = u²/4 + (√2·u/4)sin(√2 u) + (cos(√2 u)−1)/4。
    どちらも sympy で厳密照合済み（差は 0）。
  * (K7) 組立て：上記のプロファイル仮説のもとで
    |S| ≤ 4U·P·(1−3Wlo²) + 2·Csub/rmin⁴·Whi²(1−Whi²)²。

  区間演算の結論（`検証スクリプト`、v5）:
  T1 は 0.256 → 0.215、T2 は 0.471 → 0.415（[0,0.6]² での joint 上界）、
  真値は T1 ≤ 0.0796、T2 ≤ 0.2815。0.6 → 0.65 は依然として閉じないが、
  残る差は E3 で 2.5% まで縮んだ。

  訂正（この段で確定。v4/v5 の帯増分の誤り）:
  v4/v5 の帯増分 band_inc = max(H, V) は述べた形では正しくない。
  角の点 (u,v) ∈ [a0,a]² では帯の二重積分は H 帯と V 帯の両方から寄与し、
  増分は H + V であって max(H, V) ではない。v4/v5 の閉じの数値自体は
  蓄積した Emax0 のゆるさ（0.121 対 真値 0.0434）が差を覆っていたため
  結論の数値は真値を上回っているが、導出に穴があるので再帰式は捨てる。
  代わりに Riemann 表示 e(u,v) = ∫∫R·S（0 ≤ R ≤ 1）からの直接評価
  |e| ≤ a·∫₀^a prof(s)ds を使う（`検証スクリプト`、v6）。
  直接評価は数値解で真値の 1.12〜1.28 倍まで迫ることを確認済み。
  v6 では joint プロファイルで [0,0.6]² が閉じ（|e| ≤ 0.1324）、
  帽子プロファイル（S_v ≥ 0 が条件の診断版）で [0,0.65]² が閉じる
  （|e| ≤ 0.0681、真値 0.0554）。Riemann 関数の Lean 化は別葉に残る。
  次葉 B1-step-5：T1 の v 単調性（W_v の v 減少）または W_uv の v プロファイル
  と、T2 係数の r プロファイルによるさらなる鋭い化。S_v ≥ 0 の証明も別葉。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SharpJoint

/-- (K1) submodular 補題：混合偏微分が ≤ 0 なら
    G(u,v) ≤ G(u,0) + G(0,v) − G(0,0)。
    二段の antitone 論法：まず固定した s について t ↦ G_u(s,t) が
    （混合偏微分の符号から）反単調なので G_u(s,v) ≤ G_u(s,0)、
    次に ψ(s) = G(s,v) − G(s,0) が反単調なので ψ(u) ≤ ψ(0)。 -/
theorem submodular_le_of_mixed_nonpos {G : ℝ → ℝ → ℝ} {a b u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hcont_u : ∀ t ∈ Icc (0:ℝ) b, ContinuousOn (fun s => G s t) (Icc (0:ℝ) a))
    (hdiff_u : ∀ t ∈ Icc (0:ℝ) b,
      DifferentiableOn ℝ (fun s => G s t) (Ioo (0:ℝ) a))
    (hcont_du : ∀ s ∈ Icc (0:ℝ) a,
      ContinuousOn (fun t => deriv (fun x => G x t) s) (Icc (0:ℝ) b))
    (hdiff_du : ∀ s ∈ Icc (0:ℝ) a,
      DifferentiableOn ℝ (fun t => deriv (fun x => G x t) s) (Ioo (0:ℝ) b))
    (hmix : ∀ s ∈ Ioo (0:ℝ) a, ∀ t ∈ Ioo (0:ℝ) b,
      deriv (fun t' => deriv (fun x => G x t') s) t ≤ 0) :
    G u v ≤ G u 0 + G 0 v - G 0 0 := by
  have hb0 : (0:ℝ) ≤ b := hv.1.trans hv.2
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  have h0b : (0:ℝ) ∈ Icc (0:ℝ) b := ⟨le_rfl, hb0⟩
  -- 第一段：s ∈ Ioo 0 a なら G_u(s,v) ≤ G_u(s,0)。
  have hstep1 : ∀ s ∈ Ioo (0:ℝ) a,
      deriv (fun x => G x v) s ≤ deriv (fun x => G x 0) s := by
    intro s hs
    have hsIcc : s ∈ Icc (0:ℝ) a := ⟨hs.1.le, hs.2.le⟩
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) b)
      (hcont_du s hsIcc)
      (by rw [interior_Icc]; exact hdiff_du s hsIcc)
      (by rw [interior_Icc]; intro t ht; exact hmix s hs t ht)
    have hle := hanti ⟨le_rfl, hb0⟩ hv hv.1
    exact hle
  -- 第二段：ψ(s) = G(s,v) − G(s,0) は Icc 0 a 上で反単調。
  have hcont_psi : ContinuousOn (fun s => G s v - G s 0) (Icc (0:ℝ) a) :=
    (hcont_u v hv).sub (hcont_u 0 h0b)
  have hdiff_psi : DifferentiableOn ℝ (fun s => G s v - G s 0) (interior (Icc (0:ℝ) a)) := by
    rw [interior_Icc]
    exact (hdiff_u v hv).sub (hdiff_u 0 h0b)
  have hderiv_psi : ∀ s ∈ interior (Icc (0:ℝ) a),
      deriv (fun s => G s v - G s 0) s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hd1 : DifferentiableAt ℝ (fun x => G x v) s :=
      (hdiff_u v hv).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hd0 : DifferentiableAt ℝ (fun x => G x 0) s :=
      (hdiff_u 0 h0b).differentiableAt (isOpen_Ioo.mem_nhds hs)
    rw [deriv_sub hd1 hd0]
    have hle := hstep1 s hs
    linarith [hle]
  have hanti2 := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) a)
    hcont_psi hdiff_psi hderiv_psi
  have hle2 := hanti2 ⟨le_rfl, ha0⟩ hu hu.1
  -- hle2 : G u v − G u 0 ≤ G 0 v − G 0 0（beta 展開してから使う）。
  have hle2' : G u v - G u 0 ≤ G 0 v - G 0 0 := hle2
  linarith [hle2']

/-- (K2) submodular 補題の応用：G が帽子で cos⁶、首で sech²、角で 1 なら
    G(u,v) ≤ cos⁶(u/√2)·sech²(v/√2)。
    (1−cos⁶)(1−sech²) ≥ 0 を使う（cos⁶ ≤ 1、sech² ≤ 1）。 -/
theorem Om_r2_le_submodular {G : ℝ → ℝ → ℝ} {a u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hcap : ∀ s ∈ Icc (0:ℝ) a, G s 0 = Real.cos (s / Real.sqrt 2) ^ 6)
    (hneck : ∀ t ∈ Icc (0:ℝ) a,
      G 0 t = 1 / Real.cosh (t / Real.sqrt 2) ^ 2)
    (h00 : G 0 0 = 1)
    (hcont_u : ∀ t ∈ Icc (0:ℝ) a, ContinuousOn (fun s => G s t) (Icc (0:ℝ) a))
    (hdiff_u : ∀ t ∈ Icc (0:ℝ) a,
      DifferentiableOn ℝ (fun s => G s t) (Ioo (0:ℝ) a))
    (hcont_du : ∀ s ∈ Icc (0:ℝ) a,
      ContinuousOn (fun t => deriv (fun x => G x t) s) (Icc (0:ℝ) a))
    (hdiff_du : ∀ s ∈ Icc (0:ℝ) a,
      DifferentiableOn ℝ (fun t => deriv (fun x => G x t) s) (Ioo (0:ℝ) a))
    (hmix : ∀ s ∈ Ioo (0:ℝ) a, ∀ t ∈ Ioo (0:ℝ) a,
      deriv (fun t' => deriv (fun x => G x t') s) t ≤ 0) :
    G u v ≤ Real.cos (u / Real.sqrt 2) ^ 6
      * (1 / Real.cosh (v / Real.sqrt 2) ^ 2) := by
  have h := submodular_le_of_mixed_nonpos hu hv hcont_u hdiff_u
    hcont_du hdiff_du hmix
  rw [hcap u hu, hneck v hv, h00] at h
  have hcos2 : Real.cos (u / Real.sqrt 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (u / Real.sqrt 2), sq_nonneg (Real.sin (u / Real.sqrt 2))]
  have hcos6 : Real.cos (u / Real.sqrt 2) ^ 6 ≤ 1 := by
    have h1 : Real.cos (u / Real.sqrt 2) ^ 6
        = (Real.cos (u / Real.sqrt 2) ^ 2) ^ 3 := by ring
    rw [h1]
    exact pow_le_one₀ (sq_nonneg _) hcos2
  have hcosh1 : (1:ℝ) ≤ Real.cosh (v / Real.sqrt 2) := Real.one_le_cosh _
  have h2 : (1:ℝ) ≤ Real.cosh (v / Real.sqrt 2) ^ 2 := by
    calc (1:ℝ) = 1 ^ 2 := by norm_num
      _ ≤ Real.cosh (v / Real.sqrt 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hcosh1 2
  have hsech : 1 / Real.cosh (v / Real.sqrt 2) ^ 2 ≤ 1 := by
    have hpos : (0:ℝ) < Real.cosh (v / Real.sqrt 2) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    simpa using h2
  -- cos⁶ + sech² − 1 ≤ cos⁶·sech² ⟺ (1−cos⁶)(1−sech²) ≥ 0。
  have hprod : (0:ℝ) ≤ (1 - Real.cos (u / Real.sqrt 2) ^ 6)
      * (1 - 1 / Real.cosh (v / Real.sqrt 2) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hcos6) (sub_nonneg.mpr hsech)
  nlinarith [h, hprod]

/-- (K3) T1 のプロファイル化：W_u ≤ U、W_v ≤ P（どちらも ≥ 0）、
    Wlo ≤ W ≤ 1/√3 なら 4W_uW_v(1−3W²) ≤ 4U·P·(1−3Wlo²)。 -/
theorem T1_profile_le {W Wu Wv U P Wlo : ℝ}
    (hW0 : 0 ≤ W) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ W)
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ U) (hU : 0 ≤ U)
    (hWv0 : 0 ≤ Wv) (hWv : Wv ≤ P) (hP : 0 ≤ P) :
    4 * Wu * Wv * (1 - 3 * W ^ 2) ≤ 4 * U * P * (1 - 3 * Wlo ^ 2) := by
  have hW2 : W ^ 2 ≤ 1 / 3 := by
    have h1 : W ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hW0 hW13 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    exact h1
  have hfac : (1 : ℝ) - 3 * W ^ 2 ≤ 1 - 3 * Wlo ^ 2 := by
    have hsq : Wlo ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hWlo0 hWlo 2
    nlinarith [hsq]
  have hfac0 : (0 : ℝ) ≤ 1 - 3 * W ^ 2 := by nlinarith [hW2]
  have hprod : Wu * Wv ≤ U * P := mul_le_mul hWu hWv hWv0 hU
  have h2 : (4 * Wu * Wv) * (1 - 3 * W ^ 2)
      ≤ (4 * U * P) * (1 - 3 * Wlo ^ 2) := by
    apply mul_le_mul _ hfac hfac0
      (mul_nonneg (mul_nonneg (by norm_num) hU) hP)
    nlinarith [hprod]
  have heq1 : 4 * Wu * Wv * (1 - 3 * W ^ 2) = (4 * Wu * Wv) * (1 - 3 * W ^ 2) := by ring
  have heq2 : 4 * U * P * (1 - 3 * Wlo ^ 2) = (4 * U * P) * (1 - 3 * Wlo ^ 2) := by ring
  rw [heq1, heq2]
  exact h2

/-- (K4) g の鋭い化：0 ≤ sinθ ≤ W なら W(1−W²) ≤ W·cos²θ。 -/
theorem g_le_mul_cos_sq {W θ : ℝ}
    (hW0 : 0 ≤ W) (hs0 : 0 ≤ Real.sin θ) (hsW : Real.sin θ ≤ W) :
    W * (1 - W ^ 2) ≤ W * Real.cos θ ^ 2 := by
  have hsq : Real.sin θ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hs0 hsW 2
  have hcos2 : (1 : ℝ) - W ^ 2 ≤ Real.cos θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith [hsq, h]
  exact mul_le_mul_of_nonneg_left hcos2 hW0

/-- (K5a) f = Ω/(2r²) の鋭い化：Ωr² ≤ S、r > 0 なら Ω/(2r²) ≤ S/(2r⁴)。 -/
theorem f_le_of_Om_r2_le {Om r S : ℝ}
    (hr : 0 < r) (hOm : 0 ≤ Om) (h : Om * r ^ 2 ≤ S) :
    Om / (2 * r ^ 2) ≤ S / (2 * r ^ 4) := by
  have hr4 : (0:ℝ) < 2 * r ^ 4 := by positivity
  have heq : Om / (2 * r ^ 2) = (Om * r ^ 2) / (2 * r ^ 4) := by
    field_simp
    ring
  rw [heq]
  exact (div_le_div_iff_of_pos_right hr4).mpr h

/-- (K5b) w²(1−w²)² の [0, 1/√3] での単調性：0 ≤ x ≤ y ≤ 1/√3 なら
    x²(1−x²)² ≤ y²(1−y²)²。因数分解
    y²(1−y²)² − x²(1−x²)² = (y²−x²)(1 − 2(x²+y²) + (x⁴+x²y²+y⁴)) と
    括弧 = (1−x²−y²)² − x²y² ≥ 0 を使う。 -/
theorem w2_mono_on {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 / Real.sqrt 3) :
    x ^ 2 * (1 - x ^ 2) ^ 2 ≤ y ^ 2 * (1 - y ^ 2) ^ 2 := by
  have hy2 : y ^ 2 ≤ 1 / 3 := by
    have h1 : y ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (hx0.trans hxy) hy 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    exact h1
  have hx2 : x ^ 2 ≤ 1 / 3 := le_trans (pow_le_pow_left₀ hx0 hxy 2) hy2
  have hfac : y ^ 2 * (1 - y ^ 2) ^ 2 - x ^ 2 * (1 - x ^ 2) ^ 2
      = (y ^ 2 - x ^ 2)
        * (1 - 2 * (x ^ 2 + y ^ 2) + (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4)) := by ring
  have hB : (0:ℝ) ≤ 1 - 2 * (x ^ 2 + y ^ 2) + (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4) := by
    have h1 : (1 - x ^ 2 - y ^ 2) ^ 2
        = 1 - 2 * (x ^ 2 + y ^ 2) + (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4)
          + x ^ 2 * y ^ 2 := by ring
    have hXY : x ^ 2 * y ^ 2 ≤ (1 - x ^ 2 - y ^ 2) ^ 2 := by
      have hxy2 : x ^ 2 * y ^ 2 ≤ 1 / 9 := by
        have h1' : x ^ 2 * y ^ 2 ≤ y ^ 2 * y ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxy 2) (sq_nonneg _)
        have h2' : y ^ 2 * y ^ 2 ≤ (1 / 3) * (1 / 3) :=
          mul_le_mul hy2 hy2 (sq_nonneg _) (by norm_num)
        nlinarith [h1', h2']
      have h3 : (1:ℝ) / 3 ≤ 1 - x ^ 2 - y ^ 2 := by nlinarith [hx2, hy2]
      have h4 : ((1:ℝ) / 3) ^ 2 ≤ (1 - x ^ 2 - y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h3 2
      nlinarith [hxy2, h4]
    nlinarith [h1, hXY]
  have hYX : (0:ℝ) ≤ y ^ 2 - x ^ 2 := by
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy 2
    linarith [hsq]
  have hprod : (0:ℝ) ≤ (y ^ 2 - x ^ 2)
      * (1 - 2 * (x ^ 2 + y ^ 2) + (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4)) :=
    mul_nonneg hYX hB
  nlinarith [hfac, hprod]

/-- (K5c) T2 のセル上界：Ωr² ≤ Csub、rmin ≤ r、W ≤ Whi ≤ 1/√3 なら
    (2Ω/r²)W²(1−W²)² ≤ 2·Csub/rmin⁴·Whi²(1−Whi²)²。 -/
theorem T2_cell_le {Om r rmin W Whi Csub : ℝ}
    (hrmin : 0 < rmin) (hrle : rmin ≤ r) (hr : r ≠ 0)
    (hOm : 0 ≤ Om) (hCsub : Om * r ^ 2 ≤ Csub)
    (hW0 : 0 ≤ W) (hW : W ≤ Whi) (hWhi : Whi ≤ 1 / Real.sqrt 3) :
    (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
      ≤ (2 * Csub / rmin ^ 4) * Whi ^ 2 * (1 - Whi ^ 2) ^ 2 := by
  have hr2 : (0:ℝ) < r ^ 2 := sq_pos_of_ne_zero hr
  have hrmin4 : (0:ℝ) < rmin ^ 4 := by positivity
  have hrr4 : rmin ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hrmin.le hrle 4
  have hcs : (0:ℝ) ≤ Csub := le_trans (mul_nonneg hOm (sq_nonneg _)) hCsub
  have h1 : 2 * Om / r ^ 2 ≤ 2 * Csub / rmin ^ 4 := by
    have h2 : Om / r ^ 2 ≤ Csub / rmin ^ 4 := by
      have h2a : Om / r ^ 2 = (Om * r ^ 2) / r ^ 4 := by
        field_simp
        ring
      rw [h2a]
      have h2b : (Om * r ^ 2) / r ^ 4 ≤ Csub / r ^ 4 :=
        (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < r ^ 4)).mpr hCsub
      have h2c : Csub / r ^ 4 ≤ Csub / rmin ^ 4 :=
        div_le_div_of_nonneg_left hcs hrmin4 hrr4
      exact h2b.trans h2c
    have heq : 2 * Om / r ^ 2 = 2 * (Om / r ^ 2) := by ring
    have heq' : 2 * Csub / rmin ^ 4 = 2 * (Csub / rmin ^ 4) := by ring
    rw [heq, heq']
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h2 : W ^ 2 * (1 - W ^ 2) ^ 2 ≤ Whi ^ 2 * (1 - Whi ^ 2) ^ 2 :=
    w2_mono_on hW0 hW hWhi
  have hnonneg : (0:ℝ) ≤ W ^ 2 * (1 - W ^ 2) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
      = (2 * Om / r ^ 2) * (W ^ 2 * (1 - W ^ 2) ^ 2) := by ring
    _ ≤ (2 * Csub / rmin ^ 4) * (W ^ 2 * (1 - W ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hnonneg
    _ ≤ (2 * Csub / rmin ^ 4) * (Whi ^ 2 * (1 - Whi ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2
          (div_nonneg (mul_nonneg (by norm_num) hcs) (by positivity))
    _ = (2 * Csub / rmin ^ 4) * Whi ^ 2 * (1 - Whi ^ 2) ^ 2 := by ring

/-- (K7) 組立て：プロファイル仮説のもとでの |S| の鋭い joint 上界。
    R2SJointBound の S_abs_le_joint に T1 のプロファイル化と
    T2 のセル上界を組み合わせる。 -/
theorem S_abs_le_sharp {Om W r Wu Wv U P Wlo Whi Csub rmin : ℝ}
    (hr : r ≠ 0) (hrmin : 0 < rmin) (hrle : rmin ≤ r)
    (hW0 : 0 ≤ W) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ W)
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ U) (hU : 0 ≤ U)
    (hWv0 : 0 ≤ Wv) (hWv : Wv ≤ P) (hP : 0 ≤ P)
    (hW : W ≤ Whi) (hWhi : Whi ≤ 1 / Real.sqrt 3)
    (hOm : 0 ≤ Om) (hCsub : Om * r ^ 2 ≤ Csub) :
    |4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ 4 * U * P * (1 - 3 * Wlo ^ 2)
        + (2 * Csub / rmin ^ 4) * Whi ^ 2 * (1 - Whi ^ 2) ^ 2 := by
  have h1 := CFT.R2SJoint.S_abs_le_joint hr hW0 hW13 hWu0 hWv0 hOm
  have ht1 := T1_profile_le hW0 hW13 hWlo0 hWlo hWu0 hWu hU hWv0 hWv hP
  have ht2 := T2_cell_le hrmin hrle hr hOm hCsub hW0 hW hWhi
  linarith [h1, ht1, ht2]

set_option maxHeartbeats 1000000

/-- (K6a) ∫₀^u sin(s/√2)·cos²(s/√2) ds = (√2/3)(1 − cos³(u/√2))。
    原始関数 −(√2/3)cos³(s/√2) による FTC。 -/
theorem integral_sin_mul_cos_sq {u : ℝ} :
    ∫ s in (0:ℝ)..u,
        Real.sin (s / Real.sqrt 2) * Real.cos (s / Real.sqrt 2) ^ 2
      = Real.sqrt 2 / 3 * (1 - Real.cos (u / Real.sqrt 2) ^ 3) := by
  have hsqrt_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hsq2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun s => -(Real.sqrt 2 / 3) * Real.cos (s / Real.sqrt 2) ^ 3)
        (Real.sin (s / Real.sqrt 2) * Real.cos (s / Real.sqrt 2) ^ 2) s := by
    intro s _
    have hcos : HasDerivAt (fun s => Real.cos (s / Real.sqrt 2))
        (-Real.sin (s / Real.sqrt 2) / Real.sqrt 2) s := by
      have h1 := (Real.hasDerivAt_cos (s / Real.sqrt 2)).comp s
        ((hasDerivAt_id s).div_const (Real.sqrt 2))
      convert h1 using 1
      ring
    have hmul := (hcos.pow 3).const_mul (-(Real.sqrt 2 / 3))
    convert hmul using 1
    -- 残る微分値の等式：sin·cos² = -(√2/3)·(3·cos²·(−sin/√2))。
    have hder : -(Real.sqrt 2 / 3)
        * ((3 : ℝ) * Real.cos (s / Real.sqrt 2) ^ 2
          * (-Real.sin (s / Real.sqrt 2) / Real.sqrt 2))
        = Real.sin (s / Real.sqrt 2) * Real.cos (s / Real.sqrt 2) ^ 2 := by
      field_simp
      ring
    exact hder.symm
  have hint : IntervalIntegrable
      (fun s => Real.sin (s / Real.sqrt 2) * Real.cos (s / Real.sqrt 2) ^ 2)
      MeasureTheory.volume 0 u := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_sin.comp (continuous_id.div_const _)).mul
      ((Real.continuous_cos.comp (continuous_id.div_const _)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [zero_div, Real.cos_zero]
  ring

/-- (K6b) ∫₀^u s·cos²(s/√2) ds
    = u²/4 + (√2·u/4)·sin(√2 u) + (cos(√2 u) − 1)/4。
    原始関数 s²/4 + (√2·s/4)sin(√2 s) + (cos(√2 s) − 1)/4 による FTC。
    微分すると sin の項が相殺して (s/2)(1 + cos(√2 s)) = s·cos²(s/√2)。 -/
theorem integral_mul_cos_sq {u : ℝ} :
    ∫ s in (0:ℝ)..u, s * Real.cos (s / Real.sqrt 2) ^ 2
      = u ^ 2 / 4 + (Real.sqrt 2 * u / 4) * Real.sin (Real.sqrt 2 * u)
        + (Real.cos (Real.sqrt 2 * u) - 1) / 4 := by
  have hsqrt_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hsq2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt
        (fun s => s ^ 2 / 4 + (Real.sqrt 2 * s / 4) * Real.sin (Real.sqrt 2 * s)
          + (Real.cos (Real.sqrt 2 * s) - 1) / 4)
        (s * Real.cos (s / Real.sqrt 2) ^ 2) s := by
    intro s _
    have hsin : HasDerivAt (fun s => Real.sin (Real.sqrt 2 * s))
        (Real.cos (Real.sqrt 2 * s) * Real.sqrt 2) s := by
      have h1 := (Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt 2))
      simpa using h1
    have hcos : HasDerivAt (fun s => Real.cos (Real.sqrt 2 * s))
        (-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) s := by
      have h1 := (Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt 2))
      simpa using h1
    have h1 : HasDerivAt (fun s => s ^ 2 / 4) (s / 2) s := by
      have h := (hasDerivAt_pow 2 s).div_const (4:ℝ)
      convert h using 1
      ring
    have h2 : HasDerivAt
        (fun s => (Real.sqrt 2 * s / 4) * Real.sin (Real.sqrt 2 * s))
        ((Real.sqrt 2 / 4) * Real.sin (Real.sqrt 2 * s)
          + (s / 2) * Real.cos (Real.sqrt 2 * s)) s := by
      have hlin : HasDerivAt (fun s => Real.sqrt 2 * s / 4) (Real.sqrt 2 / 4) s := by
        have h := ((hasDerivAt_id s).const_mul (Real.sqrt 2)).div_const (4:ℝ)
        simpa using h
      have h := hlin.mul hsin
      convert h using 1
      -- (√2/4)·sin + (s/2)·cos = (√2/4)·sin + (√2·s/4)·(cos·√2)。
      have hder : (Real.sqrt 2 / 4) * Real.sin (Real.sqrt 2 * s)
          + (s / 2) * Real.cos (Real.sqrt 2 * s)
          = (Real.sqrt 2 / 4) * Real.sin (Real.sqrt 2 * s)
            + (Real.sqrt 2 * s / 4) * (Real.cos (Real.sqrt 2 * s) * Real.sqrt 2) := by
        linear_combination
          (-(s * Real.cos (Real.sqrt 2 * s) / 4)) * hsq2
      exact hder
    have h3 : HasDerivAt (fun s => (Real.cos (Real.sqrt 2 * s) - 1) / 4)
        ((-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) / 4) s := by
      have h := (hcos.sub_const (1:ℝ)).div_const (4:ℝ)
      simpa using h
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    -- s/2 + ((√2/4)sin + (s/2)cos) + (−sin·√2/4) = s·cos²(s/√2)。
    have hcos2 : Real.cos (s / Real.sqrt 2) ^ 2
        = (1 + Real.cos (Real.sqrt 2 * s)) / 2 := by
      have h2s : 2 * (s / Real.sqrt 2) = Real.sqrt 2 * s := by
        rw [← mul_div_assoc, div_eq_iff hsqrt_ne]
        calc 2 * s = s * 2 := by ring
          _ = s * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq2]
          _ = Real.sqrt 2 * s * Real.sqrt 2 := by ring
      rw [Real.cos_sq, h2s]
      ring
    rw [hcos2]
    have hder : s / 2
        + ((Real.sqrt 2 / 4) * Real.sin (Real.sqrt 2 * s)
          + (s / 2) * Real.cos (Real.sqrt 2 * s))
        + ((-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) / 4)
        = s * ((1 + Real.cos (Real.sqrt 2 * s)) / 2) := by
      ring
    exact hder.symm
  have hint : IntervalIntegrable
      (fun s => s * Real.cos (s / Real.sqrt 2) ^ 2)
      MeasureTheory.volume 0 u := by
    apply Continuous.intervalIntegrable
    exact continuous_id.mul
      ((Real.continuous_cos.comp (continuous_id.div_const _)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, add_zero,
    sub_self, zero_pow (show (2 : ℕ) ≠ 0 by norm_num)]
  ring

end CFT.R2SharpJoint
