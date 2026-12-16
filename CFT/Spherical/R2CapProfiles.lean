import CFT.Spherical.R2BandEstimates
import CFT.Spherical.R2SharpJointBound

/-
  命題帳 R2（地平線の分類の対応仮説）第18段:
  R2-L18-leaf-B1-step-5/6 —— 帽子プロファイル（capP）と s 形の r 微分評価。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための帯の見積もり。
  前段（step-4）の joint S 上界では T1 が真値の約 2.5 倍ゆるく、
  [0,0.65]² の帯の反復写像は E3 で 2〜3% 足りなかった。
  この段は二つの鋭い化を形式化する。

  (A) 帽子プロファイル capP:
  W_uv が v について減少する（数値解で確認：格子上で
  W_uv(u,v) ≤ W_uv(u,0)、∂_v W_uv ≤ 0、内部では分解
  ∂_v W_uv = f_v·g + f·g'·W_v の負の項 f_v·g ≤ 0 が
  正の項 f·g'·W_v ≤ 0.019 を支配する。`r2_b1_step5_検証スクリプト` (V1)(V4b)）
  なら、W_v(u,v) = ∫₀^u W_uv(s,v) ds ≤ ∫₀^u W_uv(s,0) ds = W_v(u,0)
  = (1/√2)(1 − cos(u/√2)) =: P0(u) が使える。
  帽子での W_uv の閉形式 W_uv(s,0) = sin(s/√2)/2（`wuv_cap_eq`、sympy 照合）
  とその積分（`capP_integral`）を形式化し、単調性仮説のもとでの
  W_v の帽子プロファイル上界（`Wv_le_capP_of_wuv_mono`）を示す。
  W_uv の v 単調性そのものの証明（3 階微分の族、S_v ≥ 0 と同じ）は別葉に残る。

  (B) s 形の r 微分評価（s = r²）:
  s_uv = Ω·e/r²（輸送項が相殺。`R2BootstrapIdentities.s_uv_algebra`）より
  s_v(u,v) = ∫₀^u Ω·e/r² ds（首で s_v = 0）なので
  |r_v| ≤ a·Ommax·Emax/(2·rmin³) が Volterra 形の分母増幅
  (1 − a·Rumax/rmin)⁻¹ なしで出る（`rvmax_s_form`）。
  数値解では s_v = ∫₀^u Ωe/r² が 2e-07 で一致し、s 形の上界は
  Volterra 形の約 1/3（[0,0.65]² で 0.035 対 0.089）。
  同様に s_u からの r_u 評価（`rumax_s_form`）。
  積分表示そのもの（Duv(r²) の積の規則）は仮説として取り、別葉に残す。
  また E3 の健全性修正：rhsR の第1項は (Ω/2)e/r³ なので
  E3 = Ommax·Emax/(2·rmin³) が正しい形（v2〜v7 は Ommax を落として
  E3 を約 1〜3% 過小評価していた。区間演算 v8 で修正済み）。

  区間演算の結論（`検証スクリプト`、v8）:
  capP T1 + r プロファイル T2（variant 'c'、W_uv の v 単調性を条件とする）
  で [0,0.65]² が閉じる（d = 0.05: r ≥ 0.7429、W ≤ 0.5715、|e| ≤ 0.0946、
  |Ruv| ≤ 0.1861、Ω ≥ 0.3216）。d = 0.03 + r ≤ 1 では [0,0.68]² まで閉じる。
  無条件の joint 版（variant 'a'）は [0,0.62]² まで。
  0.68 の先は Ω ≤ 1 の V 帯比較（B1-sharp-3）がボトルネック。
  次葉 B1-step-7：W_uv の v 単調性の証明、またはそれを要しない
  joint T1 の鋭い化、および Ω 比較の鋭い化。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2CapProfiles

/-- (A1) 帽子での W_uv の閉形式：rhsW = (1/2)·Ω·W(1−W²)/r² に
    帽子データ Ω = r = cos²θ、W = sinθ を入れると sinθ/2。
    （1 − sin²θ = cos²θ を使う。) -/
theorem wuv_cap_eq {s : ℝ} (hcos : Real.cos (s / Real.sqrt 2) ≠ 0) :
    rhsW (capOm s) (capW s) (capR s) = Real.sin (s / Real.sqrt 2) / 2 := by
  have h1 : (1:ℝ) - Real.sin (s / Real.sqrt 2) ^ 2
      = Real.cos (s / Real.sqrt 2) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (s / Real.sqrt 2)
    linarith [h]
  unfold rhsW capOm capW capR
  rw [h1]
  field_simp
  ring

/-- (A2) 帽子プロファイルの積分：∫₀^u sin(s/√2)/2 ds = (1/√2)(1 − cos(u/√2))。
    `integral_eq_sub_of_hasDerivAt` を使う（#17 の教訓：
    `integral_deriv_eq_sub` は HasDerivAt 形の仮説では unifier が爆発する）。 -/
theorem capP_integral {u : ℝ} :
    (∫ s in (0:ℝ)..u, Real.sin (s / Real.sqrt 2) / 2)
      = (1 / Real.sqrt 2) * (1 - Real.cos (u / Real.sqrt 2)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t => (1 / Real.sqrt 2) * (1 - Real.cos (t / Real.sqrt 2)))
        (Real.sin (s / Real.sqrt 2) / 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) s :=
      (hasDerivAt_id s).div_const _
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / Real.sqrt 2))
        (-Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2)) s := by
      simpa using (Real.hasDerivAt_cos (s / Real.sqrt 2)).comp s h1
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.cos (t / Real.sqrt 2))
        (Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2)) s := by
      have h := (hasDerivAt_const s (1:ℝ)).sub h2
      apply h.congr_deriv
      ring
    have h4 := h3.const_mul (1 / Real.sqrt 2)
    apply h4.congr_deriv
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    calc (1 / Real.sqrt 2) * (Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2))
        = Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2) ^ 2 := by ring
      _ = Real.sin (s / Real.sqrt 2) / 2 := by rw [hsq2]; ring
  have hint : IntervalIntegrable (fun s => Real.sin (s / Real.sqrt 2) / 2)
      MeasureTheory.volume (0:ℝ) u := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  simp [Real.cos_zero]

/-- (A3) W_v の帽子プロファイル上界：W_uv(s,v) ≤ W_uv(s,0)（v について減少）
    なら、首からの積分表示と帽子での積分値から
    Dv F.W u v ≤ (1/√2)(1 − cos(u/√2))。
    帽子での積分値 hcapInt（FTC + 帽子閉形式）は仮説として取る。 -/
theorem Wv_le_capP_of_wuv_mono {F : WedgeFields} {a u v : ℝ}
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a a F)
    (hData : CFT.WedgeUniq.WedgeDataOn a a F)
    (hC : CFT.WedgeUniq.C2On a a F.W)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Ioo (0:ℝ) a)
    (hmono : ∀ s ∈ Icc (0:ℝ) a, Duv F.W s v ≤ Duv F.W s 0)
    (hcapInt : (∫ s in (0:ℝ)..u, rhsW (F.Om s 0) (F.W s 0) (F.r s 0))
      = (1 / Real.sqrt 2) * (1 - Real.cos (u / Real.sqrt 2))) :
    Dv F.W u v ≤ (1 / Real.sqrt 2) * (1 - Real.cos (u / Real.sqrt 2)) := by
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  have hvIcc : v ∈ Icc (0:ℝ) a := Set.Ioo_subset_Icc_self hv
  have hDv := CFT.R2BandEstimates.dv_W_eq_neck_add_source hEqs hData hC hu hv
  -- 両辺の積分を Duv の積分に書き換える。
  have hcong_v : (∫ s in (0:ℝ)..u, Duv F.W s v)
      = ∫ s in (0:ℝ)..u, rhsW (F.Om s v) (F.W s v) (F.r s v) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact (hEqs s ⟨hs.1, hs.2.trans hu.2⟩ v hvIcc).2.2
  have hcong_0 : (∫ s in (0:ℝ)..u, Duv F.W s 0)
      = ∫ s in (0:ℝ)..u, rhsW (F.Om s 0) (F.W s 0) (F.r s 0) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact (hEqs s ⟨hs.1, hs.2.trans hu.2⟩ 0 ⟨le_rfl, ha0⟩).2.2
  -- Duv の積分の可積分性（C2On の cont_uv のスライス）。
  have hint_v : IntervalIntegrable (fun s => Duv F.W s v)
      MeasureTheory.volume (0:ℝ) u := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.W) ∘ fun s => (s, v))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hvIcc⟩
    exact hcomp.intervalIntegrable_of_Icc hu.1
  have hint_0 : IntervalIntegrable (fun s => Duv F.W s 0)
      MeasureTheory.volume (0:ℝ) u := by
    have hcomp : ContinuousOn (Function.uncurry (Duv F.W) ∘ fun s => (s, (0:ℝ)))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, ⟨le_rfl, ha0⟩⟩
    exact hcomp.intervalIntegrable_of_Icc hu.1
  have hmono_int : (∫ s in (0:ℝ)..u, Duv F.W s v)
      ≤ ∫ s in (0:ℝ)..u, Duv F.W s 0 :=
    intervalIntegral.integral_mono_on hu.1 hint_v hint_0 (fun s hs => hmono s ⟨hs.1, hs.2.trans hu.2⟩)
  have hle : (∫ s in (0:ℝ)..u, rhsW (F.Om s v) (F.W s v) (F.r s v))
      ≤ (1 / Real.sqrt 2) * (1 - Real.cos (u / Real.sqrt 2)) := by
    rw [← hcong_v, ← hcapInt, ← hcong_0]
    exact hmono_int
  rw [hDv]
  exact hle

/-- (B0) r のプロファイル：|r_v| ≤ Rvmax なら r(u,v) ≥ r(u,0) − v·Rvmax。
    v 方向の FTC（C2Data の deriv_v）と積分の単調性。 -/
theorem r_ge_cap_sub_rvmax {F : WedgeFields} {a u v Rvmax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hrv : ∀ t ∈ Icc (0:ℝ) a, |Dv F.r u t| ≤ Rvmax) :
    F.r u 0 - v * Rvmax ≤ F.r u v := by
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) v,
      HasDerivAt (fun s => F.r u s) (Dv F.r u t) t := by
    intro t ht
    rw [Set.uIcc_of_le hv.1] at ht
    exact hC.deriv_v u hu t ⟨ht.1, ht.2.trans hv.2⟩
  have hcont : ContinuousOn (fun t => Dv F.r u t) (Icc (0:ℝ) v) := by
    have hcomp : ContinuousOn (Function.uncurry (Dv F.r) ∘ fun t => (u, t))
        (Icc (0:ℝ) v) := by
      apply hC.cont_v.comp _ _
      · exact continuousOn_const.prod continuousOn_id
      · intro t ht
        exact ⟨hu, ⟨ht.1, ht.2.trans hv.2⟩⟩
    exact hcomp
  have hint : IntervalIntegrable (fun t => Dv F.r u t)
      MeasureTheory.volume (0:ℝ) v :=
    hcont.intervalIntegrable_of_Icc hv.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_const : IntervalIntegrable (fun _ : ℝ => -Rvmax)
      MeasureTheory.volume (0:ℝ) v :=
    (continuous_const.neg).intervalIntegrable 0 v
  have hmono : (∫ _t in (0:ℝ)..v, (-Rvmax))
      ≤ ∫ t in (0:ℝ)..v, Dv F.r u t :=
    intervalIntegral.integral_mono_on hv.1 hint_const hint (fun t ht => by
      have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, ht.2.trans hv.2⟩
      have h := hrv t htIcc
      have h1 := (abs_le.mp h).1
      linarith [h1])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [hFTC] at hmono
  linarith [hmono]

/-- (B1) s = r² の v 微分から r_v への移行：Dv(r²) = 2·r·Dv r。
    単変数の積の微分（HasDerivAt.pow）から。 -/
theorem rv_le_of_sv_le {F : WedgeFields} {a u v B : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hSv : |Dv (fun s t => (F.r s t) ^ 2) u v| ≤ B)
    (hrpos : 0 < F.r u v) :
    |Dv F.r u v| ≤ B / (2 * F.r u v) := by
  have hpow := (hC.deriv_v u hu v hv).pow 2
  have hder : Dv (fun s t => (F.r s t) ^ 2) u v = 2 * F.r u v * Dv F.r u v := by
    have hd := hpow.deriv
    simp only [Dv] at hd ⊢
    rw [hd]
    ring
  rw [hder] at hSv
  have h2 : (0:ℝ) < 2 * F.r u v := by linarith [hrpos]
  have hmul : |2 * F.r u v * Dv F.r u v| = (2 * F.r u v) * |Dv F.r u v| := by
    rw [abs_mul, abs_of_pos h2]
  rw [hmul] at hSv
  have hle : |Dv F.r u v| ≤ B / (2 * F.r u v) := by
    rw [le_div_iff₀ h2]
    have h4 : |Dv F.r u v| * (2 * F.r u v) = (2 * F.r u v) * |Dv F.r u v| := by ring
    rw [h4]
    exact hSv
  exact hle

/-- (B1') s = r² の u 微分から r_u への移行（(B1) の双対）。 -/
theorem ru_le_of_su_le {F : WedgeFields} {a u v B : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hSu : |Du (fun s t => (F.r s t) ^ 2) u v| ≤ B)
    (hrpos : 0 < F.r u v) :
    |Du F.r u v| ≤ B / (2 * F.r u v) := by
  have hpow := (hC.deriv_u u hu v hv).pow 2
  have hder : Du (fun s t => (F.r s t) ^ 2) u v = 2 * F.r u v * Du F.r u v := by
    have hd := hpow.deriv
    simp only [Du] at hd ⊢
    rw [hd]
    ring
  rw [hder] at hSu
  have h2 : (0:ℝ) < 2 * F.r u v := by linarith [hrpos]
  have hmul : |2 * F.r u v * Du F.r u v| = (2 * F.r u v) * |Du F.r u v| := by
    rw [abs_mul, abs_of_pos h2]
  rw [hmul] at hSu
  have hle : |Du F.r u v| ≤ B / (2 * F.r u v) := by
    rw [le_div_iff₀ h2]
    have h4 : |Du F.r u v| * (2 * F.r u v) = (2 * F.r u v) * |Du F.r u v| := by ring
    rw [h4]
    exact hSu
  exact hle

/-- (B2) s 形の r_v 上界：s_v(u,v) = ∫₀^u Ω·e/r² ds（仮説 hSvInt。
    Duv(r²) の積の規則が要るので別葉に残す）のもとで、
    |Dv F.r u v| ≤ a·Ommax·Emax/(2·rmin³)。
    分母の増幅なし（Volterra 形 (1 − a·Rumax/rmin)⁻¹ を使わない）。 -/
theorem rvmax_s_form {F : WedgeFields} {a u v rmin Ommax Emax : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hrminpos : 0 < rmin) (hOmmax : 0 ≤ Ommax) (hEmax : 0 ≤ Emax)
    (hr : ∀ s ∈ Icc (0:ℝ) a, rmin ≤ F.r s v)
    (hrpos : ∀ s ∈ Icc (0:ℝ) a, 0 < F.r s v)
    (hOm : ∀ s ∈ Icc (0:ℝ) a, |F.Om s v| ≤ Ommax)
    (he : ∀ s ∈ Icc (0:ℝ) a,
      |(1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2| ≤ Emax)
    (hSvInt : Dv (fun s t => (F.r s t) ^ 2) u v
      = ∫ s in (0:ℝ)..u,
          F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2)
    (hint : IntervalIntegrable
      (fun s => F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2)
      MeasureTheory.volume (0:ℝ) u) :
    |Dv F.r u v| ≤ a * Ommax * Emax / (2 * rmin ^ 3) := by
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  -- 被積分関数の点ごとの上界。
  have hbnd : ∀ s ∈ Icc (0:ℝ) a,
      |F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2|
        ≤ Ommax * Emax / rmin ^ 2 := by
    intro s hs
    have h1 : |F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2)|
        ≤ Ommax * Emax := by
      rw [abs_mul]
      exact mul_le_mul (hOm s hs) (he s hs) (abs_nonneg _) hOmmax
    have h2 : rmin ^ 2 ≤ F.r s v ^ 2 :=
      pow_le_pow_left₀ hrminpos.le (hr s hs) 2
    have h3 : |F.r s v ^ 2| = F.r s v ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div, h3]
    have h4 : (0:ℝ) < rmin ^ 2 := pow_pos hrminpos 2
    calc |F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2)| / F.r s v ^ 2
        ≤ Ommax * Emax / F.r s v ^ 2 :=
          (div_le_div_iff_of_pos_right (pow_pos (hrpos s hs) 2)).mpr h1
      _ ≤ Ommax * Emax / rmin ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hOmmax hEmax) h4 h2
  -- s_v の上界：|∫| ≤ ∫|·| ≤ u·(Ommax·Emax/rmin²) ≤ a·(Ommax·Emax/rmin²)。
  have hSv : |Dv (fun s t => (F.r s t) ^ 2) u v|
      ≤ a * Ommax * Emax / rmin ^ 2 := by
    rw [hSvInt]
    have h1 : |∫ s in (0:ℝ)..u,
          F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2|
        ≤ ∫ s in (0:ℝ)..u,
          |F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2| :=
      intervalIntegral.abs_integral_le_integral_abs hu.1
    have h2 : (∫ s in (0:ℝ)..u,
          |F.Om s v * ((1 - F.W s v ^ 2) ^ 2 - F.r s v ^ 2) / F.r s v ^ 2|)
        ≤ u * (Ommax * Emax / rmin ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hu.1 hint.abs
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => Ommax * Emax / rmin ^ 2) 0 u)
        (fun s hs => hbnd s ⟨hs.1, hs.2.trans hu.2⟩)
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have h4 : u * (Ommax * Emax / rmin ^ 2) ≤ a * Ommax * Emax / rmin ^ 2 := by
      have h5 : (0:ℝ) ≤ Ommax * Emax / rmin ^ 2 :=
        div_nonneg (mul_nonneg hOmmax hEmax) (sq_nonneg rmin)
      have h6 : u * (Ommax * Emax / rmin ^ 2) ≤ a * (Ommax * Emax / rmin ^ 2) :=
        mul_le_mul_of_nonneg_right hu.2 h5
      have h7 : a * (Ommax * Emax / rmin ^ 2) = a * Ommax * Emax / rmin ^ 2 := by ring
      rw [h7] at h6
      exact h6
    exact h1.trans (h2.trans h4)
  -- r_v への移行と rmin による分母の置き換え。
  have hrv := rv_le_of_sv_le hC hu hv hSv (hrpos u hu)
  have h5 : (a * Ommax * Emax / rmin ^ 2) / (2 * F.r u v)
      ≤ a * Ommax * Emax / (2 * rmin ^ 3) := by
    have h6 : (0:ℝ) ≤ a * Ommax * Emax / rmin ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg ha0 hOmmax) hEmax) (sq_nonneg rmin)
    have h7 : (0:ℝ) < 2 * rmin := by linarith [hrminpos]
    have h8 : (2:ℝ) * rmin ≤ 2 * F.r u v := by
      apply mul_le_mul_of_nonneg_left (hr u hu) (by norm_num)
    have h9 : (a * Ommax * Emax / rmin ^ 2) / (2 * F.r u v)
        ≤ (a * Ommax * Emax / rmin ^ 2) / (2 * rmin) :=
      div_le_div_of_nonneg_left h6 h7 h8
    have h10 : (a * Ommax * Emax / rmin ^ 2) / (2 * rmin)
        = a * Ommax * Emax / (2 * rmin ^ 3) := by ring
    exact h9.trans_eq h10
  exact hrv.trans h5

/-- (B2') s 形の r_u 上界（(B2) の双対）：
    s_u(u,v) = s_u(u,0) + ∫₀^v Ω·e/r² dt（仮説 hSuInt）のもとで、
    |Du F.r u v| ≤ (capSu + a·Ommax·Emax/rmin²)/(2·rmin)。
    capSu は帽子での |s_u(u,0)| = 2·capR·|capR'| = 2√2·sin·cos³ の上界。 -/
theorem rumax_s_form {F : WedgeFields} {a u v rmin Ommax Emax capSu : ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hrminpos : 0 < rmin) (hOmmax : 0 ≤ Ommax) (hEmax : 0 ≤ Emax)
    (hr : ∀ t ∈ Icc (0:ℝ) a, rmin ≤ F.r u t)
    (hrpos : ∀ t ∈ Icc (0:ℝ) a, 0 < F.r u t)
    (hOm : ∀ t ∈ Icc (0:ℝ) a, |F.Om u t| ≤ Ommax)
    (he : ∀ t ∈ Icc (0:ℝ) a,
      |(1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2| ≤ Emax)
    (hSuInt : Du (fun s t => (F.r s t) ^ 2) u v
      = Du (fun s t => (F.r s t) ^ 2) u 0
        + ∫ t in (0:ℝ)..v,
            F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2)
    (hcapSu : |Du (fun s t => (F.r s t) ^ 2) u 0| ≤ capSu)
    (hint : IntervalIntegrable
      (fun t => F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2)
      MeasureTheory.volume (0:ℝ) v) :
    |Du F.r u v| ≤ (capSu + a * Ommax * Emax / rmin ^ 2) / (2 * rmin) := by
  have ha0 : (0:ℝ) ≤ a := hu.1.trans hu.2
  have hbnd : ∀ t ∈ Icc (0:ℝ) a,
      |F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2|
        ≤ Ommax * Emax / rmin ^ 2 := by
    intro t ht
    have h1 : |F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2)|
        ≤ Ommax * Emax := by
      rw [abs_mul]
      exact mul_le_mul (hOm t ht) (he t ht) (abs_nonneg _) hOmmax
    have h2 : rmin ^ 2 ≤ F.r u t ^ 2 :=
      pow_le_pow_left₀ hrminpos.le (hr t ht) 2
    have h3 : |F.r u t ^ 2| = F.r u t ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div, h3]
    have h4 : (0:ℝ) < rmin ^ 2 := pow_pos hrminpos 2
    calc |F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2)| / F.r u t ^ 2
        ≤ Ommax * Emax / F.r u t ^ 2 :=
          (div_le_div_iff_of_pos_right (pow_pos (hrpos t ht) 2)).mpr h1
      _ ≤ Ommax * Emax / rmin ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hOmmax hEmax) h4 h2
  have hSu : |Du (fun s t => (F.r s t) ^ 2) u v|
      ≤ capSu + a * Ommax * Emax / rmin ^ 2 := by
    rw [hSuInt]
    have h1 : |∫ t in (0:ℝ)..v,
          F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2|
        ≤ ∫ t in (0:ℝ)..v,
          |F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2| :=
      intervalIntegral.abs_integral_le_integral_abs hv.1
    have h2 : (∫ t in (0:ℝ)..v,
          |F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2|)
        ≤ v * (Ommax * Emax / rmin ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hv.1 hint.abs
        (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => Ommax * Emax / rmin ^ 2) 0 v)
        (fun t ht => hbnd t ⟨ht.1, ht.2.trans hv.2⟩)
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have h3 : v * (Ommax * Emax / rmin ^ 2) ≤ a * Ommax * Emax / rmin ^ 2 := by
      have h5 : (0:ℝ) ≤ Ommax * Emax / rmin ^ 2 :=
        div_nonneg (mul_nonneg hOmmax hEmax) (sq_nonneg rmin)
      have h6 : v * (Ommax * Emax / rmin ^ 2) ≤ a * (Ommax * Emax / rmin ^ 2) :=
        mul_le_mul_of_nonneg_right hv.2 h5
      have h7 : a * (Ommax * Emax / rmin ^ 2) = a * Ommax * Emax / rmin ^ 2 := by ring
      rw [h7] at h6
      exact h6
    have h4 : |Du (fun s t => (F.r s t) ^ 2) u 0
        + ∫ t in (0:ℝ)..v, F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2|
        ≤ |Du (fun s t => (F.r s t) ^ 2) u 0|
          + |∫ t in (0:ℝ)..v, F.Om u t * ((1 - F.W u t ^ 2) ^ 2 - F.r u t ^ 2) / F.r u t ^ 2| :=
      abs_add _ _
    exact h4.trans (by linarith [hcapSu, h1.trans h2, h3])
  have hru := ru_le_of_su_le hC hu hv hSu (hrpos v hv)
  have h5 : (capSu + a * Ommax * Emax / rmin ^ 2) / (2 * F.r u v)
      ≤ (capSu + a * Ommax * Emax / rmin ^ 2) / (2 * rmin) := by
    have h6 : (0:ℝ) ≤ capSu + a * Ommax * Emax / rmin ^ 2 := by
      have h7 : (0:ℝ) ≤ a * Ommax * Emax / rmin ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg ha0 hOmmax) hEmax) (sq_nonneg rmin)
      linarith [abs_nonneg (Du (fun s t => (F.r s t) ^ 2) u 0), hcapSu, h7]
    have h8 : (0:ℝ) < 2 * rmin := by linarith [hrminpos]
    have h9 : (2:ℝ) * rmin ≤ 2 * F.r u v :=
      mul_le_mul_of_nonneg_left (hr v hv) (by norm_num)
    exact div_le_div_of_nonneg_left h6 h8 h9
  exact hru.trans h5

end CFT.R2CapProfiles
