import CFT.Spherical.R2CapProfiles

/-
  命題帳 R2（地平線の分類の対応仮説）第23段:
  R2-L18-leaf-B1-Riemann-3 + W1d —— lb3 の u プロファイル化と T2 の rlow 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2)）で、
  W ∈ [0,1] のブートストラップ（B1）の r 下界と S 上界。
  r の下側プロファイル lb3 = cos²θ − u·v·Ruvmax は混合微分 r_uv の
  大域上界 Ruvmax を使うが、r_uv(s,t) は s が小さい所では小さい
  （E3(s) = Ommax·Emax(s)/(2rmin³)、Emax(s) = s·∫₀^s prof は s² で立ち上がる）。
  そこで lb3 をプロファイル版
    r(u,v) ≥ cos²θ(u) − v·∫₀^u Ruv(s) ds
  に置き換える（R3b）。また T2 の係数 cos⁶·sech²/rmin⁴ は
  r ≥ rlow_c = max(rmin, cos²θ − v·Rvmax_used) を使って
  cos⁶·sech²/rlow_c⁴ に鋭くする（W1d）。

  区間演算の結論（`検証スクリプト`、50 桁、全改良、RMAX1、刻み 0.02）:
  無条件 'a' は [0,0.74]² まで閉じるようになった（v11 は [0,0.70]²）。
  0.72 は it5、0.74 は it10 で閉鎖（r ≥ 0.6091、W ≤ 0.6444、
  |e| ≤ 0.3627、|Ruv| ≤ 1.1858）。ablation では W1d 単独で 0.70 → 0.74 に
  伸び、FINE48・RUVPROF 単独では限界は動かない（定数は改善）。
  'b' は [0,0.80]² のまま（0.82 は it3 で a²C = 1.446 対 限界 1.444804 と
  0.08% 差、rmin = 0.4980 も 1/2 を割る）、'c' も [0,0.78]² のまま。
  次葉は 'b' 0.82・'c' 0.80 の rmin 側（E3 → Ruv → rmin のフィードバック本体）。

  本モジュールはこの解析核を仮説形で形式化する:
  (1) lb3 のプロファイル版（r_v の積分表示と |r_uv| ≤ M(s) から）、
  (2) プロファイル積分 ≤ u·M(u)（大域版との比較）、
  (3) 線形プロファイルの積分 ∫₀^u (s/a)E3 ds = u²E3/(2a)（w1a_bounds の形）、
  (4) T2 係数の rlow 化（rlow_c ≥ rmin なら係数は小さくなる）、
  (5) (1)+(2) の組立て（プロファイル lb3 ≥ 大域 lb3）、
  (6) 線形 Ruv プロファイルの積分（∫₀^u (C + (s/a)E3) ds の閉形式）。
  積分表示そのもの（Duv(r²) の積の規則など）は仮説として取り、別葉に残す。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2RiemProf3

/-- (R3b-1) lb3 の u プロファイル版：|r_uv(s,t)| ≤ M(s)（M は s のみに依存）
    と首からの積分表示 Dv F.r u t = ∫₀^u Duv F.r s t のもとで
    r(u,v) ≥ r(u,0) − v·∫₀^u M(s) ds。
    v12 の lb3 = cos²θ − v·∫₀^u Ruv(s) ds（Ruv(s) = E3(s) + Rumax·Rvmax/rmin）
    の解析核。 -/
theorem r_ge_cap_sub_ruv_profile {F : WedgeFields} {a u v : ℝ} {M : ℝ → ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hRvInt : ∀ t ∈ Icc (0:ℝ) a, Dv F.r u t = ∫ s in (0:ℝ)..u, Duv F.r s t)
    (hMint : IntervalIntegrable M MeasureTheory.volume (0:ℝ) u)
    (hM : ∀ s ∈ Icc (0:ℝ) u, ∀ t ∈ Icc (0:ℝ) a, |Duv F.r s t| ≤ M s) :
    F.r u 0 - v * (∫ s in (0:ℝ)..u, M s) ≤ F.r u v := by
  -- Duv のスライスの可積分性（C2On の cont_uv から）。
  have hint_uv : ∀ t ∈ Icc (0:ℝ) a,
      IntervalIntegrable (fun s => Duv F.r s t) MeasureTheory.volume (0:ℝ) u := by
    intro t ht
    have hcomp : ContinuousOn (Function.uncurry (Duv F.r) ∘ fun s => (s, t))
        (Icc (0:ℝ) u) := by
      apply hC.cont_uv.comp _ _
      · exact continuousOn_id.prod continuousOn_const
      · intro s hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, ht⟩
    exact hcomp.intervalIntegrable_of_Icc hu.1
  have hDv_le : ∀ t ∈ Icc (0:ℝ) a, |Dv F.r u t| ≤ ∫ s in (0:ℝ)..u, M s := by
    intro t ht
    rw [hRvInt t ht]
    calc |∫ s in (0:ℝ)..u, Duv F.r s t|
        ≤ ∫ s in (0:ℝ)..u, |Duv F.r s t| :=
          intervalIntegral.abs_integral_le_integral_abs hu.1
      _ ≤ ∫ s in (0:ℝ)..u, M s :=
          intervalIntegral.integral_mono_on hu.1 (hint_uv t ht).abs hMint
            (fun s hs => hM s hs t ht)
  exact CFT.R2CapProfiles.r_ge_cap_sub_rvmax hC hu hv hDv_le

/-- (R3b-2) プロファイル積分は大域上界 × 長さ以下：M(s) ≤ M(u) なら
    ∫₀^u M(s) ds ≤ u·M(u)。すなわちプロファイル版 lb3 は大域版 lb3 以上。
    （E3(s) が s で増大することの比較方向。E3PROF と同じ材料。） -/
theorem ruv_int_le_mul {M : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hMint : IntervalIntegrable M MeasureTheory.volume (0:ℝ) u)
    (hMono : ∀ s ∈ Icc (0:ℝ) u, M s ≤ M u) :
    (∫ s in (0:ℝ)..u, M s) ≤ u * M u := by
  have hint_const : IntervalIntegrable (fun _ : ℝ => M u)
      MeasureTheory.volume (0:ℝ) u :=
    continuous_const.intervalIntegrable 0 u
  have h := intervalIntegral.integral_mono_on hu hMint hint_const
    (fun s hs => hMono s hs)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h

/-- (R3b-3) 線形プロファイルの積分：∫₀^u (s/a)·E3 ds = u²·E3/(2a)。
    w1a_bounds の RUVPROF 線形版（E3(s) ≤ (s/a)·E3）の積分形。
    原始関数は s²·E3/(2a)（FTC は `integral_eq_sub_of_hasDerivAt`）。 -/
theorem integral_linear_profile {u a E3 : ℝ} (ha : a ≠ 0) :
    (∫ s in (0:ℝ)..u, (s / a) * E3) = u ^ 2 * E3 / (2 * a) := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t => t ^ 2 * E3 / (2 * a)) ((s / a) * E3) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * E3 / (2 * a))
        ((2 * s) * (E3 / (2 * a))) s := by
      have hp := hasDerivAt_pow 2 s
      have hq := hp.const_mul (E3 / (2 * a))
      convert hq using 1
      · funext t; ring
      · ring
    have h2 : (s / a) * E3 = (2 * s) * (E3 / (2 * a)) := by
      field_simp
      ring
    rw [h2]
    exact h1
  have hint : IntervalIntegrable (fun s => (s / a) * E3)
      MeasureTheory.volume (0:ℝ) u :=
    ((continuous_id.div_const a).mul continuous_const).intervalIntegrable 0 u
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  simp

/-- (W1d-1) T2 係数の rlow 化：rlow_c ≥ rmin > 0 なら
    cos⁶·sech²/rlow_c⁴ ≤ cos⁶·sech²/rmin⁴。
    v12 の 'a'/'b' の T2 係数（'c'/'e' と同じ形）の代数核。 -/
theorem t2_coeff_le_of_rlow {c6 s2 rmin rlow : ℝ}
    (hc : 0 ≤ c6 * s2) (hrmin : 0 < rmin) (hr : rmin ≤ rlow) :
    c6 * s2 / rlow ^ 4 ≤ c6 * s2 / rmin ^ 4 := by
  have h4 : rmin ^ 4 ≤ rlow ^ 4 := pow_le_pow_left₀ hrmin.le hr 4
  exact div_le_div_of_nonneg_left hc (pow_pos hrmin 4) h4

/-- (R3b-4) 組立て：プロファイル版 lb3 は大域版 lb3 以上。
    (1) の ∫₀^u M(s) ds を (2) で u·M(u) で抑えると
    r(u,v) ≥ r(u,0) − v·u·M(u)（大域 lb3 の形）が従う。 -/
theorem r_ge_cap_sub_ruv_global {F : WedgeFields} {a u v : ℝ} {M : ℝ → ℝ}
    (hC : CFT.WedgeUniq.C2On a a F.r)
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hRvInt : ∀ t ∈ Icc (0:ℝ) a, Dv F.r u t = ∫ s in (0:ℝ)..u, Duv F.r s t)
    (hMint : IntervalIntegrable M MeasureTheory.volume (0:ℝ) u)
    (hM : ∀ s ∈ Icc (0:ℝ) u, ∀ t ∈ Icc (0:ℝ) a, |Duv F.r s t| ≤ M s)
    (hMono : ∀ s ∈ Icc (0:ℝ) u, M s ≤ M u) :
    F.r u 0 - v * (u * M u) ≤ F.r u v := by
  have h1 := r_ge_cap_sub_ruv_profile hC hu hv hRvInt hMint hM
  have h2 := ruv_int_le_mul hu.1 hMint hMono
  have h3 : v * (∫ s in (0:ℝ)..u, M s) ≤ v * (u * M u) :=
    mul_le_mul_of_nonneg_left h2 hv.1
  linarith [h1, h3]

/-- (R3b-5) 線形 Ruv プロファイルの積分：Ruv(s) = C + (s/a)·E3 と置くと
    ∫₀^u Ruv(s) ds = u·C + u²·E3/(2a)。
    w1a_bounds の lb3 線形版（∫₀^u Ruv ≤ u·(Rumax·Rvmax/rmin) + u²·E3/(2a)）
    の閉形式。 -/
theorem integral_ruv_linear {u a E3 C : ℝ} (ha : a ≠ 0) :
    (∫ s in (0:ℝ)..u, (C + (s / a) * E3)) = u * C + u ^ 2 * E3 / (2 * a) := by
  have hC : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume (0:ℝ) u :=
    continuous_const.intervalIntegrable 0 u
  have hE : IntervalIntegrable (fun s => (s / a) * E3)
      MeasureTheory.volume (0:ℝ) u :=
    ((continuous_id.div_const a).mul continuous_const).intervalIntegrable 0 u
  rw [intervalIntegral.integral_add hC hE, intervalIntegral.integral_const,
    integral_linear_profile ha, sub_zero, smul_eq_mul]

end CFT.R2RiemProf3
