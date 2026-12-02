import CFT.Junction.E2LightCone
import CFT.Junction.E2RayNeck

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第17段 (E2-2c-17) (2026-11-24 日中): 診断量 D̃ の一階微分の明示式と
  光線上の消滅。

  命題帳 E2: E2-2c-2/3 で両光線の上で D̃ = 0 が解析的に閉じ、残るは内部での
  D̃ < 0 の符号の解析的な証明 (数値診断は内部で D̃ < 0、角の近くで D̃ ≈ −t³/2)。
  この段はその符号論の土台として、D̃ の一階微分 Du D̃・Dv D̃ を、発展方程式
  (Duv r = rhsR) と拘束 (Duu r・Dvv r の式) を使って、場の値と一階微分だけの
  明示式に帰着させる。

  明示式 (s := √Ω、su := Du Ω/(2√Ω)、sv := Dv Ω/(2√Ω) と置く):
    Du D̃ = √2·su·W + √2·s·Du W − (Duv r − Duu r),
    Dv D̃ = √2·sv·W + √2·s·Dv W − (Dvv r − Duv r),
  ここで Duv r = rhsR(Ω, W, Du r, Dv r, r)、
  Duu r = (Du Ω/Ω)·Du r − 2(Du W)²/r、
  Dvv r = (Dv Ω/Ω)·Dv r − 2(Dv W)²/r (拘束 C_u・C_v)。
  sympy による照合 (/tmp/e2/dtilde_du_dv.py): 上の式をさらに展開した
  分子形は
    Du D̃ = (−W⁴s³ + 2W²s³ + 2√2·W·r³·s·su − 4(Du W)²r²s + 2√2·Du W·r³s²
            + 4r³·Du r·su + 2r²·Du r·Dv r·s + r²s³ − s³)/(2r³s),
    Dv D̃ = (W⁴s³ − 2W²s³ + 2√2·W·r³·s·sv + 4(Dv W)²r²s + 2√2·Dv W·r³s²
            − 4r³·Dv r·sv − 2r²·Du r·Dv r·s − r²s³ + s³)/(2r³s)。
  数値による照合 (/tmp/e2/dtilde_dudv_sign.py、WedgeEvolution.py の発展、
  N = 200/400、u, v ∈ [0, 1]): 上の明示式は D̃ の有限差分と 10⁻⁵ 精度で一致。
  さらに内部では Du D̃ < 0 かつ Dv D̃ < 0 (最小値 ≈ −0.37、負でない点は
  有限差分の誤差レベル 10⁻⁴ のみ)。光線の上では Du D̃ = 0 (v = 0)・
  Dv D̃ = 0 (u = 0) で、D̃ ≡ 0 と整合する。

  仮定について: v 方向の微分では Du r の v 微分 = Duv r という混合偏微分の
  交換を仮定として明示する (hDu。E2-2c-3 の hComm と同じ流儀で、「C¹ 解に
  対する」形の定理にする)。u 方向の微分では Dv r の u 微分 = Duv r が要る
  (hDv。同じく交換の仮定)。交換の導出は残る (E2-2c-4 の C² 性に属する)。

  正直な記録 — 符号はこの段では閉じていない: 明示式の分子の符号は自明では
  なく、Dv D̃ < 0 を示すには一階微分の符号 (内部で Du r < 0、Dv r ≤ 0、
  Du Ω < 0、Dv Ω < 0、Du W > 0、Dv W ≥ 0、Du r + Dv r < 0 など。数値では
  確認済み、/tmp/e2/first_deriv_signs.py) のような解の大域的な単調性の
  補題と、分子の鋭い評価が要る。Duv D̃ の明示式も sympy で得たが
  (/tmp/e2/dtilde_duv2.py・dtilde_duv3.py)、その符号も自明ではない
  (数値では内部で Duv D̃ < 0、最小値 ≈ −0.48)。符号の解析的な証明は
  次回以降に回す。フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open scoped Topology

namespace CFT.E2

/-- D̃ の u 切片の微分可能性と、その微分係数の構造形。 -/
theorem e2_dtilde_hasDerivAt_u (Om W r : ℝ → ℝ → ℝ) (u v : ℝ)
    (hOm : HasDerivAt (fun u' => Om u' v) (CFT.Wedge.Du Om u v) u)
    (hW : HasDerivAt (fun u' => W u' v) (CFT.Wedge.Du W u v) u)
    (hDv : HasDerivAt (fun u' => CFT.Wedge.Dv r u' v) (CFT.Wedge.Duv r u v) u)
    (hDu : HasDerivAt (fun u' => CFT.Wedge.Du r u' v) (CFT.Wedge.Duu r u v) u)
    (hOmpos : 0 < Om u v) :
    HasDerivAt (fun u' => e2Dtilde Om W r u' v)
      (Real.sqrt 2 * (CFT.Wedge.Du Om u v / (2 * Real.sqrt (Om u v))) * W u v
        + Real.sqrt 2 * Real.sqrt (Om u v) * CFT.Wedge.Du W u v
        - (CFT.Wedge.Duv r u v - CFT.Wedge.Duu r u v)) u := by
  have hsqrt : HasDerivAt (fun u' => Real.sqrt (Om u' v))
      (CFT.Wedge.Du Om u v / (2 * Real.sqrt (Om u v))) u :=
    hOm.sqrt (ne_of_gt hOmpos)
  have hmul : HasDerivAt (fun u' => Real.sqrt (Om u' v) * W u' v)
      (CFT.Wedge.Du Om u v / (2 * Real.sqrt (Om u v)) * W u v
        + Real.sqrt (Om u v) * CFT.Wedge.Du W u v) u :=
    hsqrt.mul hW
  have hcmul : HasDerivAt (fun u' => Real.sqrt 2 * (Real.sqrt (Om u' v) * W u' v))
      (Real.sqrt 2 * (CFT.Wedge.Du Om u v / (2 * Real.sqrt (Om u v)) * W u v
        + Real.sqrt (Om u v) * CFT.Wedge.Du W u v)) u :=
    hmul.const_mul (Real.sqrt 2)
  have hsub : HasDerivAt (fun u' => CFT.Wedge.Dv r u' v - CFT.Wedge.Du r u' v)
      (CFT.Wedge.Duv r u v - CFT.Wedge.Duu r u v) u :=
    hDv.sub hDu
  have hcomb := hcmul.sub hsub
  have hfun : (fun u' => e2Dtilde Om W r u' v)
      = fun u' => Real.sqrt 2 * (Real.sqrt (Om u' v) * W u' v)
        - (CFT.Wedge.Dv r u' v - CFT.Wedge.Du r u' v) := by
    funext u'
    simp only [e2Dtilde]
    ring
  rw [hfun]
  exact hcomb.congr_deriv (by ring)

/-- D̃ の u 微分の構造形。 -/
theorem e2_dtilde_Du (Om W r : ℝ → ℝ → ℝ) (u v : ℝ)
    (hOm : HasDerivAt (fun u' => Om u' v) (CFT.Wedge.Du Om u v) u)
    (hW : HasDerivAt (fun u' => W u' v) (CFT.Wedge.Du W u v) u)
    (hDv : HasDerivAt (fun u' => CFT.Wedge.Dv r u' v) (CFT.Wedge.Duv r u v) u)
    (hDu : HasDerivAt (fun u' => CFT.Wedge.Du r u' v) (CFT.Wedge.Duu r u v) u)
    (hOmpos : 0 < Om u v) :
    deriv (fun u' => e2Dtilde Om W r u' v) u
      = Real.sqrt 2 * (CFT.Wedge.Du Om u v / (2 * Real.sqrt (Om u v))) * W u v
        + Real.sqrt 2 * Real.sqrt (Om u v) * CFT.Wedge.Du W u v
        - (CFT.Wedge.Duv r u v - CFT.Wedge.Duu r u v) :=
  (e2_dtilde_hasDerivAt_u Om W r u v hOm hW hDv hDu hOmpos).deriv

/-- D̃ の u 微分の明示式 (発展方程式と拘束 C_u を代入した形)。 -/
theorem e2_dtilde_Du_eq {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hCon : CFT.Wedge.WedgeConstraints F)
    (hOm : HasDerivAt (fun u' => F.Om u' v) (CFT.Wedge.Du F.Om u v) u)
    (hW : HasDerivAt (fun u' => F.W u' v) (CFT.Wedge.Du F.W u v) u)
    (hDv : HasDerivAt (fun u' => CFT.Wedge.Dv F.r u' v) (CFT.Wedge.Duv F.r u v) u)
    (hDu : HasDerivAt (fun u' => CFT.Wedge.Du F.r u' v) (CFT.Wedge.Duu F.r u v) u)
    (hOmpos : 0 < F.Om u v) :
    deriv (fun u' => e2Dtilde F.Om F.W F.r u' v) u
      = Real.sqrt 2 * (CFT.Wedge.Du F.Om u v / (2 * Real.sqrt (F.Om u v))) * F.W u v
        + Real.sqrt 2 * Real.sqrt (F.Om u v) * CFT.Wedge.Du F.W u v
        - (CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
            (CFT.Wedge.Dv F.r u v) (F.r u v)
          - ((CFT.Wedge.Du F.Om u v / F.Om u v) * CFT.Wedge.Du F.r u v
            - 2 * (CFT.Wedge.Du F.W u v) ^ 2 / F.r u v)) := by
  have hduv : CFT.Wedge.Duv F.r u v
      = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v) := (hEv u v).1
  have hduu : CFT.Wedge.Duu F.r u v
      = (CFT.Wedge.Du F.Om u v / F.Om u v) * CFT.Wedge.Du F.r u v
        - 2 * (CFT.Wedge.Du F.W u v) ^ 2 / F.r u v := by
    have h := (hCon u v).1
    linear_combination h
  rw [e2_dtilde_Du F.Om F.W F.r u v hOm hW hDv hDu hOmpos, hduv, hduu]

/-- D̃ の v 切片の微分可能性と、その微分係数の構造形。 -/
theorem e2_dtilde_hasDerivAt_v (Om W r : ℝ → ℝ → ℝ) (u v : ℝ)
    (hOm : HasDerivAt (fun v' => Om u v') (CFT.Wedge.Dv Om u v) v)
    (hW : HasDerivAt (fun v' => W u v') (CFT.Wedge.Dv W u v) v)
    (hDv : HasDerivAt (fun v' => CFT.Wedge.Dv r u v') (CFT.Wedge.Dvv r u v) v)
    (hDu : HasDerivAt (fun v' => CFT.Wedge.Du r u v') (CFT.Wedge.Duv r u v) v)
    (hOmpos : 0 < Om u v) :
    HasDerivAt (fun v' => e2Dtilde Om W r u v')
      (Real.sqrt 2 * (CFT.Wedge.Dv Om u v / (2 * Real.sqrt (Om u v))) * W u v
        + Real.sqrt 2 * Real.sqrt (Om u v) * CFT.Wedge.Dv W u v
        - (CFT.Wedge.Dvv r u v - CFT.Wedge.Duv r u v)) v := by
  have hsqrt : HasDerivAt (fun v' => Real.sqrt (Om u v'))
      (CFT.Wedge.Dv Om u v / (2 * Real.sqrt (Om u v))) v :=
    hOm.sqrt (ne_of_gt hOmpos)
  have hmul : HasDerivAt (fun v' => Real.sqrt (Om u v') * W u v')
      (CFT.Wedge.Dv Om u v / (2 * Real.sqrt (Om u v)) * W u v
        + Real.sqrt (Om u v) * CFT.Wedge.Dv W u v) v :=
    hsqrt.mul hW
  have hcmul : HasDerivAt (fun v' => Real.sqrt 2 * (Real.sqrt (Om u v') * W u v'))
      (Real.sqrt 2 * (CFT.Wedge.Dv Om u v / (2 * Real.sqrt (Om u v)) * W u v
        + Real.sqrt (Om u v) * CFT.Wedge.Dv W u v)) v :=
    hmul.const_mul (Real.sqrt 2)
  have hsub : HasDerivAt (fun v' => CFT.Wedge.Dv r u v' - CFT.Wedge.Du r u v')
      (CFT.Wedge.Dvv r u v - CFT.Wedge.Duv r u v) v :=
    hDv.sub hDu
  have hcomb := hcmul.sub hsub
  have hfun : (fun v' => e2Dtilde Om W r u v')
      = fun v' => Real.sqrt 2 * (Real.sqrt (Om u v') * W u v')
        - (CFT.Wedge.Dv r u v' - CFT.Wedge.Du r u v') := by
    funext v'
    simp only [e2Dtilde]
    ring
  rw [hfun]
  exact hcomb.congr_deriv (by ring)

/-- D̃ の v 微分の構造形。 -/
theorem e2_dtilde_Dv (Om W r : ℝ → ℝ → ℝ) (u v : ℝ)
    (hOm : HasDerivAt (fun v' => Om u v') (CFT.Wedge.Dv Om u v) v)
    (hW : HasDerivAt (fun v' => W u v') (CFT.Wedge.Dv W u v) v)
    (hDv : HasDerivAt (fun v' => CFT.Wedge.Dv r u v') (CFT.Wedge.Dvv r u v) v)
    (hDu : HasDerivAt (fun v' => CFT.Wedge.Du r u v') (CFT.Wedge.Duv r u v) v)
    (hOmpos : 0 < Om u v) :
    deriv (fun v' => e2Dtilde Om W r u v') v
      = Real.sqrt 2 * (CFT.Wedge.Dv Om u v / (2 * Real.sqrt (Om u v))) * W u v
        + Real.sqrt 2 * Real.sqrt (Om u v) * CFT.Wedge.Dv W u v
        - (CFT.Wedge.Dvv r u v - CFT.Wedge.Duv r u v) :=
  (e2_dtilde_hasDerivAt_v Om W r u v hOm hW hDv hDu hOmpos).deriv

/-- D̃ の v 微分の明示式 (発展方程式と拘束 C_v を代入した形)。 -/
theorem e2_dtilde_Dv_eq {F : CFT.Wedge.WedgeFields} (u v : ℝ)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hCon : CFT.Wedge.WedgeConstraints F)
    (hOm : HasDerivAt (fun v' => F.Om u v') (CFT.Wedge.Dv F.Om u v) v)
    (hW : HasDerivAt (fun v' => F.W u v') (CFT.Wedge.Dv F.W u v) v)
    (hDv : HasDerivAt (fun v' => CFT.Wedge.Dv F.r u v') (CFT.Wedge.Dvv F.r u v) v)
    (hDu : HasDerivAt (fun v' => CFT.Wedge.Du F.r u v') (CFT.Wedge.Duv F.r u v) v)
    (hOmpos : 0 < F.Om u v) :
    deriv (fun v' => e2Dtilde F.Om F.W F.r u v') v
      = Real.sqrt 2 * (CFT.Wedge.Dv F.Om u v / (2 * Real.sqrt (F.Om u v))) * F.W u v
        + Real.sqrt 2 * Real.sqrt (F.Om u v) * CFT.Wedge.Dv F.W u v
        - ((CFT.Wedge.Dv F.Om u v / F.Om u v) * CFT.Wedge.Dv F.r u v
            - 2 * (CFT.Wedge.Dv F.W u v) ^ 2 / F.r u v
          - CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
            (CFT.Wedge.Dv F.r u v) (F.r u v)) := by
  have hduv : CFT.Wedge.Duv F.r u v
      = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v) := (hEv u v).1
  have hdvv : CFT.Wedge.Dvv F.r u v
      = (CFT.Wedge.Dv F.Om u v / F.Om u v) * CFT.Wedge.Dv F.r u v
        - 2 * (CFT.Wedge.Dv F.W u v) ^ 2 / F.r u v := by
    have h := (hCon u v).2
    linear_combination h
  rw [e2_dtilde_Dv F.Om F.W F.r u v hOm hW hDv hDu hOmpos, hduv, hdvv]

/-- 光線 v = 0 の上で Du D̃ = 0 (D̃ ≡ 0 の u 微分)。 -/
theorem e2_dtilde_Du_ray_v0 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    deriv (fun u' => e2Dtilde F.Om F.W F.r u' 0) u = 0 := by
  have h : (fun u' => e2Dtilde F.Om F.W F.r u' 0) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
    exact e2_ray_dtilde_eq_zero hEv hData hRv u' hu'
  have h2 : deriv (fun u' => e2Dtilde F.Om F.W F.r u' 0) u
      = deriv (fun _ => (0 : ℝ)) u := Filter.EventuallyEq.deriv_eq h
  rw [h2, deriv_const]

/-- 光線 u = 0 の上で Dv D̃ = 0 (D̃ ≡ 0 の v 微分)。 -/
theorem e2_dtilde_Dv_ray_u0 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (v : ℝ) :
    deriv (fun v' => e2Dtilde F.Om F.W F.r 0 v') v = 0 := by
  have h : (fun v' => e2Dtilde F.Om F.W F.r 0 v') = fun _ => 0 :=
    funext fun v' => e2_neck_dtilde_eq_zero hEv hData hRu hComm v'
  rw [h, deriv_const]

end CFT.E2
