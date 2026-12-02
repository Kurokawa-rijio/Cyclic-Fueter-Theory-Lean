import CFT.Junction.E2DiffPropagate
import CFT.Junction.E2DiffOmWEquation
import CFT.Junction.E2DiffSystemIdentify
import CFT.Junction.E2DiffSystemLipschitz

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第2部 (b) (E2-2c-16b-2b) (2026-11-23 日中):
  残差の u 微分の公式 (W 行)。

  16b の細分:
  - 16b-1 [済]: 残差 D_r・D_W・D_Om の定義と首の光線上の消滅。
  - 16b-2a [済]: r 行の残差の u 微分の公式 (係数差の形)。
  - 16b-2b [この段]: W 行の残差の u 微分の公式。rhsW は 3 変数で、
    Du D_W = Σ (F での偏微分 − 候補での偏微分)·(U 2, U 1, U 0)
    という係数差の形になる。行 1 の B・C はすべて 0 なので、Uu・Uv
    の項は出ない。行 1 の係数が rhsW の 3 つの偏微分に一致することは
    sympy で照合済み (/tmp/e2_2c16b2b_check.py: 偏微分 3 件、
    係数差の形の数値スポットチェック 5 例)。
  - 16b-2c [次回以降]: Om 行の残差の u 微分の公式。ruv スロットの
    u 微分 Uuv 0 が行 0 の式に置き換わる分だけ
    (c_ruv^F − c_ruv^cand)·[行 0 の式] の項が余分に出る。
  - 16b-3 [次回以降]: 残差と差分 δ := 候補 − F の連立 Volterra 系に
    よる一意性 (D ≡ 0 かつ δ ≡ 0)。Du D は残差だけの斉次方程式には
    ならないため、伝播は残差単独の ODE ではなく (δ, D) の連立系として
    扱う。
  - 16b-4 [次回以降]: 組立て (候補が WedgeEvolutionEqs を満たすこと)。

  この段の内容:
  (1) rhsW の 3 変数合成の鎖則の HasDerivAt 版
      (e2_rhsW_chain_hasDerivAt)。e2_rhsW_chain_rule (2c-6) の
      構成をそのまま使い、値だけを鎖則の右辺の形に取り直す。
  (2) 主定理 e2_resW_deriv_u: Du D_W の係数差の形。F 側の係数は
      行 1 の実効係数 (A' 1 j・B' 1 j・C' 1 j、行 1 は元の行列と
      同じ。B'・C' の行 1 はすべて 0) で、候補側の係数は候補の値
      (Õ, W̃, R̃) での rhsW の偏微分。
  (3) 仮定について: U は微分した系の解 (hSys、2c-15 の存在定理が
      与える形)、候補の動径は 0 でない (hR、鎖則の c ≠ 0)。
      F 側の正則性 (F.r ≠ 0 など) はこの段の代数には要らない
      (係数は式として与えられ、系の方程式は仮定として取る)。
-/

open Real Set

namespace CFT.E2

/-- rhsW の 3 変数合成の鎖則の HasDerivAt 版。
    値は e2_rhsW_chain_rule の右辺の形。 -/
theorem e2_rhsW_chain_hasDerivAt {a b c : ℝ → ℝ} {u₀ : ℝ}
    (ha : DifferentiableAt ℝ a u₀) (hb : DifferentiableAt ℝ b u₀)
    (hc : DifferentiableAt ℝ c u₀) (hc0 : c u₀ ≠ 0) :
    HasDerivAt (fun u => CFT.Wedge.rhsW (a u) (b u) (c u))
      (((1 / 2) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 2) * deriv a u₀
        + ((1 / 2) * (a u₀) * (1 - 3 * (b u₀) ^ 2) / (c u₀) ^ 2) * deriv b u₀
        + (-(a u₀) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 3) * deriv c u₀) u₀ := by
  have hfun : (fun u => CFT.Wedge.rhsW (a u) (b u) (c u))
      = fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2)) / (c u) ^ 2 := by
    funext u
    show (1 / 2) * (a u) * (b u) * (1 - (b u) ^ 2) / (c u) ^ 2
        = (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2)) / (c u) ^ 2
    ring
  have hb2 : HasDerivAt (fun u => (b u) ^ 2) _ u₀ := (hb.hasDerivAt).pow 2
  have h1m : HasDerivAt (fun u => 1 - (b u) ^ 2) _ u₀ := hb2.const_sub 1
  have hprod : HasDerivAt (fun u => (b u) * (1 - (b u) ^ 2)) _ u₀ :=
    hb.hasDerivAt.mul h1m
  have hmul : HasDerivAt (fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2))) _ u₀ :=
    ((ha.hasDerivAt).const_mul (1 / 2)).mul hprod
  have h : HasDerivAt (fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2))
      / (c u) ^ 2) _ u₀ :=
    hmul.div ((hc.hasDerivAt).pow 2) (pow_ne_zero 2 hc0)
  have hder : deriv (fun u => (1 / 2) * (a u) * ((b u) * (1 - (b u) ^ 2))
      / (c u) ^ 2) u₀
      = ((1 / 2) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 2) * deriv a u₀
        + ((1 / 2) * (a u₀) * (1 - 3 * (b u₀) ^ 2) / (c u₀) ^ 2) * deriv b u₀
        + (-(a u₀) * (b u₀) * (1 - (b u₀) ^ 2) / (c u₀) ^ 3) * deriv c u₀ := by
    rw [← hfun]
    exact e2_rhsW_chain_rule ha hb hc hc0
  rw [hfun]
  exact h.congr_deriv (h.deriv.symm.trans hder)

/-- W 行の残差の u 微分の公式 (係数差の形)。
    F 側の係数は行 1 の実効係数 (2c-8 の行列の行 1)、候補側の係数は
    候補の値での rhsW の偏微分。B'・C' の行 1 はすべて 0 なので
    Uu・Uv の項は出ない。 -/
theorem e2_resW_deriv_u {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) :
    deriv (fun u' => e2ResW U Uv u' v) u
      = (((1 / 2) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 2
          - (1 / 2) * (e2IntCand U 1 u v)
            * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 2) * U 2 u v
        + ((1 / 2) * (F.Om u v) * (1 - 3 * (F.W u v) ^ 2) / (F.r u v) ^ 2
          - (1 / 2) * (e2IntCand U 2 u v)
            * (1 - 3 * (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 2) * U 1 u v
        + (-(F.Om u v) * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 3
          - (-(e2IntCand U 2 u v) * (e2IntCand U 1 u v)
            * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 3)) * U 0 u v) := by
  have h1 : HasDerivAt (fun u' => Uv 1 u' v) (Uuv 1 u v) u :=
    (hC2 1).deriv_uv_u u v
  have h2 : HasDerivAt (fun u' => CFT.Wedge.rhsW (e2IntCand U 2 u' v)
      (e2IntCand U 1 u' v) (e2IntCand U 0 u' v))
      (((1 / 2) * (e2IntCand U 1 u v) * (1 - (e2IntCand U 1 u v) ^ 2)
          / (e2IntCand U 0 u v) ^ 2) * U 2 u v
        + ((1 / 2) * (e2IntCand U 2 u v)
          * (1 - 3 * (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 2) * U 1 u v
        + (-(e2IntCand U 2 u v) * (e2IntCand U 1 u v)
          * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 3) * U 0 u v) u := by
    have h2' := e2_rhsW_chain_hasDerivAt
      (a := fun u' => e2IntCand U 2 u' v) (b := fun u' => e2IntCand U 1 u' v)
      (c := fun u' => e2IntCand U 0 u' v)
      (e2_int_cand_hasDerivAt_u hC2 2 u v).differentiableAt
      (e2_int_cand_hasDerivAt_u hC2 1 u v).differentiableAt
      (e2_int_cand_hasDerivAt_u hC2 0 u v).differentiableAt hR
    rw [(e2_int_cand_hasDerivAt_u hC2 2 u v).deriv,
      (e2_int_cand_hasDerivAt_u hC2 1 u v).deriv,
      (e2_int_cand_hasDerivAt_u hC2 0 u v).deriv] at h2'
    exact h2'
  have hsub : HasDerivAt (fun u' => e2ResW U Uv u' v)
      (Uuv 1 u v
        - (((1 / 2) * (e2IntCand U 1 u v) * (1 - (e2IntCand U 1 u v) ^ 2)
            / (e2IntCand U 0 u v) ^ 2) * U 2 u v
          + ((1 / 2) * (e2IntCand U 2 u v)
            * (1 - 3 * (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 2) * U 1 u v
          + (-(e2IntCand U 2 u v) * (e2IntCand U 1 u v)
            * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 3) * U 0 u v)) u := by
    have hfun : (fun u' => e2ResW U Uv u' v)
        = fun u' => Uv 1 u' v - CFT.Wedge.rhsW (e2IntCand U 2 u' v)
            (e2IntCand U 1 u' v) (e2IntCand U 0 u' v) :=
      funext fun u' => rfl
    rw [hfun]
    exact h1.sub h2
  have hexp : e2DiffRHSof F 1 u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v)
      = ∑ j, (e2DiffEffA F 1 j u v * U j u v + e2DiffEffB F 1 j u v * Uu j u v
          + e2DiffEffC F 1 j u v * Uv j u v) := rfl
  rw [hsub.deriv, hSys 1 u hu v hv, hexp, Fin.sum_univ_three]
  simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB,
    e2DiffCoeffC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

end CFT.E2
