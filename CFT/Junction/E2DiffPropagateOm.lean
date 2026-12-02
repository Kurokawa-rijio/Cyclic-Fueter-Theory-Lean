import CFT.Junction.E2DiffPropagate
import CFT.Junction.E2DiffOmWEquation
import CFT.Junction.E2DiffSystemIdentify
import CFT.Junction.E2DiffSystemLipschitz

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第2部 (c) (E2-2c-16b-2c) (2026-11-23 日中):
  残差の u 微分の公式 (Om 行)。

  16b の細分:
  - 16b-1 [済]: 残差 D_r・D_W・D_Om の定義と首の光線上の消滅。
  - 16b-2a [済]: r 行の残差の u 微分の公式 (係数差の形)。
  - 16b-2b [済]: W 行の残差の u 微分の公式 (rhsW は 3 変数)。
  - 16b-2c [この段]: Om 行の残差の u 微分の公式。ruv スロットの
    u 微分 Uuv 0 が行 0 の式に置き換わる分だけ
    (c_ruv^F − c_ruv^cand)·[行 0 の式] の項が余分に出る。行 2 の
    係数が rhsOm の 6 つの偏微分に一致することと、係数差の形の
    主恒等式は sympy で照合済み (/tmp/e2_2c16b2c_check.py:
    偏微分 6 件、主恒等式の記号的な確認と数値スポットチェック 5 例)。
  - 16b-3 [次回以降]: 残差と差分 δ := 候補 − F の連立 Volterra 系に
    よる一意性 (D ≡ 0 かつ δ ≡ 0)。Du D は残差だけの斉次方程式には
    ならないため、伝播は残差単独の ODE ではなく (δ, D) の連立系として
    扱う。
  - 16b-4 [次回以降]: 組立て (候補が WedgeEvolutionEqs を満たすこと)。

  この段の内容:
  (1) rhsOm の 6 変数合成の鎖則の HasDerivAt 版
      (e2_rhsOm_chain_hasDerivAt)。e2_rhsOm_chain_rule (2c-6) の
      構成をそのまま使い、値だけを鎖則の右辺の形に取り直す。
  (2) 主定理 e2_resOm_deriv_u: Du D_Om の係数差の形。F 側の係数は
      行 2 の係数 (A 2 j・B 2 2・C 2 2、2c-8 の行列の行 2) で、
      候補側の係数は候補の値 (Õ, U 2, Õ_v, Uv 0, R̃, W̃) での
      rhsOm の偏微分。ruv スロットの u 微分は行 0 の式
      (e2DiffRHSof F 0) に置き換わるため、余分な項
      (c_ruv^F − c_ruv^cand)·[行 0 の式] が出る。
  (3) 仮定について: U は微分した系の解 (hSys、2c-15 の存在定理が
      与える形)、候補の動径は 0 でない (hR、鎖則の e ≠ 0)、候補の
      Ω は 0 でない (hOm、鎖則の a ≠ 0)。
      F 側の正則性 (F.r ≠ 0 など) はこの段の代数には要らない
      (係数は式として与えられ、系の方程式は仮定として取る)。
-/

open Real Set

namespace CFT.E2

/-- rhsOm の 6 変数合成の鎖則の HasDerivAt 版。
    値は e2_rhsOm_chain_rule の右辺の形。 -/
theorem e2_rhsOm_chain_hasDerivAt {a b c d e f : ℝ → ℝ} {u₀ : ℝ}
    (ha : DifferentiableAt ℝ a u₀) (hb : DifferentiableAt ℝ b u₀)
    (hc : DifferentiableAt ℝ c u₀) (hd : DifferentiableAt ℝ d u₀)
    (he : DifferentiableAt ℝ e u₀) (hf : DifferentiableAt ℝ f u₀)
    (ha0 : a u₀ ≠ 0) (he0 : e u₀ ≠ 0) :
    HasDerivAt (fun u => CFT.Wedge.rhsOm (a u) (b u) (c u) (d u) (e u) (f u))
      ((-(b u₀) * (c u₀) / (a u₀) ^ 2 - 2 * (d u₀) / (e u₀)
          - 2 * (a u₀) * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 4) * deriv a u₀
        + ((c u₀) / (a u₀)) * deriv b u₀
        + ((b u₀) / (a u₀)) * deriv c u₀
        + (-2 * (a u₀) / (e u₀)) * deriv d u₀
        + (2 * (a u₀) * (d u₀) / (e u₀) ^ 2
            + 4 * (a u₀) ^ 2 * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 5) * deriv e u₀
        + (4 * (a u₀) ^ 2 * (f u₀) * (1 - (f u₀) ^ 2) / (e u₀) ^ 4)
          * deriv f u₀) u₀ := by
  have hfun : (fun u => CFT.Wedge.rhsOm (a u) (b u) (c u) (d u) (e u) (f u))
      = fun u => (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
          - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4 := by
    funext u
    show (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
        - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4
        = (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
          - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4
    ring
  have hbc : HasDerivAt (fun u => (b u) * (c u)) _ u₀ :=
    hb.hasDerivAt.mul hc.hasDerivAt
  have hterm1 : HasDerivAt (fun u => (b u) * (c u) / (a u)) _ u₀ :=
    hbc.div ha.hasDerivAt ha0
  have hterm2 : HasDerivAt (fun u => 2 * (a u) * (d u) / (e u)) _ u₀ :=
    (((ha.hasDerivAt).const_mul 2).mul hd.hasDerivAt).div he.hasDerivAt he0
  have hf2 : HasDerivAt (fun u => (f u) ^ 2) _ u₀ := (hf.hasDerivAt).pow 2
  have h1m : HasDerivAt (fun u => 1 - (f u) ^ 2) _ u₀ := hf2.const_sub 1
  have h1sq : HasDerivAt (fun u => (1 - (f u) ^ 2) ^ 2) _ u₀ := h1m.pow 2
  have ha2 : HasDerivAt (fun u => (a u) ^ 2) _ u₀ := (ha.hasDerivAt).pow 2
  have hnum : HasDerivAt (fun u => (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2) _ u₀ :=
    ha2.mul h1sq
  have he4 : HasDerivAt (fun u => (e u) ^ 4) _ u₀ := (he.hasDerivAt).pow 4
  have hterm3 : HasDerivAt (fun u => (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2
      / (e u) ^ 4) _ u₀ :=
    hnum.div he4 (pow_ne_zero 4 he0)
  have h : HasDerivAt (fun u => (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
      - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4) _ u₀ :=
    (hterm1.sub hterm2).sub hterm3
  have hder : deriv (fun u => (b u) * (c u) / (a u) - 2 * (a u) * (d u) / (e u)
      - (a u) ^ 2 * (1 - (f u) ^ 2) ^ 2 / (e u) ^ 4) u₀
      = (-(b u₀) * (c u₀) / (a u₀) ^ 2 - 2 * (d u₀) / (e u₀)
          - 2 * (a u₀) * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 4) * deriv a u₀
        + ((c u₀) / (a u₀)) * deriv b u₀
        + ((b u₀) / (a u₀)) * deriv c u₀
        + (-2 * (a u₀) / (e u₀)) * deriv d u₀
        + (2 * (a u₀) * (d u₀) / (e u₀) ^ 2
            + 4 * (a u₀) ^ 2 * (1 - (f u₀) ^ 2) ^ 2 / (e u₀) ^ 5) * deriv e u₀
        + (4 * (a u₀) ^ 2 * (f u₀) * (1 - (f u₀) ^ 2) / (e u₀) ^ 4)
          * deriv f u₀ := by
    rw [← hfun]
    exact e2_rhsOm_chain_rule ha hb hc hd he hf ha0 he0
  rw [hfun]
  exact h.congr_deriv (h.deriv.symm.trans hder)

/-- Om 行の残差の u 微分の公式 (係数差の形 + ruv スロットの余分な項)。
    F 側の係数は行 2 の係数 (2c-8 の行列の行 2)、候補側の係数は
    候補の値での rhsOm の偏微分。ruv スロットの u 微分 Uuv 0 は
    行 0 の式に置き換わる。 -/
theorem e2_resOm_deriv_u {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) (hOm : e2IntCand U 2 u v ≠ 0) :
    deriv (fun u' => e2ResOm U Uv u' v) u
      = ((-(CFT.Wedge.Du F.Om u v) * (CFT.Wedge.Dv F.Om u v) / (F.Om u v) ^ 2
          - 2 * (CFT.Wedge.Duv F.r u v) / (F.r u v)
          - 2 * F.Om u v * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 4
          - (-(U 2 u v) * (e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v) ^ 2
            - 2 * (Uv 0 u v) / (e2IntCand U 0 u v)
            - 2 * (e2IntCand U 2 u v) * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
              / (e2IntCand U 0 u v) ^ 4)) * U 2 u v
        + (4 * (F.Om u v) ^ 2 * (F.W u v) * (1 - (F.W u v) ^ 2) / (F.r u v) ^ 4
          - 4 * (e2IntCand U 2 u v) ^ 2 * (e2IntCand U 1 u v)
            * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 4) * U 1 u v
        + ((2 * F.Om u v * (CFT.Wedge.Duv F.r u v) / (F.r u v) ^ 2
            + 4 * (F.Om u v) ^ 2 * (1 - (F.W u v) ^ 2) ^ 2 / (F.r u v) ^ 5)
          - (2 * (e2IntCand U 2 u v) * (Uv 0 u v) / (e2IntCand U 0 u v) ^ 2
            + 4 * (e2IntCand U 2 u v) ^ 2 * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
              / (e2IntCand U 0 u v) ^ 5)) * U 0 u v
        + ((CFT.Wedge.Dv F.Om u v) / (F.Om u v)
          - (e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v)) * Uu 2 u v
        + ((CFT.Wedge.Du F.Om u v) / (F.Om u v)
          - (U 2 u v) / (e2IntCand U 2 u v)) * Uv 2 u v
        + (-2 * F.Om u v / F.r u v
          - (-2 * (e2IntCand U 2 u v) / (e2IntCand U 0 u v)))
          * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
            + e2DiffCoeffB F 0 j u v * Uu j u v
            + e2DiffCoeffC F 0 j u v * Uv j u v))) := by
  have h1 : HasDerivAt (fun u' => Uv 2 u' v) (Uuv 2 u v) u :=
    (hC2 2).deriv_uv_u u v
  have h2 : HasDerivAt (fun u' => CFT.Wedge.rhsOm (e2IntCand U 2 u' v)
      (U 2 u' v) (e2IntCandV Uv 2 u' v) (Uv 0 u' v) (e2IntCand U 0 u' v)
      (e2IntCand U 1 u' v))
      ((-(U 2 u v) * (e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v) ^ 2
          - 2 * (Uv 0 u v) / (e2IntCand U 0 u v)
          - 2 * (e2IntCand U 2 u v) * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
            / (e2IntCand U 0 u v) ^ 4) * U 2 u v
        + ((e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v)) * Uu 2 u v
        + ((U 2 u v) / (e2IntCand U 2 u v)) * Uv 2 u v
        + (-2 * (e2IntCand U 2 u v) / (e2IntCand U 0 u v)) * Uuv 0 u v
        + (2 * (e2IntCand U 2 u v) * (Uv 0 u v) / (e2IntCand U 0 u v) ^ 2
          + 4 * (e2IntCand U 2 u v) ^ 2 * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
            / (e2IntCand U 0 u v) ^ 5) * U 0 u v
        + (4 * (e2IntCand U 2 u v) ^ 2 * (e2IntCand U 1 u v)
          * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 4)
          * U 1 u v) u := by
    have h2' := e2_rhsOm_chain_hasDerivAt
      (a := fun u' => e2IntCand U 2 u' v) (b := fun u' => U 2 u' v)
      (c := fun u' => e2IntCandV Uv 2 u' v) (d := fun u' => Uv 0 u' v)
      (e := fun u' => e2IntCand U 0 u' v) (f := fun u' => e2IntCand U 1 u' v)
      (e2_int_cand_hasDerivAt_u hC2 2 u v).differentiableAt
      ((hC2 2).deriv_u u v).differentiableAt
      (e2_int_candV_hasDerivAt_u hC2 2 u v).differentiableAt
      ((hC2 0).deriv_uv_u u v).differentiableAt
      (e2_int_cand_hasDerivAt_u hC2 0 u v).differentiableAt
      (e2_int_cand_hasDerivAt_u hC2 1 u v).differentiableAt hOm hR
    rw [(e2_int_cand_hasDerivAt_u hC2 2 u v).deriv,
      ((hC2 2).deriv_u u v).deriv,
      (e2_int_candV_hasDerivAt_u hC2 2 u v).deriv,
      ((hC2 0).deriv_uv_u u v).deriv,
      (e2_int_cand_hasDerivAt_u hC2 0 u v).deriv,
      (e2_int_cand_hasDerivAt_u hC2 1 u v).deriv] at h2'
    exact h2'
  have hsub : HasDerivAt (fun u' => e2ResOm U Uv u' v)
      (Uuv 2 u v
        - ((-(U 2 u v) * (e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v) ^ 2
            - 2 * (Uv 0 u v) / (e2IntCand U 0 u v)
            - 2 * (e2IntCand U 2 u v) * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
              / (e2IntCand U 0 u v) ^ 4) * U 2 u v
          + ((e2IntCandV Uv 2 u v) / (e2IntCand U 2 u v)) * Uu 2 u v
          + ((U 2 u v) / (e2IntCand U 2 u v)) * Uv 2 u v
          + (-2 * (e2IntCand U 2 u v) / (e2IntCand U 0 u v)) * Uuv 0 u v
          + (2 * (e2IntCand U 2 u v) * (Uv 0 u v) / (e2IntCand U 0 u v) ^ 2
            + 4 * (e2IntCand U 2 u v) ^ 2 * (1 - (e2IntCand U 1 u v) ^ 2) ^ 2
              / (e2IntCand U 0 u v) ^ 5) * U 0 u v
          + (4 * (e2IntCand U 2 u v) ^ 2 * (e2IntCand U 1 u v)
            * (1 - (e2IntCand U 1 u v) ^ 2) / (e2IntCand U 0 u v) ^ 4)
            * U 1 u v)) u := by
    have hfun : (fun u' => e2ResOm U Uv u' v)
        = fun u' => Uv 2 u' v - CFT.Wedge.rhsOm (e2IntCand U 2 u' v)
            (U 2 u' v) (e2IntCandV Uv 2 u' v) (Uv 0 u' v)
            (e2IntCand U 0 u' v) (e2IntCand U 1 u' v) :=
      funext fun u' => rfl
    rw [hfun]
    exact h1.sub h2
  have hexp : e2DiffRHSof F 2 u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v)
      = ∑ j, (e2DiffEffA F 2 j u v * U j u v + e2DiffEffB F 2 j u v * Uu j u v
          + e2DiffEffC F 2 j u v * Uv j u v) := rfl
  have hexp0 : e2DiffRHSof F 0 u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v)
      = ∑ j, (e2DiffCoeffA F 0 j u v * U j u v + e2DiffCoeffB F 0 j u v * Uu j u v
          + e2DiffCoeffC F 0 j u v * Uv j u v) := rfl
  rw [hsub.deriv, hSys 2 u hu v hv, hexp, Fin.sum_univ_three,
    hSys 0 u hu v hv, hexp0, Fin.sum_univ_three]
  simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB,
    e2DiffCoeffC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  ring

end CFT.E2
