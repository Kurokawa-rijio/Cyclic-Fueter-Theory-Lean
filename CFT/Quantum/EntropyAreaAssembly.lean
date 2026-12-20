/-
  S 枠 S4：鞍点近似とエントロピー S = β∂_βI − I = A/4G。

  鞍点近似 Z ≈ e^{−I} は、ここでは証明する主張ではなく定義（入力）として置く
  （`saddlePartition`。揺らぎの行列式などの補正は含まない）。この定義のもとで
  log Z = −I であり、エントロピーの定義 S = β∂_βI − I（`entropyFromAction`）は
  (1 − β∂_β) log Z と同じものになる。
  Schwarzschild では、円錐の特異点がない条件が β = 8πGM を与え、作用の境界の項 βM/2
  （S2b、G = 1 の形）に M = β/(8πG) を代入した β の関数 I(β) = β²/(16πG) について
  βI′(β) − I(β) = β²/(16πG) = A/4G（A = 4π(2GM)²）。
  RN では I = (β/2)(M − ΦQ)（S2d-3、G = 1）と Smarr 関係 M = 2TS + ΦQ、βT = 1 から
  S = πr₊² = A/4 が出る。ただし Φ を固定したときの ∂_βI = M − ΦQ は、
  解の族に沿う変分（第一法則）の入力として仮定に明示する。
-/
import CFT.Quantum.RNEuclideanAction
import CFT.Quantum.SchwarzschildTemperature

namespace CFT.GHY

open Filter Topology Real

/-- S4-0（定義・入力）：鞍点近似 Z ≈ e^{−I} を定義として置く。
    真の分配関数との一致は主張しない（揺らぎの補正は含まない） -/
noncomputable def saddlePartition (I : ℝ → ℝ) (β : ℝ) : ℝ := Real.exp (-(I β))

/-- S4-0′（定義）：エントロピー S = β∂_βI − I。微分の値 I′ は引数として与え、
    実際に微分であることは各定理の仮定（HasDerivAt）で明示する -/
noncomputable def entropyFromAction (I : ℝ → ℝ) (β I' : ℝ) : ℝ := β * I' - I β

/-- S4-1（計算・軽）：鞍点の定義のもとで log Z = −I -/
theorem log_saddlePartition (I : ℝ → ℝ) (β : ℝ) :
    Real.log (saddlePartition I β) = -I β := by
  unfold saddlePartition
  exact Real.log_exp _

/-- S4-2（計算・軽）：I の微分が I′ なら log Z の微分は −I′。仮定：HasDerivAt I I′ β -/
theorem hasDerivAt_log_saddlePartition (I : ℝ → ℝ) (β I' : ℝ)
    (hI : HasDerivAt I I' β) :
    HasDerivAt (fun b => Real.log (saddlePartition I b)) (-I') β := by
  have heq : (fun b => Real.log (saddlePartition I b)) = fun b => -(I b) :=
    funext fun b => log_saddlePartition I b
  rw [heq]
  exact hI.neg

/-- S4-3（計算・軽）：S = β∂_βI − I は (1 − β∂_β) log Z の形と一致する。
    仮定：HasDerivAt I I′ β -/
theorem entropyFromAction_eq_log_sub (I : ℝ → ℝ) (β I' : ℝ)
    (hI : HasDerivAt I I' β) :
    entropyFromAction I β I' = Real.log (saddlePartition I β) - β * (-I') := by
  unfold entropyFromAction
  rw [log_saddlePartition]
  ring1

/-- S4-4（定義）：Schwarzschild の作用を β の関数として書いたもの I(β) = β²/(16πG)。
    境界の項 βM/2 に円錐条件 β = 8πGM（すなわち M = β/(8πG)）を代入した形 -/
noncomputable def schwarzschildSaddleAction (G β : ℝ) : ℝ := β ^ 2 / (16 * π * G)

/-- S4-5（計算・軽）：I(β) = β²/(16πG) の微分は β/(8πG)。仮定：G ≠ 0 -/
theorem schwarzschildSaddleAction_hasDerivAt (G β : ℝ) (hG : G ≠ 0) :
    HasDerivAt (schwarzschildSaddleAction G) (β / (8 * π * G)) β := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h := (hasDerivAt_pow 2 β).div_const (16 * π * G)
  show HasDerivAt (fun b : ℝ => b ^ 2 / (16 * π * G)) (β / (8 * π * G)) β
  refine h.congr_deriv ?_
  first | (field_simp; ring1) | (field_simp; done)

/-- S4-6（計算・軽）：βI′(β) − I(β) = β²/(16πG)。仮定：G ≠ 0 -/
theorem schwarzschild_entropy_eq (G β : ℝ) (hG : G ≠ 0) :
    entropyFromAction (schwarzschildSaddleAction G) β (β / (8 * π * G))
      = β ^ 2 / (16 * π * G) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold entropyFromAction schwarzschildSaddleAction
  first | (field_simp; ring1) | (field_simp; done)

/-- S4（組立て・中）：Schwarzschild では S = β∂_βI − I = A/4G（A = 4π(2GM)²）で、
    作用は I = βM/2 に戻る。仮定：G > 0、M > 0、円錐の特異点がない条件
    (f₁/2)β = 2π（f₁ = 1/(2GM) は地平線での f = 1 − 2GM/r の傾き）。
    鞍点近似 Z ≈ e^{−I} 自体は定義（入力）であり、ここでは証明しない -/
theorem schwarzschild_entropy_area (G M β : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hcone : (1 / (2 * G * M)) / 2 * β = 2 * π) :
    entropyFromAction (schwarzschildSaddleAction G) β (β / (8 * π * G))
        = (4 * π * (2 * G * M) ^ 2) / (4 * G)
      ∧ schwarzschildSaddleAction G β = β * M / 2
      ∧ β = 8 * π * G * M := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hG0 : G ≠ 0 := hG.ne'
  have hM0 : M ≠ 0 := hM.ne'
  have hf1 : 0 < 1 / (2 * G * M) := by positivity
  have hβ : β = 4 * π / (1 / (2 * G * M)) :=
    (Thermo.conical_period (1 / (2 * G * M)) β hf1).mp hcone
  have hβ' : β = 8 * π * G * M := by
    rw [hβ]
    first | (field_simp; ring1) | (field_simp; done)
  refine ⟨?_, ?_, hβ'⟩
  · rw [schwarzschild_entropy_eq G β hG0, hβ']
    first | (field_simp; ring1) | (field_simp; done)
  · unfold schwarzschildSaddleAction
    rw [hβ']
    first | (field_simp; ring1) | (field_simp; done)

/-- S4-RN（組立て・中、条件付き）：RN（G = 1）では S = β∂_βI − I = πr₊² = A/4
    （A = 4πr₊²、Φ = Q/r₊、M は地平線の質量、T = (r₊ − Q²/r₊)/(4πr₊²)）。
    仮定：r₊ > 0、βT = 1、I の値 I(β) = (β/2)(M − ΦQ)（S2d-3 の極限の値）、
    および Φ を固定したときの微分 ∂_βI = M − ΦQ（解の族に沿う変分の入力。
    この微分の値はここでは証明しない） -/
theorem rn_entropy_area (I : ℝ → ℝ) (β rp Q : ℝ) (hp : 0 < rp)
    (hβ : β * ((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2)) = 1)
    (hI : I β = β / 2 * (Thermo.Mrn rp Q - (Q / rp) * Q))
    (hderiv : HasDerivAt I (Thermo.Mrn rp Q - (Q / rp) * Q) β) :
    entropyFromAction I β (Thermo.Mrn rp Q - (Q / rp) * Q) = π * rp ^ 2
      ∧ entropyFromAction I β (Thermo.Mrn rp Q - (Q / rp) * Q)
        = (4 * π * rp ^ 2) / 4 := by
  have hsm := Thermo.smarr rp Q hp.ne'
  have he := (Thermo.euclid_action β (Thermo.Mrn rp Q)
    ((rp - Q ^ 2 / rp) / (4 * π * rp ^ 2)) (π * rp ^ 2) (Q / rp) Q hsm hβ).2
  have hmain : entropyFromAction I β (Thermo.Mrn rp Q - (Q / rp) * Q)
      = π * rp ^ 2 := by
    unfold entropyFromAction
    rw [hI]
    linear_combination he
  refine ⟨hmain, ?_⟩
  rw [hmain]
  ring1

end CFT.GHY
