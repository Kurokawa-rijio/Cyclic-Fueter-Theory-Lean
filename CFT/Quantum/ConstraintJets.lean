/-
  鍵 K4（XV.12）：球対称な EYM の拘束 H、H_x の変分の計算（多項式の部分）。

  点ごとの値を文字とみて、i = 1/Λ、j = 1/r、c = 1/(4ℓ²) の多項式で書く。
  * `dP`：密度 nH + ζH_x。`dP_eq` で、台帳の H = H_g + H_m、H_x と同じ式であることを示す。
  * `gL` … `gC`：∫(nH + ζH_x)dx の、Λ, r, W, P_Λ, P_r, P_W についての汎関数の微分。
  * `dP_line`：場を動かしたときの密度の微分 = Σ(勾配)·δ + δn·H + Φ′。
  * `bracket_alg`：二つの拘束の括弧の密度 = 拘束の線形結合 + B′。
  式と linear_combination の係数は SymPy で作った。微分は実際の関数の `HasDerivAt`。
  汎関数としての主張と見出しは `CFT.Quantum.ConstraintAlgebra` で述べる。
-/
import CFT.Unification.XV12CanonicalMassAssembly
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

namespace CFT.Canon

open CFT.XV12CanonicalMass

/-- 拘束の密度 nH + ζH_x を、i = 1/Λ、j = 1/r、c = 1/(4ℓ²) の多項式で書いたもの（定義） -/
noncomputable def dP (l c i j L L1 r r1 r2 W W1 PL PL1 Pr PW n z : ℝ) : ℝ :=
    (-1 / 2 : ℝ) * L * n + (1 : ℝ) * PW * W1 * z + (1 : ℝ) * Pr * r1 * z + (1 / 2 : ℝ) * i * n * r1 * r1 + (-1 :
    ℝ) * L * PL1 * z + (1 : ℝ) * PW * PW * c * i * n + (1 : ℝ) * i * n * r * r2 + ((1 : ℝ) * l ^ 2) * W1 * W1 *
    i * n + (1 / 2 : ℝ) * L * PL * PL * j * j * n + ((1 / 2 : ℝ) * l ^ 2) * L * j * j * n + (-1 : ℝ) * PL * Pr *
    j * n + ((1 / 2 : ℝ) * l ^ 2) * L * W * W * W * W * j * j * n + ((-1 : ℝ) * l ^ 2) * L * W * W * j * j * n +
    (-1 : ℝ) * L1 * i * i * n * r * r1

/-- 補題（軽）：多項式の形は、台帳の H = H_g + H_m、H_x と同じ -/
theorem dP_eq (l L L1 r r1 r2 W W1 PL PL1 Pr PW n z : ℝ) :
    n * (gravHamiltonianJet r r1 r2 L L1 PL Pr + matterHamiltonianJet r L PW W W1 l)
      + z * momentumConstraintJet r1 L PL1 Pr PW W1
      = dP l (1 / (4 * l ^ 2)) L⁻¹ r⁻¹ L L1 r r1 r2 W W1 PL PL1 Pr PW n z := by
  unfold gravHamiltonianJet matterHamiltonianJet momentumConstraintJet dP
  ring

/-- 補題（中）：引数の関数が C¹ 級なら、密度も C¹ 級 -/
theorem dP_C1 (l c : ℝ) {V : Set (ℝ × ℝ)} {i j L L1 r r1 r2 W W1 PL PL1 Pr PW n z : ℝ × ℝ → ℝ}
    (hi : ContDiffOn ℝ 1 i V)
    (hj : ContDiffOn ℝ 1 j V)
    (hL : ContDiffOn ℝ 1 L V)
    (hL1 : ContDiffOn ℝ 1 L1 V)
    (hr : ContDiffOn ℝ 1 r V)
    (hr1 : ContDiffOn ℝ 1 r1 V)
    (hr2 : ContDiffOn ℝ 1 r2 V)
    (hW : ContDiffOn ℝ 1 W V)
    (hW1 : ContDiffOn ℝ 1 W1 V)
    (hPL : ContDiffOn ℝ 1 PL V)
    (hPL1 : ContDiffOn ℝ 1 PL1 V)
    (hPr : ContDiffOn ℝ 1 Pr V)
    (hPW : ContDiffOn ℝ 1 PW V)
    (hn : ContDiffOn ℝ 1 n V)
    (hz : ContDiffOn ℝ 1 z V) :
    ContDiffOn ℝ 1 (fun p => dP l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (PL p) (PL1 p) (Pr p) (PW p) (n p) (z p)) V := by
  have cc : ∀ k : ℝ, ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => k) V := fun k => contDiffOn_const
  have hc := cc c
  unfold dP
  exact ((((((((((((((((cc (-1 / 2 : ℝ)).mul hL).mul hn).add ((((cc (1 : ℝ)).mul hPW).mul hW1).mul hz)).add ((((cc (1 : ℝ)).mul hPr).mul hr1).mul hz)).add (((((cc (1 / 2 : ℝ)).mul hi).mul hn).mul hr1).mul hr1)).add ((((cc (-1 : ℝ)).mul hL).mul hPL1).mul hz)).add ((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr).mul hr2)).add (((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn)).add (((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn)).add (((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn)).add (((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn)).add (((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr).mul hr1))

/-- 補題（中）：引数の関数が連続なら、密度も連続 -/
theorem dP_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 PL PL1 Pr PW n z : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPW : ContinuousOn PW S)
    (hn : ContinuousOn n S)
    (hz : ContinuousOn z S) :
    ContinuousOn (fun p => dP l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (PL p) (PL1 p) (Pr p) (PW p) (n p) (z p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold dP
  exact ((((((((((((((((cc (-1 / 2 : ℝ)).mul hL).mul hn).add ((((cc (1 : ℝ)).mul hPW).mul hW1).mul hz)).add ((((cc (1 : ℝ)).mul hPr).mul hr1).mul hz)).add (((((cc (1 / 2 : ℝ)).mul hi).mul hn).mul hr1).mul hr1)).add ((((cc (-1 : ℝ)).mul hL).mul hPL1).mul hz)).add ((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr).mul hr2)).add (((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn)).add (((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn)).add (((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn)).add (((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn)).add (((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr).mul hr1))

/-- 計算（中）：密度の微分（合成関数の微分） -/
theorem dP_deriv (l c t : ℝ) {i j L L1 r r1 r2 W W1 PL PL1 Pr PW n z : ℝ → ℝ} {di dj dL dL1 dr dr1 dr2 dW dW1 dPL dPL1 dPr dPW dn dz : ℝ}
    (hi : HasDerivAt i di t)
    (hj : HasDerivAt j dj t)
    (hL : HasDerivAt L dL t)
    (hL1 : HasDerivAt L1 dL1 t)
    (hr : HasDerivAt r dr t)
    (hr1 : HasDerivAt r1 dr1 t)
    (hr2 : HasDerivAt r2 dr2 t)
    (hW : HasDerivAt W dW t)
    (hW1 : HasDerivAt W1 dW1 t)
    (hPL : HasDerivAt PL dPL t)
    (hPL1 : HasDerivAt PL1 dPL1 t)
    (hPr : HasDerivAt Pr dPr t)
    (hPW : HasDerivAt PW dPW t)
    (hn : HasDerivAt n dn t)
    (hz : HasDerivAt z dz t) :
    HasDerivAt (fun p => dP l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (PL p) (PL1 p) (Pr p) (PW p) (n p) (z p))
      ((-1 / 2 : ℝ) * L t * dn + (-1 / 2 : ℝ) * dL * n t + (1 : ℝ) * PW t * W1 t * dz + (1 : ℝ) * PW t * dW1 * z
      t + (1 : ℝ) * Pr t * dr1 * z t + (1 : ℝ) * Pr t * dz * r1 t + (1 : ℝ) * W1 t * dPW * z t + (1 : ℝ) * dPr *
      r1 t * z t + (1 / 2 : ℝ) * di * n t * r1 t * r1 t + (1 / 2 : ℝ) * dn * i t * r1 t * r1 t + (-1 : ℝ) * L t
      * PL1 t * dz + (-1 : ℝ) * L t * dPL1 * z t + (-1 : ℝ) * PL1 t * dL * z t + (1 : ℝ) * PW t * PW t * c * di
      * n t + (1 : ℝ) * PW t * PW t * c * dn * i t + (1 : ℝ) * di * n t * r t * r2 t + ((1 : ℝ) * l ^ 2) * W1 t
      * W1 t * di * n t + (1 : ℝ) * dn * i t * r t * r2 t + ((1 : ℝ) * l ^ 2) * W1 t * W1 t * dn * i t + (1 : ℝ)
      * dr * i t * n t * r2 t + (1 : ℝ) * dr1 * i t * n t * r1 t + (1 : ℝ) * dr2 * i t * n t * r t + (1 / 2 : ℝ)
      * L t * PL t * PL t * dn * j t * j t + ((1 / 2 : ℝ) * l ^ 2) * L t * dn * j t * j t + (1 / 2 : ℝ) * PL t *
      PL t * dL * j t * j t * n t + ((1 / 2 : ℝ) * l ^ 2) * dL * j t * j t * n t + (-1 : ℝ) * PL t * Pr t * dj *
      n t + (-1 : ℝ) * PL t * Pr t * dn * j t + (-1 : ℝ) * PL t * dPr * j t * n t + (-1 : ℝ) * Pr t * dPL * j t
      * n t + (1 : ℝ) * L t * PL t * dPL * j t * j t * n t + (1 : ℝ) * L t * PL t * PL t * dj * j t * n t + ((1
      : ℝ) * l ^ 2) * L t * dj * j t * n t + ((1 / 2 : ℝ) * l ^ 2) * L t * W t * W t * W t * W t * dn * j t * j
      t + ((1 / 2 : ℝ) * l ^ 2) * W t * W t * W t * W t * dL * j t * j t * n t + ((-1 : ℝ) * l ^ 2) * L t * W t
      * W t * dn * j t * j t + (-1 : ℝ) * L1 t * dn * i t * i t * r t * r1 t + (-1 : ℝ) * L1 t * dr * i t * i t
      * n t * r1 t + (-1 : ℝ) * L1 t * dr1 * i t * i t * n t * r t + ((-1 : ℝ) * l ^ 2) * W t * W t * dL * j t *
      j t * n t + (-1 : ℝ) * dL1 * i t * i t * n t * r t * r1 t + (2 : ℝ) * PW t * c * dPW * i t * n t + ((2 :
      ℝ) * l ^ 2) * W1 t * dW1 * i t * n t + ((1 : ℝ) * l ^ 2) * L t * W t * W t * W t * W t * dj * j t * n t +
      ((-2 : ℝ) * l ^ 2) * L t * W t * dW * j t * j t * n t + ((-2 : ℝ) * l ^ 2) * L t * W t * W t * dj * j t *
      n t + (-2 : ℝ) * L1 t * di * i t * n t * r t * r1 t + ((2 : ℝ) * l ^ 2) * L t * W t * W t * W t * dW * j t
      * j t * n t) t := by
  have cc : ∀ k : ℝ, HasDerivAt (fun _ : ℝ => k) 0 t := fun k => hasDerivAt_const t k
  have hc := cc c
  unfold dP
  refine ((((((((((((((((cc (-1 / 2 : ℝ)).mul hL).mul hn).add ((((cc (1 : ℝ)).mul hPW).mul hW1).mul hz)).add ((((cc (1 : ℝ)).mul hPr).mul hr1).mul hz)).add (((((cc (1 / 2 : ℝ)).mul hi).mul hn).mul hr1).mul hr1)).add ((((cc (-1 : ℝ)).mul hL).mul hPL1).mul hz)).add ((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr).mul hr2)).add (((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn)).add (((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn)).add (((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn)).add (((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn)).add (((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr).mul hr1)).congr_deriv ?_
  ring

/-- δ(∫nH + ζH_x)/δΛ（n を止めたもの、定義） -/
noncomputable def gL (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (-1 / 2 : ℝ) * n + (-1 : ℝ) * PL1 * z + (1 / 2 : ℝ) * PL * PL * j * j * n + (1 / 2 : ℝ) * i * i * n * r1 *
    r1 + ((1 / 2 : ℝ) * l ^ 2) * j * j * n + (1 : ℝ) * i * i * n1 * r * r1 + ((1 / 2 : ℝ) * l ^ 2) * W * W * W *
    W * j * j * n + (-1 : ℝ) * PW * PW * c * i * i * n + ((-1 : ℝ) * l ^ 2) * W * W * j * j * n + ((-1 : ℝ) * l
    ^ 2) * W1 * W1 * i * i * n

theorem gL_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gL l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gL
  exact (((((((((((cc (-1 / 2 : ℝ)).mul hn).add (((cc (-1 : ℝ)).mul hPL1).mul hz)).add ((((((cc (1 / 2 : ℝ)).mul hPL).mul hPL).mul hj).mul hj).mul hn)).add ((((((cc (1 / 2 : ℝ)).mul hi).mul hi).mul hn).mul hr1).mul hr1)).add ((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hj).mul hj).mul hn)).add ((((((cc (1 : ℝ)).mul hi).mul hi).mul hn1).mul hr).mul hr1)).add ((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn)).add (((((((cc (-1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hi).mul hn)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hW).mul hW).mul hj).mul hj).mul hn)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hi).mul hn))

/-- δ(∫nH + ζH_x)/δr（n を止めたもの、定義） -/
noncomputable def gR (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (-1 : ℝ) * Pr * z1 + (-1 : ℝ) * Pr1 * z + (1 : ℝ) * i * n * r2 + (1 : ℝ) * i * n1 * r1 + (1 : ℝ) * i * n2 *
    r + (1 : ℝ) * PL * Pr * j * j * n + (-1 : ℝ) * L * PL * PL * j * j * j * n + ((-1 : ℝ) * l ^ 2) * L * j * j
    * j * n + (-1 : ℝ) * L1 * i * i * n * r1 + (-1 : ℝ) * L1 * i * i * n1 * r + ((-1 : ℝ) * l ^ 2) * L * W * W *
    W * W * j * j * j * n + ((2 : ℝ) * l ^ 2) * L * W * W * j * j * j * n

theorem gR_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gR l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gR
  exact ((((((((((((((cc (-1 : ℝ)).mul hPr).mul hz1).add (((cc (-1 : ℝ)).mul hPr1).mul hz)).add ((((cc (1 : ℝ)).mul hi).mul hn).mul hr2)).add ((((cc (1 : ℝ)).mul hi).mul hn1).mul hr1)).add ((((cc (1 : ℝ)).mul hi).mul hn2).mul hr)).add ((((((cc (1 : ℝ)).mul hPL).mul hPr).mul hj).mul hj).mul hn)).add ((((((((cc (-1 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hj).mul hn)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hj).mul hn)).add ((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr1)).add ((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn1).mul hr)).add ((((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hj).mul hn)).add ((((((((cc ((2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hj).mul hn))

/-- δ(∫nH + ζH_x)/δW（n を止めたもの、定義） -/
noncomputable def gW (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (-1 : ℝ) * PW * z1 + (-1 : ℝ) * PW1 * z + ((-2 : ℝ) * l ^ 2) * W1 * i * n1 + ((-2 : ℝ) * l ^ 2) * W2 * i * n
    + ((-2 : ℝ) * l ^ 2) * L * W * j * j * n + ((2 : ℝ) * l ^ 2) * L * W * W * W * j * j * n + ((2 : ℝ) * l ^ 2)
    * L1 * W1 * i * i * n

theorem gW_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gW l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gW
  exact (((((((((cc (-1 : ℝ)).mul hPW).mul hz1).add (((cc (-1 : ℝ)).mul hPW1).mul hz)).add ((((cc ((-2 : ℝ) * l ^ 2)).mul hW1).mul hi).mul hn1)).add ((((cc ((-2 : ℝ) * l ^ 2)).mul hW2).mul hi).mul hn)).add ((((((cc ((-2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hj).mul hj).mul hn)).add ((((((((cc ((2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn)).add ((((((cc ((2 : ℝ) * l ^ 2)).mul hL1).mul hW1).mul hi).mul hi).mul hn))

/-- δ(∫nH + ζH_x)/δP_Λ（n を止めたもの、定義） -/
noncomputable def gA (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (1 : ℝ) * L * z1 + (1 : ℝ) * L1 * z + (-1 : ℝ) * Pr * j * n + (1 : ℝ) * L * PL * j * j * n

theorem gA_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gA l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gA
  exact ((((((cc (1 : ℝ)).mul hL).mul hz1).add (((cc (1 : ℝ)).mul hL1).mul hz)).add ((((cc (-1 : ℝ)).mul hPr).mul hj).mul hn)).add ((((((cc (1 : ℝ)).mul hL).mul hPL).mul hj).mul hj).mul hn))

/-- δ(∫nH + ζH_x)/δP_r（n を止めたもの、定義） -/
noncomputable def gB (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (1 : ℝ) * r1 * z + (-1 : ℝ) * PL * j * n

theorem gB_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gB l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gB
  exact ((((cc (1 : ℝ)).mul hr1).mul hz).add ((((cc (-1 : ℝ)).mul hPL).mul hj).mul hn))

/-- δ(∫nH + ζH_x)/δP_W（n を止めたもの、定義） -/
noncomputable def gC (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ) : ℝ :=
    (1 : ℝ) * W1 * z + (2 : ℝ) * PW * c * i * n

theorem gC_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S) :
    ContinuousOn (fun p => gC l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold gC
  exact ((((cc (1 : ℝ)).mul hW1).mul hz).add (((((cc (2 : ℝ)).mul hPW).mul hc).mul hi).mul hn))

/-- 第一変分に出る全微分の中身 Φ（定義） -/
noncomputable def phiP (l i L r r1 W1 Pr PW n n1 z va vb vb1 vp vw : ℝ) : ℝ :=
    (1 : ℝ) * PW * vw * z + (1 : ℝ) * Pr * vb * z + (-1 : ℝ) * L * vp * z + (1 : ℝ) * i * n * r * vb1 + (-1 : ℝ)
    * i * n1 * r * vb + (-1 : ℝ) * i * i * n * r * r1 * va + ((2 : ℝ) * l ^ 2) * W1 * i * n * vw

/-- Φ′（定義） -/
noncomputable def phi1P (l i L L1 r r1 r2 W1 W2 Pr Pr1 PW PW1 n n1 n2 z z1 va va1 vb vb1 vb2 vp vp1 vw vw1 : ℝ) : ℝ :=
    (1 : ℝ) * PW * vw * z1 + (1 : ℝ) * PW * vw1 * z + (1 : ℝ) * PW1 * vw * z + (1 : ℝ) * Pr * vb * z1 + (1 : ℝ)
    * Pr * vb1 * z + (1 : ℝ) * Pr1 * vb * z + (-1 : ℝ) * L * vp * z1 + (-1 : ℝ) * L * vp1 * z + (-1 : ℝ) * L1 *
    vp * z + (1 : ℝ) * i * n * r * vb2 + (1 : ℝ) * i * n * r1 * vb1 + (-1 : ℝ) * i * n1 * r1 * vb + (-1 : ℝ) * i
    * n2 * r * vb + (-1 : ℝ) * i * i * n * r1 * r1 * va + (1 : ℝ) * L1 * i * i * n1 * r * vb + (-1 : ℝ) * L1 * i
    * i * n * r * vb1 + (-1 : ℝ) * i * i * n * r * r1 * va1 + (-1 : ℝ) * i * i * n * r * r2 * va + (-1 : ℝ) * i
    * i * n1 * r * r1 * va + ((2 : ℝ) * l ^ 2) * W1 * i * n * vw1 + ((2 : ℝ) * l ^ 2) * W1 * i * n1 * vw + ((2 :
    ℝ) * l ^ 2) * W2 * i * n * vw + ((-2 : ℝ) * l ^ 2) * L1 * W1 * i * i * n * vw + (2 : ℝ) * L1 * i * i * i * n
    * r * r1 * va

/-- 計算（中）：第一変分の全微分の中身 Φ の x 微分 -/
theorem phi_deriv (l c t : ℝ) {i L L1 r r1 r2 W1 W2 Pr Pr1 PW PW1 n n1 n2 z z1 va va1 vb vb1 vb2 vp vp1 vw vw1 : ℝ → ℝ}
    (hi : HasDerivAt i ((-(i t * i t * L1 t))) t)
    (hL : HasDerivAt L (L1 t) t)
    (hr : HasDerivAt r (r1 t) t)
    (hr1 : HasDerivAt r1 (r2 t) t)
    (hW1 : HasDerivAt W1 (W2 t) t)
    (hPr : HasDerivAt Pr (Pr1 t) t)
    (hPW : HasDerivAt PW (PW1 t) t)
    (hn : HasDerivAt n (n1 t) t)
    (hn1 : HasDerivAt n1 (n2 t) t)
    (hz : HasDerivAt z (z1 t) t)
    (hva : HasDerivAt va (va1 t) t)
    (hvb : HasDerivAt vb (vb1 t) t)
    (hvb1 : HasDerivAt vb1 (vb2 t) t)
    (hvp : HasDerivAt vp (vp1 t) t)
    (hvw : HasDerivAt vw (vw1 t) t) :
    HasDerivAt (fun p => phiP l (i p) (L p) (r p) (r1 p) (W1 p) (Pr p) (PW p) (n p) (n1 p) (z p) (va p) (vb p) (vb1 p) (vp p) (vw p))
      (phi1P l (i t) (L t) (L1 t) (r t) (r1 t) (r2 t) (W1 t) (W2 t) (Pr t) (Pr1 t) (PW t) (PW1 t) (n t) (n1 t) (n2 t) (z t) (z1 t) (va t) (va1 t) (vb t) (vb1 t) (vb2 t) (vp t) (vp1 t) (vw t) (vw1 t)) t := by
  have cc : ∀ k : ℝ, HasDerivAt (fun _ : ℝ => k) 0 t := fun k => hasDerivAt_const t k
  unfold phiP phi1P
  refine ((((((((((cc (1 : ℝ)).mul hPW).mul hvw).mul hz).add ((((cc (1 : ℝ)).mul hPr).mul hvb).mul hz)).add ((((cc (-1 : ℝ)).mul hL).mul hvp).mul hz)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr).mul hvb1)).add (((((cc (-1 : ℝ)).mul hi).mul hn1).mul hr).mul hvb)).add (((((((cc (-1 : ℝ)).mul hi).mul hi).mul hn).mul hr).mul hr1).mul hva)).add (((((cc ((2 : ℝ) * l ^ 2)).mul hW1).mul hi).mul hn).mul hvw)).congr_deriv ?_
  ring

/-- 補題（中）：Φ′ の式は連続 -/
theorem phi1_cont (l c : ℝ) {S : Set ℝ} {i L L1 r r1 r2 W1 W2 Pr Pr1 PW PW1 n n1 n2 z z1 va va1 vb vb1 vb2 vp vp1 vw vw1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S)
    (hva : ContinuousOn va S)
    (hva1 : ContinuousOn va1 S)
    (hvb : ContinuousOn vb S)
    (hvb1 : ContinuousOn vb1 S)
    (hvb2 : ContinuousOn vb2 S)
    (hvp : ContinuousOn vp S)
    (hvp1 : ContinuousOn vp1 S)
    (hvw : ContinuousOn vw S)
    (hvw1 : ContinuousOn vw1 S) :
    ContinuousOn (fun p => phi1P l (i p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W1 p) (W2 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (z p) (z1 p) (va p) (va1 p) (vb p) (vb1 p) (vb2 p) (vp p) (vp1 p) (vw p) (vw1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  unfold phi1P
  exact (((((((((((((((((((((((((((cc (1 : ℝ)).mul hPW).mul hvw).mul hz1).add ((((cc (1 : ℝ)).mul hPW).mul hvw1).mul hz)).add ((((cc (1 : ℝ)).mul hPW1).mul hvw).mul hz)).add ((((cc (1 : ℝ)).mul hPr).mul hvb).mul hz1)).add ((((cc (1 : ℝ)).mul hPr).mul hvb1).mul hz)).add ((((cc (1 : ℝ)).mul hPr1).mul hvb).mul hz)).add ((((cc (-1 : ℝ)).mul hL).mul hvp).mul hz1)).add ((((cc (-1 : ℝ)).mul hL).mul hvp1).mul hz)).add ((((cc (-1 : ℝ)).mul hL1).mul hvp).mul hz)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr).mul hvb2)).add (((((cc (1 : ℝ)).mul hi).mul hn).mul hr1).mul hvb1)).add (((((cc (-1 : ℝ)).mul hi).mul hn1).mul hr1).mul hvb)).add (((((cc (-1 : ℝ)).mul hi).mul hn2).mul hr).mul hvb)).add (((((((cc (-1 : ℝ)).mul hi).mul hi).mul hn).mul hr1).mul hr1).mul hva)).add (((((((cc (1 : ℝ)).mul hL1).mul hi).mul hi).mul hn1).mul hr).mul hvb)).add (((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr).mul hvb1)).add (((((((cc (-1 : ℝ)).mul hi).mul hi).mul hn).mul hr).mul hr1).mul hva1)).add (((((((cc (-1 : ℝ)).mul hi).mul hi).mul hn).mul hr).mul hr2).mul hva)).add (((((((cc (-1 : ℝ)).mul hi).mul hi).mul hn1).mul hr).mul hr1).mul hva)).add (((((cc ((2 : ℝ) * l ^ 2)).mul hW1).mul hi).mul hn).mul hvw1)).add (((((cc ((2 : ℝ) * l ^ 2)).mul hW1).mul hi).mul hn1).mul hvw)).add (((((cc ((2 : ℝ) * l ^ 2)).mul hW2).mul hi).mul hn).mul hvw)).add (((((((cc ((-2 : ℝ) * l ^ 2)).mul hL1).mul hW1).mul hi).mul hi).mul hn).mul hvw)).add (((((((((cc (2 : ℝ)).mul hL1).mul hi).mul hi).mul hi).mul hn).mul hr).mul hr1).mul hva))

/-- 計算（重）：場を (Λ, r, …) + e(δΛ, δr, …) と動かしたときの密度の e 微分 = Σ(勾配)·δ + δn·H + Φ′ -/
theorem dP_line (l c nu L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 va va1 vb vb1 vb2 vp vp1 vw vw1 vq vs : ℝ) (hL0 : L ≠ 0) (hr0 : r ≠ 0) :
    HasDerivAt (fun e : ℝ => dP l c (L + e * va)⁻¹ (r + e * vb)⁻¹ (L + e * va) (L1 + e * va1) (r + e * vb) (r1 + e * vb1) (r2 + e * vb2) (W + e * vw) (W1 + e * vw1) (PL + e * vp) (PL1 + e * vp1) (Pr + e * vq) (PW + e * vs) (n + e * nu) z)
      ((gL l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * va + gR l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * vb + gW l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * vw + gA l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * vp + gB l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * vq + gC l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1 * vs)
        + nu * dP l c L⁻¹ r⁻¹ L L1 r r1 r2 W W1 PL PL1 Pr PW 1 0
        + phi1P l L⁻¹ L L1 r r1 r2 W1 W2 Pr Pr1 PW PW1 n n1 n2 z z1 va va1 vb vb1 vb2 vp vp1 vw vw1) 0 := by
  have ln : ∀ u v : ℝ, HasDerivAt (fun e : ℝ => u + e * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u
  have li : ∀ u v : ℝ, u ≠ 0 → HasDerivAt (fun e : ℝ => (u + e * v)⁻¹) (-(u⁻¹ * u⁻¹ * v)) 0 := fun u v h => by
    refine ((ln u v).inv (by simpa using h)).congr_deriv ?_
    rw [zero_mul, add_zero]
    ring
  refine (dP_deriv l c 0 (li L va hL0) (li r vb hr0) (ln L va) (ln L1 va1) (ln r vb) (ln r1 vb1) (ln r2 vb2) (ln W vw) (ln W1 vw1) (ln PL vp) (ln PL1 vp1) (ln Pr vq) (ln PW vs) (ln n nu) (hasDerivAt_const (0 : ℝ) z)).congr_deriv ?_
  simp only [zero_mul, add_zero]
  generalize L⁻¹ = i
  generalize r⁻¹ = j
  unfold gL gR gW gA gB gC dP phi1P
  ring

/-- 括弧の全微分の中身 B（定義） -/
noncomputable def flP (l c i j L r r1 W W1 PL Pr PW n n1 m m1 z y : ℝ) : ℝ :=
    (1 / 2 : ℝ) * L * m * z + (-1 / 2 : ℝ) * L * n * y + (1 : ℝ) * PL * i * m1 * n + (1 / 2 : ℝ) * i * n * r1 *
    r1 * y + (-1 : ℝ) * PL * i * m * n1 + (-1 / 2 : ℝ) * i * m * r1 * r1 * z + (1 : ℝ) * PL * Pr * j * m * z +
    (1 : ℝ) * PW * PW * c * i * n * y + ((1 : ℝ) * l ^ 2) * W1 * W1 * i * m * z + (1 : ℝ) * i * n1 * r * r1 * y
    + (1 / 2 : ℝ) * L * PL * PL * j * j * n * y + ((1 / 2 : ℝ) * l ^ 2) * L * j * j * n * y + (-1 : ℝ) * PL * Pr
    * j * n * y + (-1 : ℝ) * PW * PW * c * i * m * z + (-1 : ℝ) * i * m1 * r * r1 * z + ((-1 : ℝ) * l ^ 2) * W1
    * W1 * i * n * y + (-1 / 2 : ℝ) * L * PL * PL * j * j * m * z + ((-1 / 2 : ℝ) * l ^ 2) * L * j * j * m * z +
    ((1 : ℝ) * l ^ 2) * L * W * W * j * j * m * z + ((1 / 2 : ℝ) * l ^ 2) * L * W * W * W * W * j * j * n * y +
    ((-1 : ℝ) * l ^ 2) * L * W * W * j * j * n * y + ((-1 / 2 : ℝ) * l ^ 2) * L * W * W * W * W * j * j * m * z

/-- B′（定義） -/
noncomputable def fl1P (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 m m1 m2 z z1 y y1 : ℝ) : ℝ :=
    (1 / 2 : ℝ) * L * m * z1 + (1 / 2 : ℝ) * L * m1 * z + (1 / 2 : ℝ) * L1 * m * z + (-1 / 2 : ℝ) * L * n * y1 +
    (-1 / 2 : ℝ) * L * n1 * y + (-1 / 2 : ℝ) * L1 * n * y + (1 : ℝ) * PL * i * m2 * n + (1 : ℝ) * PL1 * i * m1 *
    n + (1 / 2 : ℝ) * i * n * r1 * r1 * y1 + (-1 : ℝ) * PL * i * m * n2 + (-1 : ℝ) * PL1 * i * m * n1 + (-3 / 2
    : ℝ) * i * m1 * r1 * r1 * z + (-1 / 2 : ℝ) * i * m * r1 * r1 * z1 + (3 / 2 : ℝ) * i * n1 * r1 * r1 * y + (1
    : ℝ) * L1 * PL * i * i * m * n1 + (1 : ℝ) * PL * Pr * j * m * z1 + (1 : ℝ) * PL * Pr * j * m1 * z + (1 : ℝ)
    * PL * Pr1 * j * m * z + (1 : ℝ) * PL1 * Pr * j * m * z + (1 : ℝ) * PW * PW * c * i * n * y1 + (1 : ℝ) * PW
    * PW * c * i * n1 * y + ((1 : ℝ) * l ^ 2) * W1 * W1 * i * m * z1 + ((1 : ℝ) * l ^ 2) * W1 * W1 * i * m1 * z
    + (1 : ℝ) * i * n * r1 * r2 * y + (1 : ℝ) * i * n1 * r * r1 * y1 + (1 : ℝ) * i * n1 * r * r2 * y + (1 : ℝ) *
    i * n2 * r * r1 * y + (1 / 2 : ℝ) * L * PL * PL * j * j * n * y1 + ((1 / 2 : ℝ) * l ^ 2) * L * j * j * n *
    y1 + (1 / 2 : ℝ) * L * PL * PL * j * j * n1 * y + ((1 / 2 : ℝ) * l ^ 2) * L * j * j * n1 * y + (1 / 2 : ℝ) *
    L1 * i * i * m * r1 * r1 * z + (1 / 2 : ℝ) * L1 * PL * PL * j * j * n * y + ((1 / 2 : ℝ) * l ^ 2) * L1 * j *
    j * n * y + (-1 : ℝ) * L1 * PL * i * i * m1 * n + (-1 : ℝ) * PL * Pr * j * n * y1 + (-1 : ℝ) * PL * Pr * j *
    n1 * y + (-1 : ℝ) * PL * Pr1 * j * n * y + (-1 : ℝ) * PL1 * Pr * j * n * y + (-1 : ℝ) * PW * PW * c * i * m
    * z1 + (-1 : ℝ) * PW * PW * c * i * m1 * z + (-1 : ℝ) * i * m * r1 * r2 * z + (-1 : ℝ) * i * m1 * r * r1 *
    z1 + (-1 : ℝ) * i * m1 * r * r2 * z + (-1 : ℝ) * i * m2 * r * r1 * z + ((-1 : ℝ) * l ^ 2) * W1 * W1 * i * n
    * y1 + ((-1 : ℝ) * l ^ 2) * W1 * W1 * i * n1 * y + (-1 / 2 : ℝ) * L * PL * PL * j * j * m * z1 + ((-1 / 2 :
    ℝ) * l ^ 2) * L * j * j * m * z1 + (-1 / 2 : ℝ) * L * PL * PL * j * j * m1 * z + ((-1 / 2 : ℝ) * l ^ 2) * L
    * j * j * m1 * z + (-1 / 2 : ℝ) * L1 * PL * PL * j * j * m * z + ((-1 / 2 : ℝ) * l ^ 2) * L1 * j * j * m * z
    + (-1 / 2 : ℝ) * L1 * i * i * n * r1 * r1 * y + (1 : ℝ) * L * PL * PL1 * j * j * n * y + (1 : ℝ) * L * PL *
    PL * j * j * j * m * r1 * z + ((1 : ℝ) * l ^ 2) * L * j * j * j * m * r1 * z + ((1 : ℝ) * l ^ 2) * L * W * W
    * j * j * m * z1 + ((1 : ℝ) * l ^ 2) * L * W * W * j * j * m1 * z + (1 : ℝ) * L1 * PW * PW * c * i * i * m *
    z + ((1 : ℝ) * l ^ 2) * L1 * W * W * j * j * m * z + (1 : ℝ) * L1 * i * i * m1 * r * r1 * z + ((1 : ℝ) * l ^
    2) * L1 * W1 * W1 * i * i * n * y + (1 : ℝ) * PL * Pr * j * j * n * r1 * y + ((1 / 2 : ℝ) * l ^ 2) * L * W *
    W * W * W * j * j * n * y1 + ((1 / 2 : ℝ) * l ^ 2) * L * W * W * W * W * j * j * n1 * y + ((1 / 2 : ℝ) * l ^
    2) * L1 * W * W * W * W * j * j * n * y + (-1 : ℝ) * L * PL * PL1 * j * j * m * z + (-1 : ℝ) * L * PL * PL *
    j * j * j * n * r1 * y + ((-1 : ℝ) * l ^ 2) * L * j * j * j * n * r1 * y + ((-1 : ℝ) * l ^ 2) * L * W * W *
    j * j * n * y1 + ((-1 : ℝ) * l ^ 2) * L * W * W * j * j * n1 * y + (-1 : ℝ) * L1 * PW * PW * c * i * i * n *
    y + ((-1 : ℝ) * l ^ 2) * L1 * W1 * W1 * i * i * m * z + ((-1 : ℝ) * l ^ 2) * L1 * W * W * j * j * n * y +
    (-1 : ℝ) * L1 * i * i * n1 * r * r1 * y + (-1 : ℝ) * PL * Pr * j * j * m * r1 * z + (-2 : ℝ) * PW * PW1 * c
    * i * m * z + ((-2 : ℝ) * l ^ 2) * W1 * W2 * i * n * y + (2 : ℝ) * PW * PW1 * c * i * n * y + ((2 : ℝ) * l ^
    2) * W1 * W2 * i * m * z + ((-1 / 2 : ℝ) * l ^ 2) * L * W * W * W * W * j * j * m * z1 + ((-1 / 2 : ℝ) * l ^
    2) * L * W * W * W * W * j * j * m1 * z + ((-1 / 2 : ℝ) * l ^ 2) * L1 * W * W * W * W * j * j * m * z + ((1
    : ℝ) * l ^ 2) * L * W * W * W * W * j * j * j * m * r1 * z + ((-1 : ℝ) * l ^ 2) * L * W * W * W * W * j * j
    * j * n * r1 * y + ((-2 : ℝ) * l ^ 2) * L * W * W1 * j * j * n * y + ((-2 : ℝ) * l ^ 2) * L * W * W * W * W1
    * j * j * m * z + ((-2 : ℝ) * l ^ 2) * L * W * W * j * j * j * m * r1 * z + ((2 : ℝ) * l ^ 2) * L * W * W1 *
    j * j * m * z + ((2 : ℝ) * l ^ 2) * L * W * W * W * W1 * j * j * n * y + ((2 : ℝ) * l ^ 2) * L * W * W * j *
    j * j * n * r1 * y

/-- 計算（重）：二つの拘束の Poisson 括弧の密度 = (ζm′ − ξn′)H + (ζξ′ − ξζ′ + (nm′ − mn′)/Λ²)H_x + (全微分) -/
theorem bracket_alg (l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 m m1 m2 z z1 y y1 : ℝ)
    (hi : L * i = 1) (hj : r * j = 1) (hc : 4 * l ^ 2 * c = 1) :
    ((gL l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gA l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1) - (gA l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gL l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1)) + ((gR l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gB l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1) - (gB l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gR l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1)) + ((gW l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gC l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1) - (gC l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 z z1) * (gW l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 m m1 m2 y y1))
      = (z * m1 - y * n1) * dP l c i j L L1 r r1 r2 W W1 PL PL1 Pr PW 1 0
        + (z * y1 - y * z1 + (n * m1 - m * n1) * (i * i)) * dP l c i j L L1 r r1 r2 W W1 PL PL1 Pr PW 0 1
        + fl1P l c i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 m m1 m2 z z1 y y1 := by
  unfold gL gR gW gA gB gC dP fl1P
  linear_combination ((1 : ℝ) * PL1 * i * m1 * n + (1 / 2 : ℝ) * i * n * r1 * r1 * y1 + (-1 : ℝ) * PL1 * i * m * n1 + (-1 / 2 : ℝ) * i * m * r1 * r1 * z1 + (1 : ℝ) * PW * PW * c * i * m * z1 + ((1 : ℝ) * l ^ 2) * W1 * W1 * i * m * z1 + (1 : ℝ) * i * n1 * r * r1 * y1 + (-1 : ℝ) * PW * PW * c * i * n * y1 + (-1 : ℝ) * i * m1 * r * r1 * z1 + ((-1 : ℝ) * l ^ 2) * W1 * W1 * i * n * y1 + (1 : ℝ) * PL * i * j * j * m * n1 * r * r1 + (-1 : ℝ) * PL * i * j * j * m1 * n * r * r1) * hi
    + ((1 : ℝ) * PL * i * m2 * n + (-1 : ℝ) * PL * i * m * n2 + (1 : ℝ) * L1 * PL * i * i * m * n1 + (1 : ℝ) * Pr * i * i * m1 * n * r1 + (-1 : ℝ) * L1 * PL * i * i * m1 * n + (-1 : ℝ) * Pr * i * i * m * n1 * r1 + (1 : ℝ) * PL * i * j * m * n1 * r1 + (-1 : ℝ) * PL * i * j * m1 * n * r1) * hj
    + ((1 : ℝ) * PW * W1 * i * i * m1 * n + (-1 : ℝ) * PW * W1 * i * i * m * n1) * hc

/-- 計算（中）：括弧の全微分の中身 B の x 微分。B は n, m, ζ, ξ のどれかに比例する -/
theorem flux_deriv (l c t : ℝ) {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 m m1 m2 z z1 y y1 : ℝ → ℝ}
    (hi : HasDerivAt i ((-(i t * i t * L1 t))) t)
    (hj : HasDerivAt j ((-(j t * j t * r1 t))) t)
    (hL : HasDerivAt L (L1 t) t)
    (hr : HasDerivAt r (r1 t) t)
    (hr1 : HasDerivAt r1 (r2 t) t)
    (hW : HasDerivAt W (W1 t) t)
    (hW1 : HasDerivAt W1 (W2 t) t)
    (hPL : HasDerivAt PL (PL1 t) t)
    (hPr : HasDerivAt Pr (Pr1 t) t)
    (hPW : HasDerivAt PW (PW1 t) t)
    (hn : HasDerivAt n (n1 t) t)
    (hn1 : HasDerivAt n1 (n2 t) t)
    (hm : HasDerivAt m (m1 t) t)
    (hm1 : HasDerivAt m1 (m2 t) t)
    (hz : HasDerivAt z (z1 t) t)
    (hy : HasDerivAt y (y1 t) t) :
    HasDerivAt (fun p => flP l c (i p) (j p) (L p) (r p) (r1 p) (W p) (W1 p) (PL p) (Pr p) (PW p) (n p) (n1 p) (m p) (m1 p) (z p) (y p))
      (fl1P l c (i t) (j t) (L t) (L1 t) (r t) (r1 t) (r2 t) (W t) (W1 t) (W2 t) (PL t) (PL1 t) (Pr t) (Pr1 t) (PW t) (PW1 t) (n t) (n1 t) (n2 t) (m t) (m1 t) (m2 t) (z t) (z1 t) (y t) (y1 t)) t := by
  have cc : ∀ k : ℝ, HasDerivAt (fun _ : ℝ => k) 0 t := fun k => hasDerivAt_const t k
  have hc := cc c
  unfold flP fl1P
  refine (((((((((((((((((((((((((cc (1 / 2 : ℝ)).mul hL).mul hm).mul hz).add ((((cc (-1 / 2 : ℝ)).mul hL).mul hn).mul hy)).add (((((cc (1 : ℝ)).mul hPL).mul hi).mul hm1).mul hn)).add ((((((cc (1 / 2 : ℝ)).mul hi).mul hn).mul hr1).mul hr1).mul hy)).add (((((cc (-1 : ℝ)).mul hPL).mul hi).mul hm).mul hn1)).add ((((((cc (-1 / 2 : ℝ)).mul hi).mul hm).mul hr1).mul hr1).mul hz)).add ((((((cc (1 : ℝ)).mul hPL).mul hPr).mul hj).mul hm).mul hz)).add (((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn).mul hy)).add ((((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hm).mul hz)).add ((((((cc (1 : ℝ)).mul hi).mul hn1).mul hr).mul hr1).mul hy)).add ((((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn).mul hy)).add ((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn).mul hy)).add ((((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn).mul hy)).add (((((((cc (-1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hm).mul hz)).add ((((((cc (-1 : ℝ)).mul hi).mul hm1).mul hr).mul hr1).mul hz)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn).mul hy)).add ((((((((cc (-1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hm).mul hz)).add ((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hm).mul hz)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz)).add ((((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy)).add ((((((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz)).congr_deriv ?_
  ring

/-- 補題（中）：B′ の式は連続 -/
theorem flux1_cont (l c : ℝ) {S : Set ℝ} {i j L L1 r r1 r2 W W1 W2 PL PL1 Pr Pr1 PW PW1 n n1 n2 m m1 m2 z z1 y y1 : ℝ → ℝ}
    (hi : ContinuousOn i S)
    (hj : ContinuousOn j S)
    (hL : ContinuousOn L S)
    (hL1 : ContinuousOn L1 S)
    (hr : ContinuousOn r S)
    (hr1 : ContinuousOn r1 S)
    (hr2 : ContinuousOn r2 S)
    (hW : ContinuousOn W S)
    (hW1 : ContinuousOn W1 S)
    (hW2 : ContinuousOn W2 S)
    (hPL : ContinuousOn PL S)
    (hPL1 : ContinuousOn PL1 S)
    (hPr : ContinuousOn Pr S)
    (hPr1 : ContinuousOn Pr1 S)
    (hPW : ContinuousOn PW S)
    (hPW1 : ContinuousOn PW1 S)
    (hn : ContinuousOn n S)
    (hn1 : ContinuousOn n1 S)
    (hn2 : ContinuousOn n2 S)
    (hm : ContinuousOn m S)
    (hm1 : ContinuousOn m1 S)
    (hm2 : ContinuousOn m2 S)
    (hz : ContinuousOn z S)
    (hz1 : ContinuousOn z1 S)
    (hy : ContinuousOn y S)
    (hy1 : ContinuousOn y1 S) :
    ContinuousOn (fun p => fl1P l c (i p) (j p) (L p) (L1 p) (r p) (r1 p) (r2 p) (W p) (W1 p) (W2 p) (PL p) (PL1 p) (Pr p) (Pr1 p) (PW p) (PW1 p) (n p) (n1 p) (n2 p) (m p) (m1 p) (m2 p) (z p) (z1 p) (y p) (y1 p)) S := by
  have cc : ∀ k : ℝ, ContinuousOn (fun _ : ℝ => k) S := fun k => continuousOn_const
  have hc := cc c
  unfold fl1P
  exact (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((cc (1 / 2 : ℝ)).mul hL).mul hm).mul hz1).add ((((cc (1 / 2 : ℝ)).mul hL).mul hm1).mul hz)).add ((((cc (1 / 2 : ℝ)).mul hL1).mul hm).mul hz)).add ((((cc (-1 / 2 : ℝ)).mul hL).mul hn).mul hy1)).add ((((cc (-1 / 2 : ℝ)).mul hL).mul hn1).mul hy)).add ((((cc (-1 / 2 : ℝ)).mul hL1).mul hn).mul hy)).add (((((cc (1 : ℝ)).mul hPL).mul hi).mul hm2).mul hn)).add (((((cc (1 : ℝ)).mul hPL1).mul hi).mul hm1).mul hn)).add ((((((cc (1 / 2 : ℝ)).mul hi).mul hn).mul hr1).mul hr1).mul hy1)).add (((((cc (-1 : ℝ)).mul hPL).mul hi).mul hm).mul hn2)).add (((((cc (-1 : ℝ)).mul hPL1).mul hi).mul hm).mul hn1)).add ((((((cc (-3 / 2 : ℝ)).mul hi).mul hm1).mul hr1).mul hr1).mul hz)).add ((((((cc (-1 / 2 : ℝ)).mul hi).mul hm).mul hr1).mul hr1).mul hz1)).add ((((((cc (3 / 2 : ℝ)).mul hi).mul hn1).mul hr1).mul hr1).mul hy)).add (((((((cc (1 : ℝ)).mul hL1).mul hPL).mul hi).mul hi).mul hm).mul hn1)).add ((((((cc (1 : ℝ)).mul hPL).mul hPr).mul hj).mul hm).mul hz1)).add ((((((cc (1 : ℝ)).mul hPL).mul hPr).mul hj).mul hm1).mul hz)).add ((((((cc (1 : ℝ)).mul hPL).mul hPr1).mul hj).mul hm).mul hz)).add ((((((cc (1 : ℝ)).mul hPL1).mul hPr).mul hj).mul hm).mul hz)).add (((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn).mul hy1)).add (((((((cc (1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hn1).mul hy)).add ((((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hm).mul hz1)).add ((((((cc ((1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hm1).mul hz)).add ((((((cc (1 : ℝ)).mul hi).mul hn).mul hr1).mul hr2).mul hy)).add ((((((cc (1 : ℝ)).mul hi).mul hn1).mul hr).mul hr1).mul hy1)).add ((((((cc (1 : ℝ)).mul hi).mul hn1).mul hr).mul hr2).mul hy)).add ((((((cc (1 : ℝ)).mul hi).mul hn2).mul hr).mul hr1).mul hy)).add ((((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn).mul hy1)).add ((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn).mul hy1)).add ((((((((cc (1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hn1).mul hy)).add ((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hn1).mul hy)).add ((((((((cc (1 / 2 : ℝ)).mul hL1).mul hi).mul hi).mul hm).mul hr1).mul hr1).mul hz)).add ((((((((cc (1 / 2 : ℝ)).mul hL1).mul hPL).mul hPL).mul hj).mul hj).mul hn).mul hy)).add ((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL1).mul hj).mul hj).mul hn).mul hy)).add (((((((cc (-1 : ℝ)).mul hL1).mul hPL).mul hi).mul hi).mul hm1).mul hn)).add ((((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn).mul hy1)).add ((((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hn1).mul hy)).add ((((((cc (-1 : ℝ)).mul hPL).mul hPr1).mul hj).mul hn).mul hy)).add ((((((cc (-1 : ℝ)).mul hPL1).mul hPr).mul hj).mul hn).mul hy)).add (((((((cc (-1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hm).mul hz1)).add (((((((cc (-1 : ℝ)).mul hPW).mul hPW).mul hc).mul hi).mul hm1).mul hz)).add ((((((cc (-1 : ℝ)).mul hi).mul hm).mul hr1).mul hr2).mul hz)).add ((((((cc (-1 : ℝ)).mul hi).mul hm1).mul hr).mul hr1).mul hz1)).add ((((((cc (-1 : ℝ)).mul hi).mul hm1).mul hr).mul hr2).mul hz)).add ((((((cc (-1 : ℝ)).mul hi).mul hm2).mul hr).mul hr1).mul hz)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn).mul hy1)).add ((((((cc ((-1 : ℝ) * l ^ 2)).mul hW1).mul hW1).mul hi).mul hn1).mul hy)).add ((((((((cc (-1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hm).mul hz1)).add ((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hm).mul hz1)).add ((((((((cc (-1 / 2 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hm1).mul hz)).add ((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hm1).mul hz)).add ((((((((cc (-1 / 2 : ℝ)).mul hL1).mul hPL).mul hPL).mul hj).mul hj).mul hm).mul hz)).add ((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL1).mul hj).mul hj).mul hm).mul hz)).add ((((((((cc (-1 / 2 : ℝ)).mul hL1).mul hi).mul hi).mul hn).mul hr1).mul hr1).mul hy)).add ((((((((cc (1 : ℝ)).mul hL).mul hPL).mul hPL1).mul hj).mul hj).mul hn).mul hy)).add ((((((((((cc (1 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hj).mul hm).mul hr1).mul hz)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hj).mul hm).mul hr1).mul hz)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz1)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hm1).mul hz)).add (((((((((cc (1 : ℝ)).mul hL1).mul hPW).mul hPW).mul hc).mul hi).mul hi).mul hm).mul hz)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL1).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz)).add ((((((((cc (1 : ℝ)).mul hL1).mul hi).mul hi).mul hm1).mul hr).mul hr1).mul hz)).add ((((((((cc ((1 : ℝ) * l ^ 2)).mul hL1).mul hW1).mul hW1).mul hi).mul hi).mul hn).mul hy)).add ((((((((cc (1 : ℝ)).mul hPL).mul hPr).mul hj).mul hj).mul hn).mul hr1).mul hy)).add ((((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy1)).add ((((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn1).mul hy)).add ((((((((((cc ((1 / 2 : ℝ) * l ^ 2)).mul hL1).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy)).add ((((((((cc (-1 : ℝ)).mul hL).mul hPL).mul hPL1).mul hj).mul hj).mul hm).mul hz)).add ((((((((((cc (-1 : ℝ)).mul hL).mul hPL).mul hPL).mul hj).mul hj).mul hj).mul hn).mul hr1).mul hy)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hj).mul hj).mul hj).mul hn).mul hr1).mul hy)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy1)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hn1).mul hy)).add (((((((((cc (-1 : ℝ)).mul hL1).mul hPW).mul hPW).mul hc).mul hi).mul hi).mul hn).mul hy)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL1).mul hW1).mul hW1).mul hi).mul hi).mul hm).mul hz)).add ((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL1).mul hW).mul hW).mul hj).mul hj).mul hn).mul hy)).add ((((((((cc (-1 : ℝ)).mul hL1).mul hi).mul hi).mul hn1).mul hr).mul hr1).mul hy)).add ((((((((cc (-1 : ℝ)).mul hPL).mul hPr).mul hj).mul hj).mul hm).mul hr1).mul hz)).add (((((((cc (-2 : ℝ)).mul hPW).mul hPW1).mul hc).mul hi).mul hm).mul hz)).add ((((((cc ((-2 : ℝ) * l ^ 2)).mul hW1).mul hW2).mul hi).mul hn).mul hy)).add (((((((cc (2 : ℝ)).mul hPW).mul hPW1).mul hc).mul hi).mul hn).mul hy)).add ((((((cc ((2 : ℝ) * l ^ 2)).mul hW1).mul hW2).mul hi).mul hm).mul hz)).add ((((((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz1)).add ((((((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hm1).mul hz)).add ((((((((((cc ((-1 / 2 : ℝ) * l ^ 2)).mul hL1).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hm).mul hz)).add ((((((((((((cc ((1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hj).mul hm).mul hr1).mul hz)).add ((((((((((((cc ((-1 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW).mul hj).mul hj).mul hj).mul hn).mul hr1).mul hy)).add ((((((((cc ((-2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW1).mul hj).mul hj).mul hn).mul hy)).add ((((((((((cc ((-2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW1).mul hj).mul hj).mul hm).mul hz)).add ((((((((((cc ((-2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hj).mul hm).mul hr1).mul hz)).add ((((((((cc ((2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW1).mul hj).mul hj).mul hm).mul hz)).add ((((((((((cc ((2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hW).mul hW1).mul hj).mul hj).mul hn).mul hy)).add ((((((((((cc ((2 : ℝ) * l ^ 2)).mul hL).mul hW).mul hW).mul hj).mul hj).mul hj).mul hn).mul hr1).mul hy))

end CFT.Canon
