/-
  XV.13 の部品：切り口を傾けても、質量の式は F について線形（古典）。

  r を座標にとり（r′ = 1）、切り口の傾きを β で表す：P_Λ = r√F·sinh β、Λ = 1/(√F·cosh β)。q = P_Λ/r と書く。
  a± = P/2ℓ ± ℓW′、A = P²/4ℓ² + ℓ²W′²、
      A_β = ½cosh β·(e^β a₊² + e^{−β} a₋²)
  1. `slice_F`：F = 1/Λ² − q²
  2. `slice_linear`：拘束の右辺 A/Λ² + V + (q/Λ)PW′ は、ちょうど F·A_β + V（平方根は残らない）
  3. `boost_form`：A_β = cosh²β·(A + tanh β·PW′)、β = 0 で A
  4. `boost_nonneg`：A_β ≥ 0
  5. `boost_key`：(∂A_β/∂P)(∂A_β/∂W′) = cosh²β·∂A_β/∂β。切り口を進める順番によらないこと（平坦性）の計算の鍵になる恒等式

  断り：拘束の式（M′ = A/Λ² + V + (q/Λ)PW′）は入力で、ここでは導いていない。平坦性そのもの（汎関数の Poisson 括弧の式）は定理にしていない。
  F > 0 で r′ ≠ 0 の切り口だけ。古典の式で、量子の演算子は含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CFT.BoostSlices

open Real

/-- 傾けた切り口のエネルギー密度（定義）。u = P/2ℓ、v = ℓW′ -/
noncomputable def Ab (b u v : ℝ) : ℝ := cosh b * (exp b * (u + v) ^ 2 + exp (-b) * (u - v) ^ 2) / 2

theorem slice_F {F b : ℝ} (hF : 0 < F) :
    1 / (1 / (√F * cosh b)) ^ 2 - (√F * sinh b) ^ 2 = F := by
  have h := cosh_sq b
  have hs := sq_sqrt hF.le
  have hc := (cosh_pos b).ne'
  have hr := (sqrt_pos.mpr hF).ne'
  have e : 1 / (1 / (√F * cosh b)) ^ 2 = √F ^ 2 * cosh b ^ 2 := by field_simp; ring
  rw [e, mul_pow, hs, h]
  ring

/-- A_β = cosh²β·(A + tanh β·PW′)。A = u² + v²、PW′ = 2uv -/
theorem boost_form (b u v : ℝ) : Ab b u v = cosh b ^ 2 * (u ^ 2 + v ^ 2 + tanh b * (2 * u * v)) ∧ Ab 0 u v = u ^ 2 + v ^ 2 := by
  have hc := (cosh_pos b).ne'
  constructor
  · unfold Ab
    rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh, ← cosh_sub_sinh]
    field_simp
    ring
  · unfold Ab
    simp
    ring

/-- 拘束の右辺は F について線形 -/
theorem slice_linear {F : ℝ} (hF : 0 < F) (b u v V : ℝ) :
    (u ^ 2 + v ^ 2) / (1 / (√F * cosh b)) ^ 2 + V + √F * sinh b / (1 / (√F * cosh b)) * (2 * u * v) = F * Ab b u v + V := by
  have hs := sq_sqrt hF.le
  have hc := (cosh_pos b).ne'
  have hr := (sqrt_pos.mpr hF).ne'
  rw [(boost_form b u v).1, tanh_eq_sinh_div_cosh]
  have e : (u ^ 2 + v ^ 2) / (1 / (√F * cosh b)) ^ 2 + V + √F * sinh b / (1 / (√F * cosh b)) * (2 * u * v)
      = √F ^ 2 * (cosh b ^ 2 * (u ^ 2 + v ^ 2) + sinh b * cosh b * (2 * u * v)) + V := by
    field_simp
    ring
  rw [e, hs]
  field_simp
  ring

theorem boost_nonneg (b u v : ℝ) : 0 ≤ Ab b u v := by
  unfold Ab
  have := (cosh_pos b).le
  positivity

/-- 平坦性の計算の鍵：(∂A_β/∂u)(∂A_β/∂v) = 2·cosh²β·∂A_β/∂β（u = P/2ℓ、v = ℓW′ なので、P と W′ では 2 が消える） -/
theorem boost_key (b u v : ℝ) : ∃ du dv db : ℝ,
    HasDerivAt (fun u => Ab b u v) du u ∧ HasDerivAt (fun v => Ab b u v) dv v ∧ HasDerivAt (fun b => Ab b u v) db b ∧
      du * dv = 2 * cosh b ^ 2 * db * 1 := by
  have i := hasDerivAt_id u
  have j := hasDerivAt_id v
  have hu := ((((i.add_const v).pow 2).const_mul (exp b)).add (((i.sub_const v).pow 2).const_mul (exp (-b)))).const_mul (cosh b)
  have hv := ((((j.const_add u).pow 2).const_mul (exp b)).add (((j.const_sub u).pow 2).const_mul (exp (-b)))).const_mul (cosh b)
  have hb := (hasDerivAt_cosh b).mul (((hasDerivAt_exp b).mul_const ((u + v) ^ 2)).add (((hasDerivAt_neg b).exp).mul_const ((u - v) ^ 2)))
  refine ⟨_, _, _, hu.div_const 2, hv.div_const 2, hb.div_const 2, ?_⟩
  have h := cosh_sq b
  simp only [id, Pi.add_apply]
  rw [← cosh_add_sinh, ← cosh_sub_sinh]
  have h3 : cosh b ^ 2 = sinh b ^ 2 + 1 := h
  push_cast
  ring_nf
  have h4 : cosh b ^ 4 = (sinh b ^ 2 + 1) ^ 2 := by rw [← h3]; ring
  have h5 : cosh b ^ 3 = cosh b * (sinh b ^ 2 + 1) := by rw [← h3]; ring
  simp only [h4, h5, h3]
  ring

end CFT.BoostSlices
