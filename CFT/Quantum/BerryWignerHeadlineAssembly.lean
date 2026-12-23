/-
  Berry 曲率と Wigner 曲率の非ゲージ同値性の見出しの連言。

  Berry 接続は正エネルギー Dirac スピノル枠の上†∂ᵢ上 +
  下†∂ᵢ下、Wigner 接続は標準ブースト枠 L に対する
  L⁻¹∂ᵢL の反エルミート部分として定義し、微分は座標直線に
  沿う実際の微分である。二つの枠は、特徴付け条件（正
  エネルギー固有枠であることと正規直交性、純ブースト形と
  正値性と二乗の式）からゲージ自由度を除いて一意に決まる。
  エルミート行列への作用 Λ X Λ† と Lorentz 群との同定、
  運動量行列 P(q) = E + σ·q の同定、Dirac 表示のブーストの
  ブロックの同定は定義として置く範囲の外にある。

  ここでは、枠から導かれた接続の明示式への一致、運動量に
  依存する滑らかなゲージ変換の不存在、枠の特徴付けの
  一意性を一つの連言として述べる。
-/
import CFT.Quantum.BerryWignerLorentzAction

namespace CFT.BerryWignerHeadline

open Matrix CFT.AlphaI_AW CFT.BerryWignerSmooth
  CFT.BerryWignerGaugeSmooth CFT.BerryWignerDerivation
  CFT.BerryWignerFrameChar

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedAddCommGroup

noncomputable local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

noncomputable local instance : NormedSpace ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.normedSpace

/-- 種類：組立て定理（Berry 曲率と Wigner 曲率の非ゲージ
    同値性の見出しの連言）。
    強さ：接続は枠の実際の微分から定義し、枠の明示式は
    特徴付け条件からゲージ自由度を除いて一意であることまで
    を含む。作用と Lorentz 群との同定、運動量行列の同定は
    主張の外。
    仮定：0 < m < E'、質量殻の点 q（|q|² = E'² − m²）。
    結論：Wigner 接続と Berry 接続はそれぞれ係数
    −1/(2m(E+m))、1/(2E(E+m)) の接続に一致し、一方を他方へ
    移す運動量に依存する滑らかなゲージ変換は存在せず、
    正規直交な正エネルギー固有枠はすべて Berry 枠に
    ユニタリなゲージ変換を右から掛けた形である -/
theorem berry_wigner_headline_assembly {m E' : ℝ}
    (hm : 0 < m) (hEm : m < E') (q : Fin 3 → ℝ)
    (hsq : s q = E' ^ 2 - m ^ 2) :
    (∀ i q', wignerFrameConn m i q' = Aconn (aW m) i q')
    ∧ (∀ i q', berryFrameConn m i q' = Aconn (aB m) i q')
    ∧ (¬ ∃ e g : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ,
        ContDiff ℝ 2 g ∧ ContDiff ℝ 1 e
          ∧ (∀ q', e q' * g q' = 1) ∧ (∀ q', g q' * e q' = 1)
          ∧ gaugeTransformFun e g (pdFunMat g)
              (fun l q' => wignerFrameConn m l q')
              = fun l q' => berryFrameConn m l q')
    ∧ ∀ U L : Matrix (Fin 2) (Fin 2) ℂ,
        ((m : ℂ) • U + sd (qc q) * L = (energy m q : ℂ) • U
          ∧ sd (qc q) * U - (m : ℂ) • L = (energy m q : ℂ) • L
          ∧ Uᴴ * U + Lᴴ * L = 1)
        ↔ ∃ g : Matrix (Fin 2) (Fin 2) ℂ, gᴴ * g = 1
          ∧ U = berryUpper m q * g ∧ L = berryLower m q * g :=
  ⟨fun i q' => wignerFrameConn_eq hm i q',
    fun i q' => berryFrameConn_eq hm i q',
    not_gaugeTransform_wignerFrame_berryFrame hm hEm q hsq,
    fun U L => berry_frame_characterization hm q U L⟩

end CFT.BerryWignerHeadline
