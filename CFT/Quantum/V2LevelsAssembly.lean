/-
  左不変な 4 次元の部分空間の上の Dirac 準位の組立て

  還元した作用素は、スピン接続の定数項とゲージ項から
  `CFT.MixingLevelEndpoint.reducedOp` として定義される。
  スピン接続の定数項が `(3i/2) • 1` であること、還元した
  作用素が `3/2 + λ Σ σ ⊗ σ` の形であること、任意の断面に
  対するスペクトルの分解、一重項の準位 `3/2 - 3λ`、三重項の
  代表の準位 `3/2 + λ`、`λ ≠ 0` のときの固有空間の特徴付け、
  および単位四元数の上での左不変な枠の接・正規直交性を
  一つの連言にまとめる。
-/
import CFT.Unification.MixingLevelEndpointAssembly

namespace CFT.V2LevelsAssembly

/-- 種類：組立て定理（左不変な部分空間の上の準位の連言）。
    強さ：4 次元の左不変な部分空間（スピノル ⊗ アイソスピン）の
    全体に対する主張。還元した作用素はスピン接続の定数項と
    ゲージ項による定義として与えられる。
    仮定：枠については `|q|² = 1`。固有空間の特徴付けは
    `λ ≠ 0` の場合に述べる（`λ = 0` では二つの準位は一致し、
    スペクトルの分解そのものはその場合も含む）。
    結論：スピン接続の定数項の値、還元した作用素の形、
    スペクトルの分解と一重項・三重項の準位、固有空間の
    特徴付け、左不変な枠の接・正規直交性。 -/
theorem v2_levels_assembly (lam : ℂ) (v : Fin 2 × Fin 2 → ℂ)
    (q : Quaternion ℝ)
    (hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1)
    (a b : Fin 3) :
    (1 / 4 : ℂ) • ∑ x, ∑ y, ∑ z,
        ((CFT.S3Dirac.eps x y z : ℝ) : ℂ)
          • (CFT.S3Dirac.σ x * CFT.S3Dirac.σ y * CFT.S3Dirac.σ z)
      = (3 / 2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ∧ (-Complex.I) • (Matrix.kroneckerMap (· * ·)
          ((3 / 2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + CFT.S3Dirac.gaugeTerm lam)
        = (3 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          + lam • CFT.AlphaV.SS
    ∧ (CFT.MixingLevelEndpoint.reducedOp lam).mulVec v
        = (3 / 2 + lam) • (v - ((v (0, 1) - v (1, 0)) / 2)
            • CFT.AlphaV.singlet)
          + (3 / 2 - 3 * lam) •
            (((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
    ∧ (CFT.MixingLevelEndpoint.reducedOp lam).mulVec CFT.AlphaV.singlet
        = (3 / 2 - 3 * lam) • CFT.AlphaV.singlet
    ∧ (CFT.MixingLevelEndpoint.reducedOp lam).mulVec CFT.AlphaV.upup
        = (3 / 2 + lam) • CFT.AlphaV.upup
    ∧ (lam ≠ 0 →
        ((CFT.MixingLevelEndpoint.reducedOp lam).mulVec v
            = (3 / 2 + lam) • v ↔ (v (0, 1) - v (1, 0)) / 2 = 0)
        ∧ ((CFT.MixingLevelEndpoint.reducedOp lam).mulVec v
            = (3 / 2 - 3 * lam) • v
            ↔ v = ((v (0, 1) - v (1, 0)) / 2) • CFT.AlphaV.singlet)
        ∧ (3 / 2 - 3 * lam : ℂ) ≠ 3 / 2 + lam)
    ∧ (star q * (q * CFT.S3Dirac.e a)).re = 0
    ∧ (star (q * CFT.S3Dirac.e a) * (q * CFT.S3Dirac.e b)).re
        = if a = b then 1 else 0 := by
  obtain ⟨hdecomp, hsing, htri⟩ :=
    CFT.MixingLevelEndpoint.levels_assembly lam v
  obtain ⟨htang, horth⟩ :=
    CFT.MixingLevelEndpoint.frame_on_unit_sphere q hq a b
  exact ⟨CFT.S3Dirac.spin_term, CFT.S3Dirac.reduced_dirac lam,
    hdecomp, hsing, htri,
    fun hlam => CFT.MixingLevelEndpoint.reducedOp_eigenspaces lam hlam v,
    htang, horth⟩

end CFT.V2LevelsAssembly
