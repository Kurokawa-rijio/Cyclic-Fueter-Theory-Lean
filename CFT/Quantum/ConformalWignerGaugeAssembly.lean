/-
  共形対応、Wigner 輸送、接続のゲージ同値の組立て

  共形対応については、計量の引き戻しと境界への対応を一つの
  連言にまとめ、共形共変な作用素の絡み合い関係を入力として
  核の対応を導く。絡み合い関係そのもの（共形 Laplacian や
  Dirac 作用素の共形共変性）は仮定として明示し、ここでは
  証明しない。

  Wigner 回転については、合成則・ユニタリ性・行列式を合成
  した回転についてまとめ、輸送方程式の右辺を Wigner 接続の
  係数の形に書き直す。Berry 接続と Fueter 接続については、
  半回転による関係式からゲージ変換の形を導く。標準ブースト
  と運動量の対応、半回転の逆行列の同定は仮定として明示する。
-/
import CFT.Quantum.WignerRotationHolonomy

open Real Filter Topology
open CFT.Wigner Matrix CFT.AlphaI_AW

namespace CFT.ConformalWignerGauge

/-! ### 共形対応と核の対応 -/

/-- 種類：組立て定理（計量の引き戻し、共形因子、境界の対応）。
    強さ：動径座標の上での係数の一致と、Gudermann 関数による
    `[0, ∞)` と `[0, π / 2)` の対応まで。角度方向を含む計量
    全体の同定、測地線やスペクトルの保存は含めない。
    仮定：なし。
    結論：引き戻しの動径・角度の係数はそれぞれ `1` と
    `sinh ρ ^ 2`、共形因子は正で `2 * cosh ρ ^ 2` に等しく、
    Gudermann 関数は狭義単調で `[0, π / 2)` の各点は像に
    入り、`ρ → ∞` で `π / 2` に近づく。 -/
theorem conformal_correspondence_assembly :
    (∀ ρ : ℝ, HasDerivAt CFT.AlphaIV.gd (1 / cosh ρ) ρ
      ∧ (2 / cos (CFT.AlphaIV.gd ρ) ^ 2) * (1 / 2) * (1 / cosh ρ) ^ 2 = 1
      ∧ (2 / cos (CFT.AlphaIV.gd ρ) ^ 2) * (1 / 2)
          * sin (CFT.AlphaIV.gd ρ) ^ 2 = sinh ρ ^ 2
      ∧ 2 / cos (CFT.AlphaIV.gd ρ) ^ 2 = 2 * cosh ρ ^ 2
      ∧ 0 < 2 / cos (CFT.AlphaIV.gd ρ) ^ 2)
    ∧ StrictMono CFT.AlphaIV.gd
    ∧ (∀ χ : ℝ, 0 ≤ χ → χ < π / 2 →
        ∃ ρ : ℝ, 0 ≤ ρ ∧ CFT.AlphaIV.gd ρ = χ)
    ∧ Tendsto CFT.AlphaIV.gd atTop (𝓝 (π / 2)) := by
  refine ⟨fun ρ => ?_, gd_strictMono, gd_surj, boundary_limit⟩
  obtain ⟨hderiv, hradial, hang⟩ := metric_pullback ρ
  refine ⟨hderiv, hradial, hang, conformal_factor ρ, ?_⟩
  rw [conformal_factor ρ]
  exact mul_pos two_pos (pow_pos (cosh_pos ρ) 2)

/-- 種類：組立て定理（共形共変な作用素の核の対応）。
    強さ：絡み合い関係を入力とする抽象的な段まで。どの作用素
    がどの重みで共形共変であるかは含めない。
    仮定：重み `f` と出力側の因子 `g` は各点で零でなく、
    すべての `u` と点 `x` で
    `D' (fun y => f y * u y) x = g x * D u x`。
    結論：`u` が `D` の核に入ることと、重みを付けた
    `fun y => f y * u y` が `D'` の核に入ることは同値。 -/
theorem conformal_kernel_iff {X : Type*} (f g : X → ℝ)
    (_hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (D D' : (X → ℝ) → (X → ℝ))
    (hinter : ∀ (u : X → ℝ) (x : X),
      D' (fun y => f y * u y) x = g x * D u x) (u : X → ℝ) :
    D u = 0 ↔ D' (fun y => f y * u y) = 0 := by
  constructor
  · intro hu
    funext x
    rw [hinter u x, hu]
    simp
  · intro hu
    funext x
    have hx : g x * D u x = 0 := by
      rw [← hinter u x, hu]
      rfl
    exact (mul_eq_zero.mp hx).resolve_left (hg x)

/-- 種類：組立て定理（核の間の全単射）。
    強さ：`conformal_kernel_iff` と同じ入力のもとで、重みを
    付ける写像が核の間の同型になることまで。
    仮定：`f`、`g` は各点で零でなく、絡み合い関係が成り立つ。
    結論：`u ↦ fun y => f y * u y` は `D` の核から `D'` の
    核への同型で、逆写像は逆の重みを付ける写像。 -/
noncomputable def conformal_kernel_equiv {X : Type*} (f g : X → ℝ)
    (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (D D' : (X → ℝ) → (X → ℝ))
    (hinter : ∀ (u : X → ℝ) (x : X),
      D' (fun y => f y * u y) x = g x * D u x) :
    {u : X → ℝ // D u = 0} ≃ {v : X → ℝ // D' v = 0} where
  toFun u :=
    ⟨fun y => f y * u.1 y,
      (conformal_kernel_iff f g hf hg D D' hinter u.1).mp u.2⟩
  invFun v :=
    ⟨fun y => (f y)⁻¹ * v.1 y, by
      apply (conformal_kernel_iff f g hf hg D D' hinter
        (fun y => (f y)⁻¹ * v.1 y)).mpr
      have heq : (fun y => f y * ((f y)⁻¹ * v.1 y)) = v.1 :=
        funext fun y => mul_inv_cancel_left₀ (hf y) (v.1 y)
      rw [heq]
      exact v.2⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    show (f x)⁻¹ * (f x * u.1 x) = u.1 x
    exact inv_mul_cancel_left₀ (hf x) (u.1 x)
  right_inv v := by
    apply Subtype.ext
    funext x
    show f x * ((f x)⁻¹ * v.1 x) = v.1 x
    exact mul_inv_cancel_left₀ (hf x) (v.1 x)

/-! ### Wigner 回転の合成と輸送 -/

/-- 種類：組立て定理（Wigner 回転の合成則、ユニタリ性、行列式）。
    強さ：標準ブーストと Lorentz 変換の作用の関係を入力と
    する行列の段まで。質量殻への作用そのものの同定は含めない。
    仮定：各標準ブーストとその逆行列はエルミートで互いに逆、
    `Λ₁`、`Λ₂` はブーストの二乗を次のブーストの二乗に移し、
    行列式はすべて `1`。
    結論：合成した変換の Wigner 回転は二つの Wigner 回転の
    積に等しく、ユニタリで、行列式は `1`。 -/
theorem wigner_holonomy_assembly
    (L1 L2 L3 L2i L3i Λ1 Λ2 : M2)
    (hL1h : L1ᴴ = L1) (hL3ih : L3iᴴ = L3i)
    (hi2 : L2 * L2i = 1) (hi3 : L3i * L3 = 1) (hi3' : L3 * L3i = 1)
    (hΛ1 : Λ1 * (L1 * L1) * Λ1ᴴ = L2 * L2)
    (hΛ2 : Λ2 * (L2 * L2) * Λ2ᴴ = L3 * L3)
    (hdet1 : L1.det = 1) (hdet3i : L3i.det = 1)
    (hdetΛ1 : Λ1.det = 1) (hdetΛ2 : Λ2.det = 1) :
    L3i * (Λ2 * Λ1) * L1 = (L3i * Λ2 * L2) * (L2i * Λ1 * L1)
      ∧ (L3i * (Λ2 * Λ1) * L1) * (L3i * (Λ2 * Λ1) * L1)ᴴ = 1
      ∧ (L3i * (Λ2 * Λ1) * L1).det = 1 := by
  have hcomp : (Λ2 * Λ1) * (L1 * L1) * (Λ2 * Λ1)ᴴ = L3 * L3 := by
    rw [Matrix.conjTranspose_mul]
    calc (Λ2 * Λ1) * (L1 * L1) * (Λ1ᴴ * Λ2ᴴ)
        = Λ2 * (Λ1 * (L1 * L1) * Λ1ᴴ) * Λ2ᴴ := by noncomm_ring
      _ = Λ2 * (L2 * L2) * Λ2ᴴ := by rw [hΛ1]
      _ = L3 * L3 := hΛ2
  refine ⟨wigner_cocycle L1 L2 L2i L3i Λ1 Λ2 hi2, ?_, ?_⟩
  · exact wigner_unitary (Λ2 * Λ1) L1 L3 L3i hL1h hL3ih hi3 hi3' hcomp
  · exact wigner_det (Λ2 * Λ1) L1 L3i hdet1 hdet3i (by
      rw [Matrix.det_mul, hdetΛ2, hdetΛ1, mul_one])

/-- 種類：組立て定理（輸送方程式と Wigner 接続の係数）。
    強さ：輸送方程式の右辺を、運動量とその変化で書いた
    Wigner 接続の形にすることまで。平行移動の一意性と、
    閉じた経路のホロノミーとの同定は含めない。
    仮定：輸送方程式の仮定に加え、時刻 `t` での
    `Li t * Ld` が標準ブーストの逆行列とその微分の積に
    等しいこと（同定の入力）、および質量殻と規格化の関係。
    結論：`W s = Li s * g s * L0` の微分 `Wd` が存在して、
    `Wd * (W t)ᴴ` は係数 `-1 / (2 * m * (E + m))` の
    Wigner 接続の負に等しい。 -/
theorem wigner_transport_connection
    {L Li g : ℝ → M2} {Ld Lid Z L0 : M2} {t : ℝ}
    (hinv : ∀ s, Li s * L s = 1) (hinv' : ∀ s, L s * Li s = 1)
    (hLh : ∀ s, (Li s)ᴴ = Li s) (hL0 : L0ᴴ = L0)
    (hshell : ∀ s, g s * (L0 * L0) * (g s)ᴴ = L s * L s)
    (hL : MD L Ld t) (hLi : MD Li Lid t)
    (hg : MD g (L t * Z * Li t * g t) t) (hZ : Zᴴ = Z)
    (m E s si dE ds : ℝ) (q w : Fin 3 → ℝ)
    (hE : E ^ 2 = m ^ 2 + (q 0 * q 0 + q 1 * q 1 + q 2 * q 2))
    (hs : s ^ 2 = 2 * m * (E + m)) (hsi : s * si = 1)
    (hdE : E * dE = q 0 * w 0 + q 1 * w 1 + q 2 * w 2)
    (hds : s * ds = m * dE) (hm : m ≠ 0) (hEm : E + m ≠ 0)
    (hid : Li t * Ld
      = boostInv m E si (ofR q) * boostD m E si dE ds (ofR q) (ofR w)) :
    ∃ Wd, MD (fun s => Li s * g s * L0) Wd t
      ∧ Wd * (Li t * g t * L0)ᴴ
        = -Av (ofR q) (ofR w)
            (-1 / (2 * (m : ℂ) * ((E : ℂ) + (m : ℂ)))) 0 := by
  obtain ⟨Wd, hMD, hWd⟩ :=
    transport hinv hinv' hLh hL0 hshell hL hLi hg hZ
  rw [hid, wigner_AW m E s si dE ds q w hE hs hsi hdE hds] at hWd
  have hcoeff : (-(si ^ 2 : ℂ))
      = -1 / (2 * (m : ℂ) * ((E : ℂ) + (m : ℂ))) :=
    wigner_coeff (m : ℂ) (E : ℂ) (s : ℂ) (si : ℂ)
      (by exact_mod_cast hs) (by exact_mod_cast hsi)
      (by exact_mod_cast hm) (by exact_mod_cast hEm)
  rw [hcoeff] at hWd
  exact ⟨Wd, hMD, hWd⟩

/-! ### Berry 接続と Fueter 接続のゲージ同値 -/

/-- 種類：組立て定理（半回転によるゲージ変換の形）。
    強さ：方向 `v` への接続の成分についての等式まで。
    接続を微分形式として大域的に同定する段は含めない。
    仮定：質量殻の関係と半回転の規格化・微分の関係に加え、
    `Vi` が半回転 `V` の右逆行列であることと、`dVi` が
    逆行列の微分の形であること（同定の入力）。
    結論：Berry 接続は、Fueter 接続を半回転で共役し
    `V d(V⁻¹)` を加えた形に等しい。 -/
theorem berry_fueter_gauge_equivalence
    (m E n dn dE : ℂ) (p v : Fin 3 → ℂ) (Vi dVi : M2)
    (hE0 : E ≠ 0) (hEm : E + m ≠ 0)
    (hE : E ^ 2 = m ^ 2 + dotc p p) (hdE : E * dE = dotc p v)
    (hn2 : n ^ 2 = 1 / (2 * E * (E + m)))
    (hdn : dn = -n ^ 3 * dE * (2 * E + m))
    (hVi : (n • ((E + m) • (1 : M2) - Complex.I • sd p)) * Vi = 1)
    (hdVi : dVi = -(Vi
      * (n • (dE • (1 : M2) - Complex.I • sd v)
        + dn • ((E + m) • (1 : M2) - Complex.I • sd p)) * Vi)) :
    (n • ((E + m) • (1 : M2) - Complex.I • sd p))
        * Av p v (1 / (2 * E ^ 2)) (-m / (2 * E ^ 2)) * Vi
      + (n • ((E + m) • (1 : M2) - Complex.I • sd p)) * dVi
      = Av p v (1 / (2 * E * (E + m))) 0 :=
  gauge_form _ Vi _ dVi _ _
    (berry_fueter_gauge m E n dn dE p v hE0 hEm hE hdE hn2 hdn)
    hVi hdVi

end CFT.ConformalWignerGauge
