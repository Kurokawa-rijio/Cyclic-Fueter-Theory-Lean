/-
  Noether 対称性、WKB のアイコナール条件、色電荷の接合面での跳び、
  閉じた切り口の全エネルギーの組立て

  循環座標では Noether 電荷の和はその座標の運動量そのものに帰着する。
  2 次元波動作用素への WKB 代入では、アイコナール方程式が成り立つとき
  (ik)² の次数が消え、輸送の次数と振幅の項だけが残る。Witten 型の
  ansatz では、接合面の両側で電場の係数が消えれば色電荷の跳びは 0 で
  ある。閉じた切り口では、ハミルトン拘束のもとで Misner–Sharp 質量の
  微分がエネルギー密度の形に書け、その全積分は 0 になる。帽子の質量は
  赤道で首の質量に一致する。
-/
import CFT.Unification.NoetherWkbNeck
import CFT.Junction.RealFunctionClosings

open Real intervalIntegral

namespace CFT.ClaimAssemblyX

/-- 種類：組立て定理（Noether 電荷の循環座標への特殊化）。
    強さ：有限自由度の実関数に対する点ごとの主張。ラグランジアン
    そのものや運動量の定義 p = ∂L/∂q̇ は型に含めず、運動量と
    ∂L/∂q の関数および Euler–Lagrange 方程式を入力とする。
    仮定：各運動量 p i の微分可能性、Euler–Lagrange 方程式
    ṗ i = ∂L/∂q i、座標 j についての循環性 ∂L/∂q j = 0。
    結論：運動量 p j 自体の微分が 0、すなわち p j は保存する。 -/
theorem cyclic_momentum_conserved {n : ℕ} (p Lq : Fin n → ℝ → ℝ)
    (pd : Fin n → ℝ → ℝ) (t : ℝ) (j : Fin n)
    (hp : ∀ i, HasDerivAt (p i) (pd i t) t) (hEL : ∀ i, pd i t = Lq i t)
    (hcyc : Lq j t = 0) :
    HasDerivAt (p j) 0 t := by
  have h := CFT.FixUnify.cyclic_from_noether p Lq pd t j hp hEL hcyc
  have ef : (fun s => ∑ i, p i s * (if i = j then (1 : ℝ) else 0)) = p j := by
    funext s
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
    simp
  rwa [ef] at h

/-- 種類：組立て定理（WKB 展開とアイコナール方程式の合成）。
    強さ：抽象的な微分体の上での代数的な主張。微分 Dt、Dz を実関数の
    偏微分に実現することや、波動関数の指数形の構成は含めない。
    仮定：ik が Dt、Dz で消えること、ψ₀ の微分が (ik)(DS)ψ₀ の形で
    あること、位相 S がアイコナール方程式
    −(Dt S)² + w(Dz S)² = 0 をみたすこと。
    結論：波動作用素 −Dt² − c Dt + w Dz² を Aψ₀ に作用させると
    (ik)² の次数が消え、(ik) の輸送の次数と振幅の項だけが残る。 -/
theorem wkb_eikonal_reduction {S : Type*} [Field S]
    (Dt Dz : Derivation ℤ S S) (A ψ0 Sph ik w c : S)
    (hikt : Dt ik = 0) (hikz : Dz ik = 0)
    (hψt : Dt ψ0 = ik * Dt Sph * ψ0) (hψz : Dz ψ0 = ik * Dz Sph * ψ0)
    (heik : -(Dt Sph) ^ 2 + w * (Dz Sph) ^ 2 = 0) :
    -(Dt (Dt (A * ψ0))) - c * Dt (A * ψ0) + w * Dz (Dz (A * ψ0))
      = ψ0 * (ik * (-(2 * Dt A * Dt Sph + A * Dt (Dt Sph)) - c * A * Dt Sph
          + w * (2 * Dz A * Dz Sph + A * Dz (Dz Sph)))
        + (-(Dt (Dt A)) - c * Dt A + w * Dz (Dz A))) := by
  rw [CFT.FixUnify.wkb_2d Dt Dz A ψ0 Sph ik w c hikt hikz hψt hψz]
  have hA : A * (-(Dt Sph) ^ 2 + w * (Dz Sph) ^ 2) = 0 := by
    rw [heik, mul_zero]
  rw [hA]
  simp

/-- 種類：組立て定理（Witten 型 ansatz における色電荷の接合面での保存）。
    強さ：両側とも同じ生成子に比例する接続に対する行列の計算。
    ansatz が Yang–Mills 方程式の無矛盾な切り詰めであることや、
    Gauss の法則そのものは型に含めない。色電荷は
    Q = 4πr²(∂_t a₁ − ∂_r a₀) の形で表す。
    仮定：接合面の両側で電場の係数 ∂_t a₁ − ∂_r a₀ が 0 であること。
    接続の係数 a₀、a₁ 自体が 0 であることは仮定しない。
    結論：両側で F_tr = 0 であり、色電荷の跳び Q₊ − Q₋ は 0 である。 -/
theorem color_charge_jump_zero {n m : Type*} [Fintype n] [Fintype m]
    (TL : Matrix n n ℝ) (TR : Matrix m m ℝ) (rL rR : ℝ)
    (a0L a1L a0rL a1tL a0R a1R a0rR a1tR : ℝ)
    (hL : a1tL - a0rL = 0) (hR : a1tR - a0rR = 0) :
    (a1tL • TL - a0rL • TL + ((a0L • TL) * (a1L • TL) - (a1L • TL) * (a0L • TL)) = 0)
      ∧ (a1tR • TR - a0rR • TR + ((a0R • TR) * (a1R • TR) - (a1R • TR) * (a0R • TR)) = 0)
      ∧ 4 * π * rR ^ 2 * (a1tR - a0rR) - 4 * π * rL ^ 2 * (a1tL - a0rL) = 0 := by
  have hFL := CFT.FixUnify.witten_Ftr TL a0L a1L a0rL a1tL
  have hFR := CFT.FixUnify.witten_Ftr TR a0R a1R a0rR a1tR
  rw [hL, zero_smul] at hFL
  rw [hR, zero_smul] at hFR
  exact ⟨hFL, hFR, by rw [hL, hR]; ring⟩

/-- 種類：組立て定理（ハミルトン拘束と閉じた切り口の全エネルギーの合成）。
    強さ：面積半径 R とその微分 R1、R2、エネルギー密度 ρ を実関数と
    する主張。計量や場の方程式からこれらの関数を構成することは含めない。
    仮定：R、R1 の微分可能性と質量の微分の連続性、両端が極であること
    R 0 = R L = 0、G ≠ 0、R ≠ 0 の点でのハミルトン拘束
    2(1 − R1² − 2RR2)/R² = 16πGρ、極での正則性
    R1(1 − R1²) = 0。
    結論：エネルギー密度の形の全積分 ∫ 4πR²ρR1 は 0 である。 -/
theorem closed_density_total_zero {R R1 R2 ρ : ℝ → ℝ} {G L : ℝ}
    (hR : ∀ x, HasDerivAt R (R1 x) x) (hR1 : ∀ x, HasDerivAt R1 (R2 x) x)
    (hc : Continuous fun x =>
      (R1 x * (1 - R1 x * R1 x) - 2 * R x * R1 x * R2 x) / (2 * G))
    (h0 : R 0 = 0) (hL : R L = 0) (hG : G ≠ 0)
    (ham : ∀ x, R x ≠ 0 →
      2 * (1 - R1 x ^ 2 - 2 * R x * R2 x) / R x ^ 2 = 16 * π * G * ρ x)
    (hpole : ∀ x, R x = 0 → R1 x * (1 - R1 x * R1 x) = 0) :
    ∫ x in (0 : ℝ)..L, 4 * π * R x ^ 2 * ρ x * R1 x = 0 := by
  have heq : (fun x => 4 * π * R x ^ 2 * ρ x * R1 x)
      = fun x => (R1 x * (1 - R1 x * R1 x) - 2 * R x * R1 x * R2 x) / (2 * G) := by
    funext x
    by_cases hx : R x = 0
    · simp [hx, hpole x hx]
    · exact (CFT.RR.rr_ms_constraint G (R x) (R1 x) (R2 x) (ρ x) hG hx
        (ham x hx)).symm
  rw [heq]
  exact CFT.RR.rr_closed_total_zero hR hR1 hc h0 hL

/-- 種類：組立て定理（帽子の質量の赤道での値と首の質量の一致）。
    強さ：Misner–Sharp 質量の定義式への代入による等式であり、
    接続の幾何学的な構成は含めない。
    仮定：なし（G、ℓ は任意の実数）。
    結論：帽子 R = ℓ sin y、R′ = cos y の質量は赤道 y = π/2 で
    首 R = ℓ、R′ = 0 の質量に一致する。 -/
theorem cap_equator_eq_neck_mass (G l : ℝ) :
    CFT.RR.msMass G (l * sin (π / 2)) (cos (π / 2)) = CFT.RR.msMass G l 0 := by
  have h := CFT.RR.rr_cap_mass G l (π / 2)
  rw [h.1, h.2]
  simp

end CFT.ClaimAssemblyX
