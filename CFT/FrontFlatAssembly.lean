/-
  ヌルの波面・平坦極限・跳びの輸送・Gudermann 関数・到着時間の組立て

  波面では、null な弱不連続に対する `k^μ[T_μν] = 0`、弱い形の
  `uu` 方程式と混合成分の式と角での `[r_u] = 0` からの面密度
  `μ = 0`、`W` の連続からの `[T_vv] = 0` と Yang–Mills の表面流
  `0` が同時に成り立つ。平坦極限では帽子の質量が Newton の質量に
  一致し、その比は `χ → 0` で `1` に近づき、質量の変化率は
  `4πr²ρ r′` に退化する。跳び `[W_u]` は波面に沿って角の値
  `1/(√2ℓ)` のまま運ばれ、`[r_u] = 0` で、角での `[r_uu] = −1/ℓ`
  は帽子の `r = ℓcos²(u/(√2ℓ))` の 2 階微分と一致する。首の
  ヌル波面は Gudermann 関数で書け、到着時間と帽子の寿命が
  `πℓ/2` 未満であることと合わせて確定する。
-/
import CFT.Junction.NullDiscontinuityStress
import CFT.Junction.RealFunctionJunction
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.CompletionNeckDynamics

open Real Set Filter Topology

namespace CFT.FrontFlatAssembly

/-- 種類：組立て定理（ヌルの波面では殻も表面流もない）。
    強さ：波面の各点で横断方向の `r_u` が弱い形の `uu` 方程式を
    みたし、混合成分の式 `r r_uv + r_u r_v = F` の右辺 `F` が両側で
    共通の値であり、角で `[r_u] = 0`、`W` が波面に沿って連続、
    場の跳びが `[F] = k∧α`（`k` null、`α·k = 0`）である範囲まで。
    面密度の同定 `8πGμ = −(2/r)m`、接線成分の同定
    `[T_vv] ∝ [W_v²]`、表面流の同定 `[−sW_v]` は仮定と結論の
    表示に明示する。これらの表示を計量・接続から導くことは含まない。
    仮定：弱い形の `uu` 方程式、混合成分の式、角での `[r_u] = 0`、
    `r ≠ 0`、`W` の連続と両側の接線微分、`k` の null 条件と
    `α·k = 0`。
    結論：`k^μ[T_μν] = 0`、波面全体で `μ = 0`、`[W_v²] = 0` と
    表面流 `0`、混合成分の跳びの関係
    `r[r_uv] + r_v[r_u] = 0` がすべて成り立つ。 -/
theorem iii2_null_front_assembly {v0 v1 a u0 b G : ℝ} (hau : a < u0)
    (hub : u0 < b) (hG : G ≠ 0) (hv : v0 < v1)
    {Rum Rup Ruum Ruup Sm Sp : ℝ → ℝ → ℝ} {m r rv ruvp ruvm F μ : ℝ → ℝ}
    (hRum : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc a u0,
      HasDerivWithinAt (Rum v) (Ruum v u) (Icc a u0) u)
    (hRup : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc u0 b,
      HasDerivWithinAt (Rup v) (Ruup v u) (Icc u0 b) u)
    (cRum : ∀ v ∈ Icc v0 v1, ContinuousOn (Ruum v) (Icc a u0))
    (cRup : ∀ v ∈ Icc v0 v1, ContinuousOn (Ruup v) (Icc u0 b))
    (sM : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc a u0, Ruum v u = Sm v u)
    (sP : ∀ v ∈ Icc v0 v1, ∀ u ∈ Icc u0 b, Ruup v u = Sp v u)
    (weak : ∀ v ∈ Icc v0 v1, ∀ φ φ' : ℝ → ℝ,
      (∀ x, HasDerivAt φ (φ' x) x) → Continuous φ' →
      φ a = 0 → φ b = 0 →
      -((∫ x in a..u0, Rum v x * φ' x) + ∫ x in u0..b, Rup v x * φ' x)
        = (∫ x in a..u0, Sm v x * φ x) + (∫ x in u0..b, Sp v x * φ x)
          + m v * φ u0)
    (hr : ∀ v ∈ Icc v0 v1, HasDerivWithinAt r (rv v) (Icc v0 v1) v)
    (hup : ∀ v ∈ Icc v0 v1,
      HasDerivWithinAt (fun v => Rup v u0) (ruvp v) (Icc v0 v1) v)
    (hum : ∀ v ∈ Icc v0 v1,
      HasDerivWithinAt (fun v => Rum v u0) (ruvm v) (Icc v0 v1) v)
    (sideP : ∀ v ∈ Icc v0 v1, r v * ruvp v + Rup v u0 * rv v = F v)
    (sideM : ∀ v ∈ Icc v0 v1, r v * ruvm v + Rum v u0 * rv v = F v)
    (h0 : Rup v0 u0 = Rum v0 u0) (hpos : ∀ v ∈ Icc v0 v1, r v ≠ 0)
    (hμ : ∀ v ∈ Icc v0 v1, 8 * π * G * μ v = -2 / r v * m v)
    {Wp Wm Wvp Wvm : ℝ → ℝ}
    (heqW : ∀ v ∈ Icc v0 v1, Wp v = Wm v)
    (hpW : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wp (Wvp v) (Icc v0 v1) v)
    (hmW : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wm (Wvm v) (Icc v0 v1) v)
    (s : ℝ)
    (f01 f02 f03 f12 f13 f23 k0 k1 k2 k3 a0 a1 a2 a3 : ℝ)
    (hN : -k0 ^ 2 + k1 ^ 2 + k2 ^ 2 + k3 ^ 2 = 0)
    (hA : a0 * k0 + a1 * k1 + a2 * k2 + a3 * k3 = 0) :
    (let Fm : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, f01, f02, f03; -f01, 0, f12, f13; -f02, -f12, 0, f23;
        -f03, -f13, -f23, 0]
    let k : Fin 4 → ℝ := ![k0, k1, k2, k3]
    let α : Fin 4 → ℝ := ![a0, a1, a2, a3]
    let kl := CFT.AlphaIII.eta.mulVec k
    let J := Matrix.vecMulVec kl α - Matrix.vecMulVec α kl
    Matrix.vecMul k (CFT.AlphaIII.Tst (Fm + J) - CFT.AlphaIII.Tst Fm) = 0)
    ∧ (∀ v ∈ Icc v0 v1, μ v = 0)
    ∧ (∀ v ∈ Icc v0 v1,
        Wvp v ^ 2 - Wvm v ^ 2 = 0 ∧ -(s * Wvp v) - -(s * Wvm v) = 0)
    ∧ (∀ v ∈ Icc v0 v1,
        r v * (ruvp v - ruvm v) + rv v * (Rup v u0 - Rum v u0) = 0) :=
  ⟨CFT.AlphaIII.null_front f01 f02 f03 f12 f13 f23 k0 k1 k2 k3 a0 a1 a2 a3
      hN hA,
    CFT.RJ.rj_null_real hau hub hG hRum hRup cRum cRup sM sP weak hr hup hum
      sideP sideM h0 hpos hμ,
    CFT.RJ.rj_front_tangential hv heqW hpW hmW s,
    fun v hv' => CFT.S4J.jump_mixed (r v) (rv v) (Rup v u0) (Rum v u0)
      (ruvp v) (ruvm v) (F v) (sideP v hv') (sideM v hv')⟩

/-- 種類：組立て定理（平坦極限との整合）。
    強さ：帽子の密度の同定 `ρ = 3/(8πGa²)`（`R = 6/a² = 16πGρ`）と
    質量の同定 `M₂ = 2Gm` のもとでの公式と極限の範囲まで。
    Einstein 方程式から Newton 極限を導くことは含まない。
    仮定：`G ≠ 0`、`a ≠ 0`。
    結論：帽子の質量 `(4π/3)ρ(a sinχ)³` は `a sin³χ/(2G)` に等しく、
    Newton の質量 `(4π/3)ρ(aχ)³` との比は `χ → 0`（`χ ≠ 0`）で
    `1` に近づき、質量の変化率は `4πr²ρ r′` に退化し、Newton の
    質量関数 `r ↦ (4π/3)ρr³` の微分は `4πr²ρ` である。 -/
theorem iii6_flat_limit_assembly (G a χ r ρ rp : ℝ) (hG : G ≠ 0)
    (ha : a ≠ 0) :
    (4 * π / 3) * (3 / (8 * π * G * a ^ 2)) * (a * sin χ) ^ 3
        = a * sin χ ^ 3 / (2 * G)
    ∧ Tendsto (fun χ : ℝ => (a * sin χ ^ 3 / (2 * G))
        / ((4 * π / 3) * (3 / (8 * π * G * a ^ 2)) * (a * χ) ^ 3))
        (𝓝[≠] 0) (𝓝 1)
    ∧ r ^ 2 * (8 * π * G * ρ) * rp / (2 * G) = 4 * π * r ^ 2 * ρ * rp
    ∧ HasDerivAt (fun r : ℝ => (4 * π / 3) * ρ * r ^ 3)
        (4 * π * r ^ 2 * ρ) r := by
  have hsin : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero
    simp only [sin_zero, cos_zero, zero_add, sub_zero] at h
    refine h.congr (fun t => ?_)
    rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
  have h3 : Tendsto (fun t : ℝ => (sin t / t) ^ 3) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hsin.pow 3
  have hlim : Tendsto (fun χ : ℝ => (a * sin χ ^ 3 / (2 * G))
      / ((4 * π / 3) * (3 / (8 * π * G * a ^ 2)) * (a * χ) ^ 3))
      (𝓝[≠] 0) (𝓝 1) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    have hχ0 : χ ≠ 0 := by simpa using hχ
    field_simp [hG, ha, hχ0, pi_ne_zero]
    ring
  have hderiv : HasDerivAt (fun r : ℝ => (4 * π / 3) * ρ * r ^ 3)
      (4 * π * r ^ 2 * ρ) r := by
    have h := ((hasDerivAt_id r).pow 3).const_mul ((4 * π / 3) * ρ)
    convert h using 1
    simp only [id_eq]; ring
  exact ⟨CFT.AlphaIII.cap_newton G a χ hG ha, hlim,
    CFT.AlphaIII.flat_mass_rate G r ρ rp hG, hderiv⟩

/-- 種類：組立て定理（波面での跳びの輸送）。
    強さ：両側の `W_uv` が波面の共通の値 `Gf` で決まり、混合成分の
    式の右辺 `F` が両側で共通であり、角での値が帽子側
    `W_u = 1/(√2ℓ)`・首側 `W_u = 0`・`[r_u] = 0`、角での拘束式が
    両側で成り立つ範囲まで。`W_uv` の右辺と拘束式を作用から導く
    ことは含まない。
    仮定：`ℓ ≠ 0`、両側の `W_u` の `v` 微分と共通の値 `Gf`、
    混合成分の式、角での値、角での拘束式。
    結論：`[W_u]` は波面に沿って角の値 `1/(√2ℓ)` のまま一定で、
    `[r_u] = 0` が波面全体で成り立ち、角での `[r_uu] = −1/ℓ` は
    帽子の `r = ℓcos²(u/(√2ℓ))` の 2 階微分の角での値と一致し、
    帽子の `W = sin(u/(√2ℓ))` の角での微分は `1/(√2ℓ)` である。 -/
theorem iv2_jump_transport_assembly {v0 v1 l : ℝ} (hl : l ≠ 0)
    {Wup Wum Wuvp Wuvm Gf r rv rup rum ruvp ruvm F : ℝ → ℝ}
    (hp : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wup (Wuvp v) (Icc v0 v1) v)
    (hm : ∀ v ∈ Icc v0 v1, HasDerivWithinAt Wum (Wuvm v) (Icc v0 v1) v)
    (sP : ∀ v ∈ Icc v0 v1, Wuvp v = Gf v)
    (sM : ∀ v ∈ Icc v0 v1, Wuvm v = Gf v)
    (hr : ∀ v ∈ Icc v0 v1, HasDerivWithinAt r (rv v) (Icc v0 v1) v)
    (hup : ∀ v ∈ Icc v0 v1, HasDerivWithinAt rup (ruvp v) (Icc v0 v1) v)
    (hum : ∀ v ∈ Icc v0 v1, HasDerivWithinAt rum (ruvm v) (Icc v0 v1) v)
    (sideP : ∀ v ∈ Icc v0 v1, r v * ruvp v + rup v * rv v = F v)
    (sideM : ∀ v ∈ Icc v0 v1, r v * ruvm v + rum v * rv v = F v)
    (h0 : rup v0 = rum v0) (hpos : ∀ v ∈ Icc v0 v1, r v ≠ 0)
    (hWp : Wup v0 = 1 / (√2 * l)) (hWm : Wum v0 = 0)
    (σu rupp rumm : ℝ)
    (hcP : rupp - 2 * σu * 0 + 2 * l ^ 2 * Wup v0 ^ 2 / l = 0)
    (hcM : rumm - 2 * σu * 0 + 2 * l ^ 2 * Wum v0 ^ 2 / l = 0) :
    (∀ v ∈ Icc v0 v1, Wup v - Wum v = 1 / (√2 * l))
    ∧ (∀ v ∈ Icc v0 v1, rup v - rum v = 0)
    ∧ rupp - rumm = -1 / l
    ∧ (∃ f' : ℝ → ℝ,
        (∀ u, HasDerivAt (fun u => l * cos (u / (√2 * l)) ^ 2) (f' u) u)
        ∧ HasDerivAt f' (-1 / l) 0)
    ∧ HasDerivAt (fun u => sin (u / (√2 * l))) (1 / (√2 * l)) 0 := by
  have hsne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv2 : (1 : ℝ) / (√2 * l) = √2 / (2 * l) := by
    rw [div_eq_div_iff (mul_ne_zero hsne hl) (mul_ne_zero two_ne_zero hl),
      show √2 * (√2 * l) = (√2 * √2) * l by ring, hsqrt]
    ring
  have hWu : ∀ v ∈ Icc v0 v1, Wup v - Wum v = 1 / (√2 * l) := by
    intro v hv
    have h := CFT.RJ.rj_Wu_transport hp hm sP sM v hv
    rw [hWp, hWm] at h
    simpa using h
  have hru : ∀ v ∈ Icc v0 v1, rup v - rum v = 0 :=
    CFT.S4J.jump_transport hr (fun v hv => (hup v hv).sub (hum v hv))
      (fun v hv => CFT.S4J.jump_mixed (r v) (rv v) (rup v) (rum v)
        (ruvp v) (ruvm v) (F v) (sideP v hv) (sideM v hv))
      (by simp [h0]) hpos
  have hf : ∀ u, HasDerivAt (fun u => l * cos (u / (√2 * l)) ^ 2)
      (-(√2) * (cos (u / (√2 * l)) * sin (u / (√2 * l)))) u := by
    intro u
    have hcos : HasDerivAt (fun u => cos (u / (√2 * l)))
        (-sin (u / (√2 * l)) * (1 / (√2 * l))) u :=
      (hasDerivAt_cos _).comp u ((hasDerivAt_id u).div_const _)
    have h := (hcos.pow 2).const_mul l
    convert h using 1
    rw [hinv2]
    field_simp [hl]
    ring
  have hf2 : HasDerivAt
      (fun u => -(√2) * (cos (u / (√2 * l)) * sin (u / (√2 * l))))
      (-1 / l) 0 := by
    have hcos : HasDerivAt (fun u => cos (u / (√2 * l)))
        (-sin ((0 : ℝ) / (√2 * l)) * (1 / (√2 * l))) 0 :=
      (hasDerivAt_cos _).comp 0 ((hasDerivAt_id 0).div_const _)
    have hsin : HasDerivAt (fun u => sin (u / (√2 * l)))
        (cos ((0 : ℝ) / (√2 * l)) * (1 / (√2 * l))) 0 :=
      (hasDerivAt_sin _).comp 0 ((hasDerivAt_id 0).div_const _)
    have h := (hcos.mul hsin).const_mul (-(√2))
    convert h using 1
    rw [show (0 : ℝ) / (√2 * l) = 0 by simp]
    simp only [sin_zero, cos_zero, mul_zero, zero_mul, add_zero, mul_one,
      one_mul]
    rw [show (-√2) * (0 + 1 / (√2 * l)) = -1 / l by
      rw [zero_add]; field_simp [hl, hsne]]
  exact ⟨hWu, hru,
    CFT.RJ.rj_ruu_corner l σu (Wup v0) (Wum v0) rupp rumm hl hcP hcM hWp hWm,
    ⟨_, hf, hf2⟩, CFT.RJ.rj_capWu_corner l⟩

/-- 種類：組立て定理（Gudermann 関数と首のヌル波面）。
    強さ：首の 2 次元部分 `−dt² + cos²(t/ℓ)dz²` のヌル曲線を
    `dt/dz = cos(t/ℓ)` という微分の関係で述べる範囲まで。計量
    そのものの構成は含まない。
    仮定：`0 < ℓ`、`0 < cos(t/ℓ)`、`|t| < πℓ/2`、ヌル曲線の
    微分の関係と主値の帯と原点を通ること。
    結論：波面 `z(t) = ℓ arsinh(tan(t/ℓ))` は
    `dz/dt = 1/cos(t/ℓ)` をみたし、`z ↦ ℓ gd(z/ℓ)` と主値の帯で
    互いに逆であり、Mercator 座標 `t(y) = ℓ gd(y/ℓ)` は
    `dt/dy = cos(t/ℓ)` をみたし、原点を通るヌル曲線は
    `t = ℓ gd(z/ℓ)` に限る。 -/
theorem iv7_gd_neck_front_assembly (l t y : ℝ) (hl : 0 < l)
    (hc : 0 < cos (t / l)) (ht : |t| < π * l / 2)
    (T T' : ℝ → ℝ) (hT : ∀ z, HasDerivAt T (T' z) z)
    (hnull : ∀ z, T' z = cos (T z / l))
    (hstrip : ∀ z, |T z| < π * l / 2) (h0 : T 0 = 0) :
    HasDerivAt (fun t => l * arsinh (tan (t / l))) (1 / cos (t / l)) t
    ∧ (∀ t, CFT.S5.zfront l t = l * arsinh (tan (t / l)))
    ∧ (∀ z, CFT.S5.zfront l (l * CFT.AlphaIV.gd (z / l)) = z)
    ∧ l * CFT.AlphaIV.gd (CFT.S5.zfront l t / l) = t
    ∧ HasDerivAt (fun y => l * CFT.AlphaIV.gd (y / l))
        (cos (l * CFT.AlphaIV.gd (y / l) / l)) y
    ∧ (∀ z, T z = l * CFT.AlphaIV.gd (z / l)) :=
  ⟨CFT.AlphaIV.front_deriv l t hl hc, fun _ => rfl,
    fun z => CFT.S5.front_gd_inv l z hl.ne', CFT.S5.gd_front_inv l t hl ht,
    CFT.S5.neck_mercator l y hl.ne',
    CFT.S5.null_curve_unique l hl T T' hT hnull hstrip h0⟩

/-- 種類：組立て定理（波面到着時間とキャップ寿命）。
    強さ：到着時間を `∫₀^z sech(t/ℓ) dt`、帽子を `a = ℓcosη`・
    中心の固有時を `t = ℓsinη` と表示する範囲まで。これらの表示を
    計量から導くことは含まない。
    仮定：`0 < ℓ`、`|t| < πℓ/2`。
    結論：到着時間は `ℓ gd(z/ℓ)` で `πℓ/2` 未満であり、長さ `L`
    の首の両端からの波面が出会うのは `t = ℓ gd(L/(2ℓ))` のときに
    限り、その時刻も `πℓ/2` 未満であり、帽子は `η = π/2` で
    潰れてそのときの固有時は `ℓ` で、`ℓ < πℓ/2` である。 -/
theorem iv8_arrival_cap_lifetime_assembly (l L t z : ℝ) (hl : 0 < l)
    (ht : |t| < π * l / 2) :
    (∫ t in (0 : ℝ)..z, 1 / cosh (t / l)) = l * CFT.AlphaIV.gd (z / l)
    ∧ l * CFT.AlphaIV.gd (z / l) < π / 2 * l
    ∧ (-(L / 2) + CFT.S5.zfront l t = L / 2 - CFT.S5.zfront l t
        ↔ t = l * CFT.AlphaIV.gd (L / (2 * l)))
    ∧ l * CFT.AlphaIV.gd (L / (2 * l)) < π / 2 * l
    ∧ l * cos (π / 2) = 0 ∧ l * sin (π / 2) = l
    ∧ (∀ η, HasDerivAt (fun η => l * sin η) (l * cos η) η
        ∧ l * sin (π / 2) = l)
    ∧ l < π * l / 2 :=
  ⟨CFT.AlphaCompleteA.arrival_time l z hl,
    CFT.AlphaIV.arrival_bound l z hl,
    CFT.S5.fronts_meet_iff l L t hl ht,
    CFT.AlphaIV.fronts_meet_before l L hl,
    (CFT.AlphaIV.cap_lifetime l).1, (CFT.AlphaIV.cap_lifetime l).2,
    fun η => CFT.S5.cap_proper_time l η,
    CFT.S5.t_sing_lt l hl⟩

end CFT.FrontFlatAssembly
