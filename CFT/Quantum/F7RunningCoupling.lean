/-
  F7: 相互作用 — 摂動論と 1 ループの結合定数の走り (2026-11-24)

  命題帳 F7: SU(2) Yang–Mills の 1 ループ β 関数と、それに伴う
  ℓ² = 4πG/g² のスケール依存性。g が走れば ℓ も走る。

  足場の棚卸し:
  * 古典側の SU(2) YM の第一変分・運動方程式は `CFT.IXYM`
    (CFT/Unification/YangMillsVariation.lean) で済。ただしこれは古典論で、
    ループ計算（ファインマン規則・経路積分・繰り込み）の足場はツリー内に
    存在しない。
  * ℓ² = 4πG/g² の定義・特徴づけは `CFT.EYM.ell_cap` / `CFT.EYM.ell_neck`
    (CFT/Unification/EYMInitialData.lean): ハミルトン拘束 16πGρ = ³R が
    帽子でも首でも ℓ² = 4πG/g² と同値、という形で既に形式化されている。
    本ファイルはその右辺の g を走る結合 g(μ) に置き換えたときの帰結を扱う。

  分解と状態:
  (a) β 関数の係数 b₀ の算術 — PROVED（本ファイル、ℚ の恒等式として）。
      1 ループでは b₀ = (11/3)C₂(G) − (4/3)T(F)·n_f − (1/3)T(S)·n_s
      （n_f はディラックフェルミオン、n_s は複素スカラーのフレーバー数、
      Peskin–Schroeder §16.5 / Schwartz §25 の標準形）。純 SU(2) では
      C₂(G) = 2、物質なしで b₀ = 22/3。ゲージ場+ゴーストの寄与 (11/3)C₂(G)
      が正（反遮蔽）であることが漸近的自由の符号を決める。
      ※ 係数 11/3 等の「導出」（真空偏極のループ積分そのもの）は範囲外。
      ここで示すのは係数の内訳の算術と、物質を入れた場合の変化だけ。
  (b) RG 方程式 dg/d ln μ = β(g) = −b₀ g³/(16π²) の解の検証 — PROVED。
      u = 1/g² と置くと du/d ln μ = b₀/(8π²)（定数）となり、解は
      1/g²(μ) = 1/g²(μ₀) + (b₀/8π²) ln(μ/μ₀)。
      本ファイルでは t = ln(μ/μ₀) として、(i) 線形解 invSqSol が実際に
      微分方程式 du/dt = b₀/(8π²) を満たすこと、(ii) 逆に β 関数による
      g の流れから 1/g² の微分が b₀/(8π²) になること（連鎖律の計算）を
      示す。ODE の解の存在・一意性そのものは「解の検証」に留め、
      初期値問題としての存在定理は範囲外と明示する。
  (c) ℓ²(μ) = 4πG/g²(μ) の走り — PROVED（符号と式）。
      ℓ²(μ) = 4πG·(1/g²(μ₀)) + (G b₀/(2π))·ln(μ/μ₀) と線形に増え、
      μ > μ₀ では g² は減少（漸近的自由）し ℓ² は増大する。
      t = 0 で既存の ℓ² = 4πG/g²（`CFT.EYM.ell_cap`/`ell_neck` の右辺）と
      一致することも示す。
  (d) 摂動論の枠組み自体（ファインマン規則、ループ積分、繰り込み条件、
      2 ループ以上、Λ_QCD の次元変換）— 範囲外（レポートに明示）。

  sympy による照合 (2026-11-24):
  * b₀ = (11/3)·2 = 22/3（有理数演算で一致）。
  * d(1/g²)/dt = (−2/g³)·(−b₀g³/(16π²)) = b₀/(8π²)（記号計算で一致）。
  * 明示解 g(t) = (c + b₀t/(8π²))^(−1/2) を ODE dg/dt = −b₀g³/(16π²) に
    代入すると残差 0。
  * ℓ²(t) − ℓ²(0) = G·b₀·t/(2π) > 0 (G, t > 0)。
-/
import CFT.Unification.YangMillsVariation
import CFT.Unification.EYMInitialData

open Real

namespace CFT.F7

/-! ### (a) β 関数の係数 b₀ の算術（ℚ） -/

/-- 1 ループの b₀ の一般形: (11/3)C₂(G) − (4/3)T(F)n_f − (1/3)T(S)n_s -/
def b0General (CA Tf Nf Ts Ns : ℚ) : ℚ :=
  11 / 3 * CA - 4 / 3 * Tf * Nf - 1 / 3 * Ts * Ns

/-- 純 SU(2): C₂(G) = 2、物質なしで b₀ = 22/3 -/
theorem b0_pure_su2 : b0General 2 (1 / 2) 0 (1 / 2) 0 = 22 / 3 := by
  norm_num [b0General]

/-- ゲージ場+ゴーストの寄与だけ: (11/3)·C₂(SU(2)) = (11/3)·2 = 22/3 -/
theorem b0_gauge_part : (11 / 3 : ℚ) * 2 = 22 / 3 := by norm_num

/-- 純 SU(N) の一般形: b₀ = 11N/3 -/
theorem b0_pure_suN (N : ℚ) : b0General N (1 / 2) 0 (1 / 2) 0 = 11 / 3 * N := by
  simp only [b0General]
  ring

/-- b₀ > 0: 純 SU(2) は漸近的自由の符号を持つ -/
theorem b0_su2_pos : (0 : ℚ) < 22 / 3 := by norm_num

/-- 基本表現のディラックフェルミオン 1 本で b₀ は 2/3 減る: 22/3 − 2/3 = 20/3 -/
theorem b0_one_fermion : b0General 2 (1 / 2) 1 (1 / 2) 0 = 20 / 3 := by
  norm_num [b0General]

/-- 基本表現の複素スカラー 1 本で b₀ は 1/6 減る: 22/3 − 1/6 = 43/6 -/
theorem b0_one_scalar : b0General 2 (1 / 2) 0 (1 / 2) 1 = 43 / 6 := by
  norm_num [b0General]

/-! ### (b) RG 方程式とその解（ℝ、t = ln(μ/μ₀)） -/

/-- 1 ループ β 関数: β(g) = −b₀ g³/(16π²)、b₀ = 22/3（純 SU(2)） -/
noncomputable def betaFn (g : ℝ) : ℝ := -(22 / 3) * g ^ 3 / (16 * π ^ 2)

/-- du/dt の値（u = 1/g²）: b₀/(8π²) = (22/3)/(8π²) -/
noncomputable def rgSlope : ℝ := (22 / 3) / (8 * π ^ 2)

/-- RG 解: 1/g²(μ) = c + (b₀/8π²)·t、c = 1/g²(μ₀)、t = ln(μ/μ₀) -/
noncomputable def invSqSol (c t : ℝ) : ℝ := c + rgSlope * t

/-- β(0) = 0（自明な固定点） -/
theorem betaFn_zero : betaFn 0 = 0 := by simp [betaFn]

/-- β は奇関数: β(−g) = −β(g)（g³ の奇性） -/
theorem betaFn_odd (g : ℝ) : betaFn (-g) = -betaFn g := by
  simp only [betaFn]
  ring

/-- g > 0 では β(g) < 0: 結合は紫外で小さくなる（漸近的自由の符号） -/
theorem betaFn_neg_of_pos {g : ℝ} (hg : 0 < g) : betaFn g < 0 := by
  have hp : (0 : ℝ) < (22 / 3) * g ^ 3 := by positivity
  have hd : (0 : ℝ) < 16 * π ^ 2 := by positivity
  unfold betaFn
  rw [show (-(22 / 3 : ℝ)) * g ^ 3 = -((22 / 3) * g ^ 3) by ring]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hd

/-- 傾き b₀/(8π²) は正 -/
theorem rgSlope_pos : 0 < rgSlope := by
  unfold rgSlope
  positivity

/-- 傾きの定義の検算: rgSlope · 8π² = b₀ = 22/3 -/
theorem rgSlope_mul : rgSlope * (8 * π ^ 2) = 22 / 3 := by
  unfold rgSlope
  rw [div_mul_cancel₀]
  exact ne_of_gt (by positivity : (0 : ℝ) < 8 * π ^ 2)

/-- 線形解は実際に du/dt = b₀/(8π²) を満たす -/
theorem invSqSol_hasDerivAt (c t : ℝ) : HasDerivAt (invSqSol c) rgSlope t := by
  have h := ((hasDerivAt_id t).const_mul rgSlope).const_add c
  simpa only [invSqSol, id_eq, mul_one] using h

/-- 初期値: t = 0（μ = μ₀）で 1/g² は c に戻る -/
theorem invSqSol_zero (c : ℝ) : invSqSol c 0 = c := by simp [invSqSol]

/-- 解の増分: u(t) − u(0) = (b₀/8π²)·t -/
theorem invSqSol_sub (c t : ℝ) : invSqSol c t - invSqSol c 0 = rgSlope * t := by
  simp only [invSqSol, mul_zero, add_zero]
  ring

/-- u = 1/g² は t について狭義単調増加 -/
theorem invSqSol_strictMono (c : ℝ) : StrictMono (invSqSol c) := by
  intro a b hab
  simp only [invSqSol]
  have h := mul_lt_mul_of_pos_left hab rgSlope_pos
  linarith

/-- 連鎖律の検算: g が β 関数で流れれば、1/g² の微分は b₀/(8π²) になる。
    (g·g)⁻¹ の形で書く（(g²)⁻¹ と同じもの）。 -/
theorem deriv_invSq_of_rg {g : ℝ → ℝ} {t : ℝ}
    (hg : HasDerivAt g (betaFn (g t)) t) (hgt : g t ≠ 0) :
    HasDerivAt (fun s => ((g s) * (g s))⁻¹) rgSlope t := by
  have hprod := hg.mul hg
  have hinv := hprod.inv (mul_ne_zero hgt hgt)
  have key : -(betaFn (g t) * g t + g t * betaFn (g t)) / (g t * g t) ^ 2 = rgSlope := by
    have hπ : π ≠ 0 := pi_ne_zero
    rw [betaFn, rgSlope]
    field_simp
    ring
  rwa [key] at hinv

/-! ### (c) ℓ²(μ) = 4πG/g²(μ) の走り -/

/-- 走る ℓ²: ℓ²(μ) = 4πG · (1/g²(μ))、t = ln(μ/μ₀) -/
noncomputable def ellSqRun (G c t : ℝ) : ℝ := 4 * π * G * invSqSol c t

/-- 対応する走る g²: g²(μ) = 1/(1/g²(μ)) -/
noncomputable def gSqSol (c t : ℝ) : ℝ := (invSqSol c t)⁻¹

/-- t = 0 で既存の ℓ² = 4πG/g²（`CFT.EYM.ell_cap`/`ell_neck` の右辺）と一致 -/
theorem ellSqRun_eym_form (G g : ℝ) : ellSqRun G (1 / g ^ 2) 0 = 4 * π * G / g ^ 2 := by
  simp only [ellSqRun, invSqSol, mul_zero, add_zero]
  ring

/-- ℓ² の初期値: ℓ²(μ₀) = 4πG·c -/
theorem ellSqRun_zero (G c : ℝ) : ellSqRun G c 0 = 4 * π * G * c := by
  simp [ellSqRun, invSqSol]

/-- ℓ² の増分: ℓ²(t) − ℓ²(0) = 4πG·(b₀/8π²)·t = (G b₀/(2π))·t -/
theorem ellSqRun_sub (G c t : ℝ) :
    ellSqRun G c t - ellSqRun G c 0 = 4 * π * G * rgSlope * t := by
  simp only [ellSqRun, invSqSol, mul_zero, add_zero]
  ring

/-- 増分の閉形式: 4πG·(b₀/8π²) = G·b₀/(2π) = 11G/(3π)（b₀ = 22/3） -/
theorem ellSqRun_increment_coeff (G : ℝ) : 4 * π * G * rgSlope = 11 * G / (3 * π) := by
  have hπ : π ≠ 0 := pi_ne_zero
  unfold rgSlope
  field_simp
  ring

/-- G > 0、t > 0（μ > μ₀）では ℓ² は増大する -/
theorem ellSqRun_grows {G c t : ℝ} (hG : 0 < G) (ht : 0 < t) :
    ellSqRun G c 0 < ellSqRun G c t := by
  have hp : (0 : ℝ) < 4 * π * G * rgSlope * t := by
    apply mul_pos _ ht
    apply mul_pos _ rgSlope_pos
    apply mul_pos _ hG
    exact mul_pos (by norm_num) pi_pos
  have hsub := ellSqRun_sub G c t
  linarith

/-- 漸近的自由: c > 0、t > 0 では g²(μ) < g²(μ₀)（結合は小さくなる） -/
theorem gSq_decreases {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    gSqSol c t < gSqSol c 0 := by
  have h1 : c < invSqSol c t := by
    have hsub := invSqSol_sub c t
    have hp : (0 : ℝ) < rgSlope * t := mul_pos rgSlope_pos ht
    rw [invSqSol_zero] at hsub
    linarith
  have hpos : (0 : ℝ) < invSqSol c t := lt_trans hc h1
  unfold gSqSol
  rw [invSqSol_zero, inv_eq_one_div, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt hc h1

/-- 走りの合成: ℓ²(μ) · g²(μ) = 4πG（すべてのスケールで定義どおり） -/
theorem ellSqRun_mul_gSq (G c t : ℝ) (h : invSqSol c t ≠ 0) :
    ellSqRun G c t * gSqSol c t = 4 * π * G := by
  unfold ellSqRun gSqSol
  rw [mul_inv_cancel_right₀ h]

end CFT.F7
