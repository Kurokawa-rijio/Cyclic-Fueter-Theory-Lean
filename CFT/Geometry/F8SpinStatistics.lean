/-
F8: スピンと統計の定理 (S³ = SU(2) での 2π 回転の符号から) (2026-11-24)

命題帳 F8: S³ = SU(2) で、2π 回転は単位元でなく −1 (SU(2) の中心)
になる。スピノル (1/2 表現) は 2π 回転で符号を変え、4π で戻る。
この符号と、交換での統計 (ボソン/フェルミオン) の結びつきを、
この設定で示せる範囲で示す。難しい項目なので、代数的な核に集中する。

足場:
* QuaternionBasics (CFT.AlphaI): 四元数の規約 i² = j² = k² = ijk = −1、
基本表現 ρ: ℍ → M₂(ℂ) (det ρ(q) = |q|²、ρ は積を保つ)、
Hopf 写像 q ↦ q x q̄ (純虚を保つ)。
* S3ParallelizingTorsion (CFT.WZW): S³ = SU(2) の平行化、四元数の
交換子 [i, j] = 2k など。
* QuaternionCommutantSO4 (CFT.VIIComm): 左掛け算 L(q) の行列表示。

形式化した内容 (代数的な核):
(a) 軸 u (単位四元数虚部、u.re = 0、|Im u|² = 1) のまわりの回転を表す
単位四元数 q(θ) = cos(θ/2) + u sin(θ/2) (成分表示で定義) について:
u² = −1、|q(θ)|² = 1、q(0) = 1、q(π) = u、q(2π) = −1、q(4π) = +1、
q(θ + 2π) = −q(θ) (2π のずれで符号が反転)、q(θ + 4π) = q(θ)
(4π 周期)、群の法則 q(θ)q(φ) = q(θ + φ)。
(b) 表現の中心荷電による二分:
* 基本 (スピノル) 表現 = 左掛け算: 2π 回転は ψ ↦ −ψ に作用し
(符号反転)、4π で ψ に戻る。ρ 表示でも ρ(q(2π)) = −1 (行列)、
ρ(q(4π)) = +1。
* 整数スピン (随伴) 表現 = 共役作用 x ↦ q x q̄ (純虚四元数 = ℝ³):
2π 回転 (−1 による共役) は恒等作用。また一般に q と −q の
共役作用は一致する (SO(3) 作用が SU(2)/{±1} を経由することの
代数的な形)。−1 は四元数の中心に属する。
(c) 中心 {±1} の荷電と交換統計の対応の記録:
スピン標識 m = 2j (ℕ) に対し回転符号 σ(m) = (−1)^m と置くと、
σ(m + n) = σ(m)σ(n) (テンソル積で荷電が加わる)、σ(偶数) = +1、
σ(奇数) = −1、σ(m)² = 1、σ(m) ∈ {+1, −1} (二分)。
交換符号も σ で定義し、回転符号と一致すること、フェルミオン
(奇数) 2 個の合成がボソン符号 (+1) になること、ボソン×フェルミ
オンがフェルミオン符号 (−1) になることを記録する。

形式化していない内容 (範囲外と明示):
* スピン統計定理の本体、すなわち局所場の量子論で局所性・因果律
(微視的因果律) とローレンツ不変性から、整数スピン場の交換関係と
半整数スピン場の反交換関係を導出すること (Pauli / Lüders–Zumino /
Streater–Wightman の定理) は、このファイルの範囲外。ここで示した
のは、その代数的な入力である「2π 回転 = 中心元 −1、その荷電に
よる表現の二分」までで、(c) の交換符号との対応は定義による記録
であって、場の交換関係からの導出ではない。
* SU(2) の一般の既約表現 (スピン j の表現そのものの構成) と、
その上での 2π 回転の作用が (−1)^{2j} であることの一般論。
ここでは基本表現 (左掛け算・ρ) と随伴表現 (共役作用) の 2 例と、
符号の組合せ論 (σ の加法性) のみ。

sympy による照合 (2026-11-24): q(θ)q(φ) = q(θ+φ) の 4 成分
(a² + b² + c² = 1 のもとで差が 0)、θ = 0, π, 2π, 4π での
(cos(θ/2), sin(θ/2)) = (1, 0), (0, 1), (−1, 0), (1, 0)、
|q(θ)|² = cos² + sin²·|Im u|²、(−1) x (−1) = x (純虚 x)、
(−1)^m の偶奇。すべて一致。
-/
import CFT.Foundations.QuaternionBasics
import CFT.Geometry.S3ParallelizingTorsion

open Real Quaternion

namespace CFT.F8

/-! ### (a) 回転四元数 q(θ) = cos(θ/2) + u sin(θ/2) -/

/-- 軸 u (四元数) のまわりの角 θ の回転を表す四元数。
u が純虚で |Im u| = 1 のとき単位四元数 (SU(2) の元) になる。 -/
noncomputable def rotQ (u: ℍ[ℝ]) (θ: ℝ): ℍ[ℝ]:=
⟨Real.cos (θ / 2), Real.sin (θ / 2) * u.imI,
Real.sin (θ / 2) * u.imJ, Real.sin (θ / 2) * u.imK⟩

theorem rotQ_re (u: ℍ[ℝ]) (θ: ℝ): (rotQ u θ).re = Real.cos (θ / 2):= rfl

theorem rotQ_imI (u: ℍ[ℝ]) (θ: ℝ):
(rotQ u θ).imI = Real.sin (θ / 2) * u.imI:= rfl

theorem rotQ_imJ (u: ℍ[ℝ]) (θ: ℝ):
(rotQ u θ).imJ = Real.sin (θ / 2) * u.imJ:= rfl

theorem rotQ_imK (u: ℍ[ℝ]) (θ: ℝ):
(rotQ u θ).imK = Real.sin (θ / 2) * u.imK:= rfl

/-- 純虚な単位四元数 u は u² = −1 を満たす (回転軸の基本恒等式) -/
theorem u_mul_self (u: ℍ[ℝ]) (hre: u.re = 0)
(hunit: u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1): u * u = -1:= by
apply Quaternion.ext <;>
simp [Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ,
Quaternion.mul_imK, hre] <;>
linarith [hunit]

/-- q(θ) は単位四元数: |q(θ)|² = cos²(θ/2) + sin²(θ/2)·|Im u|² = 1 -/
theorem rotQ_normSq (u: ℍ[ℝ]) (θ: ℝ)
(hunit: u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1):
Quaternion.normSq (rotQ u θ) = 1:= by
rw [Quaternion.normSq_def', rotQ_re, rotQ_imI, rotQ_imJ, rotQ_imK]
have h: Real.cos (θ / 2) ^ 2 + (Real.sin (θ / 2) * u.imI) ^ 2
+ (Real.sin (θ / 2) * u.imJ) ^ 2 + (Real.sin (θ / 2) * u.imK) ^ 2
= Real.cos (θ / 2) ^ 2
+ Real.sin (θ / 2) ^ 2 * (u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2):= by ring
rw [h, hunit, mul_one]
exact Real.cos_sq_add_sin_sq _

/-- q(0) = 1 -/
theorem rotQ_zero (u: ℍ[ℝ]): rotQ u 0 = 1:= by
apply Quaternion.ext <;> simp [rotQ]

/-- q(2π) = −1: 2π 回転は単位元でなく SU(2) の中心元 −1 -/
theorem rotQ_two_pi (u: ℍ[ℝ]): rotQ u (2 * π) = -1:= by
apply Quaternion.ext <;> simp [rotQ, Real.cos_pi, Real.sin_pi]

/-- q(4π) = +1: 4π で初めて戻る -/
theorem rotQ_four_pi (u: ℍ[ℝ]): rotQ u (4 * π) = 1:= by
have h2: (4 * π) / 2 = 2 * π:= by ring
apply Quaternion.ext <;> simp [rotQ, h2, Real.cos_two_pi, Real.sin_two_pi]

/-- q(π) = u (u が純虚のとき): 半回転は軸そのもの -/
theorem rotQ_pi (u: ℍ[ℝ]) (hre: u.re = 0): rotQ u π = u:= by
apply Quaternion.ext <;>
simp [rotQ, Real.cos_pi_div_two, Real.sin_pi_div_two, hre]

/-- 2π のずれで符号が反転する: q(θ + 2π) = −q(θ) -/
theorem rotQ_add_two_pi (u: ℍ[ℝ]) (θ: ℝ): rotQ u (θ + 2 * π) = - rotQ u θ:= by
have key: (θ + 2 * π) / 2 = θ / 2 + π:= by ring
apply Quaternion.ext <;> simp [rotQ, key, Real.cos_add_pi, Real.sin_add_pi]

/-- 4π 周期: q(θ + 4π) = q(θ) -/
theorem rotQ_add_four_pi (u: ℍ[ℝ]) (θ: ℝ): rotQ u (θ + 4 * π) = rotQ u θ:= by
have key: (θ + 4 * π) / 2 = θ / 2 + 2 * π:= by ring
apply Quaternion.ext <;> simp [rotQ, key, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- q(θ) のスカラー表示: q(θ) = cos(θ/2)•1 + sin(θ/2)•u (u が純虚のとき) -/
theorem rotQ_eq_smul (u: ℍ[ℝ]) (hre: u.re = 0) (θ: ℝ):
rotQ u θ = Real.cos (θ / 2) • (1: ℍ[ℝ]) + Real.sin (θ / 2) • u:= by
apply Quaternion.ext <;> simp [rotQ, hre]

/-- 群の法則: q(θ) q(φ) = q(θ + φ) (u² = −1 と半角の加法定理から) -/
theorem rotQ_mul (u: ℍ[ℝ]) (hre: u.re = 0)
(hunit: u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) (θ φ: ℝ):
rotQ u θ * rotQ u φ = rotQ u (θ + φ):= by
have key : (θ + φ) / 2 = θ / 2 + φ / 2 := by ring
simp only [rotQ]
rw [key, Real.cos_add, Real.sin_add]
set sθ := Real.sin (θ / 2) with hsθ
set sφ := Real.sin (φ / 2) with hsφ
set cθ := Real.cos (θ / 2) with hcθ
set cφ := Real.cos (φ / 2) with hcφ
apply Quaternion.ext <;>
  simp [Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ,
    Quaternion.mul_imK, hre] <;>
  (try ring) <;>
  (try linear_combination (-(sθ * sφ)) * hunit) <;>
  (try ring)

/-! ### (b) 中心 {±1} の荷電: 基本表現と随伴表現 -/

/-- −1 は四元数の中心に属する -/
theorem neg_one_mem_center (q: ℍ[ℝ]): (-1: ℍ[ℝ]) * q = q * (-1):= by
ext <;> simp [Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK]

/-- スピノルへの作用 (基本表現 = 左掛け算) -/
def spinAction (q ψ: ℍ[ℝ]): ℍ[ℝ]:= q * ψ

/-- スピノルは 2π 回転で符号を変える -/
theorem spinAction_two_pi (u: ℍ[ℝ]) (ψ: ℍ[ℝ]):
spinAction (rotQ u (2 * π)) ψ = -ψ:= by
rw [rotQ_two_pi]
exact neg_one_mul ψ

/-- スピノルは 4π 回転で元に戻る -/
theorem spinAction_four_pi (u: ℍ[ℝ]) (ψ: ℍ[ℝ]):
spinAction (rotQ u (4 * π)) ψ = ψ:= by
rw [rotQ_four_pi]
simp [spinAction]

/-- スピノルへの作用は q の符号に敏感: (−q) の作用 = −(q の作用) -/
theorem spinAction_neg (q ψ: ℍ[ℝ]): spinAction (-q) ψ = - spinAction q ψ:= by
exact neg_mul q ψ

/-- ベクトルへの作用 (整数スピン・随伴表現 = 共役作用、純虚四元数 = ℝ³) -/
def vecAction (q x: ℍ[ℝ]): ℍ[ℝ]:= q * x * star q

/-- 単位元による共役作用は恒等 -/
theorem vecAction_one (x: ℍ[ℝ]): vecAction 1 x = x:= by
simp [vecAction]

/-- q と −q の共役作用は一致する (SO(3) 作用は {±1} の符号を見ない) -/
theorem vecAction_neg (q x: ℍ[ℝ]): vecAction (-q) x = vecAction q x:= by
ext <;> simp [vecAction, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ,
  Quaternion.mul_imK] <;> ring

/-- 2π 回転 (−1 による共役) はベクトルに恒等に作用する -/
theorem vecAction_two_pi (u: ℍ[ℝ]) (x: ℍ[ℝ]):
vecAction (rotQ u (2 * π)) x = x:= by
rw [rotQ_two_pi]
ext <;> simp [vecAction, Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ,
  Quaternion.mul_imK]

/-- 基本表現 ρ (QuaternionBasics) でも 2π 回転は −1 (行列) に作用する -/
theorem rho_two_pi (u: ℍ[ℝ]):
CFT.AlphaI.rho (rotQ u (2 * π)) = -1:= by
rw [rotQ_two_pi]
ext i j
fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI.rho]

/-- ρ 表示で 4π 回転は +1 (単位行列) -/
theorem rho_four_pi (u: ℍ[ℝ]):
CFT.AlphaI.rho (rotQ u (4 * π)) = 1:= by
rw [rotQ_four_pi]
ext i j
fin_cases i <;> fin_cases j <;> simp [CFT.AlphaI.rho]

/-! ### (c) 中心荷電の組合せ論と交換統計への対応 (記録) -/

/-- 回転符号: スピン標識 m = 2j に対する 2π 回転の荷電 σ(m) = (−1)^m。
m 偶数 (整数スピン) で +1、m 奇数 (半整数スピン) で −1。 -/
def spinSign (m: ℕ): ℝ:= (-1) ^ m

/-- テンソル積で荷電が加わる: σ(m + n) = σ(m) σ(n) -/
theorem spinSign_add (m n: ℕ): spinSign (m + n) = spinSign m * spinSign n:= by
simp [spinSign, pow_add]

/-- 整数スピン (m = 2k) の 2π 回転符号は +1 (ボソン側) -/
theorem spinSign_even (k: ℕ): spinSign (2 * k) = 1:= by
simp [spinSign, pow_mul]

/-- 半整数スピン (m = 2k + 1) の 2π 回転符号は −1 (フェルミオン側) -/
theorem spinSign_odd (k: ℕ): spinSign (2 * k + 1) = -1:= by
simp [spinSign, pow_add, pow_mul]

/-- 符号は ±1 の範囲: σ(m)² = 1 -/
theorem spinSign_sq (m: ℕ): (spinSign m) ^ 2 = 1:= by
rw [spinSign, ← pow_mul, mul_comm m 2, pow_mul]
simp

/-- 中心荷電による二分: すべての表現は σ = +1 か σ = −1 のどちらか -/
theorem spinSign_eq_one_or_neg_one (m: ℕ):
spinSign m = 1 ∨ spinSign m = -1:= by
rcases Nat.even_or_odd m with h | h
· exact Or.inl h.neg_one_pow
· exact Or.inr h.neg_one_pow

/-- 交換符号 (2 粒子の交換に対する固有値) を回転符号で記録する。
注意: これは対応の記録であって、局所場の交換関係からの導出ではない
(スピン統計定理の本体は範囲外、冒頭コメント参照)。 -/
def exchangeSign (m: ℕ): ℝ:= spinSign m

/-- 交換符号 = 2π 回転符号 (対応の記録) -/
theorem exchange_eq_rotation_sign (m: ℕ): exchangeSign m = spinSign m:= rfl

/-- 交換を 2 回行うと戻る: 交換符号² = 1 -/
theorem exchange_sq (m: ℕ): (exchangeSign m) ^ 2 = 1:= spinSign_sq m

/-- フェルミオン 2 個の合成はボソン符号: σ((2a+1) + (2b+1)) = +1 -/
theorem fermion_pair_boson (a b: ℕ): spinSign ((2 * a + 1) + (2 * b + 1)) = 1:= by
have h: (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1):= by ring
rw [h]
exact spinSign_even _

/-- ボソンとフェルミオンの合成はフェルミオン符号: σ(2a + (2b+1)) = −1 -/
theorem boson_fermion_mixed (a b: ℕ): spinSign (2 * a + (2 * b + 1)) = -1:= by
have h: 2 * a + (2 * b + 1) = 2 * (a + b) + 1:= by ring
rw [h]
exact spinSign_odd _

end CFT.F8
