/-
Q3:水素原子 ― Fock の立体射影、第2段(調和性への代数核)

命題帳 Q3:水素の束縛状態は運動量空間の立体射影で S³ 上の調和関数に
なる(Fock 1935)。第1段(Q3HydrogenSO4)は SO(4) 代数核・縮退 n² の
数え上げ・射影が S³ の上に落ちること(fock_on_sphere)まで。本段は
調和性の代数核、すなわち「運動量空間波動関数が S³ 上の多項式になる」
という Fock 対応の形を Lean で形式化する。

* 立体射影(第1段と同じ規約):r² = p₁²+p₂²+p₃²、S = r²+p₀² に対し
ξ₀ = (r²−p₀²)/S、ξᵢ = 2p₀pᵢ/S (i = 1,2,3)。
逆射影は pᵢ = p₀ξᵢ/(1−ξ₀)、r² = p₀²(1+ξ₀)/(1−ξ₀)
(fock_inv_*、fock_radius_from_xi)。
* 共形因子:(r²+p₀²)/(2p₀²) = 1/(1−ξ₀)、1+r²/p₀² = 2/(1−ξ₀)
(fock_conformal_factor)。これが Fock 変換の重み。
* リフト:Fock 形の波動関数 ψ(p) = S⁻²·F(ξ(p)) に対し、S³ 上の
リフトを L(ψ) = (S/(2p₀²))²·ψ と置くと L(ψ) = F(ξ)/(2p₀²)²
(fock_lift_form)。すなわち運動量空間波動関数は S³ 上の関数
F(ξ) そのものになる(定数倍を除く)。
* 基底状態(n = 1):ψ₁₀₀(p) ∝ S⁻² のリフトは定数
(fock_ground_lift)。規格化込みの形 ψ₁₀₀ = 8√π/S² (p₀ = 1)
のリフトは 2√π (fock_ground_lift_norm)。定数は次数 0 の
S³ 調和関数。
* 次数 1 (n = 2):ψ(p) = S⁻²·ξᵢ(p) = 2p₀pᵢ/S³
(fock_linear_form_*)、リフトは ξᵢ/(2p₀²)²
(fock_linear_lift_one)。ξ₀..ξ₃ の 4 個が次数 1 の調和関数の
基底(次元 4 = 2²)。
* 次数 2 (n = 3):ψ(p) = S⁻²·ξᵢξⱼ(p) = 4p₀²pᵢpⱼ/S⁴
(fock_quad_form_*)、リフトは ξᵢξⱼ/(2p₀²)²
(fock_quad_lift_11)。次数 2 の単項式は 10 個で、そのうち
トレース(ξ₀²+ξ₁²+ξ₂²+ξ₃² = 1)を引いた調和なものが 9 = 3² 個。
* 次元公式:次数 k の 4 変数斉次多項式の次元 C(k+3,3) から
トレース像の次元 C(k+1,3) を引くと (k+1)² になる
(harmonic_dim_poly)。これが S³ 上の次数 k の球面調和関数の
次元で、水素の準位 n = k+1 の縮退 n² と一致する
(fock_dim_matches_degeneracy、fock_level_energy)。
S³ ラプラシアンの固有値 −k(k+2) の数値も記録する
(s3LapEigen_*)。
* sympy による照合(2026-11-24):上の恒等式すべてと次元公式
(k = 0..4 での二項係数の値を含む)を確認済み。

* 残る部分(未形式化、正直に記録):(i) Δ_{S³}Y = −k(k+2)Y という
固有方程式そのものの解析的証明(S³ 上のラプラシアンの定義と
斉次調和多項式の制限との関係が要る)。本段の s3LapEigen は
固有値の公式の数値であって、固有方程式の証明ではない。
(ii) 作用素版の交換関係(無限次元)。(iii) 古典 LRL 保存との
接続(古典極限の議論として別段が必要)。
-/
import CFT.Quantum.Q3HydrogenSO4

namespace CFT.Q3

/-! ### 1 ± ξ₀ と逆立体射影 -/

/-- 1 − ξ₀ = 2p₀²/S -/
theorem fock_one_sub_xi0 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)
= 2 * p0 ^ 2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2):= by
field_simp
ring

/-- 1 + ξ₀ = 2r²/S -/
theorem fock_one_add_xi0 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 + (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)
= 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2):= by
field_simp
ring

/-- 逆立体射影:p₀ξ₁/(1−ξ₀) = p₁ -/
theorem fock_inv_one (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
p0 * (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
/ (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= p1:= by
field_simp
ring

/-- 逆立体射影:p₀ξ₂/(1−ξ₀) = p₂ -/
theorem fock_inv_two (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
p0 * (2 * p0 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
/ (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= p2:= by
field_simp
ring

/-- 逆立体射影:p₀ξ₃/(1−ξ₀) = p₃ -/
theorem fock_inv_three (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
p0 * (2 * p0 * p3 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
/ (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= p3:= by
field_simp
ring

/-- r² = p₀²(1+ξ₀)/(1−ξ₀)(p₀ ≠ 0 が要る: p₀ = 0 では 1−ξ₀ = 0 になる) -/
theorem fock_radius_from_xi (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
p0 ^ 2 * (1 + (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
/ (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= p1 ^ 2 + p2 ^ 2 + p3 ^ 2:= by
rw [fock_one_add_xi0 p0 p1 p2 p3 hS, fock_one_sub_xi0 p0 p1 p2 p3 hS]
field_simp
ring

/-! ### 共形因子 -/

/-- 共形因子:S/(2p₀²) = 1/(1−ξ₀) -/
theorem fock_conformal_factor (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
(p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)
= 1 / (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)):= by
field_simp
left
ring

/-- 共形因子の別形:1 + r²/p₀² = 2/(1−ξ₀) -/
theorem fock_conformal_factor_add (p0 p1 p2 p3: ℝ)
(hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0) (hp0: p0 ≠ 0):
1 + (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) / p0 ^ 2
= 2 / (1 - (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)):= by
field_simp
all_goals first | ring | simp

/-! ### リフト: Fock 形の波動関数は S³ 上の関数になる -/

/-- リフトの一般形:(S/(2p₀²))²·(F/S²) = F/(2p₀²)²
Fock 形 ψ(p) = S⁻²·F(ξ(p)) の S³ 上のリフトは F(ξ) そのもの(定数倍を除く) -/
theorem fock_lift_form (p0 p1 p2 p3 F: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)) ^ 2
* (F / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2)
= F / (2 * p0 ^ 2) ^ 2:= by
field_simp
ring

/-- 基底状態のリフト:(S/(2p₀²))²·S⁻² = (2p₀²)⁻²、すなわち定数
n = 1 の波動関数 ψ₁₀₀ ∝ S⁻² は S³ 上の定数(次数 0 の調和関数)になる -/
theorem fock_ground_lift (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)) ^ 2
* (1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2)
= 1 / (2 * p0 ^ 2) ^ 2:= by
field_simp
ring

/-- 基底状態の規格化込みのリフト:p₀ = 1 で ψ₁₀₀ = 8√π/S² の
リフトは 2√π(定数)。原子単位での Fock の基底状態の標準形 -/
theorem fock_ground_lift_norm (p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1 ^ 2 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1 ^ 2) / (2 * 1 ^ 2)) ^ 2
* (8 * Real.sqrt Real.pi / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1 ^ 2) ^ 2)
= 2 * Real.sqrt Real.pi:= by
field_simp
ring

/-! ### 次数 1 (n = 2):線形の Fock 形 -/

/-- S⁻²·ξ₀ = (r²−p₀²)/S³ -/
theorem fock_linear_form_zero (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 3:= by
field_simp
left
ring

/-- S⁻²·ξ₁ = 2p₀p₁/S³ -/
theorem fock_linear_form_one (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= 2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 3:= by
field_simp
left
ring

/-- S⁻²·ξ₂ = 2p₀p₂/S³ -/
theorem fock_linear_form_two (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* (2 * p0 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= 2 * p0 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 3:= by
field_simp
left
ring

/-- S⁻²·ξ₃ = 2p₀p₃/S³ -/
theorem fock_linear_form_three (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* (2 * p0 * p3 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
= 2 * p0 * p3 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 3:= by
field_simp
left
ring

/-- 次数 1 のリフト:S⁻²·ξ₁ のリフトは ξ₁/(2p₀²)² -/
theorem fock_linear_lift_one (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)) ^ 2
* (1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)))
= (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) / (2 * p0 ^ 2) ^ 2:= by
rw [fock_linear_form_one p0 p1 p2 p3 hS]
field_simp
ring

/-- 次数 1 のリフト(ξ₀):S⁻²·ξ₀ のリフトは ξ₀/(2p₀²)² -/
theorem fock_linear_lift_zero (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)) ^ 2
* (1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)))
= ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)) / (2 * p0 ^ 2) ^ 2:= by
rw [fock_linear_form_zero p0 p1 p2 p3 hS]
field_simp
ring

/-! ### 次数 2 (n = 3):二次の Fock 形 -/

/-- S⁻²·ξ₀² = (r²−p₀²)²/S⁴ -/
theorem fock_quad_form_00 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* (((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
* ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)))
= (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 - p0 ^ 2) ^ 2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 4:= by
field_simp
ring

/-- S⁻²·ξ₁² = 4p₀²p₁²/S⁴ -/
theorem fock_quad_form_11 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* ((2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
* (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)))
= 4 * p0 ^ 2 * p1 ^ 2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 4:= by
field_simp
ring

/-- S⁻²·ξ₁ξ₂ = 4p₀²p₁p₂/S⁴ -/
theorem fock_quad_form_12 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0):
1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* ((2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
* (2 * p0 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2)))
= 4 * p0 ^ 2 * p1 * p2 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 4:= by
field_simp
ring

/-- 次数 2 のリフト:S⁻²·ξ₁² のリフトは ξ₁²/(2p₀²)² -/
theorem fock_quad_lift_11 (p0 p1 p2 p3: ℝ) (hS: p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2 ≠ 0)
(hp0: p0 ≠ 0):
((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) / (2 * p0 ^ 2)) ^ 2
* (1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2) ^ 2
* ((2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
* (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))))
= ((2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))
* (2 * p0 * p1 / (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p0 ^ 2))) / (2 * p0 ^ 2) ^ 2:= by
rw [fock_quad_form_11 p0 p1 p2 p3 hS]
field_simp
ring

/-! ### 調和多項式の次元公式と準位の対応 -/

/-- 次元公式:C(k+3,3) − C(k+1,3) = (k+1)²(多項式形)
次数 k の 4 変数斉次多項式の次元からトレース像の次元を引くと、
S³ 上の次数 k の球面調和関数の次元 (k+1)² になる -/
theorem harmonic_dim_poly (k: ℚ):
((k + 3) * (k + 2) * (k + 1) - (k + 1) * k * (k - 1)) / 6 = (k + 1) ^ 2:= by
ring

/-- 次元公式 k = 0:C(3,3) − C(1,3) = 1 -/
theorem harmonic_dim_zero: (0 + 3).choose 3 - (0 + 1).choose 3 = (0 + 1) ^ 2:= by
decide

/-- 次元公式 k = 1:C(4,3) − C(2,3) = 4 -/
theorem harmonic_dim_one: (1 + 3).choose 3 - (1 + 1).choose 3 = (1 + 1) ^ 2:= by
decide

/-- 次元公式 k = 2:C(5,3) − C(3,3) = 9 -/
theorem harmonic_dim_two: (2 + 3).choose 3 - (2 + 1).choose 3 = (2 + 1) ^ 2:= by
decide

/-- 次元公式 k = 3:C(6,3) − C(4,3) = 16 -/
theorem harmonic_dim_three: (3 + 3).choose 3 - (3 + 1).choose 3 = (3 + 1) ^ 2:= by
decide

/-- S³ ラプラシアンの次数 k の固有値 −k(k+2)。固有方程式 Δ_{S³}Y = −k(k+2)Y
そのものの解析的証明は本段の範囲外(頭注参照)。ここでは公式の数値のみを記録する -/
def s3LapEigen (k: ℤ): ℤ:= -(k * (k + 2))

/-- 次数 0 の固有値:0 -/
theorem s3LapEigen_zero: s3LapEigen 0 = 0:= by
norm_num [s3LapEigen]

/-- 次数 1 の固有値:−3 -/
theorem s3LapEigen_one: s3LapEigen 1 = -3:= by
norm_num [s3LapEigen]

/-- 次数 2 の固有値:−8 -/
theorem s3LapEigen_two: s3LapEigen 2 = -8:= by
norm_num [s3LapEigen]

/-- 準位の対応:n = k+1 のとき E_n = −p₀²/2(p₀ = 1/n)
次数 k の S³ 調和関数が水素の準位 n = k+1 の束縛状態になることの代数形 -/
theorem fock_level_energy (k: ℕ) (hk: ((k: ℚ) + 1) ≠ 0):
hydrogenEnergy (k + 1) = -(((k: ℚ) + 1)⁻¹ ^ 2) / 2:= by
have h:= fock_energy (k + 1) (by push_cast; exact hk)
push_cast at h
exact h

/-- 次元と縮退の一致:S³ 調和関数の次元 (k+1)² は l 分解の和と一致する -/
theorem fock_dim_matches_degeneracy (k: ℕ):
(k + 1) ^ 2 = ∑ l ∈ Finset.range (k + 1), (2 * l + 1):=
s3_harmonic_dim k

end CFT.Q3
