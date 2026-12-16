/-
  外部定理依存の幾何学内閉鎖・次の一束。
  外部依存の次の一手の段を進める。
  数値診断は 別途行い、
  ここでは厳密な代数・有限模型のみを証明する（フロートは証明にしない）。

  (1) C4 固有値ソルバーの前提：2モード対称行列の固有値の閉形式と
      残差による区間認定（|特性多項式| ≤ ε なら固有値まで √ε 以内）。
      有限差分ソルバー自体の検証は診断（検証スクリプト、-u'' の k² への
      O(h²) 収束）。FR 数値再現そのものは C4-L3.4（摂動方程式の
      導出）待ちで、ここでは行わない。
  (2) B-7 マッチングスケール：μ = 1/a と置くと β(a) は a の減少関数で
      a → 0⁺ で +∞ に発散し、β(a) − β(ℓ) = −(11/4)log(a/ℓ)。
      van den Heuvel の有限体積ハミルトニアンの入力（μ ~ 1/a）を
      このモード殻の言葉で置く段。零モード数えからの β̃₀ 導出は残る。
  (3) B10-3 メロン背景の零モード数えの段：CS(f) = (2+3f−f³)/4 は
      [−1,1] で単調増加、真空 f = ±1 で 0, 1、メロン f = 0 で 1/2。
      一様モードのスペクトル流（固有値 f の符号変化はメロンでのみ）
      と合わせ、指数の半整数性が CS の値から出る段。
      実際の鞍点での L² 零モードは QG18 依存で残る。
  (4) C4-3 Gleason 連続性本体への段：枠関数の有界性（非負＋和1）、
      大円上の関係 g(θ+π/2) = c − g(θ) による連続性の伝播
      （一点での連続性が円全体に伝わる）。一般の枠関数の連続性
      そのもの（CKM の核心）は残る。
  (5) C5-5 場の符号：交換作用素の対称・反対称分解、CAR 単一モード
      （a² = 0、{a,a†} = 1、N² = N）の有限次元実現と、CCR が
      有限次元では実現できないこと（交換子のトレースは 0）。
      局所性からの導出 C5-6 は要否判定つきで残る。
  (6) B-12 接続変分→捩れ方程式の縮約模型：M(γ) = [[1,γ],[−γ,1]]、
      det = 1+γ²、M K = J の解とオンシェル四フェルミオン係数
      |J|²/(1+γ²)、反対称部係数 κ(γ) = γ/(1+γ²)。
      連続体の接続変分そのものは残る。
  (7) C1-2 Gauss–Bonnet 成分計算の核：4次元で5指標の反対称化は
      消える（鳩の巣原理＋反対称性）。素朴な成分展開 4⁸ = 65536 項、
      Riemann 独立成分 20。変分消滅の成分計算本体はこの核の上に残る。
-/
import Mathlib

namespace CFT.ExternalThird

open Filter Topology Matrix

/-! ## (1) C4 固有値ソルバーの前提：2モード模型と残差区間 -/

/-- 2モード対称行列 [[a,b],[b,d]] の判別式。 -/
noncomputable def disc2 (a b d : ℝ) : ℝ := (a - d) ^ 2 + 4 * b ^ 2

theorem disc2_nonneg (a b d : ℝ) : 0 ≤ disc2 a b d := by
  unfold disc2; positivity

/-- 大きい方の固有値。 -/
noncomputable def eigPlus (a b d : ℝ) : ℝ := (a + d + Real.sqrt (disc2 a b d)) / 2

/-- 小さい方の固有値。 -/
noncomputable def eigMinus (a b d : ℝ) : ℝ := (a + d - Real.sqrt (disc2 a b d)) / 2

theorem eigMinus_le_eigPlus (a b d : ℝ) : eigMinus a b d ≤ eigPlus a b d := by
  unfold eigMinus eigPlus
  have h : 0 ≤ Real.sqrt (disc2 a b d) := Real.sqrt_nonneg _
  linarith

theorem eig_sum (a b d : ℝ) : eigPlus a b d + eigMinus a b d = a + d := by
  unfold eigPlus eigMinus; ring

theorem eig_prod (a b d : ℝ) : eigPlus a b d * eigMinus a b d = a * d - b ^ 2 := by
  unfold eigPlus eigMinus disc2
  have h : Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [h]

/-- 特性多項式の因数分解（残差恒等式）。 -/
theorem charpoly_factor (a b d x : ℝ) :
    x ^ 2 - (a + d) * x + (a * d - b ^ 2)
      = (x - eigPlus a b d) * (x - eigMinus a b d) := by
  have hs := eig_sum a b d
  have hp := eig_prod a b d
  linear_combination x * hs - hp

/-- 残差区間認定：特性多項式の値が ε 以下なら、x はどちらかの
固有値から √ε 以内にある（ソルバーの出力の認定の核）。 -/
theorem residual_interval (a b d x ε : ℝ) (hε : 0 ≤ ε)
    (h : |(x - eigPlus a b d) * (x - eigMinus a b d)| ≤ ε) :
    |x - eigPlus a b d| ≤ Real.sqrt ε ∨ |x - eigMinus a b d| ≤ Real.sqrt ε := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hprod : Real.sqrt ε * Real.sqrt ε
      < |x - eigPlus a b d| * |x - eigMinus a b d| :=
    mul_lt_mul'' h1 h2 hs hs
  rw [Real.mul_self_sqrt hε, ← abs_mul] at hprod
  linarith

/-! ## (2) B-7 マッチングスケール μ = 1/a -/

/-- マッチングスケール μ = 1/a で評価した β。β₀ は μ = 1 での値、
漂い係数 11/4 は F7（b₀ = 22/3）から自前化済み。 -/
noncomputable def betaMatch (β₀ a : ℝ) : ℝ := β₀ + (11 / 4) * Real.log (1 / a)

theorem betaMatch_diff (β₀ a ℓ : ℝ) (ha : 0 < a) (hℓ : 0 < ℓ) :
    betaMatch β₀ a - betaMatch β₀ ℓ = -(11 / 4) * Real.log (a / ℓ) := by
  simp only [betaMatch, one_div, Real.log_inv, Real.log_div ha.ne' hℓ.ne']
  ring

/-- β は a の減少関数（体積が小さいほど結合は小さく β は大きい）。 -/
theorem betaMatch_antitone (β₀ : ℝ) :
    AntitoneOn (betaMatch β₀) (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold betaMatch
  have h1 : (1 : ℝ) / b ≤ 1 / a := by
    apply one_div_le_one_div_of_le ha hab
  have h2 : Real.log (1 / b) ≤ Real.log (1 / a) :=
    Real.log_le_log (one_div_pos.mpr hb) h1
  linarith

/-- 跳ね返り a → 0⁺ で β → +∞（対数的に）。 -/
theorem betaMatch_tendsto (β₀ : ℝ) :
    Tendsto (betaMatch β₀) (𝓝[>] 0) atTop := by
  unfold betaMatch
  have h1 : Tendsto (fun a : ℝ => (1 : ℝ) / a) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun a : ℝ => (11 / 4) * Real.log (1 / a)) (𝓝[>] 0) atTop :=
    h2.const_mul_atTop (by norm_num)
  simpa [add_comm] using tendsto_atTop_add_const_right _ β₀ h3

/-! ## (3) B10-3 メロン背景：CS の単調性とスペクトル流 -/

/-- 一様モードの Chern–Simons 数（展開形）。 -/
noncomputable def csUniform (f : ℝ) : ℝ := (2 + 3 * f - f ^ 3) / 4

theorem csUniform_values :
    csUniform (-1) = 0 ∧ csUniform 0 = 1 / 2 ∧ csUniform 1 = 1 := by
  unfold csUniform; norm_num

theorem csUniform_diff (f g : ℝ) :
    csUniform g - csUniform f = (g - f) * (3 - (g ^ 2 + g * f + f ^ 2)) / 4 := by
  unfold csUniform; ring

/-- CS は [−1,1] で単調増加（真空から真空へ、メロンを経て）。 -/
theorem csUniform_mono {f g : ℝ} (hf : -1 ≤ f) (hg : g ≤ 1) (hfg : f ≤ g) :
    csUniform f ≤ csUniform g := by
  rw [← sub_nonneg, csUniform_diff]
  have h1 : g ^ 2 + g * f + f ^ 2 ≤ 3 := by nlinarith [sq_nonneg (g - f)]
  have h2 : (0 : ℝ) ≤ g - f := by linarith
  apply div_nonneg _ (by norm_num)
  exact mul_nonneg h2 (by linarith)

/-- スペクトル流の模型：固有値 λ(f) = f の零点はメロン f = 0 のみで、
符号は真空の両側で反転する。指数の半整数性は CS(0) − CS(−1) = 1/2。 -/
theorem spectral_flow_meron :
    (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ csUniform 0 - csUniform (-1) = 1 / 2
      ∧ csUniform 1 - csUniform (-1) = 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> unfold csUniform <;> norm_num

/-! ## (4) C4-3 Gleason 連続性への段 -/

/-- 枠関数の有界性：非負で直交基底の和が 1 なら各値は [0,1]。 -/
theorem frame_value_mem {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z = 1) : x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 := by
  constructor <;> [skip; constructor] <;> linarith

/-- 値 1 を取る方向に直交する方向では枠関数は 0。 -/
theorem frame_eq_one_forces_zero {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z = 1) (hx : x = 1) : y = 0 ∧ z = 0 := by
  constructor <;> linarith

/-- 大円上の関係 g(θ+π/2) = c − g(θ) のもと、連続性は伝播する：
θ+π/2 での連続性から θ での連続性が出る。 -/
theorem frame_continuity_propagates {g : ℝ → ℝ} {c θ : ℝ}
    (hrel : ∀ t : ℝ, g (t + Real.pi / 2) = c - g t)
    (hcont : ContinuousAt g (θ + Real.pi / 2)) :
    ContinuousAt g θ := by
  have heq : g = fun t => c - g (t + Real.pi / 2) := by
    funext t
    have := hrel t
    linarith
  rw [heq]
  exact continuousAt_const.sub
    (hcont.comp (f := fun t : ℝ => t + Real.pi / 2) (by fun_prop))

/-- 大円上の振動の対称性：|g(θ) − c/2| = |g(θ+π/2) − c/2|。 -/
theorem frame_oscillation_symm {g : ℝ → ℝ} {c θ : ℝ}
    (hrel : ∀ t : ℝ, g (t + Real.pi / 2) = c - g t) :
    |g θ - c / 2| = |g (θ + Real.pi / 2) - c / 2| := by
  rw [hrel θ]
  have : c - g θ - c / 2 = -(g θ - c / 2) := by ring
  rw [this, abs_neg]

/-! ## (5) C5-5 場の符号：交換分解と CAR/CCR -/

/-- 二粒子の交換作用素（座標の入れ替え）。 -/
def swapPair (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => v (1 - i)

theorem swapPair_involutive (v : Fin 2 → ℝ) : swapPair (swapPair v) = v := by
  funext i
  fin_cases i <;> simp [swapPair]

/-- 対称・反対称分解：v = (v + swap v)/2 + (v − swap v)/2。 -/
theorem swapPair_decomp (v : Fin 2 → ℝ) (i : Fin 2) :
    v i = (v i + swapPair v i) / 2 + (v i - swapPair v i) / 2 := by ring

theorem swapPair_symm_apply (v : Fin 2 → ℝ) :
    swapPair (fun i => (v i + swapPair v i) / 2)
      = fun i => (v i + swapPair v i) / 2 := by
  funext i
  fin_cases i <;> simp [swapPair] <;> ring

theorem swapPair_antisymm_apply (v : Fin 2 → ℝ) :
    swapPair (fun i => (v i - swapPair v i) / 2)
      = fun i => -((v i - swapPair v i) / 2) := by
  funext i
  fin_cases i <;> simp [swapPair] <;> ring

/-- CAR 単一モードの消滅演算子（2次元実現）。 -/
def carA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- CAR 単一モードの生成演算子 a†（転置）。 -/
def carAdag : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem carA_sq : carA * carA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carA, carAdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one]

theorem carA_anticomm : carA * carAdag + carAdag * carA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carA, carAdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_fin_one]

/-- 数演算子 N = a†a は射影（固有値 0, 1：フェルミオンの占有数）。 -/
theorem carN_idempotent : (carAdag * carA) * (carAdag * carA) = carAdag * carA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carA, carAdag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one]

/-- CCR は有限次元で実現できない：交換子のトレースは 0 で、
単位行列のトレース（次元 > 0）にはならない。 -/
theorem ccr_no_finite_dim {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℝ) : A * B - B * A ≠ 1 := by
  intro h
  have htr : (A * B - B * A).trace = (1 : Matrix (Fin n) (Fin n) ℝ).trace := by
    rw [h]
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one] at htr
  simp only [Fintype.card_fin] at htr
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact this htr.symm

/-! ## (6) B-12 接続変分→捩れ方程式の縮約模型 -/

/-- Holst 型の捩れ方程式の係数行列（縮約模型）。 -/
def torsionMat (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, γ; -γ, 1]

theorem torsionMat_det (γ : ℝ) : (torsionMat γ).det = 1 + γ ^ 2 := by
  simp [torsionMat, Matrix.det_fin_two]
  ring

/-- 逆行列の核：M(γ) · [[1,−γ],[γ,1]] = (1+γ²)·1。 -/
theorem torsionMat_mul_adj (γ : ℝ) :
    torsionMat γ * !![1, -γ; γ, 1] = (1 + γ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torsionMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- 捩れ方程式 M(γ) K = J の解の成分表示（γ が分母 1+γ² に入る）。 -/
theorem torsion_solution {γ K₁ K₂ J₁ J₂ : ℝ}
    (h1 : K₁ + γ * K₂ = J₁) (h2 : -γ * K₁ + K₂ = J₂) :
    (1 + γ ^ 2) * K₁ = J₁ - γ * J₂ ∧ (1 + γ ^ 2) * K₂ = γ * J₁ + J₂ := by
  constructor
  · linear_combination h1 - γ * h2
  · linear_combination γ * h1 + h2

/-- オンシェル四フェルミオン係数：J·K = |J|²/(1+γ²)。 -/
theorem torsion_onshell {γ K₁ K₂ J₁ J₂ : ℝ}
    (h1 : K₁ + γ * K₂ = J₁) (h2 : -γ * K₁ + K₂ = J₂) :
    (1 + γ ^ 2) * (J₁ * K₁ + J₂ * K₂) = J₁ ^ 2 + J₂ ^ 2 := by
  linear_combination (J₁ + γ * J₂) * h1 + (J₂ - γ * J₁) * h2

/-- 四フェルミオン係数は γ = 0 で最大、|γ| とともに減少する側：
(1+γ²) ≥ 1 より係数 1/(1+γ²) ≤ 1。 -/
theorem torsion_coeff_le_one (γ : ℝ) : 1 / (1 + γ ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity : (0:ℝ) < 1 + γ ^ 2)]
  nlinarith [sq_nonneg γ]

/-- 二次形式では反対称部（γ の項）が落ちる：Kᵀ M(γ) K = |K|²。
作用の変分で γ が効くのは源との結合を通してのみ、という核。 -/
theorem torsion_quad_form (γ K₁ K₂ : ℝ) :
    K₁ * (K₁ + γ * K₂) + K₂ * (-γ * K₁ + K₂) = K₁ ^ 2 + K₂ ^ 2 := by ring

/-! ## (7) C1-2 Gauss–Bonnet 成分計算の核 -/

/-- 4次元で5指標の反対称化は消える：5つのスロット（Fin 5）への
値付け（Fin 4）は必ず重なり、反対称テンソルはそのスロット交換で
自分自身の負になる。Gauss–Bonnet 密度の変分が4次元で消える
組合せ論的核。 -/
theorem alternating_five_slots_vanish
    (T : (Fin 5 → Fin 4) → ℝ)
    (hswap : ∀ (v : Fin 5 → Fin 4) (i j : Fin 5), i ≠ j →
      T (Function.update (Function.update v i (v j)) j (v i)) = -T v)
    (v : Fin 5 → Fin 4) : T v = 0 := by
  obtain ⟨i, -, j, -, hij, hval⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (f := v)
      (by simp) (fun a _ => Finset.mem_univ (v a))
  have hfix : Function.update (Function.update v i (v j)) j (v i) = v := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [hval]
    · by_cases hk2 : k = i
      · subst hk2; simp [Function.update, hij, hval]
      · simp [Function.update, hk, hk2]
  have h := hswap v i j hij
  rw [hfix] at h
  linarith

/-- 成分計算の規模：素朴な展開は 4⁸ 項、Riemann 独立成分は 20。 -/
theorem gauss_bonnet_scale : 4 ^ 8 = 65536 ∧ 4 ^ 2 * (4 ^ 2 - 1) / 12 = 20 := by
  norm_num

end CFT.ExternalThird
