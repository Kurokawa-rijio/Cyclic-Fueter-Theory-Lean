/-
  F2 第2段（2026-11-25、計画の段4）：一般の N モードの Jordan–Wigner

  F2 第1段（`F2DiracQuantization`）は 1 モードの CAR と 2 モードの Jordan–Wigner
  （クロネッカー積）まで。この段では任意の N モードで、フェルミオンの
  正準反交換関係（CAR）を満たす演算子を作る。

  * 配位：m : Fin N → Bool（モード k が占有なら m k = true）。
    状態は配位の上の関数 ψ : (Fin N → Bool) → R（基底 |m⟩ は配位の指示関数）。
  * Jordan–Wigner の符号：s_k(m) = ∏_{j<k} (−1)^{m_j}（k より前の占有数の偶奇）。
  * 消滅 (b_k ψ)(m) = [m_k = 0]·s_k(m)·ψ(m で k を占有にしたもの)
    生成 (b_k† ψ)(m) = [m_k = 1]·s_k(m)·ψ(m で k を空にしたもの)
    （基底で b_k|m⟩ = s_k(m)|m − e_k⟩（m_k = 1 のとき）、b_k†|m⟩ = s_k(m)|m + e_k⟩
      （m_k = 0 のとき）。二つは標準内積について互いに随伴）
  * 証明する CAR（全ての ψ と配位 m で）：
        {b_i, b_j†} = δ_ij、{b_i, b_j} = 0、{b_i†, b_j†} = 0
    鍵は符号の二つの性質：
      - k ≤ i なら s_k は m_i を変えても不変（`sign_update_ge`）
      - i < k なら m_i を 0 から 1 にすると s_k の符号が反転（`sign_update_lt`）
  * 数演算子 b_k† b_k は配位 m の上で m_k（`number_op`）。
    ディラック場のハミルトニアン H = Σ ω_k (b_k† b_k − ½) の固有値
    Σ ω_k (m_k − ½)（`ham_eigen`）。真空のエネルギー −½Σω_k。
-/
import Mathlib

namespace CFT.F2JW

variable {N : ℕ} {R : Type*} [CommRing R]

/-- 配位（占有数の並び） -/
abbrev Cfg (N : ℕ) := Fin N → Bool

/-- 占有なら −1、空なら +1 -/
def sgnF (b : Bool) : R := if b then -1 else 1

/-- Jordan–Wigner の符号 s_k(m) = ∏_{j<k} (−1)^{m_j} -/
def jwSign (k : Fin N) (m : Cfg N) : R :=
  ∏ j ∈ Finset.univ.filter (fun j => j < k), sgnF (m j)

/-- 消滅演算子 b_k -/
def ann (k : Fin N) (ψ : Cfg N → R) : Cfg N → R :=
  fun m => if m k = false then jwSign k m * ψ (Function.update m k true) else 0

/-- 生成演算子 b_k† -/
def cre (k : Fin N) (ψ : Cfg N → R) : Cfg N → R :=
  fun m => if m k = true then jwSign k m * ψ (Function.update m k false) else 0

/-! ### 符号の性質 -/

/-- 【JW-1】(−1)^b の二乗は 1 -/
theorem sgnF_mul_self (b : Bool) : sgnF (R := R) b * sgnF b = 1 := by
  cases b <;> simp [sgnF]

/-- 【JW-2】s_k(m)² = 1 -/
theorem jwSign_mul_self (k : Fin N) (m : Cfg N) : jwSign (R := R) k m * jwSign k m = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => sgnF_mul_self _)

/-- 【JW-3】k ≤ i なら s_k は m_i によらない -/
theorem sign_update_ge {k i : Fin N} (h : k ≤ i) (m : Cfg N) (b : Bool) :
    jwSign (R := R) k (Function.update m i b) = jwSign k m := by
  unfold jwSign
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hjk : j < k := (Finset.mem_filter.mp hj).2
  have hji : j ≠ i := ne_of_lt (lt_of_lt_of_le hjk h)
  rw [Function.update_noteq hji]

/-- 【JW-4】i < k なら m_i を 1 にした符号は 0 にした符号の −1 倍 -/
theorem sign_update_lt {i k : Fin N} (h : i < k) (m : Cfg N) :
    jwSign (R := R) k (Function.update m i true) = - jwSign k (Function.update m i false) := by
  unfold jwSign
  have hi : i ∈ Finset.univ.filter (fun j => j < k) := by simp [h]
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have hrest : ∏ j ∈ (Finset.univ.filter (fun j => j < k)).erase i,
        sgnF (R := R) (Function.update m i true j)
      = ∏ j ∈ (Finset.univ.filter (fun j => j < k)).erase i,
        sgnF (R := R) (Function.update m i false j) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Function.update_noteq hji, Function.update_noteq hji]
  rw [hrest]
  simp [sgnF]

/-- m_k = b なら m を k で b に更新しても m のまま -/
theorem update_self_of_eq {m : Cfg N} {k : Fin N} {b : Bool} (h : m k = b) :
    Function.update m k b = m := by
  rw [← h]; exact Function.update_eq_self k m

/-! ### 正準反交換関係 -/

/-- 【JW-5】{b_k, b_k†} = 1 -/
theorem anticomm_self (k : Fin N) (ψ : Cfg N → R) (m : Cfg N) :
    ann k (cre k ψ) m + cre k (ann k ψ) m = ψ m := by
  have hge : ∀ b : Bool, jwSign (R := R) k (Function.update m k b) = jwSign k m :=
    fun b => sign_update_ge (le_refl k) m b
  cases hm : m k with
  | false =>
    have hu : Function.update m k false = m := update_self_of_eq hm
    simp [ann, cre, hm, hge, Function.update_idem, hu, ← mul_assoc, jwSign_mul_self]
  | true =>
    have hu : Function.update m k true = m := update_self_of_eq hm
    simp [ann, cre, hm, hge, Function.update_idem, hu, ← mul_assoc, jwSign_mul_self]

/-- 【JW-6】i ≠ j なら {b_i, b_j†} = 0 -/
theorem anticomm_ne {i j : Fin N} (h : i ≠ j) (ψ : Cfg N → R) (m : Cfg N) :
    ann i (cre j ψ) m + cre j (ann i ψ) m = 0 := by
  have hji : j ≠ i := Ne.symm h
  simp only [ann, cre, Function.update_noteq hji, Function.update_noteq h]
  rw [Function.update_comm h true false m]
  by_cases hmi : m i = false <;> by_cases hmj : m j = true
  · simp only [if_pos hmi, if_pos hmj]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [sign_update_lt hlt m, update_self_of_eq hmi, sign_update_ge (le_of_lt hlt) m false]
      ring
    · rw [sign_update_ge (le_of_lt hgt) m true]
      have e := sign_update_lt (R := R) hgt m
      rw [update_self_of_eq hmj] at e
      rw [show jwSign (R := R) i (Function.update m j false) = - jwSign i m by
        rw [e]; ring]
      ring
  · simp only [if_neg hmj, mul_zero, ite_self, add_zero]
  · simp only [if_neg hmi, mul_zero, ite_self, zero_add]
  · simp only [if_neg hmi, if_neg hmj, mul_zero, ite_self, add_zero]

/-- 【JW-7】b_k² = 0 -/
theorem ann_sq (k : Fin N) (ψ : Cfg N → R) (m : Cfg N) : ann k (ann k ψ) m = 0 := by
  simp [ann]

/-- 【JW-8】(b_k†)² = 0 -/
theorem cre_sq (k : Fin N) (ψ : Cfg N → R) (m : Cfg N) : cre k (cre k ψ) m = 0 := by
  simp [cre]

/-- 【JW-9】i ≠ j なら {b_i, b_j} = 0 -/
theorem ann_anticomm_ne {i j : Fin N} (h : i ≠ j) (ψ : Cfg N → R) (m : Cfg N) :
    ann i (ann j ψ) m + ann j (ann i ψ) m = 0 := by
  have hji : j ≠ i := Ne.symm h
  simp only [ann, Function.update_noteq hji, Function.update_noteq h]
  rw [Function.update_comm h true true m]
  by_cases hmi : m i = false <;> by_cases hmj : m j = false
  · simp only [if_pos hmi, if_pos hmj]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [sign_update_lt hlt m, update_self_of_eq hmi, sign_update_ge (le_of_lt hlt) m true]
      ring
    · rw [sign_update_ge (le_of_lt hgt) m true, sign_update_lt hgt m, update_self_of_eq hmj]
      ring
  · simp only [if_neg hmj, mul_zero, ite_self, add_zero]
  · simp only [if_neg hmi, mul_zero, ite_self, zero_add]
  · simp only [if_neg hmi, if_neg hmj, mul_zero, ite_self, add_zero]

/-- 【JW-10】i ≠ j なら {b_i†, b_j†} = 0 -/
theorem cre_anticomm_ne {i j : Fin N} (h : i ≠ j) (ψ : Cfg N → R) (m : Cfg N) :
    cre i (cre j ψ) m + cre j (cre i ψ) m = 0 := by
  have hji : j ≠ i := Ne.symm h
  simp only [cre, Function.update_noteq hji, Function.update_noteq h]
  rw [Function.update_comm h false false m]
  by_cases hmi : m i = true <;> by_cases hmj : m j = true
  · simp only [if_pos hmi, if_pos hmj]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have e := sign_update_lt (R := R) hlt m
      rw [update_self_of_eq hmi] at e
      rw [show jwSign (R := R) j (Function.update m i false) = - jwSign j m by
        rw [e]; ring, sign_update_ge (le_of_lt hlt) m false]
      ring
    · have e := sign_update_lt (R := R) hgt m
      rw [update_self_of_eq hmj] at e
      rw [sign_update_ge (le_of_lt hgt) m false,
        show jwSign (R := R) i (Function.update m j false) = - jwSign i m by
        rw [e]; ring]
      ring
  · simp only [if_neg hmj, mul_zero, ite_self, add_zero]
  · simp only [if_neg hmi, mul_zero, ite_self, zero_add]
  · simp only [if_neg hmi, if_neg hmj, mul_zero, ite_self, add_zero]

/-! ### 数演算子とハミルトニアン -/

/-- 【JW-11】数演算子：(b_k† b_k ψ)(m) = m_k·ψ(m) -/
theorem number_op (k : Fin N) (ψ : Cfg N → R) (m : Cfg N) :
    cre k (ann k ψ) m = if m k = true then ψ m else 0 := by
  have hge : ∀ b : Bool, jwSign (R := R) k (Function.update m k b) = jwSign k m :=
    fun b => sign_update_ge (le_refl k) m b
  cases hm : m k with
  | false => simp [cre, hm]
  | true =>
    have hu : Function.update m k true = m := update_self_of_eq hm
    simp [cre, ann, hm, hge, Function.update_idem, hu, ← mul_assoc, jwSign_mul_self]

/-- ディラック場のハミルトニアン H = Σ_k ω_k (b_k† b_k − ½)（正負エネルギーの扱いは
    F2 第1段と同じ：ここでは粒子のモードだけ） -/
def ham (ω : Fin N → R) (half : R) (ψ : Cfg N → R) : Cfg N → R :=
  fun m => ∑ k, ω k * (cre k (ann k ψ) m - half * ψ m)

/-- 【JW-12】H の固有値：(Hψ)(m) = (Σ_k ω_k([m_k] − ½))·ψ(m) -/
theorem ham_eigen (ω : Fin N → R) (half : R) (ψ : Cfg N → R) (m : Cfg N) :
    ham ω half ψ m = (∑ k, ω k * ((if m k = true then 1 else 0) - half)) * ψ m := by
  simp only [ham]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [number_op]
  split_ifs <;> ring

/-- 【JW-13】真空（全て空）のエネルギー：−half·Σ ω_k -/
theorem ham_vacuum (ω : Fin N → R) (half : R) (ψ : Cfg N → R) :
    ham ω half ψ (fun _ => false) = (∑ k, ω k * (- half)) * ψ (fun _ => false) := by
  rw [ham_eigen]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp

end CFT.F2JW
