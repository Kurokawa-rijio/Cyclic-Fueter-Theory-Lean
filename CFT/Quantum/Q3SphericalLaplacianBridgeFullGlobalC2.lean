/-
Q3:水素原子 ― Fock の立体射影、第22段(グローバルな C² 性から全表示の
橋の仮定を導く)

命題帳 Q3 の残りだった「グローバルな C² 性(ContDiff ℝ 2 f)から橋の
微分可能性の仮定を導く段」の 4 変数・全表示版。第21段の主定理
coordLapFull_eq_ambLapFull は、f 自身とそのスライス、1 階偏微分
partialI f i 自身とそのスライスの DifferentiableAt を仮定として
取っていた。ここでは一つのグローバルな仮定 ContDiff ℝ 2 f から
その 4 個の仮定すべてを導き、橋の最終形 coordLapFull_bridge_global
(グローバル C² 性のみを仮定)を置く。第16段の軸対称版と同じ構成で、
2 変数の (u, v) 直線の代わりに座標方向の直線 t ↦ Function.update p i t
を使う。

* 偏微分は fderiv で表せる(partialI_eq_fderiv、第20段の
  fderiv_apply4 経由)。fderiv ℝ f の微分可能性は ContDiff.fderiv_right
  から取る(第16段と同じ形)。
* スライスの微分可能性は、座標方向の直線への制限と
  DifferentiableAt.comp から取る(第16段と同じ形)。
* 量子 LRL A' から古典 LRL A への対称化極限のうち、−mk r̂ の項を含む
  量子 LRL 全体と古典 LRL(第6・7段)との対応は引き続き残る。

* 検証(2026-11-25):本段は新しい恒等式を含まない(橋の仮定の導出のみ)。
  sympy による数値・代数照合は不要で、Lean の定理が本体。
  4 個の仮定がグローバル C² 性からちょうど導かれることが定理として
  記録される。
-/
import CFT.Quantum.Q3SphericalLaplacianBridgeFullMain

namespace CFT.Q3

/-! ### 座標方向の直線の微分 -/

/-- 座標方向の直線 t ↦ Function.update p i t は、基底ベクトル
    Pi.single i 1 を微分にもつ. -/
theorem hasDerivAt_update_line (p : Fin 4 → ℝ) (i : Fin 4) :
    HasDerivAt (fun t => Function.update p i t)
      (Pi.single i (1 : ℝ) : Fin 4 → ℝ) (p i) := by
  apply hasDerivAt_pi.2
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (p j)
  · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (p i) (p j)

/-! ### グローバル C² 性からの基本の導出 -/

/-- グローバル C² 性から、任意の点での DifferentiableAt. -/
theorem differentiableAt_of_contDiff2_full (f : (Fin 4 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 f) (p : Fin 4 → ℝ) :
    DifferentiableAt ℝ f p :=
  (hF.contDiffAt).differentiableAt (by norm_num)

/-- グローバル C² 性から、座標方向のスライスの微分可能性. -/
theorem slice_update_differentiableAt_of_contDiff2 (f : (Fin 4 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 f) (i : Fin 4) (p : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun t => f (Function.update p i t)) (p i) := by
  have hFd : DifferentiableAt ℝ f p :=
    differentiableAt_of_contDiff2_full f hF p
  have hFd' : DifferentiableAt ℝ f (Function.update p i (p i)) := by
    rw [Function.update_eq_self]
    exact hFd
  have hline : DifferentiableAt ℝ (fun t => Function.update p i t) (p i) :=
    (hasDerivAt_update_line p i).differentiableAt
  exact DifferentiableAt.comp (f := fun t => Function.update p i t)
    (g := f) (p i) hFd' hline

/-! ### 偏微分の fderiv 表示 -/

/-- partialI は fderiv の Pi.single i 1 への適用. -/
theorem partialI_eq_fderiv (f : (Fin 4 → ℝ) → ℝ) (i : Fin 4)
    (p : Fin 4 → ℝ)
    (hF : DifferentiableAt ℝ f p)
    (hFi : ∀ j, DifferentiableAt ℝ (fun t => f (Function.update p j t)) (p j)) :
    partialI f i p
      = fderiv ℝ f p (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
  have h := fderiv_apply4 f p hF hFi (Pi.single i (1 : ℝ) : Fin 4 → ℝ)
  rw [h]
  rw [Finset.sum_eq_single i]
  · simp only [partialI, Pi.single_eq_same, one_mul]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-! ### 偏微分の微分可能性 -/

/-- グローバル C² 性から、partialI を p の関数としての微分可能性. -/
theorem partialI_differentiableAt_of_contDiff2 (f : (Fin 4 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 f) (i : Fin 4) (p : Fin 4 → ℝ) :
    DifferentiableAt ℝ (partialI f i) p := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ f) := hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hF1.contDiffAt).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ
      (fun q => fderiv ℝ f q (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) p :=
    hFd.clm_apply (differentiableAt_const _)
  have heq : (partialI f i)
      = fun q => fderiv ℝ f q (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
    funext q
    exact partialI_eq_fderiv f i q
      (differentiableAt_of_contDiff2_full f hF q)
      (fun j => slice_update_differentiableAt_of_contDiff2 f hF j q)
  rw [heq]
  exact hG

/-- グローバル C² 性から、partialI の座標方向スライスの微分可能性. -/
theorem partialI_slice_differentiableAt_of_contDiff2 (f : (Fin 4 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 f) (i j : Fin 4) (p : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun t => partialI f i (Function.update p j t)) (p j) := by
  have hG : DifferentiableAt ℝ (partialI f i) p :=
    partialI_differentiableAt_of_contDiff2 f hF i p
  have hG' : DifferentiableAt ℝ (partialI f i) (Function.update p j (p j)) := by
    rw [Function.update_eq_self]
    exact hG
  have hline : DifferentiableAt ℝ (fun t => Function.update p j t) (p j) :=
    (hasDerivAt_update_line p j).differentiableAt
  exact DifferentiableAt.comp (f := fun t => Function.update p j t)
    (g := partialI f i) (p j) hG' hline

/-! ### 橋の最終形 -/

/-- 橋の最終形:グローバルな C² 性だけを仮定して、超球座標の全表示と
    ambient 表示が一致する(Clairaut の仮定なし). -/
theorem coordLapFull_bridge_global (f : (Fin 4 → ℝ) → ℝ) (χ θ φ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hF : ContDiff ℝ 2 f) :
    coordLapFull (fun χ θ φ => f (sphCoord χ θ φ)) χ θ φ
      = ambLapFull f (sphCoord χ θ φ) := by
  apply coordLapFull_eq_ambLapFull f χ θ φ hsin hsinθ
  · exact fun p => differentiableAt_of_contDiff2_full f hF p
  · exact fun p i => slice_update_differentiableAt_of_contDiff2 f hF i p
  · exact fun i p => partialI_differentiableAt_of_contDiff2 f hF i p
  · exact fun i p j => partialI_slice_differentiableAt_of_contDiff2 f hF i j p

end CFT.Q3
