/-
Q3:水素原子 ― Fock の立体射影、第16段(グローバルな C² 性から橋の仮定を導く)

命題帳 Q3 の残りだった「グローバルな C² 性(ContDiff ℝ 2)から橋のすべての
微分可能性の仮定を導く段」を Lean で形式化する。第14段の橋
coordLapAxisym_comp / coordLapAxisym_bridge と第15段の無条件版
coordLapAxisym_bridge_of_clairaut は、f・f_u・f_v の非カリー化版と
各偏微分のスライスの DifferentiableAt を仮定として取っていた。
ここでは一つのグローバルな仮定 ContDiff ℝ 2 (fun q => f q.1 q.2) から
その 9 個の仮定すべてを導き、橋の最終形 coordLapAxisym_bridge_global
(グローバル C² 性のみを仮定)を置く。

* 偏微分は fderiv で表せる(partialU_eq_fderiv / partialV_eq_fderiv、
  第15段の fderiv_apply_eq_partialU / _eq_partialV 経由)。
  fderiv ℝ F の微分可能性は ContDiff.fderiv_right から取る。
* スライスの微分可能性は、直線 s ↦ (s, v)・t ↦ (u, t) への制限と
  DifferentiableAt.comp から取る(第15段の clairaut の証明と同じ形)。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限は引き続き残る。

* 検証(2026-11-25):本段は新しい恒等式を含まない(橋の仮定の導出のみ)。
  sympy による数値・代数照合は不要で、Lean の定理が本体。
  9 個の仮定がグローバル C² 性からちょうど導かれることが定理として
  記録される。
-/
import CFT.Quantum.Q3SphericalLaplacianClairaut

namespace CFT.Q3

/-! ### グローバル C² 性からの基本の導出 -/

/-- グローバル C² 性から、任意の点での ContDiffAt ℝ 2. -/
theorem contDiffAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (p : ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) p :=
  hF.contDiffAt

/-- グローバル C² 性から、任意の点での DifferentiableAt. -/
theorem differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) p :=
  (hF.contDiffAt).differentiableAt (by norm_num)

/-- グローバル C² 性から、u 方向のスライスの微分可能性. -/
theorem sliceU_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun s => f s v) u := by
  have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) :=
    differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun s : ℝ => (s, v)) u :=
    ((hasDerivAt_id u).prod (hasDerivAt_const u v)).differentiableAt
  exact DifferentiableAt.comp (f := fun s => (s, v))
    (g := fun q : ℝ × ℝ => f q.1 q.2) u hFd hline

/-- グローバル C² 性から、v 方向のスライスの微分可能性. -/
theorem sliceV_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun t => f u t) v := by
  have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) :=
    differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun t : ℝ => (u, t)) v :=
    ((hasDerivAt_const v u).prod (hasDerivAt_id v)).differentiableAt
  exact DifferentiableAt.comp (f := fun t => (u, t))
    (g := fun q : ℝ × ℝ => f q.1 q.2) v hFd hline

/-! ### 偏微分の fderiv 表示 -/

/-- partialU は fderiv の (1, 0) への適用. -/
theorem partialU_eq_fderiv (f : ℝ → ℝ → ℝ) (u v : ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) :
    partialU f u v = fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) (1, 0) := by
  have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) :=
    differentiableAt_of_contDiff2 f hF (u, v)
  have hf1 : DifferentiableAt ℝ (fun s => f s v) u :=
    sliceU_differentiableAt_of_contDiff2 f hF u v
  have hf2 : DifferentiableAt ℝ (fun t => f u t) v :=
    sliceV_differentiableAt_of_contDiff2 f hF u v
  exact (fderiv_apply_eq_partialU f (u, v) hFd hf1 hf2).symm

/-- partialV は fderiv の (0, 1) への適用. -/
theorem partialV_eq_fderiv (f : ℝ → ℝ → ℝ) (u v : ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) :
    partialV f u v = fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) (0, 1) := by
  have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (u, v) :=
    differentiableAt_of_contDiff2 f hF (u, v)
  have hf1 : DifferentiableAt ℝ (fun s => f s v) u :=
    sliceU_differentiableAt_of_contDiff2 f hF u v
  have hf2 : DifferentiableAt ℝ (fun t => f u t) v :=
    sliceV_differentiableAt_of_contDiff2 f hF u v
  exact (fderiv_apply_eq_partialV f (u, v) hFd hf1 hf2).symm

/-! ### 偏微分の微分可能性 -/

/-- グローバル C² 性から、partialU を q の関数としての微分可能性. -/
theorem partialU_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => partialU f q.1 q.2) p := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2)) :=
    hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2)) p :=
    (hF1.contDiffAt).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ
      (fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (1, 0)) p :=
    hFd.clm_apply (differentiableAt_const (1, 0))
  have heq : (fun q : ℝ × ℝ => partialU f q.1 q.2)
      = fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (1, 0) := by
    funext q
    exact partialU_eq_fderiv f q.1 q.2 hF
  rw [heq]
  exact hG

/-- グローバル C² 性から、partialV を q の関数としての微分可能性. -/
theorem partialV_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => partialV f q.1 q.2) p := by
  have hF1 : ContDiff ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2)) :=
    hF.fderiv_right (by norm_num)
  have hFd : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2)) p :=
    (hF1.contDiffAt).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ
      (fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (0, 1)) p :=
    hFd.clm_apply (differentiableAt_const (0, 1))
  have heq : (fun q : ℝ × ℝ => partialV f q.1 q.2)
      = fun q => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) q (0, 1) := by
    funext q
    exact partialV_eq_fderiv f q.1 q.2 hF
  rw [heq]
  exact hG

/-- グローバル C² 性から、partialU の u 方向スライスの微分可能性. -/
theorem partialU_sliceU_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun s => partialU f s v) u := by
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => partialU f q.1 q.2) (u, v) :=
    partialU_differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun s : ℝ => (s, v)) u :=
    ((hasDerivAt_id u).prod (hasDerivAt_const u v)).differentiableAt
  exact DifferentiableAt.comp (f := fun s => (s, v))
    (g := fun q : ℝ × ℝ => partialU f q.1 q.2) u hG hline

/-- グローバル C² 性から、partialU の v 方向スライスの微分可能性. -/
theorem partialU_sliceV_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun t => partialU f u t) v := by
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => partialU f q.1 q.2) (u, v) :=
    partialU_differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun t : ℝ => (u, t)) v :=
    ((hasDerivAt_const v u).prod (hasDerivAt_id v)).differentiableAt
  exact DifferentiableAt.comp (f := fun t => (u, t))
    (g := fun q : ℝ × ℝ => partialU f q.1 q.2) v hG hline

/-- グローバル C² 性から、partialV の u 方向スライスの微分可能性. -/
theorem partialV_sliceU_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun s => partialV f s v) u := by
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => partialV f q.1 q.2) (u, v) :=
    partialV_differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun s : ℝ => (s, v)) u :=
    ((hasDerivAt_id u).prod (hasDerivAt_const u v)).differentiableAt
  exact DifferentiableAt.comp (f := fun s => (s, v))
    (g := fun q : ℝ × ℝ => partialV f q.1 q.2) u hG hline

/-- グローバル C² 性から、partialV の v 方向スライスの微分可能性. -/
theorem partialV_sliceV_differentiableAt_of_contDiff2 (f : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (u v : ℝ) :
    DifferentiableAt ℝ (fun t => partialV f u t) v := by
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => partialV f q.1 q.2) (u, v) :=
    partialV_differentiableAt_of_contDiff2 f hF (u, v)
  have hline : DifferentiableAt ℝ (fun t : ℝ => (u, t)) v :=
    ((hasDerivAt_const v u).prod (hasDerivAt_id v)).differentiableAt
  exact DifferentiableAt.comp (f := fun t => (u, t))
    (g := fun q : ℝ × ℝ => partialV f q.1 q.2) v hG hline

/-! ### 橋の最終形 -/

/-- 橋の最終形:グローバルな C² 性だけを仮定して、超球座標の軸対称表示と
    ambient 表示が一致する. -/
theorem coordLapAxisym_bridge_global (f : ℝ → ℝ → ℝ) (χ θ : ℝ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) :
    coordLapAxisym (fun χ θ => f (Real.cos χ) (Real.sin χ * Real.cos θ)) χ θ
      = ambLapAxisym f (Real.cos χ) (Real.sin χ * Real.cos θ) := by
  apply coordLapAxisym_bridge_of_clairaut f χ θ hsin hsinθ
  · exact fun p => differentiableAt_of_contDiff2 f hF p
  · exact fun p => partialU_differentiableAt_of_contDiff2 f hF p
  · exact fun p => partialV_differentiableAt_of_contDiff2 f hF p
  · exact fun u v => sliceU_differentiableAt_of_contDiff2 f hF u v
  · exact fun u v => sliceV_differentiableAt_of_contDiff2 f hF u v
  · exact fun u v => partialU_sliceU_differentiableAt_of_contDiff2 f hF u v
  · exact fun u v => partialU_sliceV_differentiableAt_of_contDiff2 f hF u v
  · exact fun u v => partialV_sliceU_differentiableAt_of_contDiff2 f hF u v
  · exact fun u v => partialV_sliceV_differentiableAt_of_contDiff2 f hF u v
  · exact hF.contDiffAt

end CFT.Q3
