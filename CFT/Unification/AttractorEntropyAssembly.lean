/-
  アトラクターとエントロピー関数の組立て

  Einstein–ディラトン–Maxwell（結合 a = 1）の近地平線
  ds² = v₁(−r²dt² + dr²/r²) + v₂ dΩ²、F_rt = e、
  F_θφ = p sinθ、ディラトン φ = u（定数）、w = e^{−2u} に
  対するエントロピー関数 ℰ = 2π(qe − f) について、臨界点の
  特徴付け・臨界値・有効ポテンシャルの最小性・磁荷だけでは
  臨界点がないことを一つの定理に束ねる。近地平線の運動
  方程式とエントロピー関数の臨界点の同値、および臨界値と
  Wald エントロピーの同定は、述語パラメータと等式の形で
  仮定として明示する。
-/
import CFT.Unification.EntropyFunctionCritical

open Real

namespace CFT

/-- 種類：組立て定理（エントロピー関数の臨界点の特徴付けと
    同定仮定の合成）。
    強さ：運動方程式と臨界点の同値、臨界値と Wald エントロピー
    の同定は仮定として明示し、結論には含めない。作用の切り詰め
    の無矛盾性も同定仮定の側に含まれる。臨界点の特徴付け、
    臨界値、有効ポテンシャルの最小性、磁荷だけでは臨界点が
    ないことは `CFT.EntropyFunctionCritical` の定理による。
    仮定：0 < p、0 < q、0 < v1、0 < v2、0 < w。述語
    NearHorizonEOM は近地平線の運動方程式を表し、v1, v2, w > 0
    の範囲でエントロピー関数の四つの偏微分の消去と同値である
    （hEOM）。S_W は Wald エントロピーの値で、点
    (p, q, v1, v2, e, w) におけるエントロピー関数の値に等しい
    （hWald）。
    結論：運動方程式 ⇔ アトラクターの値 v₁ = v₂ = 2pq、e = p、
    w = q/p。運動方程式が成り立てば ℰ = 2πpq、S_W = 2πpq、
    有効ポテンシャル V(w) = wp² + q²/w は w で最小値 v₂ を
    取る。磁荷だけ（電荷 0）では運動方程式をみたす点はない。 -/
theorem attractor_entropy_assembly
    (NearHorizonEOM : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hEOM : ∀ p q v1 v2 e w : ℝ, 0 < v1 → 0 < v2 → 0 < w →
      (NearHorizonEOM p q v1 v2 e w
        ↔ (HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w)
              0 e
            ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w)
              0 v1
            ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w)
              0 v2
            ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x)
              0 w)))
    (p q v1 v2 e w : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h1 : 0 < v1) (h2 : 0 < v2) (hw : 0 < w)
    (S_W : ℝ)
    (hWald : S_W = CFT.StringAttractor.entropyD p q v1 v2 e w) :
    (NearHorizonEOM p q v1 v2 e w
        ↔ (v1 = 2 * p * q ∧ v2 = 2 * p * q ∧ e = p ∧ w = q / p))
      ∧ (NearHorizonEOM p q v1 v2 e w
        → CFT.StringAttractor.entropyD p q v1 v2 e w = 2 * π * p * q
          ∧ S_W = 2 * π * p * q
          ∧ CFT.StringAttractor.veff p q w = v2
          ∧ ∀ w' : ℝ, 0 < w' → v2 ≤ CFT.StringAttractor.veff p q w')
      ∧ (∀ v1' v2' e' w' : ℝ, 0 < v1' → 0 < v2' → 0 < w' →
          ¬ NearHorizonEOM p 0 v1' v2' e' w') := by
  have hcrit_iff := CFT.EntropyFunctionCritical.entropy_critical_iff_attractor
    p q v1 v2 e w hp hq h1 h2 hw
  refine ⟨(hEOM p q v1 v2 e w h1 h2 hw).trans hcrit_iff, ?_, ?_⟩
  · intro hE
    have hcrit := (hEOM p q v1 v2 e w h1 h2 hw).mp hE
    obtain ⟨-, -, -, -, hℰ, -, hveff, hmin⟩ :=
      CFT.EntropyFunctionCritical.attractor_from_entropy_critical
        p q v1 v2 e w hp hq h1 h2 hw hcrit
    exact ⟨hℰ, by rw [hWald, hℰ], hveff, hmin⟩
  · intro v1' v2' e' w' hv1 hv2 hw' hE
    have hcrit := (hEOM p 0 v1' v2' e' w' hv1 hv2 hw').mp hE
    exact CFT.EntropyFunctionCritical.no_entropy_critical_magnetic
      p v1' v2' e' w' hp.ne' hv1 hv2 hw' hcrit.1 hcrit.2.2.2

end CFT
