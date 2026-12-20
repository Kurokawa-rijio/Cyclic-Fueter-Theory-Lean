/-
  球対称な EYM の正準形式（G = 1）における拘束の質量の形の組立て。

  計量を h = −N²dt² + Λ²(dx + N^x dt)² と置く正準形式では、拘束は
  H = H_g + H_m、H_x の組であり、物質の密度は
  H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²) である。
  質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) の x 微分のジェット M′ について、
  質量の形の式 M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ は、拘束の線形結合
  (r′/Λ)H + (P_Λ/(rΛ))H_x が消えることと同値である。したがって質量の形の
  式一本だけでは拘束の組そのものとは同値にならず、片方の拘束と合わせ、
  対応する係数が消えないところで、初めて拘束の組と同値になる。
  x によらない場合（r′ = r″ = Λ′ = P_Λ′ = W′ = 0）には H_x が自動的に
  消え、H は首の側の拘束（c = 1/2）の差の 2 倍に一致する。

  ここでの定義は点ごとのジェットの略記であり、正準形式の導出そのものと
  拘束の代数が閉じることは主張に含めない。
-/
import CFT.Unification.CanonicalQuantumFamousAssembly

namespace CFT.XV12CanonicalMass

/-- 質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) の x 微分のジェット M′ の略記。
    関数としての微分ではなく、点ごとのジェットの値である -/
noncomputable def massDerivJet (r r1 r2 L L1 PL PL1 : ℝ) : ℝ :=
  PL * PL1 / r - PL ^ 2 * r1 / (2 * r ^ 2) + r1 / 2 * (1 - r1 ^ 2 / L ^ 2)
    - r * r1 * r2 / L ^ 2 + r * r1 ^ 2 * L1 / L ^ 3

/-- ハミルトニアン拘束の重力の部分
    H_g = −P_r P_Λ/r + ΛP_Λ²/(2r²) + r r″/Λ − r r′Λ′/Λ² + r′²/(2Λ) − Λ/2
    の略記 -/
noncomputable def gravHamiltonianJet (r r1 r2 L L1 PL Pr : ℝ) : ℝ :=
  -Pr * PL / r + L * PL ^ 2 / (2 * r ^ 2) + r * r2 / L
    - r * r1 * L1 / L ^ 2 + r1 ^ 2 / (2 * L) - L / 2

/-- 物質のハミルトニアン密度
    H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²) の略記 -/
noncomputable def matterHamiltonianJet (r L PW W W1 l : ℝ) : ℝ :=
  PW ^ 2 / (4 * l ^ 2 * L) + l ^ 2 * W1 ^ 2 / L
    + l ^ 2 * L * (1 - W ^ 2) ^ 2 / (2 * r ^ 2)

/-- 運動量拘束 H_x = P_r r′ − ΛP_Λ′ + P_W W′ の略記 -/
noncomputable def momentumConstraintJet (r1 L PL1 Pr PW W1 : ℝ) : ℝ :=
  (Pr * r1 - L * PL1) + PW * W1

/-- 首の側の拘束の差
    −P_Λ P_r/(2r) + ΛP_Λ²/(4r²) + P_W²/(8ℓ²Λ)
      − (1/2)²Λ(1 − ℓ²(1 − W²)²/r²)
    の略記。ここでは a = Λ、p_a = P_Λ、c = 1/2 と置いた形である -/
noncomputable def neckConstraintJet (r L PL Pr PW W l : ℝ) : ℝ :=
  -PL * Pr / (2 * r) + L * PL ^ 2 / (4 * r ^ 2) + PW ^ 2 / (8 * l ^ 2 * L)
    - (1 / 2) ^ 2 * L * (1 - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)

/-- 種類：組立て定理（XV.12、明示した物質の密度での質量の形）。
    強さ：点ごとのジェットの同値。物質の密度を
    H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²) と明示した形であり、
    質量の形の式が述べるのは拘束の線形結合が消えることだけである。
    正準形式の導出と拘束の代数が閉じることは主張の外。
    仮定：r ≠ 0、Λ ≠ 0。
    結論：M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ であることと、
    (r′/Λ)(H_g + H_m) + (P_Λ/(rΛ))H_x = 0 であることは同値 -/
theorem xv12_explicit_matter_mass_eq_iff_combination
    (r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ) (hr : r ≠ 0) (hL : L ≠ 0) :
    (massDerivJet r r1 r2 L L1 PL PL1
      = (r1 / L) * matterHamiltonianJet r L PW W W1 l
        + (PL / (r * L)) * (PW * W1))
    ↔ (r1 / L) * (gravHamiltonianJet r r1 r2 L L1 PL Pr
          + matterHamiltonianJet r L PW W W1 l)
        + (PL / (r * L)) * momentumConstraintJet r1 L PL1 Pr PW W1 = 0 := by
  unfold massDerivJet gravHamiltonianJet matterHamiltonianJet
    momentumConstraintJet
  exact CFT.CanonicalQuantumFamous.xv12_mass_eq_iff_combination
    r r1 r2 L L1 PL PL1 Pr _ PW W1 hr hL

/-- 種類：組立て定理（XV.12、拘束の組と質量の形＋運動量拘束の同値）。
    強さ：r′ ≠ 0 のところでは、拘束の組 H = 0 かつ H_x = 0 は、質量の形の
    式と H_x = 0 の組と同値である。質量の形の式一本との同値ではなく、
    r′ = 0 のところではこの言い換えは成り立たない。
    仮定：r ≠ 0、Λ ≠ 0、r′ ≠ 0。物質の密度は明示した H_m。
    結論：(H_g + H_m = 0 ∧ H_x = 0) ↔ (質量の形の式 ∧ H_x = 0) -/
theorem xv12_constraints_iff_mass_eq_and_momentum
    (r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hr1 : r1 ≠ 0) :
    ((gravHamiltonianJet r r1 r2 L L1 PL Pr
        + matterHamiltonianJet r L PW W W1 l = 0)
      ∧ momentumConstraintJet r1 L PL1 Pr PW W1 = 0)
    ↔ ((massDerivJet r r1 r2 L L1 PL PL1
          = (r1 / L) * matterHamiltonianJet r L PW W W1 l
            + (PL / (r * L)) * (PW * W1))
        ∧ momentumConstraintJet r1 L PL1 Pr PW W1 = 0) := by
  have key := xv12_explicit_matter_mass_eq_iff_combination
    r r1 r2 L L1 PL PL1 Pr PW W W1 l hr hL
  constructor
  · intro h
    refine ⟨key.mpr ?_, h.2⟩
    rw [h.1, h.2]
    simp
  · intro h
    refine ⟨?_, h.2⟩
    have rec := CFT.CanonicalQuantumFamous.xv12_H_of_mass_eq_Hx
      r r1 r2 L L1 PL PL1 Pr _ PW W1 hr hL hr1
      (by simpa only [massDerivJet, matterHamiltonianJet] using h.1)
      (by simpa only [momentumConstraintJet] using h.2)
    unfold gravHamiltonianJet matterHamiltonianJet
    exact rec

/-- 種類：組立て定理（XV.12、拘束の組と質量の形＋ハミルトニアン拘束の同値）。
    強さ：P_Λ ≠ 0 のところでは、拘束の組 H = 0 かつ H_x = 0 は、質量の形の
    式と H = 0 の組と同値である。質量の形の式一本との同値ではなく、
    P_Λ = 0 のところではこの言い換えは成り立たない。
    仮定：r ≠ 0、Λ ≠ 0、P_Λ ≠ 0。物質の密度は明示した H_m。
    結論：(H_g + H_m = 0 ∧ H_x = 0) ↔ (質量の形の式 ∧ H_g + H_m = 0) -/
theorem xv12_constraints_iff_mass_eq_and_hamiltonian
    (r r1 r2 L L1 PL PL1 Pr PW W W1 l : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (hPL : PL ≠ 0) :
    ((gravHamiltonianJet r r1 r2 L L1 PL Pr
        + matterHamiltonianJet r L PW W W1 l = 0)
      ∧ momentumConstraintJet r1 L PL1 Pr PW W1 = 0)
    ↔ ((massDerivJet r r1 r2 L L1 PL PL1
          = (r1 / L) * matterHamiltonianJet r L PW W W1 l
            + (PL / (r * L)) * (PW * W1))
        ∧ (gravHamiltonianJet r r1 r2 L L1 PL Pr
            + matterHamiltonianJet r L PW W W1 l = 0)) := by
  have key := xv12_explicit_matter_mass_eq_iff_combination
    r r1 r2 L L1 PL PL1 Pr PW W W1 l hr hL
  constructor
  · intro h
    refine ⟨key.mpr ?_, h.1⟩
    rw [h.1, h.2]
    simp
  · intro h
    refine ⟨h.2, ?_⟩
    have rec := CFT.CanonicalQuantumFamous.xv12_Hx_of_mass_eq_H
      r r1 r2 L L1 PL PL1 Pr _ PW W1 hr hL hPL
      (by simpa only [massDerivJet, matterHamiltonianJet] using h.1)
      (by simpa only [gravHamiltonianJet, matterHamiltonianJet] using h.2)
    unfold momentumConstraintJet
    exact rec

/-- 種類：組立て定理（XV.12、x によらない場合の首の側との一致）。
    強さ：r′ = r″ = Λ′ = P_Λ′ = W′ = 0 と置いた点ごとのジェットの式。
    H は首の側の拘束（a = Λ、p_a = P_Λ、c = 1/2）の差の 2 倍に一致し、
    H_x は自動的に消える。x によらない解が実際に存在することや、
    ミニ超空間の変数への読み替えそのものは主張に含めない。
    仮定：r ≠ 0、Λ ≠ 0、ℓ ≠ 0。
    結論：H_g + H_m（x 微分はすべて 0）= 2·（首の側の拘束の差）かつ
    H_x（x 微分はすべて 0）= 0 -/
theorem xv12_x_independent_neck_match
    (r L PL Pr PW W l : ℝ) (hr : r ≠ 0) (hL : L ≠ 0) (hl : l ≠ 0) :
    (gravHamiltonianJet r 0 0 L 0 PL Pr
        + matterHamiltonianJet r L PW W 0 l
      = 2 * neckConstraintJet r L PL Pr PW W l)
    ∧ momentumConstraintJet 0 L 0 Pr PW 0 = 0 := by
  constructor
  · unfold gravHamiltonianJet matterHamiltonianJet neckConstraintJet
    linear_combination CFT.CAN.can_ks_match L r PL Pr PW W l hL hr hl
  · unfold momentumConstraintJet
    ring

end CFT.XV12CanonicalMass
