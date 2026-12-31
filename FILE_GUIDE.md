# FILE GUIDE — 現在のモジュール一覧

この一覧は `scripts/GenerateFileGuide.py` が現在のモジュール構成から生成する。各行の説明はそのモジュール冒頭のコメントの第1行であり、モジュール自身の主張の要約である。冒頭説明のないモジュールはその旨を明記する。定理数は `theorem` / `lemma` 宣言の字面の数であり、種類分類（定義・計算・部品・主張）ではない。

モジュール総数: 1512（冒頭説明なし: 0）

## Cartan（55 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Cartan/AlignedNoGo.lean` | α-II.6(Z4-E)⊘:整列型の C2 解は存在しない | 2 |
| `CFT/Cartan/BjVanishesOnC2.lean` | α-II.5:まとめ。Bj が C2 枠で 0 になること(Bj_frame)。 | 1 |
| `CFT/Cartan/BochnerKappaSign.lean` | α-II.4:Bochner 恒等式の各点での帰結 | 3 |
| `CFT/Cartan/C2FirstStage.lean` | α-II.4 / II.6 の準備:C2 クラス(Ricci の固有値が三つとも異なり、Ric は Codazzi テンソル、 | 68 |
| `CFT/Cartan/CodazziGeneralSolution.lean` | II.4：Codazzi の方程式と σ₁・σ₂ 一定からなる 1 段目の一次方程式の一般解と、構造式・両立条件。 | 4 |
| `CFT/Cartan/CoefSplitBj.lean` | α-II.5:Bj_frame の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 5 |
| `CFT/Cartan/CoefSplitK0.lean` | α-II.5:K0 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 16 |
| `CFT/Cartan/CoefSplitK1.lean` | α-II.5:K1 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 17 |
| `CFT/Cartan/CoefSplitK2.lean` | α-II.5:K2 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 17 |
| `CFT/Cartan/CoefSplitK3.lean` | α-II.5:K3 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 18 |
| `CFT/Cartan/CoefSplitRow3.lean` | α-II.5:row3 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 18 |
| `CFT/Cartan/CoefSplitRow6.lean` | α-II.5:row6 の係数の分割(Λ = (λ, α, β, γ, η) の多項式の係数と、Λ だけの恒等式)。検証スクリプト が生成 | 18 |
| `CFT/Cartan/FirstStageSolution.lean` | α-II.5:1 段目の解(e₀v, e₁v を e₂v で表す)と単元の補題 | 9 |
| `CFT/Cartan/MovingFrame.lean` | Cartan の動標構(3 次元、正規直交枠)の代数的な形式化 | 7 |
| `CFT/Cartan/RankLowerSemicontinuity.lean` | 階数の下半連続性（小行列式による形）。 | 4 |
| `CFT/Cartan/SecondStageBochnerSign.lean` | II.5 の段 1 の系：Bochner の恒等式 B = 0 から S(λ) ≤ 0（(α, β, γ, η) ≠ 0 なら < 0）。 | 8 |
| `CFT/Cartan/SecondStageChainRule.lean` | II.5（10 の二つめ）：C2 枠を仮定しない連鎖律。 | 45 |
| `CFT/Cartan/SecondStageCompatibility.lean` | α-II.5(Z4-3):2 段目の両立条件(rank C ≤ 2)の Lean による証明 | 0 |
| `CFT/Cartan/SecondStageConditions.lean` | II.5 の段 5：2 段目の両立条件の数え上げ。 | 24 |
| `CFT/Cartan/SecondStageDensity.lean` | II.5 の段 6：実数の上で、B = 0 の一般の点では階数 12。 | 9 |
| `CFT/Cartan/SecondStageEliminant.lean` | II.5・II.4（一般の点を通る C2 枠はない、1）：2 段目の式から E と f を消去した、点 x だけの式。 | 34 |
| `CFT/Cartan/SecondStageExactlyTwo.lean` | II.5（10 の一つめ）：一般の点では、独立な両立条件はちょうど 2 本。 | 19 |
| `CFT/Cartan/SecondStageExceptional.lean` | II.5・II.4：例外の点には、2 段目の式を解く実の点がある。 | 9 |
| `CFT/Cartan/SecondStageExhaust.lean` | II.5（10 の三つめ）：2 階までの条件（下の (a)〜(c)、`SecondStage`）が E を縛る式は、21 本で尽くされる。 | 28 |
| `CFT/Cartan/SecondStageGeneric.lean` | II.5・II.4（一般の点を通る C2 枠はない、2）：実の点では、一般の点で 2 段目の式が解けない。 | 53 |
| `CFT/Cartan/SecondStageHeadline.lean` | II.5 の見出し：C2 枠における 2 段目の両立条件と、係数行列の階数 12（`ii5_headline`）。 | 27 |
| `CFT/Cartan/SecondStageJet.lean` | II.5 の段 1・2a：Bochner の多項式の短い形と、1 段目の解の短い形。 | 2 |
| `CFT/Cartan/SecondStageJetFrame.lean` | II.5 の段 2b：任意の C2 枠で、e_k v と e_k(e_m B) が短い式で書けること。 | 69 |
| `CFT/Cartan/SecondStageJetTorsionA.lean` | II.5 の段 2c：体の上で、交換子 [e_k, e_m]v − Σ_x br_x e_x v を 1 段目の解で書いたもの（`Tw`）と、捩れの式の分子 n_i の関係。 | 7 |
| `CFT/Cartan/SecondStageJetTorsionB.lean` | II.5 の段 2c（続き）：γ、η、λ の行と e₀B の短い式。 | 16 |
| `CFT/Cartan/SecondStageJetTorsionC.lean` | II.5 の段 2c（まとめ）：n_i = (p, q, r の単項式)·Tw と、L0j = e₀B。 | 35 |
| `CFT/Cartan/SecondStageNondegenerate.lean` | II.5（10 の続き）：添字の付けかえと、実の C2 枠が退化しないこと（R が整域で、実の点が R の元を分けるとき。まとめ）。 | 12 |
| `CFT/Cartan/SecondStageProlong.lean` | II.5（10 の続き）：1 段目の式を微分した式と、2 階の条件 `SecondStage` の (a)〜(c) の関係。 | 23 |
| `CFT/Cartan/SecondStageRank12.lean` | α-II.5(Z4-3):2 段目の係数行列の階数 12 を Lean で(以前は 検証スクリプト の sympy の計算) | 2 |
| `CFT/Cartan/SecondStageRank12Near.lean` | 第二段階の係数行列の階数 12 の、零点 x* の近傍への持ち上げ。 | 1 |
| `CFT/Cartan/SecondStageRank12NearBridge.lean` | 選んだ 12 本の行の E の部分と、係数多項式による一次結合表示との一致。 | 24 |
| `CFT/Cartan/SecondStageRank12NearCoeffPropsA.lean` | 係数多項式 c_ij（行 0〜7 の非零成分）の連続性と零点 x* での値。 | 32 |
| `CFT/Cartan/SecondStageRank12NearCoeffPropsB.lean` | 係数多項式 c_ij（行 8〜11 の非零成分）の連続性と零点 x* での値。 | 32 |
| `CFT/Cartan/SecondStageRank12NearCoeffs.lean` | 第二段階の係数行列の階数 12 の近傍への持ち上げに使う定義層。 | 1 |
| `CFT/Cartan/SecondStageRank12NearInjective.lean` | x* の近傍での小行列の単射性と斉次方程式の解の一意性。 | 2 |
| `CFT/Cartan/SecondStageRank12NearMinorC.lean` | 係数多項式による小行列 minorC と選んだ 12 本の行 selRow。 | 15 |
| `CFT/Cartan/SecondStageRank12NearSelRow.lean` | x* の近傍で選んだ 12 本の行がすべて零なら E = 0 であること。 | 1 |
| `CFT/Cartan/SecondStageRank12NearStarForms.lean` | 零点 x* における一次式の系。x* で選んだ 12 本の行がすべて零なら | 4 |
| `CFT/Cartan/SecondStageRankLocus.lean` | II.5 の段 4：係数行列の階数が 12 になる点の、正確な条件。 | 6 |
| `CFT/Cartan/SecondStageSpecial.lean` | II.5（10 の続き）：C2 枠で、固有値がある方向に動かない場合と η = 0 の場合に、実の点で成り立つ式。 | 47 |
| `CFT/Cartan/SecondStageSpecialAlgebra.lean` | II.5（10 の続き）：λ のどれかの方向の微分が消える C2 枠を調べるための、点の値の間の恒等式。 | 8 |
| `CFT/Cartan/SecondStageSystem.lean` | II.5 の段 3（続き）：21 本の式は E について一次で、係数は x だけで決まる（`Sys_affine`）。 | 22 |
| `CFT/Cartan/SecondStageSystemDefs.lean` | II.5 の段 3：2 段目の 21 本の一次方程式 A(x)E + b(x, f) = 0。 | 6 |
| `CFT/Cartan/TorsionLeftKernel.lean` | α-II.5:捩れの行だけの左核 4 本(K0〜K3)の恒等式 | 4 |
| `CFT/Cartan/TorsionRow3.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row3) | 1 |
| `CFT/Cartan/TorsionRow6.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row6) | 1 |
| `CFT/Cartan/TorsionRows0To2.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row0〜row2) | 3 |
| `CFT/Cartan/TorsionRows4To5.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row4、row5) | 2 |
| `CFT/Cartan/TorsionRows7To8.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row7、row8) | 2 |
| `CFT/Cartan/TorsionRows9To11.lean` | α-II.5:2 段目の捩れの式が C2 枠で成り立つこと(row9〜row11) | 3 |

## Foundations（162 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Foundations/AbsContFtc.lean` | 絶対連続な関数と微積分の基本定理（複素数値、1 次元）。Mathlib v4.15.0 には見当たらないので、ここで証明する。 | 9 |
| `CFT/Foundations/AnalysisUpgradeApplications.lean` | 解析的な格上げの応用：切断・変分・誤差評価・尾部評価 | 15 |
| `CFT/Foundations/AnalysisUpgradeCommon.lean` | 解析的極限への格上げに共通する補題 | 13 |
| `CFT/Foundations/Basic.lean` | 命題群 α の Lean 形式化:共通の import | 0 |
| `CFT/Foundations/BerryWignerConnections.lean` | α-I.6 (Y5):Berry 接続と Wigner 接続はゲージ同値でない(Z16 の A_F も含む) | 15 |
| `CFT/Foundations/BerryWignerCurvatureJet.lean` | Berry 接続と Wigner 接続の曲率の閉じた形（ジェットの水準）。 | 2 |
| `CFT/Foundations/BerryWignerGaugeCovarianceSmooth.lean` | 運動量に依存するゲージ変換のもとでの曲率の共役性。 | 9 |
| `CFT/Foundations/BerryWignerGaugeExclusion.lean` | Berry 接続と Wigner 接続の非ゲージ同値性：運動量に依存する | 10 |
| `CFT/Foundations/BerryWignerNotGauge.lean` | I.6 の小命題 (c)：Berry 接続と Wigner 接続はゲージ同値でない（組立て）。 | 2 |
| `CFT/Foundations/BerryWignerSmoothCurvature.lean` | Berry 接続と Wigner 接続を運動量の関数として与えたときの曲率。 | 16 |
| `CFT/Foundations/BianchiSecond.lean` | 命題集 `LEAN_GAP_TREES.md` 13-2(第 2 Bianchi 恒等式)の代数の核 | 4 |
| `CFT/Foundations/CartanEinstein.lean` | 非線形の Einstein 方程式を作用から出す(一階形式、4 次元の正規直交枠) | 13 |
| `CFT/Foundations/CartanTorsionLorentz.lean` | Cartan–Einstein の残り:捩れ、Lorentz 符号、座標との対応 | 9 |
| `CFT/Foundations/CasimirDimensionTrace.lean` | 外部依存 C-16（一般スピン合成の分解存在・重複度）の次元同定 | 14 |
| `CFT/Foundations/CasimirProjectorDecomposition.lean` | 外部依存 C-16（一般スピン合成の分解存在）への段。 | 15 |
| `CFT/Foundations/CasimirTensorHalfDerivation.lean` | 外部依存 C-16（一般スピン合成の分解存在）への段。 | 14 |
| `CFT/Foundations/CayleyFormSplitting.lean` | R⁸ = 𝕆 上の Cayley 4 形式 Φ と、T = *(Φ∧·) の固有値 3、−1 による 2 形式の分け方(命題 O5) | 8 |
| `CFT/Foundations/CharacteristicDependence.lean` | 命題集 `LEAN_GAP_TREES.md` 4-8(データへの連続依存性)の本体:半線形の特性初期値問題 | 3 |
| `CFT/Foundations/CharacteristicGronwall.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7(一意性)の本体の解析部品:特性方向の 2 変数グロンウォール | 4 |
| `CFT/Foundations/CharacteristicUniqueness.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7(一意性)の組み立て 第 1 段:半線形の特性初期値問題の一意性 | 6 |
| `CFT/Foundations/ClaimAssembly.lean` | 台帳項目の組立て定理。 | 20 |
| `CFT/Foundations/ClaimReinforcement.lean` | 台帳の「完（単一）」の突き合わせ（2026-12-16）で、代表定理の主張が見出しより弱かった | 19 |
| `CFT/Foundations/ClassicalMechanicsLaws.lean` | 段階 2(質点の力学)の有名方程式 | 8 |
| `CFT/Foundations/CliffordDiracInputs.lean` | α-VII.4(Z28-d)の入力を定理に置き換える | 18 |
| `CFT/Foundations/ClosedMassInversionEntry.lean` | 閉じた空間の質量、反転対称性の正確な範囲、球対称な理論の入口 | 20 |
| `CFT/Foundations/CompactSpectral.lean` | コンパクトな対称作用素のスペクトル定理（実 Hilbert 空間）。 | 2 |
| `CFT/Foundations/ConfiningDecay.lean` | 閉じ込めの方程式 F″ = pF の L² の解は、微分も含めて指数関数で小さくなる（VI.8-B の道具）。 | 5 |
| `CFT/Foundations/ConfiningDomain.lean` | 閉じ込めの演算子 H = −d²/dx² + q の最大の定義域の上での対称性。 | 4 |
| `CFT/Foundations/ConfiningGreen.lean` | 閉じ込めのポテンシャルの Green 関数。 | 12 |
| `CFT/Foundations/ConfiningOperator.lean` | 閉じ込めの演算子 −d²/dx² + q の逆 T（Green 関数の積分作用素）。q は連続な偶関数で q ≥ 1 + x²。 | 21 |
| `CFT/Foundations/ConfiningSpectrum.lean` | 閉じ込めの演算子 −d²/dx² + q（q は連続な偶関数、q ≥ 1 + x²）の固有関数。 | 5 |
| `CFT/Foundations/ContinuumFieldLaws.lean` | 段階 3(静電場)と段階 5(連続体)の有名方程式 | 7 |
| `CFT/Foundations/ContractedBianchiNormal.lean` | 段階 1・6:縮約した Bianchi 恒等式 ∇^a G_ad = 0(Riemann 正規座標の点で) | 5 |
| `CFT/Foundations/CurvatureJetAlgebra.lean` | 古典物理の土台 第 0 段:座標成分による曲率の代数 | 9 |
| `CFT/Foundations/CyclicFamilyOperators.lean` | α-I.2(Y2):係数行列 C を作用素の族から導き、二つの核を作用素の言葉で読む | 10 |
| `CFT/Foundations/CyclicMatrixKernels.lean` | α-I.2(Y2):巡回 Fueter 係数行列 C の階数と左右の核 | 10 |
| `CFT/Foundations/DiracOperatorOneDim.lean` | 1 次元 Dirac 作用素の構成。 | 40 |
| `CFT/Foundations/ExternalClosureEighthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 41 |
| `CFT/Foundations/ExternalClosureEleventhBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。θ 決定は | 32 |
| `CFT/Foundations/ExternalClosureFifthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 28 |
| `CFT/Foundations/ExternalClosureFourteenthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は | 32 |
| `CFT/Foundations/ExternalClosureFourthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 28 |
| `CFT/Foundations/ExternalClosureLightLeaves.lean` | 外部定理依存の幾何学内閉鎖・軽い葉の一束。 | 25 |
| `CFT/Foundations/ExternalClosureNextBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 30 |
| `CFT/Foundations/ExternalClosureNinthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 28 |
| `CFT/Foundations/ExternalClosureSeventhBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 32 |
| `CFT/Foundations/ExternalClosureSixthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 27 |
| `CFT/Foundations/ExternalClosureTenthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。θ 決定は別途検討中のため | 32 |
| `CFT/Foundations/ExternalClosureThirdBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。 | 33 |
| `CFT/Foundations/ExternalClosureThirteenthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は | 32 |
| `CFT/Foundations/ExternalClosureTwelfthBundle.lean` | 外部定理依存の幾何学内閉鎖・次の一束。θ = 0 は定義として採用済みである（証明による決定ではない）。C-11 の残りである正則化方式の選択は扱わない。γ = i の全面適用は | 32 |
| `CFT/Foundations/FactorizationClosure.lean` | 段階 0・1 の範囲を閉じる三つの定理(外部検算の指摘への対応) | 8 |
| `CFT/Foundations/FoundationFiniteSums.lean` | 土台リスト D 群（FND-071・072・083・084）: 有限和の閉形式 | 5 |
| `CFT/Foundations/FrameCoordinateEinstein.lean` | 命題集 `LEAN_GAP_TREES.md` 13-7 の残り:枠と座標での縮約の一致 | 16 |
| `CFT/Foundations/FueterFamousEquations.lean` | 有名方程式を Fueter 作用素で書き直す橋渡し | 14 |
| `CFT/Foundations/FueterOperatorSquares.lean` | α-I.1(Y1):Fueter 作用素の規約と二乗の公式(台帳 Y1 の中心の式) | 11 |
| `CFT/Foundations/G1RealStructures.lean` | G1（命題帳 G 土台）: M₂(ℂ) = ℍ_ℂ と二つの実構造 τ₁・τ₂ = τ₁∘κ | 23 |
| `CFT/Foundations/GaugeConnectionAssembly.lean` | ゲージ場は接続、力は曲率：組立て。 | 1 |
| `CFT/Foundations/GaugeConnectionCurvature.lean` | ゲージ場は接続、力は曲率。 | 5 |
| `CFT/Foundations/GaugeConnectionSU2LeviCivita.lean` | ゲージ場は接続、力は曲率：SU(2) の同定と Levi-Civita 接続の一意性。 | 9 |
| `CFT/Foundations/GaugeCovarianceSmooth.lean` | I.6 の小命題 (b)：ゲージ則 F′ = gFg⁻¹ を、行列値の滑らかな関数の環に当てはめる。 | 4 |
| `CFT/Foundations/GaugeCurvatureCovariance.lean` | I.6 の小命題 (a)：ゲージ変換で曲率は共役に変わる（F′ = gFg⁻¹）。 | 3 |
| `CFT/Foundations/GaussOverlap.lean` | 波束の重なりの積分（VI.8-B の道具）。 | 8 |
| `CFT/Foundations/GaussOverlapInt.lean` | 波束の重なりの積分の値（VI.8-B の道具）。 | 8 |
| `CFT/Foundations/GeneralCGClosedForm.lean` | 外部依存 C-16（一般スピン合成・一般 CG 係数）の一般 s 最高重み係数の | 21 |
| `CFT/Foundations/GeneralCGHighestWeight.lean` | 外部依存 C-16（一般スピン合成・一般 CG 係数）の最高重み構成 | 15 |
| `CFT/Foundations/GeneralCGSecondHighestWeight.lean` | 外部依存 C-16（一般スピン合成・一般 CG 係数）の s = 2 最高重み構成と | 13 |
| `CFT/Foundations/GeneralCGWClosedForm.lean` | 外部依存 C-16（一般スピン合成・一般 CG 係数）の残り葉 CG-W： | 11 |
| `CFT/Foundations/GeodesicEquation.lean` | 段階 6(一般相対論)その 2:測地線方程式 | 1 |
| `CFT/Foundations/GleasonBandOscillation.lean` | 3次元実枠関数の連続性における赤道帯の振動。 | 31 |
| `CFT/Foundations/GleasonFrameContinuity.lean` | 3次元実枠関数の連続性への段。 | 33 |
| `CFT/Foundations/GleasonGeometricExistence.lean` | 3次元実枠関数の連続性における幾何的な存在の段。 | 29 |
| `CFT/Foundations/GleasonIsolatedJump.lean` | 3次元実枠関数の連続性における、極に孤立した最小点の場合の | 38 |
| `CFT/Foundations/GleasonIsolatedTwoAxis.lean` | 3次元実枠関数の連続性における、極に孤立した最小点の場合の | 21 |
| `CFT/Foundations/GleasonPoleReduction.lean` | 3次元実枠関数の連続性における極の選び直しと孤立した最小点。 | 40 |
| `CFT/Foundations/GoursatExistence.lean` | 命題集 `LEAN_GAP_TREES.md` 4-9(半線形モデルの存在)の本体:特性初期値問題(Goursat 問題)の存在 | 24 |
| `CFT/Foundations/GroundBarrier.lean` | 二重井戸 −ψ″/(4K) + K(1 − x²)²ψ = Eψ の L² の解が E > ½ をみたすための、比較の関数 G による判定。 | 5 |
| `CFT/Foundations/HeadlineAssemblyClock.lean` | 帽子の輻射宇宙と、帽子・首の共通の時計。 | 3 |
| `CFT/Foundations/HeadlineAssemblyI234.lean` | 巡回 Fueter 係数、四元数の二つの実形、正エネルギー射影の組立て。 | 9 |
| `CFT/Foundations/HeadlineAssemblySeamCylinderQuantum.lean` | 接合の縫い目、首（円柱）の族、一様なモードの量子化。 | 4 |
| `CFT/Foundations/HeadlineAssemblyYangMillsMassBackreaction.lean` | Yang–Mills の第一変分、Misner–Sharp 質量、反作用を含む球対称摂動、 | 5 |
| `CFT/Foundations/HilbertSchmidtOp.lean` | 二乗可積分な核のつくる作用素はコンパクト。 | 7 |
| `CFT/Foundations/HusimiDensity.lean` | 位相空間の正の密度と二点関数（VI.8 の測度表示の道具）。 | 18 |
| `CFT/Foundations/HusimiDiff.lean` | ぼかした二点関数と、もとの二点関数の差（積分した形、VI.8 の測度表示の道具）。 | 18 |
| `CFT/Foundations/HusimiFubini.lean` | 位相空間の密度での b̂ の積分を、ぼかした二点関数で書く（VI.8 の測度表示の道具）。 | 6 |
| `CFT/Foundations/HusimiGauss.lean` | ぼかしの Gauss 関数と窓の具体形（VI.8 の測度表示の道具）。 | 10 |
| `CFT/Foundations/HusimiKernel.lean` | 波束で見た位相空間の密度の Fourier 変換（VI.8 の測度表示の道具）。 | 11 |
| `CFT/Foundations/HusimiMass.lean` | 位相空間の密度の全質量と局所性（VI.8 の測度表示の道具）。 | 5 |
| `CFT/Foundations/HusimiSmear.lean` | ぼかした二点関数と、もとの二点関数の差（VI.8 の測度表示の道具）。 | 10 |
| `CFT/Foundations/HypothesisType.lean` | 定理の型から「仮定をみたす例がある」という命題を作る | 20 |
| `CFT/Foundations/HypothesisTypeBranch.lean` | 枝を選んで一つの仮定を外す命題 | 0 |
| `CFT/Foundations/InvariantInnerProductUniqueness.lean` | Schur の補題と不変 Hermite 形式の一意性（有限次元）。 | 6 |
| `CFT/Foundations/LichnerowiczIndexZero.lean` | α-VII.6(Z28-f)の作り直し:奇数次元の指数が 0 であること、丸い S⁹ に零モードがないことを、 | 11 |
| `CFT/Foundations/LinearCharacteristicStability.lean` | 命題集 `LEAN_GAP_TREES.md` 4-12(線形化作用素の安定性評価)の局所版 | 2 |
| `CFT/Foundations/LinearOdeGlobal.lean` | 線形の常微分方程式 y′ = A(t)y の、実数全体での解の存在（Volterra の級数）と、 | 9 |
| `CFT/Foundations/LinearizedGravity.lean` | 段階 6(一般相対論)その 1:線形化重力、重力波、Newton 極限 | 10 |
| `CFT/Foundations/LipFlow.lean` | 大域 Lipschitz なベクトル場の流れ（常微分方程式の道具）。 | 15 |
| `CFT/Foundations/LorentzPolarDecomposition.lean` | 新しい柱 1:ローレンツ群 = 回転 × ブースト(極分解) | 11 |
| `CFT/Foundations/NullFieldNilpotent.lean` | 場が光的(null)であることと、2×2 複素行列の冪零性(命題 Q3) | 9 |
| `CFT/Foundations/OctonionAlgebra.lean` | 八元数 𝕆 を成分 8 個の構造体として定義し、基本の恒等式を示す(命題 O0) | 14 |
| `CFT/Foundations/OdeWellPosedness.lean` | 常微分方程式の存在・一意性・連続依存性 | 22 |
| `CFT/Foundations/OneThingTwoFaces.lean` | I.8 の組立て：量子半球（ユークリッドの面）と相対双曲面（Minkowski の面）は、 | 1 |
| `CFT/Foundations/OverlapWindow.lean` | 重なりの関数 h（‖h(s)‖ ≤ e^{−k(1−cos s)}）の、窓での積分（VI.8-B の道具）。 | 6 |
| `CFT/Foundations/PacketSuperposition.lean` | 波束の重ね合わせ Ψ = ∫ψ_η dη に作用素をかけたときの期待値（VI.8-B の道具）。 | 9 |
| `CFT/Foundations/PeriodicIntegrationByParts.lean` | 命題集 `LEAN_GAP_TREES.md` 3-3（境界項なしの部分積分）の機構部： | 2 |
| `CFT/Foundations/PerturbationGeneralLevels.lean` | α-VII.4(Z28-d):非縮退準位の二次の摂動公式(一般の有限次元、多準位) | 3 |
| `CFT/Foundations/Q4BlochSphere.lean` | Q4 第3段: Bloch 球との対応 (CP¹) | 22 |
| `CFT/Foundations/Q4FubiniStudy.lean` | Q4: 量子計量 g_Q が Fubini–Study 計量であること、重ね合わせ・射影の幾何 | 30 |
| `CFT/Foundations/Q4FubiniStudyCP2.lean` | Q4 第4段: CP² の Fubini–Study 計量テンソル(アフィン座標、2×2 行列表示) | 30 |
| `CFT/Foundations/Q4QGTGeneral.lean` | Q4 第4段（計画の段5）：一般の CPⁿ（任意の複素内積空間の射影空間）の | 18 |
| `CFT/Foundations/Q4QuantumGeometricTensor.lean` | Q4 第2段: 量子幾何テンソルと Fubini–Study 計量の同一視(CP¹) | 47 |
| `CFT/Foundations/Q5BornRule.lean` | Q5: ボルンの規則（確率 = 内積の絶対値の2乗）を状態空間の幾何から | 23 |
| `CFT/Foundations/Q5FSDistanceMetric.lean` | Q5 第2段: FS 距離の三角不等式と測地距離の同一視 (CP¹・Bloch 球経由) | 35 |
| `CFT/Foundations/Q5GeodesicEquation.lean` | Q5 第3段: CP¹ の Fubini–Study 測地線方程式 (子午線) | 28 |
| `CFT/Foundations/Q6AngularMomentumSU2.lean` | Q6: 角運動量の合成と SU(2) の表現を四元数で | 33 |
| `CFT/Foundations/Q6GeneralSpinComposition.lean` | C-16 (外部依存の自前化): Q6 一般スピン合成の次元公式と | 13 |
| `CFT/Foundations/QuasiModeBound.lean` | 近似の固有ベクトルから、最低固有値を下から押さえる補題（VII.4 の道具）。 | 4 |
| `CFT/Foundations/QuaternionBasics.lean` | α-I 代数的な起点(Y1〜Y6) | 20 |
| `CFT/Foundations/QuaternionCommutantSO4.lean` | α-VII.3:障害 N1 の正確な形(so(4) の中の su(2)_L の可換子) | 4 |
| `CFT/Foundations/QuaternionConventionsNorm.lean` | 四元数の規約とノルムの乗法性。 | 5 |
| `CFT/Foundations/QuaternionMechanics.lean` | 「外」に残っていた力学・測地線を四元数で書き直す | 11 |
| `CFT/Foundations/RayleighSchrodingerPerturbation.lean` | α-VII.4(Z28-d):二次の摂動公式(Rayleigh–Schrödinger)の形式化 | 4 |
| `CFT/Foundations/RealFormsQuantumMetric.lean` | 完全化(その2):α-I.3、α-II.1、α-V.1(Z16)、α-I.4、α-I.5 | 13 |
| `CFT/Foundations/RiccatiFocusing.lean` | Riccati 型微分不等式と焦点 | 16 |
| `CFT/Foundations/RieszMeasure.lean` | Riesz–Markov の表現定理（局所コンパクト Hausdorff 空間）。 | 13 |
| `CFT/Foundations/SelfDualTwoForms.lean` | R⁴ = ℍ 上の 2 形式の自己双対・反自己双対への分解と四元数(命題 Q8) | 8 |
| `CFT/Foundations/ShootingInterval.lean` | 狙い撃ち法の区間版：v″ = p(κ, x)v、v(0) = 1、v′(0) = 0 の解が、κ = k0 では [0, R] のどこかで 0 以下、κ = k1 では [0, R] で正なら、 | 2 |
| `CFT/Foundations/ShootingLevel.lean` | 狙い撃ち法：パラメータ κ をもつ 2 階の方程式 v″ = p(κ, x)v、v(0) = 1、v′(0) = 0 の、減衰する解の存在。 | 6 |
| `CFT/Foundations/Sl2Strings.lean` | sl₂ の表現のテンソル積の分解（角運動量の合成） | 26 |
| `CFT/Foundations/SlopeBound.lean` | 右の傾きの評価から増分の評価（道具）。 | 1 |
| `CFT/Foundations/SmoothFunctionDerivations.lean` | 橋渡し：抽象的な微分（`Derivation ℤ S S`）の上の定理を、実際の実関数に下ろすための土台。 | 14 |
| `CFT/Foundations/SmoothFunctionRationalAlgebra.lean` | C^∞ 関数の環 `Sm n` への有理数の作用と定数関数。 | 5 |
| `CFT/Foundations/SmoothOnOpenSet.lean` | 開集合 U ⊆ ℝⁿ 上の C^∞ 関数の環と、その偏微分。 | 10 |
| `CFT/Foundations/SpecialRelativityLaws.lean` | 段階 4(特殊相対論)の有名な式 | 6 |
| `CFT/Foundations/SphereCalculus.lean` | 球面 S^n ⊂ ℝ^{n+1} の上の微分と積分（VII.4 の道具）。 | 29 |
| `CFT/Foundations/SphereDirac.lean` | 球面の上の Dirac 作用素の代数と、多項式の上のスペクトル（VII.4 の道具）。 | 32 |
| `CFT/Foundations/SphereGap.lean` | 単位球面の Dirac 作用素の隙間（VII.4 の道具）。 | 22 |
| `CFT/Foundations/SphereHyperboloidDuality.lean` | 根幹の見直し 2:量子球面と相対双曲面は「隣り合う二つの領域」ではなく「一つのものの二つの顔」 | 9 |
| `CFT/Foundations/SphereIntegral.lean` | 球面の上の部分積分（VII.4 の道具）。 | 12 |
| `CFT/Foundations/SphereOperators.lean` | 球面の上の滑らかな関数の空間と、その上の作用素（VII.4 の道具）。 | 45 |
| `CFT/Foundations/SphereRelative.lean` | 球面の Dirac 作用素の、係数を少し変えたときの隙間（VII.4 の道具）。 | 17 |
| `CFT/Foundations/SquareFubini.lean` | ∫‖∫h dν‖² ≤ ‖ν‖²·sup_y∫‖h(y,·)‖²（VI.8-B の道具）。 | 2 |
| `CFT/Foundations/TrigFunctionField.lean` | 三角関数の体と、可換な四つの微分 | 23 |
| `CFT/Foundations/UniformExpansion.lean` | 一様な 2 次の展開（VII.4 の道具）。 | 16 |
| `CFT/Foundations/VagueComplex.lean` | 弱い極限の測度：複素数値の連続でコンパクト台の関数（VI.8 の測度表示の道具）。 | 6 |
| `CFT/Foundations/VagueLimit.lean` | 局所有界な測度の列の、弱い極限の測度（VI.8 の測度表示の道具）。 | 5 |
| `CFT/Foundations/VariationMethod.lean` | 命題集 `LEAN_GAP_TREES.md` 1-1：変分の方法の固定。 | 14 |
| `CFT/Foundations/VariationalFundamentalLemma.lean` | 変分法の基本補題と第一変分 | 14 |
| `CFT/Foundations/VariationalMulticomponent.lean` | 変分法の多成分化と自然境界条件 | 23 |
| `CFT/Foundations/VariationalReducedUniform.lean` | 変分の豊富さの実関数での実現と、一様場の方程式の変分法による導出 | 18 |
| `CFT/Foundations/WaveCharacteristicData.lean` | 命題集 `LEAN_GAP_TREES.md` 4-3（線形波動の特性初期値問題）の存在半分： | 3 |
| `CFT/Foundations/WaveCharacteristicIntegralEquation.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 12 |
| `CFT/Foundations/WaveCharacteristicUniqueness.lean` | 命題集 `LEAN_GAP_TREES.md` 4-3（線形波動方程式の特性初期値問題）の一意性半分： | 4 |
| `CFT/Foundations/WaveDataContinuousDependence.lean` | 命題集 `LEAN_GAP_TREES.md` 4-8（データへの連続依存性）のモデル 4-3 部分： | 4 |
| `CFT/Foundations/WaveEnergyEstimate.lean` | 1 次元波動方程式のエネルギー評価 | 35 |
| `CFT/Foundations/WedgeC1Contraction.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 7 |
| `CFT/Foundations/WedgeC1Metric.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 21 |
| `CFT/Foundations/WedgeC1Norm.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 15 |
| `CFT/Foundations/WedgeDerivContraction.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 14 |
| `CFT/Foundations/WedgeIterationMap.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 12 |
| `CFT/Foundations/WedgeRhsLipschitz.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17（準線形系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上） | 17 |
| `CFT/Foundations/WeightBasisLadderOperators.lean` | 重み基底と昇降作用素の型載せ。 | 18 |

## CFT（直下）（6 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/FrontFlatAssembly.lean` | ヌルの波面・平坦極限・跳びの輸送・Gudermann 関数・到着時間の組立て | 5 |
| `CFT/Index.lean` | 命題群 α の索引:各項目を「運動学(ダンベルの部品と量)・作用・力学」の形で並べ、代表の Lean 定理への | 0 |
| `CFT/SphericalTheory.lean` | 球対称な EYM–Dirac 理論の入口 | 1 |
| `CFT/VII1MagneticYMThooftAssembly.lean` | 磁荷の量子化、S³ 上の一様な Yang–Mills 場、't Hooft 分解の組立て | 1 |
| `CFT/XIII3EtaAssembly.lean` | Einstein の `ηη` 成分の一致（帽子と首） | 1 |
| `CFT/XV5InvariantAssembly.lean` | 不変な配位と正則性、帽子の非不変性、首の不変性 | 1 |

## Geometry（37 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Geometry/BerryConnectionChainRule.lean` | I.7 の小命題 (c)：接続の微分 dA（`CFT.AlphaI_AW.dA`）の連鎖律が実際の微分であることの 1 変数の核。 | 3 |
| `CFT/Geometry/DiagonalClassNonexistence.lean` | α-II.6(Z4-D, E)⊘:対角クラスの非存在 | 10 |
| `CFT/Geometry/DiagonalMetricCurvature.lean` | 対角計量の Christoffel 記号・Ricci テンソル・スカラー曲率の成分公式。 | 35 |
| `CFT/Geometry/EllipsoidConformalEigenvalue.lean` | α-VII.4(Z28-d)の条件つきを閉じる:楕円体族と共形族の 2 次の係数が一致すること | 9 |
| `CFT/Geometry/EllipsoidSecondOrderAssembly.lean` | S⁹ 楕円体変形の 2 次の係数と局所最小の組立て | 1 |
| `CFT/Geometry/EuclideanNeckAssembly.lean` | Euclid 化した首 `dρ² + ℓ²cosh²(ρ/ℓ)dτ²` の Gauss 曲率。 | 3 |
| `CFT/Geometry/EuclideanNeckHyperbolicCurvature.lean` | 2 次元計量 dρ² + f(ρ)²dτ² の Gauss 曲率と、Euclid 化した首の曲率。 | 3 |
| `CFT/Geometry/F8SpinStatistics.lean` | F8: スピンと統計の定理 (S³ = SU(2) での 2π 回転の符号から) | 32 |
| `CFT/Geometry/GaussBonnetSectorDegree.lean` | 角のある歪み積領域の Gauss–Bonnet 公式、細胞分割の Euler 標数、 | 30 |
| `CFT/Geometry/GaussMapAssembly.lean` | Gauss 写像と質量：sin²χ = 2Gm/r の組立て。 | 1 |
| `CFT/Geometry/GaussMapEmbedding.lean` | α-V.4(Z19)の作り直し(評価基準:写像を定義し、計量・質量・地平面との関係を導く) | 14 |
| `CFT/Geometry/GaussMapMassAngle.lean` | α-V.4(Z19)の作り直し:Gauss 写像から sin²χ = 2Gm/r を導く(監査:旧版は cos χ = √(1 − 2m/r) を前提にしていた) | 7 |
| `CFT/Geometry/GaussMapSinSqMass.lean` | Gauss 写像の角と質量：sin²χ = 2Gm/r。 | 3 |
| `CFT/Geometry/HyperbolicBPSDPhiExpand.lean` | I.7 の小命題 (b3)：BPS 方程式で使う dΦ（`CFT.AlphaCompleteC.dPhi`）を Pauli 行列の成分に展開する。 | 1 |
| `CFT/Geometry/HyperbolicBPSDerivatives.lean` | I.7 の小命題 (b)：BPS 方程式 `CFT.AlphaCompleteC2.bps` で使う Φ の微分 dΦ（`dPhi`）が、 | 3 |
| `CFT/Geometry/HyperbolicBPSMonopole.lean` | 完全化(その3):α-I.7(Y6)H³ 上の BPS 単極子 | 4 |
| `CFT/Geometry/HyperbolicBPSMonopoleClosed.lean` | - 3. m² D_kΦ + Σ_c K_kc F*_c = 0(a = aB、a′ = apB) | 4 |
| `CFT/Geometry/HyperbolicCurvature.lean` | α-I.7(Y6)の残り:BPS 方程式の舞台 h = (δ − pp/E²)/m²(AlphaCompleteC)の曲率は −1 | 7 |
| `CFT/Geometry/MonopoleLangevin.lean` | BPS 単極子(Prasad–Sommerfield 解)と Langevin の常磁性体(命題 Q9) | 7 |
| `CFT/Geometry/NeckActionGaussBonnet.lean` | 首の Euclid 作用の体積の項と Gauss–Bonnet 公式 | 25 |
| `CFT/Geometry/NeckActionHeadline.lean` | XIII.4-E（4）：見出しの組立てと例。 | 17 |
| `CFT/Geometry/NeckGeodesic.lean` | XIII.4-E（5）：測地線の辺なら ∮k ds = 0。 | 22 |
| `CFT/Geometry/NeckGluing.lean` | XIII.4-E（2）：四辺形の辺の貼り合わせ。 | 7 |
| `CFT/Geometry/NeckPatchGaussBonnet.lean` | XIII.4-E（1）：首のユークリッド化 ds² = ℓ²(dx² + dy²)/sin²y（0 < y < π、曲率 −1/ℓ²）の中の、曲がった四辺形の Gauss–Bonnet の定理。 | 14 |
| `CFT/Geometry/NeckPolygonAction.lean` | XIII.4-E（3）：首の中の、四辺形に分けた領域の Gauss–Bonnet と、首のユークリッド作用の項。 | 10 |
| `CFT/Geometry/OpenHemisphereBijection.lean` | α-I.5(Y4)の残り:Q(p) = (m/E, p/E)(AlphaI の qD と同じ向き)は R³ から開いた上半球 | 9 |
| `CFT/Geometry/PeriodicEigenCodazziAssembly.lean` | 周期軌道・有限次元固有値・Codazzi 形式ジェットの組立て。 | 30 |
| `CFT/Geometry/QG11LinearWaveEnergy.lean` | QG11 第1段：線形波動エネルギー恒等式（有限モードの層） | 12 |
| `CFT/Geometry/QuantumSphereHyperboloid.lean` | B(ダンベルの基礎):量子球面 Q と相対論の双曲面(質量殻)の接合 | 20 |
| `CFT/Geometry/S3ParallelizingTorsion.lean` | α-VIII.5(Z38、Z42)の幾何の部分:S³ = SU(2)(= 量子球面 Q)の平行化の捩れと流束の量子化 | 7 |
| `CFT/Geometry/SchwarzschildSectionalCurvature.lean` | Schwarzschild の空間的断面の断面曲率と条件 (I) の不成立。 | 2 |
| `CFT/Geometry/SchwarzschildSectionalDerivation.lean` | 静的球対称計量の断面曲率の公式の成分計算。 | 9 |
| `CFT/Geometry/StrictWindowFlatLimit.lean` | 段階 3 の閉鎖:α-II.4 の厳密な窓と α-III.6 の非自明な平坦極限(外部監査の論証を Lean に) | 12 |
| `CFT/Geometry/StrongClaimRangeAssembly.lean` | 主張の成り立つ範囲の確定と組立て。 | 13 |
| `CFT/Geometry/TangentBundleWinding.lean` | α-VII.1 (Z24) の補強:χ と c₁ をつなぐ写像(S² の接束 = ‖N‖ = 2 の単極子の束) | 10 |
| `CFT/Geometry/WarpedSphereCurvature.lean` | 鍵 K1（共通の土台）：2 次元の一般の計量 h_ab と半径 R の球面から作る 4 次元の計量の曲率。 | 14 |
| `CFT/Geometry/WarpedSurfaceGaussBonnet.lean` | 歪み積曲面（回転面）の Gauss–Bonnet 公式 | 24 |

## Junction（91 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Junction/BridgeConservedQ.lean` | 条件 5（橋）の第2段：エネルギーの停留で W を決めると橋はできない（保存量による no-go） | 6 |
| `CFT/Junction/BridgeInitialData.lean` | 条件 5（橋）の第1段：時間対称な初期データとしての橋の土台 | 7 |
| `CFT/Junction/BridgeLapseDeviation.lean` | 条件 5（橋）の第3段：残る類（W ≠ r′ かつ非定常）に対する必要条件 | 30 |
| `CFT/Junction/CapNeckGluing.lean` | α-III.4(Z0′)の作り直し:帽子の半径 a = ℓ と「首は平坦へ開けない」を、仮定を結論にせずに示す | 4 |
| `CFT/Junction/ClosedSliceMass.lean` | 閉じた切り口の Misner–Sharp 質量と全エネルギー | 5 |
| `CFT/Junction/CodazziMomentumConstraint.lean` | α-III.9(Z23):球対称な切り口の Codazzi の式(運動量拘束) | 4 |
| `CFT/Junction/DistributionalShellEquations.lean` | 段階 4 の作り直し(外部の文章に頼らず Lean で):分布としての方程式と、両側の値の受け渡しを明示する | 13 |
| `CFT/Junction/DumbbellJunctionNecessity.lean` | α-III 接合とダンベルの必然性(Z0, Z0′, Z6, Z7, Z0-f, Z0-m) | 19 |
| `CFT/Junction/E2ActualSolutionClosure.lean` | 命題帳 R1（拘束の伝播を実際の解に当てはめる）の閉じ・最終段 | 40 |
| `CFT/Junction/E2AssembleLocalize.lean` | E2 微分系の Volterra の組立て (16b-4) の局所化・第10段: | 9 |
| `CFT/Junction/E2CornerValues.lean` | R1-5 の局所化・最終段 (最終理論ツリー葉 R1-L14): | 11 |
| `CFT/Junction/E2DiffCoeffLipschitz.lean` | E2-2c-16b-3b-2a: rhsR の係数関数の Lipschitz 評価 (row 0)。 | 35 |
| `CFT/Junction/E2DiffCoeffLipschitzRows12.lean` | E2-2c-16b-3b-2b: rhsW・rhsOm の係数関数の Lipschitz 評価 (row 1・row 2)。 | 22 |
| `CFT/Junction/E2DiffIntCand.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 22 |
| `CFT/Junction/E2DiffLocalize.lean` | R1-5 の局所化・第5段: 微分した方程式の | 8 |
| `CFT/Junction/E2DiffOmWEquation.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 20 |
| `CFT/Junction/E2DiffPropagate.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 10 |
| `CFT/Junction/E2DiffPropagateOm.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 2 |
| `CFT/Junction/E2DiffPropagateR.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 2 |
| `CFT/Junction/E2DiffPropagateW.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 2 |
| `CFT/Junction/E2DiffREquation.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 11 |
| `CFT/Junction/E2DiffRayData.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 18 |
| `CFT/Junction/E2DiffRayDataC1.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 24 |
| `CFT/Junction/E2DiffRaySolution.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 3 |
| `CFT/Junction/E2DiffSystemApply.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 6 |
| `CFT/Junction/E2DiffSystemCoeffCont.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 3 |
| `CFT/Junction/E2DiffSystemEffBound.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 32 |
| `CFT/Junction/E2DiffSystemEffContA.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 7 |
| `CFT/Junction/E2DiffSystemEffContAAsm.lean` | E2-2c-12 (b-asm): 実効係数行列 A' の連続性の組立て（分離版）。 | 1 |
| `CFT/Junction/E2DiffSystemEffContB.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 7 |
| `CFT/Junction/E2DiffSystemEffContC.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 7 |
| `CFT/Junction/E2DiffSystemIdentify.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 3 |
| `CFT/Junction/E2DiffSystemIdentifyUniq.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 3 |
| `CFT/Junction/E2DiffSystemLipschitz.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 6 |
| `CFT/Junction/E2DiffSystemRect.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 9 |
| `CFT/Junction/E2DiffSystemUniqueness.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 5 |
| `CFT/Junction/E2DiffVolterra.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 5 |
| `CFT/Junction/E2DiffVolterraAsm.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 9 |
| `CFT/Junction/E2DiffVolterraB1.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 20 |
| `CFT/Junction/E2DiffVolterraB23.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 13 |
| `CFT/Junction/E2DiffVolterraB23Lip.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 22 |
| `CFT/Junction/E2DiffVolterraB4.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 43 |
| `CFT/Junction/E2DiffVolterraB4Lip.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 16 |
| `CFT/Junction/E2DtildeDeriv.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 8 |
| `CFT/Junction/E2DtildeMonoBridge.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 2 |
| `CFT/Junction/E2DtildeNumerator.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 7 |
| `CFT/Junction/E2DuEqLocalize.lean` | E2-2c-16c-5 (a) の局所化・最終組立て (R1-5 第11段): | 13 |
| `CFT/Junction/E2ExistenceC2.lean` | R1-5 の局所化・第11段 (最終理論ツリー葉 R1-L16b): | 2 |
| `CFT/Junction/E2GeneralConstraint.lean` | E2 スピン接続型でないデータ (W ≠ r′) でのハミルトン拘束・第1段 (E2-1) | 11 |
| `CFT/Junction/E2GoursatRect.lean` | R1-5 の局所化・第6段 : | 5 |
| `CFT/Junction/E2GoursatUV.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 2 |
| `CFT/Junction/E2LightCone.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) (E2-2b) | 10 |
| `CFT/Junction/E2MixedPartials.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 14 |
| `CFT/Junction/E2NeckDataUniqueness.lean` | E2 第2段 (c-7b) : 首光線のデータ s(v) := Du F.Om 0 v の一意性と明示式。 | 14 |
| `CFT/Junction/E2NeckResidualLocalize.lean` | R1-5 の局所化・第9段 : | 9 |
| `CFT/Junction/E2Q1Gronwall.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 16 |
| `CFT/Junction/E2RayDataRect.lean` | R1-5 の局所化・第7段 : | 14 |
| `CFT/Junction/E2RayNeck.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明 | 11 |
| `CFT/Junction/E2RayODE.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明 | 7 |
| `CFT/Junction/E2RayUniqueness.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明 | 10 |
| `CFT/Junction/E2TimeEvolution.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (a) (E2-2a) | 10 |
| `CFT/Junction/E2Uniqueness16c.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 13 |
| `CFT/Junction/E2Uniqueness16c2.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 6 |
| `CFT/Junction/E2Uniqueness16c3.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 3 |
| `CFT/Junction/E2Uniqueness16c4.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 5 |
| `CFT/Junction/E2Uniqueness16c5.lean` | E2-2c-16c 第5段 : 組立てによる元の系の一意性。 | 10 |
| `CFT/Junction/E2VolterraLocalize.lean` | R1-5 の局所化・第8段: Volterra B2・B3 と | 10 |
| `CFT/Junction/E2ZGeR.lean` | E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明 | 7 |
| `CFT/Junction/IsraelGeneral.lean` | α-III.9(Z23):非球対称の非ヌル接合(一般の Israel 条件) | 7 |
| `CFT/Junction/IsraelJunctionFromCurvature.lean` | 段階 4:接合(α-III.1、α-III.2、α-III.9)を、Levi-Civita の曲率(AlphaS4_Curv)と | 29 |
| `CFT/Junction/IsraelNormalStressWeakFormAssembly.lean` | Israel 接合の法線応力の跳びの値への同定と、空間的な切り口の | 6 |
| `CFT/Junction/IsraelTimelikeObstructionAssembly.lean` | Israel 接合の組立て：Gauss の式による殻なし条件の帰結と、 | 2 |
| `CFT/Junction/JunctionClassificationAssembly.lean` | 接合面の三分類の組立て | 1 |
| `CFT/Junction/JunctionUniqueness.lean` | 定理 A:帽子と首のつなぎ方の一意性 | 5 |
| `CFT/Junction/NeckNoFlatAssembly.lean` | III.4 の組立て：a = ℓ と「首は平坦に開けない」を一つの定理にまとめる。 | 1 |
| `CFT/Junction/NullDiscontinuityStress.lean` | α-III.2 (Z7, P1):null な弱不連続での応力の跳び | 1 |
| `CFT/Junction/NullShellJunction.lean` | α-III.9(Z23)の残り:ヌルな面の接合(球対称の Barrabès–Israel)を、分布としての Einstein 方程式から導く | 5 |
| `CFT/Junction/RealFunctionClosings.lean` | 未着手・部分の項目を小分けにして閉じる | 21 |
| `CFT/Junction/RealFunctionJunction.lean` | 接合の最終定理を実関数で証明し直す(RealLine を使わない版) | 20 |
| `CFT/Junction/RootJunctionJump.lean` | 根幹の見直し 1:接合での「跳び」の診断 | 5 |
| `CFT/Junction/SliceFromQuaternions.lean` | ダンベルの切り口の曲率・捩れ・エネルギーを、単位四元数 q と θ = q̄ dq の積から計算する | 28 |
| `CFT/Junction/SmallSecondOrder.lean` | 首と帽子の滑らかなつなぎ目、2 段目の道具:小さいパラメータ e を含む 2 階の方程式 | 12 |
| `CFT/Junction/SmoothDumbbell.lean` | 滑らかなダンベル:角のあるダンベルは、拘束を厳密にみたす C^∞ のダンベルの極限 | 10 |
| `CFT/Junction/SmoothJunctionGlue.lean` | 首と帽子の滑らかなつなぎ目、5 段目:厳密な首と厳密な帽子を C^∞ につなぐ初期データ | 38 |
| `CFT/Junction/SmoothJunctionLimit.lean` | 首と帽子の滑らかなつなぎ目、3 段目:幅 → 0 の極限(e = 0)で、帽子に乗るこぶの大きさ λ がある | 42 |
| `CFT/Junction/SmoothJunctionLinear.lean` | 首と帽子の滑らかなつなぎ目、1 段目:拘束を F = (dr/dl)² の一次の式として解く | 11 |
| `CFT/Junction/SmoothJunctionProfile.lean` | 首と帽子の滑らかなつなぎ目、7 段目:長さを座標にとり、帽子を極まで延ばす | 6 |
| `CFT/Junction/SmoothJunctionShoot.lean` | 首と帽子の滑らかなつなぎ目、4 段目:小さい e > 0 でも、ちょうど帽子の値に着くこぶの大きさ λ がある | 37 |
| `CFT/Junction/SmoothJunctionStart.lean` | 首と帽子の滑らかなつなぎ目、2 段目:厳密な首からの出発 | 35 |
| `CFT/Junction/SmoothJunctionWidth.lean` | 首と帽子の滑らかなつなぎ目、6 段目:つなぎ目の幅は e の程度で、r'' は有界 | 8 |
| `CFT/Junction/SphericalJunction.lean` | α-III.9(Z23):Gauss–Codazzi 分解と接合の統一(球対称での定式化) | 5 |

## Quantum（709 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Quantum/AdiabaticMode.lean` | 帽子の上のモードの断熱展開（V.7 の部品） | 5 |
| `CFT/Quantum/AffineDilation.lean` | VI.6：L²((K₀, ∞), dK) の上の D̂ の式。 | 6 |
| `CFT/Quantum/AffineEquivalence.lean` | VI.6 の段 5：同じ行列要素をもつ巡回ベクトルがあれば、表現はユニタリ同値。 | 14 |
| `CFT/Quantum/AffineGenerators.lean` | VI.6 の段 7a：表現の要請 `Rep` から、自己共役な k̂ = K̂ − K₀ と D̂ が出る。 | 31 |
| `CFT/Quantum/AffineHeadline.lean` | VI.6 の見出し：物理的内積は要請 (P1)〜(P3) のもとで一意（`vi6_headline`）。既約な表現についての主張である。 | 4 |
| `CFT/Quantum/AffineNonvanishing.lean` | VI.6 の段 4：P ≠ 0。 | 7 |
| `CFT/Quantum/AffinePhysicalSpace.lean` | VI.6 の段 7b：K の値で書いた物理的な状態の空間 L²((K₀, ∞), dK) と k̂、および L²(ℝ, du) の上の D̂。 | 23 |
| `CFT/Quantum/AffineProjection.lean` | VI.6 の段 2：作用素 P = ∫_ℝ B V(u) B du、B = T(1) − T(2)。 | 17 |
| `CFT/Quantum/AffineQuantizationInnerProduct.lean` | α-VI.6 (Z35):物理的な内積を、実の Dirac 観測量が自己共役になる条件(Ashtekar の reality conditions)から決める | 5 |
| `CFT/Quantum/AffineReproducing.lean` | VI.6 の段 3：P V(b)T(s) P = c(b, s) P。c は表現によらない。 | 8 |
| `CFT/Quantum/AffineSemigroupFrullani.lean` | VI.6 の段 1：物理的内積の要請 (P1)(P2) を半群で書いた定義と、作用素の Frullani の積分。 | 8 |
| `CFT/Quantum/AffineStandard.lean` | VI.6 の段 6a：標準の表現 S を L² の上に作る。 | 17 |
| `CFT/Quantum/AffineStandardIrreducible.lean` | VI.6 の段 6b：標準の表現 S は既約（要請 (P3)）。 | 9 |
| `CFT/Quantum/AffineUniqueness.lean` | VI.6 の段 6c：表現と内積の一意性。 | 11 |
| `CFT/Quantum/AlphaSectorL2Identification.lean` | 位相和・α セクターと L²(ℝ, dK) の同定に向けた一段。 | 31 |
| `CFT/Quantum/AmbientThroatDerivation.lean` | 外部依存 C-9・B-3 の自前化 | 13 |
| `CFT/Quantum/AreaRadiusDAlembert.lean` | 鍵 K1（XV.2）：面積半径の波動方程式の一般解（d'Alembert）。 | 17 |
| `CFT/Quantum/AreaRadiusTraceSolution.lean` | 面積半径 r = Ω sin χ の波動方程式とトレースの方程式の同値、および | 6 |
| `CFT/Quantum/AreaRadiusWaveEquation.lean` | 面積半径 r = Ωsinχ の波動方程式。 | 3 |
| `CFT/Quantum/BerryFueterGlobalGauge.lean` | Berry 接続、Fueter 接続、Wigner 接続を ℝ³ 全体の実際の関数の微分として同定する | 118 |
| `CFT/Quantum/BerryWignerConnectionDerivation.lean` | Berry 接続と Wigner 接続の形の導出：枠から接続係数へ。 | 29 |
| `CFT/Quantum/BerryWignerFrameCharacterization.lean` | Berry 枠と Wigner ブースト枠の特徴付け：条件から明示式へ。 | 22 |
| `CFT/Quantum/BerryWignerHeadlineAssembly.lean` | Berry 曲率と Wigner 曲率の非ゲージ同値性の見出しの連言。 | 1 |
| `CFT/Quantum/BerryWignerLorentzAction.lean` | Berry 枠と Wigner ブースト枠の特徴付け条件の、Lorentz 群の作用からの導出。 | 30 |
| `CFT/Quantum/BetaNeckEllipsoidClassification.lean` | β 関数の項の密度の分類、帽子の反作用の比の閾値、首の反作用の | 7 |
| `CFT/Quantum/BlackHoleThermodynamics.lean` | α-IX.21〜IX.25、IX.27、IX.29、XI.2:ブラックホールの熱力学と統計 | 19 |
| `CFT/Quantum/BothSidesClosed.lean` | XV.13 の部品（B）：左右両方の拘束が、一つの空間の上で、余分な項なしに同時に閉じること（U = 0）。 | 17 |
| `CFT/Quantum/CDClosureSummary.lean` | 命題 4 の区切り：(c, d) の低いモードで確かめられたこと | 15 |
| `CFT/Quantum/CDSectorPotential.lean` | 命題 4 の続き 3：(c, d) の 18 次元のポテンシャルをこの幾何から導く | 5 |
| `CFT/Quantum/CanonicalAction.lean` | 鍵 K4（XV.12）：4 次元の Einstein–Yang–Mills の作用から、球対称な正準形式を出す（G = 1）。 | 6 |
| `CFT/Quantum/CanonicalFormalism.lean` | 命題集 `LEAN_GAP_TREES.md` 1-7（正準形式への移行）： | 9 |
| `CFT/Quantum/CanonicalModes.lean` | XV.13 の部品（B）：場 X, ρ, φ と運動量の Fourier 係数から、拘束のモード j, k, w を作る。 | 17 |
| `CFT/Quantum/CapArealRadiusExpansionAssembly.lean` | 帽子の面積半径と膨張、波面の上の周辺的な捕捉の組立て。 | 2 |
| `CFT/Quantum/CapDiracPartnerAssembly.lean` | 帽子と首の 2 次元 Dirac 場の相方作用素の組立て。 | 7 |
| `CFT/Quantum/CapGegenbauer.lean` | X.11-W（1）：帽子の上のゲージ場のモード φ_n(χ) = sin²χ·C_n^{(2)}(cos χ) と、その完全性。 | 6 |
| `CFT/Quantum/CapLinearClassification.lean` | 鍵 K1（X.11）：帽子の線形化した方程式の解の分類。摂動はすべてゲージ。 | 8 |
| `CFT/Quantum/CapLinearizedEquations.lean` | 鍵 K1（X.11）：帽子のまわりで Einstein–Yang–Mills の方程式を線形化し、摂動がすべてゲージであることを示す。 | 24 |
| `CFT/Quantum/CapModes.lean` | XV.13 の部品（C1）：帽子の上の W の揺れの固有関数、完全性、Gauss 状態。 | 20 |
| `CFT/Quantum/CapOrbitGroup.lean` | 鍵 K1（XV.7）：有限の流れによる帽子の軌道と、XV.7 の組立て。 | 33 |
| `CFT/Quantum/CapOrbitSolutions.lean` | 鍵 K1（XV.7）：帽子の軌道の配位を、直交する単位ベクトルの組 (m, n) で書く。 | 34 |
| `CFT/Quantum/CapPhaseGauge.lean` | XV.8 (a)(b) の古典の部分の後半：シンプレクティック形式と、拘束・ゲージの方向の同値。 | 7 |
| `CFT/Quantum/CapPhaseSpace.lean` | XV.8 (a)(b) の古典の部分：帽子のまわりの、共形平坦・球対称・磁気的な摂動。 | 8 |
| `CFT/Quantum/CapQuantumStates.lean` | XV.8 (a)(b) の組立て：帽子のまわりの 6 次元の位相空間（`CapPhaseSpace`・`CapPhaseGauge`）の、Dirac の手続きによる量子化。 | 8 |
| `CFT/Quantum/CapStressHeadline.lean` | V.7：帽子の上の量子応力と反作用（組立て） | 4 |
| `CFT/Quantum/CapStressLocal.lean` | 保存則と跡：一つの時刻での仮定だけの形（V.7・V.7′ の補強） | 5 |
| `CFT/Quantum/CapTestField.lean` | X.11-W（2）：帽子の上の Yang–Mills の試験場（磁気的な実の W、背景の計量は固定）の見出し。 | 8 |
| `CFT/Quantum/CartesianCurvature.lean` | XI.7-B の補い、1 段目:直交座標の 4 次元の計量と、球対称で静的な場合の曲率 | 26 |
| `CFT/Quantum/CartesianGaugeHiggs.lean` | XI.7-B の補い、2 段目:直交座標でのゲージ場と Higgs 場(応力、Yang–Mills と Higgs の方程式の両辺) | 15 |
| `CFT/Quantum/CartesianRadialIdentities.lean` | XI.7-B の補い、3 段目の B:直交座標の方程式の係数は、中心 ρ = 0 も含めて 0 | 23 |
| `CFT/Quantum/CartesianScalarAlgebra.lean` | XI.7-B の補い、3 段目の A:直交座標の方程式の係数が、動径の方程式から 0 になること(点ごとの代数) | 1 |
| `CFT/Quantum/CartesianSolution.lean` | XI.7-B の補い、4 段目:重力を入れた単極子は、直交座標で、中心も含むすべての点で 4 次元の方程式をみたす | 13 |
| `CFT/Quantum/CasimirAbel.lean` | S³ の上の共形結合のスカラー場の零点エネルギー（V.7 の部品） | 10 |
| `CFT/Quantum/ClaimAssemblyXV5To9.lean` | 不変な配位、縮約した作用の密度、重力波のモードの組立て | 5 |
| `CFT/Quantum/ClassicalOrbits.lean` | VI.6：(K, T) は古典の軌道を一つずつ分ける。K > K₀ の部分の簡約位相空間は、(K, T) で半平面と一対一。 | 15 |
| `CFT/Quantum/ClosedIntertwiner.lean` | VI.6：既約な表現からの絡作用素は、閉じられる（可閉）だけで有界になり、内積を正の定数倍する。 | 13 |
| `CFT/Quantum/ClosedUniverseSinglets.lean` | 命題 2：閉じた宇宙の拘束 ― 物理的な状態は対称性の群の一重項 | 5 |
| `CFT/Quantum/CoherentCircle.lean` | 厳密な解の、円の部分（VI.8-B の道具）。 | 18 |
| `CFT/Quantum/CoherentKernel.lean` | 調和振動子のコヒーレント状態の核（VI.8-B の道具）。 | 9 |
| `CFT/Quantum/CoherentRay.lean` | 厳密な解の、半直線の部分（VI.8-B の道具）。 | 8 |
| `CFT/Quantum/CoherentRayBound.lean` | 厳密な解の、半直線の部分の評価（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/CoherentRayEq.lean` | 厳密な解の、半直線の部分の方程式（VI.8-B の道具）。 | 10 |
| `CFT/Quantum/CoherentSolution.lean` | 調和振動子の方程式の、任意のエネルギーでの厳密な解（VI.8-B の道具）。 | 6 |
| `CFT/Quantum/ComplexNeck.lean` | XV.13 の部品（C）：w と w̄ を独立な変数とみなした、電場なしの拘束の、形式的な双対の解（首の配位）。 | 5 |
| `CFT/Quantum/ConformalConstraintsOnStrip.lean` | 鍵 K1（XV.1・XIV.8 の共通部分、段 b）：拘束を実際の関数 Ω(η, χ)、W(η, χ) につなぐ。 | 3 |
| `CFT/Quantum/ConformalDiracBall.lean` | 鍵 K2（V.1）：質量殻 H³ と量子半球の Dirac 作用素の共形共変性（具体的な作用素で）。 | 19 |
| `CFT/Quantum/ConformalDiracFrame.lean` | 鍵 K2（V.1 とスピノルの項目の土台）：曲がった空間の Dirac 作用素を正規直交枠から定義し、共形共変性を示す。 | 14 |
| `CFT/Quantum/ConformalEinsteinComponents.lean` | 鍵 K1（XV.1・XIV.8 の共通部分、段 a）：共形の枠の Einstein テンソルと拘束 N±、M。 | 6 |
| `CFT/Quantum/ConformalFlatHeadline.lean` | XIII.4：見出しの組立て。共形平坦（計量 Ω²(−dη² + dΩ₃²)、一つの Ω）のままでは、帽子から首へ移れない。 | 5 |
| `CFT/Quantum/ConformalFrameKinetic.lean` | 鍵 K1（XV.1 の残りの節）：共形の枠の重力の密度の運動項の符号は負。 | 2 |
| `CFT/Quantum/ConformalFrameTheorem.lean` | 鍵 K1（XV.1 の組立て）：共形の枠では、重力は静的宇宙の上の自由場 Ω、Yang–Mills は Ω と直接結合せず、 | 8 |
| `CFT/Quantum/ConformalKillingAngularExclusion.lean` | 球対称でない成分の排除と、局所的な拘束との接続。 | 14 |
| `CFT/Quantum/ConformalKillingAnsatzAndGraph.lean` | 回転不変性の導出と、拘束のグラフ性質の分解。 | 16 |
| `CFT/Quantum/ConformalKillingAnsatzNecessity.lean` | アンザッツ保存の必要性と、点ごとの拘束の一意性・存在への帰着。 | 9 |
| `CFT/Quantum/ConformalKillingBracket.lean` | 三つの共形 Killing ベクトル場の交換子。 | 4 |
| `CFT/Quantum/ConformalKillingClassification.lean` | 球対称な共形 Killing ベクトル場の分類。 | 13 |
| `CFT/Quantum/ConformalKillingGaugeAlgebra.lean` | 球対称な共形 Killing ベクトル場と、そのゲージ代数。 | 14 |
| `CFT/Quantum/ConformalKillingSecondAngular.lean` | 第 2 の角成分を含む分類と、無限小の回転不変性からの導出。 | 19 |
| `CFT/Quantum/ConformalTrace.lean` | 三つの場（共形結合のスカラー、Dirac、自由なゲージ場）のエネルギー密度と跡のアノマリー（V.7 の部品） | 5 |
| `CFT/Quantum/ConformalTraceKey.lean` | 鍵 K1（XV.1・XV.2）：トレースの方程式を実際の関数 Ω(η, χ) につなぐ。 | 12 |
| `CFT/Quantum/ConformalWignerGaugeAssembly.lean` | 共形対応、Wigner 輸送、接続のゲージ同値の組立て | 5 |
| `CFT/Quantum/ConstantAreaData.lean` | XV.26：断面積が一定（r = r₀）の時間対称な初期データ。 | 10 |
| `CFT/Quantum/ConstraintAlgebra.lean` | 鍵 K4（XV.12）：球対称な EYM の拘束の代数が閉じること（汎関数としての主張）と、見出しの組立て。 | 32 |
| `CFT/Quantum/ConstraintAssembly.lean` | XV.13 の部品（B）：場の Fourier 係数を足しあわせると、拘束のモード T_n になること。 | 11 |
| `CFT/Quantum/ConstraintJets.lean` | 鍵 K4（XV.12）：球対称な EYM の拘束 H、H_x の変分の計算（多項式の部分）。 | 16 |
| `CFT/Quantum/ConstraintUniqueness.lean` | 鍵 K3（XV.6）：拘束と Yang–Mills の方程式が、W を Ω から符号を除いて決めること。中心拡大の分裂。 | 19 |
| `CFT/Quantum/ContourComponent.lean` | XV.13 の部品（B）：`QuantumPotential` の積分の各成分が、モードの代数で重み 1 をもつこと。 | 3 |
| `CFT/Quantum/CoupledTensorModes.lean` | 鍵 K3（XV.10-T の線形化）：重力波とゲージ場のテンソルのモードの 2 × 2 の連立方程式と、左右の対称性。 | 17 |
| `CFT/Quantum/CylinderDiracReduction.lean` | 鍵 K2（XV.20 の帰着）：4 次元の計量 Ω²(−dη² + g_{S³}) の質量のない Dirac 方程式を、ℝ × S³ の上の方程式に帰着する。 | 27 |
| `CFT/Quantum/CylinderNoStatic.lean` | 首（円柱）の族：2ℓ² < R² では時間の向きに静的な解がない | 4 |
| `CFT/Quantum/DecayClass.lean` | 多項式 × e^{−j‖f‖} で押さえられる関数の類（VI.8-B の道具）。 | 16 |
| `CFT/Quantum/DilationCore.lean` | VI.6：D̂ の芯と、定義域の全体。 | 22 |
| `CFT/Quantum/DilationDomain.lean` | VI.6：D̂ の定義域を、微分の形で書く。 | 9 |
| `CFT/Quantum/DiracDecisionConsequences.lean` | 基本表現ディラック場 1 味・質量ゼロの定義から従う帰結の組立て | 29 |
| `CFT/Quantum/DiracEigenvalueIdentification.lean` | 単極子のゼロモードと帽子の Dirac 固有値の同定の推論段 | 14 |
| `CFT/Quantum/DiracEndpointAsymptotics.lean` | α-V.5(Z29)の残り:端点の漸近形の摂動評価(主要項 s^{∓κ} から実際の解へ) | 5 |
| `CFT/Quantum/DiracFundamentalDecision.lean` | 基本表現のディラック場 1 味、質量ゼロという定義の帰結 | 45 |
| `CFT/Quantum/DiracLimitPoint.lean` | 鍵 K6（V.5）：端点の Dirac 作用素は limit point（Weyl の交代定理は使わない）。 | 10 |
| `CFT/Quantum/DiracLimitPointCap.lean` | 鍵 K6（V.5）の見出し：帽子の極での Dirac 作用素は limit point。 | 12 |
| `CFT/Quantum/DiracMode.lean` | 質量 m の Dirac 場のモードの断熱展開（V.7 の部品） | 8 |
| `CFT/Quantum/DiracSphereReduction.lean` | 単極子背景での球面上の Dirac 作用素の還元模型。 | 38 |
| `CFT/Quantum/DiracStressCap.lean` | 質量のない Dirac 場の、帽子の時空の上のエネルギー密度と跡（V.7 の部品） | 20 |
| `CFT/Quantum/DiracZeroModeAmplitude.lean` | ディラック零モードと振幅：指数の勘定、片側カイラリティの消滅、 | 36 |
| `CFT/Quantum/DyonNeckAttractor.lean` | 鍵 K1（XI.5、後半）：dyon の首 AdS₂(L) × S²(h) の場の方程式を全部解く。 | 18 |
| `CFT/Quantum/DyonYangMills.lean` | 鍵 K1（XI.5、前半）：dyon のゲージ場から、場の強さ・Yang–Mills 方程式・ディラトンの方程式を計算する。 | 14 |
| `CFT/Quantum/EffectiveCouplingMatching.lean` | 実効結合のマッチング：モード和の有限部、スケール定数の地位、 | 34 |
| `CFT/Quantum/EigenEnergy.lean` | 固有関数の展開の部分和と、残りの直交性（VI.8-B の道具）。 | 14 |
| `CFT/Quantum/EigenEnergyTail.lean` | 固有関数の展開の部分和は、エネルギーでも収束する（VI.8-B の道具）。 | 10 |
| `CFT/Quantum/EigenSystem.lean` | h_f = −ε²∂_f² + (1 − f²)² の固有関数の組（VI.8-B の道具）。 | 5 |
| `CFT/Quantum/EllipsoidArea.lean` | 楕円体の面積と、その 2 次の展開（VII.4 の道具）。 | 2 |
| `CFT/Quantum/EllipsoidCliffordAlgebra.lean` | 鍵 K2（VII.8-C、1/6）：楕円体の Dirac 作用素のための、一点での線形代数。 | 14 |
| `CFT/Quantum/EllipsoidCliffordExistence.lean` | 鍵 K2（VII.8-C、3/6）：Clifford の表現があること（見出しの仮定が空虚でないこと）。 | 7 |
| `CFT/Quantum/EllipsoidCross.lean` | 固有値 λ と −λ の近似の固有スピノルの直交と、ほぼ直交の評価（VII.4 の道具）。 | 11 |
| `CFT/Quantum/EllipsoidDiracOperator.lean` | 鍵 K2（VII.8-C、5/6）：楕円体 M の内部の Dirac 作用素と、点ごとの Lichnerowicz の等式。 | 23 |
| `CFT/Quantum/EllipsoidEnergy.lean` | 近似の固有スピノルのエネルギー（VII.4 の道具）：⟨u, KE u⟩ − λ∫w‖u‖² = O(t³)‖s‖²（`J_est`）。 | 2 |
| `CFT/Quantum/EllipsoidEnergyIntegral.lean` | 2 次の係数 λ₂ を決める積分（VII.4 の道具）。 | 7 |
| `CFT/Quantum/EllipsoidForm.lean` | 楕円体の上の L² の内積と Dirac 作用素（VII.4 の道具）。 | 12 |
| `CFT/Quantum/EllipsoidGaussEquation.lean` | 鍵 K2（VII.8-C、4/6）：楕円体の Levi-Civita 接続・Riemann テンソル・スカラー曲率（Gauss 方程式を計算で示す）。 | 12 |
| `CFT/Quantum/EllipsoidIntrinsic.lean` | 最低固有値 μ を、楕円体の Dirac 作用素 `dirac` だけで書く（VII.4 の道具）。 | 5 |
| `CFT/Quantum/EllipsoidLamExpand.lean` | 定理（VII.4 の主な部品、`Lam_expand`）：面積で規格化した最低固有値の 2 次の展開。 | 2 |
| `CFT/Quantum/EllipsoidLower.lean` | 定理（VII.4 の主な部品、`lower`）：楕円体の Dirac 作用素の、最低固有値の下からの評価。 | 3 |
| `CFT/Quantum/EllipsoidMasslessModes.lean` | 鍵 K2（VII.8-C の見出し、6/6）：凸な楕円体 S^n（n ≥ 2、とくに S⁹）の内部の Dirac 作用素の核は 0。 | 16 |
| `CFT/Quantum/EllipsoidMoments.lean` | 楕円体の族の球面での平均と展開（VII.4 の道具）。 | 19 |
| `CFT/Quantum/EllipsoidMuExpand.lean` | 定理（VII.4 の主な部品、`mu_expand`）：最低固有値の 2 次の展開 ‖μ(t) − λ(t)‖ ≤ C‖t‖³、λ(t) = (N − 1)/2 + λ₂t²。 | 3 |
| `CFT/Quantum/EllipsoidNear.lean` | 近似の固有スピノルと、丸い球の固有スピノルの近さ（VII.4 の道具）。 | 7 |
| `CFT/Quantum/EllipsoidNormal.lean` | 楕円体の法線の Clifford 積と、球面の上の偶奇（VII.4 の道具）。 | 15 |
| `CFT/Quantum/EllipsoidPlane.lean` | 近似の固有空間の上の評価（VII.4 の道具）。 | 7 |
| `CFT/Quantum/EllipsoidPlaneEst.lean` | 近似の固有空間の上の、残りとエネルギーの評価（VII.4 の道具）。 | 4 |
| `CFT/Quantum/EllipsoidPlaneForm.lean` | 近似の固有空間の上の評価を、L² の内積 B の形にする（VII.4 の道具）。 | 2 |
| `CFT/Quantum/EllipsoidQuasiMode.lean` | 楕円体の Dirac 作用素の近似の固有スピノル（VII.4 の道具）。 | 21 |
| `CFT/Quantum/EllipsoidResidual.lean` | 近似の固有スピノルの残り（VII.4 の道具）：‖KE u − λwu‖ = O(t²)‖s‖（`res_est`）。 | 6 |
| `CFT/Quantum/EllipsoidRoot.lean` | n 乗根の 2 次の展開（VII.4 の道具、`root_expand`）：f = 1 + vt² + O(t³) なら f^{1/n} = 1 + (v/n)t² + O(t³)。 | 4 |
| `CFT/Quantum/EllipsoidScale.lean` | 面積で規格化した最低固有値は、相似の拡大で変わらない（VII.4 の道具、`Lam_scale`）。 | 9 |
| `CFT/Quantum/EllipsoidShapeOperator.lean` | 鍵 K2（VII.8-C、2/6）：楕円体 M = {x : ⟨Ax, x⟩ = 1} の単位法線・形作用素・平均曲率と、最大点での 2 階の条件。 | 41 |
| `CFT/Quantum/EllipsoidSphereModel.lean` | 楕円体の Dirac 作用素を、単位球面の上の作用素として書く（VII.4 の道具）。 | 26 |
| `CFT/Quantum/EllipsoidUpper.lean` | 楕円体の Dirac 作用素の最低固有値（絶対値）の定義と、上からの評価（VII.4 の道具）。 | 2 |
| `CFT/Quantum/EllipsoidValues.lean` | 楕円体の Dirac 作用素の近似の固有スピノル：作用素の値（VII.4 の道具）。 | 8 |
| `CFT/Quantum/EllipsoidWeightBounds.lean` | 面積の密度 w が 1 に近いときの、L² の内積 B と ∫⟨·,·⟩ の比較（VII.4 の道具）。 | 6 |
| `CFT/Quantum/EllipsoidWeights.lean` | 楕円体の Dirac 作用素の近似の固有スピノル：重みと展開（VII.4 の道具）。 | 13 |
| `CFT/Quantum/EntropyAreaAssembly.lean` | S 枠 S4：鞍点近似とエントロピー S = β∂_βI − I = A/4G。 | 7 |
| `CFT/Quantum/EntropyPole.lean` | XV.13 の部品（B）：相互作用 U の補正を、指数関数の成分ごとに、ħ について厳密に解く。 | 7 |
| `CFT/Quantum/EntropyTemperatureMagneticAction.lean` | エントロピー・温度・磁荷の Euclid 作用の組立て。 | 7 |
| `CFT/Quantum/EuclideanActionBoundary.lean` | S 枠 S2a：静的で球対称な Euclid 計量 f(r)dτ² + dr²/f(r) + r²dΩ² の、r = R の境界の項（GHY 項）の被積分関数。 | 2 |
| `CFT/Quantum/EulerPontryaginCanonical.lean` | Euler・Pontryagin 係数の正準構造への反映の判定核。 | 29 |
| `CFT/Quantum/EulerPontryaginCoefficients.lean` | 重力の位相項（Euler 項・Pontryagin 項）の係数の地位についての | 27 |
| `CFT/Quantum/EulerPontryaginReading.lean` | 重力の位相項の係数の読み取りについての代数核。四次元では曲率の | 23 |
| `CFT/Quantum/EulerPontryaginReality.lean` | Euler・Pontryagin 係数に対する実条件・部門交換対称性・ | 23 |
| `CFT/Quantum/EulerPontryaginSaddles.lean` | Euler・Pontryagin 係数の鞍点の相対重みとエントロピーの | 27 |
| `CFT/Quantum/ExtremalLimit.lean` | 9-3 極限（エクストリーマル）極限（温度ゼロの極限の半分） | 5 |
| `CFT/Quantum/ExtremalSphereValues.lean` | XIII.4（2）：共形平坦な解の、時間対称で W = r′ の切り口の極値球面では、r″ は 0 か −1/ℓ に限る。 | 2 |
| `CFT/Quantum/ExtremalThroatLength.lean` | 9-3 極限（エクストリーマル）極限の残り：喉の固有距離そのものの発散 | 7 |
| `CFT/Quantum/F1MultiModeFock.lean` | F1 第2段（計画の段3）：多モードの Fock 空間と正準交換関係 | 17 |
| `CFT/Quantum/F1ScalarQuantization.lean` | F1: 共形結合した自由スカラー場を ℝ × S³ で量子化（モード分解 → フォック空間） | 26 |
| `CFT/Quantum/F2CasimirCommute.lean` | F2-2.2a(i)：Casimir C = Σ X_a² が各 X_a と可換 | 6 |
| `CFT/Quantum/F2DiracQuantization.lean` | F2: 自由ディラック場を ℝ × S³ で量子化（有限モードの核） | 34 |
| `CFT/Quantum/F2DiracZeta.lean` | F2 第3段（計画の段7）：S³ のディラック場の零点 E₀ = 17/960 | 14 |
| `CFT/Quantum/F2HarmonicDimension.lean` | F2-1.2 / F3-1.2： | 5 |
| `CFT/Quantum/F2JordanWignerGeneral.lean` | F2 第2段（計画の段4）：一般の N モードの Jordan–Wigner | 14 |
| `CFT/Quantum/F2Laplacian.lean` | F2-1.1a / F2-2.2b の共通基盤： | 16 |
| `CFT/Quantum/F3MaxwellYMQuantization.lean` | F3: 自由マクスウェル場・線形化した YM 場の S³ 上の量子化 | 27 |
| `CFT/Quantum/F3VectorSpectrum.lean` | F3 第2段（計画の段8）：S³ のベクトル場（マクスウェル場）のスペクトルの導出 | 25 |
| `CFT/Quantum/F4CasimirAnomalyMatch.lean` | F4: 真空エネルギー（S³ のカシミール効果）とトレースアノマリーの照合 | 26 |
| `CFT/Quantum/F4Closure.lean` | F4 の閉じ：S³ の真空エネルギーとトレースアノマリーの照合の結論 | 15 |
| `CFT/Quantum/F5ConformalTolman.lean` | F5:共形変換でトールマン宇宙へ移す(共形な場では粒子生成 0) | 24 |
| `CFT/Quantum/F6AnalyticContinuation.lean` | F6 第2段（計画の段6）：ホーキング温度の解析接続そのもの | 11 |
| `CFT/Quantum/F6HawkingModes.lean` | F6: ホーキング温度を「周期の規則」なしでモードの解析から | 24 |
| `CFT/Quantum/F7InputsClosure.lean` | C-8（外部定理依存の幾何学内閉鎖）：F7 の入力3点の自前化 | 17 |
| `CFT/Quantum/F7MeronOneLoop.lean` | F7 第2段（計画の段10）：b₀ = 22/3 を S³ 上のメロンの 1 ループから導く | 18 |
| `CFT/Quantum/F7RunningCoupling.lean` | F7: 相互作用 — 摂動論と 1 ループの結合定数の走り | 23 |
| `CFT/Quantum/FRWCurvature.lean` | 計量 a(η)²(−dη² + dΩ₃) の曲率：Levi-Civita の公式から R・Gauss–Bonnet の密度・□ を出す（V.7 の部品） | 11 |
| `CFT/Quantum/FRWQuantumStress.lean` | α-V.7 (Z31):閉じた FRW の上の量子場の応力と半古典的な反作用(曲率から計算する版) | 14 |
| `CFT/Quantum/FermionDiracSpectrum.lean` | Dirac 場を含める(4 項目)と、体積一定の条件 | 21 |
| `CFT/Quantum/FermionTorsionAnomaly.lean` | 命題 3：フェルミオンを入れたとき ― 捩れ、ホルスト項、SU(2) の大域アノマリー | 10 |
| `CFT/Quantum/FieldRealization.lean` | XV.13 の部品（B）：左右の振動子から正準交換関係をみたす場の係数を作り、左右両方の拘束を得る具体例。 | 9 |
| `CFT/Quantum/FiniteCouplingLevel.lean` | XII.8：一様な YM のハミルトニアン H_K = p²/(4K) + K(1 − f²)²（p = −i d/df）の固有値と、Ω の準位 n + ½。 | 6 |
| `CFT/Quantum/FiniteWave.lean` | 固有関数の有限和の波（VI.8-B の道具）。 | 9 |
| `CFT/Quantum/FirstOrder.lean` | XV.13 の部品（C）：W も動かしたときの、U の 1 次の解の形。 | 2 |
| `CFT/Quantum/FischerHarmonicDimension.lean` | 外部依存 C-7・B-16 の自前化 | 9 |
| `CFT/Quantum/FlowInvOpen.lean` | 極限の測度の流れによる不変：軌道が O にとどまるだけでよい（VI.8）。 | 8 |
| `CFT/Quantum/FockCompletion.lean` | Fock 空間の完備化 | 18 |
| `CFT/Quantum/FoldyWouthuysenExact.lean` | α-V.1 (Z17):自由 Dirac 作用素の Foldy–Wouthuysen 変換(厳密) | 1 |
| `CFT/Quantum/FoldyWouthuysenExpansion.lean` | α-V.1 (Z17):Dirac 方程式から Pauli 方程式へ。Foldy–Wouthuysen の展開の次数を明示する | 18 |
| `CFT/Quantum/FoldyWouthuysenSecond.lean` | 独立監査の指摘を受けた補強:α-V.1(Z17、Foldy–Wouthuysen) | 5 |
| `CFT/Quantum/FoldyWouthuysenStaticField.lean` | 静的な外場の中の Foldy–Wouthuysen 変換を、実際の微分作用素の行列で書く | 61 |
| `CFT/Quantum/FormalSolution.lean` | XV.13 の部品（C）：U についての形式的べき級数の解。何が足りれば全部の次数で解があるか。 | 5 |
| `CFT/Quantum/FrameEinsteinAttr.lean` | 鍵 K3（XV.9 の線形化）：`FrameEinsteinLinear` の表を引くための simp 集合の宣言。数学の内容はない。 | 0 |
| `CFT/Quantum/FrameEinsteinLinear.lean` | 鍵 K3（XV.9 の線形化）：帽子の上のテンソルの摂動についての Einstein テンソルの 1 次の項（代数の部分）。 | 153 |
| `CFT/Quantum/FrameStressLinear.lean` | 鍵 K3（XV.10-T の線形化）：帽子の上のゲージ場の応力テンソルの 1 次の項（代数の部分）。 | 31 |
| `CFT/Quantum/FrameYangMillsLinear.lean` | 鍵 K3（XV.10-T の線形化）：帽子の上のゲージ場のテンソルの摂動についての Yang–Mills 方程式の 1 次の項（代数の部分）。 | 123 |
| `CFT/Quantum/FreeFieldForm.lean` | XV.13 の部品：球対称な EYM の拘束の、自由場の形（古典、点ごと）。 | 13 |
| `CFT/Quantum/FwBetaNeckAssembly.lean` | FW 変換、背景場の β 関数の項、首の量子応力の組立て | 6 |
| `CFT/Quantum/GaugeCurvature.lean` | F2-5.2 : gauge curvature and flat vacua. | 10 |
| `CFT/Quantum/GaugeFieldRealization.lean` | 鍵 K1（共通の土台）：磁気の ansatz のゲージ場の微分の表 `ymdA` が、実際の偏微分であること。 | 1 |
| `CFT/Quantum/GaugeInvariantL0.lean` | 命題 4 の続き 2：l = 0 の 9 次元をゲージ不変に厳密に解く | 6 |
| `CFT/Quantum/GaugePerturbation.lean` | 鍵 K3（XV.10-T の線形化）：帽子の上の重力波と混ざるゲージ場の摂動の方程式を、Yang–Mills 方程式の微分から導く。 | 18 |
| `CFT/Quantum/GaussMoments.lean` | はじめの波束の大きさとモーメント（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/GaussPacket.lean` | はじめの波束 u₀(f) = (πε)^{−1/4}exp(−y²/2ε + iPy/ε)、y = f − c（VI.8-B の道具）。 | 20 |
| `CFT/Quantum/GeometryRederivation.lean` | 段1〜3の外からの入力に関係する代数・解析の断片を、この幾何（四元数 ℍ と複素四元数 H_ℂ = ℍ ⊗ ℂ）の言葉で確かめる | 11 |
| `CFT/Quantum/GhostCentral.lean` | XV.13 の部品（B）：ゴースト b, c の中心電荷 −26 と、片方の向き・U = 0 で余分な項が 0 になること。 | 34 |
| `CFT/Quantum/GravitonFock.lean` | 鍵 K3（XV.9 の Fock 空間）：独立な振動子の組の量子化。 | 58 |
| `CFT/Quantum/GravitonHeadline.lean` | 鍵 K3（XV.9 の見出し）：帽子の幾何（a″ = −a）の上の重力波と、その Fock 空間。 | 14 |
| `CFT/Quantum/GravitonModeGeneralSolution.lean` | 帽子の上の重力波のモード：方程式の同値、一般解、三つの系列の比較 | 4 |
| `CFT/Quantum/GravityCentral.lean` | XV.13 の部品（B）：重力の組 (X, ρ) と W の、無限個のモードをもつ拘束の中心電荷。 | 22 |
| `CFT/Quantum/GroundLevelBound.lean` | XII.8（n = 0）：H_K = p²/(4K) + K(1 − f²)² の、2 回微分可能な L² の固有関数の固有値は、どの K > 0 でも ½ より大きい | 24 |
| `CFT/Quantum/H1BilocalAction.lean` | H1 ホログラフィー・第2段 (b) (H1-2b) : | 21 |
| `CFT/Quantum/H1MatterCoupling.lean` | H1 ホログラフィー・第2段 (a) (H1-2a) : | 22 |
| `CFT/Quantum/H1SchwarzianMatch.lean` | H1 BR 側の 1 次元の双対（シュワルツィアン）とミニ超空間の照合・第1段 (H1-1) | 14 |
| `CFT/Quantum/H2WormholeThroat.lean` | H2 トールマン側のユークリッド・ワームホール・第1段 (H2-1) | 18 |
| `CFT/Quantum/H3CondensationEndpoint.lean` | H3 BR 側の W モードの不安定性・第2段 (a) (H3-2a) | 18 |
| `CFT/Quantum/H3WModeCondensation.lean` | H3 BR 側の W モードの不安定性（BF 限界の破れ）の行き先・第1段 (H3-1) | 14 |
| `CFT/Quantum/HawkingPageAction.lean` | 鍵 K5（XI.6）：負の宇宙定数の空間で、自由エネルギーと温度の式を方程式と作用から導く。 | 18 |
| `CFT/Quantum/HeatKernelA4Derivation.lean` | α-V.7(Z31):a₄ の閉じた導出(Gilkey の公式 + 有限次元の代数) | 10 |
| `CFT/Quantum/HemisphereDiracHeatKernel.lean` | α-V 量子論(Z14〜Z19, Z29, Z31) | 15 |
| `CFT/Quantum/HiggsCapNeck.lean` | 鍵 K1（XI.7）：Higgs 場を入れたときの帽子と首。 | 11 |
| `CFT/Quantum/HiggsLinearized.lean` | 鍵 K1（XI.4）：首 Ω = ℓ/sin χ、W = 0、H = v のまわりの Einstein–Yang–Mills–Higgs の方程式の線形化。 | 13 |
| `CFT/Quantum/HiggsNeckStability.lean` | 鍵 K1（XI.4）：首を Higgs 場で支える。首が厳密な解のままであること、W と Higgs の揺らぎの方程式、 | 1 |
| `CFT/Quantum/HiggsReduction.lean` | 鍵 K1（XI.7・XI.4 の土台）：Higgs 場を入れた Einstein–Yang–Mills–Higgs の方程式の全成分と、縮約の無矛盾性。 | 14 |
| `CFT/Quantum/HilleYosida.lean` | Hille–Yosida の定理（Hilbert 空間、縮小半群）。VI.6 の Stone の定理の向きで使う。 | 37 |
| `CFT/Quantum/HjWkbSigmaExistence.lean` | Hamilton–Jacobi の位相と WKB 波動関数：σ の存在。 | 2 |
| `CFT/Quantum/HomogeneousWave.lean` | XV.13 の部品：x によらない部分で、W を外から与えた定数とした、縮約した方程式の厳密な解。 | 12 |
| `CFT/Quantum/HopfDegree.lean` | IX.34 の 3 段目(前半):縁で一定値 i をとる正方形 g : ℝ² → S² の次数 k | 24 |
| `CFT/Quantum/HopfDegreeAlgebra.lean` | IX.34 の 3 段目(後半):次数の足し算、次数 0 なら自明、次数 1 の例 | 14 |
| `CFT/Quantum/HopfDegreeIntegral.lean` | IX.34 の 5 段目(後半):次数 = (1/4π)∫∫ g·(∂_x g × ∂_y g) dx dy | 10 |
| `CFT/Quantum/HopfHedgehog.lean` | IX.34 の 6 段目:はりねずみ n̂ = x̂ の次数 1、SU(2)/U(1) = S²、次数と磁荷 | 25 |
| `CFT/Quantum/HopfLift.lean` | IX.34 の 1 段目:四元数の回転 R(y', y) と、S² の中の動きの S³ への持ち上げ | 9 |
| `CFT/Quantum/HopfSmoothLift.lean` | IX.34 の 5 段目(前半):C² 級の正方形 g の、C² 級の持ち上げ Q | 2 |
| `CFT/Quantum/HopfSquareNull.lean` | IX.34 の 2 段目:S³ の中では、2 次元以下の媒介変数の族を、値 1 の点を止めたまま 1 につぶせる(π₂(S³) = 0 の中身) | 2 |
| `CFT/Quantum/IdempotentRankTrace.lean` | F2-4.2 : rank of an idempotent = its trace. | 2 |
| `CFT/Quantum/ImaginaryCharge.lean` | XV.13 の部品（B）：b を虚軸に取った U の成分の積。 | 6 |
| `CFT/Quantum/InfinitesimalCounterexample.lean` | VI.6：稠密な定義域の上の無限小の交換関係だけでは、積分した形は出ない（反例）。 | 29 |
| `CFT/Quantum/InitialPacket.lean` | はじめの波束を固有関数の有限和で切ったものの変調エネルギー（VI.8-B の道具）。 | 6 |
| `CFT/Quantum/InvLocal.lean` | 測度は流れで不変（VI.8）：一般の U の場合。 | 5 |
| `CFT/Quantum/InvMeasure.lean` | 測度は流れで不変（VI.8）：大域 Lipschitz な場の場合。 | 11 |
| `CFT/Quantum/JTFromReduction.lean` | α-IX.10〜IX.15:首の量子重力(球対称の縮約 → JT 重力、基底のエントロピー、Schwarzian、1 ループ) | 16 |
| `CFT/Quantum/JuttnerMaxwell.lean` | 鍵 K5（IX.27）：規格化した 3 次元の Jüttner 分布の、非相対論の極限。 | 17 |
| `CFT/Quantum/KMSFluctuationDissipation.lean` | α-IX.26 KMS 条件、α-IX.30 揺動散逸の関係(有限系)、α-IX.28 Planck の積分 | 6 |
| `CFT/Quantum/KantowskiSachsWDW.lean` | 首の側の量子重力の方程式:Kantowski–Sachs 型のミニ超空間 | 10 |
| `CFT/Quantum/KappaMeronZeroPoint.lean` | 命題 4：背景 f によって変わる零点と、結合を評価するスケール κ | 6 |
| `CFT/Quantum/LeftInvariantFrame.lean` | 鍵 K1（X.11-B・X.11）：S³ の左不変な枠 e^a を、超球座標 (χ, θ, φ) の実際の関数として作る。 | 21 |
| `CFT/Quantum/LiftingSteps.lean` | 各点の水準から積分・開集合の水準への持上げ | 3 |
| `CFT/Quantum/LongNeckHeadline.lean` | IX.14 の見出し：長い首（L/ℓ ≫ 1）の Schwarzian の熱力学。 | 9 |
| `CFT/Quantum/LongNeckSchwarzianAssembly.lean` | 長い首の範囲と Schwarzian 熱力学の組立て | 8 |
| `CFT/Quantum/LorentzFrameDirac.lean` | 鍵 K2（XV.20 とスピノルの項目の土台）：Lorentz 計量（一般の符号）の正規直交枠の Dirac 作用素と、その共形共変性。 | 10 |
| `CFT/Quantum/MagneticCanonicalWeights.lean` | 磁荷の正準集団での重みと W の Landau 関数の組立て | 9 |
| `CFT/Quantum/MagneticChargeThermo.lean` | 独立監査の指摘を受けた作り直し:α-IX.24、IX.27、IX.30、IX.33、IX.34 | 19 |
| `CFT/Quantum/MagneticPhaseSelection.lean` | 鍵 K5（IX.33）：磁荷を固定した正準集団での枝の選択と、W の凝縮の流れ。G = 1。 | 14 |
| `CFT/Quantum/MassAction.lean` | XV.13 の部品（A）：W を定数で止めた部分の、拘束の汎関数としての解 S_m。 | 6 |
| `CFT/Quantum/MassActionSolve.lean` | XV.13 の部品（A）：S_m と拘束の関係、一階の形の量子の方程式の解。説明は `MassAction` の冒頭。 | 9 |
| `CFT/Quantum/MeasureCut.lean` | 半古典極限の測度表示：局所化（VI.8）。 | 8 |
| `CFT/Quantum/MeasureLimit.lean` | 半古典極限の測度表示（VI.8）。 | 7 |
| `CFT/Quantum/MeasureMain.lean` | 半古典極限の測度（VI.8）：まとめ。 | 3 |
| `CFT/Quantum/MeasurePositive.lean` | 正の試験関数（VI.8）。 | 11 |
| `CFT/Quantum/MeasureSupport.lean` | 極限の測度は拘束面 h = 0 の上にある（VI.8）。 | 2 |
| `CFT/Quantum/MeasureSymbol.lean` | 半古典極限の測度表示：試験関数の Fourier 変換（VI.8）。 | 13 |
| `CFT/Quantum/MeasureTempered.lean` | 極限の測度の一意性：有限の条件を可積分の条件に弱め、載る条件を外したときの測度の全体を決める（VI.8）。 | 23 |
| `CFT/Quantum/MeasureUnique.lean` | 極限の測度は一つ（VI.8）。 | 9 |
| `CFT/Quantum/MeronAction.lean` | メロンの背景のまわりの Yang–Mills の作用の二次の変分（V.7′ の部品） | 11 |
| `CFT/Quantum/MeronFields.lean` | S³ の上の実際の関数での揺らぎ（V.7′ の部品） | 29 |
| `CFT/Quantum/MeronHeadline.lean` | V.7′：背景 SU(2) 場の揺らぎと、走る結合定数・反作用（組立て） | 3 |
| `CFT/Quantum/MeronLevels.lean` | S³ の上の実際の関数の空間でのメロンのスペクトル（V.7′ の部品） | 26 |
| `CFT/Quantum/MeronModeCount.lean` | メロンの重複度の並べ直し（V.7′ の部品） | 9 |
| `CFT/Quantum/MeronModeSum.lean` | メロンの背景のモードの和と、真空のモードの和の差（V.7′ の部品） | 9 |
| `CFT/Quantum/MeronSpectrum.lean` | メロンの背景の揺らぎの作用素のスペクトル（V.7′ の部品） | 37 |
| `CFT/Quantum/MinisuperspaceBoundaryTerms.lean` | α-IV.12 (Z13) の補強:縮約作用の境界項・規格化・Legendre 変換の正則性・超計量 | 15 |
| `CFT/Quantum/MinisuperspaceEulerLagrange.lean` | 命題集 `LEAN_GAP_TREES.md` 1-2b/c/d（ゲージ Ṅ = 0、N は定数）： | 12 |
| `CFT/Quantum/MinisuperspaceNeckAction.lean` | α-IV.12 / α-VI.4 の土台:首の縮約作用を 4 次元の作用から導く | 8 |
| `CFT/Quantum/MinisuperspaceVariation.lean` | 命題集 `LEAN_GAP_TREES.md` 1-2a（demos/Gap12a.lean から取り込み）： | 2 |
| `CFT/Quantum/MixingSelection.lean` | 鍵 K3（XV.10-T の選択則）：重力波の TT テンソルと同じ量子数をもつゲージ場の摂動は、ちょうど一つ。 | 15 |
| `CFT/Quantum/ModeBridge.lean` | XV.13 の部品（B）：モードの代数の U_s と、関数の上の U(θ) が同じものであること。 | 17 |
| `CFT/Quantum/ModeTimeEvolution.lean` | 命題集 `LEAN_GAP_TREES.md` 7-3（摂動の時間発展）の単一モード核： | 8 |
| `CFT/Quantum/ModulatedBounds.lean` | 変調エネルギーの各項の大きさ（VI.8-B の道具）。 | 8 |
| `CFT/Quantum/ModulatedEnergy.lean` | 四次の振動子の波束が古典の軌道に沿うこと：変調エネルギーの各点の恒等式（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/ModulatedFlux.lean` | 変調エネルギーの流れの項の微分と、大きさの評価（VI.8-B の道具）。 | 3 |
| `CFT/Quantum/ModulatedGrowth.lean` | 変調エネルギーの成長の評価（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/MollEst.lean` | 磨きの評価（VI.8、流れによる不変の道具）。 | 18 |
| `CFT/Quantum/MollHat.lean` | 磨いた関数は試験関数の Fourier 変換（VI.8、流れによる不変の道具）。 | 10 |
| `CFT/Quantum/MollInv.lean` | 流れで積分は変わらない（VI.8）。 | 5 |
| `CFT/Quantum/MollKernel.lean` | 磨きの核（VI.8、流れによる不変の道具）。 | 9 |
| `CFT/Quantum/MollStep.lean` | 流れにそった b̂ の二次の展開（VI.8、流れによる不変の道具）。 | 4 |
| `CFT/Quantum/MollTest.lean` | 磨いた関数の、もとの試験関数（VI.8、流れによる不変の道具）。 | 12 |
| `CFT/Quantum/MomentumSpaceMetrics.lean` | 鍵 K2（V.1 の補足）：開球の二つの計量は、運動量空間の量子計量と質量殻の誘導計量である。 | 2 |
| `CFT/Quantum/MonopoleBounds.lean` | XI.7-B の重力の部分、2 段目の準備:基本解の大きさの評価(r > 0) | 27 |
| `CFT/Quantum/MonopoleCentre.lean` | XI.7-B の重力の部分、7 段目:中心での滑らかさ(s = r² の方程式の系) | 36 |
| `CFT/Quantum/MonopoleCentreBounds.lean` | XI.7-B の重力の部分、7 段目の続き:動径の方程式の解から、中心の系 Sys の仮定を出す | 33 |
| `CFT/Quantum/MonopoleConstants.lean` | XI.7-B の補い:評価の定数を具体的な数で書く | 52 |
| `CFT/Quantum/MonopoleDiracBase.lean` | 鍵 K2（VII.7）：S² の単極子の Dirac 方程式で使う関数（部品 1）。 | 28 |
| `CFT/Quantum/MonopoleDiracGauge.lean` | 鍵 K2（VII.7）：単極子の束の大域的な切断、磁束、Dirac 作用素の二乗（部品 3）。 | 15 |
| `CFT/Quantum/MonopoleDiracOperator.lean` | 鍵 K2（VII.7）：S² の単極子の Dirac 作用素（部品 2）。枠の Dirac 作用素 `FrameDirac.dirac` から実際に作る。 | 19 |
| `CFT/Quantum/MonopoleEinstein.lean` | XI.7-B の重力の部分、6 段目の後半:Einstein の 16 成分と、4 次元の方程式の解の存在 | 16 |
| `CFT/Quantum/MonopoleEnergy.lean` | XI.7-B の 3 段目:Prasad–Sommerfield 解のエネルギー 4π と、遠方での磁場の流束 | 19 |
| `CFT/Quantum/MonopoleExplicit.lean` | XI.7-B の補い:重力を入れた動径の方程式の解は、結合 α² = 4πG = ε²、0 < ε < 10⁻¹⁶ のすべてで存在する | 5 |
| `CFT/Quantum/MonopoleExplicitSolution.lean` | XI.7-B の補い:0 < ε < 10⁻¹⁶ のすべてで、4 次元の方程式の全成分をみたす滑らかな単極子がある | 2 |
| `CFT/Quantum/MonopoleField.lean` | XI.7-B の 2 段目:Prasad–Sommerfield 解を ℝ³ の場として書く(中心でも滑らか) | 29 |
| `CFT/Quantum/MonopoleFixedPoint.lean` | XI.7-B の重力の部分、4 段目:小さい結合での不動点の存在 | 43 |
| `CFT/Quantum/MonopoleFourDim.lean` | XI.7-B の重力の部分、6 段目:動径の方程式の解は、4 次元の Einstein–Yang–Mills–Higgs の方程式の全成分をみたす | 10 |
| `CFT/Quantum/MonopoleGravity.lean` | XI.7-B の重力の部分、5 段目:小さい結合で、重力を入れた単極子の動径の方程式の解がある | 20 |
| `CFT/Quantum/MonopoleGravityLinear.lean` | XI.7-B の重力の部分、1 段目:Prasad–Sommerfield 解のまわりの線形化の、具体的な基本解 | 18 |
| `CFT/Quantum/MonopoleGreen.lean` | XI.7-B の重力の部分、2 段目:線形化した方程式を解く積分の式と、その重みつきの評価 | 56 |
| `CFT/Quantum/MonopoleHeadline.lean` | XI.7-B の見出し:Higgs が一様でない帽子 = 単極子の芯 | 1 |
| `CFT/Quantum/MonopoleModeAnalysis.lean` | 鍵 K2（VII.7）：成分の方程式の L² の解の完全性（部品 4）。 | 17 |
| `CFT/Quantum/MonopoleProfile.lean` | XI.7-B の 1 段目:Prasad–Sommerfield 解の動径関数 W = x/sinh x、h = coth x − 1/x の、中心と遠方 | 30 |
| `CFT/Quantum/MonopoleRegularODE.lean` | XI.7-B の重力の部分、7 段目の準備:s = 0 に特異点をもつ 1 階の方程式の解の滑らかさ | 6 |
| `CFT/Quantum/MonopoleSmooth.lean` | XI.7-B の重力の部分、7 段目の結論:重力を入れた単極子は、中心でも滑らか | 14 |
| `CFT/Quantum/MonopoleSource.lean` | XI.7-B の重力の部分、3 段目:重力から来る源の評価 | 49 |
| `CFT/Quantum/MonopoleUniqueness.lean` | XI.7-B の補い:平坦な解のまわりの、半径が 9ε の重みつきの球の中で、重力を入れた単極子の動径の方程式の解はただ一つ | 23 |
| `CFT/Quantum/MonopoleYangMills.lean` | XI.7-B の 2 段目の続き:Prasad–Sommerfield 解は 2 階の Yang–Mills–Higgs の方程式をみたす | 16 |
| `CFT/Quantum/MonopoleZeroModeComplete.lean` | 鍵 K2（VII.7）：S² の単極子の Dirac 作用素のゼロモードの空間と、その次元（部品 6）。 | 23 |
| `CFT/Quantum/MonopoleZeroModeHeadline.lean` | 鍵 K2（VII.7）：見出し「ゼロモード厳密解、2‖q‖ 個、カイラリティ sign(q)」（S² の単極子の Dirac 方程式）の組立て。 | 8 |
| `CFT/Quantum/MonopoleZeroModePoles.lean` | 鍵 K2（VII.7）：ゼロモードのなめらかさと、極での形（部品 5）。 | 8 |
| `CFT/Quantum/MonopoleZeroModes.lean` | 補強:α-VII.7(Z28-f)単位 S² 上の単極子のゼロモード | 8 |
| `CFT/Quantum/NeckBlackHole.lean` | IX.14 の段 4：4 次元の極限に近いブラックホールと首、永遠のブラックホール、接合の位置。 | 18 |
| `CFT/Quantum/NeckBogoliubov.lean` | XV.13 の部品（C1）：首の上の W の量子の生成。 | 38 |
| `CFT/Quantum/NeckDensityPhaseDegreeAssembly.lean` | 首の揺らぎ・状態密度・相の比較・はりねずみの次数の組立て | 6 |
| `CFT/Quantum/NeckDiracSplit.lean` | XV.22（2）：首の 4 次元の Dirac 方程式を、AdS₂ と S² の部分に分ける。 | 4 |
| `CFT/Quantum/NeckEternal.lean` | IX.14 の段 4′：首と永遠のブラックホールを、一つの曲面 −Y₁² − Y₂² + Y₃² = −1 の中で見る（長さの単位 ℓ）。 | 6 |
| `CFT/Quantum/NeckExactAssembly.lean` | 首 Φ = ℓ² の厳密解と 4 次元の Einstein 方程式の組立て | 3 |
| `CFT/Quantum/NeckFieldSelection.lean` | 鍵 K1（XV.7）：不変性に場の方程式を足すと、首がただ一つに決まる。 | 4 |
| `CFT/Quantum/NeckFrameDirac.lean` | XV.22（1）：首の 4 次元の Dirac 作用素。 | 4 |
| `CFT/Quantum/NeckGauss.lean` | XV.13 の部品（C1）：首の上の W の、時間とともに変わる Gauss 状態。 | 6 |
| `CFT/Quantum/NeckGeometricOptics.lean` | 鍵 K6（X.2）：首 −dt² + cos²(t/ℓ)dz² の上の波、アイコナール方程式、質量ゼロの Hamilton–Jacobi 方程式。 | 17 |
| `CFT/Quantum/NeckGrowthHeadline.lean` | XI.1（2）：首の不安定性の時間スケール。見出しの組立て。 | 4 |
| `CFT/Quantum/NeckGrowthMode.lean` | XI.1（1）：首の上の W のゆらぎの、時間とともに増えるモードの存在と増える速さの下限。 | 6 |
| `CFT/Quantum/NeckHedgehogBijection.lean` | XV.22（7）：場の変換 U は各点で全単射で、φ について一価、成分の絶対値の 2 乗の和を 2 倍にする。 | 16 |
| `CFT/Quantum/NeckHedgehogDirac.lean` | XV.22（6）：ヘッジホッグの場の中の Dirac 作用素（直交座標の枠）と、一方向の単極子の場の中の Dirac 作用素（球面の枠）の対応。 | 39 |
| `CFT/Quantum/NeckHedgehogFields.lean` | XV.22（8）：U による場の対応と、Dirac 方程式の解の対応。 | 35 |
| `CFT/Quantum/NeckHedgehogGauge.lean` | XV.22（5）：ヘッジホッグの場と、一方向の単極子 A³ = cos θ dφ をつなぐゲージ変換。 | 21 |
| `CFT/Quantum/NeckHedgehogModes.lean` | XV.22（9）：球面のゼロモードは、直交座標の枠では ε と (x̂·σ)ε。 | 8 |
| `CFT/Quantum/NeckHedgehogNorm.lean` | XV.22（10）：L² ノルムの対応（体積要素を含む）。 | 8 |
| `CFT/Quantum/NeckHedgehogSolution.lean` | XV.22（11）：0 でない解の例。 | 9 |
| `CFT/Quantum/NeckInvariantConfiguration.lean` | 不変な配位の分類：生成子の作用から不変性の式を導く | 14 |
| `CFT/Quantum/NeckKillingFields.lean` | 鍵 K1（XV.7）：帽子のゲージの対称性 = 首 AdS₂ の無限小の等長変換。 | 15 |
| `CFT/Quantum/NeckKillingSigns.lean` | 首の dilaton が選ぶ Killing ベクトルと温度：温度を仮定しない形 | 3 |
| `CFT/Quantum/NeckLinearModes.lean` | 鍵 K3（XV.6）：首のまわりの線形化した方程式には、ゲージでない解がある。 | 11 |
| `CFT/Quantum/NeckModeEnergy.lean` | 鍵 K1（XI.4 の解析の部分）：首の上の揺らぎ ψ_ηη = ψ_χχ − μψ/sin²χ（端で 0）のエネルギー保存と、 | 8 |
| `CFT/Quantum/NeckModes.lean` | 首 AdS₂ × S² の上の場のモード（V.7-N の部品） | 31 |
| `CFT/Quantum/NeckOpticsRays.lean` | 鍵 K6（X.2）の仕上げ：首 −dt² + cos²(t/ℓ)dz² の上で、波・アイコナール・Hamilton–Jacobi・光線を一つにつなぐ。 | 8 |
| `CFT/Quantum/NeckQuantumHeadline.lean` | V.7-N：首の上の量子応力と反作用（組立て） | 4 |
| `CFT/Quantum/NeckQuantumStress.lean` | α-V.7-N:首 AdS₂ × S² の上の共形場の量子応力とその反作用 | 11 |
| `CFT/Quantum/NeckReductionHeadline.lean` | XV.22（4）：首の上の Dirac 場の見出し。4 次元の質量のない Dirac 方程式は、球面のゼロモードの上で、 | 4 |
| `CFT/Quantum/NeckSeries.lean` | XV.13 の部品（C1）：首の上の W の小さな揺れの方程式 f″ = (κ² + sech²η) f の厳密な解。 | 43 |
| `CFT/Quantum/NeckSpinConnection.lean` | 鍵 K1（XII.4）：首は「回転（S²）× ブースト（AdS₂）」。 | 12 |
| `CFT/Quantum/NeckState.lean` | XV.13 の部品（C）：W = 0 に止めた拘束の、0 でない厳密な解（首の状態）。 | 7 |
| `CFT/Quantum/NeckStress.lean` | 首 AdS₂ × S² の上の共形場の量子応力（V.7-N の部品） | 12 |
| `CFT/Quantum/NeckStressFields.lean` | 首の上の三つの場の量子応力（V.7-N の部品） | 21 |
| `CFT/Quantum/NeckTemperatureSigns.lean` | 首の観測者の加速度と温度：温度があるのは A² + B² − C² ≥ 0 のときだけ | 3 |
| `CFT/Quantum/NeckUniqueOnStrip.lean` | 鍵 K1（XV.7）の訂正：首の一意性を、帯 0 < χ < π の上だけの仮定で述べる。 | 11 |
| `CFT/Quantum/NeckWDWReducedPhase.lean` | α-VI 重力と量子重力(Z33, Z35, Z37, U21′ 監査) | 9 |
| `CFT/Quantum/NeckWModeDimensionAssembly.lean` | 首の W モードの無次元質量とスケーリング次元 | 1 |
| `CFT/Quantum/NeckWave.lean` | XV.13 の部品（A）：首 r = ℓ、W = 0、P_Λ = 0 での、古典の拘束と、x によらない部分の量子の解。 | 2 |
| `CFT/Quantum/NeckZeroModeHeadline.lean` | XV.22（3）：首の上のゼロモードと指数の見出し。 | 3 |
| `CFT/Quantum/NiehYanCouplingIdentification.lean` | Nieh–Yan 型結合の同定：捩れのベクトル部分 v と軸性部分 a の | 26 |
| `CFT/Quantum/NonclosableIntertwiner.lean` | VI.6：可閉でない絡作用素では、内積は一意でない（反例）。 | 19 |
| `CFT/Quantum/NonemptyVI8.lean` | VI.8 の定理の仮定をみたす例。 | 23 |
| `CFT/Quantum/NonextremalThroatLength.lean` | 9-3 極限（エクストリーマル）極限の残り：非極端の場合の固有距離の有限性 | 8 |
| `CFT/Quantum/NullFocusing.lean` | IX.31：焦点を結ぶ定理を、4 次元の計量から導く。 | 14 |
| `CFT/Quantum/NullSplitDecomposition.lean` | 鍵 A（XV.24）：二重に光的な座標での計量の 2+2 分解。 | 11 |
| `CFT/Quantum/NullSplitFieldJet.lean` | 計量の場から作る jet：座標の関数としての計量 g(y)、逆行列の場 gi(y) から、偏微分を実際の微分 | 4 |
| `CFT/Quantum/NullSplitRaychaudhuri.lean` | 鍵 B（XV.24）：ずれのない 2+2 の計量の uu 成分から、拘束（Raychaudhuri の式）を計算する。 | 34 |
| `CFT/Quantum/NumericCertificationAssembly.lean` | 数値確認に依存していた三つの主張を、証明として閉じる形に置き換える。 | 11 |
| `CFT/Quantum/OddDiracIndexMonopoleZeroMode.lean` | 奇数次元の Dirac 作用素の指数と、首の上の単極子ゼロモード。 | 17 |
| `CFT/Quantum/OmegaQuantumGeometry.lean` | 段階 17:残りの命題と、Ω の量子幾何学(α-XV) | 22 |
| `CFT/Quantum/OneConstraint.lean` | XV.13 の部品（C1）：同じ古典の拘束の二つの制限（帽子と首）を、それぞれ量子化する。 | 20 |
| `CFT/Quantum/OrbitInvariants.lean` | VI.6：首の古典の軌道の全部（K = K₀ を含む）と、簡約したシンプレクティック形式。 | 16 |
| `CFT/Quantum/OrbitPlane.lean` | VI.6：首の軌道の空間は平面 ℂ に同相（K = K₀ を含む）。 | 17 |
| `CFT/Quantum/OrbitReduced.lean` | VI.6：首の軌道の空間の接空間と、簡約したシンプレクティック形式 σ。 | 17 |
| `CFT/Quantum/OscillatorHilbert.lean` | XIV.7：Ω の振動子の準位 φ_n は L²(ℝ) の直交系。 | 20 |
| `CFT/Quantum/OscillatorSl2.lean` | XIV.7 の量子の n：Ω の振動子 ĥ = −(1/2M)∂² + (M/2)x² の準位 n + ½。 | 24 |
| `CFT/Quantum/PacketBranch.lean` | 時計 x の窓と、σ = 1 は x が減る枝、σ = −1 は増える枝の二つの枝（VI.8-C の道具）。 | 8 |
| `CFT/Quantum/PacketChoose.lean` | 波束の選び方（VI.8-B の道具）。 | 1 |
| `CFT/Quantum/PacketCircle.lean` | x の側の波束 X_η = (πε)^{−1/4}e^{−R²/4ε}a((R/2)e^{−iη}; x)（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/PacketClock.lean` | VI.8-C：x を時計として読むと、f は古典の軌道の値をとる。 | 4 |
| `CFT/Quantum/PacketClockLimit.lean` | 位置の密度と Klein–Gordon の流れの、半古典極限（VI.8-C の道具）。 | 6 |
| `CFT/Quantum/PacketDeriv.lean` | 厳密な解の x 微分と、その二つの部分（VI.8-C の道具）。 | 11 |
| `CFT/Quantum/PacketEnergy.lean` | はじめの波束の変調エネルギーと、エネルギーの広がり（VI.8-B の道具）。 | 8 |
| `CFT/Quantum/PacketError.lean` | 誤差 Er は ε^{3/4} 以下の大きさ（VI.8-B の道具）。κ は √ε の大きさなので、Er/κ → 0。 | 3 |
| `CFT/Quantum/PacketEvolved.lean` | f の側の波束 u_η = Σ_{i∈s}c_ie^{iν_iη}χ_i は、古典の軌道の点 (c(η), P(η)) に集まっている（VI.8-B の道具）。 | 6 |
| `CFT/Quantum/PacketExpect.lean` | 重ね合わせ Ψ₀ = ∫_{−π}^{π}ψ_ηdη での期待値（VI.8-B・C の道具）。 | 5 |
| `CFT/Quantum/PacketFamily.lean` | 波束の族 ψ_η と、作用素をかけた族 T_bψ_η（VI.8-B の道具）。 | 17 |
| `CFT/Quantum/PacketGauss.lean` | Gauss 型の波束は、位相空間の一点に集まった波束（`Loc`）である（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/PacketKappa.lean` | 重なりの定数 κ は正の実数で、√ε の大きさ（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketLimit.lean` | 半古典極限：厳密な解の族の W_ε(b) は、古典の軌道に沿った b̂ の積分に収束する（VI.8-B）。 | 7 |
| `CFT/Quantum/PacketMain.lean` | 厳密な解 Ψ の W_ε(b) と、軌道に沿った積分の差（VI.8-B の道具）。 | 10 |
| `CFT/Quantum/PacketMult.lean` | 位置の関数 m(x, f) と運動量 −iε∂_x を、集まった波束にかける（VI.8-C の道具）。 | 4 |
| `CFT/Quantum/PacketObs.lean` | 観測量の期待値：Ψ₀ からΨ への差し替え（VI.8-C の道具）。 | 2 |
| `CFT/Quantum/PacketObsEst.lean` | 厳密な解での観測量の期待値（VI.8-C の道具）。 | 7 |
| `CFT/Quantum/PacketOperator.lean` | 位相空間の関数 b に対応する作用素を、集まった波束にかける（VI.8-B の道具）。 | 11 |
| `CFT/Quantum/PacketOrbit.lean` | 拘束面 h = 0 の上のどの流れも、x = R cos(η − η₀) の形で、VI.8-B の軌道の形になる（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketOverlap.lean` | 積の波束 ψ_η(x, f) = X_η(x)u_η(f) の内積（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketPosition.lean` | 二つの波束の積の位置の集中（VI.8-B の道具）。 | 2 |
| `CFT/Quantum/PacketRay.lean` | 半直線の部分は、x ≥ 0 で指数的に小さい（VI.8-B の道具）。 | 3 |
| `CFT/Quantum/PacketRayDeriv.lean` | 半直線の部分の x 微分も、x ≥ 0 で指数的に小さい（VI.8-C の道具）。 | 1 |
| `CFT/Quantum/PacketRayGen.lean` | 固有関数の和 Σg_i(x)χ_i(f) の、x > 0 での大きさ（VI.8-C の道具）。 | 6 |
| `CFT/Quantum/PacketRayInt.lean` | 半直線の部分の、x > 0 での全体の大きさ（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketRealize.lean` | VI.8-B：どの古典の宇宙も、Wheeler–DeWitt 方程式の厳密な解の半古典極限として現れる。 | 3 |
| `CFT/Quantum/PacketShift.lean` | 位相空間の一点に集まった波束と、その平行移動（VI.8-B の道具）。 | 6 |
| `CFT/Quantum/PacketShiftInt.lean` | 平行移動の評価と、二つの波束の積（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketSolution.lean` | Ψ = N Σc_iφ_{ν_i}(x)χ_i(f) は、平面全体で C² 級の厳密な解である（VI.8-B の道具）。 | 7 |
| `CFT/Quantum/PacketSpread.lean` | はじめの波束のエネルギーの広がり（VI.8-B の道具）。 | 6 |
| `CFT/Quantum/PacketState.lean` | 厳密な解 Ψ = N Σc_iφ_{ν_i}(x)χ_i(f) と、その二つの部分（VI.8-B の道具）。 | 3 |
| `CFT/Quantum/PacketTest.lean` | 試験関数 b ∈ C_c^∞((x > 0) × ℝ²) は、VI.8-B の記号の条件をみたす（VI.8-B の道具）。 | 5 |
| `CFT/Quantum/PacketWigDiff.lean` | 小さい部分 Ψ_r を足しても、W_ε(b) はほとんど変わらない（VI.8-B の道具）。 | 3 |
| `CFT/Quantum/PacketWigner.lean` | 二点関数の積分 W_ε(b) = ∬b(q, y)Ψ(q + εy/2)conjΨ(q − εy/2) は、作用素 T_b の期待値（VI.8-B の道具）。 | 4 |
| `CFT/Quantum/PacketWindow.lean` | 厳密な解の、位置の密度と Klein–Gordon の流れ（VI.8-C の道具）。 | 9 |
| `CFT/Quantum/ParityPullback.lean` | 鍵 K3（XV.10-T のパリティ）：S³ の反転 p → p⁻¹ = p̄ の引き戻しは、TT テンソルの二つのヘリシティを入れかえる。 | 31 |
| `CFT/Quantum/PhysicalBranchAffine.lean` | α-VI.6 (Z35)・α-VI.8 (Z37) の補強:物理的な枝、affine 量子化、停留位相の条件 | 12 |
| `CFT/Quantum/PhysicalInnerProductAssembly.lean` | 物理的内積の一意性（P1〜P3 のもとで）: 組立て | 3 |
| `CFT/Quantum/PhysicalInnerProductIntegral.lean` | 5-6 物理的内積の正定値性（積分表示） | 7 |
| `CFT/Quantum/PhysicalInnerProductStates.lean` | α-VI.6 (Z35) 物理的な内積 / α-VI.8 (Z37) 半古典極限 | 7 |
| `CFT/Quantum/PhysicalInnerProductUniquenessAssembly.lean` | 物理的内積の一意性：古典的な簡約位相空間から標準実現と条件付き一意性まで。 | 7 |
| `CFT/Quantum/PhysicalStateUnique.lean` | XV.8 (b) の量子の部分：互いに可換な一次の拘束を位置の演算子 x₁, x₂, x₃ とする表現での、Dirac の手続き。 | 11 |
| `CFT/Quantum/PiTwoHeadline.lean` | IX.34 の見出し:はりねずみの次数 = 1、π₂(S²) = ℤ、次数と磁荷 | 1 |
| `CFT/Quantum/PiTwoSphere.lean` | IX.34 の 4 段目:π₂(S²) ≅ ℤ(Mathlib のホモトピー群で) | 20 |
| `CFT/Quantum/PointSplit.lean` | XV.13 の部品（B）：モードの切断をはずした U(θ)U(θ′) と、拘束の g² の項。 | 38 |
| `CFT/Quantum/Q1CanonicalCommutator.lean` | Q1 : 正準交換関係 [x, p] = iħ の i は、ℍ_ℂ の複素構造のどれか | 30 |
| `CFT/Quantum/Q2SchrodingerLimit.lean` | Q2: シュレディンガー方程式 — ディラック → パウリの先、スピンのない非相対論極限 | 25 |
| `CFT/Quantum/Q3AprimaAssembly.lean` | Q3:水素原子 ― 第49段(波束上の期待値としての古典対応・第16段: | 8 |
| `CFT/Quantum/Q3AprimaUniform.lean` | Q3:水素原子 ― 第53段(波束上の期待値としての古典対応・第18段: | 6 |
| `CFT/Quantum/Q3Erf.lean` | Q3:水素原子 ― 第42段(波束上の期待値としての古典対応・第11段: | 15 |
| `CFT/Quantum/Q3FockKernel.lean` | Q3 第10段（計画の段9）：水素原子の Fock 射影の解析部分 | 22 |
| `CFT/Quantum/Q3FockProjection.lean` | Q3:水素原子 ― Fock の立体射影、第2段(調和性への代数核) | 31 |
| `CFT/Quantum/Q3HydrogenSO4.lean` | Q3:水素原子 ― 束縛状態 = S³ 上の調和関数(Fock の SO(4))、第1段(代数核) | 38 |
| `CFT/Quantum/Q3LLCommutator.lean` | Q3:水素原子 ― 第27段(関数模型での [L_i, L_j]) | 2 |
| `CFT/Quantum/Q3LRLClassicalLimit.lean` | Q3:水素原子 ― 第30段(関数模型での ħ → 0 の古典極限) | 14 |
| `CFT/Quantum/Q3LRLConservation.lean` | Q3:水素原子 ― Fock の立体射影、第6段(古典 LRL ベクトルの保存の代数核) | 21 |
| `CFT/Quantum/Q3LRLRadialUnit.lean` | Q3:水素原子 ― 第23段(-mk r̂ 項の微分・回転代数) | 24 |
| `CFT/Quantum/Q3LRLSymmetrization.lean` | Q3:水素原子 ― 第19段(量子 LRL から古典 LRL への対称化極限) | 30 |
| `CFT/Quantum/Q3LRLTimeDerivative.lean` | Q3:水素原子 ― Fock の立体射影、第7段(dA/dt = 0 の時間微分形) | 20 |
| `CFT/Quantum/Q3LRLVectorC.lean` | Q3:水素原子 ― 第29段(関数模型での [L, p×L]・[L, sym]・[L, A'] の組立て) | 8 |
| `CFT/Quantum/Q3LRLVectorProperty.lean` | Q3:水素原子 ― 第24段(量子 LRL のベクトル性:多項式模型) | 56 |
| `CFT/Quantum/Q3LSymCommutator.lean` | Q3:水素原子 ― 第28段(関数模型での [L_i, sym_j] と [L_i, A'_j] の組立て) | 10 |
| `CFT/Quantum/Q3OpNormUnbounded.lean` | Q3:水素原子 ― 第54段(波束上の期待値としての古典対応・第20段: | 4 |
| `CFT/Quantum/Q3OperatorCommutators.lean` | Q3:水素原子 ― Fock の立体射影、第4段(作用素版の交換関係) | 49 |
| `CFT/Quantum/Q3RadialMean.lean` | Q3:水素原子 ― 第43段(波束上の期待値としての古典対応・第13段: | 17 |
| `CFT/Quantum/Q3RotGenDeriv.lean` | Q3:水素原子 ― 第26段(回転生成子の微分公式と関数模型での [L, p]) | 10 |
| `CFT/Quantum/Q3RotationFrame.lean` | Q3:水素原子 ― 第45段(波束上の期待値としての古典対応・第15段: | 13 |
| `CFT/Quantum/Q3RotationInvariance.lean` | Q3:水素原子 ― Fock の立体射影、第5段(回転不変性:[R_{ij}, Δ_{S³}] = 0) | 41 |
| `CFT/Quantum/Q3SliceClairaut.lean` | Q3:水素原子 ― 第25段(関数模型への移し替え 第1段:スライス版 Clairaut) | 8 |
| `CFT/Quantum/Q3SphericalFubini.lean` | Q3-46: ⟨r̂⟩ の球座標 Fubini 組み立て. 変更変数で箱上の積分に帰着し, | 27 |
| `CFT/Quantum/Q3SphericalLaplacian.lean` | Q3:水素原子 ― Fock の立体射影、第3段(Δ_{S³} 固有方程式の多項式核) | 34 |
| `CFT/Quantum/Q3SphericalLaplacianAxisym.lean` | Q3:水素原子 ― Fock の立体射影、第9段(超球座標での Δ_{S³} の軸対称表示と | 24 |
| `CFT/Quantum/Q3SphericalLaplacianAxisymCubic.lean` | Q3:水素原子 ― Fock の立体射影、第10段(超球座標での Δ_{S³} の軸対称表示と | 9 |
| `CFT/Quantum/Q3SphericalLaplacianBridge.lean` | Q3:水素原子 ― Fock の立体射影、第14段(超球座標での Δ_{S³} の軸対称表示と | 5 |
| `CFT/Quantum/Q3SphericalLaplacianBridgeFull.lean` | Q3:水素原子 ― Fock の立体射影、第20段(超球座標での Δ_{S³} の全表示と | 6 |
| `CFT/Quantum/Q3SphericalLaplacianBridgeFullGlobalC2.lean` | Q3:水素原子 ― Fock の立体射影、第22段(グローバルな C² 性から全表示の | 7 |
| `CFT/Quantum/Q3SphericalLaplacianBridgeFullMain.lean` | Q3:水素原子 ― Fock の立体射影、第21段(超球座標での Δ_{S³} の全表示と | 12 |
| `CFT/Quantum/Q3SphericalLaplacianClairaut.lean` | Q3:水素原子 ― Fock の立体射影、第15段(Clairaut の定理そのもの) | 4 |
| `CFT/Quantum/Q3SphericalLaplacianCoords.lean` | Q3:水素原子 ― Fock の立体射影、第8段(超球座標での Δ_{S³} の帯状表示と | 16 |
| `CFT/Quantum/Q3SphericalLaplacianGlobalC2.lean` | Q3:水素原子 ― Fock の立体射影、第16段(グローバルな C² 性から橋の仮定を導く) | 13 |
| `CFT/Quantum/Q3SphericalLaplacianLBFull.lean` | Q3:水素原子 ― Fock の立体射影、第18段(多様体レベルの Laplace–Beltrami の | 10 |
| `CFT/Quantum/Q3SphericalLaplacianLBZonal.lean` | Q3:水素原子 ― Fock の立体射影、第17段(多様体レベルの Laplace–Beltrami の | 12 |
| `CFT/Quantum/Q3SphericalLaplacianPhi.lean` | Q3:水素原子 ― Fock の立体射影、第11段(超球座標での Δ_{S³} の全表示と | 25 |
| `CFT/Quantum/Q3SphericalLaplacianPhiThree.lean` | Q3:水素原子 ― Fock の立体射影、第13段(超球座標での Δ_{S³} の全表示と | 27 |
| `CFT/Quantum/Q3SphericalLaplacianPhiTwo.lean` | Q3:水素原子 ― Fock の立体射影、第12段(超球座標での Δ_{S³} の全表示と | 27 |
| `CFT/Quantum/Q3SphericalMap.lean` | Q3:水素原子 ― 第44段(波束上の期待値としての古典対応・第14段: | 14 |
| `CFT/Quantum/Q3SymCOperatorId.lean` | Q3:水素原子 ― 第50段(波束上の期待値としての古典対応・第17段: | 6 |
| `CFT/Quantum/Q3SymCOperatorId12.lean` | Q3:水素原子 ― 第51段(波束上の期待値としての古典対応・第18段: | 11 |
| `CFT/Quantum/Q3SymDiffNorm.lean` | Q3:水素原子 ― 第52段(波束上の期待値としての古典対応・第19段: | 6 |
| `CFT/Quantum/Q3UnitVectorMean.lean` | Q3:水素原子 ― 第47段(波束上の期待値としての古典対応・第14段: | 10 |
| `CFT/Quantum/Q3UnitVectorMean3D.lean` | Q3:水素原子 ― 第48段(波束上の期待値としての古典対応・第15段: | 20 |
| `CFT/Quantum/Q3WavePacket3D.lean` | Q3:水素原子 ― 第33段(波束上の期待値としての古典対応・第3段: | 9 |
| `CFT/Quantum/Q3WavePacket3DSecondMoments.lean` | Q3:水素原子 ― 第34段(波束上の期待値としての古典対応・第4段: | 5 |
| `CFT/Quantum/Q3WavePacketCrossMoments.lean` | Q3:水素原子 ― 第35段(波束上の期待値としての古典対応・第5段: | 9 |
| `CFT/Quantum/Q3WavePacketMoments.lean` | Q3:水素原子 ― 第31段(波束上の期待値としての古典対応・第1段: | 6 |
| `CFT/Quantum/Q3WavePacketPLAssembly.lean` | Q3:水素原子 ― 第37段(波束上の期待値としての古典対応・第7段: | 14 |
| `CFT/Quantum/Q3WavePacketPLAssembly12.lean` | Q3:水素原子 ― 第39段(波束上の期待値としての古典対応・第8段: | 14 |
| `CFT/Quantum/Q3WavePacketPLAssembly2.lean` | Q3:水素原子 ― 第40段(波束上の期待値としての古典対応・第9段: | 14 |
| `CFT/Quantum/Q3WavePacketPLExpectation.lean` | Q3:水素原子 ― 第36段(波束上の期待値としての古典対応・第6段: | 16 |
| `CFT/Quantum/Q3WavePacketPLExpectation12.lean` | Q3:水素原子 ― 第38段(波束上の期待値としての古典対応・第7段: | 4 |
| `CFT/Quantum/Q3WavePacketSecondMoments.lean` | Q3:水素原子 ― 第32段(波束上の期待値としての古典対応・第2段: | 12 |
| `CFT/Quantum/Q3WavePacketSymVector.lean` | Q3:水素原子 ― 第41段(波束上の期待値としての古典対応・第10段: | 3 |
| `CFT/Quantum/QG10JunctionSmoothing.lean` | QG10 つなぎ目の量子的な平滑化・第1段 (QG10-1) : | 17 |
| `CFT/Quantum/QG10WavePacketWeight.lean` | QG10 つなぎ目の量子的な平滑化・第2段 (QG10-2) : | 27 |
| `CFT/Quantum/QG12BilinForm.lean` | QG12 負モードの有無・第2段 (b-3c) : qg12GradB の双線形性と組立て | 19 |
| `CFT/Quantum/QG12BoundaryInvariance.lean` | QG12 負モードの有無・第2段 (a) : 境界項の不変性 | 9 |
| `CFT/Quantum/QG12ConformalFactor.lean` | QG12 負モードの有無・第1段 : 共形因子問題の符号 | 10 |
| `CFT/Quantum/QG12DisjointBumps.lean` | QG12 負モードの有無・第2段 (b-2) : 台が互いに素なバンプの族の構成 | 15 |
| `CFT/Quantum/QG12IntegralOrthogonality.lean` | QG12 負モードの有無・第2段 (b-3a) : 積分レベルの直交性 | 8 |
| `CFT/Quantum/QG12Lichnerowicz.lean` | QG12 負モードの有無・第3段 (b-2) : | 14 |
| `CFT/Quantum/QG12NegativeModeCount.lean` | QG12 負モードの有無・第2段 (b-1) : 無限個の負モードの | 9 |
| `CFT/Quantum/QG12RicciBridge.lean` | QG12 負モードの有無・第3段 (b-1) : | 18 |
| `CFT/Quantum/QG12SmoothBump.lean` | QG12 負モードの有無・第2段 (b-3b) : 具体的な滑らかなバンプへの特殊化 | 18 |
| `CFT/Quantum/QG12TTModes.lean` | QG12 負モードの有無・第3段 (a) : | 14 |
| `CFT/Quantum/QG15PotentialComparison.lean` | QG15-8.1b 下界側の比較ポテンシャル不等式 : | 23 |
| `CFT/Quantum/QG15UnitMatching.lean` | QG15-8.2 / 8.3 / 6.2 単位合わせの算術 | 23 |
| `CFT/Quantum/QG21GlobalThetaSector.lean` | θ_YM 角の大域ゲージ変換・θ セクターと、半分の位相的電荷をもつ | 29 |
| `CFT/Quantum/QG21ThetaYMUniform.lean` | QG21 段取り (a): | 16 |
| `CFT/Quantum/QG22HolstGammaAlgebra.lean` | B-12 / QG22(a)（外部定理依存の幾何学内閉鎖）： | 8 |
| `CFT/Quantum/QG3bParityGauge.lean` | 命題帳 QG3b：一様でない場合（球対称）の実条件 Ā = 2Γ(E) − A と「共役 = パリティ × ゲージ」 | 6 |
| `CFT/Quantum/QG5bBouncePhase.lean` | QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第1段 : | 14 |
| `CFT/Quantum/QG5bCouplingChoice.lean` | QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (a) : | 9 |
| `CFT/Quantum/QG5bF4ZeroPoint.lean` | QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (c) : | 34 |
| `CFT/Quantum/QG5bL2Review.lean` | QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (b) : | 7 |
| `CFT/Quantum/QG5cGravityZeroPoint.lean` | QG5c Ω の偶奇・第2段 : 重力の零点の寄与 (QG5c-2) と R3 の第1段 | 22 |
| `CFT/Quantum/QG5cOmegaParity.lean` | QG5c Ω の偶奇・第1段 : | 22 |
| `CFT/Quantum/QG7bBetaLimits.lean` | QG7b 't Hooft 型の YM 場・第3段 (c) : | 12 |
| `CFT/Quantum/QG7bChainPoisson.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第3段 : | 12 |
| `CFT/Quantum/QG7bChainSum.lean` | QG7b 't Hooft 型の YM 場・第3段 (a) : 鎖の和の収束と尾の評価 | 17 |
| `CFT/Quantum/QG7bHarmonicProfiles.lean` | QG7b 't Hooft 型の YM 場・第1段 : 調和関数の動径ラプラシアン | 18 |
| `CFT/Quantum/QG7bMultivarLog.lean` | QG7b 't Hooft 型の YM 場・第2段 (c) : 多変数の log 恒等式 | 8 |
| `CFT/Quantum/QG7bPartialFractions.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第1段 : 部分分数展開の有限版 | 9 |
| `CFT/Quantum/QG7bPartialFractionsDeriv.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段の第3段 : | 8 |
| `CFT/Quantum/QG7bPartialFractionsIntSum.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第4段 : | 4 |
| `CFT/Quantum/QG7bPartialFractionsLimit.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第1段 : | 5 |
| `CFT/Quantum/QG7bPartialFractionsUniform.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段 : | 3 |
| `CFT/Quantum/QG7bPartialFractionsUniformExp.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段の第2段 : | 3 |
| `CFT/Quantum/QG7bPartialFractionsUniformLog.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段 : | 7 |
| `CFT/Quantum/QG7bPoissonFourier.lean` | QG7b 't Hooft 型の YM 場・第3段 (b) の第1段 : Poisson の公式の両辺の計算部分 | 10 |
| `CFT/Quantum/QG7bTHooftIdentity.lean` | QG7b 't Hooft 型の YM 場・第2段 (a) : 恒等式の線形部 | 14 |
| `CFT/Quantum/QG7bTHooftQuadratic.lean` | QG7b 't Hooft 型の YM 場・第2段 (b) : 恒等式の二次部と組立て | 13 |
| `CFT/Quantum/QG7cBoundaryFlux.lean` | QG7c 二つの鞍点の間の橋・第2段 (c-1) : 境界フラックスの評価 | 17 |
| `CFT/Quantum/QG7cChainClosedForm.lean` | QG7c 橋の幾何・第2段 (b-3a) : 無限和 U_β への移行・第1部 | 10 |
| `CFT/Quantum/QG7cChainSumLap.lean` | QG7c 二つの鞍点の間の橋・第2段 (b-2) : 鎖の有限部分和の | 13 |
| `CFT/Quantum/QG7cMultivarBR.lean` | QG7c 二つの鞍点の間の橋・第2段 (b-1) : U_BR の多変数ラプラシアン = 0 | 22 |
| `CFT/Quantum/QG7cMultivarHarmonic.lean` | QG7c 二つの鞍点の間の橋・第2段 (a) : 多変数ラプラシアン = 0 の同定 | 20 |
| `CFT/Quantum/QG7cRadialLap.lean` | QG7c 橋の幾何・第2段 (b-3c) : qg7bLap(U_β) = 0 への組立て | 22 |
| `CFT/Quantum/QG7cRadialOperator.lean` | QG7c 橋の幾何・第2段 (b-3b) : 鎖の法則による動径作用素 L S = 0 | 14 |
| `CFT/Quantum/QG7cScalarFlat.lean` | QG7c 二つの鞍点の間の橋・第1段 : 橋の幾何はスカラー平坦 | 7 |
| `CFT/Quantum/QG7cUBetaBridge.lean` | QG7c 橋の幾何・第2段 (b-3d) : U_β の橋への組立て | 10 |
| `CFT/Quantum/QG8ClassicalLimit.lean` | QG8 古典極限・第1段 : c = 1 - i tan η の古典恒等式 | 14 |
| `CFT/Quantum/QG8DiscretePacket.lean` | 命題帳 QG8 の残り：Ĥ_YM の離散スペクトルの上の波束と、相対ゆらぎ | 6 |
| `CFT/Quantum/QG8Expectation.lean` | QG8 古典極限・第4段 : 期待値 ⟨Ĥ_YM⟩ = ε (QG8-4b) と古典極限の完成 (QG8-5b) | 4 |
| `CFT/Quantum/QG8RelativeFluctuation.lean` | QG8 古典極限・相対ゆらぎ : QG8-L6.1 / L6.2 / L6.4 の Lean 化 | 8 |
| `CFT/Quantum/QG8WavePacket.lean` | QG8 古典極限・第3段 : 波束の構成 (QG8-5a) | 6 |
| `CFT/Quantum/QG8YMEnergy.lean` | QG8 古典極限・第2段 : ε は古典 YM エネルギー (QG8-4a) | 7 |
| `CFT/Quantum/QG9TensorMixing.lean` | QG9・QG11′：物質と重力子を乗せたミニ超空間と、テンソル部門の 2×2 の混合 | 8 |
| `CFT/Quantum/QuantizationPhaseU2.lean` | 命題 1：量子化の位相の正体 ― ケイリー変換と π₁(U(2)) = ℤ の指標 | 8 |
| `CFT/Quantum/QuantizationUnitsStage2.lean` | 命題帳 段2（QG15・QG5b・L2・QG17・QG19）：量子化条件の単位合わせと、一様モードの零点 | 12 |
| `CFT/Quantum/QuantumPotential.lean` | XV.13 の部品（B）：実際の相互作用 U（W² と W⁴ の部分も含む）の量子補正を、ħ について厳密に作る。 | 59 |
| `CFT/Quantum/QuantumSphericalWDW.lean` | 理論の完成・段階 3:球対称な部分の Wheeler–DeWitt 方程式(G = 1) | 10 |
| `CFT/Quantum/QuantumStressBackreaction.lean` | α-V.7 (Z31):量子場の応力と重力の反作用(帽子 = 閉じた輻射 FRW) | 5 |
| `CFT/Quantum/QuantumStressBackreactionAssembly.lean` | 共形場の量子応力と半古典的な反作用の組立て | 1 |
| `CFT/Quantum/QuantumStressJTZeroModeClassification.lean` | 帽子の量子応力の密度と反作用の枝の分類、首の近くの JT 重力の | 8 |
| `CFT/Quantum/QuarticMaxwellBlackHole.lean` | 鍵 K1（XI.2、後半）：L = −F²/4 + α(F²)² の作用から、磁荷をもつ静的球対称解を厳密に解く。 | 25 |
| `CFT/Quantum/QuarticMaxwellStress.lean` | 鍵 K1（XI.2、前半）：L = −F²/4 + α(F²)² の応力を、作用の逆計量による変分から計算する。 | 16 |
| `CFT/Quantum/R3Assembly.lean` | R3 第5段 : 組立て——繰り込み済み重力子寄与の QG5 への組み込み | 18 |
| `CFT/Quantum/R3GravitonExcitedLevels.lean` | R3 第2段 : 重力子モードの励起準位と波束への組み込み | 23 |
| `CFT/Quantum/R3GravitonRenormalized.lean` | R3 第3段 : 重力子零点和の繰り込み——切断に依らない有限な寄与 | 23 |
| `CFT/Quantum/RNEuclideanAction.lean` | S 枠 S2d：Reissner–Nordström の Euclid 作用は I = (β/2)(M − ΦQ)（Φ = Q/r₊、G = 1）。 | 10 |
| `CFT/Quantum/RNExtremalDoubleZero.lean` | 12-8 (b) の軽い部分：f の二重ゼロと T = 0 の代数 | 15 |
| `CFT/Quantum/RNExtremalNearHorizon.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 13 |
| `CFT/Quantum/RNHorizons.lean` | 命題集 `LEAN_GAP_TREES.md` 12-7.6（荷電セクター）・11-13（RN）の残り： | 16 |
| `CFT/Quantum/RNLogDerivative.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 10 |
| `CFT/Quantum/ReducedActionFourDim.lean` | 鍵 K1（IX.0）：α の五つの方程式 ⇔ 4 次元の Einstein の 16 成分と Yang–Mills の 12 成分、および IX.0 の組立て。 | 13 |
| `CFT/Quantum/ReducedActionShift.lean` | 鍵 K1（IX.0・IX.10）：シフト β のある球対称な計量での、4 次元の作用の密度と縮約したラグランジアン。 | 24 |
| `CFT/Quantum/ReducedDiracZeroModeAssembly.lean` | 球対称な Dirac 場の 2 次元への縮約の形と、単極子の還元された | 21 |
| `CFT/Quantum/ReducedFirstVariation.lean` | 鍵 K1（IX.0）：実際の 4 次元の作用の第一変分 ⇔ α の五つの方程式。 | 19 |
| `CFT/Quantum/ReducedNeckAssembly.lean` | 球対称縮約の組立て：第一変分と α の方程式、縮約作用の密度、 | 6 |
| `CFT/Quantum/ReducedVariationConverse.lean` | 縮約した作用の第一変分と場の方程式の同値の向きの切り分け | 4 |
| `CFT/Quantum/ReissnerNordstromTemperature.lean` | 6-2 荷電と極限の場合（`BlackHoleThermodynamics.lean` の IX.21 の当てはめ） | 8 |
| `CFT/Quantum/ResidualGauge.lean` | 鍵 K3（XV.6）：共形平坦・球対称な計量の族に残る無限小の座標変換の分類と、見出しの組立て。 | 41 |
| `CFT/Quantum/ResolventCommutator.lean` | VI.6：無限小の交換関係と、積分した形の交換関係の同値。 | 11 |
| `CFT/Quantum/ReviewFollowups.lean` | 別の視点からの検討で出た命題の候補のうち、この幾何の中で短く示せるもの | 21 |
| `CFT/Quantum/RotatingNeckCurvature.lean` | 鍵 C の準備（XV.24）：回転する首の形の計量 | 94 |
| `CFT/Quantum/RotatingNeckGeometry.lean` | 鍵 C の続き（XV.24）：回転する首の断面の面積と丸さ、a = 0 の極限、極限 Kerr–Newman 解との同定。 | 26 |
| `CFT/Quantum/RotatingNeckHeadline.lean` | XV.24 の組立て：対称性を仮定しない 2+2 分解、断面の形と拘束、回転する首。 | 4 |
| `CFT/Quantum/RotatingNeckKerrNewman.lean` | 鍵 C（XV.24）：極限 Kerr–Newman の地平線の近くの計量（回転する首）は Einstein–Maxwell の解である。 | 80 |
| `CFT/Quantum/S3DiracEigenfunctions.lean` | 鍵 K2（XV.20 の固有関数）：S³ の上の Dirac 作用素の、明示の固有関数。 | 33 |
| `CFT/Quantum/S3DiracHeadline.lean` | 鍵 K2（XV.20 の見出し）：Dirac 場 (1) 帽子の上の方程式。 | 4 |
| `CFT/Quantum/S3DiracMatrices.lean` | 鍵 K2（XV.20 の代数）：スピノル ⊗ アイソスピン（ℂ² ⊗ ℂ²、Fin 2 × Fin 2 → ℂ）の上の σ_a ⊗ 1 と 1 ⊗ σ_a の成分と恒等式。 | 20 |
| `CFT/Quantum/S3DiracOperator.lean` | 鍵 K2（XV.20 の作用素）：S³ の上の Dirac 作用素 D_λ の構成。 | 25 |
| `CFT/Quantum/S3DiracReduction.lean` | α-V.2 (Z18-a):S³ の Dirac 作用素から準位 3/2 − 3λ、3/2 + λ への還元 | 15 |
| `CFT/Quantum/S3DiracSpectrum.lean` | 鍵 K2（XV.20 のスペクトルの完全性）：S³ の上の Dirac 作用素 D_λ（`S3DiracOperator`）の、なめらかな断面の全体の上での結果。 | 11 |
| `CFT/Quantum/S3DiracSquare.lean` | 鍵 K2（XV.20 の最後の節）：帽子の Dirac 作用素の 2 乗と、K = 1/2・全角運動量 1/2 の部分の固有値。 | 4 |
| `CFT/Quantum/S3DiracTotalSpin.lean` | 鍵 K2（XV.20 の j）：全角運動量 G_a = K_a + σ_a/2 + τ_a/2 と D_λ の可換性、一重項の塔 ζ s の j。 | 19 |
| `CFT/Quantum/S3FrameCalculus.lean` | 鍵 K2（XV.20 の土台）：S³ = 単位四元数の群の上の関数への、左不変な枠 X_a の実際の微分。 | 30 |
| `CFT/Quantum/S3HaarMean.lean` | 鍵 K2（XV.20 の土台）：S³ の上の不変な積分と部分積分。 | 11 |
| `CFT/Quantum/S3LaplaceCompleteness.lean` | 鍵 K2（XV.20 の完全性）：S³ の枠の Laplacian の固有値は −n(n + 2) に限る。Peter–Weyl や球面調和関数の完全性は引用しない。 | 20 |
| `CFT/Quantum/S3LeftFrame.lean` | 鍵 K3（XV.9 の土台）：S³ の左からの回転 Y_a と、関数の重みの空間。 | 39 |
| `CFT/Quantum/S3YangMillsPartitionFunction.lean` | S³ の上の Yang–Mills 場の 1 粒子分配関数。 | 3 |
| `CFT/Quantum/S9DiracPerturbation.lean` | α-VII.4(Z28-d):S⁹ の Dirac 作用素の二次摂動(台帳の H(ε) からの導出) | 7 |
| `CFT/Quantum/ScalarStressCap.lean` | 共形結合のスカラー場の、帽子の時空の上のエネルギー密度（V.7 の部品） | 24 |
| `CFT/Quantum/ScalarTraceAnomaly.lean` | 共形結合のスカラー場の跡のアノマリー（V.7 の部品） | 6 |
| `CFT/Quantum/SchwarzianAmplitude.lean` | IX.29 の段 4：固有関数 ψ_s の x → −∞ での振幅。 | 18 |
| `CFT/Quantum/SchwarzianBoundaryCurve.lean` | IX.14 の段 1：AdS₂ の境界の近くの曲線の外的曲率と Schwarz 微分。 | 20 |
| `CFT/Quantum/SchwarzianClassical.lean` | IX.29 の段 2：Schwarzian の力学を、1 次元の粒子 H = p²/(2C) + π e^φ に書き直す（古典）。 | 7 |
| `CFT/Quantum/SchwarzianDensityEnsembles.lean` | 確かめが足りなかった項目を、ダンベルの量子と力学で作り直す | 16 |
| `CFT/Quantum/SchwarzianDensityHeadline.lean` | 鍵 K5（IX.29 の見出し）：Schwarzian の状態密度 ρ(E) ∝ sinh(2π√(2CE)) と熱力学。 | 7 |
| `CFT/Quantum/SchwarzianDiskAction.lean` | IX.14 の段 3：円板の上の JT の作用と S₀ + C∫Sch。 | 16 |
| `CFT/Quantum/SchwarzianDiskCurve.lean` | IX.14 の段 1′：Euclid の AdS₂ の円板の座標 (θ, ρ) での、曲線の各点の外的曲率（円板を一周する曲線にも使える座標）。 | 26 |
| `CFT/Quantum/SchwarzianDiskLimit.lean` | IX.14 の段 2：円板を一周する閉じた曲線と、境界の作用の極限。 | 20 |
| `CFT/Quantum/SchwarzianEigenfunction.lean` | IX.29 の段 3：H = (−∂_x² + e^x)/(2C) の固有関数。 | 12 |
| `CFT/Quantum/SchwarzianLaplace.lean` | IX.29 の段 1：状態密度 sinh(2π√(2CE)) の Laplace 変換を、鞍点近似を使わずに厳密に計算する。 | 10 |
| `CFT/Quantum/SchwarzianReparam.lean` | IX.14 の段 2 のまとめ：円周の取り直し θ から、閉じた境界の曲線の族と Schwarz 微分の作用へ。 | 6 |
| `CFT/Quantum/SchwarzianStateDensity.lean` | IX.29 の段 5：状態密度と分配関数。 | 18 |
| `CFT/Quantum/SchwarzianThermoJuttnerCore.lean` | Schwarzian 微分、状態密度 ρ(E) ∝ sinh(2π√(2CE)) の熱力学、 | 28 |
| `CFT/Quantum/SchwarzschildEuclideanAction.lean` | S 枠 S2b：Schwarzschild の Euclid 作用の境界の項は βM/2。 | 4 |
| `CFT/Quantum/SchwarzschildScalarFlat.lean` | S 枠 S2c：Schwarzschild の Euclid 作用の体積の項は 0（真空でスカラー曲率が 0）。 | 4 |
| `CFT/Quantum/SchwarzschildTemperature.lean` | 6-1 シュワルツシルト温度の導出（`BlackHoleThermodynamics.lean` の IX.21 の当てはめ） | 4 |
| `CFT/Quantum/SechFourthIntegral.lean` | α-VI.8 の一部:インスタントンの作用に現れる積分 ∫_ℝ 2 sech⁴ x dx = 8/3 | 16 |
| `CFT/Quantum/SecondLawPhaseTransitions.lean` | α-IX.31〜IX.34、XI.3:第二法則・エルゴード性・相転移・位相欠陥・捕捉面 | 8 |
| `CFT/Quantum/SelfDualCurvature.lean` | 鍵 K3（XII.3 の土台）：4 次元の so(3,1) の接続の自己双対の部分と、その曲率・拘束。 | 10 |
| `CFT/Quantum/SelfDualFromQuaternions.lean` | XV.13 の部品：球対称な SU(2) の接続の空間成分 (w = u + iv, a) と、重力の側の二つの拘束の式を、 | 17 |
| `CFT/Quantum/SelfDualMassShell.lean` | XII.7：帽子の自己双対接続 A^a = c e^a（c = 1 + iΩ′/Ω、XII.3）の大きさと位相は、質量殻と量子半球の式になる。 | 5 |
| `CFT/Quantum/SelfDualState.lean` | XV.13 の部品（C）：ゲージ場を全部動かしたときの、0 でない厳密な状態（自己双対の状態）。 | 14 |
| `CFT/Quantum/SelfDualUniform.lean` | 鍵 K3（XII.3）：自己双対接続 A = Γ + iK で、一様等方な宇宙と帽子を書く。 | 48 |
| `CFT/Quantum/SemiclassicalClock.lean` | 古典の軌道の実現と、時計 x の読み方（VI.8 の B と C、同じ Ψ で）。 | 2 |
| `CFT/Quantum/SemiclassicalExamples.lean` | VI.8-A の補い：各点での流れの記号、一様な宇宙の流れの存在、解の族が空でないこと、因数分解。 | 13 |
| `CFT/Quantum/SemiclassicalFinal.lean` | VI.8 の見出し：半古典極限の測度と、一様な宇宙での例。 | 6 |
| `CFT/Quantum/SemiclassicalFlow.lean` | VI.8-A（時間の出現）：極限の方程式と古典の流れ。 | 17 |
| `CFT/Quantum/SemiclassicalLimit.lean` | VI.8-A（時間の出現）の後半：評価と極限。 | 20 |
| `CFT/Quantum/SemiclassicalMeasure.lean` | 半古典極限は正の測度の Fourier 変換（VI.8）。 | 11 |
| `CFT/Quantum/SemiclassicalWigner.lean` | VI.8-A（時間の出現）の前半：半古典極限の方程式。 | 18 |
| `CFT/Quantum/SemigroupGenerator.lean` | 縮小半群 W(t) と生成子（`Gen`）の一般の道具（VI.6 の Stone の定理の向き・無限小の交換関係で使う）。 | 23 |
| `CFT/Quantum/ShiftMatter.lean` | XV.13 の部品（B）：W も動かしたときの拘束の代数（`ShiftRep` の表現 ⊗ W の自由場）。 | 24 |
| `CFT/Quantum/ShiftMatterModel.lean` | XV.13 の部品（B）：`ShiftMatter` の仮定（重みの式・微分可能性）を、実際の U でみたす。 | 7 |
| `CFT/Quantum/ShiftPotential.lean` | XV.13 の部品（B）：重力の部分を正規順序で書かない表現（`ShiftRep`）での、W を含む U の候補。 | 3 |
| `CFT/Quantum/ShiftRep.lean` | XV.13 の部品（B）：重力の部分を正規順序で書かない表現での、拘束の代数。U を 2 次まで全部入れる。 | 38 |
| `CFT/Quantum/Sl2Multiplicity.lean` | 鍵 K3（XV.9 の土台）：sl(2) の表現の次元の数え上げ（線形代数だけ）。 | 12 |
| `CFT/Quantum/SphericalJetRealization.lean` | 鍵 K1（共通の土台）：曲率の計算に使う微分の表が、実際の計量の成分の偏微分であること。 | 21 |
| `CFT/Quantum/SphericalReductionAngleDensity.lean` | 球対称の縮約：角度積分と Φ = R² の形の密度の同定 | 4 |
| `CFT/Quantum/SphericalReductionDerivation.lean` | 球対称の縮約の導出：体積要素、密度の角度依存性、角度積分、 | 15 |
| `CFT/Quantum/SphericalReductionField.lean` | 球対称の縮約（Φ = R² の形）を、微分をもつ体の上で述べる | 2 |
| `CFT/Quantum/SphericalReductionIntegral.lean` | 鍵 K1（IX.10）：球対称の縮約を、実際の関数の 4 重積分として証明する。 | 25 |
| `CFT/Quantum/SpinConnectionConvention.lean` | スピン接続の符号の約束（K2 の土台の補足、2026-12-23 の独立の検証の指摘による）。 | 9 |
| `CFT/Quantum/SpinConnectionPullback.lean` | 鍵 K2（V.1 の「スピン接続」の節）：Berry 接続と Wigner 接続は、半球と質量殻の Levi-Civita のスピン接続である。 | 18 |
| `CFT/Quantum/SpinCurvatureProduct.lean` | 3-2 積計量でのスピノル曲率の恒等式（モデルケース S³ × ℝ） | 14 |
| `CFT/Quantum/SpinCurvatureS2.lean` | 3-2 積計量でのスピノル曲率の恒等式（S² × ℝ 版：首で使う積計量） | 24 |
| `CFT/Quantum/SpinCurvatureS3.lean` | 3-1 定曲率でのスピノル曲率の恒等式（S³、丸い球面） | 6 |
| `CFT/Quantum/SpinOrbitDegeneracy.lean` | F2 第4段：スピン軌道作用素 P = σ·L | 34 |
| `CFT/Quantum/SpinStatisticsLocality.lean` | スピン統計と局所性：交換の符号が一様であること、局所性 | 24 |
| `CFT/Quantum/Stage1QuantizationRules.lean` | 完成の第 1 段（完全対称）：条件 2（量子化の規則）と条件 4（古典極限）の残りを閉じる | 9 |
| `CFT/Quantum/Stage4GeometryProofs.lean` | 命題帳 段4（L7・L5・H2・H3）：文献に頼らず、この幾何の中で示す | 11 |
| `CFT/Quantum/StaticConformalFlat.lean` | XIII.4（1）：静的で共形平坦な磁気の Einstein–Yang–Mills の解は、首 Ω = ±ℓ/sin χ、W = 0 だけである。 | 3 |
| `CFT/Quantum/StationaryPhaseConditions.lean` | α-VI.8 (Z37):停留位相の定理の適用条件をすべてそろえる | 4 |
| `CFT/Quantum/StoneGenerators.lean` | VI.6：自己共役な作用素から半群・ユニタリ群を作る（Stone の定理の向き）。Hille–Yosida の定理（`HilleYosida`）から。 | 11 |
| `CFT/Quantum/StoneHeadline.lean` | VI.6：要請 (P1)〜(P3) を、自己共役な作用素 k̂ = K̂ − K₀ と D̂ の言葉だけで書く。 | 22 |
| `CFT/Quantum/SuperpositionNoGo.lean` | 鍵 K1（XIV.8）：帽子と首の倍率の足し算 Ω = A cos η + B/sin χ（AB ≠ 0）は、どの開集合の上でも | 17 |
| `CFT/Quantum/TTTensorMultiplicity.lean` | 鍵 K3（XV.9 の縮退度）：S³ の上の TT テンソルの固有空間の次元。 | 71 |
| `CFT/Quantum/TTTensorReal.lean` | 鍵 K3（XV.9 の土台）：実数値の TT テンソルの固有空間の次元。 | 20 |
| `CFT/Quantum/TTTensorSpectrum.lean` | 鍵 K3（XV.9 の土台）：S³ の上の横波・トレース 0（TT）の対称テンソルの固有値。 | 79 |
| `CFT/Quantum/TensorMixingHeadline.lean` | 鍵 K3（XV.10-T の見出し）：帽子の幾何の上の、重力波（TT テンソル）とゲージ場の摂動の混合。 | 10 |
| `CFT/Quantum/TensorPerturbation.lean` | 鍵 K3（XV.9 の線形化）：非等方な応力の摂動がないとき、テンソル（TT）の摂動の方程式を、Einstein 方程式の微分から導く。 | 47 |
| `CFT/Quantum/ThetaZeroConsequences.lean` | θ = 0 を定義として置くことの帰結の整理。 | 10 |
| `CFT/Quantum/ThetaZeroDefinition.lean` | θ = 0 を定義として置く場合の帰結 | 8 |
| `CFT/Quantum/TolmanEhrenfestComponentForm.lean` | 首の Tolman–Ehrenfest 関係を、保存則の成分形の定義から導く。 | 7 |
| `CFT/Quantum/TolmanEhrenfestDerivation.lean` | Tolman–Ehrenfest 関係 T·N = 一定を、保存則から導く。 | 2 |
| `CFT/Quantum/TraceAnomalyFRWDensity.lean` | α-V.7 (Z31) の補強:トレースアノマリーと保存則から、閉じた FRW の量子応力のエネルギー密度を決める | 4 |
| `CFT/Quantum/TwistDirac2D.lean` | 鍵 K2（XV.21）：球対称な Dirac 場は、質量 m = W/r の 2 次元の Dirac 場になる。 | 9 |
| `CFT/Quantum/TwistDiracAction.lean` | 鍵 K2（XV.21）：4 次元の Dirac 場の作用そのものを 2 次元へ縮約する。 | 7 |
| `CFT/Quantum/TwistDiracAssembly.lean` | 鍵 K2（XV.21）の組立て：作用の球面積分、帽子の準位と Weyl 方程式、ダンベルのただ一つのゼロモード。 | 9 |
| `CFT/Quantum/TwistDiracLevels.lean` | 鍵 K2（XV.21）の見出し：縮約した 2 次元の Dirac 場の準位とゼロモード。 | 10 |
| `CFT/Quantum/TwistDiracPartner.lean` | 鍵 K2（XV.21）：球対称な Dirac 場の縮約。質量 m = W/r の 2 次元の Dirac 方程式。 | 6 |
| `CFT/Quantum/TwistDiracReduction.lean` | 鍵 K2（X.12）：曲がった断面の上の Dirac–湯川系を、スピンとアイソスピンの一重項の上で縮約する。 | 11 |
| `CFT/Quantum/TwistDiracSpacetime.lean` | 鍵 K2（XV.21）：4 次元の質量のない Dirac 作用素から、断面の作用素 D_A と 2 次元の Dirac 場へ。 | 21 |
| `CFT/Quantum/TwistDumbbellExample.lean` | 鍵 K2（X.12）の例：帽子・首・帽子をつないだダンベルの断面は `twist_zero_modes_iff` の仮定をみたす。 | 9 |
| `CFT/Quantum/TwistZeroModes.lean` | 鍵 K2（X.12）の見出し：ダンベル（W = r′）の一重項のゼロモードをすべて求める。 | 5 |
| `CFT/Quantum/TwistZeroModesGlobal.lean` | 鍵 K2（X.12）：断面の全体で H(fε, gε) = 0 をみたす場の全体と、二つの帽子への局在。 | 3 |
| `CFT/Quantum/TwoBetaIdentity.lean` | 二つの β の同一性：鎖の周期と量子化パラメータの分離 | 31 |
| `CFT/Quantum/TwoQuantumNumbers.lean` | α-XIV.7：二つの n は、同じ sl(2,ℝ) の別の種類の表現に属する。 | 57 |
| `CFT/Quantum/TwoQuantumNumbersFull.lean` | XIV.7 の仕上げ：二つの n は別物。 | 24 |
| `CFT/Quantum/TwoSided.lean` | XV.13 の部品（B）：左右両方の向きをもつ具体的な作用素。 | 75 |
| `CFT/Quantum/UCommute.lean` | XV.13 の部品（B）：相互作用 U どうしは交換する（拘束の代数の g² の項）。 | 6 |
| `CFT/Quantum/UniformActionWdw.lean` | XV.8 (c)：一様等方な部分の Wheeler–DeWitt 方程式を、4 次元の Einstein–Hilbert + Yang–Mills の作用から導く。 | 7 |
| `CFT/Quantum/UniformEinsteinYangMills.lean` | 鍵 K1（X.11-B）：一様等方な Einstein–Yang–Mills の方程式を、4 次元の全成分から導く。 | 16 |
| `CFT/Quantum/UniformFactorization.lean` | 一様等方な EYM の因数分解。 | 16 |
| `CFT/Quantum/UniformModeStates.lean` | XV.8 (c)：一様等方な部分（Ω と f）の Wheeler–DeWitt 方程式の状態の空間。 | 8 |
| `CFT/Quantum/UniformSphaleron.lean` | 鍵 K1（X.11-B）の組立て：帽子の一様な YM の方向（スファレロンの方向）。 | 10 |
| `CFT/Quantum/UnstartedLayersAssembly.lean` | フラックスを含む還元での形の揺らぎの質量の符号、W を含む | 17 |
| `CFT/Quantum/V2LevelsAssembly.lean` | 左不変な 4 次元の部分空間の上の Dirac 準位の組立て | 1 |
| `CFT/Quantum/VII4Headline.lean` | VII.4 の見出し：S⁹ の楕円体変形で、面積で規格化した Dirac 作用素の最低固有値の 2 次の係数は 99/250 > 0。 | 8 |
| `CFT/Quantum/VectorMode.lean` | 質量 m のベクトル場の縦波と、最小結合のスカラー場のモードの断熱展開（V.7 の部品） | 14 |
| `CFT/Quantum/VectorStressCap.lean` | 自由なゲージ場（1 本）の、帽子の時空の上のエネルギー密度（V.7 の部品） | 5 |
| `CFT/Quantum/VertexModel.lean` | XV.13 の部品（B）：`VertexWeight` の仮定をみたす具体的な作用素。 | 23 |
| `CFT/Quantum/VertexWeight.lean` | XV.13 の部品（B）：相互作用 U の「重みの式」を、無限個のモードの代数から導く。 | 25 |
| `CFT/Quantum/Virasoro.lean` | XV.13 の部品（B）：無限個の振動子から作った L_n の交換関係と、中心項。 | 18 |
| `CFT/Quantum/WDWAffineVariable.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の残り：a 変数から | 8 |
| `CFT/Quantum/WDWBoundaryConditions.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件（特異境界での振る舞い））。 | 10 |
| `CFT/Quantum/WDWBranchCombination.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件（特異境界での振る舞い））の残り | 6 |
| `CFT/Quantum/WDWComplexSymmetry.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の複素版。 | 5 |
| `CFT/Quantum/WDWExactWKB.lean` | α-IV.12 (Z13) / α-VI.4 (Z33):首の Wheeler–DeWitt 方程式と WKB の厳密性(実際の関数で) | 8 |
| `CFT/Quantum/WDWInternalClock.lean` | 命題集 `LEAN_GAP_TREES.md` 5-4（時間の導入）。 | 8 |
| `CFT/Quantum/WDWMixedTerm.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の本体への適用（混合項）。 | 9 |
| `CFT/Quantum/WDWMixedTermComplex.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の本体への適用（混合項の複素版）。 | 7 |
| `CFT/Quantum/WDWMixedTermNonSymmetry.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の残り： | 17 |
| `CFT/Quantum/WDWOutgoingCorrespondence.lean` | 5-8 の残り：枝と古典的「外向き」の対応付け（(C5)、`検証記録` §2） | 11 |
| `CFT/Quantum/WDWSemiclassical.lean` | 5-7 半古典極限の照合 | 11 |
| `CFT/Quantum/WDWSymmetry.lean` | 命題集 `LEAN_GAP_TREES.md` 5-1（作用素の対称性）の本体への適用（a-部分）。 | 3 |
| `CFT/Quantum/WDWTwoBranches.lean` | α-VI.4 (Z33) の補強:二つの枝、Laplace–Beltrami の順序、重ね合わせ | 6 |
| `CFT/Quantum/WDWWavePacketAsymmetricWeight.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 18 |
| `CFT/Quantum/WDWWavePacketC1Weight.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 14 |
| `CFT/Quantum/WDWWavePacketClosedForm.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 7 |
| `CFT/Quantum/WDWWavePacketDecay.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 5 |
| `CFT/Quantum/WDWWavePacketDecayExplicit.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 8 |
| `CFT/Quantum/WDWWavePacketGeneral.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 7 |
| `CFT/Quantum/WDWWavePacketIntervalMono.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 11 |
| `CFT/Quantum/WDWWavePacketNonvanishing.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅。 | 7 |
| `CFT/Quantum/WDWWavePacketPhase.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 5 |
| `CFT/Quantum/WDWWavePacketPolyWeight.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 8 |
| `CFT/Quantum/WDWWavePacketSineZero.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 12 |
| `CFT/Quantum/WDWWavePacketSymmetricWeight.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 10 |
| `CFT/Quantum/WDWWavePacketSymmetry.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 10 |
| `CFT/Quantum/WDWWavePacketZero.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 7 |
| `CFT/Quantum/WDWWavePacketZeroSpacing.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 8 |
| `CFT/Quantum/WDWWavePacketZeroSpacingGeneral.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 8 |
| `CFT/Quantum/WDWWavePacketZeroUnique.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 11 |
| `CFT/Quantum/WDWWavePacketZeros.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 20 |
| `CFT/Quantum/WDWWavePacketZerosGeneral.lean` | 命題集 `LEAN_GAP_TREES.md` 5-8（波動関数の境界条件）の残り：波束版 Ψ_f の非消滅、 | 11 |
| `CFT/Quantum/WickFock.lean` | XV.13 の部品（B）：`ShiftMatter` の性質 `Wick` の、0 でない具体的な実例（質量 0 の自由場の Fock 空間）。 | 75 |
| `CFT/Quantum/WickModes.lean` | XV.13 の部品（B）：周期 1 の円の上の、質量 0 の自由場のモードの計算（`WickFock`・`WickProduct` の準備）。 | 59 |
| `CFT/Quantum/WickProduct.lean` | XV.13 の部品（B）：W の正規順序の積どうしの積 :Wᵐ:(y) :Wⁿ:(y′)（二点の縮約と、減衰 ζ → 1 の極限）。 | 63 |
| `CFT/Quantum/WignerRotationHolonomy.lean` | α-V.1 (Z14, Z15):量子半球と質量殻の共形対応、Wigner 回転をスピン接続のホロノミーとして構成する | 50 |
| `CFT/Quantum/XI3MarginalTrappedAssembly.lean` | 帽子の捕捉面：波面の上の周辺的な捕捉と首の球の組立て。 | 1 |
| `CFT/Quantum/XI6HawkingPageLambda.lean` | Hawking–Page 型の比較と実効的な負の宇宙定数の同定 | 4 |
| `CFT/Quantum/XINeckWGCAssembly.lean` | 高階補正と極限の質量、帽子の捕捉面、Higgs で支えた首、 | 4 |
| `CFT/Quantum/XISignEqualityClassification.lean` | 高階補正の符号の分類、帽子の膨張の符号の分類、Higgs で支えた | 6 |
| `CFT/Quantum/XV9KIXV23XV29Assembly.lean` | 首のミニ超空間、反転対称性、物質の保存則と拘束伝播、球対称な理論の入口 | 12 |
| `CFT/Quantum/YangMillsAnsatzStress.lean` | 鍵 K1（XV.1、段 c）：磁気の ansatz の場の強さ・応力・密度を、ゲージ場から計算する。 | 6 |
| `CFT/Quantum/ZeroModeL2Condition.lean` | α-VII.7 の比較補題:単極子ゼロモードが L² になる条件 | 9 |
| `CFT/Quantum/ZeroPointProfile.lean` | 命題 4 の続き：背景 f の全域での零点 ― 近似なしの計算でわかったこと | 11 |
| `CFT/Quantum/ZetaSpectralValues.lean` | ζ の値の定理化（計画の第 2 段） | 22 |

## Spherical（278 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Spherical/AttractorNeckRadius.lean` | α-VIII.3(Z41):アトラクター機構とダンベルの首(台帳の式からの導出) | 6 |
| `CFT/Spherical/B1MetricSector.lean` | B1-4.4 / B1-5.3 / B1-6.3 / B1-7.3（計量部門込みの三条件）の代数核。 | 12 |
| `CFT/Spherical/B1SO4Separation.lean` | B1-2（SO(4) 作用の書き下しと積分条件の分離）の代数核。 | 15 |
| `CFT/Spherical/B2NeckCapCoords.lean` | B2-1.4（首モードと帽子モードの対応づけ）と B2-3.3.1 | 8 |
| `CFT/Spherical/B2TaubResidual.lean` | B2-3.2.2 / B2-3.2.3（Q₁^full・Q₂^full への候補代入）の代数核と、 | 8 |
| `CFT/Spherical/BartnikMcKinnonOrigin.lean` | 命題集 `LEAN_GAP_TREES.md` 11-11（既知の数値解との照合）のうち、 | 14 |
| `CFT/Spherical/CapKretschmannBlowup.lean` | 段階 5 の補い:帽子の崩壊を曲率の不変量で直接示す、波面の軌道を導く | 14 |
| `CFT/Spherical/CapNeckConformalAssembly.lean` | 帽子と首の共形の枠での組立て | 8 |
| `CFT/Spherical/CapNeckConformalBridge.lean` | 帽子と首の共形の枠における推論の橋 | 7 |
| `CFT/Spherical/CapNeckFullAssembly.lean` | 帽子と首の共形の枠の組立てと、首の座標の両端の極限 | 2 |
| `CFT/Spherical/CapNeckIntegrals.lean` | 積分を使う項目(添付の統合計算スクリプト 検証スクリプト の式による) | 16 |
| `CFT/Spherical/ClaimAssemblyXV19To28.lean` | 体積一定、帽子と首の Dirac 場、断面の形、球対称な | 16 |
| `CFT/Spherical/CompletionNeckDynamics.lean` | 完全化(その1):α-VI.6、α-IV.12、α-IV.3、α-IV.8、α-IV.5 | 12 |
| `CFT/Spherical/ConformalFrameEHDensity.lean` | 共形の枠の Einstein–Hilbert の密度 √g R = 6Ω² − 6Ω□̂Ω。 | 4 |
| `CFT/Spherical/ConformalFrameFreeField.lean` | 共形の枠での重力と Yang–Mills 場の分離 | 5 |
| `CFT/Spherical/ConformalFrameOmega.lean` | 新しい柱 3:共形の枠 ——「物理の時空 = Ω² × 量子の球(静的宇宙 ℝ × S³)」 | 16 |
| `CFT/Spherical/ConformalKillingFlows.lean` | 小分け帳 B1-5.2・B1-6.2・B1-7.1（2・第3の積分条件と三条件の組立て） | 5 |
| `CFT/Spherical/ConformalScalarCurvatureDerivation.lean` | 共形変換でのスカラー曲率の公式の成分計算。 | 13 |
| `CFT/Spherical/ConstantAreaSlices.lean` | 垂直に切った断面積がどこでも一定(r(x) = r₀)という条件を課した初期データに関係する代数恒等式 | 15 |
| `CFT/Spherical/ConstraintPropagation.lean` | α-IV.1(Z1)の幾何の部分:拘束は時間発展で保たれる(拘束の伝播) | 4 |
| `CFT/Spherical/DumbbellBogomolnyBound.lean` | ダンベルの形(続き):W = r′ は仮定ではなく等号の場合 | 7 |
| `CFT/Spherical/DumbbellC1ClassificationStep.lean` | 円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の分類への段 | 3 |
| `CFT/Spherical/DumbbellC1ComponentDecomposition.lean` | ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の成分分解と列挙 | 12 |
| `CFT/Spherical/DumbbellC1EnvelopeClassification.lean` | ダンベルの形:拘束・共形平坦の導出、除外点、包絡線、正則弧の分類 | 15 |
| `CFT/Spherical/DumbbellC1GluingEnumeration.lean` | ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の貼り合わせ条件 | 16 |
| `CFT/Spherical/DumbbellC1InfiniteSequence.lean` | ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の無限列としての | 14 |
| `CFT/Spherical/DumbbellC1SequenceReconstruction.lean` | ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の列レベルの | 13 |
| `CFT/Spherical/DumbbellClock.lean` | XIII.4-B の段 1：円の方程式 r² + ℓ²r′² = ℓ² の C¹ 解を、角度 θ の「時計」で書く。 | 8 |
| `CFT/Spherical/DumbbellClockLift.lean` | XIII.4-B の段 2：円の方程式の C¹ 解は、すべて時計で書ける。 | 14 |
| `CFT/Spherical/DumbbellClockSequence.lean` | XIII.4-B の段 3：時計と、kπ を離れる時刻の列 b との一対一の対応。 | 21 |
| `CFT/Spherical/DumbbellClosedSlice.lean` | XIII.4-B の段 4：閉じた切り口。 | 7 |
| `CFT/Spherical/DumbbellShapeAssembly.lean` | ダンベルの形と有限時間崩壊の組立て（各点の水準）。 | 4 |
| `CFT/Spherical/DumbbellShapeBasics.lean` | B(ダンベルの基礎):時空の切り口のダンベルの形(傾き・面積・体積・接合部の法線の意味)と、 | 12 |
| `CFT/Spherical/DumbbellShapeCircle.lean` | ダンベルの形:(r, W) の平面での円と、その包絡線 | 10 |
| `CFT/Spherical/DumbbellShapeConstraintC1.lean` | ダンベルの形:拘束からの円の導出と、`C¹` 解の部品 | 17 |
| `CFT/Spherical/DumbbellShapeHeadline.lean` | XIII.4-B の見出し：ダンベルの形の定理（`xiii4b_headline`）。 | 11 |
| `CFT/Spherical/ELAlphaMatching.lean` | 段階 2(その 2):同期ゲージ N = 1、β = 0 で、作用の Euler–Lagrange の式は α の方程式の一次結合 | 7 |
| `CFT/Spherical/EYMDCalculus.lean` | XV.27（1）：球対称な EYM–Dirac 系の縮約に使う微分の道具。 | 25 |
| `CFT/Spherical/EYMDCurvature.lean` | XV.27（2）：計量 g = −2e^ω du dv + r²(dθ² + sin²θ dφ²) の Einstein テンソル（r, ω は (u, v) の一般の関数）。 | 16 |
| `CFT/Spherical/EYMDDirac.lean` | XV.27（4）：計量 −2e^ω du dv + r²dΩ² の上の、SU(2) の 2 重項の質量のない 4 次元の Dirac 場。 | 32 |
| `CFT/Spherical/EYMDPropagation.lean` | XV.27（7）：縮約した系の整合性。すべて実際の関数の微分についての主張。 | 21 |
| `CFT/Spherical/EYMDReduction.lean` | XV.27（6）：4 次元の Einstein–Yang–Mills–Dirac の方程式から 2 次元の系への縮約（全成分の同値）。 | 4 |
| `CFT/Spherical/EYMDStress.lean` | XV.27（5）：球対称な Dirac 場の応力と SU(2) のカレント。 | 12 |
| `CFT/Spherical/EYMDYangMills.lean` | XV.27（3）：磁気の ansatz A = W τ₁dθ + W sin θ τ₂dφ + cos θ τ₃dφ（W = W(u, v)）の Yang–Mills の側。 | 10 |
| `CFT/Spherical/EinsteinTensorSphericalMetrics.lean` | 段階 4 の幾何の入力:球対称な計量の Einstein テンソルを Levi-Civita の公式から計算する | 36 |
| `CFT/Spherical/FlatLimit.lean` | 命題集 `LEAN_GAP_TREES.md` 9-2（平坦極限）： | 13 |
| `CFT/Spherical/FourDimensionalMatch.lean` | 段階 2 の補い:縮約した方程式と 4 次元の EYM 方程式の全成分の直接の照合(Palais の対称臨界性を使わない) | 82 |
| `CFT/Spherical/FuchsGoursatCore.lean` | Fuchs 型退化 Goursat 問題の代数・解析核。 | 28 |
| `CFT/Spherical/GeneralShapeModes.lean` | 対称性を仮定しない定式化に向けて:断面の形の自由度 | 7 |
| `CFT/Spherical/GoursatEvolutionConstraints.lean` | 段階 5:時間発展(α-IV.1、IV.2、IV.4、IV.5、IV.7、IV.8、IV.9)を、作用から出た方程式で閉じる | 52 |
| `CFT/Spherical/HiggsSupportedNeck.lean` | α-XI.4(新):首を Higgs 場で支える(EYM–Higgs) | 17 |
| `CFT/Spherical/HjWkbAssembly.lean` | Hamilton–Jacobi の厳密解と WKB 波動関数の Wheeler–DeWitt 方程式 | 1 |
| `CFT/Spherical/HjWkbFunctionLevel.lean` | Hamilton–Jacobi の位相と WKB 波動関数の関数レベルの同定。 | 8 |
| `CFT/Spherical/HorizonValidatedStep.lean` | 地平線正則性と検証付きステップ：合流の区間認定への一段 | 30 |
| `CFT/Spherical/IV5CollapseHeadlineAssembly.lean` | 有限時間崩壊の組立て | 1 |
| `CFT/Spherical/KruskalCouplingLimit.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 9 |
| `CFT/Spherical/KruskalOmegaLimit.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/L19eGenReference.lean` | 命題帳 R2（地平線の分類）: R2-D3.4 —— L19e-gen の必要範囲の確定 | 14 |
| `CFT/Spherical/MinMassFromConstraints.lean` | α-III.7 の合成(評価基準 3-G:質量の下限を定義の書き換えでなく条件から導く) | 1 |
| `CFT/Spherical/MinisuperspaceAssembly.lean` | ミニ超空間：一様な `Ω` の作用、運動方程式、周期、エネルギー、 | 2 |
| `CFT/Spherical/NeckCollapseExact.lean` | 首の崩壊：r が 0 に届くこと（方程式は r > 0 のところだけで仮定する） | 7 |
| `CFT/Spherical/NeckDilatonEquation.lean` | 独立監査の指摘を受けた作り直し:α-IX.14、XI.1、XI.3(首と帽子の動き) | 30 |
| `CFT/Spherical/NeckInstabilityThreshold.lean` | α-XI.1:首の W の不安定性の時間スケールと長さのしきい値 | 8 |
| `CFT/Spherical/NeckThroatCollapse.lean` | α-IV.5(Z9-a, b, c):首の喉の有限時間崩壊を本当に証明する(微分不等式を仮定しない版) | 23 |
| `CFT/Spherical/NoKillingSpinorAssembly.lean` | 帽子の領域だけの仮定での Killing スピノルの不存在：組立て。 | 1 |
| `CFT/Spherical/NoKillingSpinorCap.lean` | α-VIII.7(Z44):帽子の厳密な崩壊で Killing スピノルの不存在を示す(IV.5 の類を使わない版) | 4 |
| `CFT/Spherical/NoKillingSpinorCollapse.lean` | α-VIII.7(Z44):崩壊するダンベルは BPS(超対称)でない | 4 |
| `CFT/Spherical/NoKillingSpinorRegion.lean` | 帽子の Killing スピノルの不存在：曲率の微分を領域の中だけで仮定する | 3 |
| `CFT/Spherical/NoKillingSpinorSymmetric.lean` | α-VIII.7(Z44)の仮定を分ける:監査の指摘「三つの外部の事実をリテラル `* 0` を含む一つの仮定に | 2 |
| `CFT/Spherical/NumericEllipsoidBMCore.lean` | 楕円体変形と Bartnik–McKinnon 列・葉巻列の解析的核 | 28 |
| `CFT/Spherical/NumericWedgeWeylJumpCore.lean` | くさびの捕捉、Weyl 不変量の成長、共形平坦な切り口の跳びについて、 | 18 |
| `CFT/Spherical/OmegaCloseItems.lean` | 段階 19:部分の項目を、定理の形に述べ直して閉じる | 17 |
| `CFT/Spherical/OmegaLastItems.lean` | 段階 20:残りの 5 項目を小分けにして、証明できる核を閉じる | 11 |
| `CFT/Spherical/OpenItemsSplit.lean` | 未着手の三項目(X.11-C、XV.9、X.10-B)を小分けにして、証明できる核を閉じる | 10 |
| `CFT/Spherical/PoleNoPhaseSwitch.lean` | II.3 の小命題 (d)（本人の決定 2026-12-19：C³ を仮定する）：極で平坦相と S³ 相は入れ替わらない。 | 1 |
| `CFT/Spherical/R1ConstraintRegularity.lean` | 命題帳 R1（拘束の伝播を実際の解に当てはめる：データが一段滑らかなら | 19 |
| `CFT/Spherical/R1ConstraintTransport.lean` | 命題帳 R1（拘束の伝播を実際の解に当てはめる）第2段: | 2 |
| `CFT/Spherical/R1HatConstraint.lean` | 命題帳 R1（拘束の伝播を実際の解に当てはめる）第3段: | 15 |
| `CFT/Spherical/R1InteriorAssembly.lean` | 命題帳 R1（拘束の伝播を実際の解に当てはめる）第4段: | 5 |
| `CFT/Spherical/R2BandEstimates.lean` | 命題帳 R2（地平線の分類の対応仮説）第14段: | 6 |
| `CFT/Spherical/R2BootstrapIdentities.lean` | 命題帳 R2（地平線の分類の対応仮説）第12段: | 8 |
| `CFT/Spherical/R2CapProfiles.lean` | 命題帳 R2（地平線の分類の対応仮説）第18段: | 8 |
| `CFT/Spherical/R2HorizonCorrespondence.lean` | 命題帳 R2：地平線の分類の「対応仮説」 | 18 |
| `CFT/Spherical/R2LogOmConcavity.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 10 |
| `CFT/Spherical/R2NoStationaryRegion.lean` | R2-L18:W の停留領域の不在の Lean 形式化。 | 16 |
| `CFT/Spherical/R2OmegaVv.lean` | 命題帳 R2（地平線の分類の対応仮説）第20段: | 10 |
| `CFT/Spherical/R2PhiAuxACapAssembly.lean` | PHI-0.94-d2b1b1b5b1a2a1a3b・a1a3c: 新葉として残した2件を初等的に閉じる。 | 10 |
| `CFT/Spherical/R2PhiAuxAEndpoint.lean` | PHI-0.94-d2b1b1b5b1a2a1 の細分: | 7 |
| `CFT/Spherical/R2PhiAuxAFactors.lean` | PHI-0.94-d2b1b1b5b1a2a1a の細分: | 6 |
| `CFT/Spherical/R2PhiAuxAFrTransport.lean` | PHI-0.94-d2b1b1b5b1a2a1a1: | 6 |
| `CFT/Spherical/R2PhiAuxAFwBand.lean` | PHI-0.94-d2b1b1b5b1a2a1a2: 3因子のうち F_W = [W/(1-W²)]/[W₀/(1-W₀²)] ≤ 7/5 を、 | 7 |
| `CFT/Spherical/R2PhiAuxAMassE.lean` | PHI-0.94-d2b1b1b5b1a2a1a2a2b: 単調性入力のプロファイル認定のうち | 9 |
| `CFT/Spherical/R2PhiAuxAMonoReduce.lean` | PHI-0.94-d2b1b1b5b1a2a1a2a / a3a: 区間認定本体（a1a2a の W bound 6個、a1a3a の | 8 |
| `CFT/Spherical/R2PhiAuxARatio.lean` | PHI-0.94-d2b1b1b5b1a2a の細分: | 9 |
| `CFT/Spherical/R2PhiAuxASignProp.lean` | PHI-0.94-d2b1b1b5b1a2a1a2a2: 単調性入力の符号伝播。帯 | 9 |
| `CFT/Spherical/R2PhiAuxAT3Decay.lean` | PHI-0.94-d2b1b1b5b1a2a1a3: | 7 |
| `CFT/Spherical/R2PhiAuxAT3Transport.lean` | PHI-0.94 の単調性入力のうち T3 := ΩW(1−W²)/(2r²W_u) | 8 |
| `CFT/Spherical/R2PhiCapRest.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 6 |
| `CFT/Spherical/R2PhiDiagJoint.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 5 |
| `CFT/Spherical/R2PhiDiagPrimeSplit.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 6 |
| `CFT/Spherical/R2PhiDiagSecondSplit.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 11 |
| `CFT/Spherical/R2PhiDiagSplit.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 5 |
| `CFT/Spherical/R2PhiHatCrossing.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 18 |
| `CFT/Spherical/R2PhiHatDomination.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 12 |
| `CFT/Spherical/R2PhiJetTransport.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 4 |
| `CFT/Spherical/R2PhiMainDropSplit.lean` | PHI-0.94-d2b1b1b5b1a2 の細分: | 6 |
| `CFT/Spherical/R2PhiMainProfile.lean` | PHI-0.94-d2b1b1b5b1/b5b2 の細分: | 8 |
| `CFT/Spherical/R2PhiMainVariation.lean` | PHI-0.94-d2b1b1b5b1a の細分: | 8 |
| `CFT/Spherical/R2PhiNeckInitial.lean` | PHI-0.94-d2b1b1b4 : | 8 |
| `CFT/Spherical/R2PhiOneSided.lean` | PHI-0.94-d2b1b1b5b の細分: | 9 |
| `CFT/Spherical/R2PhiSourceFactor.lean` | PHI-0.94-d2b1b1b5a/b の前段: | 8 |
| `CFT/Spherical/R2PhiTransportFactor.lean` | PHI-0.94-d2b1b1b5 の細分: | 8 |
| `CFT/Spherical/R2PhiTwoRegime.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 10 |
| `CFT/Spherical/R2PhiVSplit.lean` | 命題帳 R2（地平線の分類の対応仮説）: | 5 |
| `CFT/Spherical/R2PointAnchor.lean` | 命題帳 R2-L11a：R2-5 の仮説の「点錨型」への組み替え。 | 10 |
| `CFT/Spherical/R2ProfiledRiemann.lean` | 命題帳 R2（地平線の分類の対応仮説） 全力プッシュ: | 6 |
| `CFT/Spherical/R2RiemannProfile3.lean` | 命題帳 R2（地平線の分類の対応仮説）第23段: | 6 |
| `CFT/Spherical/R2RminProfile.lean` | 命題帳 R2（一般相対論の閉じ）第25段: | 10 |
| `CFT/Spherical/R2SJointBound.lean` | 命題帳 R2（地平線の分類の対応仮説）第15段: | 7 |
| `CFT/Spherical/R2SharpJointBound.lean` | 命題帳 R2（地平線の分類の対応仮説）第17段: | 10 |
| `CFT/Spherical/R2SignChain.lean` | 命題帳 R2 第16段: | 8 |
| `CFT/Spherical/R2StationarySharp.lean` | 命題帳 R2（地平線の分類の対応仮説）最終プッシュ : | 5 |
| `CFT/Spherical/R2StationarySource.lean` | 命題帳 R2（地平線の分類の対応仮説）第11段: | 5 |
| `CFT/Spherical/R2SubmodularOmega.lean` | 命題帳 R2（地平線の分類の対応仮説） 全力プッシュ: | 6 |
| `CFT/Spherical/R2SvAssembly.lean` | 命題帳 R2（地平線の分類の対応仮説）最終プッシュ : | 13 |
| `CFT/Spherical/R2SvFar0835Barrier.lean` | SV-FAR #20 : the a = 0.835 barrier, quantified. | 6 |
| `CFT/Spherical/R2SvFar2.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-2 : | 8 |
| `CFT/Spherical/R2SvFar4.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-4 : | 7 |
| `CFT/Spherical/R2SvFar5.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-5 | 5 |
| `CFT/Spherical/R2SvFar6.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6 | 5 |
| `CFT/Spherical/R2SvFar6a.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6a | 5 |
| `CFT/Spherical/R2SvFar6b.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b | 6 |
| `CFT/Spherical/R2SvFar6b4.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4 | 7 |
| `CFT/Spherical/R2SvFar6b4a.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a | 9 |
| `CFT/Spherical/R2SvFar6b4a3.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a3 | 12 |
| `CFT/Spherical/R2SvFar6b4a3d.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a3d | 14 |
| `CFT/Spherical/R2SvFar6b4a3d4.lean` | SV-FAR-6b4a3d4 reduction . | 8 |
| `CFT/Spherical/R2SvFar6b4a3d4a.lean` | SV-FAR-6b4a3d4a : cellwise | 5 |
| `CFT/Spherical/R2SvFar6b4a3d4b.lean` | SV-FAR-6b4a3d4b : domination | 7 |
| `CFT/Spherical/R2SvFar6b4a3d4e.lean` | SV-FAR-6b4a3d4e : Phi >= 0 | 5 |
| `CFT/Spherical/R2SvFarBounds.lean` | 命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR : | 7 |
| `CFT/Spherical/R2SvFarD4f2AllCells.lean` | SV-FAR #26 : leaf d4f2c, frozen-profile part. | 6 |
| `CFT/Spherical/R2SvFarD4f2Corner.lean` | Leaf d4f2c2b2c: corner-band simultaneous restriction. | 6 |
| `CFT/Spherical/R2SvFarD4f2CornerMin.lean` | Leaf d4f2c2b2d: corner-band minimization. | 6 |
| `CFT/Spherical/R2SvFarD4f2CoupledAB.lean` | SV-FAR #28 : leaf d4f2c2b, first stage. | 6 |
| `CFT/Spherical/R2SvFarD4f2GenCoupled.lean` | SV-FAR #27 : leaf d4f2c2, first stage. | 6 |
| `CFT/Spherical/R2SvFarD4f2Local.lean` | Leaf d4f2c2b2: localization of the alpha/beta recovery. | 6 |
| `CFT/Spherical/R2SvFarD4f2RowSep.lean` | Leaf d4f2c2b2b: row localization and alpha/beta separation. | 5 |
| `CFT/Spherical/R2SvFarD4f2Stack.lean` | SV-FAR #25 : leaf d4f2 -- combined SV-margin gains | 6 |
| `CFT/Spherical/R2SvFarIntProfDecomp.lean` | SV-FAR #23 : leaf d4f1a1 -- T1/T2 decomposition of | 6 |
| `CFT/Spherical/R2SvFarLadderAudit.lean` | SV-FAR-6b4a3d4e1 : audit of | 7 |
| `CFT/Spherical/R2SvFarRatioFactors.lean` | SV-FAR #21 : factor decomposition of the a = 0.835 | 6 |
| `CFT/Spherical/R2SvFarRumaxSform.lean` | SV-FAR #22 : leaf d4f1a -- where the c-route Rumax | 7 |
| `CFT/Spherical/R2SvFarT2r2Stack.lean` | SV-FAR #24 : leaf d4f1a1c -- T2R2 and the stack of | 6 |
| `CFT/Spherical/R2T1CellBound.lean` | 命題帳 R2（地平線の分類の対応仮説）第24段: | 6 |
| `CFT/Spherical/R2WProfileFixedPoint.lean` | 命題帳 R2（地平線の分類の対応仮説）第22段: | 7 |
| `CFT/Spherical/R2WeightedSourceBound.lean` | 命題帳 R2（地平線の分類の対応仮説）第13段: | 10 |
| `CFT/Spherical/R2WuvMono.lean` | 命題帳 R2（地平線の分類の対応仮説）第19段: | 9 |
| `CFT/Spherical/ReducedActionVariation.lean` | 段階 2(その 1):縮約した作用の変分から、α で使ってきた方程式をすべて導く | 1 |
| `CFT/Spherical/ReissnerNordstromAnalytic.lean` | 命題集 `LEAN_GAP_TREES.md` 12-7.6（荷電セクター：RN 解の明示）の残り： | 13 |
| `CFT/Spherical/ReissnerNordstromSolution.lean` | 命題集 `LEAN_GAP_TREES.md` 12-7.6（荷電セクター：RN 解の明示）： | 12 |
| `CFT/Spherical/SchwarzschildAnalytic.lean` | 命題集 `LEAN_GAP_TREES.md` 9-1・9-2 の残り：解析的な `deriv` 版への移行。 | 15 |
| `CFT/Spherical/SchwarzschildVacuumSolution.lean` | 命題集 `LEAN_GAP_TREES.md` 9-1（シュワルツシルト極限：解そのものの明示）： | 9 |
| `CFT/Spherical/SemiclassicalThroatAssembly.lean` | 帽子の一様な Ω の半古典量子化、喉の YM モード、二つの n の Casimir の分離、 | 7 |
| `CFT/Spherical/ShapeFluctuationsAreaVolume.lean` | 形を自由に動かしたときの変動と、体積一定・断面積一定(G = 1) | 5 |
| `CFT/Spherical/SliceGlobalPhases.lean` | 確かめが足りなかった項目を、ダンベルの幾何で作り直す | 14 |
| `CFT/Spherical/SliceIntervalForms.lean` | II.3 の小命題 (c)：相が決まった区間の上での大域の形（`s3_global`・`flat_global` の区間の版）。 | 3 |
| `CFT/Spherical/SlicePhaseConstant.lean` | II.3 の小命題 (b)：球対称な断面の「相」は、r が 0 にならない区間の上で一つに決まる。 | 1 |
| `CFT/Spherical/SphericalCanonicalAction.lean` | 球対称な EYM の理論の完成に向けて、段階 1・2(G = 1 の単位) | 7 |
| `CFT/Spherical/SphericalDiracThermoClose.lean` | 球対称な部分を閉じる:Dirac 場を含む整合性と、熱力学 | 8 |
| `CFT/Spherical/SphericalReducedLagrangianEL.lean` | XV.11 の小命題 (b)(c)(d)：共形ゲージの縮約ラグランジアンから Euler–Lagrange の式を計算する。 | 24 |
| `CFT/Spherical/SphericalTheoryEntry.lean` | XV.29：球対称な Einstein–Yang–Mills–Dirac の理論の入口。部門ごとの見出しの定理そのものを、一つの定理の連言に束ねる。 | 1 |
| `CFT/Spherical/Stage1FieldsStability.lean` | 完成の第 1 段（完全対称）：条件 1（場の量子化）の残りと、背景の安定性 A2 第2段・A1-10 を閉じる | 8 |
| `CFT/Spherical/StaticDumbbellNonexistence.lean` | α-II.9(Z5)⊘:静的ダンベルの不存在(静的方程式の完全な形) | 10 |
| `CFT/Spherical/StaticSmoothnessMap.lean` | 新しい柱 4:滑らかさの地図 | 8 |
| `CFT/Spherical/StaticUniverseInstability.lean` | 命題帳 C2：C0（n = 1、アインシュタイン静的宇宙、共形平坦な範囲）の代数を Lean に入れる | 8 |
| `CFT/Spherical/ThroatIsometrySL2.lean` | 剛性定理の 3 つの共形キリング場は、喉(Bertotti–Robinson の AdS₂ 部分)の等長変換である(命題 Q11) | 18 |
| `CFT/Spherical/TolmanMagneticModes.lean` | 段5・A2 の第1段：共形の幾何を止めたときの、球対称な磁気的摂動のモード分解 | 11 |
| `CFT/Spherical/TolmanStabilityClosure.lean` | T 群の未 8 項目を閉じる：B1・B2・C3・C4・C5・C6・D1・E1 | 6 |
| `CFT/Spherical/UltrastaticSphereNoGo.lean` | α-VI.3:S³ 相は宇宙定数なしでは静的でない(曲率から導く版) | 5 |
| `CFT/Spherical/UltrastaticSphereSmooth.lean` | 超静的な S³ 相は宇宙定数なしでは静的でないことを、可換環の上と | 15 |
| `CFT/Spherical/UniformYMGeneralSolution.lean` | 一様な Yang–Mills 方向の線形化と、その一般解。 | 8 |
| `CFT/Spherical/UniformYangMillsLinearization.lean` | 一様な Yang–Mills 方向の線形化。 | 2 |
| `CFT/Spherical/WavefrontEvolution.lean` | α-IV 時間発展:波面・崩壊・時計(Z8, Z9, Z10, Z10′, Z13) | 14 |
| `CFT/Spherical/WedgeCompactBounds.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7（一意性）の橋渡し：コンパクト性からの上界・下限。 | 5 |
| `CFT/Spherical/WedgeConstraintPropagation.lean` | 命題集 `LEAN_GAP_TREES.md` 4-2（拘束の伝播、くさび版）： | 7 |
| `CFT/Spherical/WedgeContinuation.lean` | 命題集 `LEAN_GAP_TREES.md` 4-15(大域拡張の障害)の同定 | 2 |
| `CFT/Spherical/WedgeContinuationNoZero.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 3 |
| `CFT/Spherical/WedgeCornerConditions.lean` | 命題集 `LEAN_GAP_TREES.md` 4-13（角条件の導出と照合）： | 26 |
| `CFT/Spherical/WedgeCornerScale.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 14 |
| `CFT/Spherical/WedgeCouplingDivergence.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 8 |
| `CFT/Spherical/WedgeDependence.lean` | 命題集 `LEAN_GAP_TREES.md` 4-8(データへの連続依存性)のくさびへの適用 | 1 |
| `CFT/Spherical/WedgeDifferenceCoefficientsBounded.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7（一意性）の第4歩：差の線形系の源項の係数の有界性。 | 20 |
| `CFT/Spherical/WedgeDifferenceEnergy.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7（一意性）の第2歩：差の場へのエネルギー評価の | 11 |
| `CFT/Spherical/WedgeDifferenceEnergyROm.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7（一意性）の第3歩：差の場へのエネルギー評価の | 22 |
| `CFT/Spherical/WedgeDifferenceSystem.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7（一意性）の第1歩：差の線形系の導出。 | 18 |
| `CFT/Spherical/WedgeEYMSystem.lean` | 命題集 `LEAN_GAP_TREES.md` 4-1（問題の定式化そのもの）： | 3 |
| `CFT/Spherical/WedgeEnergyAnalytic.lean` | 命題集 `LEAN_GAP_TREES.md` 4-5（エネルギー恒等式）の残り：フラックス恒等式そのものの | 10 |
| `CFT/Spherical/WedgeEnergyBalance.lean` | 命題集 `LEAN_GAP_TREES.md` 4-5（エネルギー恒等式）の残り：矩形上の積分収支。 | 5 |
| `CFT/Spherical/WedgeEnergyIdentity.lean` | 命題集 `LEAN_GAP_TREES.md` 4-5（エネルギー恒等式）。 | 9 |
| `CFT/Spherical/WedgeEvolutionMul.lean` | EX-H-1（地平線横断存在定理の入力仕様の第1段）：**乗算形の発展方程式の定式化**。 | 6 |
| `CFT/Spherical/WedgeExistence.lean` | 命題集 `LEAN_GAP_TREES.md` 4-9(くさびの局所存在)と局所適切性 | 19 |
| `CFT/Spherical/WedgeGaugeFixing.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 9 |
| `CFT/Spherical/WedgeHorizonClassification.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 12 |
| `CFT/Spherical/WedgeHorizonConnection.lean` | EX-H-5 の含意部分：**接続定理 CONN**（地平線点を横切る対応の接続）。 | 3 |
| `CFT/Spherical/WedgeHorizonCorrespondence.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 7 |
| `CFT/Spherical/WedgeHorizonDefectB1W0Count.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 18 |
| `CFT/Spherical/WedgeHorizonDefectB1W0CritSign.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 11 |
| `CFT/Spherical/WedgeHorizonDefectB1W0CritSignRight.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 8 |
| `CFT/Spherical/WedgeHorizonDefectB1W0Deriv.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 14 |
| `CFT/Spherical/WedgeHorizonDefectB1W0Threshold.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 14 |
| `CFT/Spherical/WedgeHorizonDefectB1W0Zero.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 16 |
| `CFT/Spherical/WedgeHorizonDefectB1W0Zeros.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 11 |
| `CFT/Spherical/WedgeHorizonDefectC1Zero.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 10 |
| `CFT/Spherical/WedgeHorizonDefectCapSlice.lean` | R2-L19f の一段：帽子面（v = 0）での欠陥ソース項 S の値。 | 5 |
| `CFT/Spherical/WedgeHorizonDefectCoeffZeros.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 10 |
| `CFT/Spherical/WedgeHorizonDefectConstancy.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/WedgeHorizonDefectContinuity.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/WedgeHorizonDefectCorner.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/WedgeHorizonDefectHat.lean` | EX-H の段 (a)：**正則な欠陥 D̂ と、punctured 区間 ODE 一意性＋連続性補題**。 | 9 |
| `CFT/Spherical/WedgeHorizonDefectMassCharge.lean` | 命題帳 R2-L19（S ≡ 0 の偶然の排除）への一段： | 1 |
| `CFT/Spherical/WedgeHorizonDefectPropagation.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 14 |
| `CFT/Spherical/WedgeHorizonDefectRank.lean` | R2-L19f の完結に向けた部品（全力プッシュ）： | 16 |
| `CFT/Spherical/WedgeHorizonDefectRankBox.lean` | R2-L19f-box（R2 最終プッシュ）：組立て定理 | 14 |
| `CFT/Spherical/WedgeHorizonDefectRemainder.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 5 |
| `CFT/Spherical/WedgeHorizonDefectRemainderExtremal.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 12 |
| `CFT/Spherical/WedgeHorizonDefectSource.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 5 |
| `CFT/Spherical/WedgeHorizonDefectSourceDeriv.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 11 |
| `CFT/Spherical/WedgeHorizonDefectSourceDerivClosed.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 4 |
| `CFT/Spherical/WedgeHorizonDefectTransport.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 9 |
| `CFT/Spherical/WedgeHorizonDefectTransportU.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 10 |
| `CFT/Spherical/WedgeHorizonDefectZeroPoint.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 11 |
| `CFT/Spherical/WedgeHorizonDefectZeroPointData.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/WedgeHorizonDvWGrowth.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 16 |
| `CFT/Spherical/WedgeHorizonFirstExit.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 8 |
| `CFT/Spherical/WedgeHorizonFirstZero.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 6 |
| `CFT/Spherical/WedgeHorizonOmegaTermBound.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 7 |
| `CFT/Spherical/WedgeHorizonRApproach.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 7 |
| `CFT/Spherical/WedgeHorizonRProductData.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 18 |
| `CFT/Spherical/WedgeHorizonRProductDataBounds.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 16 |
| `CFT/Spherical/WedgeHorizonRProductQuant.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 6 |
| `CFT/Spherical/WedgeHorizonRProductSign.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 10 |
| `CFT/Spherical/WedgeHorizonRProductStrict.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 8 |
| `CFT/Spherical/WedgeHorizonRProductStrip.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 13 |
| `CFT/Spherical/WedgeHorizonRProductUniform.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8 (b) 対応仮説の証明への一段： | 4 |
| `CFT/Spherical/WedgeHorizonRatioLimit.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 7 |
| `CFT/Spherical/WedgeHorizonRatioODE.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 8 |
| `CFT/Spherical/WedgeHorizonRhoCandidate.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 12 |
| `CFT/Spherical/WedgeLinearBounded.lean` | 小分け帳 A1-10.17（矩形での有界性）と A1-10.18（sup bound の | 51 |
| `CFT/Spherical/WedgeLinearConstraint.lean` | 小分け帳 A1-5・A1-6・A1-7・A1-8（拘束の伝播・ゲージ自由度・ゲージ固定・ | 30 |
| `CFT/Spherical/WedgeLinearCouplingBlocks.lean` | 小分け帳 A2-5.2.1 / A2-5.2.2（計量↔YM 駆動ブロックの一覧）の | 14 |
| `CFT/Spherical/WedgeLinearDriftTerms.lean` | 小分け帳 A2-7.3.4f（ドリフト項別分解の K 依存性）と | 8 |
| `CFT/Spherical/WedgeLinearGauge.lean` | 小分け帳 A1-10.9b.2・A1-10.9c（輸送からの拘束保存、解析版）と | 53 |
| `CFT/Spherical/WedgeLinearMetricFrozen.lean` | 小分け帳 A2-4.2.1 / A2-4.2.2（計量のみ部分系 W ≡ 0 の凍結表 K = 6〜8 | 14 |
| `CFT/Spherical/WedgeLinearModeSums.lean` | 小分け帳 A2-3.3.1 / A2-3.3.2（C0 モードの無限和の厳密化）の有限核の Lean 化。 | 14 |
| `CFT/Spherical/WedgeLinearOrders.lean` | 小分け帳 A1-9（係数の有界性・正則性）の Lean 化（係数層）。 | 34 |
| `CFT/Spherical/WedgeLinearOrdersComplete.lean` | 小分け帳 A1-10.15（χ 側の脱特異化の補完）と A1-10.16（η 側の脱特異化の | 23 |
| `CFT/Spherical/WedgeLinearSystem.lean` | 小分け帳 A1-10.3b・A1-10.3c・A1-10.3.1〜A1-10.3.3・A1-10.4・ | 43 |
| `CFT/Spherical/WedgeLinearTolmanBridge.lean` | 小分け帳 A1-10.3d（トールマン・インスタンス化の橋）と | 45 |
| `CFT/Spherical/WedgeLinearTransportAnalytic.lean` | 小分け帳 A1-10.9b.1（輸送恒等式の deriv 版への移行）の Lean 化。 | 6 |
| `CFT/Spherical/WedgeLinearization.lean` | 小分け帳 A1-2・A1-3・A1-4（線形化の本体）の Lean 化。 | 16 |
| `CFT/Spherical/WedgeLocalExistenceGeneral.lean` | 命題集 `LEAN_GAP_TREES.md` 4-17(くさび系の局所存在、r ≥ r₀ > 0 の小さい特性矩形上)の完成 | 4 |
| `CFT/Spherical/WedgeLocalNoZero.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 3 |
| `CFT/Spherical/WedgeMisnerSharpMass.lean` | 命題集 `LEAN_GAP_TREES.md` 9-1（シュワルツシルト極限：ミスナー–シャープ質量の保存）： | 7 |
| `CFT/Spherical/WedgeOmegaZeroOrder.lean` | 命題集 `LEAN_GAP_TREES.md` 12-8（Ω のゼロの位数と結合 A の発散による | 9 |
| `CFT/Spherical/WedgeTransportAnalytic.lean` | 命題集 `LEAN_GAP_TREES.md` 4-4（輸送部分の常微分方程式化、残りの解析版への移行）： | 7 |
| `CFT/Spherical/WedgeTransportIntegratingFactor.lean` | 命題集 `LEAN_GAP_TREES.md` 4-4（輸送部分の常微分方程式化、部分葉）： | 8 |
| `CFT/Spherical/WedgeTransportODE.lean` | 命題集 `LEAN_GAP_TREES.md` 4-4（輸送部分の常微分方程式化、残りの局所存在）： | 2 |
| `CFT/Spherical/WedgeUniqueness.lean` | 命題集 `LEAN_GAP_TREES.md` 4-7(一意性)の組み立て 第 2・3 段:くさびの 2 つの解は一致する | 30 |
| `CFT/Spherical/WedgeVacuumReduction.lean` | 命題集 `LEAN_GAP_TREES.md` 9-1（シュワルツシルト極限：方程式の部分）： | 12 |
| `CFT/Spherical/WeylMassAssembly.lean` | Weyl 曲率 = 質量 − 磁気の自己エネルギー：組立て。 | 1 |
| `CFT/Spherical/WeylMassMagneticSelfEnergy.lean` | Weyl 曲率 = 質量 − 磁気の自己エネルギー。 | 2 |
| `CFT/Spherical/XV19VolumeAssembly.lean` | 体積一定の条件の組立て（帽子・首・乗数）。 | 6 |
| `CFT/Spherical/XV24ShapePolarizationAssembly.lean` | 断面の形の表示の完全性と、丸さ・ずれ・拘束・回転する首の組立て | 6 |
| `CFT/Spherical/XV25XV26ValidRange.lean` | 体積・面積と形の変動（XV.25）、断面積一定の初期データ（XV.26）の | 29 |
| `CFT/Spherical/XV27Headline.lean` | XV.27：球対称な Einstein–Yang–Mills–Dirac 系の縮約と整合性（見出しの定理）。 | 7 |
| `CFT/Spherical/XV28HeadlineAssembly.lean` | 球対称な熱力学の見出しの連言。 | 1 |
| `CFT/Spherical/XV28ThermoAssembly.lean` | 球対称な熱力学の組立て:地平線近くのユークリッド計量係数、 | 6 |

## Unification（174 モジュール）

| パス | 冒頭説明（第1行） | 定理・補題数 |
|---|---|---:|
| `CFT/Unification/AbelianProjection.lean` | α-VII.1(Z26):方向場 n による Abelian 射影(標準形での定式化) | 5 |
| `CFT/Unification/ActionFromAxioms.lean` | 段階 1:作用原理の導出(幾何の公理から作用が一意に決まること) | 11 |
| `CFT/Unification/ActionSpinConnection.lean` | 作用原理を幾何から導く(α-II.1 の作り直しの後半) | 8 |
| `CFT/Unification/AttractorEntropyAssembly.lean` | アトラクターとエントロピー関数の組立て | 1 |
| `CFT/Unification/AttractorHawkingPageCore.lean` | アトラクターの有効ポテンシャル、Hawking–Page 型の自由エネルギーと | 32 |
| `CFT/Unification/BFBoundLinearModes.lean` | α-VIII.3(Z41)、α-VIII.7(Z44)の線形の部分、α-VIII.5(Z42)の条件つきの算術 | 9 |
| `CFT/Unification/BMinusLDirection.lean` | α-VII.8(Z28-f):B − L の値の群論的な導出(Pati–Salam 型の埋め込み SU(4)_C ⊃ SU(3)_C) | 9 |
| `CFT/Unification/BPSPositivityNoGo.lean` | α-VIII.7(Z44):BPS の no-go の代数的な核心(超対称なハミルトニアンの正値性) | 5 |
| `CFT/Unification/BianchiFaradayChargeConservation.lean` | Bianchi の恒等式、Faraday の法則、電荷の保存。 | 4 |
| `CFT/Unification/BismutFrame.lean` | VIII.2 の補題の 1 段目:捩れのある接続の曲率と、添字の入れかえ(任意次元、正規直交枠) | 16 |
| `CFT/Unification/BlockOrthogonalEquivariance.lean` | 楕円体変形と可換な直交行列の同定と、対称トレースレス空間の | 24 |
| `CFT/Unification/BridgeCommonClock.lean` | 橋 C:共通の時計(X.9) | 9 |
| `CFT/Unification/BridgeNeckTemperature.lean` | 橋 B:首の曲率と温度(否定的な結果 IX.32 が指した先) | 10 |
| `CFT/Unification/BridgeTwistDirac.lean` | 橋 A:W = r′ は「ねじれ」(否定的な結果 VII.8-C が指した先) | 15 |
| `CFT/Unification/CanonicalQuantumFamousAssembly.lean` | 球対称な EYM の正準形式・量子の拘束と、既知の解・重力理論との照合の組立て | 12 |
| `CFT/Unification/CapLinearGaugeClassification.lean` | 帽子の線形摂動(共形平坦・球対称・磁気的な部分)の分類の組立て | 6 |
| `CFT/Unification/ClaimAssemblyVIIVIII.lean` | 単極子ゼロモード、楕円体の対称性の破れと内部 Dirac 核、 | 7 |
| `CFT/Unification/ClaimAssemblyX.lean` | Noether 対称性、WKB のアイコナール条件、色電荷の接合面での跳び、 | 5 |
| `CFT/Unification/ClaimAssemblyX10B13.lean` | 形の揺らぎの二次係数の符号、帽子の線形摂動の積分可能性から | 4 |
| `CFT/Unification/ClaimAssemblyXIXII.lean` | Higgs 場のある帽子と首、単極子の芯、弱重力の窓、 | 6 |
| `CFT/Unification/ColorChargeAssembly.lean` | Witten 型 ansatz における色電荷の接合面での保存の組立て。 | 1 |
| `CFT/Unification/ConformalFlatYangMills.lean` | VIII.2 の 4 段目:共形平坦な 4 次元の計量 U² δ で、U が調和なら、スピン接続は Yang–Mills 方程式をみたす | 10 |
| `CFT/Unification/ConvexWzwDensityBridges.lean` | 凸な内部空間の Dirac 核、WZW 準位の規約依存性、 | 10 |
| `CFT/Unification/CubicInvariant.lean` | X.10-C（7）：三次の不変量は一つ。 | 3 |
| `CFT/Unification/DiagonalFifty.lean` | X.10（3）：対角の su(2) の作用での (3, 3) = 1 + 3 + 5。 | 9 |
| `CFT/Unification/DomainWallZeroModes.lean` | α-VII.8(Z28-f):カイラリティと domain wall — 壁を横切る座標がどの空間にあるか | 14 |
| `CFT/Unification/DumbbellMetric.lean` | VIII.2 の 6 段目:帽子と首の計量 U² δ が、球座標の形に等しいこと | 15 |
| `CFT/Unification/DumbbellSpinConnection.lean` | VIII.2 の 5 段目:Euclid 化した帽子と首の計量で、スピン接続が Yang–Mills 方程式をみたすこと | 27 |
| `CFT/Unification/DyonHiggsQuantizationAssembly.lean` | dyon の首、Higgs 場のある帽子と首、縮約した作用とゲージの数え方の組立て | 3 |
| `CFT/Unification/EYMInitialData.lean` | α-II.1(Z2)の作り直し:ダンベルは SU(2) の Einstein–Yang–Mills(EYM)理論の初期データであり、 | 18 |
| `CFT/Unification/Ellipsoid54Decomposition.lean` | 楕円体変形の空間（対称トレースレス 54）の線形代数としての分解。 | 37 |
| `CFT/Unification/EllipsoidCubic.lean` | X.10-C（5）：丸い球面のまわりでの、二次と三次の係数。 | 10 |
| `CFT/Unification/EllipsoidHeadline.lean` | X.10-C：見出しの組立て。S⁹ の楕円体（k 本の軸の長さが α、10 − k 本の軸の長さが β）の、体積で規格化した全スカラー曲率 | 10 |
| `CFT/Unification/EllipsoidMoments.lean` | X.10-C（3）：球面の上の、q = Σ_{i ∈ s} ω_i²（軸の組 s の成分の 2 乗の和）と w = 1 + (t − 1)q の積分。 | 16 |
| `CFT/Unification/EllipsoidMonotone.lean` | X.10-C（4）：楕円体（k 本の軸の長さが等しく、残りの軸の長さも等しい）の、体積で規格化した全スカラー曲率の増減。 | 12 |
| `CFT/Unification/EllipsoidRicci.lean` | X.10-C（1）：定数の双線形形式 K を単位球面に制限した計量の Ricci 曲率とスカラー曲率（微分の値からの計算）。 | 8 |
| `CFT/Unification/EllipsoidRotation.lean` | X.10（5）：2 次の調和関数の回転と、対称トレースレス行列の共役 S ↦ RSRᵀ の対応。 | 13 |
| `CFT/Unification/EllipsoidScalar.lean` | X.10-C（2）：楕円体 x_i = a_i ω_i（ω ∈ Sⁿ）のスカラー曲率と体積の密度。d_i = a_i² > 0 とする。 | 14 |
| `CFT/Unification/EllipsoidSymmetryAlgebra.lean` | S⁹ の等長群 O(10)、楕円体の線形の対称性 O(4) × O(6)、その Lie 環 | 36 |
| `CFT/Unification/EllipsoidSymmetryExp.lean` | 楕円体の対称性の群 S(O(4) × O(6)) の Lie 環が stab であること | 6 |
| `CFT/Unification/EntropyFunctionAttractor.lean` | α-VIII.3(Z41):非線形アトラクター(Sen のエントロピー関数の方法)の比較模型 | 5 |
| `CFT/Unification/EntropyFunctionCritical.lean` | ディラトンを含むエントロピー関数の臨界点の特徴付け | 13 |
| `CFT/Unification/FamousEquationsCheck.lean` | 有名な方程式がこの理論から出るかの点検(G = 1 を基本に) | 14 |
| `CFT/Unification/G2UnifiedAction.lean` | G2: 重力＋ヤン＝ミルズ＋ディラックを一つの作用にまとめ、一意性を示す（命題帳 G2） | 24 |
| `CFT/Unification/G3ClassicalLimits.lean` | G3: 古典理論の極限の鎖 | 25 |
| `CFT/Unification/GaugeConnectionFullAssembly.lean` | ゲージ場は接続、力は曲率：SU(2) の同定の全射性と組立て。 | 2 |
| `CFT/Unification/GaugeCovariance.lean` | ゲージ共変性:A′ = gAg⁻¹ + g d(g⁻¹) なら F′ = gFg⁻¹ | 2 |
| `CFT/Unification/GaugeStandardEmbedding.lean` | 独立監査の指摘を受けた作り直し:α-VIII.2、VII.8-C、VII.9(ゲージ場とスピノル) | 15 |
| `CFT/Unification/HyperchargeCommutantAssembly.lean` | 超電荷の障害：so(4) の中の可換子の分類と左の作用 | 2 |
| `CFT/Unification/HyperchargeObstructionAssembly.lean` | 左の作用だけでは独立な超電荷を作れないことの組立て | 1 |
| `CFT/Unification/IdeaChecks.lean` | アイデアの検証:証明できる部分だけ | 11 |
| `CFT/Unification/JTNeckAssembly.lean` | 首の近くの JT 重力の組立て。 | 3 |
| `CFT/Unification/LovelockAssembly.lean` | Lovelock 型一意性の組立てと仮定の本質性。 | 30 |
| `CFT/Unification/LovelockFourDimAssembly.lean` | C-1 の組立て：4 次元で発散ゼロな重力テンソルは E = α·G + γ·g に限る。 | 6 |
| `CFT/Unification/LovelockLinearCurvature.lean` | 外部定理の自前化 ： | 8 |
| `CFT/Unification/MagneticChargeQuantizationAssembly.lean` | 磁荷の量子化と Chern 数の組立て | 1 |
| `CFT/Unification/MagneticWindingAssembly.lean` | 遷移関数の巻き数と磁荷の量子化の組立て | 4 |
| `CFT/Unification/MaxwellEquationsDerivation.lean` | α-VII.1 (Z25):Maxwell 方程式の幾何学的導出(Bianchi 恒等式と運動方程式を区別) | 4 |
| `CFT/Unification/MaxwellFirstVariationSmooth.lean` | 電磁気学の第一変分を、可換環の上と ℝ⁵ 上の C^∞ 関数の上で述べる。 | 4 |
| `CFT/Unification/MaxwellFromAction.lean` | 段階 2(その 3):作用から電磁気学(電気の側)と解析力学へ(α-IX.1〜IX.3、IX.5〜IX.9) | 15 |
| `CFT/Unification/MaxwellGaussAmpereSmooth.lean` | Maxwell 方程式のベクトル形 ∇·E = ρ、∇×B = J + ∂_tE を、 | 6 |
| `CFT/Unification/MaxwellStressConservationSmooth.lean` | Maxwell 応力テンソルの発散の恒等式と保存則を、可換環の上と | 3 |
| `CFT/Unification/MaxwellVectorEquations.lean` | Maxwell 方程式のベクトル形：Euler–Lagrange 方程式の 4 成分すべてから | 3 |
| `CFT/Unification/MixingLevelEndpointAssembly.lean` | 重力波とゲージ場の混合の選択則、左不変な部分空間の上の Dirac 準位、 | 12 |
| `CFT/Unification/MonopoleBundleChern.lean` | α-VII.1(Z24〜Z26):単極子の束と S³ 上の一様な Yang–Mills 場(座標表示での形式化) | 9 |
| `CFT/Unification/MonopoleDiracGenerations.lean` | α-VII 電磁気と標準模型(Z28-f) | 3 |
| `CFT/Unification/N1ObstructionBreaking.lean` | α-VII.3(Z28)⊘ と α-VII.8(Z28-f)◎:表現論の障害 N1 とその解消(N1-break) | 17 |
| `CFT/Unification/NeckDilatonKillingAssembly.lean` | 首の dilaton が選ぶ Killing ベクトルと、加速度と局所温度の | 3 |
| `CFT/Unification/NoetherFromLagrangian.lean` | ラグランジアンから導く Noether の定理 | 1 |
| `CFT/Unification/NoetherWkbDegreeBridges.lean` | Noether 電荷、WKB の先行次数、はりねずみの次数の橋 | 8 |
| `CFT/Unification/NoetherWkbNeck.lean` | 独立監査の指摘を受けた作り直し:α-X.1、X.2、X.4、X.5 | 9 |
| `CFT/Unification/NonemptyA.lean` | 台帳の「完」の定理の仮定をみたす例（I〜V、簡単な値で済むもの） | 74 |
| `CFT/Unification/NonemptyB.lean` | 台帳の「完」の定理の仮定をみたす例（VI〜VIII、簡単な値で済むもの） | 31 |
| `CFT/Unification/NonemptyC.lean` | 台帳の「完」の定理の仮定をみたす例（IX・X、簡単な値で済むもの） | 130 |
| `CFT/Unification/NonemptyD.lean` | 台帳の「完」の定理の仮定をみたす例（XI〜XV、簡単な値で済むもの） | 279 |
| `CFT/Unification/NonemptyFreeField.lean` | `FreeFieldForm` の仮定をみたす例（首と帽子）と、`HomogeneousWave` の値の計算。 | 3 |
| `CFT/Unification/NonemptyHandA.lean` | 台帳の「完」の定理の仮定をみたす例（I〜V、手で選んだ値） | 74 |
| `CFT/Unification/NonemptyHandB.lean` | 台帳の「完」の定理の仮定をみたす例（VI〜VIII、手で選んだ値） | 49 |
| `CFT/Unification/NonemptyHandC.lean` | 台帳の「完」の定理の仮定をみたす例（IX・X、手で選んだ値） | 91 |
| `CFT/Unification/NonemptyHandD.lean` | 台帳の「完」の定理の仮定をみたす例（XI〜XV、手で選んだ値） | 86 |
| `CFT/Unification/NonemptyHandE.lean` | 台帳の「完」の定理の仮定をみたす例（XI〜XV の厳密解を使うもの、と I〜V の残り） | 87 |
| `CFT/Unification/NonemptyHandF.lean` | 台帳の「完」の定理の仮定をみたす例（最後の分：首の厳密解と、面積一定の切り口） | 50 |
| `CFT/Unification/NonemptyHandG.lean` | 台帳の「完」の定理の仮定をみたす例（XIII.4-B・XV.9・XV.10-T・IX.29、手で作るもの） | 58 |
| `CFT/Unification/NonemptyHeadlines.lean` | X.6：台帳の「完」の定理の仮定をみたす例（入口） | 0 |
| `CFT/Unification/NonemptyII5.lean` | II.5 の定理の仮定をみたす例 | 38 |
| `CFT/Unification/NonemptyIX14.lean` | IX.14 の定理の仮定をみたす例 | 13 |
| `CFT/Unification/NonemptyIX34.lean` | IX.34 の代表定理の仮定をみたす例 | 3 |
| `CFT/Unification/NonemptyIndex.lean` | 索引（`CFT/Index.lean`）にだけ名前が出る定理などの、仮定をみたす例 | 43 |
| `CFT/Unification/NonemptyIndexHand.lean` | 索引（`CFT/Index.lean`）にだけ名前が出る定理の、仮定をみたす例（手で作るもの） | 26 |
| `CFT/Unification/NonemptyMassAction.lean` | `MassAction`・`MassActionSolve` の仮定をみたす例。 | 5 |
| `CFT/Unification/NonemptyNew.lean` | 台帳の「完」の定理の仮定をみたす例（XIII.4-B・XV.9・XV.10-T・IX.29、自動で見つかるもの） | 48 |
| `CFT/Unification/NonemptyRestA.lean` | 台帳の「完」の定理の仮定をみたす例（I〜V、個別に作るもの） | 4 |
| `CFT/Unification/NonemptyRestB.lean` | 台帳の「完」の定理の仮定をみたす例（VI〜VIII、個別に作るもの） | 4 |
| `CFT/Unification/NonemptyRestC.lean` | 台帳の「完」の定理の仮定をみたす例（IX・X、個別に作るもの） | 32 |
| `CFT/Unification/NonemptyRestD.lean` | 台帳の「完」の定理の仮定をみたす例（XI〜XV、個別に作るもの） | 46 |
| `CFT/Unification/NonemptySelf.lean` | X.6 の行に名前がある定理（帽子・磁気・窓・接合の例の存在）自身の、仮定をみたす例 | 10 |
| `CFT/Unification/NonemptyShapes.lean` | 台帳の定理を、帽子 a = cos η と首 A = cos t、R = 1 に実際にあてはめる | 10 |
| `CFT/Unification/NonemptySuperposition.lean` | 倍率の足し算（XIV.8）の見出しの仮定をみたす例：枝ごとに見る | 1 |
| `CFT/Unification/NonemptyText.lean` | 台帳の「完」の行の本文にだけ名前が出る定理の、仮定をみたす例（自動で見つかるもの） | 98 |
| `CFT/Unification/NonemptyTextHandA.lean` | 台帳の本文に名前のある定理の仮定をみたす例（Berry–Wigner・帽子と首の貼り合わせ・閉じた切り口・光の前面、手で作るもの） | 51 |
| `CFT/Unification/NonemptyTextHandB.lean` | 台帳の本文に名前のある定理の仮定をみたす例（ゲージ接続・有限時間でのつぶれ・接合・Lovelock・端点、手で作るもの） | 66 |
| `CFT/Unification/NonemptyTextHandC.lean` | 台帳の本文に名前のある定理の仮定をみたす例（首の厳密解・2+2 分解・Kerr–Newman の首・最小の質量、手で作るもの） | 64 |
| `CFT/Unification/NonemptyTextHandD.lean` | 台帳の本文に名前のある定理の仮定をみたす例（Tolman の温度・XI〜XV の組立て・エントロピー関数、手で作るもの） | 39 |
| `CFT/Unification/NonemptyV7.lean` | V.7 の定理の仮定をみたす例（帽子 a = cos η と、a = e^s） | 46 |
| `CFT/Unification/NonemptyV7N.lean` | V.7-N の定理の仮定をみたす例 | 19 |
| `CFT/Unification/NonemptyV7p.lean` | V.7′ の定理の仮定をみたす例 | 30 |
| `CFT/Unification/NonemptyVI6.lean` | VI.6 の定理の仮定をみたす例（標準の表現 S と、S から S への恒等写像） | 10 |
| `CFT/Unification/NonemptyVII4.lean` | VII.4 の定理の仮定をみたす例 | 13 |
| `CFT/Unification/NonemptyVIII2.lean` | VIII.2 の代表定理の仮定をみたす例 | 9 |
| `CFT/Unification/NonemptyXI7B.lean` | XI.7-B の代表定理の仮定をみたす例 | 5 |
| `CFT/Unification/NonemptyYamabeNeckAssembly.lean` | 非空性の証人の値の同定、形の揺らぎの二次係数の整数次数での | 5 |
| `CFT/Unification/OrthogonalLieIrreducible.lean` | X.10（1）：so(n) の作用での既約性（Lie 環の段）。 | 11 |
| `CFT/Unification/PatiSalamChargeUnique.lean` | VII.8 の仕上げ：電荷 Q = T₃L + T₃R + (B − L)/2 は選んで入れた式ではなく、条件から決まる。 | 9 |
| `CFT/Unification/PatiSalamEmbeddingNeckBridges.lean` | 楕円体変形の可換子の特徴付けと電荷の決定、標準埋め込みにおける | 7 |
| `CFT/Unification/PatiSalamFiftyFour.lean` | X.10（2）：54 の成分と su(2)_L ⊕ su(2)_R ⊕ su(4) の作用。 | 21 |
| `CFT/Unification/PatiSalamGeneration.lean` | VII.8 の見出し：SO(10) → Pati–Salam と一世代の電荷 | 154 |
| `CFT/Unification/PatiSalamLieEquiv.lean` | so(6) ≅ su(4)、so(4) ≅ su(2) ⊕ su(2)（実 Lie 環の同型の具体的な構成） | 132 |
| `CFT/Unification/PerfectFluidAssembly.lean` | 完全流体の連続の式と相対論的 Euler 方程式を一つの定理にまとめる。 | 1 |
| `CFT/Unification/PerfectFluidSmooth.lean` | 完全流体の連続の式と相対論的 Euler 方程式を、ℝ⁴ 上の C^∞ 関数で述べる。 | 2 |
| `CFT/Unification/RelativisticFluidMHD.lean` | α-IX.16〜IX.20:流体と磁気流体(作用原理・保存則からの帰結) | 12 |
| `CFT/Unification/RepresentationIrreducibility.lean` | 直交群の表現の既約性、ブロック分解に対する Schur 型の結論、 | 54 |
| `CFT/Unification/S9ToPatiSalam.lean` | α-VII.8(Z28-f):内部空間 S⁹ から Pati–Salam への写像と一世代の電荷(台帳 40022e17 の経路) | 5 |
| `CFT/Unification/SO10ChargeUniqueness.lean` | α-VII.8(Z28-f)の「電荷の割り当て」を入力から定理へ | 6 |
| `CFT/Unification/SelfDualCapAssembly.lean` | 帽子の自己双対接続の係数 c = 1 + iȧ の曲率の係数、Friedmann の式、 | 2 |
| `CFT/Unification/SelfDualConnection.lean` | 新しい柱 2:自己双対接続 A = Γ + iK で帽子と首を書き直す(テスト A・B) | 14 |
| `CFT/Unification/SelfDualFormulasL1.lean` | 命題帳 L1：QG1〜QG7 で新しく出た式を形式化する | 16 |
| `CFT/Unification/SelfDualPhaseClassification.lean` | Hawking–Page 型の比較の温度による完全な分類と、帽子・首の | 7 |
| `CFT/Unification/SphereBasics.lean` | 単位球面 S^{N−1} ⊂ ℝ^N の上の微積分の土台（X.10-B）。 | 21 |
| `CFT/Unification/SphereConformalCurvature.lean` | 共形な計量のスカラー曲率と、その積分（X.10-B の定理 A）。 | 22 |
| `CFT/Unification/SphereCurvature.lean` | 座標の計量の成分の偏微分から作るスカラー曲率（X.10-B）。 | 10 |
| `CFT/Unification/SphereDivergence.lean` | 単位球面の上の積分と部分積分（X.10-B）。 | 31 |
| `CFT/Unification/SphereFirstVariation.lean` | 丸い球面はすべての方向の計量の変分について停留点である（X.10-B）。 | 35 |
| `CFT/Unification/SphereFrameInvariance.lean` | スカラー曲率が枠の選び方によらないこと（X.10-B）。 | 39 |
| `CFT/Unification/SphereHarmonicSmooth.lean` | C² の調和関数は滑らか（X.10-B で `Harm` に C³ を仮定しないため）。 | 8 |
| `CFT/Unification/SphereHarmonics.lean` | 球面調和関数の次数と固有値（X.10-B）。 | 32 |
| `CFT/Unification/SphereIsotropy.lean` | 楕円体の変形（k = 2）の二次の係数が方向を選ばないこと（X.10-B）。 | 25 |
| `CFT/Unification/SphereParamVariation.lean` | 積分の第二変分の一般の形（X.10-B）。 | 4 |
| `CFT/Unification/SphereRadialDeformation.lean` | 単位球面の法線方向の変形（X.10-B）。 | 13 |
| `CFT/Unification/SphereShapeCurvatureHeadline.lean` | X.10-B の見出し（曲率の形）：球面 Sⁿ の形の揺らぎの二次の項。 | 18 |
| `CFT/Unification/SphereShapeHeadline.lean` | X.10-B の見出し：球面 Sⁿ の形の揺らぎの二次の項。 | 10 |
| `CFT/Unification/SphereShapeVariation.lean` | 形の変形の作用の第二変分（X.10-B の定理 B）。 | 31 |
| `CFT/Unification/SphereStationary.lean` | 丸い球面はすべての方向の計量の変分について停留点である（X.10-B、積分の段）。 | 6 |
| `CFT/Unification/SphereStereoChart.lean` | 球面の立体射影の座標と、その座標での計量の 2 階までの微分（X.10-B）。 | 32 |
| `CFT/Unification/SphereYamabe.lean` | 単位球面 Sⁿ の上の山辺の汎関数の第二変分（X.10-B）。 | 15 |
| `CFT/Unification/SpinConnectionUnique.lean` | II.1 の小命題 (a3)：球対称な 3 次元計量 ds² + r²dΩ² のねじれなしで反対称な接続は一つだけで、 | 2 |
| `CFT/Unification/SpinFrameDerivatives.lean` | II.1 の小命題 (a2)：`CFT.Action.de`（枠の外微分のジェットの値）が実際の微分であること。 | 1 |
| `CFT/Unification/SpinLieRepresentation.lean` | Clifford の関係式から作る so(n) のスピノル表現（一般の添字） | 14 |
| `CFT/Unification/SpinorPatiSalamDecomposition.lean` | 16 = (4, 2, 1) ⊕ (4̄, 1, 2)：スピノル表現の具体的な分解 | 74 |
| `CFT/Unification/SpinorSixteen.lean` | SO(10) のスピノル表現の具体的な構成（32 次元）と、カイラリティ +1 の 16 次元の重み | 25 |
| `CFT/Unification/StandardEmbeddingBianchi.lean` | α-VIII.2(Z39, Z40):標準埋め込みで Green–Schwarz の Bianchi 恒等式の右辺が消えること(代数的な部分) | 9 |
| `CFT/Unification/StandardEmbeddingEOM.lean` | α-VIII.2(Z39, Z40):標準埋め込みで α′ の項が消えることを、作用ではなく運動方程式のレベルで示す | 11 |
| `CFT/Unification/StandardEmbeddingHeadline.lean` | VIII.2 の見出し:標準埋め込みで α′ 項が消え、Ω の方程式も成り立つこと | 11 |
| `CFT/Unification/StringAttractorDilaton.lean` | α-VIII.3(Z41):弦理論の作用でのアトラクター(ディラトンを含む) | 10 |
| `CFT/Unification/SymmetricUtiyamaInvariant.lean` | 外部依存 C-2・C-3 の対称な場合の自前化 | 5 |
| `CFT/Unification/THooftTensor.lean` | α-VII.1(Z26):Abelian 射影と 't Hooft テンソル(微分まで含めた定式化) | 4 |
| `CFT/Unification/TorsionLowOrder.lean` | VIII.2 の補題の 3 段目:f = ∂φ、s ≠ 0 のとき、低次の方程式 E = 0 は | 7 |
| `CFT/Unification/TorsionYangMills.lean` | VIII.2 の補題の 2 段目:Bergshoeff–de Roo 型の恒等式(任意次元、正規直交枠) | 12 |
| `CFT/Unification/TwistZeroModeAssembly.lean` | ねじれ W = r′ のもとでの一重項の残差とゼロモードの組立て。 | 6 |
| `CFT/Unification/UnificationConsistencyChecks.lean` | α-X:統一と整合性(X.1〜X.6) | 12 |
| `CFT/Unification/UnifiedEquationPhases.lean` | α-II 統一方程式 U21′ と三つの相(Z2〜Z5) | 17 |
| `CFT/Unification/WZWLevelObstruction.lean` | α-VIII.5(Z38、Z42):ℓ*² と α′ の関係、SU(2)_k WZW のレベルの障害 | 7 |
| `CFT/Unification/WeakGravityWindow.lean` | Weak Gravity Conjecture(WGC)のまわりで、この理論の中で閉じる部分 | 9 |
| `CFT/Unification/WgcCasimirDiracBridges.lean` | 弱重力の条件の電気的な形と磁気的な形の同値、宇宙定数の上限の | 8 |
| `CFT/Unification/XI8WgcHeadlineAssembly.lean` | 弱重力の条件、首の安定との窓、宇宙定数の上限、 | 1 |
| `CFT/Unification/XII4NeckRotationBoostAssembly.lean` | 首の回転とブーストへの分解の組立て | 2 |
| `CFT/Unification/XTenHeadline.lean` | X.10：見出しの組立て。S⁹ の楕円体の変形（10×10 の対称トレースレス行列、54 次元）の、Pati–Salam の部分環のもとでの分解と、随伴 Higgs の候補。 | 7 |
| `CFT/Unification/XV12CanonicalMassAssembly.lean` | 球対称な EYM の正準形式（G = 1）における拘束の質量の形の組立て。 | 4 |
| `CFT/Unification/XV12XV13XV15FunctionBridges.lean` | 球対称な EYM の正準形式・量子の拘束・既知の解との照合について、 | 9 |
| `CFT/Unification/XV15BirkhoffRNAssembly.lean` | Birkhoff・Schwarzschild・Reissner–Nordström の照合の組立て（G = 1）。 | 4 |
| `CFT/Unification/XV15HeadlineAssembly.lean` | Birkhoff・Schwarzschild・Reissner–Nordström の照合の見出しの連言 | 1 |
| `CFT/Unification/XV16HeadlineAssembly.lean` | 首の近くの JT 重力の照合の見出しの連言。 | 1 |
| `CFT/Unification/XV17HeadlineAssembly.lean` | 熱力学の照合の見出しの連言（G = 1）。 | 1 |
| `CFT/Unification/XV17ThermodynamicsAssembly.lean` | 熱力学の照合の組立て（G = 1）。 | 6 |
| `CFT/Unification/YangMillsVariation.lean` | α-IX.4:SU(2) = Q の Yang–Mills の第一変分(非可換の電気の側) | 8 |

## 付録：歴史記録（v0.6.0 → v1.6.1 ファイル名対応表）

<!-- BEGIN historical renaming table -->
# FILE GUIDE — v0.6.0 → v1.6.1 ファイル名対応表

> 歴史記録：この対応表は v1.6.1 時点の再編の記録であり、現在のモジュール構成（README の Overview が正本）ではない。

v1.6.1 では、初めて見る人がファイル名から内容を判断できるよう、全モジュールを内容を表す名前＋テーマ別フォルダに再編した。
定理名（名前空間）は変更していないので、台帳・別名・監査の参照はそのまま有効。
掃除内容: `cyclic_momentum`（トートロジー）削除、RealLine finals 7件に `@[deprecated]`、α-XV.11 を 完→完（外）、
ルートの `0.3.0` ダンプを除外、生成スクリプトの絶対パスを相対化。

| 新しいパス | 内容 | 旧パス (v0.6.0) |
|---|---|---|
| `CFT/Cartan/AlignedNoGo.lean` | 整列型のC2解は存在しない（Z4-E） | `CFT/Cartan/Aligned.lean` |
| `CFT/Cartan/BjVanishesOnC2.lean` | α-II.5のまとめ：任意のC2枠で Bj = 0 | `CFT/Cartan/SecondStage.lean` |
| `CFT/Cartan/BochnerKappaSign.lean` | Bochner恒等式の各点での帰結 κ(p) ≤ 0（α-II.4） | `CFT/Cartan/BochnerSign.lean` |
| `CFT/Cartan/C2FirstStage.lean` | C2クラス（Codazzi）の1段目：接続係数の一般解 | `CFT/Cartan/C2.lean` |
| `CFT/Cartan/CoefSplitBj.lean` | α-II.5：Bj 多項式の係数分割（生成ファイル） | `CFT/Cartan/SSCoefBj.lean` |
| `CFT/Cartan/CoefSplitK0.lean` | α-II.5：K0 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefK0.lean` |
| `CFT/Cartan/CoefSplitK1.lean` | α-II.5：K1 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefK1.lean` |
| `CFT/Cartan/CoefSplitK2.lean` | α-II.5：K2 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefK2.lean` |
| `CFT/Cartan/CoefSplitK3.lean` | α-II.5：K3 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefK3.lean` |
| `CFT/Cartan/CoefSplitRow3.lean` | α-II.5：row3 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefR3.lean` |
| `CFT/Cartan/CoefSplitRow6.lean` | α-II.5：row6 の係数分割（生成ファイル） | `CFT/Cartan/SSCoefR6.lean` |
| `CFT/Cartan/FirstStageSolution.lean` | α-II.5：1段目の解（e₀v, e₁v を e₂v で表す）と単元の補題 | `CFT/Cartan/SSFirst.lean` |
| `CFT/Cartan/MovingFrame.lean` | Cartan動標構の代数的な形式化（接続・曲率の公理） | `CFT/Cartan/Frame.lean` |
| `CFT/Cartan/SecondStageCompatibility.lean` | α-II.5：2段目の両立条件 rank C ≤ 2 の証明（Z4-3） | `CFT/Cartan/SSJet.lean` |
| `CFT/Cartan/SecondStageRank12.lean` | α-II.5：2段目の係数行列の階数12（Z4-3） | `CFT/Cartan/SSRank.lean` |
| `CFT/Cartan/TorsionLeftKernel.lean` | α-II.5：捩れの行だけの左核 K0〜K3 の恒等式 | `CFT/Cartan/SSK.lean` |
| `CFT/Cartan/TorsionRow3.lean` | α-II.5：2段目の捩れの式 row3 | `CFT/Cartan/SSRows1a.lean` |
| `CFT/Cartan/TorsionRow6.lean` | α-II.5：2段目の捩れの式 row6 | `CFT/Cartan/SSRows2a.lean` |
| `CFT/Cartan/TorsionRows0To2.lean` | α-II.5：2段目の捩れの式 row0〜row2 | `CFT/Cartan/SSRows0.lean` |
| `CFT/Cartan/TorsionRows4To5.lean` | α-II.5：2段目の捩れの式 row4・row5 | `CFT/Cartan/SSRows1b.lean` |
| `CFT/Cartan/TorsionRows7To8.lean` | α-II.5：2段目の捩れの式 row7・row8 | `CFT/Cartan/SSRows2b.lean` |
| `CFT/Cartan/TorsionRows9To11.lean` | α-II.5：2段目の捩れの式 row9〜row11 | `CFT/Cartan/SSRows3.lean` |
| `CFT/Foundations/Basic.lean` | 命題群αの共通importのみ（基礎ファイル、名前は現行維持） | `CFT/Basic.lean` |
| `CFT/Foundations/BerryWignerConnections.lean` | Berry接続とWigner接続はゲージ同値でない:曲率の公式 | `CFT/AlphaI_AW.lean` |
| `CFT/Foundations/CliffordDiracInputs.lean` | Z28-d の入力をClifford代数とKillingスピノルから定理化 | `CFT/AlphaVII_Z28Input.lean` |
| `CFT/Foundations/CyclicFamilyOperators.lean` | 係数行列Cを巡回作用素族 D_m から導き、核を作用素の言葉で読む | `CFT/AlphaI_CFamily.lean` |
| `CFT/Foundations/CyclicMatrixKernels.lean` | 巡回Fueter係数行列Cの階数3と左右の核 γ(−k)ℍ、ℍγ(i) | `CFT/AlphaI_C.lean` |
| `CFT/Foundations/FactorizationClosure.lean` | 巡回族をLaplacianの因数分解から導く:ℤ₄とV₄の分類(段階0・1の閉鎖) | `CFT/AlphaS1_Closure.lean` |
| `CFT/Foundations/FueterOperatorSquares.lean` | Fueter作用素の規約と二乗の公式:D̄_R D_R=Δ₄、双四元数で □ | `CFT/AlphaI_Operators.lean` |
| `CFT/Foundations/LichnerowiczIndexZero.lean` | Lichnerowicz公式のClifford代数と奇数次元の指数0 | `CFT/AlphaVII_Lichnerowicz.lean` |
| `CFT/Foundations/LorentzPolarDecomposition.lean` | ローレンツ群 SL(2,ℂ) の極分解:回転×ブーストの一意性 | `CFT/AlphaPillar_Polar.lean` |
| `CFT/Foundations/PerturbationGeneralLevels.lean` | 非縮退多準位の二次摂動公式（一般形） | `CFT/AlphaVII_RSGeneral.lean` |
| `CFT/Foundations/QuaternionBasics.lean` | α-Iの代数的起点:四元数の規約、二つの実形、射影、Hopf写像 | `CFT/AlphaI.lean` |
| `CFT/Foundations/QuaternionCommutantSO4.lean` | so(4) における SU(2)_L の可換子 = R(Im ℍ)（障害N1の代数） | `CFT/AlphaVII_Commutant.lean` |
| `CFT/Foundations/RayleighSchrodingerPerturbation.lean` | 二次の摂動公式（Rayleigh–Schrödinger）とZ28-dへの適用 | `CFT/AlphaVII_Perturb.lean` |
| `CFT/Foundations/RealFormsQuantumMetric.lean` | 完全化2：四元数の実形とSU(2)、Maurer–Cartan形式と量子球面の量子計量 | `CFT/AlphaCompleteB.lean` |
| `CFT/Foundations/SphereHyperboloidDuality.lean` | 量子球面と質量殻H³は一つの複素構造の二つの顔(Wick回転で接続) | `CFT/AlphaRoot_Duality.lean` |
| `CFT/Geometry/DiagonalClassNonexistence.lean` | 対角計量の類ではRicci固有値の相異なる解はない | `CFT/AlphaII_Diagonal.lean` |
| `CFT/Geometry/EllipsoidConformalEigenvalue.lean` | 楕円体族と共形族でS⁹の規格化最低固有値の2次係数が一致すること | `CFT/AlphaFix_Z28.lean` |
| `CFT/Geometry/GaussMapEmbedding.lean` | 埋め込みと誘導計量から作るGauss写像とその一意性（Z19） | `CFT/AlphaV_GaussMap.lean` |
| `CFT/Geometry/GaussMapMassAngle.lean` | Gauss写像から sin²χ = 2Gm/r を導く（Z19） | `CFT/AlphaV_Gauss.lean` |
| `CFT/Geometry/HyperbolicBPSMonopole.lean` | 完全化3：H³上のBerry接続とHiggs場がBPS方程式を満たすことの検算 | `CFT/AlphaCompleteC.lean` |
| `CFT/Geometry/HyperbolicBPSMonopoleClosed.lean` | BPS方程式の成分恒等式（閉じた形）を複素数上で検算（CompleteCの続き） | `CFT/AlphaCompleteC2.lean` |
| `CFT/Geometry/HyperbolicCurvature.lean` | BPS方程式の舞台の計量 h の断面曲率がすべて −1(H³模型) | `CFT/AlphaI_H3.lean` |
| `CFT/Geometry/OpenHemisphereBijection.lean` | Q(p)=(m/E, p/E) は ℝ³ から開いた上半球 S³₊ への全単射 | `CFT/AlphaI_QBij.lean` |
| `CFT/Geometry/QuantumSphereHyperboloid.lean` | 運動量空間の量子球面Qと質量殻双曲面Hの逆数関係とGudermann関数 | `CFT/AlphaB_QH.lean` |
| `CFT/Geometry/S3ParallelizingTorsion.lean` | S³ = SU(2) の平行化の捩れ・Ricci恒等式と流束量子化 | `CFT/AlphaVIII_WZW.lean` |
| `CFT/Geometry/StrictWindowFlatLimit.lean` | α-II.4の厳密な窓（0 < Rℓ² < 2）とα-III.6の平坦極限 | `CFT/AlphaS3_Closure.lean` |
| `CFT/Geometry/TangentBundleWinding.lean` | S²の接束の遷移関数の回転数 −2（c₁ = χ の同一視） | `CFT/AlphaVII_Tangent.lean` |
| `CFT/Junction/CapNeckGluing.lean` | 帽子と首のC¹貼り合わせと拘束から a=ℓ、首は平坦へ開けない | `CFT/AlphaIII_Glue.lean` |
| `CFT/Junction/CodazziMomentumConstraint.lean` | 球対称切り口のCodazziの式と運動量拘束 | `CFT/AlphaIII_Codazzi.lean` |
| `CFT/Junction/DistributionalShellEquations.lean` | 分布としての接合方程式とδ係数 κ(x₀)[g] の導出 | `CFT/AlphaS4_Distrib.lean` |
| `CFT/Junction/DumbbellJunctionNecessity.lean` | 赤道でのIsrael条件、Penrose型定理からダンベルの必然性 | `CFT/AlphaIII.lean` |
| `CFT/Junction/IsraelGeneral.lean` | 一般の非ヌル超曲面に対するIsrael条件(Lanczos方程式) | `CFT/AlphaIII_Israel.lean` |
| `CFT/Junction/IsraelJunctionFromCurvature.lean` | 曲率とYM応力からIsrael接合条件を閉じる（α-III.1/2/9） | `CFT/AlphaS4_Junction.lean` |
| （v1.6.1 で削除） | RealLine版の最終接合定理（空虚・実関数版に置換済みのため削除） | `CFT/AlphaS4_Final.lean` |
| `CFT/Junction/JunctionUniqueness.lean` | 定理A:帽子と首のつなぎ方の一意性(場所は赤道だけ、C²不可) | `CFT/AlphaJunction_Unique.lean` |
| `CFT/Junction/NullDiscontinuityStress.lean` | ヌルな弱不連続 [F]=k∧α での応力の跳び k^μ[T_μν]=0 | `CFT/AlphaIII_P1.lean` |
| `CFT/Junction/NullShellJunction.lean` | ヌルな殻の接合(球対称Barrabès–Israel)を分布のEinstein方程式から導出 | `CFT/AlphaIII_Null.lean` |
| `CFT/Junction/RealFunctionClosings.lean` | 実関数版の残り:Misner–Sharp全エネルギー0、共形の跳びの二値性 | `CFT/AlphaReal_Rest.lean` |
| `CFT/Junction/RealFunctionJunction.lean` | 接合の最終定理を実関数と弱い形で証明し直す(RealLine不使用) | `CFT/AlphaReal_Junction.lean` |
| `CFT/Junction/RootJunctionJump.lean` | 根幹の見直し1:接合で r″・曲率・応力が跳ぶことの診断 | `CFT/AlphaRoot_Junction.lean` |
| `CFT/Junction/SphericalJunction.lean` | 球対称接合の統一:殻の表面密度 σ=−[r′]/(4πGr₀)、殻なし⇔[r′]=0 | `CFT/AlphaIII_Junction.lean` |
| `CFT/Quantum/AffineQuantizationInnerProduct.lean` | reality条件からaffine群のユニタリ表現で物理的内積を決める | `CFT/AlphaVI_Affine.lean` |
| `CFT/Quantum/BlackHoleThermodynamics.lean` | Hawking温度、第一法則とSmarrの式、Euclid作用 | `CFT/AlphaIX_Thermo.lean` |
| `CFT/Quantum/DiracEndpointAsymptotics.lean` | 動径Dirac方程式の端点漸近形 s^{∓κ} の摂動評価（Z29） | `CFT/AlphaV_Endpoint.lean` |
| `CFT/Quantum/FRWQuantumStress.lean` | 閉じたFRW上の量子応力と半古典的反作用（曲率から計算） | `CFT/AlphaV_FRW.lean` |
| `CFT/Quantum/FermionDiracSpectrum.lean` | 帽子のDirac作用素のスペクトルとゼロモード（スファレロン）、2次元縮約Dirac場 | `CFT/AlphaFermion.lean` |
| `CFT/Quantum/FoldyWouthuysenExact.lean` | 自由Dirac作用素のFoldy–Wouthuysen変換（厳密形） | `CFT/AlphaV_FW.lean` |
| `CFT/Quantum/FoldyWouthuysenExpansion.lean` | FW展開の各項と 1/m の次数（Pauli方程式へ） | `CFT/AlphaV_FWOrder.lean` |
| `CFT/Quantum/FoldyWouthuysenSecond.lean` | Foldy–Wouthuysen変換の2回目：1/m²まで偶部分は不変、運動量と場の交換子 | `CFT/AlphaFix_FW.lean` |
| `CFT/Quantum/HeatKernelA4Derivation.lean` | Gilkeyの公式による熱核係数 a₄ の閉じた導出（Z31） | `CFT/AlphaV_A4.lean` |
| `CFT/Quantum/HemisphereDiracHeatKernel.lean` | 量子半球の共形対応・S³ Dirac準位・熱核係数a₄（α-V集成） | `CFT/AlphaV.lean` |
| `CFT/Quantum/JTFromReduction.lean` | 球対称縮約からJT重力へ:首のエントロピーとSchwarzian | `CFT/AlphaIX_JT.lean` |
| `CFT/Quantum/KMSFluctuationDissipation.lean` | 有限系のKMS条件、揺動散逸の関係、Planck積分 | `CFT/AlphaIX_Stat.lean` |
| `CFT/Quantum/KantowskiSachsWDW.lean` | KS型ミニ超空間のWDW方程式:Hamilton–Jacobi解と首の折り目 | `CFT/AlphaKS_WDW.lean` |
| `CFT/Quantum/MagneticChargeThermo.lean` | 磁荷のEuclid作用を実際に積分して得るI＝β(M＋ΦQ)/2とエントロピーA/4、相比較 | `CFT/AlphaFix_Thermo.lean` |
| `CFT/Quantum/MinisuperspaceBoundaryTerms.lean` | 縮約作用の補強:GHY境界項、規格化、超計量とLB作用素 | `CFT/AlphaIV_Reduction.lean` |
| `CFT/Quantum/MinisuperspaceNeckAction.lean` | 首の縮約作用を4次元作用から導き、Legendre変換でHamiltonianへ | `CFT/AlphaIV_Minisuperspace.lean` |
| `CFT/Quantum/MonopoleZeroModes.lean` | 単位S²上の単極子ゼロモードの厳密解と数え上げ（全部で2q個） | `CFT/AlphaCompleteD.lean` |
| `CFT/Quantum/NeckQuantumStress.lean` | 首 AdS₂×S² 上の共形場の量子応力と反作用（α-V.7-N） | `CFT/AlphaV_NeckQuantum.lean` |
| `CFT/Quantum/NeckWDWReducedPhase.lean` | 首のWDW厳密解と縮約位相空間のPoisson括弧（α-VI） | `CFT/AlphaVI.lean` |
| `CFT/Quantum/OmegaQuantumGeometry.lean` | Ωの量子幾何学(α-XV)と帽子・首の重ね合わせの否定 | `CFT/AlphaOmega_Quantum.lean` |
| `CFT/Quantum/PhysicalBranchAffine.lean` | 物理的な枝・affine量子化・停留位相の条件の補強 | `CFT/AlphaVI_Physical2.lean` |
| `CFT/Quantum/PhysicalInnerProductStates.lean` | 縮約位相空間の物理的内積と K̂ の固有状態 Ψ_C | `CFT/AlphaVI_Physical.lean` |
| `CFT/Quantum/QuantumSphericalWDW.lean` | 球対称WDW方程式:拘束の質量形(Kuchař)、帽子ではFriedmann拘束 | `CFT/AlphaQuantumSpherical.lean` |
| `CFT/Quantum/QuantumStressBackreaction.lean` | 量子場の応力と重力の反作用（閉じた輻射FRW・ESU） | `CFT/AlphaV_Backreaction.lean` |
| `CFT/Quantum/S3DiracReduction.lean` | S³ Dirac作用素の準位 3/2 − 3λ、3/2 + λ への還元 | `CFT/AlphaV_S3Dirac.lean` |
| `CFT/Quantum/S9DiracPerturbation.lean` | S⁹ の Dirac 作用素の二次摂動 λ₂ の導出（Z28-d） | `CFT/AlphaVII_Z28d.lean` |
| `CFT/Quantum/SchwarzianDensityEnsembles.lean` | Schwarzianの厳密な状態密度sinh(2π√(2CE))と微視・正準集団の比較、反作用の保存 | `CFT/AlphaFix_Dyn.lean` |
| `CFT/Quantum/SechFourthIntegral.lean` | 積分 ∫ 2 sech⁴x dx = 8/3（インスタントン作用の 8/3） | `CFT/AlphaVI_Sech.lean` |
| `CFT/Quantum/SecondLawPhaseTransitions.lean` | 焦点化定理、エルゴード性、Landau相転移とHawking–Page型 | `CFT/AlphaIX_Second.lean` |
| `CFT/Quantum/StationaryPhaseConditions.lean` | 波束への停留位相の定理の適用条件（H1〜H3） | `CFT/AlphaVI_Semiclassical.lean` |
| `CFT/Quantum/TraceAnomalyFRWDensity.lean` | トレースアノマリーと保存則からFRW量子応力の密度を決める | `CFT/AlphaV_Anomaly.lean` |
| `CFT/Quantum/WDWExactWKB.lean` | 首のWDW方程式:WKB級数がħ¹で終わり厳密解になる | `CFT/AlphaIV_WKB.lean` |
| `CFT/Quantum/WDWTwoBranches.lean` | WDWの二つの枝、Laplace–Beltrami順序、解の重ね合わせ | `CFT/AlphaIV_WKB2.lean` |
| `CFT/Quantum/WignerRotationHolonomy.lean` | H³と量子半球の共形対応（Gudermann）とWigner回転 | `CFT/AlphaV_Wigner.lean` |
| `CFT/Quantum/ZeroModeL2Condition.lean` | 単極子ゼロモードが L² になる条件 m + q > −1/2 等 | `CFT/ZeroModeL2.lean` |
| `CFT/Spherical/AttractorNeckRadius.lean` | 台帳の作用から導くアトラクターと首の半径 √v₂ = ℓ* | `CFT/AlphaVIII_Z41.lean` |
| `CFT/Spherical/CapKretschmannBlowup.lean` | 帽子のKretschmann不変量 K = 24ℓ⁴/a⁸ と崩壊、波面の軌道 | `CFT/AlphaS5_Curvature.lean` |
| `CFT/Spherical/CapNeckIntegrals.lean` | 積分で示す項目:帽子と首の拘束・YMエネルギー、Beta分布の積率 | `CFT/AlphaIntegrals.lean` |
| `CFT/Spherical/CompletionNeckDynamics.lean` | 完全化1：首の波面到着・有限時間崩壊・中心ODE、HJとPoisson括弧の検算 | `CFT/AlphaCompleteA.lean` |
| `CFT/Spherical/ConformalFrameOmega.lean` | 共形の枠:物理時空=Ω²×静的宇宙、帽子と首は □̂Ω=Ω の解 | `CFT/AlphaPillar_Conformal.lean` |
| `CFT/Spherical/ConstantAreaSlices.lean` | 断面積一定の初期データでの拘束とWの孤立波、首だけが面積を保つこと | `CFT/AlphaConstArea.lean` |
| `CFT/Spherical/ConstraintPropagation.lean` | 球対称EYMの発展で拘束が保たれる(微分体での伝播定理) | `CFT/AlphaIV_Propagation.lean` |
| `CFT/Spherical/DumbbellBogomolnyBound.lean` | ダンベルでW=r′はBogomol'nyi等号の場合：r′²≤W²と質量の微分 | `CFT/AlphaDumbbell_Bogomolny.lean` |
| `CFT/Spherical/DumbbellShapeBasics.lean` | ダンベルの基礎:傾き・帯の面積・帽子の体積・Gauss–Bonnet | `CFT/AlphaIII_Shape.lean` |
| `CFT/Spherical/DumbbellShapeCircle.lean` | (r,W)平面での円r²+ℓ²W²=ℓ²と包絡線、Weyl曲率＝質量−磁気エネルギー | `CFT/AlphaDumbbell_Shape.lean` |
| `CFT/Spherical/ELAlphaMatching.lean` | 同期ゲージで作用のEL方程式⇔αの五方程式(段階2-2) | `CFT/AlphaS2_Match.lean` |
| `CFT/Spherical/EinsteinTensorSphericalMetrics.lean` | 球対称計量のEinsteinテンソルをLevi-Civita公式から計算 | `CFT/AlphaS4_Curv.lean` |
| （v1.6.1 で削除） | RealLine版の発展の最終定理（波面の跳び・帽子崩壊、空虚のため削除） | `CFT/AlphaS5_Final.lean` |
| `CFT/Spherical/FourDimensionalMatch.lean` | 縮約した方程式と4次元EYM方程式の全成分の直接照合(Palais不使用) | `CFT/AlphaS2_4DMatch.lean` |
| `CFT/Spherical/GeneralShapeModes.lean` | 対称性を仮定しない2+2分解:断面の形(β,θ)、ずれ、集束、回転する首 | `CFT/AlphaGeneral.lean` |
| `CFT/Spherical/GoursatEvolutionConstraints.lean` | 二重ヌル発展（Goursat形）と拘束の伝播（α-IV） | `CFT/AlphaS5_Evolution.lean` |
| `CFT/Spherical/HiggsSupportedNeck.lean` | 随伴Higgs場で支える首（EYM–Higgs、α-XI.4） | `CFT/AlphaXI_HiggsNeck.lean` |
| `CFT/Spherical/MinMassFromConstraints.lean` | 拘束条件から導く質量の下限 √π M_Pl/g（α-III.7） | `CFT/AlphaS3_Mass.lean` |
| `CFT/Spherical/NeckDilatonEquation.lean` | 首のJT dilaton方程式の解φ＝A sin＋cos(B cosh＋C sinh)と静的解の不存在 | `CFT/AlphaFix_Neck.lean` |
| `CFT/Spherical/NeckInstabilityThreshold.lean` | 首のWモード不安定性の長さのしきい値（α-XI.1） | `CFT/AlphaXI_NeckInstability.lean` |
| `CFT/Spherical/NeckThroatCollapse.lean` | 首の喉の有限時間崩壊を微分不等式から導いて証明 | `CFT/AlphaIV_Z9.lean` |
| `CFT/Spherical/NoKillingSpinorCap.lean` | 帽子の厳密な崩壊 a = ℓ cos η からKillingスピノルの不存在 | `CFT/AlphaVIII_Z44Cap.lean` |
| `CFT/Spherical/NoKillingSpinorCollapse.lean` | 崩壊するダンベルにKillingスピノルが無いこと（Z44） | `CFT/AlphaVIII_Z44.lean` |
| `CFT/Spherical/NoKillingSpinorSymmetric.lean` | 喉の鏡映対称性から ∂_s r = 0 を証明し仮定を分けたZ44 | `CFT/AlphaVIII_Z44b.lean` |
| `CFT/Spherical/OmegaCloseItems.lean` | 部分項目を閉じる:くさびの捕捉領域、dyonの首、Higgs、共通の時計 | `CFT/AlphaOmega_Close.lean` |
| `CFT/Spherical/OmegaLastItems.lean` | 残り項目を閉じる:スファレロン方向、Hawking–Page型、単極子の芯 | `CFT/AlphaOmega_Last.lean` |
| `CFT/Spherical/OpenItemsSplit.lean` | 未着手項目の分割:反作用の構造、線形重力波、形の揺らぎの二次 | `CFT/AlphaOpen_Split.lean` |
| `CFT/Spherical/ReducedActionVariation.lean` | 球対称の縮約作用の変分から五つの方程式をすべて導く(段階2-1) | `CFT/AlphaS2_Action.lean` |
| `CFT/Spherical/ShapeFluctuationsAreaVolume.lean` | 形の揺らぎ（重力子偏極）と体積・断面積一定の条件 | `CFT/AlphaShapeFluct.lean` |
| `CFT/Spherical/SliceGlobalPhases.lean` | 球対称な断面の大域的分類：S³相・平坦相・首の三つの相と極の正則性 | `CFT/AlphaFix_Geo.lean` |
| `CFT/Spherical/SphericalCanonicalAction.lean` | 球対称EYMの作用→EL方程式と正準ハミルトニアン・質量拘束 | `CFT/AlphaCanonical.lean` |
| `CFT/Spherical/SphericalDiracThermoClose.lean` | 球対称EYM–Dirac系の整合性と熱力学（球対称部分の締め） | `CFT/AlphaSphericalClose.lean` |
| `CFT/Spherical/StaticDumbbellNonexistence.lean` | 静的ダンベルの不存在:W≡0の首か W≡±1の平坦のみ | `CFT/AlphaII_Z5.lean` |
| `CFT/Spherical/StaticSmoothnessMap.lean` | 静的EYMの滑らかさの地図:静的な喉なし、円柱の族、静的宇宙解 | `CFT/AlphaPillar_Smooth.lean` |
| `CFT/Spherical/UltrastaticSphereNoGo.lean` | 超静的なS³相は宇宙定数なしでは静的解にならない | `CFT/AlphaVI_Static.lean` |
| `CFT/Spherical/WavefrontEvolution.lean` | 二重ヌル発展:波面に沿う[W_u]の保存、崩壊、Gudermannian時計 | `CFT/AlphaIV.lean` |
| `CFT/Index.lean` | 命題群αの索引:各項目への仮定を加えない別名(alias)556件 | `CFT/AlphaIndex.lean` |
| `CFT/SphericalTheory.lean` | 球対称EYM–Dirac部門の入口（部門モジュールを一括import） | `CFT/SphericalTheory.lean` |
| `CFT/Unification/AbelianProjection.lean` | 方向場 n によるSU(2)曲率のAbelian射影（Z26） | `CFT/AlphaVII_Abelian.lean` |
| `CFT/Unification/ActionFromAxioms.lean` | 幾何の公理からゲージ群と作用(Maxwell/YM)を一意に導く(段階1) | `CFT/AlphaS1_Derivation.lean` |
| `CFT/Unification/ActionSpinConnection.lean` | 作用を幾何から導く:スピン接続=Wittenの形、W=r′と同値 | `CFT/AlphaII_Action.lean` |
| `CFT/Unification/BFBoundLinearModes.lean` | 線形モードのBF境界と振動解、Z42の条件つき算術 | `CFT/AlphaVIII_BF.lean` |
| `CFT/Unification/BMinusLDirection.lean` | Pati–Salam SU(4) から B−L の向きと電荷を導く | `CFT/AlphaVII_BL.lean` |
| `CFT/Unification/BPSPositivityNoGo.lean` | 超対称ハミルトニアン H = Q†Q + QQ† の正値性とBPS条件 | `CFT/AlphaVIII_BPS.lean` |
| `CFT/Unification/BridgeCommonClock.lean` | 帽子と首の共通の時計は共形時間でなくガウス正規時間であること | `CFT/AlphaBridge_Clock.lean` |
| `CFT/Unification/BridgeNeckTemperature.lean` | 首のJT dilaton不変量と表面重力・加速度の恒等式（Deser–Levin型） | `CFT/AlphaBridge_Thermal.lean` |
| `CFT/Unification/BridgeTwistDirac.lean` | W=r′を「ねじれ」とみる橋：はりねずみ上のDirac一重項と共形移行 | `CFT/AlphaBridge_Twist.lean` |
| `CFT/Unification/DomainWallZeroModes.lean` | Jackiw–Rebbi壁のカイラルなゼロモードと質量殻 | `CFT/AlphaVII_Chirality.lean` |
| `CFT/Unification/EYMInitialData.lean` | ダンベルはSU(2) EYMの初期データ:YM応力の公式と発展での保存 | `CFT/AlphaII_EYM.lean` |
| `CFT/Unification/EntropyFunctionAttractor.lean` | Senのエントロピー関数によるアトラクター（Einstein–Maxwell比較模型） | `CFT/AlphaVIII_Attractor.lean` |
| `CFT/Unification/FamousEquationsCheck.lean` | Birkhoff・Reissner–Nordström・JT重力・Hawking温度が理論から出るかの点検 | `CFT/AlphaFamous.lean` |
| `CFT/Unification/GaugeCovariance.lean` | ゲージ共変性(既に内容を表す名前のため維持) | `CFT/GaugeCovariance.lean` |
| `CFT/Unification/GaugeStandardEmbedding.lean` | 標準埋め込みとEuclidスピン接続so(4)、α′項・H·F項、S²のひねり電荷1/2 | `CFT/AlphaFix_Gauge.lean` |
| `CFT/Unification/IdeaChecks.lean` | アイデア検証集:単極子の統計力学、TTテンソル数、反転対称性 | `CFT/AlphaIdeas_Check.lean` |
| `CFT/Unification/MaxwellEquationsDerivation.lean` | Maxwell方程式の幾何学的導出（Bianchiと変分の区別） | `CFT/AlphaVII_Maxwell.lean` |
| `CFT/Unification/MaxwellFromAction.lean` | 作用の変分からMaxwell方程式(電気の側)と解析力学へ | `CFT/AlphaIX_Classical.lean` |
| `CFT/Unification/MonopoleBundleChern.lean` | 単極子の束・Dirac量子化・Chern数 c₁ = N（Z24/25） | `CFT/AlphaVII_Bundle.lean` |
| `CFT/Unification/MonopoleDiracGenerations.lean` | S²単極子Diracの固有値と世代数（α-VII.7/9） | `CFT/AlphaVII.lean` |
| `CFT/Unification/N1ObstructionBreaking.lean` | 表現論の障害N1とその解消 N1-break（Z28/Z28-f） | `CFT/AlphaVII_N1.lean` |
| `CFT/Unification/NoetherWkbNeck.lean` | Noetherの定理の一般形と循環座標、首の計量でのWKBアイコナール方程式 | `CFT/AlphaFix_Unify.lean` |
| `CFT/Unification/RelativisticFluidMHD.lean` | 完全流体のエネルギー式とEuler方程式、Kelvin循環、帽子=輻射宇宙 | `CFT/AlphaIX_Fluid.lean` |
| `CFT/Unification/S9ToPatiSalam.lean` | S⁹ から Pati–Salam への写像と一世代の電荷表 | `CFT/AlphaVII_SO10.lean` |
| `CFT/Unification/SO10ChargeUniqueness.lean` | SO(10) の超電荷 Y の一意性と電荷公式（Z28-f） | `CFT/AlphaVII_Charge.lean` |
| `CFT/Unification/SelfDualConnection.lean` | Ashtekarの自己双対接続 A=Γ+iK で帽子と首を書き直す | `CFT/AlphaPillar_SelfDual.lean` |
| `CFT/Unification/StandardEmbeddingBianchi.lean` | 標準埋め込みでGreen–Schwarz Bianchi恒等式の右辺が消えること | `CFT/AlphaVIII_Embedding.lean` |
| `CFT/Unification/StandardEmbeddingEOM.lean` | 標準埋め込みでα′項が運動方程式レベルで消えること | `CFT/AlphaVIII_EOM.lean` |
| `CFT/Unification/StringAttractorDilaton.lean` | ディラトンを含む弦の作用でのアトラクター | `CFT/AlphaVIII_StringAttractor.lean` |
| `CFT/Unification/THooftTensor.lean` | 't Hooftテンソルと微分まで含めたAbelian射影（Z26） | `CFT/AlphaVII_Thooft.lean` |
| `CFT/Unification/UnificationConsistencyChecks.lean` | Noether・WKB・ゲージ=接続の統一と整合性（α-X.1〜X.6） | `CFT/AlphaX_Unify.lean` |
| `CFT/Unification/UnifiedEquationPhases.lean` | 統一方程式U21′の係数、満たす三つの相、κの窓定理 | `CFT/AlphaII.lean` |
| `CFT/Unification/WZWLevelObstruction.lean` | ℓ*² = α′/4 の規約とSU(2)_k WZWレベルの障害（Z38/Z42） | `CFT/AlphaVIII_Z38.lean` |
| `CFT/Unification/WeakGravityWindow.lean` | WGCと首の安定条件の窓・Festina Lente（α-XI.8） | `CFT/AlphaWGC.lean` |
| `CFT/Unification/YangMillsVariation.lean` | SU(2) Yang–Mills作用の第一変分と非可換のGauss・Ampère | `CFT/AlphaIX_YM.lean` |

## 第2ラウンド: scripts/ · numerics/ · docs/ · review/ · ルート

生成スクリプトと部品ファイル、数値計算、記録ファイルも内容を表す名前に統一した。Python の相互 import（`from gen3 import …` 等）と生成スクリプトの読み書き先も追随済み。版番号・日付が識別子のファイル（ZENODO_DESCRIPTION_v*.md、監査表 2026-10-21 版など）は改名していない。

| 新しいパス | 内容 | 旧パス |
|---|---|---|
| `audit_raw_v0.2.0.txt` | v0.2.0 時代の `#print axioms` 生出力(1,074行 = v0.2.0 の定理宣言数と一致。現行 `audit.txt` は 2,421行) | `audit_raw.txt` |
| `docs/archive/ArchiveProvenanceNote.md` | archive 内の README と build log が歴史的資料である旨の注記 | `docs/archive/README_NOTE.md` |
| `docs/archive/build_all_2026-10-17b.log` | 日付なしの全体 build log(2,162 steps)。README_NOTE の記述から 2026-10-17b スナップショット期のものと推定(確定ではない) | `docs/archive/build_all.log` |
| `numerics/BartnikMcKinnonBrackets.py` | b_n の括り込みを n ≥ 6 まで延長し bn.npy に保存 | `numerics/bm6.py` |
| `numerics/BartnikMcKinnonMasses.py` | bn.npy から質量 1 − M_n、首の節間隔・長さを集計 | `numerics/bm7.py` |
| `numerics/BartnikMcKinnonShooting.py` | Bartnik–McKinnon 解の分類(節の数)と二分法による射撃の中核 | `numerics/bmS3.py` |
| `numerics/ClosedSolutionsFamily.py` | 閉じた (S³) 解の族 n = 1..10 を反射点条件で射撃、family.pkl を書く(XIV.4) | `numerics/family.py` |
| `numerics/ClosedSolutionsShape.py` | 閉じた解の形状(円柱部分の割合、節間隔) | `numerics/shape.py` |
| `numerics/ConformalSuperpositionCheck.py` | 共形因子の重ね合わせ Ω = A cos η + B/sin u の null–null / +− 成分と YM 実現可能性(XIV.8) | `numerics/omega2.py` |
| `numerics/EllipsoidCurvature.py` | R¹⁰ 内の楕円体の正規化スカラー曲率(Pati–Salam 棄却の数値側) | `numerics/ellipsoid_curvature.py` |
| `numerics/StaticConformalFlatResidual.py` | 静的共形平坦 Ω = Bu/sin u の拘束残差(XIII.4) | `numerics/static_cf.py` |
| `numerics/StaticEYMProperDistance.py` | 静的 EYM+Λ、固有距離ゲージの ODE 系 (rhs, init)。基盤モジュール(台帳 XIV.3, XIV.4) | `numerics/closed.py` |
| `numerics/StaticEYMSpiralShooting.py` | 静的 EYM を正則中心から射撃し (r,W) = (1,0) への螺旋接近を見る | `numerics/static_spiral.py` |
| `numerics/WedgeEvolution.py` | 二重ヌルの楔領域の発展(帽子+首の初期データ) | `numerics/wedge_evolution.py` |
| `numerics/WeylGrowthPerturbedWedge.py` | 摂動した楔発展で Weyl 不変量の増大(クランチ方向)を見る | `numerics/weyl_growth.py` |
| `review/AuditTable_2026-10-16.md` | 2026-10-16 の独立監査表(573個版ソース対象。2026-10-21 版に置換済み) | `review/audit_table.md` |
| `review/DepCheckOutput.txt` | DepCheck.lean の実行出力(最終定理の推移的依存チェック結果) | `review/depcheck.txt` |
| `review/PropositionGroupY_Ledger.md` | 命題群 Y (Y1〜Y32) の研究台帳: CFT 幾何から Berry 接続・BPS・インスタントンへの連鎖の整理 | `review/Y_ledger.md` |
| `review/PropositionGroupZ_Ledger.md` | 命題群 Z: 黒河ダンベルを中心とする幾何学的統合計画 | `review/Z_ledger.md` |
| `review/SnapshotReadme_2026-10-16.md` | 2026-10-16 時点のスナップショット README(α-I〜VIII、定理573個版。docs/archive 側の706個版とは別物) | `review/README_snapshot.md` |
| `review/stage3_2026-10-21/Stage3IndependentChecks.py` | 段階3の独立記号検算スクリプト(23項目) | `review/stage3_2026-10-21/stage3_independent_checks.py` |
| `review/stage3_2026-10-21/Stage3IndependentChecksResults.txt` | 上記検算の結果(PASS 一覧) | `review/stage3_2026-10-21/stage3_independent_checks_results.txt` |
| `review/stage3_2026-10-21/Stage3Summary.md` | 段階3の独立計算と補完の要約 | `review/stage3_2026-10-21/summary.md` |
| `review/stage4_2026-10-21/Stage4IndependentDerivation.py` | 段階4の接合恒等式の独立記号検算 | `review/stage4_2026-10-21/stage4_independent_derivation.py` |
| `review/stage4_2026-10-21/Stage4IndependentDerivationResults.txt` | 上記検算の結果 | `review/stage4_2026-10-21/stage4_independent_derivation_results.txt` |
| `review/stage4_2026-10-21/Stage4Summary.md` | 段階4の独立導出の要約(III.1, III.2, III.9) | `review/stage4_2026-10-21/summary.md` |
| `review/stage5_2026-10-21/Stage5IndependentChecks.py` | 段階5の独立記号検算(微分恒等式・Taylor 係数) | `review/stage5_2026-10-21/stage5_independent_checks.py` |
| `review/stage5_2026-10-21/Stage5IndependentChecksResults.txt` | 上記検算の結果 | `review/stage5_2026-10-21/stage5_independent_checks_results.txt` |
| `scripts/GenerateAuditIndex.py` | モジュール一覧から Audit.lean と CFT.lean を再生成する | `scripts/gen_audit.py` |
| `scripts/S1/QuaternionFamilyRank.py` | 四元数族 Z4(巡回)と V4(Klein)の右加群としての実ランク計算 | `scripts/S1/fam.py` |
| `scripts/S1/ScalarCurvatureGHY.py` | 球対称計量のスカラー曲率と GHY 境界項、1階ラグランジアンへの帰着(段階1) | `scripts/S1/ghy.py` |
| `scripts/S1/ScalarCurvatureWithShift.py` | シフトベクトル b を入れた球対称計量のスカラー曲率と境界項 | `scripts/S1/shift.py` |
| `scripts/S1/YangMillsGaugeCovariance.py` | YM 場の強さ F の無限小ゲージ変換に対する共変性の toy 検算 | `scripts/S1/ymc.py` |
| `scripts/S2/GenerateMatchModule.py` | 拘束・発展方程式の照合モジュール(CFT 本体側)を生成するスクリプト | `scripts/S2/genmatch.py` |
| `scripts/S2/ReducedActionDefinitions.lean` | 生成された Lean 定義群: 縮約ラグランジアン Lag と EL 式 EN/EA/ER/Eb/EW、変分 Tht/Thx | `scripts/S2/defs.lean` |
| `scripts/S2/ReducedVariationEngine.py` | jet 空間での変分計算エンジン。defs.lean と stage2.pkl を生成 | `scripts/S2/gen.py` |
| `scripts/S2/VerifyFieldEquationMatch.py` | 同期ゲージで EL 式と α 側の拘束・発展方程式の一致を検証し certs.pkl を出す | `scripts/S2/match.py` |
| `scripts/S4/AnalysisConstraintTransport.lean` | 実解析: 拘束の輸送、Gudermann/Mercator、波面の出会い、帽子の崩壊、平坦極限 | `scripts/S4/analysis.lean` |
| `scripts/S4/AssembleAllComponentProofs.py` | certall.pkl + certTall.pkl、全成分版の組立(mklean のヘルパを exec) | `scripts/S4/mkall.py` |
| `scripts/S4/AssembleComponentProofs.py` | cert.pkl → 成分証明の組立基盤 → lean.pkl | `scripts/S4/mklean.py` |
| `scripts/S4/AssembleDiagonalRicci.py` | closed.pkl → ric.lean を組立 | `scripts/S4/mk.py` |
| `scripts/S4/AssembleFourDimMatch.py` | cert4dall.pkl + ymdall.pkl + all.lean → 4次元照合モジュールを組立(round 1 で出力先は相対パス化済み) | `scripts/S4/mk4d.py` |
| `scripts/S4/AssembleKretschmann.py` | kret_cert.pkl + kret_cap.pkl → kret.lean を組立 | `scripts/S4/mk7.py` |
| `scripts/S4/AssembleStage5Sections.py` | ym_eq.pkl + cert6/7 → ymeq.lean, goursat.lean, exact.lean を組立 | `scripts/S4/mk5.py` |
| `scripts/S4/AssembleYMDiagonal.py` | ymd.pkl → ymd.lean を組立 | `scripts/S4/mk6.py` |
| `scripts/S4/AssembleYMStressTensor.py` | certT.pkl → ym.lean を組立 | `scripts/S4/mkT.py` |
| `scripts/S4/CapSolutionCertificates.py` | 帽子解の代入証明書 → cert7.pkl | `scripts/S4/cert7.py` |
| `scripts/S4/CertificateAtoms.py` | Lean 式への原子名対応表(A_, names)と変換の基盤 → cert5.pkl | `scripts/S4/cert5.py` |
| `scripts/S4/ChristoffelRicciTables.py` | 対角計量 (N,A,R) とヌル計量 (Om,r) の Christoffel 表を印字する基礎計算 | `scripts/S4/gen.py` |
| `scripts/S4/ClosedFormCertificates.py` | 両計量の曲率の閉形式計算 → closed.pkl | `scripts/S4/gen2.py` |
| `scripts/S4/ConstraintPropagationCertificates.py` | ヌル拘束の伝播の証明書 → cert6.pkl | `scripts/S4/cert6.py` |
| `scripts/S4/DiagonalChristoffelCheck.py` | 対角計量の Christoffel 表 GD を明示した独立検算 | `scripts/S4/chk.py` |
| `scripts/S4/DoubleNullEvolutionJets.py` | 段階5: jet レベルで発展方程式 r_uv, Ω_uv, W_uv を解く | `scripts/S4/s5b.py` |
| `scripts/S4/DoubleNullFieldStrength.py` | 段階5: 二重ヌル計量 (u,v) で YM 場の強さ F を関数形で計算 | `scripts/S4/s5.py` |
| `scripts/S4/EinsteinTensorEngine.py` | 汎用 einstein(g, X): 任意計量から Einstein テンソルを計算するエンジン | `scripts/S4/curv.py` |
| `scripts/S4/ExactCapNeckSolutions.lean` | 外側の厳密解: 帽子(閉じた放射 FRW)と首(AdS₂×S²) | `scripts/S4/exact.lean` |
| `scripts/S4/GenerateCertificatesAll.py` | 全16成分の証明書(D のみ) → certall.pkl | `scripts/S4/gen4all.py` |
| `scripts/S4/GenerateCertificatesSelected.py` | 選択成分(対角+01)の証明書、D と N 両計量 → cert.pkl | `scripts/S4/gen4.py` |
| `scripts/S4/GenerateFourDimCertificates.py` | 4次元照合用の証明書(選択成分) → cert4d.pkl | `scripts/S4/gen4d.py` |
| `scripts/S4/GenerateFourDimCertificatesAll.py` | 4次元照合用の証明書(全成分) → cert4dall.pkl | `scripts/S4/gen4dall.py` |
| `scripts/S4/GenerateYMDiagonalAll.py` | 対角計量 YM 方程式の全成分 → ymdall.pkl | `scripts/S4/genYMDall.py` |
| `scripts/S4/GenerateYMDiagonalSingle.py` | 対角計量 YM 方程式の単一成分 (0,2) → ymd.pkl | `scripts/S4/genYMD.py` |
| `scripts/S4/GenerateYMFourDimUnitLapse.py` | gen4d を exec し、N=1 と置いた4次元 YM 成分を再計算 | `scripts/S4/genym4d.py` |
| `scripts/S4/GenerateYMNullEquations.py` | ヌル計量 (Om,r,W) の YM 方程式 → ym_eq.pkl | `scripts/S4/genYM.py` |
| `scripts/S4/GenerateYMStressCertificates.py` | YM 応力テンソル Tym の証明書(D と N、選択成分) → certT.pkl | `scripts/S4/genT.py` |
| `scripts/S4/GenerateYMStressCertificatesAll.py` | Tym の証明書(D、全16成分) → certTall.pkl | `scripts/S4/genTall.py` |
| `scripts/S4/GoursatFormConstraints.lean` | Goursat の形と拘束の伝播(Cu/Cv、Raychaudhuri) | `scripts/S4/goursat.lean` |
| `scripts/S4/JetSetupEngine.py` | jet 変数・微分・tolean 変換の基盤エンジン(全 gen*/cert* の土台) | `scripts/S4/gen3.py` |
| `scripts/S4/KretschmannBlowupAnalysis.lean` | kret の解析部分: 固有時での a² = ℓ² − τ²、η → π/2⁻ で K → ∞(実数版) | `scripts/S4/kret_an.lean` |
| `scripts/S4/KretschmannCapEvaluation.py` | kret.pkl に帽子の代入 (a, X, Y) を施して評価 | `scripts/S4/kret2.py` |
| `scripts/S4/KretschmannFullContraction.py` | Riemann 全成分と全縮約、帽子評価 → kret_cert.pkl, kret_cap.pkl | `scripts/S4/kret3.py` |
| `scripts/S4/KretschmannInvariant.lean` | 帽子の Kretschmann 不変量 K = 24ℓ⁴/a⁸、発散、ヌル波面の軌道 | `scripts/S4/kret.lean` |
| `scripts/S4/KretschmannJets.py` | jet 変数で Kretschmann 不変量を計算 → kret.pkl | `scripts/S4/kret.py` |
| `scripts/S4/RicciComponentsDiagonal.lean` | ricD_*: 整理済みの対角計量 Ricci 成分 | `scripts/S4/ric.lean` |
| `scripts/S4/RicciComponentsRaw.lean` | ricA_*: 未整理形の Ricci 成分(対角計量、16成分) | `scripts/S4/all.lean` |
| `scripts/S4/YangMillsEquationsDiagonal.lean` | ymD_*: 対角計量での YM 方程式成分 | `scripts/S4/ymd.lean` |
| `scripts/S4/YangMillsEquationsDoubleNull.lean` | 二重ヌル座標の YM 方程式(Z8 の W_uv 式の導出) | `scripts/S4/ymeq.lean` |
| `scripts/S4/YangMillsFieldStrengthStress.lean` | YM の場の強さと応力テンソルの定義(磁気的仮定、Tym) | `scripts/S4/ym.lean` |

## v1.1.1 で追加されたモジュール（2026-11-16、旧名なし）

| 新名 | 内容 |
|---|---|
| `CFT/Quantum/MinisuperspaceVariation.lean` | ミニスーパースペース作用の偏微分 L_a、L_b（命題1-2a） |
| `CFT/Quantum/MinisuperspaceEulerLagrange.lean` | EL方程式とハミルトン方程式の同値（ゲージ Ṅ=0、命題1-2） |
| `CFT/Foundations/WaveCharacteristicData.lean` | 特性波動方程式のモデル解（命題4-3の存在側） |
| `CFT/Quantum/ModeTimeEvolution.lean` | 単一モードの時間発展（命題7-3の中核） |
| `CFT/Foundations/PeriodicIntegrationByParts.lean` | 周期的部分積分と対称性（命題3-3の1次元部分・5-1のモデル） |
| `CFT/Spherical/WedgeEYMSystem.lean` | くさびEYM系の定式化と角条件（命題4-1） |
<!-- END historical renaming table -->
