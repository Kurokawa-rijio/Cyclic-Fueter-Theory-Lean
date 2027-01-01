# XV.13 — 傾けた切り口の幾何学的規格化（2027-01-01）

対象は XV.13 のうち、直前の議論「規格化条件の幾何学的整合性」§16.1–16.11 の局所計算とその解析的橋渡し。ほかの命題は変更しない。

## Lean による検証

- モジュール: `CFT/Quantum/XV13GeometryNormalization.lean`
- 名前空間: `CFT.XV13GeometryNormalization`
- Lean 4.15.0 / Mathlib v4.15.0。
- 新規公開定理 44 件。既存の `scripts/GenerateAuditIndex.py` で `CFT.lean` と `Audit.lean` を再生成（差分は新規モジュールとその定理のみ）。
- 追加の axiom、sorry、admit を導入しない。

## 閉じた計算

| 段階 | Lean 定理 | 厳密な内容 |
|---|---|---|
| 1 | `metric_det`, `vertical_contraction`, `horizontal_flux` | 複素行列の det=1、chiral 混合項の消滅、流束の恒等式 |
| 2 | `real_part_square`, `real_part_positive` | 複素 b=u+iv の実部行列の平方完成と正値性（|u|<1） |
| 3 | `stress_conservation_at`, `central_height_variation` | 正則な局所応力について、微分積分交換を局所有界の仮定から導き、両端の流束一致なら高さ微分 0。中央変形の符号まで確認 |
| 4 | `rational_integral`, `radial_substitution`, `radial_integral` | c>0 に対し、広義積分の値 π/[2c(c+1)]。c=1 も別の原始関数により証明。有限上端で変数変換した後に厳密に極限を取る |
| 5 | `complex_pole_re`, `pole_integral`, `complex_radial_integral` | 複素二乗極の実部から内側の広義積分を実際に評価し、物理座標の円形切断の余分の領域の二重積分を証明 |
| 6 | `hole_map_d1`–`hole_map_d3`, `hole_schwarzian`, `hole_stress_density` | z=A(u−2 log|u|−1/u) の三つの実微分を計算し、u<0 の Schwarzian と応力密度を得る |
| 7 | `hole_midline_integral`, `single_hole_energy`, `wedge_coefficient` | ∫₂^∞(v−1)/v⁴ dv=1/12、中線模型の定義された積分は 1/(9w)、指数 1/3 の係数 −1/(54π) |
| 8 | `horizontal_part_from_midline`, `radial_part_from_complex`, `radial_part` | 円形切断の有限部分 I(c)=1/(27c)+1/[54(c+1)] |
| 9 | `counterterm_deriv`, `endpoint_deriv`, `counterterm_zero`, `counterterm_even` | F(b)=log(1−b²)/27+log(1−b²/4)/54, F'(b)=I(1+b)−I(1−b), 変数 b(x) について連鎖律 |
| 10 | `reference_endpoint_a`, `reference_endpoint_y` | 無限 ND 帯の入力係数から定義した −π/[48(y−a)] の a,y 微分 |
| 11 | `geometry_log_limit`, `geometry_exp_limit` | E(u)−2/(9u) の 0 近傍での区間可積分性が示されれば、幾何学的規格化 z→1 を従わせる（この解析的仮定は明示） |
| 12 | `normalization_transport`, `normalization_factor` | 有限高さの輸送恒等式と零高さの端点差の極限を入力し、z_shape=C exp(F(b(a))+F(b(y))) z_geom を導く抽象補題 |

## 物理的同定と未証明部分

「局所模型の複素二重積分」そのものは実際の積分として Lean で証明した。ただし、これが**実際の無限面の正則化 Green 関数**の有限部分を与えることは、別の解析的定理である。
特に `singleHoleEnergy` は変数置換後の積分により定義したモデル量で、無限面上の Green 関数を構築したわけではない。

次の項目は今回の Lean ファイルでは閉じていない。

1. 実際の面の Green 核の構成、斉次条件、角のストレスの展開、凍結模型への一様な有限部分収束（特に零高さと角半径の二重極限）。
2. 実際の縫合面の DtN 作用素、跡族性、相対 Fredholm 行列式の混合変分。正の高さでの式 (16.5) の解析的証明。
3. 物理的な規格化の零高さ極限と、その a,y 微分の有限部分への同定。
4. 格子との一致、特異な虚の切り口変位、作用素の共通定義域、量子拘束代数の閉包。同時極限と b≠0 での完全な古典極限。

条件付き定理は仮定を定理引数として明記している。新規公理による代替ではないが、仮定を物理模型で構築・証明するまで XV.13 全体の証明完了とはしない。

## 再現

```sh
lake build CFT.Quantum.XV13GeometryNormalization
# 既存 CI は Audit.lean のこの名前空間の全定理を監査する。
```

既存の全体ビルドと全体公理監査の結果とは区別する。

### 実行済みローカル検証

新規モジュールの Lean カーネルコンパイル（.olean 生成）成功。生成された監査インデックスから対象44件のみ抽出して、コンパイル済みモジュールを独立に import して `#print axioms` を実行。

- 公開定理: 44/44
- 標準公理のみ `[propext, Classical.choice, Quot.sound]`: 44/44
- `sorryAx`: 0
- コンパイル・監査エラー: 0

全リポジトリの再ビルド・全体監査ではない。
