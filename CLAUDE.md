# このリポジトリでの約束（Cyclic-Fueter-Theory-Lean）

**このリポジトリは公開されている（公開意図の明記）。** このファイル自体も公開物の一部として読まれる前提で書く。未発表の研究メモ・研究ログ・個人的なメモはここに置かない。作業用の私的な指示・記録はリポジトリ外に分離する。

## 進め方

- 本格的に、どんどん進めてよい。ただし**次のことは、する前に本人の確認を取る**：
  - 定理の主張・名前空間・定理名の変更（台帳・別名・監査が参照している）
  - `lake build`・公理の監査など時間のかかる計算、ツールや設定（`.claude/`・`.mcp.json`・`lakefile.lean`）の変更
  - 文献の取得、コミット・push、ファイルの削除
- **確認なしでしてよいこと**：ファイルを読む・探す、ウェブ検索、ファイルの編集（git で戻せる）、変更の点検（`check_proof_diff.py`）、証明の方針や案を作って見せる、質問する。
- 仮定は文献にもとづき、章・節・式番号を示す。わからないこと・確かめていないことは正直に書く。
- 返答は日本語。
- 確認ゲート（`.claude/settings.json`）：ファイルの編集・ウェブ検索・読むだけのコマンド・変更の点検は確認なし。それ以外のコマンドとページの取得は確認が出る。`rm -rf`・`git push --force`・`git reset --hard`・`git clean` は禁止。

## このリポジトリでできること

| できること | 道具 | 状態（2026-11-28） |
|---|---|---|
| 変更の点検（主張の変更・定理の削除・`sorry` などの追加） | `.claude/scripts/check_proof_diff.py` | 動作を確認（主張の書き換えと `sorry` の追加を検出できる） |
| ビルドと公理の監査 | `lake build`、`lake env lean Audit.lean` | CI（GitHub Actions）で毎回実行されている |
| ゴール・エラーの確認、補題の検索 | lean-lsp（MCP、`.mcp.json`、0.33.0） | 未確認（先に `lake build` が必要） |
| 点検の手順 | `.claude/skills/proof-check` | ― |

### 準備が必要なこと・注意

- Lean 4.15.0（`lean-toolchain`）と Mathlib v4.15.0。手元やクラウドでビルドするには elan と、Mathlib のキャッシュ（`lake exe cache get`、数 GB）が要る。時間がかかるので確認を取ってから。
- lean-lsp の LeanSearch・Loogle などは外部のサービスに問い合わせる（Loogle は30秒に3回まで）。
- SymPy の生成スクリプト（`scripts/`）は、ビルドには不要。動かすときは確認を取る。

## Lean の約束

- `sorry`・`admit`・`axiom`・`native_decide` を足さない。必要なときは理由を示して本人に確認する。
- 証明を変えたら `.claude/skills/proof-check` の手順で点検する（主張・`sorry`・公理）。
- 新しい定理を足したら、`scripts/GenerateAuditIndex.py` で `Audit.lean` を作り直す必要があるかを確かめる。
- `lakefile.lean` の設定（リンターの無効化など）は、確認なしに変えない。
