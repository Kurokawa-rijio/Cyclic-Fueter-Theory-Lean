#!/bin/bash
# Claude Code（クラウド）の環境の「セットアップスクリプト」に貼り付けて使う。
# リポジトリの中のこのファイルは控え。実際に動くのは環境の設定に貼ったもの。
# Lean（elan）と uv（lean-lsp の MCP を動かすため）を入れる。
# Mathlib のキャッシュ取得（lake exe cache get）は数 GB あり時間がかかるので、ここでは行わない。
# セッションの中で、確認を取ってから実行する。
# 失敗してもセッション自体は始まるように、最後に || true を付けている。

curl --proto '=https' --tlsv1.2 -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none || true
pip install --quiet uv || true
