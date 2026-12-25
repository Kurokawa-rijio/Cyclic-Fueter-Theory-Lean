import CFT.Unification.NonemptyA
import CFT.Unification.NonemptyB
import CFT.Unification.NonemptyC
import CFT.Unification.NonemptyD
import CFT.Unification.NonemptyRestA
import CFT.Unification.NonemptyRestB
import CFT.Unification.NonemptyRestC
import CFT.Unification.NonemptyRestD
import CFT.Unification.NonemptyHandA
import CFT.Unification.NonemptyHandB
import CFT.Unification.NonemptyHandC
import CFT.Unification.NonemptyHandD
import CFT.Unification.NonemptyHandE
import CFT.Unification.NonemptyHandF
import CFT.Unification.NonemptyHandG
import CFT.Unification.NonemptyNew
import CFT.Unification.NonemptyShapes
import CFT.Unification.NonemptySuperposition
import CFT.Unification.NonemptySelf
import CFT.Unification.NonemptyIndex
import CFT.Unification.NonemptyIndexHand
import CFT.Unification.NonemptyText
import CFT.Unification.NonemptyTextHandA
import CFT.Unification.NonemptyTextHandB
import CFT.Unification.NonemptyTextHandC
import CFT.Unification.NonemptyTextHandD

/-!
# X.6：台帳の「完」の定理の仮定をみたす例（入口）

* `hyp% T`（`CFT.Foundations.HypothesisType`）は、定理 T の型から「仮定をみたす値がある」という命題を作る。
  結論が ∧ のときは枝ごとに作る。結論の中の ↔・∃・¬・≠・∀ᶠ の内側と、定義で隠れた仮定は開かない。宇宙は 0。
* 「存在しない」ことを述べる定理と、背理法の途中の補題（`forced_relations`、`xiv8_superposition_headline` の枝 2）は、
  全部の仮定をみたす値がない。`hypExcept%`・`hypExceptIn%` で、矛盾を導く仮定を一つだけ外した残りに例があることを示す。
* 例は定数や 0 のことがある。帽子と首に実際にあてはめた形は `NonemptyShapes` にある。
* 項目 → 定理 → 例の対応表は `docs/NONEMPTY_COVERAGE_JA.md`（`scripts/NonemptyCoverage.py` で作る）。
-/
