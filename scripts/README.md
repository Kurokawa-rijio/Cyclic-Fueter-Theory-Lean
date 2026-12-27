# Generator scripts

These SymPy scripts generated the large component identities in the Lean sources and the `linear_combination` certificates used in their proofs. They are provided for transparency; the Lean files are self-contained and building the project does not need them.

- `S1/` — scalar curvature and GHY boundary term of the spherical reduction, YM field-strength formulas (stage 1).
- `S2/` — reduced action, first variation, and the match with the reduced field equations (stage 2, `AlphaS2_Action`, `AlphaS2_Match`).
- `S4/` — Christoffel symbols, Ricci, Einstein, Riemann and Kretschmann tensors, YM stress tensor and YM equations for the diagonal and double-null spherical metrics, and the 16 + 12 component four-dimensional match (`AlphaS4_Curv`, `AlphaS5_Curvature`, `AlphaS2_4DMatch`).
- `GenerateProofIndex.py` — regenerates `docs/PROOF_INDEX_JA.md`, the ledger items in chapter order with their theorems and files.
- `GenerateAuditIndex.py` — regenerates `Audit.lean` and `CFT.lean` from the module list.
- `ClassifyDecls.py` — classifies every declaration by role （公理（仮定）/定義/別名/計算/公式/定理/補題） from statement shape and context: index reference, documentation markers, conclusion shape, proof length and means, position in its file, and later use. It is a lexical guide to the role a declaration plays, not a measure of mathematical depth; each output row records the score and the features that fired. Measured error rate: two blind hand checks of 240 declarations each (population-proportional stratified samples) put the kind wrong in an estimated 28–31% of cases (stratified estimates 28.1% and 30.6%, 95% confidence intervals roughly 23–36%), mostly theorem/lemma/formula role swaps; definitions, aliases and hypothesis bundles, which are fixed by syntax, were not wrong in the samples. Counts by kind are therefore approximate (概数) and must not be used as evidence for any claim. The earlier figure of about 21% (15/71) used a smaller sample and a different boundary convention and is superseded. Run from the repository root, e.g. `python3 scripts/ClassifyDecls.py --out DIR` writes `decl_kinds.tsv` and `hypotheses.tsv` to `DIR`; without `--out` it only prints a summary. Python 3, standard library only; the Lean sources are read, never modified.

The generator scripts use repository-relative paths and can be rerun from the repository root; the certificate files (`*.pkl`) they write are not included. Python 3 with SymPy is required.

`S2/ReducedActionDefinitions.lean`、`S4/` 配下の `.lean` ファイル（`AnalysisConstraintTransport.lean`、`ExactCapNeckSolutions.lean`、`GoursatFormConstraints.lean`）は生成過程の断片であり、プロジェクトのビルド対象ではない。歴史記録として保持し、削除はしない。
