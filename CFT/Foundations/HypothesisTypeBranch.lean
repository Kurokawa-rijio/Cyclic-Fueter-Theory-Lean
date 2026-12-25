import CFT.Foundations.HypothesisType

/-!
# 枝を選んで一つの仮定を外す命題

`hypExcept% T k` はどの枝でも `k` 番目の仮定を外すので、枝ごとに仮定の並びが違う定理では、
意図しない仮定が外れることがある。`hypExceptIn% T a b k` は、`a` 番目から `b` 番目までの枝（∧ の順、1 から）で
だけ `k` 番目の仮定を外し、ほかの枝では仮定を全部残す。
-/

open Lean Meta Elab Term

namespace CFT.HypothesisType

elab "hypExceptIn% " T:ident a:num b:num k:num : term => do
  let T ← realizeGlobalConstNoOverloadWithInfo T
  let c ← getConstInfo T
  let ty := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => levelZero)
  let full ← leavesDrop 0 ty 0 pure
  let part ← leavesDrop k.getNat ty 0 pure
  let mut ls : Array Expr := #[]
  for h : i in [0:full.size] do
    let e := if a.getNat ≤ i + 1 && i + 1 ≤ b.getNat then part[i]! else full[i]!
    unless ls.contains e do ls := ls.push e
  let some l := ls.back? | throwError "no leaf"
  return ls.pop.foldr (fun a b => mkAnd a b) l

end CFT.HypothesisType
