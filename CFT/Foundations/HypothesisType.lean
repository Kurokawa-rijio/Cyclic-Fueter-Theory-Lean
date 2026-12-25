import Mathlib

/-!
# 定理の型から「仮定をみたす例がある」という命題を作る

`hyp% T` は、定理 T の型から機械的に作った命題である。T の結論が連言のときは枝ごとに分け、
各枝で通る変数と仮定をすべて ∃ で束ねる：

  `∀ x, H₁ x → (C ∧ ∀ y, H₂ x y → D)`  から
  `(∃ x, ∃ _ : H₁ x, True) ∧ (∃ x, ∃ _ : H₁ x, ∃ y, ∃ _ : H₂ x y, True)`。

宇宙のレベルの変数は 0 にする。結論の中の `∃`・`↔`・`¬` の内側と、定義で隠れた仮定は開かない。
`nonvac` は、簡単な値を入れて仮定を確かめるタクティクである。
-/

open Lean Meta Elab Term Tactic

namespace CFT.HypothesisType

/-- 枝ごとの ∃ の列を集める -/
partial def leaves (e : Expr) (k : Expr → MetaM Expr) : MetaM (Array Expr) := do
  match e with
  | .mdata _ e => leaves e k
  | .letE _ _ v b _ => leaves (b.instantiate1 v) k
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x =>
      leaves (b.instantiate1 x).headBeta fun r => do
        k (← mkAppM ``Exists #[← mkLambdaFVars #[x] r])
  | _ =>
    if e.isAppOfArity ``And 2 then
      return (← leaves e.appFn!.appArg! k) ++ (← leaves e.appArg! k)
    else
      return #[← k (mkConst ``True)]

/-- 定理 T の枝の一覧（同じものは一つにする） -/
def leavesOf (T : Name) : MetaM (Array Expr) := do
  let c ← getConstInfo T
  let ty := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => levelZero)
  let ls ← leaves ty pure
  return ls.foldl (fun a l => if a.contains l then a else a.push l) #[]

/-- 定理 T の型から作った命題 -/
elab "hyp% " T:ident : term => do
  let T ← realizeGlobalConstNoOverloadWithInfo T
  let ls ← leavesOf T
  let some l := ls.back? | throwError "no leaf"
  return ls.pop.foldr (fun a b => mkAnd a b) l

/-- 変数の値の候補。`s` は試す種類、`i` は変数の番号 -/
def dataTac (s i : Nat) : TermElabM Syntax := do
  let a := Syntax.mkNumLit (toString (i + 1))
  let c ← match s with
    | 0 => `(1)
    | 1 => `(0)
    | 2 => `(1 / 2)
    | 3 => `($a)
    | 4 => `(1 / $a)
    | 5 => `(2)
    | 6 => if i = 0 then `(1) else `(0)
    | 7 => if i % 2 = 0 then `(1) else `(0)
    | 8 => if i % 2 = 0 then `(0) else `(1)
    | _ => `(-1)
  `(tactic| first
    | infer_instance
    | exact ($c : ℝ)
    | exact ($a : ℕ)
    | exact (1 : ℤ)
    | exact fun _ => ($c : ℝ)
    | exact fun _ _ => ($c : ℝ)
    | exact fun _ _ _ => ($c : ℝ)
    | exact ℝ
    | exact Fin 1
    | exact ($c : ℂ)
    | exact 1
    | exact 0
    | exact default
    | exact Classical.arbitrary _)

/-- 仮定を確かめる手順 -/
def propTac : TermElabM Syntax :=
  `(tactic| first
    | assumption
    | infer_instance
    | rfl
    | positivity
    | (norm_num; done)
    | (simp; done)
    | (intros; positivity)
    | (intros; norm_num; done)
    | fun_prop
    | (intros; simpa using hasDerivAt_const _ _)
    | (intros; fun_prop)
    | (field_simp; done)
    | (field_simp; ring)
    | (constructor <;> norm_num; done)
    | nlinarith [Real.pi_gt_three, Real.pi_lt_four])

/-- 一つのタクティクで閉じる。閉じなければ失敗する -/
def close (g : MVarId) (tac : Syntax) : TacticM Unit := do
  let gs ← Tactic.withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic tac)
  unless gs.isEmpty do throwError "left"

/-- ∃ の列を開き、変数をメタ変数に、仮定をゴールにする -/
partial def openAll (g : MVarId) (ds ps : Array MVarId) : TacticM (Array MVarId × Array MVarId) :=
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return (ds, ps)
  else if t.isAppOfArity ``Exists 2 then
    let α := t.appFn!.appArg!
    let p := t.appArg!
    let isP ← isProp α
    let m ← if isP then mkFreshExprSyntheticOpaqueMVar α else mkFreshExprMVar α
    let mut ds := ds
    let mut ps := ps
    if isP then ps := ps.push m.mvarId!
    else if α.isSort || (← isClass? α).isSome then close m.mvarId! (← dataTac 0 0)
    else ds := ds.push m.mvarId!
    let b ← mkFreshExprSyntheticOpaqueMVar (p.beta #[← instantiateMVars m])
    g.assign (mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) α p m b)
    openAll b.mvarId! ds ps
  else throwError "nonvac: {t}"

/-- 変数 x についての仮定 x = e（e に x が現れない）があれば、x を e に決める -/
def useEqs (ps : Array MVarId) : TacticM Unit := do
  for q in ps do
    let t := (← instantiateMVars (← q.getType)).consumeMData
    if t.isAppOfArity ``Eq 3 then
      for (x, e) in [(t.appFn!.appArg!, t.appArg!), (t.appArg!, t.appFn!.appArg!)] do
        if x.isMVar && !(← x.mvarId!.isAssigned) then
          let e ← instantiateMVars e
          unless (e.findMVar? (· == x.mvarId!)).isSome do x.mvarId!.assign e

/-- `s` 番目の値で全部の仮定を確かめる。`eqs` のときは等式を先に使う -/
def fill (s : Nat) (eqs : Bool) (g : MVarId) : TacticM Unit := do
  let (ds, ps) ← openAll g #[] #[]
  if eqs then useEqs ps
  let mut i := 0
  for d in ds do
    unless ← d.isAssigned do
      close d (← dataTac s i)
      i := i + 1
  for q in ps do close q (← propTac)

/-- 失敗しても止まらずに試す -/
def attempt (x : TacticM Unit) : TacticM Bool := do
  let st ← saveState
  tryCatchRuntimeEx (do Core.withCurrHeartbeats x; return true) fun _ => do
    st.restore
    return false

/-- 値を順に試す。連言は枝ごとに別の値でよい -/
partial def solve (g : MVarId) : TacticM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let mut r := true
    for h in ← g.apply (mkConst ``And.intro) do r := (← solve h) && r
    return r
  for s in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] do
    if ← attempt (fill s true g) then return true
  for s in [0, 1, 7] do
    if ← attempt (fill s false g) then return true
  return false

/-- 簡単な値を入れて仮定を確かめる -/
elab "nonvac" : tactic => do
  let g ← getMainGoal
  if ← solve g then replaceMainGoal [] else throwError "nonvac failed"

/-- 一覧の定理について、`nonvac` で済むものと残るものを書き出す -/
elab "#hyp_survey " Ts:ident* : command => do
  for T in Ts do
    Command.liftTermElabM do
      let n ← realizeGlobalConstNoOverload T
      let ls ← leavesOf n
      let mut bad : Array Format := #[]
      for l in ls do
        let m ← mkFreshExprSyntheticOpaqueMVar l
        let ok ← tryCatchRuntimeEx
          (do let r ← IO.mkRef false
              let _ ← Tactic.run m.mvarId! (do r.set (← solve (← getMainGoal)))
              r.get)
          (fun _ => return false)
        unless ok do bad := bad.push (← ppExpr l)
      if bad.isEmpty then logInfo m!"HS-OK {n} {ls.size}"
      else logInfo m!"HS-NG {n} {ls.size} ;; {Format.joinSep bad.toList " ;; "}"

/-! ### 動作の確認 -/

/-- 確認用：枝ごとに分かれる仮定 -/
theorem sample (l : ℝ) (hl : 0 < l) :
    0 < l ^ 2 ∧ ∀ k : ℕ, k ≠ 0 → 0 < l * k :=
  ⟨by positivity, fun k hk => by have := Nat.pos_of_ne_zero hk; positivity⟩

/-- `hyp%` が作る命題は、手で書いたものと定義の展開で一致する -/
theorem sample_statement :
    (hyp% sample) = ((∃ l : ℝ, ∃ _ : 0 < l, True) ∧
      ∃ l : ℝ, ∃ _ : 0 < l, ∃ k : ℕ, ∃ _ : k ≠ 0, True) := rfl

/-- 等式の仮定から値を決める例 -/
theorem sample_eq (m2 l μ : ℝ) (hl : l ≠ 0) (h : μ = m2 * l ^ 2) : m2 = μ / l ^ 2 := by
  rw [h]; field_simp

theorem sample_eq_nonempty : hyp% sample_eq := by nonvac

theorem sample_nonempty : hyp% sample := by nonvac

/-- 満たせない仮定をもつ定理 -/
theorem sample_empty (x : ℝ) (h : x < x) : x = 0 := absurd h (lt_irrefl x)

/-- 満たせない仮定は、証明できないだけでなく否定が証明できる -/
theorem sample_empty_detected : ¬ hyp% sample_empty := by
  rintro ⟨x, h, -⟩
  exact lt_irrefl x h

#hyp_survey sample sample_empty

end CFT.HypothesisType
