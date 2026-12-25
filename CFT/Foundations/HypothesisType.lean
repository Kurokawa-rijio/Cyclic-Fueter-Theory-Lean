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

/-! ### 角度についての事実 -/

theorem one_lt_pi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
theorem one_lt_pi_half : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
theorem half_lt_pi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
theorem half_lt_pi_half : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
theorem sin_one_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos one_lt_pi
theorem sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) half_lt_pi
theorem cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], one_lt_pi_half⟩
theorem cos_half_pos : 0 < Real.cos (1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], half_lt_pi_half⟩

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

/-- `leaves` と同じだが、通し番号 `k`（1 から）の仮定を外す。`i` はいままでに通った仮定の数 -/
partial def leavesDrop (drop : Nat) (e : Expr) (i : Nat) (k : Expr → MetaM Expr) : MetaM (Array Expr) := do
  match e with
  | .mdata _ e => leavesDrop drop e i k
  | .letE _ _ v b _ => leavesDrop drop (b.instantiate1 v) i k
  | .forallE n t b bi =>
    let isP ← isProp t
    if isP && i + 1 == drop then
      if b.hasLooseBVars then throwError "the dropped hypothesis is used later"
      leavesDrop drop b (i + 1) k
    else
      withLocalDecl n bi t fun x =>
        leavesDrop drop (b.instantiate1 x).headBeta (if isP then i + 1 else i) fun r => do
          k (← mkAppM ``Exists #[← mkLambdaFVars #[x] r])
  | _ =>
    if e.isAppOfArity ``And 2 then
      return (← leavesDrop drop e.appFn!.appArg! i k) ++ (← leavesDrop drop e.appArg! i k)
    else
      return #[← k (mkConst ``True)]

/-- 「存在しない」ことを述べる定理のための命題：T の `k` 番目の仮定（1 から数える）だけを外し、
    残りの仮定をみたす例があること -/
elab "hypExcept% " T:ident k:num : term => do
  let T ← realizeGlobalConstNoOverloadWithInfo T
  let c ← getConstInfo T
  let ty := c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => levelZero)
  let ls ← leavesDrop k.getNat ty 0 pure
  let ls := ls.foldl (fun a l => if a.contains l then a else a.push l) #[]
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
    | exact Set.univ
    | exact ($c : ℝ)
    | exact ($a : ℕ)
    | exact (1 : ℤ)
    | exact fun _ => ($c : ℝ)
    | exact fun _ _ => ($c : ℝ)
    | exact fun _ _ _ => ($c : ℝ)
    | exact ℝ
    | exact Fin 1
    | exact ($c : ℂ)
    | exact $c
    | exact fun _ => $c
    | exact EuclideanSpace.single ⟨0, by norm_num⟩ 1
    | exact 1
    | exact 0
    | exact default
    | exact Classical.arbitrary _)

/-- 仮定を確かめる手順。前から順に、互いに独立に試す -/
def propTacs (hd : Option Name) : TermElabM (List Syntax) := do
  let base : List Syntax := [
    ← `(tactic| assumption),
    ← `(tactic| infer_instance),
    ← `(tactic| rfl),
    ← `(tactic| positivity),
    ← `(tactic| exact sin_one_pos.ne'),
    ← `(tactic| exact cos_one_pos.ne'),
    ← `(tactic| exact sin_half_pos.ne'),
    ← `(tactic| exact cos_half_pos.ne'),
    ← `(tactic| exact one_lt_pi),
    ← `(tactic| exact one_lt_pi_half),
    ← `(tactic| exact half_lt_pi_half),
    ← `(tactic| exact half_lt_pi),
    ← `(tactic| exact Set.mem_univ _),
    ← `(tactic| exact isOpen_univ),
    ← `(tactic| exact contDiffOn_const),
    ← `(tactic| exact contDiff_const),
    ← `(tactic| (intros; exact hasDerivAt_const _ _)),
    ← `(tactic| (intros; exact differentiableAt_const _)),
    ← `(tactic| exact Real.sq_sqrt (by positivity)),
    ← `(tactic| norm_num),
    ← `(tactic| simp),
    ← `(tactic| (intros; positivity)),
    ← `(tactic| (intros; norm_num)),
    ← `(tactic| (norm_num [one_lt_pi, one_lt_pi_half, half_lt_pi, half_lt_pi_half, sin_one_pos,
        sin_one_pos.ne', cos_one_pos, cos_one_pos.ne', sin_half_pos, sin_half_pos.ne',
        cos_half_pos, cos_half_pos.ne', Real.pi_pos, Real.pi_ne_zero])),
    ← `(tactic| (intros; norm_num [one_lt_pi, one_lt_pi_half, sin_one_pos.ne', cos_one_pos.ne',
        Real.pi_ne_zero])),
    ← `(tactic| fun_prop),
    ← `(tactic| (intros; fun_prop)),
    ← `(tactic| (intros; simpa using hasDerivAt_const _ _)),
    ← `(tactic| field_simp [Real.pi_ne_zero]),
    ← `(tactic| (field_simp [Real.pi_ne_zero]; ring)),
    ← `(tactic| (show _ ∧ _; constructor <;> norm_num [one_lt_pi, half_lt_pi, half_lt_pi_half])),
    ← `(tactic| (show _ ∧ _ ∧ _; refine ⟨?_, ?_, ?_⟩ <;> norm_num [one_lt_pi, half_lt_pi])),
    ← `(tactic| (refine ⟨?_, ?_⟩ <;> intros <;> norm_num)),
    ← `(tactic| (intros; ext <;> simp)),
    ← `(tactic| simp [Matrix.trace, Matrix.det_fin_two]),
    ← `(tactic| (constructor <;> intros <;> first | fun_prop | norm_num | simp)),
    ← `(tactic| nlinarith [Real.pi_gt_three, Real.pi_lt_four, Real.pi_lt_d2])]
  match hd with
  | none => return base
  | some n =>
    let i := mkIdent n
    let more : List Syntax := [
      ← `(tactic| simp [$i:ident]),
      ← `(tactic| (intros; simp [$i:ident])),
      ← `(tactic| norm_num [$i:ident, one_lt_pi, half_lt_pi, half_lt_pi_half]),
      ← `(tactic| (unfold $i:ident; fun_prop)),
      ← `(tactic| (unfold $i:ident; refine ⟨?_, ?_⟩ <;> intros <;> first | fun_prop | norm_num)),
      ← `(tactic| (unfold $i:ident; refine ⟨?_, ?_, ?_⟩ <;> intros <;> first | fun_prop | norm_num)),
      ← `(tactic| (unfold $i:ident; intros; norm_num))]
    return base ++ more

/-- 一つのタクティクで閉じる。閉じなければ失敗する -/
def close (g : MVarId) (tac : Syntax) : TacticM Unit := do
  let gs ← Term.withoutErrToSorry <| Tactic.run g (Tactic.withoutRecover (evalTactic tac))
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
    else if α.isSort then close m.mvarId! (← dataTac 0 0)
    else if (← isClass? α).isSome then
      let st ← saveState
      try close m.mvarId! (← dataTac 0 0)
      catch _ =>
        st.restore
        ds := ds.push m.mvarId!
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
        if x.isMVar then
          unless ← x.mvarId!.isAssigned do
            let e ← instantiateMVars e
            unless (e.findMVar? (· == x.mvarId!)).isSome do x.mvarId!.assign e

/-- 下限・結合定数の関係・微分の仮定から値を決める -/
def useMore (ps : Array MVarId) : TacticM Unit := do
  for q in ps do
    let t := (← instantiateMVars (← q.getType)).consumeMData
    -- 自然数の下限 e ≤ ?n
    if t.isAppOfArity ``LE.le 4 then
      let x := t.appArg!
      if x.isMVar then
        if ← isDefEq (← inferType x) (mkConst ``Nat) then
          unless ← x.mvarId!.isAssigned do x.mvarId!.assign t.appFn!.appArg!
    -- ?x² = e で e に未定の変数がないときは x = √e
    if t.isAppOfArity ``Eq 3 then
      let l := t.appFn!.appArg!
      if l.isAppOfArity ``HPow.hPow 6 then
        let x := l.appFn!.appArg!
        if x.isMVar && !t.appArg!.hasExprMVar && l.appArg!.nat? == some 2 then
        if ← isDefEq (← inferType x) (mkConst ``Real) then
          unless ← x.mvarId!.isAssigned do
            x.mvarId!.assign (← mkAppM ``Real.sqrt #[t.appArg!])
    -- l² = 4πG/g² は G について解く
    if t.isAppOfArity ``Eq 3 then
      let l2 := t.appFn!.appArg!
      let r := t.appArg!
      if r.isAppOfArity ``HDiv.hDiv 6 then
        let num := r.appFn!.appArg!
        let g2 := r.appArg!
        if num.isAppOfArity ``HMul.hMul 6 then
          let G := num.appArg!
          let k := num.appFn!.appArg!
          if G.isMVar && !k.hasExprMVar then
            unless ← G.mvarId!.isAssigned do
              G.mvarId!.assign (← mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[l2, g2], k])
    -- 導関数が変数のときは 0 とする
    let hd ← withReducible <| forallTelescope t fun _ b => do
      if b.isAppOf ``HasDerivAt && b.getAppNumArgs ≥ 2 then
        let h := b.appFn!.appArg!.getAppFn
        if h.isMVar then return some h.mvarId! else return none
      else return none
    if let some h := hd then
      unless ← h.isAssigned do close h (← dataTac 1 0)

/-- 計算の上限を、この手順だけの分として数え直す -/
def limited {α : Type} (x : TacticM α) : TacticM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context
    (fun c => { c with initHeartbeats := now, maxHeartbeats := 20000 * 1000 }) x

/-- 一つの仮定を証明する -/
def prove (q : MVarId) : TacticM Unit := do
  let t := (← instantiateMVars (← q.getType)).consumeMData
  let hd ← forallTelescope t fun _ b => do
    let f := b.getAppFn
    let some n := f.constName? | return none
    if n == ``Eq || n == ``Ne || n == ``Membership.mem then
      let isCft : Expr → Bool := fun a =>
        match a.getAppFn.constName? with
        | some m => m.getRoot == `CFT
        | none => false
      match b.getAppArgs.find? isCft with
      | some a => return a.getAppFn.constName?
      | none => return none
    if n.getRoot == `CFT then return some n else return none
  for tac in ← propTacs hd do
    let st ← saveState
    if ← tryCatchRuntimeEx (do limited (close q tac); return true)
        (fun _ => do st.restore; return false) then return
  throwError "stuck at {t}"

/-- `s` 番目の値で全部の仮定を確かめる。`eqs` のときは等式を先に使う -/
def fill (s : Nat) (eqs more : Bool) (g : MVarId) : TacticM Unit := do
  let (ds, ps) ← openAll g #[] #[]
  if more then useMore ps
  if eqs then useEqs ps
  let mut i := 0
  for d in ds do
    unless ← d.isAssigned do
      let α ← instantiateMVars (← d.getType)
      if α.isAppOf ``Matrix && s < 3 then
        close d (← if s = 1 then `(tactic| exact 0) else if s = 2 then `(tactic| exact 2)
          else `(tactic| exact 1))
      else close d (← dataTac s i)
      i := i + 1
  for q in ps do prove q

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
    if ← attempt (fill s true false g) then return true
  for s in [0, 1, 7] do
    if ← attempt (fill s false false g) then return true
  for s in [0, 2, 5, 3, 1, 9, 6, 7, 8, 4] do
    if ← attempt (fill s true true g) then return true
  return false

/-- `solve` の短い版：下限・結合定数の関係・微分の仮定・等式を先に使い、七通りだけ試す -/
partial def solve2 (g : MVarId) : TacticM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let mut r := true
    for h in ← g.apply (mkConst ``And.intro) do r := (← solve2 h) && r
    return r
  for s in [0, 1, 2, 7, 8, 5, 3] do
    if ← attempt (fill s true true g) then return true
  return false

/-- `nonvac` の短い版 -/
elab "nonvac2" : tactic => do
  let g ← getMainGoal
  if ← solve2 g then replaceMainGoal [] else throwError "nonvac2 failed"

/-- 簡単な値を入れて仮定を確かめる -/
elab "nonvac" : tactic => do
  let g ← getMainGoal
  if ← solve g then replaceMainGoal [] else throwError "nonvac failed"

/-- 連言を枝に分け、`nonvac2` で済む枝を閉じて、残りの枝を順にゴールとして残す -/
partial def splitRest (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let mut r := []
    for h in ← g.apply (mkConst ``And.intro) do r := r ++ (← splitRest h)
    return r
  if ← solve2 g then return [] else return [g]

/-- 枝に分け、簡単な枝を閉じる -/
elab "nonvac_split" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← splitRest g)

/-- 一つの仮定を、決まった手順のどれかで証明する -/
elab "nvp" : tactic => do
  let g ← getMainGoal
  prove g
  replaceMainGoal []

/-- 定数関数の微分の仮定（定義を開いてから確かめる） -/
syntax "nvc" ("[" ident,* "]")? : tactic
macro_rules
  | `(tactic| nvc) => `(tactic| nvc [mul_zero])
  | `(tactic| nvc [$ds,*]) => `(tactic| (intros; first
      | exact hasDerivAt_const _ _
      | exact (hasDerivAt_const _ _).hasDerivWithinAt
      | (simp [$[$ds:ident],*]; done)
      | (norm_num [$[$ds:ident],*]; done)
      | (simp [$[$ds:ident],*]; exact hasDerivAt_const _ _)
      | (simp [$[$ds:ident],*]; exact (hasDerivAt_const _ _).hasDerivWithinAt)))

/-- 一覧の定理について、`nonvac` で済むものと残るものを書き出す -/
elab "#hyp_survey " Ts:ident* : command => do
  for T in Ts do
    Command.liftTermElabM do
      let n ← realizeGlobalConstNoOverload T
      let ls ← leavesOf n
      let mut bad : Array Format := #[]
      let why ← IO.mkRef ([] : List MessageData)
      for l in ls do
        let m ← mkFreshExprSyntheticOpaqueMVar l
        let ok ← tryCatchRuntimeEx
          (do let r ← IO.mkRef false
              let _ ← Tactic.run m.mvarId! (do r.set (← solve2 (← getMainGoal)))
              unless ← r.get do
                try let _ ← Tactic.run m.mvarId! (do fill 0 true true (← getMainGoal))
                catch e => why.modify (e.toMessageData :: ·)
              r.get)
          (fun e => do why.modify (m!"OUT {e.toMessageData}" :: ·); return false)
        unless ok do bad := bad.push (← ppExpr l)
      if bad.isEmpty then logInfo m!"HS-OK {n} {ls.size}"
      else logInfo m!"HS-NG {n} {ls.size} ;; {Format.joinSep bad.toList " ;; "} @@ {← why.get}"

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

/-- 結合定数の関係と微分の仮定の例 -/
theorem sample_more (l g G χ : ℝ) (f f1 : ℝ → ℝ) (_ : g ≠ 0) (_ : l ^ 2 = 4 * Real.pi * G / g ^ 2)
    (_ : 0 < χ) (_ : χ < Real.pi) (_ : ∀ x, HasDerivAt f (f1 x) x) (_ : f 0 ≠ 0) :
    0 ≤ l ^ 2 := sq_nonneg l

theorem sample_more_nonempty : hyp% sample_more := by nonvac

/-- 平方・行列・角度の例 -/
theorem sample_three (a s u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : a ^ 2 = 2)
    (_ : M.det = 1) (_ : Real.sin u ≠ 0) (_ : u < Real.pi) (_ : 0 < s) : 0 < a ^ 2 := by
  simp [*]

theorem sample_three_nonempty : hyp% sample_three := by nonvac

theorem sample_nonempty : hyp% sample := by nonvac

/-- 満たせない仮定をもつ定理 -/
theorem sample_empty (x : ℝ) (h : x < x) : x = 0 := absurd h (lt_irrefl x)

/-- 満たせない仮定は、証明できないだけでなく否定が証明できる -/
theorem sample_empty_detected : ¬ hyp% sample_empty := by
  rintro ⟨x, h, -⟩
  exact lt_irrefl x h

/-- 仮定を一つ外せば例がある -/
theorem sample_empty_except : hypExcept% sample_empty 1 := ⟨0, trivial⟩

#hyp_survey sample sample_three sample_empty

end CFT.HypothesisType
