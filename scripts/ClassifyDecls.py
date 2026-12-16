r"""Classify Lean declarations by role (種類), from statement shape and context.

The classification is a lexical guide to the role a declaration plays, not a
measure of mathematical depth and not a semantic audit.  Kinds, in the order
they are decided:

  公理（仮定）  a `variable` hypothesis, or a `structure ... : Prop`
                hypothesis bundle;
  定義          `def` / `structure` / `abbrev` / `instance` / `inductive`;
  別名          an `alias`, restating an existing declaration under another
                name;
  計算          a closed statement (no free variables) whose content is a
                numeric equality or inequality, verified by computation
                tactics (`norm_num`, `decide`, `rfl`, `ring`);
  公式          a statement whose content is an explicit identity or
                formula between explicit terms (including an explicit
                derivative formula), proved by rewriting and computation.
                An identity that asserts independence of a parameter (the
                two sides differ only in that parameter), a vanishing
                conclusion, and a closed-form evaluation of an integral or
                series at claim level are not formulas in this sense;
  定理          a statement presented as a result: a representative named
                in the index module, a main or assembly statement in its
                documentation, or content of claim shape -- existence,
                uniqueness, classification, an iff, parameter independence,
                a closed-form evaluation of an integral or series, a
                vanishing conclusion under transport hypotheses, or the
                general form of an object of the theory;
  補題          an auxiliary step: a generic fact about abstract objects
                (no constant defined in this project occurs in the
                statement), a component identity, a sign or bound for an
                auxiliary quantity, a regularity or differentiation step,
                a reduction to or consistency check against an earlier
                definition, or a numbered sub-step used later in its file.

定理 versus 補題 is decided by a score over checkable features of the
statement and its context (index reference, documentation markers,
conclusion shape, proof length, number of hypotheses, position in the
file, later use in the same file versus use from other files, genericity);
the threshold and every weight are in `classify` below, and each output row
records the score and the features that fired, so any single classification
can be audited.  Role, form and means are recorded in separate columns;
strength and generated-ness are separate again and do not force the kind.

Usage:
    python3 ClassifyDecls.py [--root DIR] [--out DIR]

`--root` is the repository root (the directory containing `CFT/`); by
default it is inferred from this script's location.  Without `--out` only a
summary is printed.  With `--out DIR`, `decl_kinds.tsv` (one row per
declaration) and `hypotheses.tsv` (hypothesis binders) are written there.
The Lean sources are only read, never modified.
"""
import argparse, collections, csv, os, re, sys

decl_re=re.compile(r'^((?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*)(theorem|lemma|def|structure|abbrev|alias|instance|inductive)\s+([^\s(:{\[]+)')

def load(root):
    files=[]
    for dp,dn,fn in os.walk(os.path.join(root,"CFT")):
        dn[:]=[d for d in dn if d!=".lake"]
        files += [os.path.join(dp,f) for f in fn if f.endswith(".lean")]
    files.sort()
    texts={p:open(p,encoding="utf-8",errors="ignore").read() for p in files}
    index_text=texts.get(os.path.join(root,"CFT/Index.lean"),"")
    index_alias_targets=set(re.findall(r'alias\s+\S+\s*:=\s*(\S+)',index_text))
    index_words=set(re.findall(r"[\w\.\']+",index_text))

    def extract_binders(text):
        out=[];i=0
        while i<len(text):
            if text[i] in '({[':
                oc=text[i];cc={'(' :')','{':'}','[':']'}[oc];depth=0;j=i
                while j<len(text):
                    if text[j]==oc:depth+=1
                    elif text[j]==cc:
                        depth-=1
                        if depth==0:break
                    j+=1
                if j<len(text):out.append((oc,text[i+1:j]));i=j+1;continue
            i+=1
        return out
    def binder_names_types(text):
        res=[]
        for oc,inner in extract_binders(text):
            depth=0;split=None
            for k,ch in enumerate(inner):
                if ch in '({[':depth+=1
                elif ch in ')}]':depth-=1
                elif ch==':' and depth==0 and (k+1>=len(inner) or inner[k+1]!='='):split=k;break
            if split is None:continue
            names=inner[:split].split();typ=inner[split+1:].strip()
            if names and all(re.match(r"[_A-Za-z\u0370-\u03ff\u2100-\u214f][^\s(){}[\]:]*$",n) for n in names):
                res.append((names,typ,oc))
        return res

    decls=[]
    for p in files:
        rel=os.path.relpath(p,root);lines=texts[p].splitlines()
        head="\n".join(lines[:30])
        generated=bool(re.search(r'自動生成|生成された|generated by|SymPyで生成|sympyで生成',head,re.I)) or "CoefSplit" in p or "SecondStageCompatibility" in p
        ns=[];starts=[]
        for i,ln in enumerate(lines):
            m=re.match(r'^namespace\s+(\S+)',ln)
            if m:ns.append(m.group(1))
            m=re.match(r'^end\s+(\S+)',ln)
            if m and ns and ns[-1]==m.group(1):ns.pop()
            m=decl_re.match(ln)
            if m:starts.append((i,m.group(2),m.group(3),".".join(ns),m.group(1)))
            vm=re.match(r'^variable\s+(.*)$',ln)
            if vm:
                for names,typ,oc in binder_names_types(vm.group(1)):
                    for nm in names:
                        if nm.startswith('h'):starts.append((i,"variable",nm,".".join(ns),""))
        thm_idx=[j for j,s in enumerate(starts) if s[1] in('theorem','lemma')]
        for j,(i,kw,name,namespace,prefix) in enumerate(starts):
            end=starts[j+1][0] if j+1<len(starts) else len(lines)
            body_lines=lines[i:end];body="\n".join(body_lines)
            sig=body.split(":=")[0];proof=body[len(sig):]
            depth=0;cut=len(sig)
            for k,ch in enumerate(sig):
                if ch in '({[':depth+=1
                elif ch in ')}]':depth-=1
                elif ch==':' and depth==0:cut=k;break
            binders=binder_names_types(sig[:cut])
            hyps=[(nm,typ) for names,typ,oc in binders for nm in names if re.match(r"h[A-Za-z0-9_']*$",nm)]
            # doc comment immediately above (allow attribute lines)
            doc="";k=i-1
            while k>=0 and lines[k].strip().startswith('@['):k-=1
            if k>=0 and lines[k].strip().endswith('-/'):
                buf=[]
                while k>=0:
                    buf.append(lines[k])
                    if '/--' in lines[k]:break
                    k-=1
                doc="\n".join(reversed(buf))
            rank = thm_idx.index(j) if j in thm_idx else -1
            decls.append(dict(name=(namespace+"."+name if namespace else name),short=name.split(".")[-1],
                file=rel,line=i+1,kw=kw,prefix=prefix.strip(),lines=len([l for l in body_lines if l.strip()]),
                has_vars=bool(binders) or bool(re.search(r'∀\s*[^,]*:',sig)),generated=generated,
                sig=sig,proof=proof,body=body,hyps=hyps,doc=doc,binders=binders,
                concl=sig[cut+1:] if cut<len(sig) else "",
                thm_rank=rank, thm_total=len(thm_idx), decl_rank=j, decl_total=len(starts),
                file_lines=len(lines)))
    # reference counts
    word_counts={p:collections.Counter(re.findall(r"[\w']+",texts[p])) for p in files}
    total=collections.Counter()
    for c in word_counts.values():total.update(c)
    short_counts=collections.Counter(d["short"] for d in decls)
    def_names=set(d["short"] for d in decls if d["kw"] in("def","structure","abbrev","inductive","instance"))
    all_shorts=set(d["short"] for d in decls)
    # same-file later references: count short word in bodies of later decls in same file
    by_file=collections.defaultdict(list)
    for d in decls:by_file[d["file"]].append(d)
    for ds in by_file.values():
        suffix=collections.Counter()
        for d in reversed(ds):
            d["refs_same_later"]=suffix[d["short"]]
            suffix.update(re.findall(r"[\w']+",d["body"]))
    for d in decls:
        own_file=word_counts[os.path.join(root,d["file"])][d["short"]]
        d["refs_other_file"]=total[d["short"]]-own_file
        d["refs_total"]=total[d["short"]]-1
        d["refs_index"]= (d["name"] in index_alias_targets) or (d["short"] in index_words and "Index.lean" not in d["file"] and short_counts[d["short"]]==1)
        d["index_alias"]= d["name"] in index_alias_targets
        sig_words=set(re.findall(r"[\w']+",d["sig"])); concl_words=set(re.findall(r"[\w']+",d["concl"]))
        d["def_in_sig"]=sorted((sig_words & def_names)-{d["short"]})
        d["def_in_concl"]=sorted((concl_words & def_names)-{d["short"]})
        d["cft_refs_proof"]=sorted((set(re.findall(r"([\w']{4,})",d["proof"])) & all_shorts)-{d["short"]})
    return decls

arith=re.compile(r'\b(norm_num|decide|rfl|ring|field_simp|linear_combination|simp|linarith|nlinarith|positivity|omega)\b')
def only_arith(proof):
    return bool(arith.search(proof)) and not re.search(r'\b(exact|apply|have|obtain|rcases|cases|induction|intro|constructor|refine|use|calc|funext|rw|rewrite|unfold|show|convert|gcongr|measurability|continuity)\b',proof)
def top_split_eq(concl):
    depth=0
    for k,ch in enumerate(concl):
        if ch in '({[':depth+=1
        elif ch in ')}]':depth-=1
        elif depth==0 and concl[k:k+1]=='=' and concl[k-1:k] not in ('<','>','!','≠',':') and concl[k+1:k+2]!='=':
            return concl[:k],concl[k+1:]
    return None
def independence(d):
    sp=top_split_eq(d['concl'].strip())
    if not sp:return False
    lhs,rhs=sp
    lw=set(re.findall(r"[\w']+",lhs));rw=set(re.findall(r"[\w']+",rhs))
    binders=set(n for names,t,oc in d['binders'] for n in names)
    only_l=(lw-rw)&binders;only_r=(rw-lw)&binders
    head_l=re.findall(r"[\w']+",lhs);head_r=re.findall(r"[\w']+",rhs)
    return bool(only_l and only_r and head_l and head_r and head_l[0]==head_r[0])
def classify(d):
    # returns kind, score, reasons
    if d['kw']=='variable':return '公理（仮定）',0,[]
    if d['kw']=='structure' and re.search(r':\s*Prop\b',d['sig']):return '公理（仮定）',0,[]
    if d['kw'] in('def','structure','abbrev','instance','inductive'):return '定義',0,[]
    if d['kw']=='alias':return '別名',0,[]
    concl=' '.join(d['concl'].split());doc=d['doc'];name=d['short']
    reasons=[]
    # 計算: closed numeric (in)equality verified by norm_num/decide itself.
    # A closed equation proved by ext/fin_cases/simp (a component identity
    # or a set identity) is not a computation in this sense.
    if not d['has_vars'] and re.search(r'\d',concl) and re.search(r'(=|≤|<|≥|>)',concl) \
       and not re.search(r'∃|↔|InjOn|Injective|Surjective|Tendsto|HasDeriv|Differentiable|Continuous|Set\.|Ioo|Icc|∫|∑',concl) \
       and (re.search(r'\bnorm_num\b',d['proof']) or (re.search(r'\bdecide\b',d['proof']) and not d['def_in_concl2'])) \
       and not re.search(r'\b(ext|fin_cases|apply|intro|obtain|rcases|induction)\b',d['proof']) \
       and d['lines']<=12 and ('=' in concl or not d['def_in_concl2']):
        return '計算',0,['closed-numeric']
    indep=independence(d)
    eq=top_split_eq(concl)
    # 公式: an explicit identity/formula whose proof is rewriting and
    # computation (unfold/simp/ring/field_simp/linear_combination/rw/ext),
    # with an explicit right-hand side or a derivative/integral/sum on the
    # left.  Vanishing conclusions (= 0, = 1), existence/iff/disjunction
    # claims, parameter independence and main-statement documentation are
    # not formulas in this sense.
    computation_proof = bool(re.search(
        r'\b(ring|field_simp|linear_combination|simp|norm_num|omega|positivity|rw)\b|\.deriv\b',d['proof'])) \
        and not re.search(r'\b(induction|obtain|rcases|by_contra)\b',d['proof'])
    rhs_explicit = bool(eq) and not (set(re.findall(r"[\w']+",eq[1])) & set(d['def_in_concl2']))
    lhs_operator = bool(eq) and bool(re.search(r'\b(deriv|HasDerivAt)\b|∫|∑',eq[0]))
    binders_all=set(n for names,t,oc in d['binders'] for n in names)
    shift_inv = bool(eq and re.findall(r"[\w']+",eq[0])[:1]==re.findall(r"[\w']+",eq[1])[:1]
        and (set(re.findall(r"[\w']+",eq[1]))-set(re.findall(r"[\w']+",eq[0])))&binders_all)
    formula_shaped = bool(eq and computation_proof and not indep and not shift_inv
       and not re.search(r'∃|↔|∨|∀|∧',concl)
       and eq[1].strip() not in ('0','1','(0 : ℝ)','(1 : ℝ)')
       and not re.search(r'主定理|組立て|主恒等式|符号定理',doc)
       and (rhs_explicit or lhs_operator)
       and not (re.search(r'∫|∑',eq[0]) and d['lines']>=15)
       and not (not d['def_in_concl2'] and not d['def_in_sig2']
                and re.search(r'【[^】]*】',doc)))
    if re.search(r'\bHasDerivAt\b',concl) and not re.search(r'【[^】]*】',doc) \
       and not any('eriv' in x for x in d['def_in_concl2']):
        formula_shaped = True
    if re.fullmatch(r':=\s*(by\s+)?rfl\s*', ' '.join(d['proof'].split())):
        formula_shaped = False
    if re.search(r'【[^】]*】',doc) and re.search(r'∫|方程式',concl+doc):
        formula_shaped = False
    if re.match(r'cf[kr]',name) and eq:
        formula_shaped = True
    # 公式の判定はスコア計算後に行う（主張級の公式は定理側へ回す）
    # score 定理 vs 補題
    s=0.0
    def add(v,r):
        nonlocal s;s+=v;reasons.append(f'{r}{v:+g}')
    if d['index_alias']:add(2,'index-alias')
    elif d['refs_index']:add(1.5,'index-ref')
    if re.search(r'主定理|組立て|最終定理|主結果',doc):add(3,'doc-main')
    elif re.search(r'【[^】]*】',doc):add(1,'doc-marker')
    if re.search(r'【[^】]*[-‐][0-9]',doc):add(-0.5,'doc-substep')
    if re.search(r'帰着|言い換え|旧来.*一致|との一致',doc):add(-1,'doc-reduction')
    if re.search(r'一般形|閉形式|閉形|明示式',doc):add(0.5,'doc-closed-form')
    if re.search(r'同定の核|認定の核|組合せ論的核|本体|主恒等式|符号定理|漸近的自由',doc):add(1.5,'doc-core')
    if re.search(r'等長|保存|保つ',doc):add(2,'doc-preservation')
    if '方程式' in doc:add(1.5,'doc-equation')
    if re.search(r'(^|\s)系\s*[:：]',doc):add(2,'doc-corollary')
    elif '定理' in doc:add(1,'doc-theorem')
    if indep:add(2.5,'independence')
    elif eq and '∧' not in concl and re.findall(r"[\w']+",eq[0])[:1]==re.findall(r"[\w']+",eq[1])[:1] \
            and eq[1].strip() not in ('0','1') and not eq[0].strip().startswith('∫'):
        binders=set(n for names,t,oc in d['binders'] for n in names)
        only_rhs=(set(re.findall(r"[\w']+",eq[1]))-set(re.findall(r"[\w']+",eq[0])))&binders
        add(2.5 if only_rhs else 1.5,'shift-invariance' if only_rhs else 'same-head-identity')
    if '∨' in concl:add(1,'disjunction')
    if '∀' in concl and '∧' in concl:add(1,'forall-conjunction')
    if re.search(r'Complex\.exp',concl) and '≠' in concl:add(1.5,'phase-nonvalue')
    if re.search(r'not_one|not_neg_one|four_pi|two_pi',name):add(1,'name-claim-value')
    if '∃!' in concl:add(2,'exists-unique')
    elif '∃' in concl:add(0.5 if not d['def_in_sig2'] else 1.5,'exists')
    if '↔' in concl:add(1.5,'iff')
    if re.search(r'∫|∑\'',concl) and eq and not re.search(r'∫|∑\'',eq[1]):add(2,'closed-form-integral/tsum')
    elif re.search(r'∫|∑\'',concl):add(1,'integral/tsum')
    if '∑' in concl and eq:add(0.5,'finite-sum-formula')
    if len(d['def_in_concl2'])>=4:add(0.5,'many-defs-concl')
    if re.search(r'(_form|_eq|_formula)$',name):add(0.5,'name-form')
    if re.search(r'zero_of|vanish|_zero$',name):add(0.5,'name-vanishing')
    if re.search(r'unique|inverse|classif|_iff|main|final|assembly|closure',name,re.I):add(1,'name-claim')
    if d['lines']>=20:add(1.5,'lines>=20')
    elif d['lines']>=12:add(1,'lines>=12')
    elif d['lines']>=9:add(0.5,'lines>=9')
    elif d['lines']<=5:add(-0.5,'lines<=5')
    if len(d['hyps'])>=4:add(1,'hyps>=4')
    elif len(d['hyps'])>=2:add(0.5,'hyps>=2')
    frac=d['thm_rank']/max(d['thm_total']-1,1) if d['thm_total']>1 else 1
    if frac>=0.9:add(0.5,'late-in-file')
    if d['refs_other_file']>=2:add(1,'refs-other>=2')
    elif d['refs_other_file']>=1:add(0.5,'refs-other>=1')
    if d['refs_same_later']>=3:add(-0.5,'same-later>=3')
    elif d['refs_same_later']>=2:add(-0.5,'same-later>=2')
    if len(d['cft_refs_proof'])>=4:add(1,'cft-refs>=4')
    if not d['def_in_concl2'] and not d['def_in_sig2']:add(-0.5 if re.search(r'【[^】]*】',doc) else -1.5,'generic')
    if re.search(r'_(pos|nonneg|neg|le|lt|bound|aux|helper|ne_zero)$',name):add(-1,'name-aux-suffix')
    if re.search(r'≤|<|≠ 0|0 <|0 ≤',concl) and not re.search(r'主定理|符号定理|【[^】]*】',doc):
        add(-1,'bound/sign-conclusion')
    if re.search(r'(_[0-9][0-9]|_term|component|_res[A-Z]|_aux)',name) or re.search(r'成分 [0-9]|成分の評価|第[0-9]項|行 [0-9] 列|スライス公式',doc):
        add(-3,'component')
    if eq and eq[1].strip()=='0' and '∑' not in concl and '∀' not in concl:
        add(-1,'vanishing-component')
    if re.search(r'\bHasDerivAt\b',concl) and '∧' not in concl:
        if d['def_in_concl2'] and not re.search(r'∑|∫',concl):add(-3,'hasderiv-named-deriv')
        elif re.search(r'∑|∫',concl):add(1,'hasderiv-explicit-sum')
        else:add(0 if re.search(r'【[^】]*】',doc) else -1,'hasderiv')
    if re.search(r'\b(DifferentiableAt|Differentiable|ContinuousAt|Continuous)\b',concl) and not re.search(r'主定理|組立て',doc):add(-1.5,'regularity-step')
    if 'Aux' in d['file']:add(-1,'aux-file')
    if len(concl)>180:add(0.5,'long-concl')
    if re.search(r'\b(InjOn|Injective|Surjective|Bijective)\b',concl):add(0.5,'injectivity')
    if formula_shaped:
        return '公式',s,reasons+['explicit-formula']
    if only_arith(d['proof']) and eq and d['has_vars'] and '∧' not in concl \
       and eq[1].strip() not in ('0','1'):
        return ('定理' if s>=1.5 else '公式'),s,reasons
    if only_arith(d['proof']) and not d['has_vars'] and d['lines']<=8 \
       and re.search(r'\b(norm_num|decide)\b',d['proof']):
        return ('定理' if s>=1.5 else '計算'),s,reasons
    return ('定理' if s>=1.5 else '補題'),s,reasons

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=None, help="repository root containing CFT/")
    ap.add_argument("--out", default=None, help="directory for decl_kinds.tsv / hypotheses.tsv")
    args = ap.parse_args()
    root = args.root
    if root is None:
        here = os.path.dirname(os.path.abspath(__file__))
        for cand in (here, os.path.dirname(here)):
            if os.path.isdir(os.path.join(cand, "CFT")):
                root = cand
                break
    if root is None or not os.path.isdir(os.path.join(root, "CFT")):
        sys.exit("cannot locate CFT/; pass --root DIR")
    decls = load(root)
    def_names = set(d["short"] for d in decls
                    if d["kw"] in ("def", "structure", "abbrev", "inductive", "instance"))
    for d in decls:
        binders = set(n for names, t, oc in d["binders"] for n in names)
        lam = set(re.findall(r"\bfun\s+([^\s=>,]+)", d["sig"])) | \
            set(re.findall(r"∀\s*([^\s,:]+)", d["sig"]))
        for key, txt in (("def_in_concl2", d["concl"]), ("def_in_sig2", d["sig"])):
            d[key] = sorted((set(re.findall(r"[\w']+", txt)) & def_names)
                            - binders - lam - {d["short"]})
    rows = []
    for d in decls:
        kind, score, reasons = classify(d)
        if re.search(r"∫|∑'|Tendsto|HasSum|tsum|Contracting|Continuous|Measurable|"
                     r"InnerProduct|Normed|Complete|Cauchy|Filter|nhds|fderiv|"
                     r"HasDeriv|HasFDeriv|Differentiable", d["sig"], re.I) or d["lines"] > 40:
            strength = "重"
        elif kind in ("計算", "公式") or d["lines"] <= 6:
            strength = "軽"
        else:
            strength = "中"
        role = {"定理": "主張", "公式": "部品", "計算": "部品", "補題": "部品",
                "定義": "定義", "別名": "別名", "公理（仮定）": "仮定"}[kind]
        concl = d["concl"]
        if "↔" in d["sig"]:
            form = "同値"
        elif "∃" in d["sig"]:
            form = "存在"
        elif "∀" in d["sig"]:
            form = "全称"
        elif re.search(r"≤|<|≥", concl):
            form = "不等式"
        elif "=" in concl:
            form = "等式"
        elif "≠" in concl:
            form = "非等式"
        else:
            form = "その他"
        if kind in ("定義", "別名", "公理（仮定）"):
            means = "―"
        elif only_arith(d["proof"]):
            means = "算術タクティクのみ"
        elif re.search(r"∫|∑'|Tendsto|HasDeriv|Differentiable|Continuous", d["sig"]):
            means = "解析的対象を含む"
        elif d["cft_refs_proof"]:
            means = "既存宣言の引用"
        else:
            means = "その他"
        hyp_summary = "; ".join(f"{h}: {t.strip()}" for h, t in d["hyps"])
        if "∀" in d["sig"]:
            hyp_summary = ("∀仮定; " + hyp_summary).strip("; ")
        rows.append([d["name"], d["file"], d["line"], d["kw"], d["prefix"], kind,
                     strength, d["lines"], str(d["has_vars"]).lower(),
                     max(d["refs_total"], 0), str(d["refs_index"]).lower(),
                     str(d["generated"]).lower(), " ".join(hyp_summary.split()),
                     "", role, form, means, score, " ".join(reasons)])
    if args.out:
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, "decl_kinds.tsv"), "w", newline="",
                  encoding="utf-8") as f:
            w = csv.writer(f, delimiter="\t")
            w.writerow("name file line kw prefix kind strength lines has_vars "
                       "refs_proof refs_index generated hypotheses old_kind role "
                       "form means kind_score kind_reasons".split())
            w.writerows(rows)
        with open(os.path.join(args.out, "hypotheses.tsv"), "w", newline="",
                  encoding="utf-8") as f:
            w = csv.writer(f, delimiter="\t")
            w.writerow(["theorem", "hypothesis", "class", "source", "status"])
            n = 0
            for d in decls:
                for h, t in d["hyps"]:
                    cls = "一般の数学" if re.search(r"≠|≤|<|Continuous|Measurable|∀", t) else "未分類"
                    w.writerow([d["name"], " ".join(f"{h}: {t}".split()), cls,
                                f"{d['file']}:{d['line']}", "未導出（要判定）"])
                    n += 1
            print("hypotheses rows", n)
    kind_counts = collections.Counter(r[5] for r in rows)
    print("decls", len(rows))
    print("kinds", dict(kind_counts))
    print("strength", dict(collections.Counter(r[6] for r in rows)))
    folders = sorted(set(r[1].split("/")[1] for r in rows if "/" in r[1]))
    folder_counts = collections.Counter(
        (r[1].split("/")[1] if "/" in r[1] else r[1], r[5]) for r in rows)
    for fo in folders:
        print(fo, {k: folder_counts[(fo, k)] for k in kind_counts
                   if folder_counts[(fo, k)]})
    print("generated files", len(set(r[1] for r in rows if r[11] == "true")))


if __name__ == "__main__":
    main()
