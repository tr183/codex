import Lex.BareTransfers
import Lex.BareTwoSides
import Lex.MarketFailures
import Lex.General.CostlyCover
import Lean

namespace Lex.BareTransfers

open Finset Contract

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem Payback.sharesGain (h : Payback C G 1 l l') (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  have hcover : ∀ s, 1 * lossOf C G l l' s ≤ gainOf C G l l' s := fun s => by
    have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    linarith [hge s]
  obtain ⟨l'', hl'', hw⟩ := h
  refine ⟨l'', hl'', _, fun s => ?_, hw, fun s b hb => ?_⟩
  · unfold paybackScheme
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    show lossOf C G l l' s - 1 * lossOf C G l l' s / gainOf C G l l' s * gainOf C G l l' s = 0
    rcases (gainOf_nonneg (C := C) (G := G) (l := l) (l' := l') s).eq_or_lt with h0 | hpos
    · have := hcover s
      rw [← h0] at this ⊢
      linarith [lossOf_nonneg (C := C) (G := G) (l := l) (l' := l') s]
    · rw [div_mul_cancel₀ _ hpos.ne']; ring
  · rw [hw s b, ite_eq_left hb, add_paybackScheme]
    have h1 := div_le_one_of_le₀ (hcover s) (gainOf_nonneg s)
    have := mul_nonneg (sub_nonneg.2 h1) (le_max_right (C.welfare l' s b - C.welfare l s b) 0)
    linarith

theorem Payback.paretoBetter_one (h : Payback C G 1 l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
  (h.sharesGain hge).paretoBetter hout hgt

theorem Payback.not_justified_one (h : Payback C G 1 l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l :=
  (h.sharesGain hge).not_justified hout hgt

theorem not_justified_of_repaid_shared (h : Repaid C G 1 l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l :=
  not_justified_of_repaid_one h hout hge hgt

theorem paretoBetter_of_madeWhole (h : MadeWhole C l l') : ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l := madeWhole_iff.1 h

theorem not_justified_of_prospects (h : ProspectsWhole C l) : ¬ C.Justified l := not_justified_of_prospectsWhole h

end Lex.BareTransfers

namespace Lex.BareTool

open Lean Meta Elab

def general : List Name := [``Contract.CostlyTransfers, ``Contract.BoundedTransfers, ``Contract.WastefulTransfers,
  ``Contract.Transfers, ``Contract.Redistributable, ``Contract.BoundedRedistributable, ``Contract.TU, ``Contract.Shareable,
  ``Contract.SharesGains]

def paired : List Name := [``Contract.SharesGain, ``Contract.SharesSure]

def leaves : List (Name × Name) := [
  (``Contract.not_justified_of_costly, ``BareTransfers.not_justified_of_repaid),
  (``Contract.CostlyTransfers.compensated, ``BareTransfers.Payback.compensated),
  (``Contract.BoundedTransfers.sharesGain, ``BareTransfers.Payback.sharesGain),
  (``Contract.BoundedRedistributable.sharesGain, ``BareTransfers.Payback.sharesGain),
  (``Contract.Redistributable.sharesGain, ``BareTransfers.Payback.sharesGain),
  (``Contract.Transfers.sharesGain, ``BareTransfers.Payback.sharesGain),
  (``Contract.not_justified_of_redistribution, ``BareTransfers.not_justified_of_repaid_one),
  (``MarketFailures.not_justified_of_total_lt, ``BareTransfers.not_justified_of_repaid_one),
  (``General.CostlyCover.not_justified_of_sure, ``BareTransfers.PaidSure.not_justified),
  (``General.CostlyCover.not_justified_of_risk, ``BareTransfers.PaidSure.not_justified_of_risk)]

def leavesPaired : List (Name × Name) := [
  (``Contract.SharesGain.paretoBetter, ``BareTransfers.paretoBetter_of_madeWhole),
  (``Contract.SharesGain.not_justified, ``BareTransfers.not_justified_of_madeWhole),
  (``Contract.SharesSure.not_justified, ``BareTransfers.not_justified_of_prospects)]

def sharers : List Name := [``Contract.BoundedTransfers.sharesGain, ``Contract.BoundedRedistributable.sharesGain,
  ``Contract.Redistributable.sharesGain, ``Contract.Transfers.sharesGain]

def leavesOne : List (Name × Name) := [(``Contract.SharesGain.not_justified, ``BareTransfers.not_justified_of_repaid_shared)]

structure St where
  news : Array (Expr × Expr) := #[]
  raws : Array Expr := #[]

abbrev M := StateRefT St MetaM

def headOf (ty : Expr) : MetaM Name := do
  let ty ← instantiateMVars ty
  match ty.getAppFn.constName? with
  | some n => return n
  | none => return (← whnfR ty).getAppFn.constName?.getD .anonymous

def fresh (ctx : LocalContext) (ins : LocalInstances) (ty : Expr) : M Expr := do
  let ty ← instantiateMVars ty.headBeta
  for (t, v) in (← get).news do
    if ← withReducible (isDefEq t ty) then return v
  for f in (collectFVars {} ty).fvarIds do
    unless ctx.contains f do throwError "the one law depends on a value found inside the proof: {ty}"
  let v ← mkFreshExprMVarAt ctx ins ty .syntheticOpaque
  modify fun s => { s with news := s.news.push (ty, v) }
  return v

partial def mine (ctx : LocalContext) (ins : LocalInstances) (t : FVarId → Bool) (e : Expr) : M Expr := do
  unless e.hasAnyFVar t do return e
  match e with
  | .mdata _ b => mine ctx ins t b
  | .letE n ty v b _ =>
    if v.hasAnyFVar t then mine ctx ins t (b.instantiate1 v)
    else withLetDecl n ty v fun x => do mkLetFVars #[x] (← mine ctx ins t (b.instantiate1 x))
  | .lam n ty b bi => withLocalDecl n bi ty fun x => do mkLambdaFVars #[x] (← mine ctx ins t (b.instantiate1 x))
  | .proj sn i b =>
    let b' ← withTransparency .all (whnf b)
    match b'.getAppFn.constName? with
    | some c =>
      if let some (.ctorInfo ci) := (← getEnv).find? c then return ← mine ctx ins t (b'.getAppArgs[ci.numParams + i]!)
      return .proj sn i (← mine ctx ins t b)
    | none => throwError "projection"
  | .fvar _ => throwError "the premise is used as a whole"
  | .app .. =>
    let e' := e.headBeta
    unless e' == e do return ← mine ctx ins t e'
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .fvar f =>
      if t f then
        if (← headOf (← inferType fn)) == ``Contract.Shareable then
          if args.size == 6 then
            let sh ← instantiateMVars (← inferType fn)
            let some cc := sh.getAppArgs[1]? | throwError "shareable"
            let h ← fresh ctx ins (← mkAppM ``BareTransfers.MadeWhole #[cc, args[0]!, args[2]!])
            return ← mkAppM ``BareTransfers.paretoBetter_of_madeWhole #[h]
        modify fun s => { s with raws := s.raws.push e }
        fresh ctx ins (← inferType e)
      else return mkAppN fn (← args.mapM (mine ctx ins t))
    | .const c us =>
      let tainted ← args.filterM fun a => return a.hasAnyFVar t
      let mut open_ := false
      let mut byPair := false
      let mut byOne := false
      let mut extra : Array (Name × Expr) := #[]
      for a in tainted do
        let h ← headOf (← inferType a)
        if general.contains h then open_ := true
        else if paired.contains h && sharers.contains (a.getAppFn.constName?.getD .anonymous) then
          open_ := true; byOne := true
          let ns ← forallTelescope (← getConstInfo (a.getAppFn.constName?.getD .anonymous)).type fun xs _ =>
            xs.mapM fun x => return (← x.fvarId!.getUserName)
          extra := extra ++ ns.zip a.getAppArgs
        else if paired.contains h && a.isFVar then open_ := true; byPair := true

      unless open_ do
        for a in tainted do
          if ← forallTelescope (← inferType a) fun _ r => return general.contains (← headOf r) then open_ := true
      if open_ then
        let rep := (leaves ++ (if byPair then leavesPaired else []) ++ if byOne then leavesOne else []).find? (·.1 == c)
        if let some (_, r) := rep then
          let info ← getConstInfo c
          if args.size < (← forallTelescope info.type fun xs _ => return xs.size) then throwError "leaf not saturated: {e}"
          let nms ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName)
          let rinfo ← getConstInfo r
          let mut rty := rinfo.type
          let mut rargs : Array Expr := #[]

          let us' ← rinfo.levelParams.mapM fun _ => mkFreshLevelMVar
          rty := rty.instantiateLevelParams rinfo.levelParams us'
          let (mvs, _, concl) ← forallMetaTelescope rty
          let k := nms.size
          let old := mkAppN fn (args.extract 0 k)
          unless ← isDefEq concl (← inferType old) do throwError "leaf: conclusions differ\n{concl}\n{← inferType old}"
          for m in mvs do
            let m' ← instantiateMVars m
            if m'.isMVar then
              let mty ← instantiateMVars (← inferType m)
              let nm := (← m'.mvarId!.getDecl).userName
              if [``BareTransfers.Payback, ``BareTransfers.Repaid, ``BareTransfers.MadeWhole, ``BareTransfers.ProspectsWhole,
                ``BareTransfers.PaidSure].contains (← headOf mty) then

                if mty.hasExprMVar then
                  for m2 in mvs do
                    let m2' ← instantiateMVars m2
                    if m2'.isMVar then
                      let nm2 := (← m2'.mvarId!.getDecl).userName
                      if let some i := nms.findIdx? (· == nm2) then
                        if ← isDefEq (← inferType m2') (← inferType args[i]!) then
                          unless args[i]!.hasAnyFVar t do m2'.mvarId!.assign args[i]!
                m'.mvarId!.assign (← fresh ctx ins (← instantiateMVars mty))
              else if let some i := nms.findIdx? (· == nm) then
                unless ← isDefEq (← inferType m') (← inferType args[i]!) do throwError "leaf: argument {nm}"
                m'.mvarId!.assign (← mine ctx ins t args[i]!)
              else if let some (_, x) := extra.find? (·.1 == nm) then
                unless ← isDefEq (← inferType m') (← inferType x) do throwError "leaf: argument {nm} of the sharing"
                m'.mvarId!.assign (← mine ctx ins t x)
              else throwError "leaf: no argument named {nm}"
            rargs := rargs.push m
          let new ← instantiateMVars (mkAppN (.const r us') rargs)
          return mkAppN new (← (args.extract k args.size).mapM (mine ctx ins t))
        let info ← getConstInfo c
        if let some v := info.value? (allowOpaque := true) then
          if ← isProjectionFn c then
            let some pi ← getProjectionFnInfo? c | throwError "projection"
            let b ← withTransparency .all (whnf args[pi.numParams]!)
            let some (.ctorInfo ci) := (← getEnv).find? (b.getAppFn.constName?.getD .anonymous) | throwError "projection {c}"
            return ← mine ctx ins t (mkAppN (b.getAppArgs[ci.numParams + pi.i]!) (args.extract (pi.numParams + 1) args.size))
          return ← mine ctx ins t ((v.instantiateLevelParams info.levelParams us).beta args)
        throwError "the premise reaches {c}, which has no proof to open"
      return mkAppN fn (← args.mapM (mine ctx ins t))
    | _ => return mkAppN (← mine ctx ins t fn) (← args.mapM (mine ctx ins t))
  | _ => return e

def restate (old : Name) : MetaM (Expr × Expr × Array Expr) := do
  let info ← getConstInfo old
  let some v := info.value? (allowOpaque := true) | throwError "no proof"
  let us := info.levelParams.map Level.param
  let _ := us
  forallTelescope info.type fun xs concl => do
    let mut prem : Array FVarId := #[]
    for x in xs do
      let h ← headOf (← inferType x)
      if general.contains h || paired.contains h then prem := prem.push x.fvarId!
    if prem.isEmpty then throwError "no transfer premise"
    let ctx ← getLCtx
    let ins ← getLocalInstances
    let (body, st) ← (mine ctx ins (prem.contains ·) (v.beta xs)).run {}
    let body ← instantiateMVars body

    let rec go (i : Nat) (acc : Array Expr) : MetaM (Expr × Expr × Array Expr) := do
      if h : i < st.news.size then
        let (ty, _) := st.news[i]
        withLocalDeclD (Name.mkSimple (if i == 0 then "hP" else s!"hP{i + 1}")) ty fun x => go (i + 1) (acc.push x)
      else
        let body' := body.replace fun e => if e.isMVar then (st.news.findIdx? (·.2 == e)).map (acc[·]!) else none
        if body'.hasExprMVar then throwError "open metavariables"

        let mut used := collectFVars (collectFVars {} body') concl
        for x in acc do used := collectFVars used (← inferType x)
        for x in xs.reverse do
          if used.fvarSet.contains x.fvarId! then used := collectFVars used (← inferType x)
        let mut keep : Array Expr := #[]
        let mut pend := acc
        for x in xs do
          if used.fvarSet.contains x.fvarId! && !prem.contains x.fvarId! then

            keep := keep.push x
          if prem.contains x.fvarId! || (keep.size > 0 && !pend.isEmpty) then
            let past := prem.any fun p => (xs.findIdx? (·.fvarId! == p)).getD 0 ≤ (xs.findIdx? (· == x)).getD 0
            if past then
              let mut rest : Array Expr := #[]
              for a in pend do
                let fs := (collectFVars {} (← inferType a)).fvarIds
                if fs.all fun f => keep.any (·.fvarId! == f) then keep := keep.push a else rest := rest.push a
              pend := rest
        keep := keep ++ pend
        let ty ← mkForallFVars keep concl
        let pf ← mkLambdaFVars keep body'
        return (ty, pf, st.raws)
    go 0 #[]

structure Count where
  hout : Option Expr := none
  hge : Option Expr := none
  hgt : Option Expr := none

def costly : List Name := [``Contract.not_justified_of_costly, ``Contract.costly_pareto, ``Contract.costly_superior]

def payload (c : Count) : MetaM (Option Expr) := do
  let (some h1, some h2, some h3) := (c.hout, c.hge, c.hgt) | return none
  let some (cE, gE) ← forallTelescope (← inferType h2) fun _ b => do
      let b ← whnfR b
      let a := (b.getAppArgs[2]?.getD b).getAppArgs
      return if a.size < 4 then none else some (a[1]!, a[2]!)
    | throwError "the count is not a comparison of totals: {← inferType h2}"
  let hGt ← mkAppM ``BareTwoSides.EqualStanding #[cE, gE]
  withLocalDeclD `hG hGt fun hG => do
    let pf ← mkAppM ``BareTwoSides.stands #[hG, h1, h2, h3]
    return some (← mkLambdaFVars #[hG] pf)

partial def descend (t : FVarId → Bool) (e : Expr) (c : Count) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then throwError "too deep"
  unless e.hasAnyFVar t do throwError "the premise is not used here: {e.getAppFn} {e.getAppNumArgs}"
  match e with
  | .mdata _ b => descend t b c fuel
  | .letE _ _ v b _ => descend t (b.instantiate1 v) c fuel
  | .proj _ _ b => descend t b c fuel
  | .lam n ty b bi => withLocalDecl n bi ty fun x => do
      let r ← descend t (b.instantiate1 x) c fuel
      if r.containsFVar x.fvarId! then throwError "the count uses a value found inside the proof: {n} : {ty}"
      return r
  | .app .. =>
    let e' := e.headBeta
    unless e' == e do return ← descend t e' c fuel
    let fn := e.getAppFn
    let args := e.getAppArgs
    let tryArgs (c : Count) : MetaM Expr := do
      let mut msg : MessageData := "no use of the premise"
      for a in (if fn.isConst then args else #[fn] ++ args) do
        if a.hasAnyFVar t then
          try return ← descend t a c (fuel - 1) catch ex => msg := m!"{ex.toMessageData}\n<- {fn}"
      throwError msg
    match fn with
    | .const k us =>
      let info ← getConstInfo k
      let mut c := c
      if leaves.any (·.1 == k) || leavesPaired.any (·.1 == k) then
        let nms ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName)
        for (n, a) in nms.zip args do
          unless a.hasAnyFVar t do
            if n == `hout then c := { c with hout := c.hout <|> some a }
            if n == `hge then c := { c with hge := c.hge <|> some a }
            if n == `hgt then c := { c with hgt := c.hgt <|> some a }
        if let some r ← payload c then return r
      if costly.contains k then
        let nms ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName)
        let val (n : Name) : Option Expr := (nms.findIdx? (· == n)).bind (args[·]?)
        if let (some h1, some h2, some h3) := (val `hout, val `hcover, val `hgt) then
          if h1.hasAnyFVar t || h2.hasAnyFVar t || h3.hasAnyFVar t then throwError "the count uses the premise"
          let some i := nms.findIdx? (· == `lam) | throwError "no cost"
          let hGt ← mkAppM ``BareTwoSides.EqualStanding #[args[(nms.findIdx? (· == `C)).getD 0]!, args[(nms.findIdx? (· == `G)).getD 0]!]
          let one ← mkAppM ``LE.le #[← mkNumeral (mkConst ``Real) 1, args[i]!]
          return ← withLocalDeclD `hG hGt fun hG => withLocalDeclD `hlam1 one fun hl => do
            mkLambdaFVars #[hG, hl] (← mkAppM ``BareTwoSides.stands_of_cover #[hG, hl, h1, h2, h3])

      let cases? : Option (Nat × Nat × Nat) ← do
        if let some mi ← getMatcherInfo? k then
          pure (some (mi.numParams, mi.numDiscrs, mi.numAlts))
        else if isCasesOnRecursor (← getEnv) k then
          match info.type.getForallBody, (← getEnv).find? k.getPrefix with
          | _, some (.inductInfo ii) => pure (some (ii.numParams, ii.numIndices + 1, ii.ctors.length))
          | _, _ => pure none
        else pure none
      if let some (np, nd, na) := cases? then
        if (args.extract (np + 1) (np + 1 + nd)).any (·.hasAnyFVar t) then return ← tryArgs c
        let mut alts : Array Expr := #[]
        let mut goal? : Option Expr := none
        for i in [0:na] do
          let a := args[np + 1 + nd + i]!
          let (a', g) ← lambdaTelescope a fun ys b => do
            let r ← descend t b c (fuel - 1)
            let g ← instantiateMVars (← inferType r)
            for y in ys do if g.containsFVar y.fvarId! then throwError "the count speaks of a value found inside the proof"
            return (← mkLambdaFVars ys r, g)
          alts := alts.push a'
          goal? := goal? <|> some g
        let some goal := goal? | throwError "a case distinction with no case"
        let motive ← lambdaTelescope args[np]! fun ys _ => mkLambdaFVars ys goal
        let r := mkAppN (.const k us) (args.extract 0 np ++ #[motive] ++ args.extract (np + 1) (np + 1 + nd) ++ alts)
        check r
        return r
      let mut here := false
      for a in args do
        if a.hasAnyFVar t then
          let h ← headOf (← inferType a)
          if general.contains h || paired.contains h then here := true
          else if ← forallTelescope (← inferType a) fun _ r => return general.contains (← headOf r) then here := true
      if here && !(leaves ++ leavesPaired).any (·.1 == k) then
        if let some v := info.value? (allowOpaque := true) then
          unless ← isProjectionFn k do
            return ← descend t ((v.instantiateLevelParams info.levelParams us).beta args) c (fuel - 1)
      tryArgs c
    | _ => tryArgs c
  | _ => throwError "the count is not complete: {c.hout.isSome} {c.hge.isSome} {c.hgt.isSome}"

def restateStands (old : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo old
  let some v := info.value? (allowOpaque := true) | throwError "no proof"
  forallTelescope info.type fun xs _ => do
    let mut prem : Array FVarId := #[]
    for x in xs do
      let h ← headOf (← inferType x)
      if general.contains h || paired.contains h then prem := prem.push x.fvarId!
    if prem.isEmpty then throwError "no transfer premise"
    let r ← descend (prem.contains ·) (v.beta xs) {} 60
    let .forallE _ hGt body _ := (← instantiateMVars (← inferType r)) | throwError "form"
    let lam? := match body with | .forallE _ d _ _ => if d.isAppOf ``LE.le then some d else none | _ => none
    let rest (hG : Expr) (hl : Option Expr) : MetaM (Expr × Expr) := do
      let pf := (mkAppN r (#[hG] ++ hl.toArray)).headBeta
      let concl ← instantiateMVars (← inferType pf)
      let mut used := collectFVars (collectFVars {} pf) concl
      for x in xs.reverse do
        if used.fvarSet.contains x.fvarId! then used := collectFVars used (← inferType x)
      let mut keep : Array Expr := #[]
      let mut placed := false
      for x in xs do
        if used.fvarSet.contains x.fvarId! && !prem.contains x.fvarId! then keep := keep.push x
        if !placed && (collectFVars {} hGt).fvarIds.all (fun f => keep.any (·.fvarId! == f)) then
          keep := keep.push hG; placed := true
      if let some h := hl then if h.isFVar && !keep.contains h then keep := keep.push h
      return (← mkForallFVars keep concl, ← mkLambdaFVars keep pf)
    withLocalDeclD `hG hGt fun hG => do
      match lam? with
      | none => rest hG none
      | some d =>
        for x in xs do if ← withReducible (isDefEq (← inferType x) d) then return ← rest hG (some x)
        withLocalDeclD `hlam1 d fun hl => rest hG (some hl)

def close (ty pf expected : Expr) : TermElabM Expr := do
  let xs := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.toExpr
  let mut t := ty
  for x in xs do
    let .forallE _ d b _ := t | throwError "more parameters than the restated theorem has"
    unless ← isDefEq d (← inferType x) do throwError "parameter {x}: expected{indentExpr d}\nbut it is{indentExpr (← inferType x)}"
    t := b.instantiate1 x
  unless ← isDefEq t expected do throwError "the restated theorem says{indentExpr t}"
  return pf.beta xs

elab "bare% " n:ident : term <= expected => do
  let (ty, pf, _) ← restate (← realizeGlobalConstNoOverloadWithInfo n)
  close ty pf expected

elab "stands% " n:ident : term <= expected => do
  let (ty, pf) ← restateStands (← realizeGlobalConstNoOverloadWithInfo n)
  close ty pf expected

end Lex.BareTool
