-- Keyed-family dispatcher. Every definition is total. The key set is a list,
-- so a step runs under the kernel. A row phase is opened, held, or resolved.
-- The snapshot word for opened is "open".

inductive muroFamPhase where
  | opened
  | held
  | resolved
  deriving Repr, BEq, DecidableEq, Inhabited

inductive muroFamHoldMode where
  | never
  | earlier
  | any
  | named
  | missing
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamHoldRule where
  mode : muroFamHoldMode
  holdWhile : List Nat
  holdUntil : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

inductive muroFamUnmark where
  | revert
  | once
  deriving Repr, BEq, DecidableEq, Inhabited

inductive muroFamOutcome where
  | resolve
  | rerun
  deriving Repr, BEq, DecidableEq, Inhabited

inductive muroFamErr where
  | badState
  | duplicate (key : String) (index : Int)
  | departed (key : String) (index : Int)
  | unknown (id : Int)
  | held (id : Int)
  | opened (id : Int)
  | resolved (id : Int)
  | withdrawn (id : Int)
  | heldBy (ids : List Int)
  | live (key : String)
  | kind (name : String)
  | index (index : Int)
  | unmarked (what : muroFamUnmark)
  | unfinished
  | closed (key : String)
  | oneWay (id : Int)
  deriving Repr, BEq, DecidableEq

structure muroFamRow where
  key : String
  index : Int
  id : Int
  born : Int
  openedAt : Int
  kind : Nat
  phase : muroFamPhase
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamDep where
  upto : Int
  gaps : List Int
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamLeftRow where
  key : String
  index : Int
  kind : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamOnce where
  untilKind : Int
  phase : muroFamPhase
  never : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamState where
  ready : Bool := true
  next : Int := 0
  tick : Int := 0
  floor : Int := -1
  rows : List muroFamRow := []
  departed : List (String × muroFamDep) := []
  kinds : List (String × List Nat) := []
  withdrawn : List (Int × muroFamLeftRow) := []
  once : List muroFamOnce := []
  closed : Bool := false
  members : List String := []
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamRel where
  id : Int
  key : String
  kind : Nat
  index : Int
  once : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamWait where
  kinds : List String
  ids : List Int
  closed : Bool
  keys : List String
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamSnap where
  id : Int
  key : String
  kind : String
  index : Int
  phase : String
  once : Bool
  wait : Option muroFamWait
  deriving Repr, BEq, DecidableEq, Inhabited

structure muroFamView where
  key : String
  index : Int
  id : Int
  kind : String
  phase : String
  deriving Repr, BEq, DecidableEq, Inhabited

def muroFamElem {α : Type} [BEq α] (xs : List α) (a : α) : Bool :=
  xs.any (fun x => x == a)

def muroFamGet {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β :=
  match xs.find? (fun p => p.1 == k) with
  | some p => some p.2
  | none => none

def muroFamPut {α β : Type} [BEq α] : List (α × β) → α → β → List (α × β)
  | [], k, v => [(k, v)]
  | p :: rest, k, v => if p.1 == k then (k, v) :: rest else p :: muroFamPut rest k v

def muroFamDel {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : List (α × β) :=
  xs.filter (fun p => p.1 != k)

def muroFamSortInts (xs : List Int) : List Int :=
  xs.mergeSort (fun a b => decide (a ≤ b))

def muroFamSortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => decide (a ≤ b))

def muroFamEraseDups {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc a => if muroFamElem acc a then acc else acc ++ [a]) []

def muroFamSortRows (rows : List muroFamRow) : List muroFamRow :=
  rows.mergeSort (fun a b =>
    if a.index == b.index then decide (a.id ≤ b.id) else decide (a.index ≤ b.index))

/-- Gaps at or below the prefix stay. The next integer, when present, is consumed. -/
def muroFamFoldGo (p : Int) : List Int → Int × List Int
  | [] => (p, [])
  | g :: gs =>
    if g == p + 1 then
      muroFamFoldGo (p + 1) gs
    else if decide (g < p + 1) then
      let (p2, rest) := muroFamFoldGo p gs
      (p2, g :: rest)
    else
      (p, g :: gs)

def muroFamFold (upto : Int) (gaps : List Int) : Int × List Int :=
  let (p, g) := muroFamFoldGo upto (muroFamSortInts gaps)
  (p, muroFamSortInts g)

def muroFamPack (upto floor : Int) (gaps : List Int) : Option (Int × List Int) :=
  let upto := if decide (upto < floor) then floor else upto
  let kept := gaps.filter (fun ix => decide (ix > upto))
  let (p, g) := muroFamFold upto kept
  if decide (p ≤ floor) && g == [] then none else some (p, g)

def muroFamFresh (rows : List muroFamRow) (key : String) (index : Int) : Bool :=
  not (rows.any (fun row => row.key == key && row.index == index))

def muroFamRecord (st : muroFamState) (key : String) : Int × List Int :=
  match muroFamGet st.departed key with
  | some d => (d.upto, d.gaps)
  | none => (-1, [])

def muroFamGone (st : muroFamState) (key : String) (index : Int) : Bool :=
  let (upto, gaps) := muroFamRecord st key
  decide (index ≤ st.floor) || decide (index ≤ upto) || muroFamElem gaps index

def muroFamHold (rules : List muroFamHoldRule) (kind : Nat) : Option muroFamHoldRule :=
  match rules[kind]? with
  | some rule => if rule.mode == .missing then none else some rule
  | none => none

def muroFamName (names : List String) (kind : Nat) : String :=
  match names[kind]? with
  | some s => s
  | none => "kind"

def muroFamLabel (names : List String) (kind : Nat) : String :=
  match names[kind]? with
  | some s => s
  | none => ""

def muroFamBlocked (rows : List muroFamRow) (key : String) (index : Int) : Bool :=
  rows.any (fun row => row.key == key && decide (row.index < index) && row.phase != .resolved)

def muroFamAnyBlocked (rows : List muroFamRow) (key : String) (index : Int) : Bool :=
  rows.any (fun row => row.key == key && row.index != index && row.phase == .opened)

def muroFamKindLive (rows : List muroFamRow) (key : String) (kind : Nat) : Bool :=
  rows.any (fun row =>
    row.key == key && row.kind == kind && (row.phase == .opened || row.phase == .held))

def muroFamFacts (st : muroFamState) (key : String) : List Nat :=
  match muroFamGet st.kinds key with
  | some ks => ks
  | none => []

def muroFamMet (st : muroFamState) (nk : Nat) (facts : List Nat) (name : Nat) : Bool :=
  if decide (name ≥ nk) then
    match st.once[name - nk]? with
    | some step => step.phase == .resolved
    | none => false
  else
    muroFamElem facts name

def muroFamNamedBlocked (st : muroFamState) (rules : List muroFamHoldRule) (rule : muroFamHoldRule)
    (rows : List muroFamRow) (key : String) (facts : List Nat) : Bool :=
  rule.holdWhile.any (fun kind => muroFamKindLive rows key kind) ||
    rule.holdUntil.any (fun kind => not (muroFamMet st rules.length facts kind))

def muroFamDecide (st : muroFamState) (rows : List muroFamRow) (key : String) (index : Int)
    (kind : Nat) (rules : List muroFamHoldRule) (facts : List Nat) : muroFamPhase :=
  match muroFamHold rules kind with
  | some rule =>
    match rule.mode with
    | .earlier => if muroFamBlocked rows key index then .held else .opened
    | .any => if muroFamAnyBlocked rows key index then .held else .opened
    | .named => if muroFamNamedBlocked st rules rule rows key facts then .held else .opened
    | _ => .opened
  | none => .opened

def muroFamFind (rows : List muroFamRow) (id : Int) : Option muroFamRow :=
  rows.find? (fun row => row.id == id)

def muroFamRemove (rows : List muroFamRow) (id : Int) : List muroFamRow :=
  rows.filter (fun row => row.id != id)

def muroFamSetPhase (rows : List muroFamRow) (id : Int) (phase : muroFamPhase) : List muroFamRow :=
  rows.map (fun row => if row.id == id then { row with phase } else row)

def muroFamIsMode (rules : List muroFamHoldRule) (kind : Nat) (mode : muroFamHoldMode) : Bool :=
  match muroFamHold rules kind with
  | some rule => rule.mode == mode
  | none => false

def muroFamCandidate (st : muroFamState) (key : String) (rows : List muroFamRow) (row : muroFamRow)
    (rules : List muroFamHoldRule) (facts : List Nat) : Bool :=
  if row.key != key || row.phase != .held then
    false
  else if muroFamIsMode rules row.kind .earlier then
    not (muroFamBlocked rows row.key row.index)
  else if muroFamIsMode rules row.kind .any then
    not (muroFamAnyBlocked rows row.key row.index)
  else if muroFamIsMode rules row.kind .named then
    match muroFamHold rules row.kind with
    | some rule => not (muroFamNamedBlocked st rules rule rows key facts)
    | none => false
  else
    false

def muroFamMin : List muroFamRow → muroFamRow
  | [] => default
  | r :: rs =>
    rs.foldl (fun best row =>
      if decide (row.index < best.index) ||
          (row.index == best.index && decide (row.id < best.id)) then
        row
      else
        best) r

def muroFamOneOfAny (cands : List muroFamRow) (rules : List muroFamHoldRule) : List muroFamRow :=
  let anys := cands.filter (fun row => muroFamIsMode rules row.kind .any)
  let rest := cands.filter (fun row => not (muroFamIsMode rules row.kind .any))
  if anys == [] then rest
  else if rest == [] then [muroFamMin anys]
  else rest

def muroFamOpenAll (st : muroFamState) (key : String) (rows : List muroFamRow) (tick : Int)
    (rules : List muroFamHoldRule) (facts : List Nat) : List muroFamRow × List muroFamRel :=
  let cands := rows.filter (fun row => muroFamCandidate st key rows row rules facts)
  let chosen := muroFamOneOfAny cands rules
  let ids := chosen.map (fun row => row.id)
  let out := rows.map (fun row =>
    if muroFamElem ids row.id then { row with openedAt := tick, phase := .opened } else row)
  let rel := (muroFamSortRows chosen).map (fun row =>
    { id := row.id, key := row.key, kind := row.kind, index := row.index, once := false : muroFamRel })
  (out, rel)

def muroFamRecords (st : muroFamState) (rules : List muroFamHoldRule) (kind : Nat) : Bool :=
  rules.any (fun rule => muroFamElem rule.holdUntil kind) ||
    st.once.any (fun step => step.untilKind == Int.ofNat kind)

def muroFamNoteResolved (st : muroFamState) (key : String) (kind : Nat)
    (rules : List muroFamHoldRule) : muroFamState :=
  if not (muroFamRecords st rules kind) then
    st
  else
    let inner := muroFamFacts st key
    let inner := if muroFamElem inner kind then inner else inner ++ [kind]
    { st with kinds := muroFamPut st.kinds key inner }

def muroFamNoteDeparted (st : muroFamState) (key : String) (index : Int) : muroFamState :=
  if decide (index ≤ st.floor) then
    st
  else
    let (upto, gaps) := muroFamRecord st key
    match muroFamPack upto st.floor gaps with
    | none =>
      let (p, g) := muroFamFold st.floor [index]
      { st with departed := muroFamPut st.departed key { upto := p, gaps := g } }
    | some (packedP, packedG) =>
      if decide (index ≤ packedP) || muroFamElem packedG index then
        { st with departed := muroFamPut st.departed key { upto := packedP, gaps := packedG } }
      else
        let (p, g) := muroFamFold packedP (packedG ++ [index])
        { st with departed := muroFamPut st.departed key { upto := p, gaps := g } }

def muroFamNoteWithdrawn (st : muroFamState) (row : muroFamRow) : muroFamState :=
  { st with
    withdrawn := muroFamPut st.withdrawn row.id { key := row.key, index := row.index, kind := row.kind } }

def muroFamSetOnce : List muroFamOnce → Nat → muroFamPhase → List muroFamOnce
  | [], _, _ => []
  | step :: rest, 0, phase => { step with phase } :: rest
  | step :: rest, n + 1, phase => step :: muroFamSetOnce rest n phase

def muroFamMemberDone (st : muroFamState) (key : String) (kind : Int) : Bool :=
  let fact :=
    match muroFamGet st.kinds key with
    | some ks => decide (0 ≤ kind) && ks.any (fun k => Int.ofNat k == kind)
    | none => false
  fact || st.rows.any (fun row =>
    row.key == key && Int.ofNat row.kind == kind && row.phase == .resolved)

def muroFamOnceKeys (st : muroFamState) (kind : Int) : List String :=
  muroFamSortStrings (st.members.filter (fun key => not (muroFamMemberDone st key kind)))

def muroFamOpenReady (st : muroFamState) (nk : Nat) : muroFamState × List muroFamRel :=
  if not st.closed then
    (st, [])
  else
    let rec ids : Nat → List Nat
      | 0 => []
      | n + 1 => ids n ++ [n]
    let ready := (ids st.once.length).filter (fun i =>
      match st.once[i]? with
      | some step => step.phase == .held && (muroFamOnceKeys st step.untilKind).length == 0
      | none => false)
    if ready == [] then
      (st, [])
    else
      let once := ready.foldl (fun acc i => muroFamSetOnce acc i .opened) st.once
      let rel : List muroFamRel := ready.map (fun i =>
        { id := Int.ofNat i, key := "once", kind := nk + i, index := 0, once := true })
      ({ st with once, tick := st.tick + 1 }, rel)

def muroFamRelease (st : muroFamState) (id : Int) (rules : List muroFamHoldRule)
    (record revert : Bool) : Except muroFamErr (muroFamState × List muroFamRel) :=
  match muroFamFind st.rows id with
  | none => .error (.unknown id)
  | some row =>
    let st1 :=
      if record && revert then
        { st with rows := muroFamSetPhase st.rows id .resolved }
      else
        { st with rows := muroFamRemove st.rows id }
    let depart := not (record && revert)
    let st1 := if record then muroFamNoteResolved st1 row.key row.kind rules else st1
    let (rows, rel) := muroFamOpenAll st1 row.key st1.rows st1.tick rules (muroFamFacts st1 row.key)
    let st1 := { st1 with rows, tick := st1.tick + 1 }
    let st1 := if depart then muroFamNoteDeparted st1 row.key row.index else st1
    let st1 := if depart && not record && revert then muroFamNoteWithdrawn st1 row else st1
    let (st1, more) := muroFamOpenReady st1 rules.length
    .ok (st1, rel ++ more)

def muroFamOnceId (st : muroFamState) (id : Int) : Bool :=
  decide (0 ≤ id) && decide (id < Int.ofNat st.once.length)

def muroFamResolveOnce (st : muroFamState) (id : Nat) (rules : List muroFamHoldRule) :
    Except muroFamErr (muroFamState × List muroFamRel) :=
  match st.once[id]? with
  | none => .error (.unknown (Int.ofNat id))
  | some step =>
    match step.phase with
    | .held => .error (.held (Int.ofNat id))
    | .resolved => .error (.resolved (Int.ofNat id))
    | .opened =>
      let st1 := { st with once := muroFamSetOnce st.once id .resolved }
      let keys := muroFamSortStrings (muroFamEraseDups (st1.rows.map (fun row => row.key)))
      let (rows, rel) := keys.foldl (fun (acc : List muroFamRow × List muroFamRel) key =>
        let (rows, more) := muroFamOpenAll st1 key acc.1 st1.tick rules (muroFamFacts st1 key)
        (rows, acc.2 ++ more)) (st1.rows, [])
      .ok ({ st1 with rows, tick := st1.tick + 1 }, rel)

def muroFamResolve (st : muroFamState) (id : Int) (rules : List muroFamHoldRule) (revert : Bool) :
    Except muroFamErr (muroFamState × List muroFamRel) :=
  if muroFamOnceId st id then
    muroFamResolveOnce st id.toNat rules
  else
    match muroFamFind st.rows id with
    | none => .error (.unknown id)
    | some row =>
      match row.phase with
      | .held => .error (.held id)
      | .resolved => .error (.resolved id)
      | .opened => muroFamRelease st id rules true revert

def muroFamLeft (st : muroFamState) (id : Int) : Bool :=
  decide (0 ≤ id) && decide (id < st.next)

def muroFamWithdraw (st : muroFamState) (id : Int) (rules : List muroFamHoldRule) (revert : Bool) :
    Except muroFamErr (muroFamState × List muroFamRel) :=
  match muroFamFind st.rows id with
  | some row =>
    match row.phase with
    | .opened => .error (.opened id)
    | .resolved => .error (.resolved id)
    | .held => muroFamRelease st id rules false revert
  | none =>
    if muroFamLeft st id then .error (.resolved id) else .error (.unknown id)

def muroFamLivePairs (rows : List muroFamRow) (want : Nat) : List (Int × Int) :=
  let hits := rows.filter (fun row =>
    row.kind == want && (row.phase == .opened || row.phase == .held))
  let pairs := hits.map (fun row => (row.index, row.id))
  pairs.mergeSort (fun a b => if a.1 == b.1 then decide (a.2 ≤ b.2) else decide (a.1 ≤ b.1))

def muroFamUntilFamily (rules : List muroFamHoldRule) : Bool :=
  rules.any (fun rule => rule.holdUntil != [])

def muroFamClassic (rows : List muroFamRow) (key : String) (index : Int) (mode : muroFamHoldMode) :
    List Nat × List Int :=
  let hits := rows.filter (fun row =>
    row.key == key &&
      match mode with
      | .earlier => decide (row.index < index) && (row.phase == .opened || row.phase == .held)
      | .any => row.index != index && row.phase == .opened
      | _ => false)
  let hits := muroFamSortRows hits
  (muroFamEraseDups (hits.map (fun row => row.kind)), hits.map (fun row => row.id))

def muroFamNamedHits (st : muroFamState) (rows : List muroFamRow) (row : muroFamRow)
    (rule : muroFamHoldRule) (rules : List muroFamHoldRule) : List Nat × List Int :=
  let keyRows := rows.filter (fun other => other.key == row.key)
  let (kinds, pairs) := rule.holdWhile.foldl (fun (acc : List Nat × List (Int × Int)) kind =>
    let hits := muroFamLivePairs keyRows kind
    if hits == [] then acc else (acc.1 ++ [kind], acc.2 ++ hits)) ([], [])
  let (kinds, pairs) :=
    if muroFamUntilFamily rules then
      let facts := muroFamFacts st row.key
      rule.holdUntil.foldl (fun (acc : List Nat × List (Int × Int)) kind =>
        if muroFamMet st rules.length facts kind || muroFamElem acc.1 kind then
          acc
        else
          (acc.1 ++ [kind], acc.2 ++ muroFamLivePairs keyRows kind)) (kinds, pairs)
    else
      (kinds, pairs)
  let pairs := pairs.mergeSort (fun a b => if a.1 == b.1 then decide (a.2 ≤ b.2) else decide (a.1 ≤ b.1))
  let ids := muroFamEraseDups (pairs.map (fun p => p.2))
  (kinds, ids)

def muroFamWaiting (st : muroFamState) (id : Int) (rules : List muroFamHoldRule) (names : List String) :
    Except muroFamErr (List String × List Int) :=
  if muroFamOnceId st id then
    match st.once[id.toNat]? with
    | none => .error .badState
    | some step =>
      match step.phase with
      | .opened => .error (.opened id)
      | .resolved => .error (.resolved id)
      | .held =>
        let label := if decide (step.untilKind ≥ 0) then muroFamLabel names step.untilKind.toNat else ""
        .ok ([label], [])
  else
    match muroFamFind st.rows id with
    | none => .error (.unknown id)
    | some row =>
      match row.phase with
      | .opened => .error (.opened id)
      | .resolved => .error (.unknown id)
      | .held =>
        match muroFamHold rules row.kind with
        | none => .error .badState
        | some rule =>
          let (kindIds, ids) :=
            match rule.mode with
            | .earlier => muroFamClassic st.rows row.key row.index .earlier
            | .any => muroFamClassic st.rows row.key row.index .any
            | .named => muroFamNamedHits st st.rows row rule rules
            | _ => ([], [])
          if kindIds == [] && ids == [] then
            .error .badState
          else
            .ok (kindIds.map (fun k => muroFamLabel names k), ids)

def muroFamWaitingOnce (st : muroFamState) (id : Int) : Except muroFamErr (Bool × List String) :=
  if not (muroFamOnceId st id) then
    .error (.unknown id)
  else
    match st.once[id.toNat]? with
    | none => .error (.unknown id)
    | some step =>
      match step.phase with
      | .opened => .error (.opened id)
      | .resolved => .error (.resolved id)
      | .held => .ok (st.closed, muroFamOnceKeys st step.untilKind)

def muroFamPhaseName (phase : muroFamPhase) : String :=
  match phase with
  | .opened => "open"
  | .held => "held"
  | .resolved => "resolved"

def muroFamSnapshot (st : muroFamState) (rules : List muroFamHoldRule) (names : List String)
    (marked : Bool) : Except muroFamErr (List muroFamSnap) :=
  let rec onceRows : Nat → Except muroFamErr (List muroFamSnap × List Int)
    | 0 => .ok ([], [])
    | n + 1 =>
      match onceRows n with
      | .error e => .error e
      | .ok (acc, seen) =>
        match st.once[n]? with
        | none => .error .badState
        | some step =>
          if rules.length + n ≥ names.length then
            .error .badState
          else
            let wait :=
              if step.phase == .held then
                some { kinds := [], ids := [], closed := st.closed, keys := muroFamOnceKeys st step.untilKind }
              else
                none
            let item : muroFamSnap := {
              id := Int.ofNat n,
              key := "once",
              kind := muroFamLabel names (rules.length + n),
              index := 0,
              phase := muroFamPhaseName step.phase,
              once := true,
              wait := wait
            }
            .ok (acc ++ [item], Int.ofNat n :: seen)
  match onceRows st.once.length with
  | .error e => .error e
  | .ok (onceItems, seen0) =>
    let rec rowItems : List muroFamRow → List Int → Except muroFamErr (List muroFamSnap × List Int)
      | [], seen => .ok ([], seen)
      | row :: rest, seen =>
        if muroFamElem seen row.id || decide (row.index < 0) || decide (row.id < 0) ||
            decide (row.id ≥ st.next) || decide (row.kind ≥ names.length) then
          .error .badState
        else if row.phase == .resolved && not marked then
          .error .badState
        else
          match rowItems rest (row.id :: seen) with
          | .error e => .error e
          | .ok (acc, seen) =>
            match row.phase with
            | .held =>
              match muroFamWaiting st row.id rules names with
              | .error _ => .error .badState
              | .ok (kinds, ids) =>
                let item : muroFamSnap := {
                  id := row.id, key := row.key, kind := muroFamLabel names row.kind,
                  index := row.index, phase := "held", once := false,
                  wait := some { kinds, ids, closed := false, keys := [] }
                }
                .ok (item :: acc, seen)
            | phase =>
              let item : muroFamSnap := {
                id := row.id, key := row.key, kind := muroFamLabel names row.kind,
                index := row.index, phase := muroFamPhaseName phase, once := false, wait := none
              }
              .ok (item :: acc, seen)
    match rowItems st.rows seen0 with
    | .error e => .error e
    | .ok (live, seen) =>
      let rec gone : List (Int × muroFamLeftRow) → Except muroFamErr (List muroFamSnap)
        | [] => .ok []
        | (id, left) :: rest =>
          if muroFamElem seen id || decide (id < 0) || decide (id ≥ st.next) ||
              decide (left.index < 0) || decide (left.kind ≥ names.length) then
            .error .badState
          else
            match gone rest with
            | .error e => .error e
            | .ok acc =>
              let item : muroFamSnap := {
                id, key := left.key, kind := muroFamLabel names left.kind,
                index := left.index, phase := "withdrawn", once := false, wait := none
              }
              .ok (item :: acc)
      match gone st.withdrawn with
      | .error e => .error e
      | .ok withdrawn =>
        let out := onceItems ++ live ++ withdrawn
        .ok (out.mergeSort (fun a b => decide (a.id ≤ b.id)))

def muroFamSkip (st : muroFamState) (key : String) (index : Int) : Except muroFamErr muroFamState :=
  if decide (index < 0) then
    .error (.index index)
  else if not (muroFamFresh st.rows key index) then
    .error (.duplicate key index)
  else if decide (index ≤ st.floor) then
    .ok st
  else
    .ok (muroFamNoteDeparted st key index)

def muroFamLiveKey (rows : List muroFamRow) (key : String) : Bool :=
  rows.any (fun row => row.key == key && row.phase != .resolved)

def muroFamFrozen (st : muroFamState) : Bool :=
  st.once.any (fun step =>
    decide (step.untilKind ≥ 0) && (step.phase == .opened || step.phase == .resolved))

def muroFamDropFact (st : muroFamState) (key : String) (kind : Nat) : muroFamState :=
  if st.rows.any (fun row => row.key == key && row.kind == kind && row.phase == .resolved) then
    st
  else
    match muroFamGet st.kinds key with
    | none => { st with kinds := muroFamDel st.kinds key }
    | some inner =>
      let inner := inner.filter (fun k => k != kind)
      if inner == [] then
        { st with kinds := muroFamDel st.kinds key }
      else
        { st with kinds := muroFamPut st.kinds key inner }

def muroFamDropKeyOnce (st : muroFamState) (key : String) (nk : Nat) :
    Except muroFamErr (muroFamState × List muroFamRel) :=
  if muroFamFrozen st then
    .ok (st, [])
  else if muroFamLiveKey st.rows key then
    .error (.live key)
  else
    let st1 : muroFamState := {
      st with
      departed := muroFamDel st.departed key,
      kinds := muroFamDel st.kinds key,
      rows := st.rows.filter (fun row => not (row.key == key && row.phase == .resolved)),
      withdrawn := st.withdrawn.filter (fun p => p.2.key != key),
      members := st.members.filter (fun m => m != key)
    }
    let (st1, rel) := muroFamOpenReady st1 nk
    .ok (st1, rel)

def muroFamSkipBelow (st : muroFamState) (index : Int) : Except muroFamErr muroFamState :=
  if decide (index < 0) then
    .error (.index index)
  else if decide (index ≤ st.floor) then
    .ok st
  else
    let keys := muroFamSortStrings (st.departed.map (fun p => p.1))
    let deps := keys.foldl (fun acc key =>
      let (upto, gaps) := muroFamRecord st key
      match muroFamPack upto index gaps with
      | some (p, g) => muroFamPut acc key { upto := p, gaps := g }
      | none => acc) []
    let st1 := { st with departed := deps, floor := index }
    let st1 := {
      st1 with
      withdrawn := st1.withdrawn.filter (fun p => decide (p.2.index > index))
    }
    let drop := st1.rows.filter (fun row => row.phase == .resolved && decide (row.index ≤ index))
    let st1 :=
      if drop == [] then
        st1
      else
        let keep := st1.rows.filter (fun row =>
          not (row.phase == .resolved && decide (row.index ≤ index)))
        drop.foldl (fun acc row => muroFamDropFact acc row.key row.kind) { st1 with rows := keep }
    .ok st1

def muroFamBehind (target other : muroFamRow) (rules : List muroFamHoldRule) : Bool :=
  if other.key != target.key || other.id == target.id then
    false
  else if other.phase != .opened && other.phase != .resolved then
    false
  else
    match muroFamHold rules other.kind with
    | none => false
    | some rule =>
      match rule.mode with
      | .earlier => decide (other.index > target.index)
      | .any => decide (other.index > target.index)
      | .named => muroFamElem rule.holdWhile target.kind || muroFamElem rule.holdUntil target.kind
      | _ => false

def muroFamBlockers (rows : List muroFamRow) (target : muroFamRow) (rules : List muroFamHoldRule) :
    List Int :=
  let hits := rows.filter (fun other => muroFamBehind target other rules)
  (muroFamSortRows hits).map (fun row => row.id)

def muroFamIdWithdrawn (st : muroFamState) (id : Int) : Bool :=
  (st.withdrawn.find? (fun p => p.1 == id)).isSome

def muroFamIds (n : Nat) : List Nat :=
  let rec go : Nat → List Nat
    | 0 => []
    | k + 1 => go k ++ [k]
  go n

def muroFamOnceLocks (st : muroFamState) (kind : Nat) : List Int :=
  let ids := (muroFamIds st.once.length).filter (fun i =>
    match st.once[i]? with
    | some step => step.untilKind == Int.ofNat kind && (step.phase == .opened || step.phase == .resolved)
    | none => false)
  ids.map (fun i => Int.ofNat i)

def muroFamOnceNever (st : muroFamState) (id : Int) : Bool :=
  if not (muroFamOnceId st id) then
    false
  else
    match st.once[id.toNat]? with
    | some step => decide (step.untilKind < 0) && step.never && step.phase == .resolved
    | none => false

def muroFamRevertOnce (st : muroFamState) (id : Nat) (rules : List muroFamHoldRule) :
    Except muroFamErr muroFamState :=
  match st.once[id]? with
  | none => .error .badState
  | some step =>
    match step.phase with
    | .opened => .error (.opened (Int.ofNat id))
    | .held => .error .badState
    | .resolved =>
      let name := rules.length + id
      let ids := st.rows.filter (fun row =>
        (row.phase == .opened || row.phase == .resolved) &&
          match muroFamHold rules row.kind with
          | some rule => rule.mode == .named && muroFamElem rule.holdUntil name
          | none => false)
      let ids := muroFamSortInts (ids.map (fun row => row.id))
      if ids != [] then
        .error (.heldBy ids)
      else
        .ok { st with once := muroFamSetOnce st.once id .opened, tick := st.tick + 1 }

def muroFamUntilNeg (st : muroFamState) (id : Int) : Bool :=
  match st.once[id.toNat]? with
  | some step => decide (step.untilKind < 0)
  | none => false

def muroFamRevert (st : muroFamState) (id : Int) (rules : List muroFamHoldRule) (marked : Bool) :
    Except muroFamErr muroFamState :=
  if not marked then
    .error (.unmarked .revert)
  else if muroFamOnceId st id && muroFamUntilNeg st id then
    muroFamRevertOnce st id.toNat rules
  else
    match muroFamFind st.rows id with
    | none =>
      if not (muroFamLeft st id) then
        .error (.unknown id)
      else if muroFamIdWithdrawn st id then
        .error (.withdrawn id)
      else
        .error (.unknown id)
    | some row =>
      match row.phase with
      | .opened => .error (.opened id)
      | .held => .error (.held id)
      | .resolved =>
        let locks := muroFamOnceLocks st row.kind ++ muroFamBlockers st.rows row rules
        if locks != [] then
          .error (.heldBy locks)
        else
          let st1 := { st with rows := muroFamSetPhase st.rows row.id .opened, tick := st.tick + 1 }
          .ok (muroFamDropFact st1 row.key row.kind)

def muroFamRerun (st : muroFamState) (id : Int) : Except muroFamErr muroFamState :=
  match muroFamFind st.rows id with
  | none => .error (.unknown id)
  | some row =>
    match row.phase with
    | .held => .error (.held id)
    | .resolved => .error (.resolved id)
    | .opened => .ok st

def muroFamLive (st : muroFamState) (id : Int) : Except muroFamErr (muroFamPhase × String × Nat) :=
  match muroFamFind st.rows id with
  | none => .error (.unknown id)
  | some row =>
    match row.phase with
    | .resolved => .error (.resolved id)
    | phase => .ok (phase, row.key, row.kind)

def muroFamViewOf (st : muroFamState) (names : List String) : List muroFamView :=
  let out : List muroFamView := st.rows.map (fun row =>
    { key := row.key, index := row.index, id := row.id, kind := muroFamLabel names row.kind,
      phase := muroFamPhaseName row.phase })
  out.mergeSort (fun a b =>
    if a.key != b.key then decide (a.key ≤ b.key)
    else if a.index != b.index then decide (a.index ≤ b.index)
    else decide (a.id ≤ b.id))

def muroFamReady (st : muroFamState) : Option muroFamErr :=
  if not st.ready || decide (st.floor < -1) then some .badState else none

def muroFamAdmit (st : muroFamState) (key : String) : Except muroFamErr muroFamState :=
  if st.once.length == 0 then
    .ok st
  else if muroFamElem st.members key then
    .ok st
  else if st.closed then
    .error (.closed key)
  else
    .ok { st with members := st.members ++ [key] }

def muroFamArrive (st : muroFamState) (key : String) (kind : Nat) (index : Int)
    (rules : List muroFamHoldRule) (names : List String) :
    Except muroFamErr (muroFamState × muroFamPhase × Int) :=
  if decide (index < 0) then
    .error (.index index)
  else
    match muroFamHold rules kind with
    | none => .error (.kind (muroFamName names kind))
    | some _ =>
      if not (muroFamFresh st.rows key index) then
        .error (.duplicate key index)
      else if muroFamGone st key index then
        .error (.departed key index)
      else
        match muroFamAdmit st key with
        | .error e => .error e
        | .ok st1 =>
          let phase := muroFamDecide st1 st1.rows key index kind rules (muroFamFacts st1 key)
          let id := st1.next
          let row : muroFamRow := {
            key, index, id, born := st1.tick, openedAt := st1.tick, kind, phase
          }
          let st1 := { st1 with next := id + 1, tick := st1.tick + 1, rows := row :: st1.rows }
          .ok (st1, phase, id)

def muroFamCloseKeys (st : muroFamState) (nk : Nat) :
    Except muroFamErr (muroFamState × List muroFamRel) :=
  if st.closed then
    .ok (st, [])
  else
    let (st1, rel) := muroFamOpenReady { st with closed := true } nk
    .ok (st1, rel)

def muroFamBoot (steps : List muroFamOnce) : muroFamState :=
  { ready := true, next := Int.ofNat steps.length, tick := 0, floor := -1, once := steps }
