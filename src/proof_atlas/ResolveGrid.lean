namespace AtlasResolve
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Use the right hand sides of the proved equivalences, not values supplied by the browser.
private def readTruth (base : String) (count : Nat) : TermElabM Expr := do
  let mut rows := #[]
  for i in [:count] do
    let name := Name.mkSimple (base ++ toString i)
    let .thmInfo info ← getConstInfo name | throwError "expected local certificate"
    if (← getEnv).getModuleIdxFor? name |>.isSome then throwError "imported certificate"
    let mut rest := info.type
    let mut cells := #[]
    repeat
      let more := rest.isAppOfArity ``And 2
      let p := if more then rest.getAppArgs[0]! else rest
      unless p.isAppOfArity ``Iff 2 do throwError "expected equivalence"
      let b := p.getAppArgs[1]!
      unless b.isConstOf ``True || b.isConstOf ``False do throwError "invalid truth value"
      cells := cells.push (toExpr (b.isConstOf ``True))
      unless more do break
      rest := rest.getAppArgs[1]!
    rows := rows.push (← mkListLit (mkConst ``Bool) cells.toList)
  mkListLit (mkApp (mkConst ``List [.zero]) (mkConst ``Bool)) rows.toList

elab "atlasTruth% " count:num : term => readTruth "AtlasPoint" count.getNat
elab "atlasProbeTruth% " count:num : term => readTruth "AtlasProbe" count.getNat

def outside (points : List (List (Option Nat))) (facts : List (List Bool))
    (known : List (Option Nat)) (required : List Nat) (answer : Option Bool) : List Nat :=
  (List.range facts.length).filter fun r =>
    (known.zip points[r]!).all (fun (k,v) => k.isNone || k == v) &&
    required.all (fun i => facts[r]![i]!) && answer != some facts[r]!.getLast!

def assignments : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun i => (assignments ns).map (i :: ·)

def subsets (xs : List Nat) : List (List Nat) :=
  xs.foldl (fun acc i => acc ++ acc.map (· ++ [i])) [[]]

def resolve (sizes : List Nat) (facts : List (List Bool))
    (known : List (Option Nat)) (required : List Nat) :
    List Nat × List Nat × List (List Nat) := Id.run do
  let inputs := assignments sizes
  let rows := (List.range facts.length).filter fun r =>
    (known.zip inputs[r]!).all (fun (k,v) => k.isNone || k == some v) &&
    required.all (fun i => facts[r]![i]!)
  let yes := rows.filter fun r => facts[r]!.getLast!
  let no := rows.filter fun r => !facts[r]!.getLast!
  if rows.isEmpty then return ([],[],[])
  let missing := (List.range sizes.length).filter fun i => known[i]!.isNone && sizes[i]! > 1
  let good := (subsets missing).filter fun cols =>
    yes.all fun a => no.all fun b => cols.any fun i => inputs[a]![i]! != inputs[b]![i]!
  let best := good.foldl (fun k cols => min k cols.length) missing.length
  return (yes,no,good.filter fun cols => cols.length == best)

end AtlasResolve

namespace AtlasResolve
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Index the active constraints in selector order followed by required hypotheses.
def violationsFor (sizes : List Nat) (facts : List (List Bool))
    (known : List (Option Nat)) (required : List Nat) : List (List Nat) := Id.run do
  let inputs := assignments sizes
  let rows := List.range facts.length
  return rows.map fun r =>
    let fixed := (known.zip inputs[r]!).filterMap fun (k,v) => k.map (· == v)
    let tests := fixed ++ required.map (fun i => facts[r]![i]!)
    (List.range tests.length).filter fun j => !tests[j]!

def support (sizes : List Nat) (facts : List (List Bool))
    (known : List (Option Nat)) (required core : List Nat) (answer : Bool) :
    Bool × List (Option Nat) := Id.run do
  let violations := violationsFor sizes facts known required
  let rows := List.range facts.length
  let opposing := rows.filter fun r => facts[r]!.getLast! != answer
  let count := (known.filter Option.isSome).length + required.length
  let valid := core.all (· < count) && core.eraseDups == core &&
    rows.any (fun r => violations[r]!.isEmpty) &&
    opposing.all (fun r => core.any (violations[r]!.contains ·))
  let witnesses := core.map fun c =>
    opposing.find? fun r => core.all (fun i => i == c || !violations[r]!.contains i)
  return (valid, witnesses)

def conflict (sizes : List Nat) (facts : List (List Bool))
    (known : List (Option Nat)) (required core : List Nat) :
    Bool × List (Option Nat) × List (Nat × List Nat) := Id.run do
  let violations := violationsFor sizes facts known required
  let rows := List.range facts.length
  let count := (known.filter Option.isSome).length + required.length
  let valid := core.all (· < count) && core.eraseDups == core &&
    rows.all (fun r => core.any (violations[r]!.contains ·))
  let witnesses := core.map fun c =>
    rows.find? fun r => core.all (fun i => i == c || !violations[r]!.contains i)
  let distance := violations.foldl (fun best v => min best v.length) count
  return (valid, witnesses, (rows.filter fun r => violations[r]!.length == distance).map
    fun r => (r, violations[r]!))

end AtlasResolve
