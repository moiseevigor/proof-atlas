import Lean


/- Export expressions for indexed declarations from archived Lean modules. -/
open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace AtlasLibrary
def obj := Json.mkObj
def str := Json.str
def nat (n : Nat) : Json := toJson n
def nameParts : Name → List Json
  | .anonymous => []
  | .str p s => nameParts p ++ [obj [("str", str s)]]
  | .num p n => nameParts p ++ [obj [("num", str (toString n))]]
/- Level payload transport is distinct from the six kernel constructors.
   Memoize before serializing; a shared Level must never expand as a JSON tree. -/
structure LevelPool where
  seen : LevelMap Nat := {}
  kind : Array String := #[]
  children : Array (Array Nat) := #[]
  payloads : Array Json := #[]
  expanded : Array Nat := #[]
  depth : Array Nat := #[]
  deriving Inhabited
partial def internLevel (u : Level) (s : LevelPool) : Nat × LevelPool := Id.run do
  if let some i := s.seen[u]? then return (i,s)
  let (tag,payload,inputs) := match u with
    | .zero => ("zero",obj [],#[])
    | .succ a => ("succ",obj [],#[a])
    | .max a b => ("max",obj [],#[a,b])
    | .imax a b => ("imax",obj [],#[a,b])
    | .param n => ("param",obj [("name",str n.toString),("nameParts",toJson (nameParts n))],#[])
    | .mvar n => ("mvar",obj [("id",str (reprStr n)),("idNameParts",toJson (nameParts n.name))],#[])
  let mut s := s
  let mut cs := #[]
  for child in inputs do
    let (i,next) := internLevel child s
    s := next; cs := cs.push i
  let i := s.kind.size
  let size := cs.foldl (fun n c => n+s.expanded[c]!) 1
  let depth := cs.foldl (fun n c => max n (s.depth[c]!+1)) 0
  return (i, { s with seen := (s.seen.insert u i), kind := (s.kind.push tag), children := (s.children.push cs), payloads := (s.payloads.push payload), expanded := (s.expanded.push size), depth := (s.depth.push depth) })
def levelPoolJson (root : Nat) (s : LevelPool) : Json := obj [("encoding",str "LevelDAG/1"),
  ("graph",obj [("format",str "LevelDAG/1"),("kind",toJson s.kind),("children",toJson s.children),
    ("payloads",toJson s.payloads),("expanded",toJson (s.expanded.map (toString ·))),("roots",toJson #[root])])]
def levelCompact (u : Level) : Json :=
  let (root,s) := internLevel u {}
  levelPoolJson root s
partial def levelTree : Level → Json
  | .zero => obj [("kind", str "zero")]
  | .succ u => obj [("kind", str "succ"), ("of", levelTree u)]
  | .max u v => obj [("kind", str "max"), ("left", levelTree u), ("right", levelTree v)]
  | .imax u v => obj [("kind", str "imax"), ("left", levelTree u), ("right", levelTree v)]
  | .param n => obj [("kind", str "param"), ("name", str n.toString), ("nameParts", toJson (nameParts n))]
  | .mvar n => obj [("kind", str "mvar"), ("id", str (reprStr n)), ("idNameParts", toJson (nameParts n.name))]
def level (u : Level) : Json :=
  let (root,s) := internLevel u {}
  -- Bound the legacy tree before constructing it. No normalization is performed.
  if s.expanded[root]! <= 256 && s.depth[root]! <= 32 then levelTree u
  else levelPoolJson root s
def bi : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
def metaValue (v : DataValue) : Json :=
  obj [("kind", str (match v with
    | .ofString _ => "ofString" | .ofBool _ => "ofBool" | .ofName _ => "ofName"
    | .ofNat _ => "ofNat" | .ofInt _ => "ofInt" | .ofSyntax _ => "ofSyntax")),
    ("repr", str (reprStr v))]
structure Tree where
  parent : Array Int := #[]
  kind : Array Nat := #[]
  size : Array Nat := #[]
  payloads : Array Json := #[]
  binder : Array Json := #[]
  deriving Inhabited
def classify (e : Expr) : Nat × Json :=
  match e with
    | .bvar n => (0, obj [("index", nat n)])
    | .fvar n => (1, obj [("id", str (reprStr n)), ("idNameParts", toJson (nameParts n.name))])
    | .mvar n => (2, obj [("id", str (reprStr n)), ("idNameParts", toJson (nameParts n.name))])
    | .sort u => (3, obj [("level", level u)])
    | .const n us => (4, obj [("name", str n.toString), ("nameParts", toJson (nameParts n)), ("levels", toJson (us.map level))])
    | .app .. => (5, obj [])
    | .lam n _ _ b => (6, obj [("binderName", str n.toString), ("binderNameParts", toJson (nameParts n)), ("binderInfo", str (bi b))])
    | .forallE n _ _ b => (7, obj [("binderName", str n.toString), ("binderNameParts", toJson (nameParts n)), ("binderInfo", str (bi b))])
    | .letE n _ _ _ d => (8, obj [("declName", str n.toString), ("declNameParts", toJson (nameParts n)), ("nondep", toJson d)])
    | .lit l => (9, obj [("repr", str (reprStr l)), ("literalKind", str (match l with | .natVal _ => "natVal" | .strVal _ => "strVal")), ("value", match l with | .natVal n => str (toString n) | .strVal s => str s)])
    | .mdata m _ => (10, obj [("metadata", toJson (m.entries.map fun (n,v) => obj [("key", str n.toString), ("keyNameParts", toJson (nameParts n)), ("value", metaValue v)]))])
    | .proj n j _ => (11, obj [("typeName", str n.toString), ("typeNameParts", toJson (nameParts n)), ("index", nat j)])

partial def visit (e : Expr) (parent : Int) (scope : List Nat) (s : Tree) : Tree := Id.run do
  let i := s.parent.size
  let (k,p) := classify e
  let mut s := {s with parent := s.parent.push parent, kind := s.kind.push k, size := s.size.push 0, payloads := s.payloads.push p}
  match e with
  | .bvar n =>
    if let some b := scope[n]? then s := {s with binder := s.binder.push (toJson #[i,b])}
  | .app f a => s := visit a i scope (visit f i scope s)
  | .lam _ t b _ | .forallE _ t b _ => s := visit b i (i :: scope) (visit t i scope s)
  | .letE _ t v b _ => s := visit b i (i :: scope) (visit v i scope (visit t i scope s))
  | .mdata _ x | .proj _ _ x => s := visit x i scope s
  | _ => pure ()
  return {s with size := s.size.set! i (s.parent.size-i)}
/- Structural equality retains names and annotations, unlike Expr's alpha equality.
   IDs are postorder. Each declaration owns and discards its own table. -/
structure Shared where
  seen : ExprStructMap Nat := {}
  kind : Array Nat := #[]
  children : Array (Array Nat) := #[]
  payloads : Array Json := #[]
  expanded : Array Nat := #[]
  neededScope : Array Nat := #[]
  deriving Inhabited
partial def intern (e : Expr) (s : Shared) : Nat × Shared := Id.run do
  if let some i := s.seen.get? ⟨e⟩ then return (i,s)
  let mut s := s
  let mut cs : Array Nat := #[]
  let es := match e with
    | .app f a => #[f,a]
    | .lam _ t b _ | .forallE _ t b _ => #[t,b]
    | .letE _ t v b _ => #[t,v,b]
    | .mdata _ x | .proj _ _ x => #[x]
    | _ => #[]
  for c in es do
    let (i,next) := intern c s
    s := next
    cs := cs.push i
  let (k,p) := classify e
  let need := match e with
    | .bvar n => n+1
    | .lam .. | .forallE .. => max s.neededScope[cs[0]!]! (s.neededScope[cs[1]!]!-1)
    | .letE .. => max (max s.neededScope[cs[0]!]! s.neededScope[cs[1]!]!) (s.neededScope[cs[2]!]!-1)
    | _ => cs.foldl (fun n c => max n s.neededScope[c]!) 0
  let count := cs.foldl (fun n c => n+s.expanded[c]!) 1
  let i := s.kind.size
  return (i, { s with seen := (s.seen.insert ⟨e⟩ i), kind := (s.kind.push k), children := (s.children.push cs), payloads := (s.payloads.push p), expanded := (s.expanded.push count), neededScope := (s.neededScope.push need) })

end AtlasLibrary
open Lean AtlasLibrary
def main : IO Unit := do
  let mut cache : Option (String × ModuleData × CompactedRegion) := none
  let mut count := 0
  for line in (← IO.FS.readFile "paths.tsv").splitOn "\n" do
    if line.isEmpty then continue
    let [file,decl,_,_] := line.splitOn "\t" | throw <| IO.userError "bad row"
    if cache.map (·.1) != some file then cache := some (file, ← readModuleData file)
    let some (_,data,_) := cache | throw <| IO.userError "module"
    let some i := data.constNames.idxOf? decl.toName | throw <| IO.userError decl
    let .thmInfo info := data.constants[i]! | throw <| IO.userError decl
    let (a,t) := intern info.type {}
    let (b,t) := intern info.value t
    let packet := obj [("name",str decl),("type",nat a),("value",nat b),("kind",toJson t.kind),("children",toJson t.children),("payloads",toJson t.payloads),("expanded",toJson (t.expanded.map toString))]
    IO.FS.writeFile s!"{count}.json" packet.compress
    count := count+1
    if count % 100 == 0 then IO.println count
  IO.println s!"Exported {count}"

