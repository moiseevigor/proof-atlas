namespace Printed
def parse (s : String) : Option (Bool × Nat × Nat) := do
  let cs := s.toList
  let neg := cs.head? == some '-'
  let digits := if neg then cs.drop 1 else cs
  let whole := digits.takeWhile (· != '.')
  let rest := digits.drop whole.length
  let tail := rest.drop 1
  let ds := (whole ++ tail).map Char.toNat
  if whole.isEmpty || (!rest.isEmpty && tail.isEmpty) ||
      !(ds.all (fun d => 48 ≤ d && d ≤ 57)) then none else
    let n := ds.foldl (fun x d => 10*x + (d-48)) 0
    return (neg && n != 0, n, 10 ^ tail.length)

def nat {α : Type} [Lean.Grind.Field α] (n : Nat) : α :=
  @OfNat.ofNat α n (Lean.Grind.Semiring.ofNat n)

def band {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    (s : String) (tiesEven width : Bool) (x : α) : Prop :=
  match parse s with
  | none => False
  | some (neg,n,scale) =>
    if neg && width then False else
      let twice := if neg then -(nat (2*n) : α) else nat (2*n)
      let scaled := nat (2*scale) * x
      let lo := if width && n == 0 then 0 else twice - 1
      if tiesEven && n % 2 == 1 then lo < scaled ∧ scaled < twice + 1
      else lo ≤ scaled ∧ scaled ≤ twice + 1
end Printed
