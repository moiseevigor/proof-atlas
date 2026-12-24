
namespace Printed
section Grid
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] [DecidableLE α]

def distance (x y : α) : α := if x ≤ y then y - x else x - y

def wins (strict : Bool) (a b : α) : Prop := if strict then a < b else a ≤ b

def nearest (strict : Bool) (y p : α) : Prop :=
  ∀ k : Nat,
    let step := 2 + 2 * (nat k : α)
    wins strict (distance y p) (distance y (p - step)) ∧
    wins strict (distance y p) (distance y (p + step))

theorem nearestIff (strict : Bool) (y p : α) :
    (if strict then p - 1 < y ∧ y < p + 1 else p - 1 ≤ y ∧ y ≤ p + 1) ↔
    nearest strict y p := by
  constructor
  · intro h k
    have nonneg : 0 ≤ (nat k : α) := Lean.Grind.OrderedRing.ofNat_nonneg k
    dsimp [wins, distance]
    grind
  · intro h
    specialize h 0
    change wins strict (distance y p) (distance y (p - (2 + 2 * 0))) ∧
           wins strict (distance y p) (distance y (p + (2 + 2 * 0))) at h
    unfold wins distance at h
    grind

theorem bandNearest (s : String) (neg : Bool) (n scale : Nat)
    (read : parse s = some (neg,n,scale)) (positive : 0 < scale)
    (tiesEven width : Bool) (x : α) :
    band s tiesEven width x ↔
    (width = true → neg = false ∧ 0 ≤ x) ∧
    nearest (tiesEven && n % 2 == 1) (nat (2*scale) * x)
      (if neg then -(nat (2*n) : α) else nat (2*n)) := by
  rw [← nearestIff]
  unfold band
  rw [read]
  dsimp only
  cases width
  · simp
  cases neg
  case true => simp
  have pos : (0 : α) < nat (2*scale) := by
    unfold nat
    rw [Lean.Grind.Semiring.ofNat_eq_natCast (2*scale)]
    have h := Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R := α) 0 (2*scale) (by omega)
    rw [Lean.Grind.Semiring.natCast_zero] at h
    exact h
  have sign : 0 ≤ (nat (2*scale) : α) * x ↔ 0 ≤ x := by
    rw [Lean.Grind.OrderedRing.mul_nonneg_iff]
    grind
  by_cases hn : n = 0
  · subst n
    have z : (nat 0 : α) = 0 := rfl
    simp [z]
    grind
  have lb : (1:α) ≤ nat (2*n) := by
    unfold nat
    rw [Lean.Grind.Semiring.ofNat_eq_natCast (2*n)]
    have h := Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R := α) 1 (2*n) (by omega)
    rw [Lean.Grind.Semiring.natCast_one] at h
    exact h
  simp [hn]
  grind
end Grid

section Report
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] [DecidableLE α]

def reported (s : String) (tiesEven width : Bool) (x : α) : Prop :=
  match parse s with
  | none => False
  | some (neg,n,scale) =>
    (width = true → neg = false ∧ 0 ≤ x) ∧
    nearest (tiesEven && n % 2 == 1) (nat (2*scale) * x)
      (if neg then -(nat (2*n) : α) else nat (2*n))

end Report
end Printed

open Printed

theorem parsedRule {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] [DecidableLE α]
    (s : String) (tiesEven width : Bool) (x : α) :
    band s tiesEven width x ↔ reported s tiesEven width x := by
  unfold reported
  split
  next h => simp [band,h]
  next neg n scale h =>
    have pos : 0 < scale := by
      dsimp only [parse] at h
      split at h <;> split at h <;> simp [Option.pure_def] at h
      all_goals
        rw [← h.2.2]
        exact Nat.pow_pos (by decide)
    exact bandNearest s neg n scale h pos tiesEven width x

theorem reportingRule {α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] [DecidableLE α]
    (s : String) (tiesEven width : Bool) (x : α) :
    Printed.band s tiesEven width x ↔ Printed.reported s tiesEven width x :=
  parsedRule s tiesEven width x
