import Lean

-- One unit is π/12. The reader samples the principal interval (-π, π].
namespace RotationGrid

def lift (m n : Int) := m + 24*n

theorem principal (m n : Int) (lo : -12 < m) (hi : m ≤ 12) :
    m.natAbs ≤ (lift m n).natAbs ∧
    ((lift m n).natAbs = m.natAbs ↔ n = 0 ∨ (m = 12 ∧ n = -1)) := by
  unfold lift
  omega

theorem omitted (m n : Int) (lo : -12 < m) (hi : m ≤ 12) (outside : 2 < n.natAbs) :
    60 ≤ (lift m n).natAbs := by
  unfold lift
  omega

theorem zeroTime (m n : Int) (lo : -12 < m) (hi : m ≤ 12) :
    lift m n = 0 ↔ m = 0 ∧ n = 0 := by
  unfold lift
  omega

#print axioms principal
#print axioms omitted
#print axioms zeroTime

end RotationGrid

-- Output the independently characterized minimizers for the visible rows.
def main : IO Unit := do
  for i in [:24] do
    let m := (i : Int) - 11
    for j in [:5] do
      let n := (j : Int) - 2
      let a := RotationGrid.lift m n
      let least := decide (m ≠ 0 ∧ (n = 0 ∨ (m = 12 ∧ n = -1)))
      IO.println s!"row {m} {n} {a} {a.natAbs} {-a.sign} {least}"
