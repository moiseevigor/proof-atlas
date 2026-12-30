import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

namespace SE2Inverse.Trial.Chart.ResidualPartition

inductive Tree where
  | leaf
  | split (axis : Fin 3) (cut : ℝ) (left right : Tree)

def Tree.leafCount : Tree → Nat
  | .leaf => 1
  | .split _ _ l r => l.leafCount+r.leafCount

def Tree.leaves (t : Tree) (s : Set (Fin 3 → ℝ)) : List (Set (Fin 3 → ℝ)) :=
  match t with
  | .leaf => [s]
  | .split i c l r =>
    l.leaves {x ∈ s | x i ≤ c} ++ r.leaves {x ∈ s | c ≤ x i}

/-- Leaf constraints use the recorded cut; the two closed children share
their boundary and together cover exactly their parent. -/
theorem tree_covers (t : Tree) (s : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    p∈s ↔ ∃ a∈t.leaves s, p∈a := by
  induction t generalizing s with
  | leaf => simp [Tree.leaves]
  | split i c l r left right =>
    simp only [Tree.leaves,List.mem_append]
    constructor
    · intro hp
      rcases le_total (p i) c with h | h
      · obtain ⟨a,ha,hp⟩ := (left _).mp (show p∈{x ∈ s | x i ≤ c} from ⟨hp,h⟩)
        exact ⟨a,Or.inl ha,hp⟩
      · obtain ⟨a,ha,hp⟩ := (right _).mp (show p∈{x ∈ s | c ≤ x i} from ⟨hp,h⟩)
        exact ⟨a,Or.inr ha,hp⟩
    · rintro ⟨a,hl|hr,hp⟩
      · exact ((left _).mpr ⟨a,hl,hp⟩).1
      · exact ((right _).mpr ⟨a,hr,hp⟩).1

theorem leaf_count_eq_length (t : Tree) (s : Set (Fin 3 → ℝ)) :
    t.leafCount=(t.leaves s).length := by
  induction t generalizing s with
  | leaf => rfl
  | split i c l r hl hr =>
    simp only [Tree.leaves,Tree.leafCount,List.length_append]
    rw [←hl,←hr]

end SE2Inverse.Trial.Chart.ResidualPartition
