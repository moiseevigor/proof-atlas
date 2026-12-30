import Solution

open HeilbronnA248866
namespace Atlas.GridMove

abbrev Point := Fin 4 × Fin 4
abbrev Grid := Fin 4 → Point

def tilted : Grid
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (3, 2)
  | 3 => (2, 3)

def corners : Grid
  | 0 => (0, 0)
  | 1 => (3, 0)
  | 2 => (3, 3)
  | 3 => (0, 3)

def move (i : Fin 4) (p : Point) : Grid :=
  fun j => if j = i then p else tilted j

set_option maxHeartbeats 2000000

theorem starting_score :
    ValidGridConfig 4 tilted 4 ∧ ¬ ValidGridConfig 4 tilted 5 := by
  unfold ValidGridConfig
  decide +kernel

theorem every_move_loses :
    ∀ i x y : Fin 4, (x, y) ≠ tilted i → ¬ ValidGridConfig 4 (move i (x, y)) 4 := by
  unfold ValidGridConfig
  decide +kernel

theorem better_grid : ValidGridConfig 4 corners 9 := by
  unfold ValidGridConfig
  decide +kernel

#print axioms starting_score
#print axioms every_move_loses
#print axioms better_grid
end Atlas.GridMove
