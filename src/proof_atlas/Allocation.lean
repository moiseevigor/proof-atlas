-- Each row contributes at most its number of plots without detections.
def fitsRows : List Nat → List Nat → Prop
  | [], [] => True
  | u :: us, c :: cs => u ≤ c ∧ fitsRows us cs
  | _, _ => False

def fillRows : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, n => min n c :: fillRows cs (n - c)

theorem fits_total {us cs : List Nat} (h : fitsRows us cs) : us.sum ≤ cs.sum := by
  induction cs generalizing us with
  | nil => cases us <;> simp_all [fitsRows]
  | cons c cs ih =>
    cases us with
    | nil => simp [fitsRows] at h
    | cons u us =>
      simp only [fitsRows] at h
      exact Nat.add_le_add h.1 (ih h.2)

theorem fills_exactly (cs : List Nat) (n : Nat) (h : n ≤ cs.sum) :
    fitsRows (fillRows cs n) cs ∧ (fillRows cs n).sum = n := by
  induction cs generalizing n with
  | nil => simp_all [fillRows, fitsRows]
  | cons c cs ih =>
    simp only [List.sum_cons] at h
    obtain ⟨fits, total⟩ := ih (n-c) (by omega)
    simp only [fillRows, fitsRows, List.sum_cons]
    exact ⟨⟨by omega, fits⟩, by omega⟩

theorem feasible_totals (cs : List Nat) (n : Nat) :
    (∃ us, fitsRows us cs ∧ us.sum = n) ↔ n ≤ cs.sum := by
  constructor
  · rintro ⟨us, h, rfl⟩
    exact fits_total h
  · exact fun h => ⟨_, fills_exactly cs n h⟩

-- Fix one row. Other rows stay in their original relative order.
def canAssign (others : List Nat) (capacity n k : Nat) : Prop :=
  k ≤ capacity ∧ ∃ us, fitsRows us others ∧ k + us.sum = n

theorem assignment_range (others : List Nat) (capacity n k : Nat) :
    canAssign others capacity n k ↔ n - others.sum ≤ k ∧ k ≤ min n capacity := by
  constructor
  · rintro ⟨bound, us, fits, total⟩
    have := fits_total fits
    omega
  · intro h
    obtain ⟨fits, total⟩ := fills_exactly others (n-k) (by omega)
    exact ⟨by omega, _, fits, by omega⟩
