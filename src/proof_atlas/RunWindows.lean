
namespace RunWindows

abbrev Window := Nat × Int × Int

def inside (w : Int × Int) (u : Int) : Prop := w.1 ≤ u ∧ u ≤ w.2

def meet (base : Int × Int) : List Window → Int × Int
  | [] => base
  | w :: ws =>
    let tail := meet base ws
    (max w.2.1 tail.1, min w.2.2 tail.2)

theorem intersection (base : Int × Int) (ws : List Window) (u : Int) :
    inside (meet base ws) u ↔ inside base u ∧ ∀ w ∈ ws, inside w.2 u := by
  induction ws with
  | nil => simp [meet]
  | cons w ws ih =>
    simp only [meet, List.forall_mem_cons]
    have step : inside (max w.2.1 (meet base ws).1, min w.2.2 (meet base ws).2) u ↔
        inside w.2 u ∧ inside (meet base ws) u := by
      simp only [inside]
      omega
    rw [step, ih]
    exact and_left_comm

def window (m : Nat → Int) (e : Int) (row : (Nat × Int) × Nat) : Window :=
  let r := row.1.2 - m row.1.1
  (row.2, r-e, r+e)

def selected (keep : Nat → Bool) (rows : List (Nat × Int)) :=
  ((rows.zipIdx 2).filter (fun p => keep p.2)).map Prod.fst

theorem selection (m : Nat → Int) (e : Int) (he : 0 ≤ e)
    (rows : List (Nat × Int)) (ws : List Window)
    (hw : (rows.zipIdx 2).map (window m e) = ws) (keep : Nat → Bool) (u : Int) :
    accepts m (selected keep rows) u e ↔
      inside (meet (-LIMIT,LIMIT) (ws.filter (fun w => keep w.1))) u := by
  rw [← hw, intersection]
  simp only [accepts, he, true_and, selected, List.forall_mem_map]
  simp only [List.mem_filter, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp [window, fits, inside]
  constructor
  · rintro ⟨hl,hu,h⟩
    refine ⟨⟨hl,hu⟩, ?_⟩
    intro i z line mem active
    have := h i z line mem active
    omega
  · rintro ⟨⟨hl,hu⟩,h⟩
    refine ⟨hl,hu,?_⟩
    intro i z line mem active
    have := h i z line mem active
    omega

end RunWindows
