def atlasChoices : List Nat → List (List Nat)
  | [] => [[]]
  | i :: rest => (atlasChoices rest).flatMap (fun s => [s, i :: s])

theorem atlasChoices_exact (xs s : List Nat) :
    s ∈ atlasChoices xs ↔ s.Sublist xs := by
  induction xs generalizing s with
  | nil => simp [atlasChoices]
  | cons i rest ih =>
    rw [atlasChoices, List.mem_flatMap, List.sublist_cons_iff]
    constructor
    · rintro ⟨t, ht, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ((ih _).mp ht)
      · exact Or.inr ⟨t, rfl, (ih _).mp ht⟩
    · rintro (h | ⟨t, rfl, ht⟩)
      · exact ⟨s, (ih _).mpr h, by simp⟩
      · exact ⟨t, (ih _).mpr ht, by simp⟩

def atlasNonempty (xs : List Nat) := (atlasChoices xs).filter (fun s => s != [])

theorem atlasCoverage (xs : List Nat) :
    ∀ s, s ∈ atlasNonempty xs ↔ s.Sublist xs ∧ s ≠ [] := by
  intro s
  simp [atlasNonempty, atlasChoices_exact]

theorem atlasLowerBound (xs : List Nat) (swapped : List Nat → Bool) (k : Nat)
    (h : (atlasNonempty xs).all (fun s => !swapped s || decide (k ≤ xs.length - s.length)) = true) :
    ∀ s, s.Sublist xs → s ≠ [] → swapped s = true → k ≤ xs.length - s.length := by
  intro s hs hn hit
  have bound := List.all_eq_true.mp h s ((atlasCoverage xs s).mpr ⟨hs,hn⟩)
  simpa [hit] using bound
