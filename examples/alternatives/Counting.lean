private theorem takeOne {a : Nat} {ys : List Nat} (h : a ∈ ys) :
    ∃ zs : List Nat, zs.length + 1 = ys.length ∧ ∀ b ∈ ys, b ≠ a → b ∈ zs := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e | later
    · subst y
      refine ⟨ys, rfl, ?_⟩
      intro b member different
      exact (List.mem_cons.mp member).resolve_left different
    · obtain ⟨zs, size, keep⟩ := ih later
      refine ⟨y :: zs, congrArg Nat.succ size, ?_⟩
      intro b member different
      exact List.mem_cons.mpr ((List.mem_cons.mp member).imp_right fun hy => keep b hy different)

-- Match the head to one occurrence in the larger list, then discard that occurrence.
theorem countNatLabels {xs ys : List Nat} (unique : xs.Nodup) (included : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest step =>
    have split := List.nodup_cons.mp unique
    have occurs : a ∈ ys := included (List.mem_cons_self ..)
    obtain ⟨zs, size, keep⟩ := takeOne occurs
    have remaining : rest ⊆ zs := by
      intro b member
      exact keep b (included (List.mem_cons_of_mem _ member)) (fun e => split.1 (e ▸ member))
    exact Nat.le_trans (Nat.succ_le_succ (step split.2 remaining)) (Nat.le_of_eq size)
