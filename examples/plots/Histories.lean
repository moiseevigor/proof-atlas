namespace Survey

theorem gains (gained : Nat) :
    (∃ both lost neither : Nat,
      Cohort both lost gained neither ∧ FirstVisit both lost ∧ SecondVisit both gained) ↔
    10 ≤ gained ∧ gained ≤ 20 := by
  unfold Cohort FirstVisit SecondVisit
  constructor
  · rintro ⟨both, lost, neither, h, h₁, h₂⟩
    omega
  · intro h
    exact ⟨40 - gained, gained - 10, 20 - gained, by omega⟩

theorem turnover (changed : Nat) :
    (∃ both lost gained neither : Nat,
      Cohort both lost gained neither ∧ FirstVisit both lost ∧ SecondVisit both gained ∧
        changed = gained + lost) ↔
    10 ≤ changed ∧ changed ≤ 30 ∧ changed % 2 = 0 := by
  unfold Cohort FirstVisit SecondVisit
  constructor
  · rintro ⟨both, lost, gained, neither, h, h₁, h₂, hc⟩
    omega
  · intro h
    exact ⟨35 - changed / 2, changed / 2 - 5, changed / 2 + 5, 15 - changed / 2, by omega⟩

end Survey
