
namespace SharedOffset

def possible (labels : List Nat) (a b : Nat → Int) (c e : Int) : Prop :=
  ∃ u v : Int, -c ≤ u ∧ u ≤ c ∧ -c ≤ v ∧ v ≤ c ∧
    ∃ z : Nat → Int, ∀ i ∈ labels, fits (a i + u) e (z i) ∧ fits (b i + v) e (z i)

-- Extend the previous feasible shift by clipping it to the new label's interval.
private theorem shift (d : Nat → Int) (c e : Int) (hc : 0 ≤ c) (_he : 0 ≤ e)
    (labels : List Nat)
    (single : ∀ i ∈ labels, -(2*c + 2*e) ≤ d i ∧ d i ≤ 2*c + 2*e)
    (pair : ∀ i ∈ labels, ∀ j ∈ labels, d i - d j ≤ 4*e) :
    ∃ k : Int, -2*c ≤ k ∧ k ≤ 2*c ∧ ∀ i ∈ labels, d i - 2*e ≤ k ∧ k ≤ d i + 2*e := by
  induction labels with
  | nil => exact ⟨0, by simp; omega⟩
  | cons i tail ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at single pair ⊢
    obtain ⟨k, kl, ku, rest⟩ := ih single.2 (fun j hj => (pair.2 j hj).2)
    have hi := single.1
    by_cases low : k < d i - 2*e
    · refine ⟨d i - 2*e, by omega, by omega, by omega, ?_⟩
      intro j hj
      have := pair.1.2 j hj
      have := rest j hj
      omega
    by_cases high : d i + 2*e < k
    · refine ⟨d i + 2*e, by omega, by omega, by omega, ?_⟩
      intro j hj
      have := (pair.2 j hj).1
      have := rest j hj
      omega
    exact ⟨k, kl, ku, by omega, rest⟩

theorem overlap (labels : List Nat) (a b : Nat → Int) (c e : Int) (hc : 0 ≤ c) (he : 0 ≤ e) :
    possible labels a b c e ↔
      (∀ i ∈ labels, -(2*c + 2*e) ≤ a i - b i ∧ a i - b i ≤ 2*c + 2*e) ∧
      (∀ i ∈ labels, ∀ j ∈ labels, (a i - b i) - (a j - b j) ≤ 4*e) := by
  constructor
  · rintro ⟨u,v,ul,uu,vl,vu,z,h⟩
    unfold fits at h
    constructor
    · intro i hi
      have := h i hi
      omega
    · intro i hi j hj
      have := h i hi
      have := h j hj
      omega
  · rintro ⟨single,pair⟩
    obtain ⟨k,kl,ku,h⟩ := shift (fun i => a i - b i) c e hc he labels single pair
    let u := if k ≥ 0 then -c else c
    let v := k + u
    have hu : -c ≤ u ∧ u ≤ c ∧ -c ≤ v ∧ v ≤ c := by
      unfold v u
      split <;> omega
    refine ⟨u,v,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,fun i => max (a i + u - e) (b i + v - e),?_⟩
    intro i hi
    have hk := h i hi
    dsimp [v, fits] at *
    omega

-- Repeated labels let the statement include a one-label obstruction.
theorem pairTest (labels : List Nat) (a b : Nat → Int) (c e : Int) (hc : 0 ≤ c) (he : 0 ≤ e) :
    possible labels a b c e ↔ ∀ i ∈ labels, ∀ j ∈ labels, possible [i,j] a b c e := by
  constructor
  · rintro ⟨u,v,ul,uu,vl,vu,z,h⟩ i hi j hj
    refine ⟨u,v,ul,uu,vl,vu,z,?_⟩
    intro k hk
    simp at hk
    rcases hk with rfl | rfl
    · exact h k hi
    · exact h k hj
  · intro h
    apply (overlap labels a b c e hc he).mpr
    constructor
    · intro i hi
      exact ((overlap [i,i] a b c e hc he).mp (h i hi i hi)).1 i (by simp)
    · intro i hi j hj
      exact ((overlap [i,j] a b c e hc he).mp (h i hi j hj)).2 i (by simp) j (by simp)

end SharedOffset
