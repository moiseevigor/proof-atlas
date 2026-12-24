
namespace RunSensitivity

def missed (e u : Int) (line : Nat) : List Int → List Nat
  | [] => []
  | r :: rs =>
    let tail := missed e u (line + 1) rs
    if r - e ≤ u ∧ u ≤ r + e then tail else line :: tail

def candidates (rs : List Int) (c e : Int) : List Int :=
  -c :: rs.map (fun r => r - e)

-- Move left until a retained row or the calibration bound is tight.
theorem endpoint (rs : List Int) (c e u : Int) (hl : -c ≤ u) :
    ∃ v ∈ candidates rs c e, -c ≤ v ∧ v ≤ u ∧
      ∀ r ∈ rs, r - e ≤ u ∧ u ≤ r + e → r - e ≤ v ∧ v ≤ r + e := by
  induction rs with
  | nil => exact ⟨-c, by simp [candidates], by omega, hl, by simp⟩
  | cons r rs ih =>
    obtain ⟨v,hv,lo,hi,h⟩ := ih
    by_cases tight : r - e ≤ u ∧ u ≤ r + e ∧ v < r - e
    · refine ⟨r-e, by simp [candidates], by omega, by omega, ?_⟩
      intro x hx a
      rcases List.mem_cons.mp hx with rfl | tail
      · omega
      · have := h x tail a
        omega
    · refine ⟨v, ?_, lo, hi, ?_⟩
      · simp only [candidates, List.map_cons, List.mem_cons] at hv ⊢
        exact hv.elim Or.inl (fun t => Or.inr (Or.inr t))
      · intro x hx a
        rcases List.mem_cons.mp hx with rfl | tail
        · omega
        · exact h x tail a

theorem fewer (rs : List Int) (e u v : Int) (line : Nat)
    (h : ∀ r ∈ rs, r - e ≤ u ∧ u ≤ r + e → r - e ≤ v ∧ v ≤ r + e) :
    (missed e v line rs).Sublist (missed e u line rs) := by
  induction rs generalizing line with
  | nil => exact .slnil
  | cons r rs ih =>
    have tail := ih (line+1) (fun x hx => h x (by simp [hx]))
    have head := h r (by simp)
    simp only [missed]
    split <;> split
    · exact tail
    · exact .cons _ tail
    · omega
    · exact .cons_cons _ tail

def valid (k : Nat) (options : List (List Nat)) (xs : List Nat) : Prop :=
  k ≤ xs.length ∧ (xs.length = k → xs ∈ options)

instance (k : Nat) (options : List (List Nat)) (xs : List Nat) : Decidable (valid k options xs) := by
  unfold valid
  infer_instance

theorem complete (rs : List Int) (c e : Int) (k : Nat) (options : List (List Nat))
    (checked : ∀ v ∈ candidates rs c e, -c ≤ v → v ≤ c → valid k options (missed e v 2 rs))
    (u : Int) (hl : -c ≤ u) (hu : u ≤ c) :
    valid k options (missed e u 2 rs) := by
  obtain ⟨v,hv,lo,hi,h⟩ := endpoint rs c e u hl
  obtain ⟨bound,mem⟩ := checked v hv lo (by omega)
  have sub := fewer rs e u v 2 h
  have := sub.length_le
  refine ⟨by omega, ?_⟩
  intro eq
  rw [← sub.eq_of_length (by omega)]
  exact mem (by omega)

end RunSensitivity
