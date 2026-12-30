import SE2Conjugate.ZeroSeamRaw
import SE2Conjugate.ZeroSeamRotating

namespace JacobiConcrete.Winding
open Real Set

/-- On the seam the complete physical zero-winding count is equivalent
to excluding sources on the upper energy boundary. The oscillating source
already exists, and a boundary-energy source would be distinct from it. -/
theorem zero_seam_full_count_iff {V W : ℝ} (vne : V≠0) (wne : W≠0) :
    let S := physicalWindingSource (-2*V/(1+W^2)) (-2*W*V/(1+W^2)) (2*arctan W) 0
    (∃! v, S v) ↔ ¬ ∃ v, S v ∧ v 2^2=v 1^2 := by
  intro S
  obtain ⟨z,hz,only⟩ := zero_seam_unique_oscillating_physical vne wne
  constructor
  · intro one
    rintro ⟨v,hv,boundary⟩
    have same := one.unique hv hz.1
    rw [same] at boundary
    have strict := hz.2.2
    linarith
  · intro noBoundary
    refine ⟨z,hz.1,?_⟩
    intro v hv
    have range := zero_seam_energy_range vne wne hv
    have ne : v 2^2≠v 1^2 := fun eq => noBoundary ⟨v,hv,eq⟩
    exact only v ⟨hv,range.1,by rcases lt_or_gt_of_ne ne with h|h <;> linarith [range.2]⟩

end JacobiConcrete.Winding
