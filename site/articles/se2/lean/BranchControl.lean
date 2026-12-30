import SE2Conjugate.FirstTimeAtlas

namespace AtlasBranches
open Set

-- The minus representative gives the chosen first root but is not in the
-- plus class at any interior p. This uses the already proved phase count.
theorem missing_minus (J : JacobiFull) (p : ℝ) (hp : p ∈ Ioo J.p0 J.p1) :
    let u := (J.leftBracket 0).u p
    J.firstRoot (-u-p) = p ∧
    ((-u-p : ℝ) : AddCircle (2*J.K)) ≠ ((u-p : ℝ) : AddCircle (2*J.K)) := by
  intro u
  have hc : p ∈ Icc J.p0 J.p1 := ⟨hp.1.le, hp.2.le⟩
  constructor
  · exact (J.first_branch_inverse _ _ hc).2 ⟨0, Or.inr (by simp [u])⟩
  · intro eq
    have count := J.first_phase_count hc
    rw [if_neg (not_or.mpr ⟨hp.1.ne', hp.2.ne⟩), J.first_phase_pair hc] at count
    change ({((u-p : ℝ) : AddCircle (2*J.K)), ((-u-p : ℝ) : AddCircle (2*J.K))} :
      Set (AddCircle (2*J.K))).ncard = 2 at count
    simp [eq] at count

-- Translating the circle by p preserves both coincidence and separation.
theorem translate (K u p : ℝ) :
    (((u-p : ℝ) : AddCircle (2*K)) = ((-u-p : ℝ) : AddCircle (2*K))) ↔
    ((u : ℝ) : AddCircle (2*K)) = ((-u : ℝ) : AddCircle (2*K)) := by
  rw [AddCircle.coe_sub, AddCircle.coe_sub, sub_left_inj]

#print axioms missing_minus
#print axioms translate
end AtlasBranches
