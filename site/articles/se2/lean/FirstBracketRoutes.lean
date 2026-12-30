import SE2Conjugate.BeforeFirst
import SE2Conjugate.FoldedDeterminant

namespace AtlasRoots

/-- The folded route at cell zero, with the statement of JacobiFull.exact_first_time. -/
theorem first_via_fold (J : JacobiFull) (ψ : ℝ) :
    ∃! p, p ∈ Set.Icc J.p0 J.p1 ∧ J.J2 (ψ + p) p = 0 :=
  (J.leftBracket 0).exact_time_via_fold ψ

#print axioms first_via_fold
#print axioms JacobiFull.exact_first_time

end AtlasRoots
