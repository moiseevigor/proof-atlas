import SE2Conjugate.AcuteDriftRange
import SE2Conjugate.CompleteQuarterLimit

noncomputable section
namespace SE2Inverse.AcuteDrift
open Real Set PairOrder

theorem acute_modulus_unique (n : ℕ) (hn : 0<n) {r L : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hL : 0<L) :
    ∃! m, m ∈ Ioo r 1 ∧ sqrt (m-r) *
      (2*(n:ℝ)*arcDrift (sqrt m) (π/2) +
        arcDrift (sqrt m) (arcsin (sqrt (r/m)))) = L := by
  have B := acute_range_of_quarter_limit ComplementDrift.complete_quarter_limit n hn hr
  obtain ⟨m,hm,eqn⟩ := B.surjOn (show L ∈ Ioi 0 from hL)
  refine ⟨m,⟨hm,eqn⟩,?_⟩
  rintro p ⟨hp,he⟩
  exact B.injOn hp hm (he.trans eqn.symm)

end SE2Inverse.AcuteDrift
