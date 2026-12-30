import SE2Conjugate.SignedLevelModel
import SE2Conjugate.AcuteUnique
import SE2Conjugate.ComplementDriftRange

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

theorem signed_parameter_root (long : Bool) (n : ℕ) (period : long=true ∨ 0<n)
    (p : ℝ×ℝ) (hp : admissible p) :
    ∃! m, m∈Ioo p.1 1 ∧ scalarLevel long n p.1 m=p.2 := by
  cases long with
  | false =>
    exact AcuteDrift.acute_modulus_unique n (period.resolve_left (by decide)) hp.1 hp.2
  | true =>
    have B := ComplementDrift.complementary_range_of_quarter_limit
      ComplementDrift.complete_quarter_limit n hp.1
    obtain ⟨m,hm,eqn⟩ := B.surjOn (show p.2∈Ioi 0 from hp.2)
    exact ⟨m,⟨hm,eqn⟩,fun y hy => B.injOn hy.1 hm (hy.2.trans eqn.symm)⟩

end SE2Inverse.SignedBranch
