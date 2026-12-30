import SE2Conjugate.ComplementDriftRoot
import SE2Conjugate.CompleteQuarterLimit

noncomputable section
namespace SE2Inverse.ComplementDrift
open Real Set PairOrder

theorem complementary_modulus_unique (n : ℕ) {r L : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hL : 0<L) :
    ∃! m, m ∈ Ioo r 1 ∧ sqrt (m-r) *
      (2*((n:ℝ)+1)*arcDrift (sqrt m) (π/2) -
        arcDrift (sqrt m) (arcsin (sqrt (r/m)))) = L :=
  complementary_modulus_of_limit complete_quarter_limit n hr hL

end SE2Inverse.ComplementDrift
