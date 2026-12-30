import SE2Conjugate.SignedGraphComposition
import SE2Conjugate.SignedAnalyticInverse

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set
open scoped ContDiff

theorem signed_line_graph {V w : ℝ} (hv : 1<V) (hw : 0<w)
    (long : Bool) (n : ℕ) (period : long=true ∨ 0<n) :
    ∃ M U : ℝ → ℝ, ∀ a, |a|<1 → a≠0 →
      M a∈Ioo (cutoff w a) 1 ∧ scalarLevel long n (cutoff w a) (M a)=required V w a ∧
      U a=axial V w a (M a) ∧ AnalyticAt ℝ M a ∧ AnalyticAt ℝ U a ∧
      ∀ m∈Ioo (cutoff w a) 1, scalarLevel long n (cutoff w a) m=required V w a → m=M a :=
  signed_graph_of_inverse hv hw long n (signed_analytic_inverse long n period)
    (signed_parameter_root long n period)

end SE2Inverse.SignedBranch
