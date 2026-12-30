import SE2Conjugate.SignedBranchChart

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set
open scoped ContDiff

/-- A single analytic graph on the signed scalar chart of the target line.
The modulus and reconstructed axial coordinate are both recorded. -/
theorem signed_graph_of_inverse {V w : ℝ} (hv : 1<V) (hw : 0<w)
    (long : Bool) (n : ℕ) (inverse : ∃ g : ℝ×ℝ → ℝ, ∀ p, admissible p →
      (g p∈Ioo p.1 1 ∧ scalarLevel long n p.1 (g p)=p.2) ∧ AnalyticAt ℝ g p)
    (roots : ∀ p : ℝ×ℝ, admissible p → ∃! m, m∈Ioo p.1 1 ∧ scalarLevel long n p.1 m=p.2) :
    ∃ M U : ℝ → ℝ, ∀ a, |a|<1 → a≠0 →
      M a∈Ioo (cutoff w a) 1 ∧ scalarLevel long n (cutoff w a) (M a)=required V w a ∧
      U a=axial V w a (M a) ∧ AnalyticAt ℝ M a ∧ AnalyticAt ℝ U a ∧
      ∀ m∈Ioo (cutoff w a) 1, scalarLevel long n (cutoff w a) m=required V w a → m=M a := by
  obtain ⟨g,G⟩ := inverse
  let inputs (a : ℝ) := (cutoff w a, required V w a)
  let M := g ∘ inputs
  refine ⟨M,fun a => axial V w a (M a),?_⟩
  intro a ha an
  have C := cutoff_bounds hw ha
  have B := branch_inputs hw hv ha an
  have hp : admissible (inputs a) := ⟨⟨C.1,C.2.1⟩,B.1⟩
  obtain ⟨root,A⟩ := G (inputs a) hp
  have analytic : AnalyticAt ℝ M a := A.comp B.2.analyticAt
  have pair : ContDiffAt ℝ ω (fun z => (z,M z)) a := contDiffAt_id.prodMk analytic.contDiffAt
  have ax := axial_analytic (V:=V) (m:=M a) hw ha an root.1
  have U := ax.analyticAt.comp (f:=fun z => (z,M z)) pair.analyticAt
  refine ⟨root.1,root.2,rfl,analytic,?_,?_⟩
  · exact U
  intro m hm eqn
  exact (roots (inputs a) hp).unique ⟨hm,eqn⟩ root

end SE2Inverse.SignedBranch
