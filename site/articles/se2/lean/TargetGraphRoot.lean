import SE2Conjugate.TargetAxialInverse
import SE2Conjugate.TargetResidualIdentity
import SE2Conjugate.SignedModulusRoots

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set

theorem target_root_iff (long : Bool) (n : ℕ) {V w a u : ℝ} (hv : 1<V) (hw : 0<w)
    (ha : |a|<1) (an : a≠0) (hm : targetModulus V w a u∈Ioo (cutoff w a) 1) :
    targetResidual long n V w a u=0 ↔
      scalarLevel long n (cutoff w a) (targetModulus V w a u)=required V w a := by
  have E := weighted_residual_identity long n hv hw ha an hm
  unfold weightedResidual at E
  have nz := (sqrt_pos.mpr (sub_pos.mpr hm.1)).ne'
  constructor
  · intro h
    rw [h,mul_zero] at E
    linarith only [E]
  · intro h
    rw [h,sub_self] at E
    exact (mul_eq_zero.mp E).resolve_left nz

/-- At fixed a, there is exactly one positive admissible u solving the
original residual on every period with full positive drift range. -/
theorem target_root_unique (long : Bool) (n : ℕ) (period : long=true ∨ 0<n)
    {V w a : ℝ} (hv : 1<V) (hw : 0<w) (ha : |a|<1) (an : a≠0) :
    ∃! u, 0<u ∧ targetModulus V w a u∈Ioo (cutoff w a) 1 ∧ targetResidual long n V w a u=0 := by
  let p := (cutoff w a, required V w a)
  have C := cutoff_bounds hw ha
  have hp : admissible p := ⟨⟨C.1,C.2.1⟩,(branch_inputs hw hv ha an).1⟩
  obtain ⟨m,⟨hm,eqn⟩,unique⟩ := signed_parameter_root long n period p hp
  let u := axial V w a m
  have hu : 0<u := axial_positive hv hw ha an hm
  have M := (target_axial_inverse hv hw ha an hu hm).mpr rfl
  have dom : targetModulus V w a u∈Ioo (cutoff w a) 1 := M.symm ▸ hm
  refine ⟨u,⟨hu,dom,(target_root_iff long n hv hw ha an dom).mpr ?_⟩,?_⟩
  · rw [M]; exact eqn
  · rintro z ⟨pos,inside,root⟩
    have same := unique _ ⟨inside,(target_root_iff long n hv hw ha an inside).mp root⟩
    exact ((target_axial_inverse hv hw ha an pos hm).mp same).symm

end SE2Inverse.SignedBranch
