import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import SE2Conjugate.PhysicalFold

noncomputable section
namespace JacobiConcrete.PhysicalFold
open Set FixedArgument FoldShear FoldPencil

/-- At fixed flight time the heading and reduced Jacobian have independent
differentials on the open first sheet. In particular every nonzero
heading-preserving variation crosses the reduced Jacobian level. -/
theorem fixed_time_transverse (ψ t : ℝ) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (root : reduced ψ t k = 0)
    (interior : halfTime t k ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (u w : ℝ)
    (heading_zero : deriv (fun z => heading z t k) ψ * u + deriv (heading ψ t) k * w = 0) :
    deriv (fun z => reduced z t k) ψ * u + deriv (reduced ψ t) k * w = 0 ↔
      u = 0 ∧ w = 0 := by
  let a := deriv (fun z => heading z t k) ψ
  let b := deriv (heading ψ t) k
  let c := deriv (fun z => reduced z t k) ψ
  let d := deriv (reduced ψ t) k
  change a*u + b*w = 0 at heading_zero
  change c*u + d*w = 0 ↔ _
  have sign := signed_first_sheet ψ t hk root interior
  have det : b*c-a*d ≠ 0 := right_ne_zero_of_mul (ne_of_gt sign)
  constructor
  · intro h
    constructor
    · apply (mul_eq_zero.mp (_ : (b*c-a*d)*u = 0)).resolve_left det
      linear_combination b*h - d*heading_zero
    · apply (mul_eq_zero.mp (_ : (b*c-a*d)*w = 0)).resolve_left det
      linear_combination c*heading_zero - a*h
  · rintro ⟨rfl,rfl⟩
    simp

end JacobiConcrete.PhysicalFold
