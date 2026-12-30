import SE2Conjugate.HamiltonianFlow
import SE2Conjugate.RotationLength

noncomputable section
namespace JacobiConcrete.PathReversal
open Real Set

/-- Left translate by the inverse terminal pose, and reverse all body momenta. -/
def fromTerminal (a z : State) : State :=
  ![cos (a 2)*(z 0-a 0)+sin (a 2)*(z 1-a 1),
    -sin (a 2)*(z 0-a 0)+cos (a 2)*(z 1-a 1),
    z 2-a 2,-z 3,-z 4,-z 5]

def reversePath (f : ℝ → State) (T s : ℝ) := fromTerminal (f T) (f (T-s))

theorem reverse_solves {f : ℝ → State} {T s : ℝ}
    (h : HasDerivAt f (hamiltonianField (f (T-s))) (T-s)) :
    HasDerivAt (reversePath f T) (hamiltonianField (reversePath f T s)) s := by
  let a := f T
  have time := (hasDerivAt_const s T).sub (hasDerivAt_id' s)
  have D (i : Fin 6) : HasDerivAt (fun v => f (T-v) i) (-hamiltonianField (f (T-s)) i) s := by
    have H := ((hasDerivAt_pi.mp h i).comp s time)
    simpa [Function.comp_def] using H
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply ((((D 0).sub_const (a 0)).const_mul (cos (a 2))).add
      (((D 1).sub_const (a 1)).const_mul (sin (a 2)))).congr_deriv
    simp [hamiltonianField,reversePath,fromTerminal,a,cos_sub]
    ring
  · apply ((((D 0).sub_const (a 0)).const_mul (-sin (a 2))).add
      (((D 1).sub_const (a 1)).const_mul (cos (a 2)))).congr_deriv
    simp [hamiltonianField,reversePath,fromTerminal,a,sin_sub]
    ring
  · exact (D 2).sub_const (a 2)
  · apply (D 3).neg.congr_deriv
    simp [hamiltonianField,reversePath,fromTerminal]
  · apply (D 4).neg.congr_deriv
    simp [hamiltonianField,reversePath,fromTerminal]
  · apply (D 5).neg.congr_deriv
    simp [hamiltonianField,reversePath,fromTerminal]

theorem reverse_endpoint (f : ℝ → State) (T : ℝ)
    (hx : f 0 0=0) (hy : f 0 1=0) (ht : f 0 2=0) :
    let a := f T
    let r := reversePath f T
    r 0 0=0 ∧ r 0 1=0 ∧ r 0 2=0 ∧
    r T 0= -(cos (a 2)*a 0+sin (a 2)*a 1) ∧
    r T 1= sin (a 2)*a 0-cos (a 2)*a 1 ∧ r T 2= -a 2 := by
  dsimp [reversePath,fromTerminal]
  simp [hx,hy,ht]
  constructor <;> ring

theorem reverse_twice (f : ℝ → State) (T : ℝ)
    (hx : f 0 0=0) (hy : f 0 1=0) (ht : f 0 2=0) :
    reversePath (reversePath f T) T = f := by
  funext s i
  fin_cases i <;> simp [reversePath,fromTerminal,hx,hy,ht]
  · linear_combination (f s 0)*(sin_sq_add_cos_sq (f T 2))
  · linear_combination (f s 1)*(sin_sq_add_cos_sq (f T 2))

theorem reverse_winding (f : ℝ → State) (T θ : ℝ) (n : ℤ)
    (start : f 0 2=0) (lift : f T 2=θ+2*π*n) :
    reversePath f T T 2 = -θ+2*π*(-n : ℤ) := by
  simp [reversePath,fromTerminal,start,lift]
  ring

/-- Cost preservation applies to control pairs independently of the Hamiltonian ODE. -/
theorem reversed_control_length (u ω : ℝ → ℝ) (T : ℝ) :
    (∫ s in (0:ℝ)..T, SE2Inverse.PureOrientation.controlSpeed
      (fun t => -u (T-t)) (fun t => -ω (T-t)) s) =
      ∫ s in (0:ℝ)..T, SE2Inverse.PureOrientation.controlSpeed u ω s := by
  have E (s : ℝ) : SE2Inverse.PureOrientation.controlSpeed
      (fun t => -u (T-t)) (fun t => -ω (T-t)) s =
      SE2Inverse.PureOrientation.controlSpeed u ω (T-s) := by
    simp [SE2Inverse.PureOrientation.controlSpeed]
  simp_rw [E]
  rw [intervalIntegral.integral_comp_sub_left]
  simp

end JacobiConcrete.PathReversal
