import SE2Conjugate.Addition
import SE2Conjugate.Endpoint
import SE2Conjugate.CellCount

noncomputable section
namespace JacobiCore.FoldMidpoint
open JacobiCore.Addition
variable (J : JacobiCore)

/-- Phase derivative at fixed half-time and modulus. -/
theorem phase_J2 (τ p : ℝ) :
    HasDerivAt (fun u => J.toJacobiFull.J2 u p)
      (2*J.s τ*J.c τ*J.d τ*(J.toJacobiData.α p-J.toJacobiData.β p)) τ := by
  apply ((((J.hs τ).pow 2).const_mul (J.toJacobiData.α p)).add
    (((J.hc τ).pow 2).const_mul (J.toJacobiData.β p))).congr_deriv
  ring

/-- On the zero sheet the addition denominator eliminates the midpoint phase,
without division by the coefficient difference. -/
theorem sheet_delta (τ p : ℝ) (zero : J.toJacobiFull.J2 τ p=0) :
    delta J τ p*(J.toJacobiData.α p-J.toJacobiData.β p)=
      J.toJacobiData.α p-J.d p^2*J.toJacobiData.β p := by
  change J.toJacobiData.α p*J.s τ^2+J.toJacobiData.β p*J.c τ^2=0 at zero
  rw [show J.c τ^2=1-J.s τ^2 by linarith [J.sc τ]] at zero
  unfold delta
  rw [J.sd p]
  linear_combination -(J.k^2*J.s p^2)*zero

def gamma (u : ℝ) := J.eps u-(1-J.k^2)*u

theorem gamma_increment (τ p : ℝ) :
    gamma J (τ+p)-gamma J (τ-p)=2*gamma J p-
      2*J.k^2*J.s τ^2*J.s p*J.c p*J.d p/delta J τ p := by
  unfold gamma
  linarith only [epsilon_midpoint J τ p]

theorem gamma_initial (τ p : ℝ) :
    gamma J (τ-p)=gamma J τ-gamma J p+J.k^2*J.s τ*J.s p*J.s (τ-p) := by
  unfold gamma
  have E := epsilon_addition J τ (-p)
  rw [epsilon_neg J p,J.s_neg p,←sub_eq_add_neg] at E
  linarith only [E]

/-- At fixed half-time the two endpoint rotation rates differ by an exact
Jacobi addition quotient. -/
theorem midpoint_heading_rate (τ p : ℝ) :
    HasDerivAt (fun u => J.toJacobiFull.rotationAngle (u-p)-J.toJacobiFull.rotationAngle (u+p))
      (2*J.k*J.s p*J.s τ*J.d p*J.d τ/delta J τ p) τ := by
  have H := ((J.toJacobiFull.hasDerivAt_rotationAngle (τ-p)).comp τ
    ((hasDerivAt_id τ).sub_const p)).sub ((J.toJacobiFull.hasDerivAt_rotationAngle (τ+p)).comp τ
    ((hasDerivAt_id τ).add_const p))
  apply H.congr_deriv
  change J.k*J.c (τ-p)*1-J.k*J.c (τ+p)*1=_
  rw [sub_eq_add_neg τ p,(addition J τ (-p)).2.1,(addition J τ p).2.1]
  unfold addC numC delta
  rw [J.s_neg p,(even_cd J p).1,(even_cd J p).2,neg_sq]
  have nz : 1-J.k^2*J.s τ^2*J.s p^2≠0 := (delta_pos J τ p).ne'
  field_simp [nz]
  ring

/-- The midpoint rate is the physical initial-phase derivative at fixed flight time. -/
theorem physical_heading_phase (ψ t : ℝ) :
    let p := t/(2*J.k)
    HasDerivAt (fun x => J.toJacobiFull.endpointTheta x t)
      (2*J.k*J.s p*J.s (ψ+p)*J.d p*J.d (ψ+p)/delta J (ψ+p) p) ψ := by
  intro p
  have H := (midpoint_heading_rate J (ψ+p) p).comp ψ ((hasDerivAt_id ψ).add_const p)
  have ht : t/J.toJacobiFull.k=p+p := by change t/J.k=t/(2*J.k)+t/(2*J.k); ring
  simpa [JacobiFull.endpointTheta,JacobiFull.terminalPhase,Function.comp_def,ht,add_assoc]
    using H

end JacobiCore.FoldMidpoint
