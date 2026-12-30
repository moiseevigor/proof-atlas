import SE2Conjugate.AngularCertificateFactors
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- At every admissible source, the sign test used by the rational-box
cover is equivalent to a strict lower bound on its angular slope. -/
theorem certificate_residual_iff {m a : ℝ} (mem : (m,a)∈angularDomain (3/4)) (b : ℝ) :
    let k := sqrt m
    let r := (k*sin a)^2
    let q := periodDrift 1 k a
    let D := sqrt (1-m+9/16*m*(1/r-1))
    let A := 5/4*sqrt (r-9/25)*sqrt (m-r)/sqrt r
    let C := 5/4*sqrt (r-9/25)*sqrt (1-r)
    0<q*(D-b*A)-b*C ↔ b<angularSlope 1 k a (3/4) := by
  intro k r q D A C
  let z := sliceZ k a (3/4)
  obtain ⟨_,_,root,comp,speedId,zId,DId⟩ := certificate_factors mem
  change sqrt r=k*sin a at root
  change z=5/4*sqrt (r-9/25)/sqrt r at zId
  change speed k a=sqrt (1-r) at speedId
  have K : k^2=m := sq_sqrt (by have := mem.1;norm_num at this;linarith)
  have den := (angular_residual_identity (b:=b) (by norm_num : (0:ℝ)<3/4) mem 1).1
  have hk := (angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem).1
  have sp : 0<sqrt r := by rw [root];exact mul_pos hk.1 (sin_pos_of_pos_of_lt_pi (angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem).2.1.1 (by linarith [(angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem).2.1.2,pi_pos]))
  have aEq : A=k*z*cos a := by
    change 5/4*sqrt (r-9/25)*sqrt (m-r)/sqrt r=_
    rw [comp,show z=_ from zId];ring
  have cEq : C=k*z*speed k a*sin a := by
    change 5/4*sqrt (r-9/25)*sqrt (1-r)=_
    rw [←speedId,show z=_ from zId]
    calc
      _ = (5/4*sqrt (r-9/25)/sqrt r*sqrt r)*speed k a := by rw [div_mul_cancel₀ _ sp.ne']
      _ = _ := by nth_rw 2 [root];ring
  have dEq : D=sqrt (1-k^2*z^2) := by rw [K];exact DId.symm
  change _ ↔ b<sqrt (1-k^2*z^2)*q/slopeDen 1 k a (3/4)
  rw [lt_div_iff₀ den]
  change _ ↔ b*(k*z*(cos a*q+speed k a*sin a))<_
  rw [aEq,cEq,dEq];constructor <;> intro H <;> linarith only [H]

end JacobiConcrete.HalfTurn
