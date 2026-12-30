import SE2Conjugate.DoubleFlipQuadratic
import SE2Conjugate.DoubleFlipCircleData

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real Set Filter
open scoped Topology

def physicalCritical (z : ConePoint) :=
  criticalCoefficients z.2.1 z.2.2 (coneBeta z) (coneOffset z) z.1

theorem physical_critical_identity {m t : ℝ} (hm : 0<m) (ht : t≠0) (κ a : ℝ) :
    let z := (t,m,κ)
    let C := physicalCritical z
    circleNumerator z (a/t)/m=C 0+C 1*a+C 2*a^2 := by
  let k := sqrt m
  have sq : k^2=m := sq_sqrt hm.le
  let z : ConePoint := (t,m,κ)
  have l : sin (lowerAngle z)= -cos ((1-κ)*t) := by
    change sin (t-(π/2+κ*t))=_
    rw [show t-(π/2+κ*t)=(1-κ)*t-π/2 by ring,sin_sub_pi_div_two]
  have r : sin (upperAngle z)=cos ((1+κ)*t) := by
    change sin (t+(π/2+κ*t))=_
    rw [show t+(π/2+κ*t)=(1+κ)*t+π/2 by ring,sin_add_pi_div_two]
  have sl : k*sin (lowerAngle z)*speed k (lowerAngle z)=k*leftS m κ t := by
    unfold speed leftS sineSpeed; rw [l,sq,neg_sq]; ring
  have sr : k*sin (upperAngle z)*speed k (upperAngle z)=k*rightS m κ t := by
    unfold speed rightS sineSpeed; rw [r,sq]; ring
  have identity := critical_numerator_polynomial (k:=k) (sqrt_pos.mpr hm).ne' ht κ (coneBeta z) (coneOffset z) a
  dsimp only at identity
  rw [sq,←sl,←sr] at identity
  exact identity

end DoubleFlip
