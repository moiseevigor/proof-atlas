import SE2Conjugate.DoubleFlipCircleData
import SE2Conjugate.PhysicalFlipRate

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real SE2Inverse.Trial.Chart

/-- Agreement with the regular fixed-target numerator on the physical
amplitude lifts, also when a signed endpoint cosine vanishes. -/
theorem circle_regular_numerator (z : ConePoint) (A : ℝ) :
    let k := sqrt z.2.1
    let l := lowerAngle z
    let r := upperAngle z
    let N := (A-coneResidual z)/coneLength z
    circleNumerator z A=regularLevelNumerator z.2.1 A
      (k*sin l) (k*cos l) (speed k l) (k*sin r) (k*cos r) (speed k r)
      (coneDeltaE z+4*N*Floquet.E k) := by
  dsimp only
  rw [←cone_level_argument]
  have alg (m l r c d v w B : ℝ) :
      2*m*(1-m)+c*d*(4*m-2-c^2-d^2)-2*(l*v)*(r*w)-A*(d*(l*v)-c*(r*w))-
      (c*d*A-(d*(l*v)-c*(r*w)))*B=regularLevelNumerator m A l c v r d w B := by
    unfold regularLevelNumerator
    ring
  exact alg _ _ _ _ _ _ _ _

end DoubleFlip
