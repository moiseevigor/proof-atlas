import SE2Conjugate.FloquetGeometry

noncomputable section
namespace DoubleFlip
open JacobiConcrete Real Set Filter
open scoped Topology

abbrev ConePoint := ℝ×(ℝ×ℝ)
def lowerAngle (z : ConePoint) := z.1-(π/2+z.2.2*z.1)
def upperAngle (z : ConePoint) := z.1+(π/2+z.2.2*z.1)
def coneDeltaE (z : ConePoint) :=
  secondIntegral (sqrt z.2.1) (upperAngle z)-secondIntegral (sqrt z.2.1) (lowerAngle z)
def coneResidual (z : ConePoint) :=
  firstIntegral (sqrt z.2.1) (upperAngle z)-firstIntegral (sqrt z.2.1) (lowerAngle z)-coneDeltaE z
def coneLength (z : ConePoint) := Floquet.length (sqrt z.2.1)
def coneBeta (z : ConePoint) := 4*Floquet.E (sqrt z.2.1)/coneLength z
def coneOffset (z : ConePoint) := coneDeltaE z-coneBeta z*coneResidual z
/-- The circle numerator in the manuscript, at physical drift A. -/
def circleNumerator (z : ConePoint) (A : ℝ) :=
  let m := z.2.1
  let k := sqrt m
  let u := lowerAngle z
  let v := upperAngle z
  let c := k*cos u
  let d := k*cos v
  let l := k*sin u*speed k u
  let r := k*sin v*speed k v
  let χ := c*d
  let γ := d*l-c*r
  let lam := 2*m*(1-m)+χ*(4*m-2-c^2-d^2)-2*l*r
  lam-A*γ-(χ*A-γ)*(coneBeta z*A+coneOffset z)

/-- The two amplitude integrals and the physical level give precisely the
elliptic argument W in the regular fixed-target numerator. -/
theorem cone_level_argument (z : ConePoint) (A : ℝ) :
    coneBeta z*A+coneOffset z=coneDeltaE z+
      4*((A-coneResidual z)/coneLength z)*Floquet.E (sqrt z.2.1) := by
  have alg (E L Q D : ℝ) : 4*E/L*A+(D-4*E/L*Q)=D+4*((A-Q)/L)*E := by
    calc
      _ = 4*E/L*(A-Q)+D := by rw [mul_sub]; ring
      _ = _ := by ring
  exact alg _ _ _ _

end DoubleFlip
