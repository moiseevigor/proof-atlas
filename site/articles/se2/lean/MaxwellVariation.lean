import SE2Conjugate.MaxwellRadius
import SE2Conjugate.ProjectionColumns

noncomputable section
namespace JacobiConcrete
open Set Real

def maxwellConstraint (k A : ℝ) :=
  firstIntegral k A-secondIntegral k A+speed k A*(sin A/cos A)

def maxwellScale (k A : ℝ) := -sqrt (1-k^2)*(sin A/cos A)

/-- At a Maxwell root the fixed-amplitude modulus derivative simplifies to
k p/(1-k²). The boundary term cancels against the derivative of dn. -/
theorem maxwell_constraint_k {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hc : cos A≠0)
    (root : maxwellConstraint k A=0) :
    HasDerivAt (fun z => maxwellConstraint z A) (k*firstIntegral k A/(1-k^2)) k := by
  let d := speed k A
  let s := sin A
  let c := cos A
  let e := secondIntegral k A
  let p := firstIntegral k A
  let m := k^2
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have nd : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have Qx := (hasDerivAt_firstIntegral_modulus k A hk.1 hk.2).sub (hasDerivAt_secondIntegral_modulus k A hk.1 hk.2)
  have dq : HasDerivAt (fun z => firstIntegral z A-secondIntegral z A) (k*(e-s*c/d)/(1-k^2)) k := by
    apply Qx.congr_deriv
    dsimp [firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,e,s,c,d]
    field_simp [hk.1.ne',delta.ne',show speed k A≠0 from nd]; ring
  apply (dq.add ((hasDerivAt_speed_modulus k A hk.1 hk.2).mul_const (s/c))).congr_deriv
  change k*(e-s*c/d)/(1-m)+(-k*s^2/d)*(s/c)=k*p/(1-m)
  change p-e+d*(s/c)=0 at root
  have nc : c≠0 := hc
  field_simp [nc] at root
  have den : 1-m≠0 := delta.ne'
  field_simp [den,nd,nc]
  have speed : d^2=1-m*s^2 := speed_sq k A hk.1 hk.2
  have circle : s^2+c^2=1 := sin_sq_add_cos_sq A
  linear_combination -k*d*root + k*s*speed - k*s*circle

/-- At fixed modulus the signed Maxwell quotient has strictly positive slope. -/
theorem maxwell_constraint_A {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hc : cos A≠0) :
    HasDerivAt (maxwellConstraint k) (speed k A/(cos A)^2) A := by
  have q := (hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A)
  have d := hasDerivAt_speed_amplitude k A hk.1 hk.2
  have tan := (hasDerivAt_sin A).div (hasDerivAt_cos A) hc
  apply (q.add (d.mul tan)).congr_deriv
  let D := speed k A
  let s := sin A
  let c := cos A
  change (1/D-D)+((-k^2*s*c/D)*(s/c)+D*((c*c-s*(-s))/c^2))=D/c^2
  have nd : D≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have nc : c≠0 := hc
  field_simp [nd,nc]
  have speed : D^2=1-k^2*s^2 := speed_sq k A hk.1 hk.2
  have circle : s^2+c^2=1 := sin_sq_add_cos_sq A
  linear_combination -c^2*speed + D^2*circle

/-- The derivative of the positive scale along the implicit Maxwell branch.
The root equation cancels p−ε, leaving the incomplete second integral. -/
theorem maxwell_scale_derivative {k A : ℝ} {a : ℝ → ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hc : cos A≠0) (ha : a k=A) (root : maxwellConstraint k A=0)
    (implicitSlope : HasDerivAt a (-(k*firstIntegral k A*(cos A)^2)/((1-k^2)*speed k A)) k) :
    HasDerivAt (fun z => maxwellScale z (a z))
      (k*secondIntegral k A/(sqrt (1-k^2)*speed k A)) k := by
  let d := speed k A
  let b := sqrt (1-k^2)
  let c := cos A
  let s := sin A
  let p := firstIntegral k A
  let e := secondIntegral k A
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have bs : b^2=1-k^2 := sq_sqrt delta.le
  have nb : b≠0 := (sqrt_pos.mpr delta).ne'
  have nd : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have nc : c≠0 := hc
  change p-e+d*(s/c)=0 at root
  have dr := ((hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2)).sqrt delta.ne'
  have ang := (hasDerivAt_tan (ha ▸ hc)).comp k implicitSlope
  have H := dr.neg.mul ang
  refine (H.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => by simp [maxwellScale,tan_eq_sin_div_cos]))).congr_deriv ?_
  change -((0-2*k^(2-1)*1)/(2*b))*tan (a k) +
    (-b)*(1/(cos (a k))^2*(-(k*p*c^2)/((1-k^2)*d)))=k*e/(b*d)
  rw [ha,tan_eq_sin_div_cos,← bs]
  change _*(s/c)+(-b)*(1/c^2*(-(k*p*c^2)/(b^2*d)))=_
  field_simp [nb,nd,nc]
  field_simp [nc] at root
  first | linear_combination 2*k*b*root | linear_combination 2*k*root | linear_combination k*root

end JacobiConcrete
