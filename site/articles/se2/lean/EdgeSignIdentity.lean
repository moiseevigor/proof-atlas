import SE2Conjugate.MovingUpperEdge

noncomputable section
namespace SE2UpperEdge

/-- After normalizing the two factors of the endpoint constraint, their four
partial derivatives give the sign polynomial by a rational identity. -/
theorem normalized_edge_determinant {m r u : ℝ} (hr : 0<r) (rt : r<1) (hm : m<1) :
    let T := 1-r
    let B := 1+r^2*u^2
    let C := 1+r*u^2
    let D := 1+(1-m)*r^2*u^2
    let F := minusF m r u
    let N := F-r*B
    let aA := u*B*F/(C^2*D)
    let bA := -u*N/D
    let ak := m*r*u^2*T*N/(C^2*D)
    let bk := r*u^2*(1-m)*F/(T*D)
    (aA*C+B/C*bA+ak*bA-aA*bk)/B =
      r*u*F*G m r u/(T*C^2*B*D) := by
  intro T B C D F N aA bA ak bk
  have t : T≠0 := (sub_pos.mpr rt).ne'
  have b : B≠0 := by dsimp [B]; positivity
  have c : C≠0 := by dsimp [C]; positivity
  have d : D≠0 := by dsimp [D]; have := sub_pos.mpr hm; positivity
  dsimp only [aA,bA,ak,bk,N]
  field_simp [t,b,c,d]
  dsimp only [T,B,C,D,F,minusF,G]
  ring

/-- Eliminate the velocity of the endpoint from the constraint a*b=1.
Here ak and bk denote partial derivatives with respect to the modulus,
and aA and bA the amplitude derivatives. -/
theorem eliminate_endpoint_velocity {a b ak bk aA bA v w : ℝ}
    (h : (ak+aA*v)*b+a*(bk+bA*v)=0) :
    (a+w*(ak+aA*v))*(aA*b+a*bA) =
      a*(aA*b+a*bA+w*(ak*bA-aA*bk)) := by
  linear_combination w*aA*h

end SE2UpperEdge
