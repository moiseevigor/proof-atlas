import SE2Conjugate.AngularThresholdBoxTarget
import SE2Conjugate.AngularSignedSource
import SE2Conjugate.HalfAnglePhysicalRadius

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

def thresholdBoxRadius (x : ℝ×ℝ) :=
  let T := thresholdBoxTarget x
  (8/5)*sqrt (T.1^2+T.2^2)

/-- Every rectangle point reconstructs an actual period-one endpoint at
the box radius for every prescribed sign triple. -/
theorem threshold_box_physical_source {x : ℝ×ℝ} (mem : x∈thresholdRectangle)
    {su sv sw : ℝ} (u2 : su^2=1) (v2 : sv^2=1) (w2 : sw^2=1) :
    let k := sqrt (thresholdSource x).1
    let T := thresholdBoxTarget x
    ∃ hk : k ∈ Ioo (0:ℝ) 1, ∃ ψ t : ℝ, let J := core k hk.1 hk.2
      0<t ∧ J.periodCount t=1 ∧ J.halfAngleTarget su ψ t=((su*T.1,sv*T.2),sw*(3/4)) ∧
      J.radius su ψ t=thresholdBoxRadius x := by
  intro k T
  let a := (thresholdSource x).2
  obtain ⟨hk,ha,dom⟩ := angular_domain_bounds (by norm_num : (0:ℝ)<3/4) (threshold_rectangle_admissible mem)
  let d := speed k a
  let h := (3/4)*d/(k*sin a)
  let z := sliceZ k a (3/4)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have zp : 0<z := (angular_denominator_bound hk ha (by norm_num) dom).1
  have circ : z^2+h^2=1 := by
    have H : z^2=1-h^2 := sq_sqrt (sqrt_pos.mp zp).le
    linarith
  have head : k*sin a*h=(3/4)*d := mul_div_cancel₀ _ (mul_pos hk.1 sp).ne'
  obtain ⟨ψ,t,time,per,target⟩ := angular_signed_source hk ha 1 u2 v2 w2 circ head
  let J := core k hk.1 hk.2
  have eq := threshold_box_target_identity mem
  have physical : J.halfAngleTarget su ψ t=((su*T.1,sv*T.2),sw*(3/4)) := by
    dsimp only [T]; rw [eq]; exact target
  exact ⟨hk,ψ,t,time,per,physical,J.half_angle_three_quarter_radius u2 v2 w2 physical⟩
end JacobiConcrete.HalfTurn
