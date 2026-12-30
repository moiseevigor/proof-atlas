import SE2Conjugate.AngularCertificateEnclosure
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- This is the residual in exactly the interior coordinates used by the
box evaluator. Both arguments of its amplitude atan2 are positive. -/
def boxResidual (m ζ b : ℝ) :=
  let v := π/2*ζ
  let L := sqrt (m-9/25)
  let r := 9/25+L^2*sin v^2
  let a := arctan (sqrt r/(L*cos v))
  let q := periodDrift 1 (sqrt m) a
  let D := sqrt (1-m+9/16*m*(1/r-1))
  let A := 5/4*L^2*sin v*cos v/sqrt r
  let C := 5/4*L*sin v*sqrt (1-r)
  q*(D-b*A)-b*C

theorem certificate_box_identity {m a ζ b : ℝ} (mem : (m,a)∈angularDomain (3/4))
    (zm : ζ∈Ioo (0:ℝ) 1) (chart : (sqrt m*sin a)^2=9/25+(m-9/25)*sin (π/2*ζ)^2) :
    certificateResidual m a b=boxResidual m ζ b := by
  let v := π/2*ζ
  let L := sqrt (m-9/25)
  let r := (sqrt m*sin a)^2
  obtain ⟨floor,top,root,comp,_⟩ := certificate_factors mem
  change 9/25<r at floor
  change r<m at top
  have lp : 0<L := sqrt_pos.mpr (sub_pos.mpr (floor.trans top))
  have Lsq : L^2=m-9/25 := sq_sqrt (sub_pos.mpr (floor.trans top)).le
  have vp : 0<v := mul_pos (by linarith [pi_pos]) zm.1
  have vt : v<π/2 := mul_lt_of_lt_one_right (by linarith [pi_pos]) zm.2
  have sinp := sin_pos_of_pos_of_lt_pi vp (by linarith [vt,pi_pos])
  have cosp := cos_pos_of_mem_Ioo (show v∈Ioo (-(π/2)) (π/2) from ⟨by linarith [vp,pi_pos],vt⟩)
  have rel : r=9/25+L^2*sin v^2 := by rw [Lsq];exact chart
  have S : sqrt (r-9/25)=L*sin v := by
    rw [rel,add_sub_cancel_left,←mul_pow,sqrt_sq (mul_pos lp sinp).le]
  have C : sqrt (m-r)=L*cos v := by
    have H : m-r=(L*cos v)^2 := by
      rw [rel,mul_pow];nlinarith only [Lsq,congrArg (fun x : ℝ => L^2*x) (sin_sq_add_cos_sq v)]
    rw [H,sqrt_sq (mul_pos lp cosp).le]
  have ha := (angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem).2.1
  have kp := (angular_domain_bounds (by norm_num : (0:ℝ)<3/4) mem).1.1
  have angle : arctan (sqrt r/(L*cos v))=a := by
    rw [←C,root,comp,mul_div_mul_left _ _ kp.ne',←tan_eq_sin_div_cos]
    exact arctan_tan (by linarith [ha.1,pi_pos]) ha.2
  unfold boxResidual
  change certificateResidual m a b=periodDrift 1 (sqrt m) (arctan (sqrt (9/25+L^2*sin v^2)/(L*cos v))) *
    (sqrt (1-m+9/16*m*(1/(9/25+L^2*sin v^2)-1))-b*(5/4*L^2*sin v*cos v/sqrt (9/25+L^2*sin v^2))) -
    b*(5/4*L*sin v*sqrt (1-(9/25+L^2*sin v^2)))
  rw [←rel,angle]
  unfold certificateResidual
  change periodDrift 1 (sqrt m) a*(_-b*(5/4*sqrt (r-9/25)*sqrt (m-r)/sqrt r))-b*(5/4*sqrt (r-9/25)*sqrt (1-r))=_
  rw [S,C];ring

/-- Only three external numerical checks are needed. The bounded strip
test is expressed solely in its evaluator coordinates. -/
theorem certificate_enclosure_of_box_checks
    (upper : angularSlope 1 (sqrt certificateWitness.1) certificateWitness.2 (3/4)<705550413483143/10^15)
    (tail : 705551/1000000/(3/4-705551/1000000)<2*arcDrift (sqrt cutoffModulus) (π/2))
    (cover : ∀ ξ ∈ Ioo (0:ℝ) 16, ∀ ζ ∈ Ioo (0:ℝ) 1,
      0<boxResidual (1-16/25*exp (-ξ)) ζ (70555041348314/10^14)) :
    70555041348314/10^14<angularThreshold 1 (3/4) ∧ angularThreshold 1 (3/4)<705550413483143/10^15 := by
  apply certificate_enclosure_of_checks upper tail
  intro m a ξ ζ mem xm zm chart r
  rw [certificate_box_identity mem zm r,chart]
  exact cover ξ xm ζ zm
end JacobiConcrete.HalfTurn
