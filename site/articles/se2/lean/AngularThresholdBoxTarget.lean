import SE2Conjugate.AngularThresholdResidualValue
import SE2Conjugate.AngularCertificateBox
import SE2Conjugate.AngularThresholdRectangle

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- The two positive-sign rectified target coordinates evaluated by the
local interval certificate, in exactly its ξ,ζ chart. -/
def thresholdBoxTarget (x : ℝ×ℝ) : ℝ×ℝ :=
  let gap := 16/25*exp (-x.1)
  let m := 1-gap
  let L2 := m-9/25
  let L := sqrt L2
  let v := π/2*x.2
  let r := 9/25+L2*sin v^2
  let d := sqrt (1-r)
  let q := periodDrift 1 (sqrt m) (arctan (sqrt r/(L*cos v)))
  let D := sqrt (gap+9/16*m*(1/r-1))
  let A := 5/4*L2*sin v*cos v/sqrt r
  let C := 5/4*L*sin v*d
  (q*D/d,(A*q+C)/d)

/-- Recover both physical endpoint numerators from the affine residual
at b=0 and b=1. This also fixes the common denominator and scale. -/
theorem threshold_box_target_identity {x : ℝ×ℝ} (mem : x∈thresholdRectangle) :
    let p := thresholdSource x
    let k := sqrt p.1
    let a := p.2
    let z := sliceZ k a (3/4)
    thresholdBoxTarget x = (periodDrift 1 k a*sqrt (1-k^2*z^2)/speed k a,
      slopeDen 1 k a (3/4)/speed k a) := by
  intro p k a z
  let m := p.1
  let v := π/2*x.2
  let L := sqrt (m-9/25)
  let r := 9/25+(m-9/25)*sin v^2
  have phys := threshold_rectangle_admissible mem
  obtain ⟨hk,ha,_⟩ := angular_domain_bounds (by norm_num : (0:ℝ)<3/4) phys
  have mp : 0 < m := sqrt_pos.mp hk.1
  have ml : 9/25 < m := by have t := phys.1; norm_num at t; exact t
  have ls : L^2=m-9/25 := sq_sqrt (sub_nonneg.mpr ml.le)
  have ah : a=arcsin (sqrt (r/m)) := rfl
  have atp := ha.2
  change a<π/2 at atp
  rw [ah] at atp
  have root := arcsin_lt_pi_div_two.mp atp
  have rp : 0 ≤ r := by dsimp [r]; positivity
  have relation : (k*sin a)^2=r := by
    rw [ah,sin_arcsin (by linarith [sqrt_nonneg (r/m)]) root.le,mul_pow,
      sq_sqrt mp.le,sq_sqrt (div_nonneg rp mp.le),mul_div_cancel₀ _ mp.ne']
  have zm : x.2∈Ioo (0:ℝ) 1 := by
    obtain ⟨_,⟨yl,yh⟩⟩ := mem
    change 91943/100000 ≤ x.2 at yl; change x.2 ≤ 919431/1000000 at yh
    constructor <;> linarith
  have speedId := (certificate_factors phys).2.2.2.2.1
  change speed k a=sqrt (1-(k*sin a)^2) at speedId
  rw [relation] at speedId
  let q := periodDrift 1 k (arctan (sqrt r/(L*cos v)))
  let D := sqrt (1-m+9/16*m*(1/r-1))
  let A := 5/4*(m-9/25)*sin v*cos v/sqrt r
  let C := 5/4*L*sin v*sqrt (1-r)
  have values (b : ℝ) : q*(D-b*A)-b*C = periodDrift 1 k a*sqrt (1-k^2*z^2)-b*slopeDen 1 k a (3/4) := by
    have e := (certificate_box_identity (b:=b) phys zm relation).symm.trans (threshold_residual_value phys b)
    change (let u := 9/25+L^2*sin v^2; periodDrift 1 k (arctan (sqrt u/(L*cos v))) *
      (sqrt (1-m+9/16*m*(1/u-1))-b*(5/4*L^2*sin v*cos v/sqrt u))-b*(5/4*L*sin v*sqrt (1-u))) = _ at e
    rw [ls] at e
    exact e
  have zero := values 0
  have one := values 1
  have id : 16/25*exp (-x.1)=1-m := by dsimp [m,p,thresholdSource]; ring
  change (q*sqrt (16/25*exp (-x.1)+9/16*m*(1/r-1))/sqrt (1-r),(A*q+C)/sqrt (1-r))=_
  rw [id,←speedId]
  apply Prod.ext
  · exact congrArg (fun t : ℝ => t/speed k a) (by change q*D=_; linarith only [zero])
  · exact congrArg (fun t : ℝ => t/speed k a) (by change A*q+C=_; linarith only [zero,one])
end JacobiConcrete.HalfTurn
