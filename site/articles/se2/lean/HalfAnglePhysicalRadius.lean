import SE2Conjugate.HalfAngleAtlas
import SE2Conjugate.DisplacementBounds

noncomputable section
namespace JacobiCore
open Real

/-- The Euclidean displacement of the actual endpoint in half-angle
coordinates, valid for either orientation and any heading. -/
theorem half_angle_physical_radius (J : JacobiCore) (σ ψ t : ℝ) :
    let T := J.halfAngleTarget σ ψ t
    J.radius σ ψ t = 2*sqrt (T.1.1^2+T.1.2^2)/sqrt (1+T.2^2) := by
  intro T
  let X := J.toJacobiFull.endpointX σ ψ t
  let Y := J.toJacobiFull.endpointY σ ψ t
  let W := T.2
  have sq : 4*(T.1.1^2+T.1.2^2)=(X^2+Y^2)*(1+W^2) := by
    change 4*((-(Y-X*W)/2)^2+(-(X+Y*W)/2)^2)=_
    ring
  change sqrt (X^2+Y^2) = 2*sqrt (T.1.1^2+T.1.2^2)/sqrt (1+W^2)
  apply (eq_div_iff (sqrt_pos.2 (by positivity)).ne').mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [sq]

/-- At |W|=3/4 the physical radius is 8/5 times the length in (U,V);
all three independent sign choices drop out. -/
theorem half_angle_three_quarter_radius (J : JacobiCore) {σ ψ t U V su sv sw : ℝ}
    (hu : su^2=1) (hv : sv^2=1) (hw : sw^2=1)
    (target : J.halfAngleTarget σ ψ t=((su*U,sv*V),sw*(3/4))) :
    J.radius σ ψ t=(8/5)*sqrt (U^2+V^2) := by
  rw [J.half_angle_physical_radius,target]
  change 2*sqrt ((su*U)^2+(sv*V)^2)/sqrt (1+(sw*(3/4))^2)=_
  rw [mul_pow,mul_pow,mul_pow,hu,hv,hw,one_mul,one_mul,one_mul]
  have den : sqrt (1+(3/4:ℝ)^2)=5/4 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [den]; ring
end JacobiCore
