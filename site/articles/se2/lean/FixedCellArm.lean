import SE2Conjugate.FixedCellImplicit
import SE2Conjugate.RayCutLimit

noncomputable section
namespace SE2Inverse.RayProfile
open Real Set Filter JacobiConcrete JacobiConcrete.Seam Boundary
open scoped Topology

/-- At the signed endpoint x=P-Q the derivative simplifies to -2PQ/x. -/
theorem signed_cut_modulus_slope {a b u v : ℝ} (hu : u^2=1) (hv : v^2=1)
    (nx : u*cos a-v*cos b≠0) :
    modulusSlope (sin a^2) (sin b^2) (u*cos a-v*cos b)=
      -2*(u*cos a)*(v*cos b)/(u*cos a-v*cos b) := by
  let P := u*cos a
  let Q := v*cos b
  have pq : sin b^2-sin a^2=(P-Q)*(P+Q) := by
    dsimp [P,Q];nlinarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,
      congrArg (fun z => z*cos a^2) hu,congrArg (fun z => z*cos b^2) hv]
  change modulusSlope _ _ (P-Q)= -2*P*Q/(P-Q)
  unfold modulusSlope
  rw [pq];field_simp [show P-Q≠0 from nx];ring

/-- For positive radius and shifted cell level the regular equation
forces the modulus to be physical and recovers the original level equation. -/
theorem arm_equation_iff {a b u v j z s : ℝ} (positive : 0<j) (sp : 0<s) (chart : |z*s|<1) :
    let p : ℝ×ℝ := (z,s)
    let m := localModulus a b p
    armEquation a b u v j p=0 ↔
      m<1 ∧ j*cellDrift m=sqrt (1-(z*s)^2)/s+armCorrection a b u v p := by
  intro p m
  let A := sqrt (1-(z*s)^2)
  have ap : 0<A := sqrt_pos.2 (by nlinarith [sq_abs (z*s),mul_pos (sub_pos.mpr chart) (show 0<1+|z*s| by positivity)])
  have h : 0<2*j*s/A := by positivity
  change cellCoordinate m-expNegInvGlue (2*j*s/A)*exp (-armCorrection a b u v p/(2*j))=0 ↔ _
  rw [sub_eq_zero,expNegInvGlue,if_neg (not_le.mpr h),←exp_add]
  constructor
  · intro e
    have low : m<1 := by
      by_contra! hh
      rw [cellCoordinate,if_neg hh.not_gt] at e
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (exp_pos _).le).not_gt (e ▸ exp_pos _)
    refine ⟨low,?_⟩
    rw [cellCoordinate,if_pos low,Real.exp_injective.eq_iff] at e
    change j*cellDrift m=A/s+_
    field_simp [sp.ne',positive.ne',ap.ne'] at e ⊢
    linarith only [e]
  · rintro ⟨low,eq⟩
    rw [cellCoordinate,if_pos low,Real.exp_injective.eq_iff]
    change j*cellDrift m=A/s+_ at eq
    field_simp [sp.ne',positive.ne',ap.ne'] at eq ⊢
    linarith only [eq]

/-- At a physical ray trial with the indicated arm signs, the regularized
equation at inverse radius is equivalent to hitting the fixed cell. -/
theorem physical_arm_equation {a b u v c R z : ℝ} {n : ℕ} (jpos : 0<(n:ℝ)+c)
    (rp : 0<R) (inside : |z|<R) (nz : z≠0)
    (pa : movingAngle a R z∈Ioo (-(π/2)) (π/2)) (head : |a-b|<π) :
    let t := trial a b R z
    ∀ (h : t.Admissible), t.f≠0 → t.g≠0 → cosineSign t.f=u → cosineSign t.g=v →
    Trial.tailCoefficient t.f t.g t.θ=c →
    (armEquation a b u v (n+c) (z,1/R)=0 ↔ t.physicalLevel h=n) := by
  intro t h f g F G C
  have small : |z*(1/R)|<1 := by rw [←mul_div_assoc,mul_one,abs_div,abs_of_pos rp,div_lt_one rp];exact inside
  refine (arm_equation_iff (a:=a) (b:=b) (u:=u) (v:=v) jpos (one_div_pos.mpr rp) small).trans ?_
  have coords := ray_trial_coordinates (b:=b) rp inside nz pa
  have m : t.m=localModulus a b (z,1/R) := by
    simpa [localModulus,localAngle,movingModulus,movingAngle,one_div,←div_eq_mul_inv] using coords.2.2
  have ang : arctan t.z=movingAngle a R z := arctan_tan pa.1 pa.2
  have S : t.z/t.h=sin (movingAngle a R z) := ang ▸ (sin_arctan t.z).symm
  have V : t.D/t.h=sin (movingAngle b R z) := by
    have phase : movingAngle b R z=movingAngle a R z-t.θ := by dsimp [t,trial,movingAngle];ring
    rw [phase,←ang,sin_sub,sin_arctan,cos_arctan];unfold Trial.D Trial.h;ring
  have level := t.physical_tail_formula h head f g
  rw [S,V,F,G,C] at level
  rw [←m,and_iff_right h.2.2.2.2,level]
  have drift := t.residual_range h
  rw [sub_eq_iff_eq_add,div_eq_iff (drift.1.trans drift.2).ne']
  have A : sqrt (1-(z*(1/R))^2)/(1/R)=t.A := by
    rw [show t.A=_ from coords.2.1,show z*(1/R)=z/R by ring,div_div_eq_mul_div];ring
  rw [A]
  unfold armCorrection
  rw [←m]
  simp only [localAngle,movingAngle,one_div,←div_eq_mul_inv]
  constructor <;> intro eq <;> linarith only [eq]

end SE2Inverse.RayProfile
