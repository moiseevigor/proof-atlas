import SE2Conjugate.SeparatrixFlow

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- After centering the amplitude at its endpoint mean, the transverse
projection is the integral of a square. The cosine boundary term cancels. -/
theorem separatrix_projection_square {ε σ p T : ℝ} (he : ε^2=1) (hs : σ^2=1) :
    let A := fun t => separatrixAngle (p+t)
    let m := (A 0+A T)/2
    let f := separatrixFlow ε σ p
    let h := f T 2/2
    cos m*(ε*σ)*(f T 0*sin h-f T 1*cos h) =
      ∫ t in (0:ℝ)..T, sin (A t-m)^2 := by
  intro A m f h
  have a0 : A 0=separatrixAngle p := by simp [A]
  have angle (t : ℝ) : f t 2=σ*(A 0-A t) := by rw [a0];rfl
  let P := fun t => cos m*(ε*σ)*(f t 0*sin h-f t 1*cos h)+sin m*cos (A t-m)
  have slope (t : ℝ) : HasDerivAt P (sin (A t-m)^2) t := by
    have ode := hasDerivAt_pi.mp (separatrix_flow_solves he hs p t)
    have dx := ode (0 : Fin 6)
    have dy := ode (1 : Fin 6)
    change HasDerivAt (fun t => f t 0) (ε*tanh (p+t)*cos (f t 2)) t at dx
    change HasDerivAt (fun t => f t 1) (ε*tanh (p+t)*sin (f t 2)) t at dy
    have da : HasDerivAt A (cos (A t)) t := by
      rw [(separatrix_angle_trig (p+t)).2]
      simpa only [A,Function.comp_def,mul_one] using (separatrix_rates (p+t)).2.comp t ((hasDerivAt_id' t).const_add p)
    apply ((((dx.mul_const (sin h)).sub (dy.mul_const (cos h))).const_mul (cos m*(ε*σ))).add
      ((da.sub_const m).cos.const_mul (sin m))).congr_deriv
    have diff : h-f t 2=σ*(A t-m) := by dsimp [h,m];rw [angle T,angle t];ring
    have phase : cos (f t 2)*sin h-sin (f t 2)*cos h=σ*sin (A t-m) := by
      rw [show cos (f t 2)*sin h-sin (f t 2)*cos h=sin (h-f t 2) by rw [sin_sub];ring,diff]
      rcases sq_eq_one_iff.mp hs with H|H <;> rw [H] <;> simp only [one_mul,neg_mul,sin_neg]
    have circ : sin (A t)*cos m-cos (A t)*sin m=sin (A t-m) := (sin_sub ..).symm
    rw [←(separatrix_angle_trig (p+t)).1]
    change cos m*(ε*σ)*(ε*sin (A t)*cos (f t 2)*sin h-ε*sin (A t)*sin (f t 2)*cos h)+
      sin m*(-sin (A t-m)*cos (A t))=_
    rw [show ε*sin (A t)*cos (f t 2)*sin h-ε*sin (A t)*sin (f t 2)*cos h =
      ε*sin (A t)*(cos (f t 2)*sin h-sin (f t 2)*cos h) by ring,phase]
    linear_combination cos m*σ^2*sin (A t)*sin (A t-m)*he+
      cos m*sin (A t)*sin (A t-m)*hs+sin (A t-m)*circ
  have cont : Continuous A := by
    exact (continuous_iff_continuousAt.mpr fun x => (separatrix_rates x).2.continuousAt).comp (by fun_prop : Continuous (fun t : ℝ => p+t))
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => slope t) (((continuous_sin.comp (cont.sub continuous_const)).pow 2).intervalIntegrable 0 T)
  have equalCos : cos (A 0-m)=cos (A T-m) := by
    rw [show A 0-m= -(A T-m) by dsimp [m];ring,cos_neg]
  have x0 : f 0 0=0 := by simp [f,separatrixFlow]
  have y0 : f 0 1=0 := by simp [f,separatrixFlow]
  rw [integral]
  dsimp only [P];rw [x0,y0,equalCos];ring

end JacobiConcrete.Winding
