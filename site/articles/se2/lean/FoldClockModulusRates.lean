import SE2Conjugate.AngularSliceResidual
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder
/-- The incomplete integral boundary term is precisely the difference
between the scaled modulus derivatives of the clock and the drift. -/
theorem fold_clock_modulus_rates (n : ℕ) {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (a : ℝ) :
    ∃ r : ℝ, HasDerivAt (fun x => periodDrift n x a) r k ∧
      HasDerivAt (fun x => 2*x*(2*n*K x+firstIntegral x a))
        (2/k*(r+k*(sin a*cos a/speed k a))) k := by
  have f (t : ℝ) := hasDerivAt_firstIntegral_modulus k t hk.1 hk.2
  have e (t : ℝ) := hasDerivAt_secondIntegral_modulus k t hk.1 hk.2
  have calcRate (t : ℝ) : firstModulusPrimitive k t-secondModulusPrimitive k t+k*boundaryTerm k t =
      k*(firstIntegral k t+k*firstModulusPrimitive k t) := by
    unfold firstModulusPrimitive secondModulusPrimitive
    field_simp [hk.1.ne',show 1-k^2≠0 by nlinarith [hk.1,hk.2]]; ring
  have Q := (((f (π/2)).sub (e (π/2))).const_mul (2*(n:ℝ))).add ((f a).sub (e a))
  refine ⟨_,Q,?_⟩
  apply (((hasDerivAt_id' k).const_mul 2).mul (((f (π/2)).const_mul (2*(n:ℝ))).add (f a))).congr_deriv
  have quarter := calcRate (π/2)
  simp only [boundaryTerm,cos_pi_div_two,mul_zero,zero_div,add_zero] at quarter
  have angle := calcRate a
  change _ = 2/k*(_+k*boundaryTerm k a)
  change 2*1*(2*(n:ℝ)*firstIntegral k (π/2)+firstIntegral k a)+2*k*_=_
  field_simp [hk.1.ne']
  linear_combination -(2*(n:ℝ))*quarter - angle
end JacobiConcrete.HalfTurn
