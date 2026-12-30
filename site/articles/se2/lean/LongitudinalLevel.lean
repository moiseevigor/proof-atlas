import SE2Conjugate.AmplitudeResidual

noncomputable section
namespace SE2Inverse.Trial
open Real Set JacobiConcrete

/-- At fixed heading, slope and transverse coordinate the forward arc
is independent of the longitudinal displacement, even at a cosine zero. -/
theorem residual_eq_of_transverse {I J : Trial} (hi : I.Admissible) (hj : J.Admissible)
    (heading : I.θ = J.θ) (slope : I.z = J.z) (across : I.B = J.B) :
    I.m = J.m ∧ I.residual hi = J.residual hj := by
  have hh : I.h = J.h := by simp only [h, slope]
  have hc : I.C = J.C := by
    unfold B at across
    rw [hh] at across
    exact (div_left_inj' J.h_pos.ne').mp across
  have hd : I.D = J.D := by simp only [D, slope, heading]
  have hm : I.m = J.m := by simp only [m, hc, hd, slope]
  have hf : I.f = J.f := by simp only [f, hc, hd, hh, slope]
  have hg : I.g = J.g := by simp only [g, hc, hd, hh, slope]
  obtain ⟨a,b,gap,ps,pc,qs,qc,res⟩ := I.residual_lifts hi
  rw [hm, slope, hh] at ps
  rw [hm, hf] at pc
  rw [hm, hd, hh] at qs
  rw [hm, hg] at qc
  exact ⟨hm, by rw [res, hm, J.residual_of_lifts hj gap ps pc qs qc]⟩

/-- The level is affine in the longitudinal displacement across the
whole admissible slice. Its slope is the reciprocal of one cell drift. -/
theorem physical_level_longitudinal_difference {I J : Trial} (hi : I.Admissible)
    (hj : J.Admissible) (heading : I.θ = J.θ) (slope : I.z = J.z) (across : I.B = J.B) :
    I.physicalLevel hi - J.physicalLevel hj = (I.A - J.A) / Seam.cellDrift J.m := by
  obtain ⟨hm,hr⟩ := residual_eq_of_transverse hi hj heading slope across
  simp only [physicalLevel, hm, hr]
  ring

end SE2Inverse.Trial
