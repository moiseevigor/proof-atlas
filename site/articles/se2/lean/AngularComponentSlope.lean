import SE2Conjugate.AngularInversePhase

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set SE2Inverse.PairOrder

/-- The measured absolute slope agrees with the variational slope at
the recovered point whenever the transverse endpoint is nonzero. -/
theorem angular_component_slope {k a B U V w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) (π/2)) (n : ℕ) (nz : V≠0)
    (coord : (U,V,w)=(periodDrift n k a*speed k B/speed k a,
      k*abs (sin B)*(cos a*periodDrift n k a+speed k a*sin a)/speed k a,
      k*sin a*abs (cos B)/speed k a)) :
    (k^2,a)∈angularDomain w ∧ U/V=angularSlope n k a w := by
  obtain ⟨hu,rest⟩ := Prod.mk.inj coord
  obtain ⟨hv,hw⟩ := Prod.mk.inj rest
  have ds := (speed_pos k hk.1 hk.2 a).ne'
  have sn : sin B≠0 := by intro h;apply nz;simpa [h] using hv
  obtain ⟨mem,hz⟩ := angular_inverse_phase hk ha sn ((eq_div_iff ds).mp hw)
  refine ⟨mem,?_⟩
  change U/V=sqrt (1-k^2*sliceZ k a w^2)*periodDrift n k a/slopeDen n k a w
  rw [slopeDen,hz,sq_abs,hu,hv,div_div_div_cancel_right₀ ds,mul_comm (periodDrift n k a) _]
  rfl
end JacobiConcrete.HalfTurn
