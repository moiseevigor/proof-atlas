import SE2Conjugate.DilationBranches

noncomputable section
namespace JacobiConcrete.HalfTurn
open Filter Set Real
open scoped Topology

/-- Admissibility is open in the inverse scale and offset about the
critical point, for each fixed selected sign. -/
theorem critical_admissible_neighborhood {U V w : ℝ} (hu : 0<U) (hv : 0<V) (hw : 0<w)
    (sector : w*V<U) (hm : targetThreshold U V w∈Ioo (0:ℝ) 1) (ε : ℝ) :
    let t := sqrt (w*V/U)
    ∀ᶠ p in 𝓝 ((0,t) : ℝ×ℝ), p.2∈Ioo (0:ℝ) 1 ∧ 0<V-ε*p.1*p.2 ∧
      dilationMu U (V-ε*p.1*p.2) w p.2∈Ioo (0:ℝ) 1 := by
  intro t
  let R := sqrt (U^2+V^2)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have pos := div_pos (mul_pos hw hv) hu
  have ht : 0<t := sqrt_pos.mpr pos
  have upper : t<1 := by
    have sq : t^2=w*V/U := sq_sqrt pos.le
    nlinarith [(div_lt_one hu).mpr sector]
  have th := (dilation_threshold_roots (div_pos hu rp) (div_pos hv rp) hw ht).2
  have coord : (V/R)*w/(U/R) = w*V/U := by field_simp
  rw [coord] at th
  have mm : dilationMu U V w t∈Ioo (0:ℝ) 1 := by
    have eqn : dilationMu U V w t=limitingModulus (U/R) (V/R) w t := (dilation_zero_scale hu hv ht).1
    rw [eqn,th.mpr rfl]
    exact hm
  let z := fun p : ℝ×ℝ => V-ε*p.1*p.2
  let base : ℝ×ℝ := (0,t)
  have z0 : z base=V := by simp [z,base]
  have zc : ContinuousAt z base := by unfold z; fun_prop
  have den : 0<U^2*t^2+V^2 := by positivity
  have sig : 0<dilationSigma U V t := by unfold dilationSigma; positivity
  have mc : ContinuousAt (fun p : ℝ×ℝ => dilationMu U (z p) w p.2) base := by
    unfold dilationMu
    apply ContinuousAt.div
    · fun_prop
    · apply continuousAt_const.mul
      unfold dilationSigma
      fun_prop (disch := simpa [base,z] using den.ne')
    · simpa only [z0] using mul_ne_zero (show (1+w^2:ℝ)≠0 by positivity) sig.ne'
  have I : ∀ᶠ p in 𝓝 base, dilationMu U (z p) w p.2∈Ioo (0:ℝ) 1 :=
    mc (isOpen_Ioo.mem_nhds (by simpa only [z0] using mm))
  have arc : ∀ᶠ p in 𝓝 base, p.2∈Ioo (0:ℝ) 1 := continuousAt_snd (p:=base) (Ioo_mem_nhds ht upper)
  exact arc.and
    ((zc.eventually (lt_mem_nhds (z0.symm ▸ hv))).and I)

end JacobiConcrete.HalfTurn
