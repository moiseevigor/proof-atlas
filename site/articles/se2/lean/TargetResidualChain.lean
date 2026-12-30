import SE2Conjugate.TargetResidualIdentity

noncomputable section
namespace SE2Inverse.SignedBranch
open Real Set Filter Topology

theorem target_rates_of_modulus_rate (long : Bool) (n : ℕ) {V w a u : ℝ}
    (hv : 1<V) (hw : 0<w) (ha : |a|<1) (an : a≠0) (hu : 0<u)
    (hm : targetModulus V w a u∈Ioo (cutoff w a) 1)
    (pos : 0 < deriv (scalarLevel long n (cutoff w a)) (targetModulus V w a u)) :
    0 < deriv (weightedResidual long n V w a) u ∧
      (targetResidual long n V w a u=0 → 0 < deriv (targetResidual long n V w a) u) := by
  let m := targetModulus V w a
  let r := cutoff w a
  let f := targetResidual long n V w a
  let G := weightedResidual long n V w a
  obtain ⟨d,hd,D⟩ := target_modulus_rate hv hw ha an hu
  have inside : ∀ᶠ z in 𝓝 u, m z∈Ioo r 1 := D.continuousAt (Ioo_mem_nhds hm.1 hm.2)
  have S := (differentiableAt_of_deriv_ne_zero pos.ne').hasDerivAt
  have P := ((S.comp u D).const_sub (required V w a)).congr_of_eventuallyEq
    (f₁:=G) (inside.mono fun z hz => weighted_residual_identity long n hv hw ha an hz)
  have gpos : 0<deriv G u := by
    rw [P.deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg pos hd)
  refine ⟨gpos,?_⟩
  intro zero
  have gap := sub_pos.mpr hm.1
  have W := ((D.sub_const r).sqrt gap.ne')
  have wt := sqrt_pos.mpr gap
  have eqn : f =ᶠ[𝓝 u] (fun z => G z/sqrt (m z-r)) := by
    filter_upwards [inside] with z hz
    exact (eq_div_iff (sqrt_pos.mpr (sub_pos.mpr hz.1)).ne').mpr (mul_comm _ _)
  have F := (P.div W wt.ne').congr_of_eventuallyEq eqn
  have gz : G u=0 := by change sqrt (m u-r)*targetResidual long n V w a u=0; rw [zero,mul_zero]
  rw [F.deriv]
  change 0<(_*sqrt (m u-r)-G u*_)/(sqrt (m u-r))^2
  rw [gz,zero_mul,sub_zero]
  exact div_pos (mul_pos (P.deriv ▸ gpos) wt) (sq_pos_of_pos wt)

end SE2Inverse.SignedBranch
