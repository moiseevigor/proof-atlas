import SE2Conjugate.ComplementDriftRange

noncomputable section
namespace SE2Inverse.ComplementDrift
open Real Set Filter Topology JacobiConcrete PairOrder

theorem reflected_drift {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    arcDrift k (π-a) = 2*arcDrift k (π/2) - arcDrift k a := by
  let f := fun t => arcDrift k (π-t) + arcDrift k t
  have d (t : ℝ) : HasDerivAt (arcDrift k) (weight k t-speed k t) t :=
    (hasDerivAt_firstIntegral k hk.1 hk.2 t).sub (hasDerivAt_secondIntegral k t)
  have D (t : ℝ) : HasDerivAt f 0 t := by
    have H := ((d (π-t)).comp t ((hasDerivAt_id' t).const_sub π)).add (d t)
    apply H.congr_deriv
    simp [weight,speed]
  have h := is_const_of_deriv_eq_zero (fun t => (D t).differentiableAt) (fun t => (D t).deriv) a (π/2)
  dsimp [f] at h
  rw [show π-π/2=π/2 by ring] at h
  linarith

/-- Each positive right-hand side selects one squared modulus on the
negative arc, in exactly the quarter-integral notation of the manuscript. -/
theorem complementary_modulus_of_limit (gap : Tendsto (fun m => arcDrift (sqrt m) (π/2)) (𝓝[<] (1:ℝ)) atTop) (n : ℕ) {r L : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hL : 0<L) :
    ∃! m, m ∈ Ioo r 1 ∧ sqrt (m-r) *
      (2*((n:ℝ)+1)*arcDrift (sqrt m) (π/2) -
        arcDrift (sqrt m) (arcsin (sqrt (r/m)))) = L := by
  have id (m : ℝ) (hm : m∈Ioo r 1) :
      level n r m = sqrt (m-r) * (2*((n:ℝ)+1)*arcDrift (sqrt m) (π/2) -
        arcDrift (sqrt m) (arcsin (sqrt (r/m)))) := by
    unfold level periodDrift angle
    rw [reflected_drift (modulus ⟨hr.1.trans hm.1,hm.2⟩)]
    ring
  have B := complementary_range_of_quarter_limit gap n hr
  obtain ⟨m,hm,eqn⟩ := B.surjOn (show L ∈ Ioi 0 from hL)
  refine ⟨m,⟨hm,(id m hm).symm.trans eqn⟩,?_⟩
  rintro p ⟨hp,he⟩
  exact B.injOn hp hm (((id p hp).trans he).trans eqn.symm)

end SE2Inverse.ComplementDrift
