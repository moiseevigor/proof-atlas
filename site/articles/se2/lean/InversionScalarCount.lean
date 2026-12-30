import SE2Conjugate.InversionScalarSquare

open Filter Real Set Metric

namespace SE2.InversionChart

/-- On one neighborhood of a nondegenerate analytic critical point, each sufficiently
small signed level has exactly zero, one or two preimages. -/
theorem stationary_local_counts {N : ℝ → ℝ} {a : ℝ} (hN : AnalyticAt ℝ N a)
    (stationary : deriv N a = 0) (curved : deriv (deriv N) a ≠ 0) :
    ∃ (e δ : ℝ) (U : Set ℝ), e^2 = 1 ∧ 0 < δ ∧ U ∈ nhds a ∧
      ∀ h : ℝ, |h| < δ →
        {t ∈ U | N t = N a + e*h}.encard = if h < 0 then 0 else if h = 0 then 1 else 2 := by
  obtain ⟨e,d,u,v,unit,_,ua,hu,hv,left,right,square⟩ :=
    stationary_scalar_square hN stationary curved
  have va : v 0 = a := by simpa only [ua] using left.self_of_nhds
  have atV : ∀ᶠ y in nhds 0, N (v y) = N a + e * (u (v y))^2 :=
    (show Tendsto v (nhds 0) (nhds a) by simpa only [va] using hv.hasDerivAt.continuousAt.tendsto).eventually square
  obtain ⟨r,rpos,ball⟩ := Metric.mem_nhds_iff.mp (right.and atV)
  let U := {t : ℝ | v (u t) = t ∧ N t = N a + e * (u t)^2 ∧ |u t| < r}
  have ur : ∀ᶠ t in nhds a, |u t| < r :=
    hu.hasDerivAt.continuousAt.abs.eventually (Iio_mem_nhds (by simpa only [ua, abs_zero] using rpos : |u a| < r))
  have Unear : U ∈ nhds a := left.and (square.and ur)
  have inverse {y : ℝ} (hy : |y| < r) : u (v y) = y ∧ v y ∈ U := by
    have mem : y ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    obtain ⟨ry,sy⟩ := ball mem
    exact ⟨ry, by change v (u (v y)) = v y ∧ _; rw [ry] at *; exact ⟨rfl,sy,hy⟩⟩
  have ene : e ≠ 0 := by intro z; simp [z] at unit
  have eqlevel {t h : ℝ} (ht : t ∈ U) :
      N t = N a + e*h ↔ (u t)^2 = h := by
    rw [ht.2.1, add_right_inj, mul_right_inj' ene]
  refine ⟨e,r^2,U,unit,sq_pos_of_pos rpos,Unear,?_⟩
  intro h small
  split_ifs with neg zero
  · have empty : {t ∈ U | N t = N a + e*h} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_lt_of_ge ((eqlevel ht.1).mp ht.2 ▸ sq_nonneg (u t))) neg
    simp [empty]
  · subst h
    have single : {t ∈ U | N t = N a + e*0} = {a} := by
      ext t
      constructor
      · intro ht
        have z : u t = 0 := by simpa using (eqlevel ht.1).mp ht.2
        have l := ht.1.1
        rw [z,va] at l
        exact l.symm
      · rintro rfl
        exact ⟨mem_of_mem_nhds Unear,by ring⟩
    rw [single]
    simp
  · have hp : 0 < h := lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm zero)
    have root := Real.sq_sqrt hp.le
    have sr := Real.sqrt_pos.2 hp
    have bound : sqrt h < r := by rw [abs_of_pos hp] at small; nlinarith
    have plus := inverse (show |sqrt h| < r by simpa [abs_of_pos sr] using bound)
    have minus := inverse (show |-(sqrt h)| < r by simpa [abs_of_pos sr] using bound)
    have pair : {t ∈ U | N t = N a + e*h} = {v (sqrt h), v (-sqrt h)} := by
      ext t
      constructor
      · intro ht
        have roots : u t = sqrt h ∨ u t = -sqrt h := by
          apply (sq_eq_sq_iff_eq_or_eq_neg).mp
          exact ((eqlevel ht.1).mp ht.2).trans root.symm
        rcases roots with z|z
        · exact Or.inl (ht.1.1.symm.trans (congrArg v z))
        · exact Or.inr (ht.1.1.symm.trans (congrArg v z))
      · rintro (rfl|rfl)
        · exact ⟨plus.2,(eqlevel plus.2).mpr (by rw [plus.1,root])⟩
        · exact ⟨minus.2,(eqlevel minus.2).mpr (by rw [minus.1,neg_sq,root])⟩
    have ne : v (sqrt h) ≠ v (-sqrt h) := by
      intro same
      have impossible := congrArg u same
      rw [plus.1,minus.1] at impossible
      linarith
    rw [pair, encard_pair ne]

end SE2.InversionChart
