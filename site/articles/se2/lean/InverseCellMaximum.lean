import SE2Conjugate.IntegerCellSources

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set Filter Topology

def inverseModuli (u v : ℝ) : Set ℝ := {k ∈ Ioo 0 1 | thresholdSquared u v ≤ k^2}
def inverseMaximum (u v : ℝ) := sSup (complementaryIndex true u v '' inverseModuli u v)

private theorem index_point {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : k∈inverseModuli u v) :
    let A := complementaryAngle true u v k
    let l := complementaryIndex true u v k
    (k,A)∈physicalFiber l u v := by
  intro A l
  obtain ⟨km,ad⟩ := hk
  let h := sqrt (1-k^2)
  let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
  let φ := arctan (u/h)
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [km.1,km.2])
  have ap : 0<a := arcsin_pos.mpr (div_pos (mul_pos hv hp) (mul_pos km.1 (sqrt_pos.mpr (by positivity))))
  have fp : 0<φ := arctan_pos.mpr (div_pos hu hp)
  have ah : a≤π/2 := arcsin_le_pi_div_two _
  have fh : φ<π/2 := arctan_lt_pi_div_two _
  have strip : A∈Icc (-(π/2)) π := by change -(π/2)≤a-φ ∧ a-φ≤π; constructor <;> linarith [pi_pos]
  have angle := (complementary_angles hu hv km.1 km.2 ad A).mpr
    (show ∃ j : ℤ, _ from ⟨0,Or.inl (by simp [A,complementaryAngle])⟩)
  have gp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k km.1 km.2).E_lt_K)
  have dp := speed_pos k km.1 km.2 A
  have q : cellQ l k A=u*speed k A/h := by
    unfold cellQ;change 2*((u*speed k A/h-firstIntegral k A+secondIntegral k A)/(2*(K k-Floquet.E k)))*_+_-_=_
    field_simp [gp.ne',hp.ne'];ring
  refine ⟨⟨km,strip,?_⟩,?_⟩
  · change k*(sin A+cellQ l k A*cos A/speed k A)=v
    rw [q];change sin A+u/h*cos A=v/k at angle
    field_simp [hp.ne',dp.ne',km.1.ne'] at angle ⊢
    linear_combination angle
  · change h*cellQ l k A/speed k A=u
    rw [q];field_simp

/-- At the global minimum the shifted angle is in the increasing half of sine.
Thus the left inverse formula attains the critical label. -/
theorem inverse_left_at_minimum {u v n : ℝ} (hu : 0<u) (hv : 0<v) (hn : 1≤n)
    (value : criticalValue v n=u) :
    ∃ k∈inverseModuli u v, complementaryIndex true u v k=n := by
  let p := criticalPointAt v n
  let k := p.1
  let A := p.2
  obtain ⟨mem,_⟩ := fixed_target_global_minimum hn hv
  obtain ⟨hk,strip,V⟩ := mem
  change k∈Ioo 0 1 at hk
  change A∈Icc (-(π/2)) π at strip
  change cellV n k A=v at V
  change cellU n k A=u at value
  have zero := (criticalAmplitude_spec hk hn).2.2
  obtain ⟨pos,_,_,_,edge⟩ := real_cell_root_identities hk hn strip.1 (V.symm ▸ hv) zero
  let h := sqrt (1-k^2)
  let d := speed k A
  let q := cellQ n k A
  let φ := arctan (u/h)
  let r := sqrt (u^2+h^2)
  have hp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have dp : 0<d := speed_pos k hk.1 hk.2 A
  have rp : 0<r := sqrt_pos.mpr (by positivity)
  have norm : sqrt (1+(u/h)^2)=r/h := by
    rw [show 1+(u/h)^2=(u^2+h^2)/h^2 by field_simp;ring,sqrt_div (by positivity),sqrt_sq hp.le]
  have Q : q=u*d/h := by change h*q/d=u at value;field_simp at value ⊢;linear_combination value
  have angle : sin A+u/h*cos A=v/k := by
    change k*(sin A+q*cos A/d)=v at V
    rw [Q] at V;field_simp [dp.ne',hp.ne',hk.1.ne'] at V ⊢
    linear_combination V
  have arg : sin (A+φ)=v*h/(k*r) := by
    dsimp only [φ];rw [sin_add,cos_arctan,sin_arctan,norm]
    field_simp [hp.ne',rp.ne',hk.1.ne'] at angle ⊢
    linear_combination angle
  have cp : 0<cos A*d-q*sin A := edge ▸ div_pos (sq_pos_of_pos dp) pos
  have positive : 0<cos (A+φ) := by
    have eq : cos (A+φ)=(h*(cos A*d-q*sin A))/(r*d) := by
      dsimp only [φ];rw [cos_add,cos_arctan,sin_arctan,norm,Q];field_simp
    rw [eq];positivity
  have fp : 0<φ := arctan_pos.mpr (div_pos hu hp)
  have fh : φ<π/2 := arctan_lt_pi_div_two _
  have upper : A+φ≤π/2 := by
    by_contra! gt
    exact positive.not_ge (cos_nonpos_of_pi_div_two_le_of_le gt.le (by linarith [strip.2]))
  have pr : complementaryAngle true u v k=A := by
    change arcsin (v*h/(k*r))-φ=A
    rw [←arg,arcsin_sin (by linarith [strip.1]) upper];ring
  have gp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  refine ⟨k,⟨hk,(exact_threshold hu hv hk.1 hk.2).mp ⟨A,angle⟩⟩,?_⟩
  unfold complementaryIndex;rw [pr]
  apply (div_eq_iff (mul_ne_zero (by norm_num) gp.ne')).mpr
  change u*d/h-firstIntegral k A+secondIntegral k A=_ 
  rw [←Q];dsimp [q,cellQ];ring

/-- Strict ordering of the physical minima bounds every inverse label.
At a critical target the bound is attained on the left branch. -/
theorem inverse_maximum_at_threshold {u v n : ℝ} (hu : 0<u) (hv : 0<v) (hn : 1≤n)
    (value : criticalValue v n=u) : inverseMaximum u v=n := by
  obtain ⟨k,ad,hit⟩ := inverse_left_at_minimum hu hv hn value
  apply IsGreatest.csSup_eq
  refine ⟨⟨k,ad,hit⟩,?_⟩
  rintro l ⟨j,hj,rfl⟩
  by_contra! larger
  have hl := hn.trans larger.le
  have p := index_point hu hv hj
  have min := ((fixed_target_global_minimum hl hv).2 _ p.1).1
  rw [p.2] at min
  exact ((criticalValue_strictMono hv) hn hl larger).not_ge (min.trans_eq value.symm)

private theorem leftIndexContinuous {u v k : ℝ} (hu : 0<u) (hk : k∈Ioo 0 1) (left : Bool) :
    ContinuousAt (complementaryIndex left u v) k := by
  have hh : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hr : 0<sqrt (u^2+sqrt (1-k^2)^2) := sqrt_pos.mpr (by positivity)
  have kp := hk.1.ne'
  have hn := hh.ne'
  have rn := hr.ne'
  have ac : ContinuousAt (complementaryAngle left u v) k := by
    cases left <;> unfold complementaryAngle <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop (disch := positivity)
  let A := complementaryAngle left u v
  have pair : ContinuousAt (fun x => (x,A x)) k := continuousAt_id.prodMk ac
  have incF := (firstIntegral_joint_continuousAt k (A k) hk.1 hk.2).comp (f:=fun x => (x,A x)) pair
  have incE := secondIntegral_joint_continuous.continuousAt.comp (f:=fun x => (x,A x)) pair
  have sp := speed_joint_continuous.continuousAt.comp (f:=fun x => (x,A x)) pair
  have dp : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have complete := ((hasDerivAt_K k hk.1 hk.2).sub (hasDerivAt_completeSecond k hk.1 hk.2)).continuousAt
  apply ContinuousAt.div _ (continuousAt_const.mul complete) (mul_ne_zero (by norm_num) dp.ne')
  exact (((continuousAt_const.mul sp).div (by fun_prop) hn).sub incF).add incE

/-- Endpoint limit and compactness give a strict bound on the supremum. -/
theorem inverse_maximum_below_first {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (below : u<criticalValue v 1) : inverseMaximum u v<1 := by
  let f := complementaryIndex true u v
  let t := thresholdSquared u v
  have tp : 0<t := by dsimp [t,thresholdSquared];positivity
  have low {k : ℝ} (hk : k∈inverseModuli u v) : f k<1 := by
    by_contra! h
    obtain ⟨hit,U⟩ := index_point hu hv hk
    have H := ((fixed_target_global_minimum h hv).2 _ hit).1.trans_eq U
    exact below.not_ge (((criticalValue_strictMono hv).monotoneOn (show (1:ℝ)≤1 from le_rfl) h h).trans H)
  have tail : ∀ᶠ k in 𝓝[<] (1:ℝ), f k<3/4 := (complementary_index_limit hu hv true).eventually_lt_const (by norm_num)
  obtain ⟨b,hb,small⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp tail
  let C := Icc (sqrt t) b
  have feasible (k : ℝ) (hk : k∈C) : k∈inverseModuli u v := by
    refine ⟨⟨(sqrt_pos.mpr tp).trans_le hk.1,hk.2.trans_lt hb⟩,?_⟩
    change t≤k^2
    rw [←sq_sqrt tp.le]
    exact (sq_le_sq₀ (sqrt_nonneg _) ((sqrt_nonneg _).trans hk.1)).mpr hk.1
  have bound {B : ℝ} (tailB : 3/4≤B) (segment : ∀ k∈C, f k≤B) (non : (inverseModuli u v).Nonempty) :
      inverseMaximum u v≤B := by
    apply csSup_le (non.image _)
    rintro _ ⟨k,hk,rfl⟩
    by_cases cut : k≤b
    · exact segment k ⟨(sqrt_le_iff.mpr ⟨hk.1.1.le,hk.2⟩),cut⟩
    · exact (small ⟨lt_of_not_ge cut,hk.1.2⟩).le.trans tailB
  rcases (inverseModuli u v).eq_empty_or_nonempty with empty|non
  · simp [inverseMaximum,empty,Real.sSup_empty]
  rcases C.eq_empty_or_nonempty with empty|hc
  · exact (bound le_rfl (by simp [empty]) non).trans_lt (by norm_num)
  obtain ⟨c,mem,maxim⟩ := isCompact_Icc.exists_isMaxOn hc
    (f:=f) (fun k hk => (leftIndexContinuous hu (feasible k hk).1 true).continuousWithinAt)
  exact (bound (le_max_left _ _) (fun k hk => (maxim hk).trans (le_max_right _ _)) non).trans_lt
    (max_lt (by norm_num) (low (feasible c mem)))

/-- The increasing family of physical minima inverts the manuscript supremum,
including targets below the first cell. -/
theorem inverse_maximum_comparison {u v n : ℝ} (hu : 0<u) (hv : 0<v) (hn : 1≤n) :
    (n < inverseMaximum u v ↔ criticalValue v n<u) ∧
    (n=inverseMaximum u v ↔ criticalValue v n=u) ∧
    (inverseMaximum u v<n ↔ u<criticalValue v n) := by
  by_cases first : u<criticalValue v 1
  · have H := (inverse_maximum_below_first hu hv first).trans_le hn
    have U := first.trans_le ((criticalValue_strictMono hv).monotoneOn (show (1:ℝ)≤1 from le_rfl) hn hn)
    simp [H,H.ne',H.not_gt,U,U.ne',U.not_gt]
  · have non := ((zero_count_threshold_diverges hv).eventually_ge_atTop u).and (eventually_ge_atTop (1:ℝ))
    obtain ⟨b,ub,hb⟩ := non.exists
    have cont : ContinuousOn (criticalValue v) (Icc 1 b) := fun x hx =>
      (criticalValue_label_rate hx.1 hv).1.continuousWithinAt.mono (fun _ z => z.1)
    obtain ⟨l,hl,val⟩ := intermediate_value_Icc hb cont (show u∈Icc _ _ from ⟨le_of_not_gt first,ub⟩)
    rw [inverse_maximum_at_threshold hu hv hl.1 val,←val]
    have mono := criticalValue_strictMono hv
    exact ⟨(mono.lt_iff_lt hn hl.1).symm,(mono.eq_iff_eq hn hl.1).symm,(mono.lt_iff_lt hl.1 hn).symm⟩

theorem inverse_maximum_source_count {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v)
    (hs : σ^2=1) (hr : ρ^2=1) {n : ℕ} (hn : 1≤n) :
    (integerCellSources u v σ ρ n).encard =
      if (n:ℝ) < inverseMaximum u v then 2 else if (n:ℝ)=inverseMaximum u v then 1 else 0 := by
  obtain ⟨above,same,below⟩ := inverse_maximum_comparison hu hv (show (1:ℝ)≤n by exact_mod_cast hn)
  rw [integer_cell_source_count hu hv hs hr hn]
  simp only [above,same]
  rcases lt_trichotomy u (criticalValue v n) with h|h|h
  · simp [h,h.ne,h.not_gt,h.ne']
  · simp [h]
  · simp [h,h.ne,h.not_gt,h.ne']

end SE2Inverse.ZeroHeading
