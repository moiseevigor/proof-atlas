import SE2Conjugate.DilationBranches

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- On the acute chart the inverse formulas recover the offset and both
components of the unit target direction, with their positive signs. -/
theorem dilation_reconstruct_direction {U z w x : ℝ} (hu : 0<U) (hz : 0<z) (hw : 0<w)
    (hx : x∈Ioo (0:ℝ) 1) (hm : dilationMu U z w x∈Ioo (0:ℝ) 1) :
    let k := sqrt (dilationMu U z w x)
    let a := arcsin (sqrt (dilationSigma U z x))
    let R := sqrt (U^2+z^2)
    let c := sqrt (1+w^2)
    k∈Ioo (0:ℝ) 1 ∧ a∈Ioo (0:ℝ) (π/2) ∧ angleRatio w k a<1 ∧
      offset w k a=x ∧ firstDirection w k a=c*U/R ∧ secondDirection w k a=c*z/R := by
  intro k a R c
  have den : 0<U^2*x^2+z^2 := by positivity
  have xpos := hx.1
  have sig : dilationSigma U z x∈Ioo (0:ℝ) 1 := by
    unfold dilationSigma
    refine ⟨by positivity, (div_lt_one den).mpr ?_⟩
    nlinarith [mul_pos (sq_pos_of_pos hz) (show 0<1-x^2 by nlinarith [hx.2])]
  have t := sqrt_pos.mpr sig.1
  have tl : sqrt (dilationSigma U z x)<1 := by simpa using sqrt_lt_sqrt sig.1.le sig.2
  have sa : sin a=sqrt (dilationSigma U z x) := sin_arcsin (by linarith) tl.le
  have ha : a∈Ioo (0:ℝ) (π/2) := ⟨arcsin_pos.mpr t,arcsin_lt_pi_div_two.mpr tl⟩
  have hk : k∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr hm.1,by simpa [k] using sqrt_lt_sqrt hm.1.le hm.2⟩
  have ss : sin a^2=dilationSigma U z x := sa ▸ sq_sqrt sig.1.le
  have kk : k^2=dilationMu U z w x := sq_sqrt hm.1.le
  have sp : 0<sin a := sa ▸ t
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  have cc : c^2=1+w^2 := sq_sqrt (by positivity)
  have rr : R^2=U^2+z^2 := sq_sqrt (by positivity)
  have prod : (1+w^2)*(k*sin a)^2=x^2+w^2 := by
    rw [mul_pow,kk,ss]; unfold dilationMu; field_simp [sig.1.ne',show (1+w^2:ℝ)≠0 by positivity]
  have dp := speed_pos k hk.1 hk.2 a
  have ds := speed_sq k a hk.1 hk.2
  have inside : angleRatio w k a<1 := by
    apply (div_lt_one (mul_pos hk.1 sp)).mpr
    have H : (k*sin a)^2-(w*speed k a)^2=x^2 := by
      linear_combination prod - w^2*ds
    nlinarith [sq_pos_of_pos xpos, mul_pos hw dp, mul_pos hk.1 sp]
  obtain ⟨norm,os⟩ := period_direction_lengths hw hk ha inside
  have opos : 0≤offset w k a := mul_nonneg (mul_nonneg hk.1.le (sqrt_nonneg _)) sp.le
  have off : offset w k a=x := by nlinarith
  have cosine := cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ha.1,pi_pos],ha.2⟩)
  have secpos : 0≤secondDirection w k a := div_nonneg (mul_nonneg (mul_nonneg hk.1.le (sqrt_nonneg _)) cosine.le) dp.le
  have sec : secondDirection w k a * speed k a * sin a=x*cos a := by
    rw [←off]; unfold secondDirection offset; field_simp
  have sgeom : sin a^2*(U^2*x^2+z^2)=x^2*R^2 := by
    rw [ss,rr]; exact div_mul_cancel₀ _ den.ne'
  have comp : c^2*speed k a^2=1-x^2 := by rw [cc,ds]; linear_combination -prod
  have geo : (x*cos a)^2*R^2=(c*z)^2*(speed k a*sin a)^2 := by
    linear_combination x^2*R^2*(sin_sq_add_cos_sq a) - sgeom -
      x^2*sin a^2*rr - z^2*sin a^2*comp
  have dir : secondDirection w k a=c*z/R := by
    apply (eq_div_iff rp.ne').mpr
    have sqeq : (secondDirection w k a*R)^2*(speed k a*sin a)^2=(c*z)^2*(speed k a*sin a)^2 := by
      calc _ = (secondDirection w k a*speed k a*sin a)^2*R^2 := by ring
           _ = _ := by rw [sec,geo]
    have eq := mul_right_cancel₀ (pow_ne_zero 2 (mul_pos dp sp).ne') sqeq
    exact (sq_eq_sq₀ (mul_nonneg secpos rp.le) (mul_pos cp hz).le).mp eq
  refine ⟨hk,ha,inside,off,?_,dir⟩
  apply (eq_div_iff rp.ne').mpr
  have sqdir := (eq_div_iff rp.ne').mp dir
  have fstpos : 0≤firstDirection w k a := div_nonneg (sqrt_nonneg _) dp.le
  have square : (firstDirection w k a*R)^2=(c*U)^2 := by
    linear_combination R^2*norm - (secondDirection w k a*R+c*z)*sqdir + c^2*rr - R^2*cc
  exact (sq_eq_sq₀ (mul_nonneg fstpos rp.le) (mul_pos cp hu).le).mp square

/-- A zero of the finite-scale equation in the interior chart yields an
admissible signed endpoint with precisely the given transverse offset. -/
theorem dilation_reconstruct_source {U V w ν ε s x : ℝ} (hu : 0<U) (hw : 0<w)
    (hs : 0<s) (hx : x∈Ioo (0:ℝ) 1) :
    let z := V-ε*(1/s)*x
    let m := dilationMu U z w x
    let k := sqrt m
    let a := arcsin (sqrt (dilationSigma U z x))
    0<z → m∈Ioo (0:ℝ) 1 → dilationResidual U V w ν ε (1/s,x)=0 →
      k∈Ioo (0:ℝ) 1 ∧ a∈Ioo (0:ℝ) (π/2) ∧ angleRatio w k a<1 ∧
        offset w k a=x ∧ signedU ε w k a (s*ν)=s*U ∧ signedV ε w k a (s*ν)=s*V := by
  intro z m k a hz hm root
  obtain ⟨hk,ha,inside,off,fd,sd⟩ := dilation_reconstruct_direction hu hz hw hx hm
  let R := sqrt (U^2+z^2)
  let c := sqrt (1+w^2)
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have rp : 0<R := sqrt_pos.mpr (by positivity)
  change R/c-2*ν*(K k-E k)-ε*(1/s)*(firstIntegral k a-secondIntegral k a)=0 at root
  have drift : signedDrift ε k a (s*ν)=s*(R/c) := by
    unfold signedDrift
    field_simp [hs.ne',cp.ne'] at root ⊢
    linear_combination -root
  refine ⟨hk,ha,inside,off,?_,?_⟩
  · unfold signedU; rw [drift,fd]; change s*(R/c)*(c*U/R)=s*U
    field_simp
  · unfold signedV; rw [drift,sd,off]; change s*(R/c)*(c*z/R)+ε*x=s*V
    rw [show s*(R/c)*(c*z/R)=s*z by field_simp]
    unfold z; field_simp; ring

/-- For a fixed sign, scale, endpoint and interior offset in the acute chart,
the reconstructed modulus and amplitude are forced. -/
theorem dilation_source_inverse {U V w ν ε s k a : ℝ} (hu : 0<U) (hw : 0<w)
    (hs : 0<s) (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (π/2))
    (inside : angleRatio w k a<1) (hU : signedU ε w k a (s*ν)=s*U)
    (hV : signedV ε w k a (s*ν)=s*V) :
    let x := offset w k a
    let z := V-ε*(1/s)*x
    0<z → k=sqrt (dilationMu U z w x) ∧ a=arcsin (sqrt (dilationSigma U z x)) := by
  intro x z hz
  obtain ⟨arc,poly⟩ := dilation_source_polynomial_zero hu hw hs hk ha inside hU hV
  change x∈Ioo (0:ℝ) 1 at arc
  have zz : V-ε*x/s=z := by unfold z; ring
  rw [zz] at poly
  have level := (dilation_polynomial_level hu arc.1).mp poly
  have modulus : dilationMu U z w x=k^2 := (dilation_zero_scale hu hz arc.1).1.trans level
  have sig : 0<dilationSigma U z x := by have xp := arc.1; unfold dilationSigma; positivity
  have kpos := hk.1
  have cpos : 0<1+w^2 := by positivity
  have eqn : x^2+w^2=k^2*((1+w^2)*dilationSigma U z x) :=
    (div_eq_iff (mul_pos cpos sig).ne').mp modulus
  have os := (period_direction_lengths hw hk ha inside).2
  change x^2=(1+w^2)*(k*sin a)^2-w^2 at os
  have ss : sin a^2=dilationSigma U z x := by
    apply mul_left_cancel₀ (mul_pos cpos (sq_pos_of_pos kpos)).ne'
    linear_combination eqn-os
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  rw [modulus,sqrt_sq hk.1.le,←ss,sqrt_sq sp.le,arcsin_sin (by linarith [ha.1,pi_pos]) ha.2.le]
  exact ⟨rfl,rfl⟩

/-- For an admissible offset, vanishing of the scalar residual is equivalent
to existence of exactly one acute signed source at that offset. -/
theorem dilation_root_iff_unique_source {U V w ν ε s x : ℝ} (hu : 0<U) (hw : 0<w)
    (hs : 0<s) (hx : x∈Ioo (0:ℝ) 1) :
    let z := V-ε*(1/s)*x
    0<z → dilationMu U z w x∈Ioo (0:ℝ) 1 →
    (dilationResidual U V w ν ε (1/s,x)=0 ↔
      ∃! p : ℝ×ℝ, p.1∈Ioo (0:ℝ) 1 ∧ p.2∈Ioo (0:ℝ) (π/2) ∧ angleRatio w p.1 p.2<1 ∧
        offset w p.1 p.2=x ∧ signedU ε w p.1 p.2 (s*ν)=s*U ∧ signedV ε w p.1 p.2 (s*ν)=s*V) := by
  intro z hz hm
  let k := sqrt (dilationMu U z w x)
  let a := arcsin (sqrt (dilationSigma U z x))
  constructor
  · intro root
    refine ⟨(k,a),dilation_reconstruct_source hu hw hs hx hz hm root,?_⟩
    rintro ⟨j,b⟩ ⟨hj,hb,inside,off,u,v⟩
    have H := dilation_source_inverse hu hw hs hj hb inside u v
    dsimp only at off H
    rw [off] at H
    exact Prod.ext (H hz).1 (H hz).2
  · rintro ⟨⟨j,b⟩,⟨hj,hb,inside,off,u,v⟩,_⟩
    have H := dilation_source_inverse hu hw hs hj hb inside u v
    dsimp only at off H
    rw [off] at H
    obtain ⟨rfl,rfl⟩ := (show j=k ∧ b=a from H hz)
    obtain ⟨_,_,_,_,fd,_⟩ := dilation_reconstruct_direction hu hz hw hx hm
    let R := sqrt (U^2+z^2)
    let c := sqrt (1+w^2)
    have cp : 0<c := sqrt_pos.mpr (by positivity)
    have rp : 0<R := sqrt_pos.mpr (by positivity)
    change signedDrift ε k a (s*ν)*firstDirection w k a=s*U at u
    rw [fd] at u
    change signedDrift ε k a (s*ν)*(c*U/R)=s*U at u
    change R/c-2*ν*(K k-E k)-ε*(1/s)*(firstIntegral k a-secondIntegral k a)=0
    unfold signedDrift at u
    field_simp [rp.ne'] at u
    field_simp [cp.ne',hs.ne']
    linear_combination -u

end JacobiConcrete.HalfTurn
