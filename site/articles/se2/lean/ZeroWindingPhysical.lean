import SE2Conjugate.ZeroCellChart

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

/-- Returning to the initial lifted heading at positive time with nonzero
transverse displacement forces the rotating regime. Rolle gives a turning
point. The factors h₃ ± h₂ preserve their signs along the flow. -/
theorem zero_heading_forces_rotation {x y : ℝ} {z : Fin 4 → ℝ} (hy : y ≠ 0)
    (source : Winding.physicalWindingSource x y 0 0 z) : z 1 ^ 2 < z 2 ^ 2 := by
  obtain ⟨_,time,f,hf,init,_,hit,heading⟩ := source
  have coord (t : ℝ) (i : Fin 6) := hasDerivAt_pi.mp (hf t) i
  have angle (t : ℝ) : HasDerivAt (fun s => f s 2) (f t 4) t := coord t 2
  obtain ⟨s,_,turn⟩ := exists_hasDerivAt_eq_zero time
    (continuous_iff_continuousAt.mpr (fun t => (angle t).continuousAt)).continuousOn
    (show f 0 2 = f (z 3) 2 by simpa [init] using heading.symm) (fun t _ => angle t)
  let A := fun t : ℝ => ∫ r in (0:ℝ)..t, f r 3
  have C : Continuous (fun t => f t 3) :=
    continuous_iff_continuousAt.mpr fun t => (coord t 3).continuousAt
  have dA (t : ℝ) : HasDerivAt A (f t 3) t :=
    intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
      C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  have factor (e : ℝ) (he : e^2=1) :
      z 2 + e*z 1 = f s 5 * exp (-e*A s) := by
    let g := fun t => (f t 5 + e*f t 4)*exp (-e*A t)
    have dg (t : ℝ) : HasDerivAt g 0 t := by
      have db : HasDerivAt (fun r => f r 4) (f t 3*f t 5) t := coord t 4
      have dc : HasDerivAt (fun r => f r 5) (f t 3*f t 4) t := coord t 5
      apply ((dc.add (db.const_mul e)).mul (((dA t).const_mul (-e)).exp)).congr_deriv
      simp only [Pi.add_apply]
      linear_combination -(f t 3*f t 4*exp (-e*A t))*he
    have H := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
      (fun t => (dg t).deriv) 0 s
    simpa [g,A,init,turn] using H
  have plus := factor 1 (by norm_num)
  have minus := factor (-1) (by norm_num)
  simp only [one_mul,neg_one_mul,neg_neg] at plus minus
  by_cases zero : f s 5=0
  · rw [zero,zero_mul] at plus minus
    have b : z 1=0 := by linarith
    have c : z 2=0 := by linarith
    have eq := Winding.equilibrium_endpoints (a:=z 0) (b:=0) (by simp) time.le f hf (by simpa [b,c] using init)
    exact (hy (by simpa [eq] using hit.symm)).elim
  · have prod := congrArg₂ (· * ·) plus minus
    have pos := mul_pos (sq_pos_of_ne_zero zero)
      (mul_pos (exp_pos (-1*A s)) (exp_pos (A s)))
    simp only [neg_one_mul] at pos prod
    nlinarith only [prod,pos]

private theorem zero_chart_coordinates (J : JacobiCore) (σ ψ t U V : ℝ) :
    let F := J.toJacobiFull
    J.halfAngleTarget σ ψ t=((U,V),0) ↔
      F.endpointX σ ψ t= -2*V ∧ F.endpointY σ ψ t= -2*U ∧ F.endpointTheta ψ t=0 := by
  intro F
  let θ := F.endpointTheta ψ t
  have bound (z : ℝ) : |F.rotationAngle z|<π/2 := by
    have sn : |J.s z|≤1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [J.sc z,sq_nonneg (J.c z)])
    have arg : |J.k*J.s z| < 1 := by rw [abs_mul,abs_of_pos J.k_pos];exact (mul_le_of_le_one_right J.k_pos.le sn).trans_lt J.k_lt_one
    exact abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp arg).1,arcsin_lt_pi_div_two.mpr (abs_lt.mp arg).2⟩
  have half : |θ/2|<π/2 := by
    have H := abs_sub (F.rotationAngle ψ) (F.rotationAngle (F.terminalPhase ψ t))
    change |(F.rotationAngle ψ-F.rotationAngle (F.terminalPhase ψ t))/2|<_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [bound ψ,bound (F.terminalPhase ψ t)]
  change ((-(_-_ * tan (θ/2))/2,-(_+_ * tan (θ/2))/2),tan (θ/2))=_ ↔ _
  constructor
  · intro H
    obtain ⟨⟨Y,X⟩,W⟩ := Prod.mk.inj H |>.imp_left Prod.mk.inj
    have zero := arctan_tan (abs_lt.mp half).1 (abs_lt.mp half).2
    rw [W,arctan_zero] at zero
    rw [W] at X Y
    change F.endpointX σ ψ t= -2*V ∧ F.endpointY σ ψ t= -2*U ∧ θ=0
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨X,Y,H⟩
    change θ=0 at H
    change ((-(F.endpointY σ ψ t-F.endpointX σ ψ t*tan (θ/2))/2,
      -(F.endpointX σ ψ t+F.endpointY σ ψ t*tan (θ/2))/2),tan (θ/2))=_
    rw [X,Y,H];simp

/-- Every reconstructed raw tuple is realized by a unit Hamiltonian
trajectory ending at the Cartesian target with real heading zero. -/
theorem rotating_zero_physical_source {U V : ℝ} {S : Fin 4 → ℝ} (mem : S∈rotatingZeroFiber U V) :
    Winding.physicalWindingSource (-2*V) (-2*U) 0 0 S := by
  obtain ⟨k,hk,σ,η,p,hs,hp,hit,rfl⟩ := mem
  let ψ := firstIntegral k η-p
  let J := core k hk.1 hk.2
  let F := full k hk.1 hk.2
  have H := (zero_chart_coordinates J σ ψ (2*k*p) U V).mp hit
  refine ⟨?_,mul_pos (mul_pos (by norm_num) hk.1) hp,rotatingState k hk.1 hk.2 σ ψ,
    fun t => rotatingState_solves k hk.1 hk.2 σ ψ t hs,?_,H.1,H.2.1,?_⟩
  · change (σ*J.s ψ)^2+(-J.c ψ)^2=1
    rw [mul_pow,neg_sq,hs,one_mul];linarith [J.sc ψ]
  · obtain ⟨X,Y,T⟩ := F.endpoint_at_zero σ ψ
    change ![F.endpointX σ ψ 0,F.endpointY σ ψ 0,F.endpointTheta ψ 0,σ*J.s (ψ+0/k),
      -J.c (ψ+0/k),σ*J.d (ψ+0/k)/k]=![0,0,0,σ*J.s ψ,-J.c ψ,σ*J.d ψ/k]
    rw [X,Y,T,zero_div,add_zero]
  · simp only [Int.cast_zero,zero_mul,add_zero]
    simpa [rotatingState,complementarySource,J,F,ψ,full] using H.2.2

/-- Equality in the original coordinates of initial momenta and travel time. -/
theorem physical_zero_fiber {U V : ℝ} (hu : U ≠ 0) :
    {z | Winding.physicalWindingSource (-2*V) (-2*U) 0 0 z} = rotatingZeroFiber U V := by
  ext z
  refine ⟨?_,rotating_zero_physical_source⟩
  intro source
  have rot := zero_heading_forces_rotation (mul_ne_zero (by norm_num) hu) source
  obtain ⟨unit,time,f,hf,init,hx,hy,hθ⟩ := source
  obtain ⟨k,hk,σ,ψ,sg,rep⟩ := Winding.rotating_initial_representation unit rot
  let p := z 3/(2*k)
  let η := amplitude k hk.1 hk.2 (ψ+p)
  have phase : firstIntegral k η-p=ψ := by
    rw [show firstIntegral k η=ψ+p from integral_amplitude ..];ring
  have duration : 2*k*p=z 3 := by dsimp [p];field_simp [hk.1.ne']
  have eq := rotatingState_unique k hk.1 hk.2 σ ψ (z 3) sg time.le f hf (init.trans rep.symm)
  refine ⟨k,hk,σ,η,p,sg,div_pos time (mul_pos (by norm_num) hk.1),?_,?_⟩
  · rw [phase,duration]
    apply (zero_chart_coordinates ..).mpr
    rw [eq] at hx hy hθ
    refine ⟨hx,hy,?_⟩
    change (rotatingState k hk.1 hk.2 σ ψ (z 3)) 2 = 0
    simpa only [Int.cast_zero,zero_mul,add_zero] using hθ
  · ext i
    fin_cases i
    all_goals first | exact duration.symm | skip
    all_goals simp only [complementarySource,phase]
    all_goals first
      | simpa [rotatingState,JacobiFull.terminalPhase,core,full] using (congrFun rep 3).symm
      | simpa [rotatingState,JacobiFull.terminalPhase,core,full] using (congrFun rep 4).symm
      | simpa [rotatingState,JacobiFull.terminalPhase,core,full] using (congrFun rep 5).symm

/-- Exact cardinality at Cartesian targets off both axes, at winding zero. -/
theorem physical_zero_count {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let u := |y|/2
    let v := |x|/2
    let r := sqrt (u^2+v^2)
    let S := r/(2*(K (v/r)-Floquet.E (v/r)))
    let M := inverseMaximum u v
    let T := 2*⌊S⌋₊+2*⌊M⌋₊ - 2*(if (⌊S⌋₊:ℝ)=S then 1 else 0) - (if (⌊M⌋₊:ℝ)=M then 1 else 0)
    {z | Winding.physicalWindingSource x y 0 0 z}.encard=1+(T:ℕ∞) := by
  intro u v r S M T
  have orient {a : ℝ} (ha : a ≠ 0) :
      (-sign a)^2=1 ∧ -2*((-sign a)*(|a|/2))=a := by
    rcases lt_or_gt_of_ne ha with h|h <;> simp [h,abs_of_neg,abs_of_pos,sign_of_neg,sign_of_pos] <;> ring
  obtain ⟨sy,ey⟩ := orient hy
  obtain ⟨sx,ex⟩ := orient hx
  have hu : 0<u := half_pos (abs_pos.mpr hy)
  have hv : 0<v := half_pos (abs_pos.mpr hx)
  have hn : (-sign y)*u ≠ 0 := by intro h;change -2*((-sign y)*u)=y at ey;rw [h,mul_zero] at ey;exact hy ey.symm
  have eq := physical_zero_fiber (V:=(-sign x)*v) hn
  change -2*((-sign x)*v)=x at ex
  change -2*((-sign y)*u)=y at ey
  rw [ex,ey] at eq
  rw [eq]
  exact rotating_zero_count hu hv sy sx

end SE2Inverse.ZeroHeading
