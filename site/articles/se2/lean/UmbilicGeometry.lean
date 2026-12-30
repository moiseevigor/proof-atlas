import SE2Conjugate.UmbilicCubic

noncomputable section
namespace JacobiConcrete.Umbilic
open Real Set Filter
open scoped Topology

/-- The actual half-angle endpoint in the manuscript's (A,B,k) source chart.
Jacobi's first integral converts both amplitudes to phase arguments. -/
def geometricTarget (k A B : ℝ) : (ℝ×ℝ)×ℝ :=
  if hk : k∈Ioo (0:ℝ) 1 then
    let J := core k hk.1 hk.2
    let p := firstIntegral k A
    let τ := firstIntegral k B
    J.halfAngleTarget 1 (τ-p) (2*k*p)
  else ((0,0),0)

theorem geometric_target_components {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A B : ℝ) :
    let q := firstIntegral k A-secondIntegral k A
    let v := -(cos A*q)-speed k A*sin A
    geometricTarget k A B=((q*speed k B/speed k A,k*v*sin B/speed k A),
      -k*sin A*cos B/speed k A) := by
  intro q v
  let J := core k hk.1 hk.2
  let p := firstIntegral k A
  let τ := firstIntegral k B
  rw [geometricTarget,dif_pos hk]
  change J.halfAngleTarget 1 (τ-p) (2*J.k*p)=_
  rw [J.half_angle_atlas]
  change ((1*((p-epsilon k hk.1 hk.2 p)*dn k hk.1 hk.2 τ/dn k hk.1 hk.2 p),
    1*(k*(cn k hk.1 hk.2 p*(epsilon k hk.1 hk.2 p-p)-dn k hk.1 hk.2 p*sn k hk.1 hk.2 p)*sn k hk.1 hk.2 τ/dn k hk.1 hk.2 p)),
    -k*sn k hk.1 hk.2 p*cn k hk.1 hk.2 τ/dn k hk.1 hk.2 p)=_
  simp only [p,τ,epsilon,dn,sn,cn,amplitude_integral,one_mul,q,v]
  congr 3 <;> ring

private theorem q_pi (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) :
    firstIntegral k π-secondIntegral k π=2*(K k-Floquet.E k) := by
  let J := core k hk.1 hk.2
  have P : firstIntegral k π=2*J.K := by
    let f := weight k
    have hc := weight_continuous k hk.1 hk.2
    have hs : (fun x => f (π-x))=f := by funext x; simp [f,weight,speed]
    have H := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) f π
    rw [hs,sub_zero,show π-π/2=π/2 by ring] at H
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
      (hc.intervalIntegrable 0 (π/2)) (hc.intervalIntegrable (π/2) π)
    change (∫ x in (0:ℝ)..π, weight k x)=2*(∫ x in (0:ℝ)..π/2, weight k x)
    dsimp [f] at H; linarith
  have Q := J.eps_2K
  rw [←P] at Q
  change secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k π))=_ at Q
  rw [amplitude_integral] at Q
  calc
    _ = 2*J.K-2*J.E := by rw [P,Q]
    _ = _ := by rw [show J.E=Floquet.E k from full_E k hk.1 hk.2]; change 2*K k-_=2*(K k-_); ring

theorem critical_phase_slice {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) (B : ℝ) :
    geometricTarget k π B=((K k*speed k B,k*K k*sin B),0) := by
  rw [geometric_target_components hk,q_pi k hk]
  have sp : speed k π=1 := by simp [speed]
  rw [show 2*(K k-Floquet.E k)=K k by linarith]
  simp [sp]

/-- At fixed A=π and critical modulus, half the physical U curvature in
the B direction is the printed coefficient a. The W component is identically zero. -/
theorem critical_phase_curvature {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let U := fun B => (geometricTarget k π B).1.1
    HasDerivAt U 0 (π/2) ∧ HasDerivAt (deriv U) (2*a k) (π/2) := by
  intro U
  have formula (B) : HasDerivAt U (K k*(-k^2*sin B*cos B/speed k B)) B := by
    have H := (hasDerivAt_speed_amplitude k B hk.1 hk.2).const_mul (K k)
    exact H.congr_of_eventuallyEq (.of_forall fun x => congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) (critical_phase_slice hk crit x))
  have eq : deriv U=fun B => K k*(-k^2*sin B*cos B/speed k B) := funext fun B => (formula B).deriv
  have hs : speed k (π/2)=sqrt (1-k^2) := by simp [speed]
  constructor
  · simpa using formula (π/2)
  · rw [eq]
    have H := ((((hasDerivAt_sin (π/2)).const_mul (-k^2)).mul (hasDerivAt_cos (π/2))).div
      (hasDerivAt_speed_amplitude k (π/2) hk.1 hk.2) (speed_pos k hk.1 hk.2 _).ne').const_mul (K k)
    apply H.congr_deriv
    have hp : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    simp [hs,a]; field_simp [hp.ne'] <;> ring

/-- The quadratic W term along any amplitude-chart direction is
−k times the product of its A and B components. The modulus rate is free. -/
theorem geometric_heading_quadratic {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (r s w : ℝ) :
    ∃ G : ℝ → ℝ, ContinuousAt G 0 ∧ G 0= -k*r*s ∧
      ∀ᶠ u in 𝓝 (0:ℝ), (geometricTarget (k+w*u) (π+r*u) (π/2+s*u)).2=u^2*G u := by
  let G := fun u : ℝ => -(k+w*u)*r*s*sinc (r*u)*sinc (s*u)/speed (k+w*u) (π+r*u)
  have den : speed k π=1 := by simp [speed]
  refine ⟨G,?_,by simp [G,den],?_⟩
  · have hd : speed (k+w*0) (π+r*0)≠0 := by simp [den]
    apply ContinuousAt.div (f:=fun u : ℝ => -(k+w*u)*r*s*sinc (r*u)*sinc (s*u)) (g:=fun u : ℝ => speed (k+w*u) (π+r*u)) _ _ hd
    · fun_prop
    · unfold speed; fun_prop
  · have H : ContinuousAt (fun u : ℝ => k+w*u) 0 := by fun_prop
    have dom := H.eventually_mem (isOpen_Ioo.mem_nhds (show k+w*0∈Ioo (0:ℝ) 1 by simpa using hk))
    filter_upwards [dom] with u hu
    rw [geometric_target_components hu]
    change -(k+w*u)*sin (π+r*u)*cos (π/2+s*u)/speed (k+w*u) (π+r*u)=_
    have id (x : ℝ) : sin x=x*sinc x := by
      by_cases z : x=0
      · simp [z]
      · rw [sinc_of_ne_zero z]; field_simp
    rw [sin_add,cos_add]
    simp only [sin_pi,cos_pi,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,neg_one_mul,zero_add,zero_sub]
    rw [id (r*u),id (s*u)]
    dsimp [G]; ring

/-- The W quadratic coefficients in the printed regular/kernel frame. -/
theorem geometric_heading_jet {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (z x y : ℝ) :
    let r := z/k-K k*y
    let w := k*(1-k^2)*y
    ∃ G : ℝ → ℝ, ContinuousAt G 0 ∧ G 0=d k*x*y-z*x ∧
      ∀ᶠ u in 𝓝 (0:ℝ), (geometricTarget (k+w*u) (π+r*u) (π/2+x*u)).2=u^2*G u := by
  intro r w
  obtain ⟨G,cont,val,eq⟩ := geometric_heading_quadratic hk r x w
  refine ⟨G,cont,val.trans ?_,eq⟩
  dsimp [r,d]; field_simp [hk.1.ne']; ring

private theorem complementary_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun m : ℝ => sqrt (1-m^2)) (-k/sqrt (1-k^2)) k := by
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  apply (((hasDerivAt_id' k).pow 2).const_sub 1 |>.sqrt pos.ne').congr_deriv
  dsimp; ring

private theorem return_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun m => (geometricTarget m π (π/2)).1.1)
      ((2*k^2/sqrt (1-k^2))*normalizedGap k) k := by
  let d := sqrt (1-k^2)
  have dp : 0<d := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hsq : d^2=1-k^2 := sq_sqrt (by nlinarith [hk.1,hk.2])
  have H := (((Floquet.length_derivative hk).1.mul (complementary_rate hk)).div_const 2)
  apply HasDerivAt.congr_of_eventuallyEq (H.congr_deriv ?_)
  · filter_upwards [Ioo_mem_nhds hk.1 hk.2] with m hm
    rw [geometric_target_components hm,q_pi m hm]
    simp [speed,Floquet.length]; ring
  · change ((4*k*Floquet.E k/(1-k^2))*d+Floquet.length k*(-k/d))/2=2*k^2/d*normalizedGap k
    unfold normalizedGap Floquet.length
    rw [←hsq]
    change _=2*k^2/d*((2*Floquet.E k-K k)/k)
    field_simp [hk.1.ne',dp.ne']; ring

/-- Curvature along the actual modulus coordinate at A=π and B=π/2. -/
theorem critical_modulus_curvature {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let U := fun m => (geometricTarget m π (π/2)).1.1
    HasDerivAt U 0 k ∧ HasDerivAt (deriv U) (-K k/(sqrt (1-k^2))^3) k := by
  intro U
  have gap : normalizedGap k=0 := by change (2*Floquet.E k-K k)/k=0; rw [crit]; simp
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have dp := sqrt_pos.mpr pos
  have hsq := sq_sqrt pos.le
  constructor
  · simpa only [gap,mul_zero] using return_rate hk
  · have H := ((((hasDerivAt_id' k).pow 2).const_mul 2).div (complementary_rate hk) dp.ne').mul (gap_deriv hk)
    apply HasDerivAt.congr_of_eventuallyEq (H.congr_deriv ?_)
    · filter_upwards [Ioo_mem_nhds hk.1 hk.2] with m hm using (return_rate hm).deriv
    · simp only [gap,mul_zero,zero_add]
      change 2*k^2/sqrt (1-k^2)*(-Floquet.E k/(k^2*(1-k^2)))=_
      let D := sqrt (1-k^2)
      change 2*k^2/D*(-Floquet.E k/(k^2*(1-k^2)))= -K k/D^3
      calc
        _ = 2*k^2/D*(-Floquet.E k/(k^2*D^2)) := by rw [show D^2=1-k^2 from hsq]
        _ = _ := by rw [crit]; field_simp [hk.1.ne',show D≠0 from dp.ne'] <;> ring

private def qValue (k A : ℝ) := firstIntegral k A-secondIntegral k A
private def qSlope (k A : ℝ) := 1/speed k A-speed k A
private def speedSlope (k A : ℝ) := -k^2*sin A*cos A/speed k A

private theorem q_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A : ℝ) :
    HasDerivAt (qValue k) (qSlope k A) A :=
  (hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A)

private theorem amplitude_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A B : ℝ) :
    HasDerivAt (fun x => (geometricTarget k x B).1.1)
      (speed k B*((qSlope k A*speed k A-qValue k A*speedSlope k A)/(speed k A)^2)) A := by
  have H := ((q_rate hk A).div (hasDerivAt_speed_amplitude k A hk.1 hk.2) (speed_pos k hk.1 hk.2 A).ne').const_mul (speed k B)
  apply H.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => by
    change (geometricTarget k x B).1.1=speed k B*(qValue k x/speed k x)
    rw [geometric_target_components hk]
    dsimp [qValue]; ring

/-- Two first partials vanish on the coordinate slices through the critical
source, uniformly in the remaining amplitude and modulus. -/
theorem geometric_mixed_slices {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A B : ℝ) :
    HasDerivAt (fun x => (geometricTarget k x B).1.1) 0 π ∧
    HasDerivAt (fun y => (geometricTarget k A y).1.1) 0 (π/2) := by
  constructor
  · simpa [qSlope,speedSlope,speed] using amplitude_rate hk π B
  · have H := ((hasDerivAt_speed_amplitude k (π/2) hk.1 hk.2).const_mul (qValue k A)).div_const (speed k A)
    have H' := H.congr_of_eventuallyEq (f₁:=fun y => (geometricTarget k A y).1.1)
      (.of_forall fun y => congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) (geometric_target_components hk A y))
    simpa using H'

theorem critical_amplitude_curvature {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let U := fun A => (geometricTarget k A (π/2)).1.1
    HasDerivAt (deriv U) (K k*k^2*sqrt (1-k^2)) π := by
  intro U
  have ds : HasDerivAt (speed k) 0 π := by simpa using hasDerivAt_speed_amplitude k π hk.1 hk.2
  have sp : speed k π=1 := by simp [speed]
  have spB : speed k (π/2)=sqrt (1-k^2) := by simp [speed]
  have qs : qSlope k π=0 := by simp [qSlope,sp]
  have es : speedSlope k π=0 := by simp [speedSlope]
  have qv : qValue k π=K k := by change firstIntegral k π-secondIntegral k π=_; rw [q_pi k hk]; linarith
  have dd : HasDerivAt (speedSlope k) (-k^2) π := by
    apply ((((hasDerivAt_sin π).const_mul (-k^2)).mul (hasDerivAt_cos π)).div ds (sp ▸ one_ne_zero)).congr_deriv
    simp [sp]
  have qq : HasDerivAt (qSlope k) 0 π := by
    apply (((hasDerivAt_const π (1:ℝ)).div ds (sp ▸ one_ne_zero)).sub ds).congr_deriv
    simp
  have eq : deriv U=fun A => speed k (π/2)*((qSlope k A*speed k A-qValue k A*speedSlope k A)/(speed k A)^2) :=
    funext fun A => (amplitude_rate hk A (π/2)).deriv
  rw [eq]
  apply ((((qq.mul ds).sub ((q_rate hk π).mul dd)).div (ds.pow 2) (pow_ne_zero 2 (sp ▸ one_ne_zero))).const_mul (speed k (π/2))).congr_deriv
  simp [sp,qs,es,qv,spB]; ring

private def targetU (k A B : ℝ) := (geometricTarget k A B).1.1

/-- The diagonal second partials and one mixed partial for each pair, in
the order A,B,k. These are derivatives of the physical endpoint chart. -/
theorem critical_U_partials {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let U := targetU
    let B := π/2
    let h := sqrt (1-k^2)
    deriv (deriv (fun A => U k A B)) π=K k*k^2*h ∧
    deriv (deriv (U k π)) B=2*a k ∧
    deriv (deriv (fun m => U m π B)) k= -K k/h^3 ∧
    deriv (fun b => deriv (fun A => U k A b) π) B=0 ∧
    deriv (fun m => deriv (fun A => U m A B) π) k=0 ∧
    deriv (fun m => deriv (U m π) B) k=0 := by
  intro U B h
  refine ⟨(critical_amplitude_curvature hk crit).deriv,(critical_phase_curvature hk crit).2.deriv,
    (critical_modulus_curvature hk crit).2.deriv,?_,?_,?_⟩
  · have eq : (fun b => deriv (fun A => U k A b) π)=fun _ => 0 :=
      funext fun b => (geometric_mixed_slices hk π b).1.deriv
    rw [eq]; exact (hasDerivAt_const B (0:ℝ)).deriv
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const k (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with m hm using (geometric_mixed_slices hm π B).1.deriv
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const k (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with m hm using (geometric_mixed_slices hm π B).2.deriv

/-- Evaluate the U quadratic form from the six coordinate derivatives in
the regular/kernel frame. The first term depends only on the regular coordinate. -/
theorem geometric_U_quadratic {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) (z x y : ℝ) :
    let U := targetU
    let B := π/2
    let h := sqrt (1-k^2)
    let r := z/k-K k*y
    let w := k*(1-k^2)*y
    (deriv (deriv (fun A => U k A B)) π*r^2 + deriv (deriv (U k π)) B*x^2 +
      deriv (deriv (fun m => U m π B)) k*w^2)/2 +
      deriv (fun v => deriv (fun A => U k A v) π) B*r*x +
      deriv (fun m => deriv (fun A => U m A B) π) k*r*w +
      deriv (fun m => deriv (U m π) B) k*x*w =
      K k*h/2*z^2+a k*x^2+b k*y^2+c k*z*y := by
  intro U B h r w
  obtain ⟨aa,bb,mm,ab,am,bm⟩ := critical_U_partials hk crit
  dsimp only [U,B]
  rw [aa,bb,mm,ab,am,bm]
  have dp : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have sq : h^2=1-k^2 := sq_sqrt (by nlinarith [hk.1,hk.2])
  dsimp only [a,b,c,r,w]
  change (K k*k^2*h*(z/k-K k*y)^2+2*(K k*k^2/(2*h))*x^2+(-K k/h^3)*(k*(1-k^2)*y)^2)/2+
    0*_*_+0*_*_+0*_*_=_
  simp only [zero_mul,add_zero]
  rw [←sq,sqrt_sq dp.le]
  change _=K k*h/2*z^2+K k*k^2/(2*h)*x^2+K k*k^2*h*((K k)^2-1)/2*y^2+(-(K k)^2*k*h)*z*y
  field_simp [hk.1.ne',dp.ne']; ring

private def targetV (k A B : ℝ) := (geometricTarget k A B).1.2

/-- The actual V partials in the source amplitude chart and their evaluation
on the proposed regular/kernel frame. -/
theorem critical_regular_coordinate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (crit : K k=2*Floquet.E k) :
    let V := targetV
    let B := π/2
    let va := deriv (fun A => V k A B) π
    let vb := deriv (V k π) B
    let vk := deriv (fun m => V m π B) k
    va=k ∧ vb=0 ∧ vk=K k/(1-k^2) ∧ ∀ z x y : ℝ,
      va*(z/k-K k*y)+vb*x+vk*(k*(1-k^2)*y)=z := by
  intro V B va vb vk
  have pos : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have sp : speed k π=1 := by simp [speed]
  have dder : HasDerivAt (speed k) 0 π := by simpa using hasDerivAt_speed_amplitude k π hk.1 hk.2
  have qder : HasDerivAt (qValue k) 0 π := by simpa [qSlope,sp] using q_rate hk π
  have aa : va=k := by
    have H := (((((hasDerivAt_cos π).mul qder).neg.sub (dder.mul (hasDerivAt_sin π))).const_mul k).div dder (sp ▸ one_ne_zero))
    have ev : (fun A => V k A B) =ᶠ[𝓝 π] fun A =>
        k*(-(cos A*qValue k A)-speed k A*sin A)/speed k A := .of_forall fun A => by
      change (geometricTarget k A (π/2)).1.2=_
      rw [geometric_target_components hk]; simp [qValue]
    apply HasDerivAt.deriv
    exact (H.congr_of_eventuallyEq ev).congr_deriv (by simp [sp])
  have bb : vb=0 := by
    have eq (b) : V k π b=k*K k*sin b := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) (critical_phase_slice hk crit b)
    change deriv (V k π) (π/2)=_
    rw [funext eq]
    simpa using ((hasDerivAt_sin (π/2)).const_mul (k*K k)).deriv
  have kk : vk=K k/(1-k^2) := by
    have H := (((hasDerivAt_id' k).mul (Floquet.length_derivative hk).1).div_const 2)
    have ev : (fun m => V m π B) =ᶠ[𝓝 k] fun m => m*Floquet.length m/2 := by
      filter_upwards [Ioo_mem_nhds hk.1 hk.2] with m hm
      change (geometricTarget m π (π/2)).1.2=_
      rw [geometric_target_components hm,q_pi m hm]
      simp [speed,Floquet.length]; ring
    apply HasDerivAt.deriv
    apply (H.congr_of_eventuallyEq ev).congr_deriv
    dsimp [Floquet.length]; rw [crit]; field_simp [pos.ne']; ring
  refine ⟨aa,bb,kk,?_⟩
  intro z x y
  rw [aa,bb,kk]; field_simp [hk.1.ne',pos.ne']; ring

end JacobiConcrete.Umbilic
