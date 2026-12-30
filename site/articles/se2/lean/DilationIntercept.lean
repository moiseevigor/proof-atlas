import SE2Conjugate.MovingPeriod

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

def dilationJ (c k a : ℝ) :=
  c*(secondIntegral k a-(1-k^2)*firstIntegral k a)
def dilationP (c k a t : ℝ) := t*cos a/(c*sin a*speed k a)

/-- The positive integral already occurs as the modulus derivative of F. -/
theorem dilation_core_integral {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    secondIntegral k a-(1-k^2)*firstIntegral k a-k^2*boundaryTerm k a =
    k^2*(1-k^2)*∫ x in (0:ℝ)..a, sin x^2/speed k x^3 := by
  have eqn := (hasDerivAt_firstIntegral_modulus k a hk.1 hk.2).unique
    (hasDerivAt_firstIntegral_modulus_integral k a hk.1 hk.2)
  have rearr (x : ℝ) : weightModulus k x = k*(sin x^2/speed k x^3) := by
    unfold weightModulus; ring
  simp_rw [rearr] at eqn
  rw [intervalIntegral.integral_const_mul] at eqn
  unfold firstModulusPrimitive at eqn
  have nz : 1-k^2 ≠ 0 := by nlinarith [hk.1,hk.2]
  field_simp [hk.1.ne',nz] at eqn
  linarith only [eqn]

/-- At fixed heading the intercept splits into a nonnegative integral
and a strictly positive endpoint term on the acute source chart. -/
theorem dilation_intercept_identity {w k a t : ℝ} (hw : 0<w)
    (hk : k ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2))
    (coord : t^2=(1+w^2)*(k*sin a)^2-w^2) :
    let c := sqrt (1+w^2)
    let I := dilationJ c k a-t*dilationP c k a t
    I = c*k^2*(1-k^2)*(∫ x in (0:ℝ)..a, sin x^2/speed k x^3) +
      w^2*cos a/(c*sin a*speed k a) ∧ 0<I := by
  intro c I
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp := speed_pos k hk.1 hk.2 a
  have co := cos_pos_of_mem_Ioo (show a∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,ha.1],ha.2⟩)
  have core := dilation_core_integral hk a
  have rearr : I=c*(secondIntegral k a-(1-k^2)*firstIntegral k a-k^2*boundaryTerm k a) +
      w^2*cos a/(c*sin a*speed k a) := by
    dsimp only [I,dilationJ,dilationP,boundaryTerm]
    field_simp [cp.ne',sp.ne',dp.ne']
    rw [←cs] at coord
    linear_combination -(cos a)*coord
  rw [core] at rearr
  constructor
  · rw [rearr]; ring
  · rw [rearr]
    have nonneg := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) ha.1.le
      (fun x _ => div_nonneg (sq_nonneg (sin x)) (pow_nonneg (speed_pos k hk.1 hk.2 x).le 3))
    have den : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (mul_pos (sq_pos_of_pos hw) co) (by positivity))

open Filter
open scoped Topology

/-- Both partial derivatives in the paper follow by allowing the modulus and
transverse coordinate to move at independent speeds. -/
theorem dilation_j_rate {w : ℝ} {k a u : ℝ → ℝ} {x kd ad ud : ℝ}
    (hk : k x ∈ Ioo (0:ℝ) 1) (ha : a x ∈ Ioo (0:ℝ) (π/2))
    (dk : HasDerivAt k kd x) (da : HasDerivAt a ad x) (du : HasDerivAt u ud x)
    (chart : ∀ᶠ v in 𝓝 x, u v^2=(1+w^2)*(k v*sin (a v))^2-w^2) :
    let c := sqrt (1+w^2)
    HasDerivAt (fun v => dilationJ c (k v) (a v))
      (c*firstIntegral (k x) (a x)/2*(2*k x*kd) +
       dilationP c (k x) (a x) (u x)*ud) x := by
  intro c
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp := speed_pos (k x) hk.1 hk.2 (a x)
  have den : 1-k x^2 ≠ 0 := by nlinarith [hk.1,hk.2]
  have C : (fun v => u v^2) =ᶠ[𝓝 x] (fun v => (1+w^2)*(k v*sin (a v))^2-w^2) := chart
  have Y := dk.mul ((hasDerivAt_sin _).comp x da)
  have H := ((du.pow 2).congr_of_eventuallyEq C.symm).unique
    (((Y.pow 2).const_mul (1+w^2)).sub_const (w^2))
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.mul_apply,Function.comp_apply] at H
  rw [←cs] at H
  have pair := dk.prodMk da
  have F := (hasStrictFDerivAt_firstIntegral (k x) (a x) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt x pair
  have E := (hasStrictFDerivAt_secondIntegral (k x) (a x) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt x pair
  apply ((E.sub (((dk.pow 2).const_sub 1).mul F)).const_mul c).congr_deriv
  simp only [integralDifferential_apply,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,weight,dilationP]
  field_simp [hk.1.ne',cp.ne',sp.ne',dp.ne',den]
  have ds := speed_sq (k x) (a x) hk.1 hk.2
  have trig := sin_sq_add_cos_sq (a x)
  grind

/-- The actual transverse-coordinate partial derivative in the acute inverse
chart, including the motion of the amplitude at fixed modulus. -/
theorem dilation_j_transverse {w k t : ℝ} (hw : 0<w) (hk : k ∈ Ioo (0:ℝ) 1)
    (inside : sqrt (t^2+w^2)/(sqrt (1+w^2)*k)<1) :
    let c := sqrt (1+w^2)
    let a := fun x : ℝ => arcsin (sqrt (x^2+w^2)/(c*k))
    HasDerivAt (fun x => dilationJ c k (a x)) (dilationP c k (a t) t) t := by
  intro c a
  let y := fun x : ℝ => sqrt (x^2+w^2)/(c*k)
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have rad (x : ℝ) : 0<x^2+w^2 := by positivity
  have yp (x : ℝ) : 0<y x := div_pos (sqrt_pos.mpr (rad x)) (mul_pos cp hk.1)
  have dy := ((((hasDerivAt_id' t).pow 2).add_const (w^2)).sqrt (rad t).ne').div_const (c*k)
  change y t<1 at inside
  have da := (hasDerivAt_arcsin (by linarith [yp t] : y t ≠ -1) inside.ne).comp t dy
  have acute : a t ∈ Ioo (0:ℝ) (π/2) := ⟨arcsin_pos.mpr (yp t),arcsin_lt_pi_div_two.mpr inside⟩
  have chart : ∀ᶠ x in 𝓝 t, x^2=(1+w^2)*(k*sin (a x))^2-w^2 := by
    have cont : ContinuousAt y t := dy.continuousAt
    filter_upwards [cont.eventually_lt_const inside] with x hx
    change x^2=(1+w^2)*(k*sin (arcsin (y x)))^2-w^2
    rw [sin_arcsin (by linarith [yp x]) hx.le,←cs]
    dsimp [y]; field_simp [cp.ne',hk.1.ne']; nlinarith [sq_sqrt (rad x).le]
  have H := dilation_j_rate (k:=fun _ => k) (a:=a) (u:=id) hk acute
    (hasDerivAt_const t k) da (hasDerivAt_id' t) chart
  simpa only [mul_zero,div_mul_eq_mul_div,zero_div,zero_add,id_eq,mul_one] using H

def signedDrift (ε k a n : ℝ) :=
  2*n*(K k-E k)+ε*(firstIntegral k a-secondIntegral k a)
def signedClock (ε k a n : ℝ) := 4*n*k*K k+ε*2*k*firstIntegral k a
def signedU (ε w k a n : ℝ) := signedDrift ε k a n*firstDirection w k a
def signedV (ε w k a n : ℝ) :=
  signedDrift ε k a n*secondDirection w k a+ε*offset w k a

/-- Reflection of output and label together transports the full differential
to the negative arc. The real-label theorem holds at either sign of the label. -/
theorem dilation_signed_variation {ε w : ℝ} (sign : ε^2=1) (hw : 0<w)
    {k a n : ℝ → ℝ} {x kd ad nd : ℝ} (hk : k x ∈ Ioo (0:ℝ) 1)
    (ha : a x ∈ Ioo (0:ℝ) (π/2)) (inside : angleRatio w (k x) (a x)<1)
    (dk : HasDerivAt k kd x) (da : HasDerivAt a ad x) (dn : HasDerivAt n nd x) :
    let u := 2*firstDirection w (k x) (a x)/(k x*(1+w^2))
    let v := 2*secondDirection w (k x) (a x)/(k x*(1+w^2))
    HasDerivAt (fun t => signedClock ε (k t) (a t) (n t) -
      u*signedU ε w (k t) (a t) (n t)-v*signedV ε w (k t) (a t) (n t))
      (periodAction (k x^2)*nd) x := by
  intro u v
  have H := (period_moving_variation hw hk ha inside dk da (dn.const_mul ε)).const_mul ε
  have rate : ε*(periodAction (k x^2)*(ε*nd))=periodAction (k x^2)*nd := by
    linear_combination periodAction (k x^2)*nd*sign
  rw [rate] at H
  apply H.congr_of_eventuallyEq
  filter_upwards with t
  change signedClock ε (k t) (a t) (n t)-u*signedU ε w (k t) (a t) (n t)-
    v*signedV ε w (k t) (a t) (n t)=ε*(formalClock (k t) (a t) (ε*n t)-
    u*periodU w (k t) (a t) (ε*n t)-v*periodV w (k t) (a t) (ε*n t))
  unfold signedClock signedU signedV periodU periodV formalClock signedDrift formalDrift
  rcases sq_eq_one_iff.mp sign with rfl | rfl <;> ring

/-- Euler decomposition before restriction to a dilation branch. -/
theorem dilation_clock_decomposition {k : ℝ} (hk : 0<k) (ε c a n : ℝ) (hc : 0<c) :
    signedClock ε k a n = 2*signedDrift ε k a n/k + n*periodAction (k^2) +
      ε*2*dilationJ c k a/(c*k) := by
  unfold signedClock signedDrift periodAction dilationJ
  rw [sqrt_sq hk.le]; field_simp [hk.ne',hc.ne']; ring

theorem dilation_source_momentum {w k a n ε : ℝ} (hw : 0<w)
    (hk : k ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2))
    (inside : angleRatio w k a<1) (hq : 0<signedDrift ε k a n) :
    let c := sqrt (1+w^2)
    let t := offset w k a
    let U := signedU ε w k a n
    let V := signedV ε w k a n
    let R := sqrt (U^2+(V-ε*t)^2)
    R=c*signedDrift ε k a n ∧ dilationP c k a t = (V-ε*t)/R ∧
    2*firstDirection w k a/(k*(1+w^2))=2*U/(c*k*R) ∧
    2*secondDirection w k a/(k*(1+w^2))=2*(V-ε*t)/(c*k*R) := by
  intro c t U V R
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp := speed_pos k hk.1 hk.2 a
  have norm := (period_direction_lengths hw hk ha inside).1
  have vert : V-ε*t=signedDrift ε k a n*secondDirection w k a := by
    dsimp [V,signedV,t]; ring
  have rad : R=c*signedDrift ε k a n := by
    unfold R; rw [vert]
    change sqrt ((signedDrift ε k a n*firstDirection w k a)^2+_) = _
    rw [show (signedDrift ε k a n*firstDirection w k a)^2+
        (signedDrift ε k a n*secondDirection w k a)^2=(c*signedDrift ε k a n)^2 by
          linear_combination (signedDrift ε k a n)^2*(norm-cs)]
    exact sqrt_sq (mul_pos cp hq).le
  refine ⟨rad,?_,?_,?_⟩ <;> rw [rad]
  · rw [vert]; dsimp [dilationP,t,offset,secondDirection]
    field_simp [sp.ne',cp.ne',dp.ne',hq.ne']
  · dsimp [U,signedU]; rw [←cs]; field_simp [cp.ne',hk.1.ne',hq.ne']
  · rw [vert,←cs]; field_simp [cp.ne',hk.1.ne',hq.ne']

/-- Differentiate the normalized travel time on an actual local scaling
branch. Both endpoint coordinates and the effective label scale together. -/
theorem dilation_normalized_clock_rate {ε w U₀ V₀ n₀ s : ℝ} (sign : ε^2=1)
    (hw : 0<w) (hs : 0<s) {k a : ℝ → ℝ} {kd ad : ℝ}
    (hk : k s ∈ Ioo (0:ℝ) 1) (ha : a s ∈ Ioo (0:ℝ) (π/2))
    (inside : angleRatio w (k s) (a s)<1) (dk : HasDerivAt k kd s) (da : HasDerivAt a ad s)
    (scale : ∀ᶠ x in 𝓝 s, signedU ε w (k x) (a x) (x*n₀)=x*U₀ ∧
      signedV ε w (k x) (a x) (x*n₀)=x*V₀) :
    let c := sqrt (1+w^2)
    let t := offset w (k s) (a s)
    let I := dilationJ c (k s) (a s)-t*dilationP c (k s) (a s) t
    HasDerivAt (fun x => signedClock ε (k x) (a x) (x*n₀)/x)
      (-ε*2*I/(c*k s*s^2)) s := by
  intro c t I
  let e := firstDirection w (k s) (a s)
  let f := secondDirection w (k s) (a s)
  let q := signedDrift ε (k s) (a s) (s*n₀)
  let u := 2*e/(k s*(1+w^2))
  let v := 2*f/(k s*(1+w^2))
  let T := fun x => signedClock ε (k x) (a x) (x*n₀)
  have cp : 0<c := sqrt_pos.mpr (by positivity)
  have cs : c^2=1+w^2 := sq_sqrt (by positivity)
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp := speed_pos (k s) hk.1 hk.2 (a s)
  have norm : e^2+f^2=1+w^2 := (period_direction_lengths hw hk ha inside).1
  have proj : dilationP c (k s) (a s) t=f/c := by
    dsimp [dilationP,t,offset,f,secondDirection]; field_simp [cp.ne',sp.ne',dp.ne']
  have dn : HasDerivAt (fun x : ℝ => x*n₀) n₀ s := by simpa using (hasDerivAt_id' s).mul_const n₀
  have H := dilation_signed_variation sign hw hk ha inside dk da dn
  have U := ((hasDerivAt_id' s).mul_const U₀).const_mul u
  have V := ((hasDerivAt_id' s).mul_const V₀).const_mul v
  have rate : HasDerivAt T (periodAction (k s^2)*n₀+u*U₀+v*V₀) s := by
    apply (((H.add U).add V).congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [scale] with x hx
    change T x=T x-u*signedU ε w (k x) (a x) (x*n₀)-v*signedV ε w (k x) (a x) (x*n₀)+u*(x*U₀)+v*(x*V₀)
    rw [hx.1,hx.2]; ring
  apply (rate.div (hasDerivAt_id' s) hs.ne').congr_deriv
  have hU : q*e=s*U₀ := scale.self_of_nhds.1
  have hV : q*f+ε*t=s*V₀ := scale.self_of_nhds.2
  have value : T s=2*q/k s+(s*n₀)*periodAction (k s^2)+ε*2*dilationJ c (k s) (a s)/(c*k s) :=
    dilation_clock_decomposition hk.1 ε c (a s) (s*n₀) cp
  rw [value]
  dsimp only [I,u,v]
  rw [proj,←cs]
  rw [←cs] at norm
  field_simp [cp.ne',hk.1.ne',hs.ne']
  linear_combination -2*e*hU - 2*f*hV + 2*q*norm

end JacobiConcrete.HalfTurn
