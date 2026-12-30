import SE2Conjugate.PeriodLabel
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter
open scoped Topology

def formalClock (k a n : ℝ) := 2*k*(2*n*K k+firstIntegral k a)
def formalDrift (k a n : ℝ) := 2*n*(K k-E k)+firstIntegral k a-secondIntegral k a

/-- Subtracting the drift and transverse-amplitude rates cancels both moving
source coordinates. The coefficients are evaluated at the base point. -/
theorem period_elliptic_balance {k a n : ℝ → ℝ} {t kd ad nd : ℝ}
    (hk : k t ∈ Ioo (0:ℝ) 1) (dk : HasDerivAt k kd t)
    (da : HasDerivAt a ad t) (dn : HasDerivAt n nd t) :
    HasDerivAt (fun x => formalClock (k x) (a x) (n x) -
      2/k t * formalDrift (k x) (a x) (n x) -
      2*cos (a t)/speed (k t) (a t)*(k x*sin (a x)))
      (periodAction ((k t)^2)*nd) t := by
  have pair := dk.prodMk da
  have F := (hasStrictFDerivAt_firstIntegral (k t) (a t) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt t pair
  have B := (hasStrictFDerivAt_secondIntegral (k t) (a t) hk.1 hk.2).hasFDerivAt.comp_hasDerivAt t pair
  have Kd := (hasDerivAt_K (k t) hk.1 hk.2).comp t dk
  have Ed := (hasDerivAt_completeSecond (k t) hk.1 hk.2).comp t dk
  have Q := ((((dn.const_mul 2).mul (Kd.sub Ed)).add F).sub B)
  have T := (dk.const_mul 2).mul (((dn.const_mul 2).mul Kd).add F)
  have Y := dk.mul ((hasDerivAt_sin _).comp t da)
  apply ((T.sub (Q.const_mul (2/k t))).sub (Y.const_mul (2*cos (a t)/speed (k t) (a t)))).congr_deriv
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,integralDifferential_apply,
    periodAction,sqrt_sq hk.1.le,firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,weight,E]
  have hden : 1-(k t)^2 ≠ 0 := by nlinarith [hk.1,hk.2]
  field_simp [hk.1.ne',hden,(speed_pos _ hk.1 hk.2 _).ne']
  have D := speed_sq (k t) (a t) hk.1 hk.2
  have C := cos_sq_add_sin_sq (a t)
  grind

def angleRatio (w k a : ℝ) := w*speed k a/(k*sin a)
def branchSine (w k a : ℝ) := sqrt (1-angleRatio w k a^2)
def firstDirection (w k a : ℝ) :=
  sqrt (1-k^2*branchSine w k a^2)/speed k a
def secondDirection (w k a : ℝ) := k*branchSine w k a*cos a/speed k a
def offset (w k a : ℝ) := k*branchSine w k a*sin a

/-- Two length identities eliminate the derivatives of the endpoint direction
and transverse offset from the momentum pairing. -/
theorem period_direction_lengths {w k a : ℝ} (kw : 0<w)
    (hk : k ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2))
    (inside : angleRatio w k a < 1) :
    firstDirection w k a^2+secondDirection w k a^2=1+w^2 ∧
    offset w k a^2=(1+w^2)*(k*sin a)^2-w^2 := by
  let d := speed k a
  let h := angleRatio w k a
  let z := branchSine w k a
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp := speed_pos k hk.1 hk.2 a
  have ds := speed_sq k a hk.1 hk.2
  have hp : 0<h := div_pos (mul_pos kw dp) (mul_pos hk.1 sp)
  have zs : z^2=1-h^2 := sq_sqrt (by change h<1 at inside; nlinarith)
  have rad : 0<1-k^2*z^2 := by nlinarith [hk.1,hk.2,mul_nonneg (sq_nonneg k) (sq_nonneg h)]
  have he : h*(k*sin a)=w*d := div_mul_cancel₀ _ (mul_pos hk.1 sp).ne'
  have O : (k*z*sin a)^2=(1+w^2)*(k*sin a)^2-w^2 := by
    calc (k*z*sin a)^2 = (k*sin a)^2-(h*(k*sin a))^2 := by linear_combination k^2*sin a^2*zs
         _ = _ := by rw [he]; dsimp only [d]; linear_combination -w^2*ds
  refine ⟨?_,O⟩
  change (sqrt (1-k^2*z^2)/d)^2 + (k*z*cos a/d)^2=_
  rw [div_pow,div_pow,sq_sqrt rad.le]
  field_simp [show d≠0 from dp.ne']
  dsimp only [d]
  linear_combination k^2*z^2*(cos_sq_add_sin_sq a) - O - (1+w^2)*ds

private theorem projected_rate {q e f b y : ℝ → ℝ} {t g w c : ℝ}
    (gp : g≠0) (bp : b t≠0)
    (hq : DifferentiableAt ℝ q t) (he : DifferentiableAt ℝ e t)
    (hf : DifferentiableAt ℝ f t) (hb : DifferentiableAt ℝ b t)
    (hy : DifferentiableAt ℝ y t)
    (norm : ∀ᶠ x in 𝓝 t, e x^2+f x^2=g)
    (off : ∀ᶠ x in 𝓝 t, b x^2=g*y x^2-w^2)
    (align : f t*y t=c*b t) :
    HasDerivAt (fun x => e t/g*(q x*e x)+f t/g*(q x*f x+b x) -
      q x - c*y x) 0 t := by
  have E := he.hasDerivAt
  have F := hf.hasDerivAt
  have B := hb.hasDerivAt
  have Y := hy.hasDerivAt
  have normEq : (fun x => e x^2+f x^2) =ᶠ[𝓝 t] (fun _ => g) := norm
  have offEq : (fun x => b x^2) =ᶠ[𝓝 t] (fun x => g*y x^2-w^2) := off
  have N := ((E.pow 2).add (F.pow 2)).congr_of_eventuallyEq normEq.symm
  have N' := N.unique (hasDerivAt_const t g)
  have O := (B.pow 2).congr_of_eventuallyEq offEq.symm
  have O' := O.unique (((Y.pow 2).const_mul g).sub_const (w^2))
  have V := ((((hq.hasDerivAt.mul E).const_mul (e t/g)).add
    (((hq.hasDerivAt.mul F).add B).const_mul (f t/g))).sub hq.hasDerivAt).sub (Y.const_mul c)
  apply V.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at N' O'
  field_simp [gp]
  have dot : e t*deriv e t+f t*deriv f t=0 := by linarith only [N']
  have shift : f t*deriv b t=g*c*deriv y t := by
    apply mul_left_cancel₀ bp
    linear_combination f t/2*O' + g*deriv y t*align
  have nt : e t^2+f t^2=g := normEq.eq_of_nhds
  linear_combination deriv q t*nt + q t*dot + shift

def periodU (w k a n : ℝ) := formalDrift k a n * firstDirection w k a
def periodV (w k a n : ℝ) := formalDrift k a n * secondDirection w k a + offset w k a

/-- The direction and offset form gives the manuscript's two endpoint
coordinates and both momentum coefficients with the same signs. -/
theorem period_source_coordinates {w k a n : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    let q := formalDrift k a n
    let d := speed k a
    let z := branchSine w k a
    let D := sqrt (1-k^2*z^2)
    periodU w k a n = q*D/d ∧ periodV w k a n = k*z*(cos a*q+d*sin a)/d ∧
    2*firstDirection w k a/(k*(1+w^2)) = 2*D/(k*d*(1+w^2)) ∧
    2*secondDirection w k a/(k*(1+w^2)) = 2*z*cos a/(d*(1+w^2)) := by
  dsimp only [periodU,periodV,firstDirection,secondDirection,offset]
  have dp := (speed_pos k hk.1 hk.2 a).ne'
  have gp : 1+w^2≠0 := by positivity
  constructor
  · ring
  constructor
  · field_simp [dp]
  constructor <;> field_simp [dp,gp,hk.1.ne']

/-- Full first variation of the clock along any differentiable path in the
open source chart, including paths of noninteger period labels. -/
theorem period_moving_variation {w : ℝ} (hw : 0<w) {k a n : ℝ → ℝ} {t kd ad nd : ℝ}
    (hk : k t ∈ Ioo (0:ℝ) 1) (ha : a t ∈ Ioo (0:ℝ) (π/2))
    (inside : angleRatio w (k t) (a t) < 1)
    (dk : HasDerivAt k kd t) (da : HasDerivAt a ad t) (dn : HasDerivAt n nd t) :
    let u := 2*firstDirection w (k t) (a t)/(k t*(1+w^2))
    let v := 2*secondDirection w (k t) (a t)/(k t*(1+w^2))
    HasDerivAt (fun x => formalClock (k x) (a x) (n x) -
      u*periodU w (k x) (a x) (n x) - v*periodV w (k x) (a x) (n x))
      (periodAction ((k t)^2)*nd) t := by
  intro u v
  let d := fun x => speed (k x) (a x)
  let h := fun x => angleRatio w (k x) (a x)
  let z := fun x => branchSine w (k x) (a x)
  let e := fun x => firstDirection w (k x) (a x)
  let f := fun x => secondDirection w (k x) (a x)
  let b := fun x => offset w (k x) (a x)
  let y := fun x => k x*sin (a x)
  let q := fun x => formalDrift (k x) (a x) (n x)
  have kp := hk.1
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have dp : 0<d t := speed_pos _ hk.1 hk.2 _
  have hp : 0<h t := div_pos (mul_pos hw dp) (mul_pos kp sp)
  change h t<1 at inside
  have hrad : 0<1-h t^2 := by nlinarith
  have zs : z t^2=1-h t^2 := sq_sqrt hrad.le
  have zp : 0<z t := sqrt_pos.mpr hrad
  have krad : 0<1-k t^2*z t^2 := by nlinarith [hk.2,mul_nonneg (sq_nonneg (k t)) (sq_nonneg (h t))]
  have Kd := dk.differentiableAt
  have Ad := da.differentiableAt
  have Sd := Ad.sin
  have Cd := Ad.cos
  have dd : DifferentiableAt ℝ d t := ((Kd.pow 2 |>.mul (Sd.pow 2)).const_sub 1).sqrt (radicand_pos _ kp hk.2 _).ne'
  have hd : DifferentiableAt ℝ h t := (dd.const_mul w).div (Kd.mul Sd) (mul_pos kp sp).ne'
  have zd : DifferentiableAt ℝ z t := ((hd.pow 2).const_sub 1).sqrt hrad.ne'
  have ed : DifferentiableAt ℝ e t := ((((Kd.pow 2).mul (zd.pow 2)).const_sub 1).sqrt krad.ne').div dd dp.ne'
  have fd : DifferentiableAt ℝ f t := (((Kd.mul zd).mul Cd).div dd dp.ne')
  have bd : DifferentiableAt ℝ b t := (Kd.mul zd).mul Sd
  have yd : DifferentiableAt ℝ y t := Kd.mul Sd
  have pair := dk.prodMk da
  have F := (hasStrictFDerivAt_firstIntegral (k t) (a t) kp hk.2).hasFDerivAt.comp_hasDerivAt t pair
  have B := (hasStrictFDerivAt_secondIntegral (k t) (a t) kp hk.2).hasFDerivAt.comp_hasDerivAt t pair
  have compK := (hasDerivAt_K (k t) kp hk.2).comp t dk
  have compE := (hasDerivAt_completeSecond (k t) kp hk.2).comp t dk
  have qd : DifferentiableAt ℝ q t := (((((dn.const_mul 2).mul (compK.sub compE)).add F).sub B)).differentiableAt
  have localLengths : ∀ᶠ x in 𝓝 t, e x^2+f x^2=1+w^2 ∧ b x^2=(1+w^2)*y x^2-w^2 := by
    filter_upwards [Kd.continuousAt (isOpen_Ioo.mem_nhds hk),Ad.continuousAt (isOpen_Ioo.mem_nhds ha),
      hd.continuousAt.eventually_lt_const inside] with x kx ax hx
    exact period_direction_lengths hw kx ax hx
  have A : f t*y t = (k t*cos (a t)/d t)*b t := by
    dsimp [f,y,b,d,secondDirection,offset]; ring
  have gp : 1+w^2≠0 := by positivity
  have g := projected_rate gp (show b t≠0 from (mul_pos (mul_pos kp zp) sp).ne')
    qd ed fd bd yd (localLengths.mono fun _ h => h.1) (localLengths.mono fun _ h => h.2) A
  have balance := period_elliptic_balance hk dk da dn
  have total := balance.sub (g.const_mul (2/k t))
  rw [mul_zero,sub_zero] at total
  apply total.congr_of_eventuallyEq
  filter_upwards with x
  dsimp only [u,v,periodU,periodV,e,f,b,d,y,q,Pi.sub_apply]
  field_simp [kp.ne',gp]; ring

/-- The gap for a fixed target requires constancy only on the closed interval
being compared; the branch need not be fixed-target outside that interval. -/
theorem period_fixed_target_gap {w l r U V : ℝ} (hw : 0<w) (lr : l<r)
    {m a : ℝ → ℝ}
    (dom : ∀ t ∈ Icc l r, m t ∈ Ioo (0:ℝ) 1 ∧ a t ∈ Ioo (0:ℝ) (π/2) ∧
      angleRatio w (sqrt (m t)) (a t)<1)
    (smooth : ∀ t ∈ Icc l r, DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ a t)
    (fixed : ∀ t ∈ Icc l r, periodU w (sqrt (m t)) (a t) t = U ∧
      periodV w (sqrt (m t)) (a t) t = V) :
    let T := fun t => formalClock (sqrt (m t)) (a t) t
    T r-T l = ∫ t in l..r, periodAction (m t) ∧
    0<T r-T l ∧ T r-T l<4*(r-l) := by
  intro T
  apply period_branch_clock_gap lr (fun t ht => (smooth t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (dom t ht).1)
  intro t ht
  obtain ⟨hm,ha,inside⟩ := dom t ht
  obtain ⟨dm,da⟩ := smooth t ht
  let k := fun x => sqrt (m x)
  have kp : 0<k t := sqrt_pos.mpr hm.1
  have sq : (k t)^2=m t := sq_sqrt hm.1.le
  have kl : k t<1 := by nlinarith [hm.2]
  have dk := dm.hasDerivAt.sqrt hm.1.ne'
  have path := period_moving_variation (n:=id) hw ⟨kp,kl⟩ ha inside dk da.hasDerivAt (hasDerivAt_id' t)
  let u := 2*firstDirection w (k t) (a t)/(k t*(1+w^2))
  let v := 2*secondDirection w (k t) (a t)/(k t*(1+w^2))
  change HasDerivAt (fun x => T x-u*periodU w (k x) (a x) x-v*periodV w (k x) (a x) x)
    (periodAction ((k t)^2)*1) t at path
  rw [sq,mul_one] at path
  have restored := (path.hasDerivWithinAt (s:=Icc l r)).add_const (u*U+v*V)
  have agrees (x) (hx : x ∈ Icc l r) :
      T x = T x-u*periodU w (k x) (a x) x-v*periodV w (k x) (a x) x+(u*U+v*V) := by
    obtain ⟨hU,hV⟩ := fixed x hx
    change periodU w (k x) (a x) x=U at hU
    change periodV w (k x) (a x) x=V at hV
    rw [hU,hV]; ring
  have within : HasDerivWithinAt T (periodAction (m t)) (Icc l r) t :=
    restored.congr agrees (agrees t ht)
  have pair := dk.prodMk da.hasDerivAt
  have F := (hasStrictFDerivAt_firstIntegral (k t) (a t) kp kl).hasFDerivAt.comp_hasDerivAt t pair
  have Kd := (hasDerivAt_K (k t) kp kl).comp t dk
  have ct : DifferentiableAt ℝ T t := ((dk.const_mul 2).mul
    ((((hasDerivAt_id' t).const_mul 2).mul Kd).add F)).differentiableAt
  have unique := uniqueDiffOn_Icc lr t ht
  exact ct.hasDerivAt.congr_deriv ((ct.hasDerivAt.hasDerivWithinAt.derivWithin unique).symm.trans (within.derivWithin unique))

end JacobiConcrete.HalfTurn
