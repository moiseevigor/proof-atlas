import SE2Conjugate.CausticSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Real Set MeasureTheory
namespace JacobiConcrete
local notation "P" => (π/2)

/-- The reflected speeds have product at least the complementary modulus,
strictly greater wherever both trigonometric coordinates are nonzero. -/
theorem paired_complete_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    sqrt (1-k^2)*K k < secondIntegral k P := by
  let w := speed k
  let v := weight k
  let j := sqrt (1-k^2)
  have hrad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have jp : 0<j := sqrt_pos.mpr hrad
  have prod (t : ℝ) : (w t*w (P-t))^2 = j^2+(k^2*sin t*cos t)^2 := by
    rw [mul_pow]; dsimp [w,speed,j]
    rw [sq_sqrt (radicand_pos _ hk.1 hk.2 _).le,sq_sqrt (radicand_pos _ hk.1 hk.2 _).le,
      sq_sqrt hrad.le,sin_pi_div_two_sub]
    linear_combination -k^2*(sin_sq_add_cos_sq t)
  have pos (t : ℝ) : 0<w t := speed_pos _ hk.1 hk.2 t
  have id (t : ℝ) : (w t+w (P-t))-j*(v t+v (P-t)) =
      (w t+w (P-t))/(w t*w (P-t))*(w t*w (P-t)-j) := by
    change _-j*(1/w t+1/w (P-t))=_
    generalize hx : w t=x, hy : w (P-t)=y
    have nx : x≠0 := hx ▸ (pos t).ne'
    have ny : y≠0 := hy ▸ (pos (P-t)).ne'
    field_simp; ring
  have wc : Continuous w := speed_continuous k
  have vc : Continuous v := weight_continuous _ hk.1 hk.2
  have flip : Continuous (fun t : ℝ => P-t) := by fun_prop
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => j*(v t+v (P-t))) (g := fun t => w t+w (P-t))
    (a := (0:ℝ)) (b := P) (by positivity)
    ((continuous_const.mul (vc.add (vc.comp flip))).continuousOn (s := Icc 0 P))
    ((wc.add (wc.comp flip)).continuousOn)
    (fun t _ => by
      apply sub_nonneg.mp
      rw [id]
      refine mul_nonneg (div_nonneg (add_pos (pos _) (pos _)).le (mul_pos (pos _) (pos _)).le) (sub_nonneg.mpr ?_)
      nlinarith [prod t,sq_nonneg (k^2*sin t*cos t),mul_pos (pos t) (pos (P-t))])
    (by
      refine ⟨π/4,⟨by positivity,by linarith [pi_pos]⟩,?_⟩
      apply sub_pos.mp; rw [id]; refine mul_pos (div_pos (add_pos (pos _) (pos _)) (mul_pos (pos _) (pos _))) (sub_pos.mpr ?_)
      have sc : 0<k^2*sin (π/4)*cos (π/4) := by have := hk.1; rw [sin_pi_div_four,cos_pi_div_four]; positivity
      nlinarith [prod (π/4),sq_pos_of_pos sc,mul_pos (pos (π/4)) (pos (P-π/4))])
  change (∫ t in (0:ℝ)..P, j*(v t+v (P-t))) < ∫ t in (0:ℝ)..P,w t+w (P-t) at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (vc.intervalIntegrable _ _) ((show Continuous (fun t => v (P-t)) from vc.comp flip).intervalIntegrable _ _),
    intervalIntegral.integral_add (wc.intervalIntegrable _ _) ((show Continuous (fun t => w (P-t)) from wc.comp flip).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at h
  change j*(∫ t in (0:ℝ)..P,v t)<∫ t in (0:ℝ)..P,w t
  linarith only [h]

theorem critical_above_three_quarters {κ : ℝ} (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ P) : 3/4<κ^2 := by
  have h := paired_complete_bound hκ
  rw [hc] at h
  have ep : 0<secondIntegral κ P := lt_of_lt_of_le zero_lt_one (completeSecond_ge_one hκ)
  have hj : sqrt (1-κ^2)<1/2 := by nlinarith [mul_pos ep (show 0<(1:ℝ) by norm_num)]
  nlinarith [sq_sqrt (show 0≤1-κ^2 by nlinarith [hκ.1,hκ.2]),sqrt_nonneg (1-κ^2),
    mul_pos (sub_pos.mpr hj) (by positivity : 0<1/2+sqrt (1-κ^2))]

/-- The gap over cosine retains a uniform first-order remainder in 1−k². -/
theorem complete_second_margin {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    1+(1-k^2)*π/8 ≤ secondIntegral k P := by
  let δ := 1-k^2
  have sc := (continuous_sin.pow 2)
  have C : Continuous (fun t : ℝ => cos t+(δ/2)*sin t^2) := continuous_cos.add (continuous_const.mul sc)
  have H := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := P) (by positivity)
    (C.intervalIntegrable _ _) ((speed_continuous k).intervalIntegrable _ _)
    (fun t _ => by
      have hw : speed k t ^2=1-k^2*sin t^2 := sq_sqrt (radicand_pos _ hk.1 hk.2 t).le
      have w := speed_pos _ hk.1 hk.2 t
      have diff : cos t ≤ speed k t := by nlinarith [sin_sq_add_cos_sq t,mul_nonneg (show 0≤δ by dsimp [δ]; nlinarith [hk.1,hk.2]) (sq_nonneg (sin t))]
      have le := mul_nonneg (sub_nonneg.mpr diff)
        (show 0≤2-(speed k t+cos t) by linarith [speed_le_one k t,cos_le_one t])
      dsimp [δ] at *; nlinarith [sin_sq_add_cos_sq t])
  rw [intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _) ((show Continuous (fun t : ℝ => δ/2*sin t^2) from continuous_const.mul sc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_sin_sq,integral_cos] at H
  simp only [sin_pi_div_two,cos_pi_div_two,sin_zero,cos_zero,zero_mul,mul_zero,sub_zero,zero_add] at H
  change _≤∫ t in (0:ℝ)..P,speed k t
  dsimp [δ] at H; linarith only [H]

theorem drift_complement_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hm : 3/4<k^2) :
    2*(1-k^2)*(K k-secondIntegral k P)<3/4 := by
  let j := sqrt (1-k^2)
  have hr : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hj : 0<j := sqrt_pos.mpr hr
  have sq : j^2=1-k^2 := sq_sqrt hr.le
  let v := weight k
  let w := speed k
  have vc : Continuous v := weight_continuous _ hk.1 hk.2
  have wc : Continuous w := speed_continuous k
  have sc := continuous_sin.pow 2
  have H := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := P) (by positivity)
    ((vc.sub wc).intervalIntegrable _ _) ((continuous_const.mul sc).intervalIntegrable _ _)
    (f := fun t => v t-w t) (g := fun t => (k^2/j)*sin t^2)
    (fun t _ => by
      have wp : 0<w t := speed_pos _ hk.1 hk.2 t
      have ws : w t^2=1-k^2*sin t^2 := sq_sqrt (radicand_pos _ hk.1 hk.2 t).le
      have le : j≤w t := by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr (sin_sq_le_one t))]
      change 1/w t-w t≤_
      rw [show 1/w t-w t=k^2*sin t^2/w t by field_simp; nlinarith only [ws]]
      calc
        _ ≤ k^2*sin t^2/j := div_le_div_of_nonneg_left (by positivity) hj le
        _ = _ := by ring)
  rw [intervalIntegral.integral_sub (vc.intervalIntegrable _ _) (wc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_sin_sq] at H
  simp only [sin_pi_div_two,cos_pi_div_two,sin_zero,cos_zero,zero_mul,mul_zero,sub_zero,zero_add,sub_self] at H
  change K k-secondIntegral k P≤_ at H
  have half : j<1/2 := by nlinarith
  have poly : k^2*j<3/8 := by
    nlinarith [mul_pos (sub_pos.mpr half) (show 0<3/4-j/2-j^2 by nlinarith [mul_pos (sub_pos.mpr half) (by positivity : 0<1/2+j)])]
  have h := mul_le_mul_of_nonneg_left H (show 0≤2*(1-k^2) by linarith)
  have eq : 2*(1-k^2)*(k^2/j*(π/2/2))=π/2*(k^2*j) := by rw [← sq]; field_simp
  apply lt_of_le_of_lt h
  calc
    _ = π/2*(k^2*j) := by exact eq
    _ < π/2*(3/8) := mul_lt_mul_of_pos_left poly (by positivity)
    _ < _ := by linarith [pi_lt_four]
end JacobiConcrete

namespace JacobiFull
/-- Since dn ≥ |cn|, epsilon + sn is nondecreasing. This compares the
energy at the upper edge to the complete integral at the quarter period. -/
theorem energy_sine_monotone (J : JacobiFull) : Monotone (fun x => J.eps x+J.s x) := by
  have H (x : ℝ) := (J.heps x).add (J.hs x)
  apply monotone_of_deriv_nonneg (fun x => (H x).differentiableAt)
  intro x; rw [(H x).deriv]
  have hk : 0≤1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  have dom : -J.c x≤J.d x := by
    nlinarith [J.sd x,J.sc x,J.d_pos x,mul_nonneg hk (sq_nonneg (J.s x))]
  nlinarith [mul_nonneg (J.d_pos x).le (show 0≤J.d x+J.c x by linarith)]

theorem upper_edge_constraint (J : JacobiFull) (hk : 2*J.E<J.K) :
    let p := J.p1
    let s := J.s p
    let g := -J.c p
    let d := J.d p
    let e := J.eps p
    let q := J.toJacobiData.q p
    0<s ∧ 0<g ∧ 0<q ∧ 0<e ∧
    q*(g*d-e*s)=d*(g*e+s*d) := by
  dsimp only
  have hK := (J.pL_mem 0).1; norm_num at hK; change J.K<J.p0 at hK
  have h2 : J.p1<2*J.K := by simpa [p1] using (J.eL_lt_iff 0).2 hk
  have lo := hK.trans J.p0_lt_p1
  have s := J.signed_s_pos 0 (p := J.p1) (by constructor <;> norm_num <;> linarith)
  have c := J.c_sign 0 J.p1 (by constructor <;> norm_num <;> linarith [J.K_pos])
  norm_num at s c
  have pos := J.p0_pos.trans J.p0_lt_p1
  refine ⟨s,by linarith,J.toJacobiInit.q_pos pos,J.toJacobiInit.eps_pos pos,?_⟩
  have X : J.s J.p1*J.toJacobiData.α1 J.p1=0 := J.X_eL 0
  have a := (mul_eq_zero.mp X).resolve_left s.ne'
  unfold JacobiData.α1 at a
  unfold JacobiData.q
  linear_combination -a
end JacobiFull

namespace JacobiConcrete
local notation "P" => (π/2)
/-- No auxiliary amplitude cutoff is needed: the edge equation bounds sn,
while the complete integral controls epsilon+sn from below. -/
theorem supercritical_energy_bound {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (crit : 2*secondIntegral k P<K k) :
    let J := full k hk.1 hk.2
    3/2<J.eps J.p1 := by
  intro J
  have hc : 2*J.E<J.K := by dsimp [J]; rwa [full_E,full_K]
  obtain ⟨s,g,q,e,eq⟩ := J.upper_edge_constraint hc
  have d := J.d_pos J.p1
  have gap : J.eps J.p1*J.s J.p1 < -J.c J.p1*J.d J.p1 := by
    have H := mul_pos d (add_pos (mul_pos g e) (mul_pos s d))
    rw [← eq] at H
    exact sub_pos.mp ((mul_pos_iff_of_pos_left q).mp H)
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hK := (J.pL_mem 0).1; norm_num at hK; change J.K<J.p0 at hK
  have mono := J.energy_sine_monotone (hK.trans J.p0_lt_p1).le
  have ek := J.eps_odd 0; have sk := J.s_odd 0; norm_num at ek sk
  change J.eps J.K+J.s J.K≤J.eps J.p1+J.s J.p1 at mono
  rw [ek,sk] at mono
  have margin := complete_second_margin hk
  have ef : J.E=secondIntegral k P := full_E _ _ _
  rw [← ef] at margin
  have sum : 2+(1-k^2)/4<J.eps J.p1+J.s J.p1 := by
    nlinarith [mul_pos delta (show 0<π-2 by linarith [pi_gt_three])]
  have es := mul_lt_mul_of_pos_right (show 2-J.s J.p1<J.eps J.p1 by linarith) s
  have sd := J.sd J.p1
  change J.d J.p1^2=1-k^2*J.s J.p1^2 at sd
  nlinarith [J.sc J.p1,sq_nonneg (J.d J.p1+J.c J.p1),
    mul_nonneg delta.le (sq_nonneg (J.c J.p1)),mul_nonneg delta.le (show 0≤1-J.s J.p1^2 by nlinarith [J.sc J.p1,sq_nonneg (J.c J.p1)])]
end JacobiConcrete

namespace SE2UpperEdge
/-- The factor left after reducing the upper-slope derivative in the
Riccati coordinates of the upper seam. -/
def G (m r u : ℝ) :=
  (1-r)*(1+r*u^2)*(1+(2*r-1)*u^2)-(1-m)*r*u^2*(2-r*(1-u^2))^2

def minusF (m r u : ℝ) := 1+r*u^2*(1-r)+r^3*u^4+
    m*r^3*u^2*(1-u^2)+2*(1-m)*r^2*u^2

theorem minusF_pos {m r u : ℝ} (hm : m∈Ioo (0:ℝ) 1) (hr : r∈Ioo (0:ℝ) 1)
    (hu : u∈Ioo (0:ℝ) 1) : 0 < minusF m r u := by
  have h : 0<1-u^2 := by nlinarith [hu.1,hu.2]
  unfold minusF; have := hr.1; have := hm.1
  have := sub_pos.mpr hr.2; have := sub_pos.mpr hm.2; positivity

theorem scalar_margin {m e q d : ℝ} (he : 3/2<e) (hq : e<q) (hd : d∈Ioc (0:ℝ) 1)
    (hm : 1-m∈Ioo (0:ℝ) (1/4)) (drift : (1-m)*q<3/4) :
    0<e*q*(e^2-d^2)-(1-m)*d^2*(q+e)^2 := by
  have ep : 0<e := by linarith
  have qp : 0<q := ep.trans hq
  have d2 : d^2≤1 := by nlinarith [hd.1,hd.2]
  have h1 : (1-m)*d^2*(q+e)^2 ≤ (1-m)*(q+e)^2 := by
    calc
      _ ≤ ((1-m)*1)*(q+e)^2 := by gcongr; exact hm.1.le
      _ = _ := by ring
  have h2 : (q+e)^2 < q*(q+3*e) := by nlinarith [mul_pos ep (sub_pos.mpr hq)]
  have h3 : (1-m)*(q+3*e)<3/4+3/4*e := by nlinarith [mul_pos (sub_pos.mpr hm.2) ep]
  have h4 : 0<(e+1)*(2*e-3)*(2*e+1) := by
    have : 0<2*e-3 := by linarith
    positivity
  have pos : 0<e*(e^2-1)-3/4-3/4*e := by linarith only [h4]
  nlinarith [mul_nonneg (mul_pos ep qp).le (sub_nonneg.mpr d2),
    mul_lt_mul_of_pos_left h2 hm.1,mul_lt_mul_of_pos_left h3 qp,mul_pos qp pos]

theorem G_pos {m e q d r : ℝ} (he : 3/2<e) (hq : e<q) (hd : d∈Ioc (0:ℝ) 1)
    (hm : 1-m∈Ioo (0:ℝ) (1/4)) (drift : (1-m)*q<3/4) (hr : r∈Ioo (0:ℝ) 1)
    (edge : q*(1-r)=e*(1+r*(d/e)^2)) : 0<G m r (d/e) := by
  let u := d/e
  let δ := 1-m
  have ep : 0<e := by linarith
  have qp := ep.trans hq
  have up : 0<u := div_pos hd.1 ep
  have scalar := scalar_margin he hq hd hm drift
  have den : 0<e*q*(1-u^2)-δ*u^2*(q+e)^2 := by
    apply (mul_pos_iff_of_pos_right (sq_pos_of_pos ep)).mp
    have eq : (e*q*(1-u^2)-δ*u^2*(q+e)^2)*e^2 =
        e*q*(e^2-d^2)-(1-m)*d^2*(q+e)^2 := by dsimp [u,δ]; field_simp
    rwa [eq]
  have loss : 0<e*q*(1+(2*r-1)*u^2)-δ*r*u^2*(q+e)^2 := by
    nlinarith [mul_pos (mul_pos (mul_pos ep qp) hr.1) (sq_pos_of_pos up),
      mul_nonneg (mul_nonneg (mul_nonneg hm.1.le (sub_nonneg.mpr hr.2.le)) (sq_nonneg u)) (sq_nonneg (q+e))]
  have e1 : 1+r*u^2=(1-r)*q/e := (eq_div_iff ep.ne').2 (by linarith only [edge])
  have e2 : 2-r*(1-u^2)=(1-r)*(q+e)/e := (eq_div_iff ep.ne').2 (by linarith only [edge])
  change 0<G m r u
  unfold G; rw [e1,e2]
  have eq : (1-r)*((1-r)*q/e)*(1+(2*r-1)*u^2)-
      (1-m)*r*u^2*((1-r)*(q+e)/e)^2 =
      (1-r)^2/e^2*(e*q*(1+(2*r-1)*u^2)-δ*r*u^2*(q+e)^2) := by dsimp [δ]; field_simp
  rw [eq]; exact mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hr.2)) (sq_pos_of_pos ep)) loss
end SE2UpperEdge

namespace JacobiConcrete
local notation "P" => (π/2)

/-- The three estimates of the appendix refer to the actual SE(2) edge at
the alpha endpoint, with k compared to the unique critical modulus. -/
theorem supercritical_three_bounds {k κ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ P) (lt : κ<k) :
    let J := full k hk.1 hk.2
    3/4<κ^2 ∧ 3/2<J.eps J.p1 ∧ 2*(1-k^2)*(K k-secondIntegral k P)<3/4 := by
  intro J
  have m := critical_above_three_quarters hκ hc
  have gap := gap_strictAnti hκ hk lt
  have zero : normalizedGap κ=0 := by simp [normalizedGap,← hc]
  rw [zero] at gap
  have c : 2*secondIntegral k P<K k := by
    apply sub_neg.mp; exact (div_neg_iff.mp gap).resolve_left (by rintro ⟨_,h⟩; linarith [hk.1]) |>.1
  exact ⟨m,supercritical_energy_bound hk c,drift_complement_bound hk
    (by nlinarith [mul_pos (sub_pos.mpr lt) (add_pos hk.1 hκ.1)])⟩

set_option maxHeartbeats 650000 in
theorem upper_edge_sign {k κ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ P) (lt : κ<k) :
    let J := full k hk.1 hk.2
    let p := J.p1
    let r := J.eps p*J.s p/((-J.c p)*J.d p)
    let u := J.d p/J.eps p
    0<SE2UpperEdge.minusF (k^2) r u * SE2UpperEdge.G (k^2) r u := by
  intro J p r u
  obtain ⟨m,e,drift⟩ := supercritical_three_bounds hk hκ hc lt
  have gap := gap_strictAnti hκ hk lt
  have zero : normalizedGap κ=0 := by simp [normalizedGap,← hc]
  rw [zero] at gap
  have crit : 2*J.E<J.K := by
    dsimp [J]; rw [full_E,full_K]
    exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ hk.1).mp gap)
  obtain ⟨s,g,q,ep,eq⟩ := J.upper_edge_constraint crit
  let Q := J.toJacobiData.q p
  let E := J.eps p
  let d := J.d p
  have dp : 0<d := J.d_pos _
  have den := mul_pos g dp
  have rr : r∈Ioo (0:ℝ) 1 := ⟨div_pos (mul_pos ep s) den,(div_lt_one den).2 (by
    have pos := mul_pos dp (add_pos (mul_pos g ep) (mul_pos s dp))
    rw [← eq] at pos; exact sub_pos.mp ((mul_pos_iff_of_pos_left q).mp pos))⟩
  have edge : Q*(1-r)=E*(1+r*(d/E)^2) := by
    have cn : J.c J.p1≠0 := by linarith
    have dn := (J.d_pos J.p1).ne'
    dsimp [Q,r,d,E,p]; field_simp [cn,dn,ep.ne']
    linear_combination -eq
  have bigger : E<Q := by
    have ur : 0<r*(d/E)^2 := mul_pos rr.1 (sq_pos_of_pos (div_pos dp ep))
    nlinarith [mul_pos q rr.1,mul_pos ep ur]
  have d1 : d≤1 := by nlinarith [J.sd p,mul_nonneg (sq_nonneg J.k) (sq_nonneg (J.s p))]
  have uu : u∈Ioo (0:ℝ) 1 := ⟨div_pos dp ep,(div_lt_one ep).2 (by change d<E; linarith)⟩
  have M : 1-k^2∈Ioo (0:ℝ) (1/4) := ⟨by nlinarith [hk.1,hk.2],by nlinarith [mul_pos (sub_pos.mpr lt) (add_pos hk.1 hκ.1)]⟩
  have Qmax := J.toJacobiInit.q_monotone J.p1_le
  have ev := J.eps_even 1; norm_num at ev
  change Q≤2*J.K-J.eps (2*J.K) at Qmax
  rw [ev] at Qmax
  have lim : (1-k^2)*Q<3/4 := by
    change Q≤2*(K k)-2*J.E at Qmax
    rw [show J.E=secondIntegral k P from full_E _ _ _] at Qmax
    nlinarith [mul_le_mul_of_nonneg_left Qmax M.1.le]
  exact mul_pos (SE2UpperEdge.minusF_pos ⟨sq_pos_of_pos hk.1,by nlinarith [M.1]⟩ rr uu)
    (SE2UpperEdge.G_pos e bigger ⟨dp,d1⟩ M lim rr edge)
end JacobiConcrete

namespace JacobiFull
/-- All three normalized edge identities, at the same endpoint used by
the supercritical sign test. -/
theorem upper_edge_ratios (J : JacobiFull) (hk : 2*J.E<J.K) :
    let p := J.p1
    let e := J.eps p
    let d := J.d p
    let r := e*J.s p/((-J.c p)*d)
    let u := d/e
    J.toJacobiData.a p=sqrt (1+r^2*u^2)/(1+r*u^2) ∧
    J.toJacobiData.q p/e=(1+r*u^2)/(1-r) ∧ p/e=(2-r*(1-u^2))/(1-r) := by
  intro p e d r u
  let g := -J.c p
  let s := J.s p
  let q := J.toJacobiData.q p
  obtain ⟨hs,hg,hq,he,H⟩ := J.upper_edge_constraint hk
  change q*(g*d-e*s)=d*(g*e+s*d) at H
  have hd : 0<d := J.d_pos _
  have ge : 0<g := hg
  have ep : 0<e := he
  have ru : r*u=s/g := by change (e*s/(g*d))*(d/e)=_; field_simp
  have rp : 0<r := div_pos (mul_pos ep hs) (mul_pos ge hd)
  have rr : r<1 := (div_lt_one (mul_pos ge hd)).2 (by
    have h := mul_pos hd (add_pos (mul_pos ge ep) (mul_pos hs hd)); rw [← H] at h
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hq).mp h))
  have edge : q*(1-r)=e*(1+r*u^2) := by
    change q*(1-e*s/(g*d))=e*(1+(e*s/(g*d))*(d/e)^2)
    field_simp [ge.ne',hd.ne',ep.ne']; linear_combination H
  have unit : sqrt (1+r^2*u^2)=1/g := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (one_div_nonneg.mpr ge.le)).mp
    rw [sq_sqrt (by positivity),← mul_pow,ru]; field_simp [ge.ne']
    dsimp [g,s]; nlinarith [J.sc p]
  have b : J.toJacobiData.b p=g+u*s := by
    change -(J.c p*e-J.d p*s)/e= -J.c p+(J.d p/e)*s; field_simp; ring
  have sb : s=r*u*g := by rw [ru]; field_simp
  rw [sb] at b
  have z : J.toJacobiData.a p*J.toJacobiData.b p=1 := by
    let B := J.leftBracket 0
    change B.toJacobiData.z B.p1=1; rw [B.z_p1,show B.ε=1 from rfl]; norm_num
  have qp : p=q+e := by change p=(p-e)+e; ring
  have r1 := (sub_pos.mpr rr).ne'
  have r2 : 0<1+r*u^2 := by positivity
  constructor
  · rw [unit,eq_div_iff r2.ne',eq_div_iff ge.ne',b] at *
    linear_combination z
  constructor
  · exact (div_eq_div_iff ep.ne' r1).2 (by linarith only [edge])
  · apply (div_eq_div_iff ep.ne' r1).2; rw [qp]; linarith only [edge]
end JacobiFull

namespace JacobiConcrete
/-- The supercritical constraint in the amplitude chart. -/
def upperEdgeX (k A : ℝ) :=
  let p := firstIntegral k A
  let e := secondIntegral k A
  let d := speed k A
  sin A*(cos A*d*(p-2*e)+sin A*(d^2+e*(p-e)))

theorem upperEdgeX_eq {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (A : ℝ) :
    upperEdgeX k A=(full k hk.1 hk.2).toJacobiData.X (firstIntegral k A) := by
  change _=sin (amplitude k hk.1 hk.2 (firstIntegral k A))*_
  unfold upperEdgeX
  change _=sin (amplitude k hk.1 hk.2 (firstIntegral k A))*
    (cos (amplitude k hk.1 hk.2 (firstIntegral k A))*speed k (amplitude k hk.1 hk.2 (firstIntegral k A))*
      (firstIntegral k A-2*secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A)))+
      sin (amplitude k hk.1 hk.2 (firstIntegral k A))*
      (speed k (amplitude k hk.1 hk.2 (firstIntegral k A))^2+secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A))*
      (firstIntegral k A-secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A)))))
  rw [amplitude_integral]

theorem upper_edge_transverse {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (crit : 2*secondIntegral k (π/2)<K k) :
    let J := full k hk.1 hk.2
    let p := J.p1
    let A := amplitude k hk.1 hk.2 p
    upperEdgeX k A=0 ∧ HasDerivAt (upperEdgeX k)
      (-(J.s p*J.eps p*J.toJacobiData.f1 p)/J.d p^2) A ∧ deriv (upperEdgeX k) A<0 := by
  intro J p A
  have hc : 2*J.E<J.K := by dsimp [J]; rwa [full_E,full_K]
  have h := J.upper_edge_constraint hc
  have s : 0<J.s p := h.1
  have e : 0<J.eps p := h.2.2.2.1
  have d := J.d_pos p
  have f := J.signed_f1_pos_cell 0 (p := p) ⟨J.p0_lt_p1,(J.eL_le 0).trans_lt ((J.bR_mem 0).1.trans ((J.bR_mem 0).2.trans (J.pL_succ_mem 0).1))⟩
  norm_num at f
  have zero : J.s p*J.toJacobiData.α1 p=0 := J.X_eL 0
  have az := (mul_eq_zero.mp zero).resolve_left s.ne'
  have dx := ((J.hs p).mul (((J.toJacobiData.hasDerivAt_α1_div_d p d.ne').mul (J.hd p))))
  have sf : (fun x => J.s x * ((J.toJacobiData.α1 x/J.d x)*J.d x))=J.toJacobiData.X := by
    funext x; simp [JacobiData.X,(J.d_pos x).ne']
  change HasDerivAt (fun x => J.s x * ((J.toJacobiData.α1 x/J.d x)*J.d x)) _ p at dx
  rw [sf] at dx
  have eq := integral_amplitude k hk.1 hk.2 p
  have id : upperEdgeX k = J.toJacobiData.X ∘ firstIntegral k := funext (upperEdgeX_eq hk)
  rw [id,Function.comp_apply,eq]
  refine ⟨zero,?_⟩
  have dh := dx.comp_of_eq A (hasDerivAt_firstIntegral k hk.1 hk.2 A) eq.symm
  have slope : HasDerivAt (J.toJacobiData.X ∘ firstIntegral k) (-(J.s p*J.eps p*J.toJacobiData.f1 p)/J.d p^2) A := by
    apply dh.congr_deriv
    change (_*(J.toJacobiData.α1 p/J.d p*J.d p)+J.s p*(_*J.d p+(J.toJacobiData.α1 p/J.d p)*_))*(1/J.d p)=_
    rw [az]; field_simp; ring
  exact ⟨slope,slope.deriv ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (mul_pos s e) f)) (sq_pos_of_pos d)⟩
end JacobiConcrete

namespace JacobiConcrete
/-- The reflected-energy notation of the appendix and the time-coordinate
version agree exactly. -/
theorem appendix_edge_bounds {k κ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hκ : κ∈Ioo (0:ℝ) 1)
    (hc : K κ=2*secondIntegral κ (π/2)) (lt : κ<k) :
    let J := core k hk.1 hk.2
    let x := 2*J.K-J.toJacobiFull.p1
    x∈Ioo 0 J.K ∧ 3/4<κ^2 ∧ 3/2<2*J.E-J.eps x ∧ 2*(1-k^2)*(J.K-J.E)<3/4 := by
  intro J x
  obtain ⟨m,e,d⟩ := supercritical_three_bounds hk hκ hc lt
  have E : J.E=secondIntegral k (π/2) := full_E _ _ _
  have gap := gap_strictAnti hκ hk lt
  rw [show normalizedGap κ=0 by simp [normalizedGap,← hc]] at gap
  have hc' : 2*J.E<J.K := by rw [E]; change 2*secondIntegral k (π/2)<K k; exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ hk.1).mp gap)
  have hi : J.toJacobiFull.p1<2*J.K := by change J.toJacobiFull.p1<2*J.toJacobiFull.K; simpa [JacobiFull.p1] using (J.toJacobiFull.eL_lt_iff 0).2 hc'
  have lo := (J.toJacobiFull.pL_mem 0).1; norm_num at lo
  change J.K<J.toJacobiFull.p0 at lo
  have reflection :=  J.eps_shift (-J.toJacobiFull.p1)
  rw [JacobiCore.Addition.epsilon_neg] at reflection
  have id : 2*J.E-J.eps x=J.eps J.toJacobiFull.p1 := by
    rw [show x= -J.toJacobiFull.p1+2*J.K by dsimp [x]; ring,reflection]; ring
  exact ⟨⟨sub_pos.mpr hi,by dsimp [x]; linarith [lo.trans J.toJacobiFull.p0_lt_p1]⟩,m,by rw [id]; exact e,by rw [E]; exact d⟩
end JacobiConcrete
