import SE2Conjugate.OscillatingPositiveSeam

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- A normalized midpoint and positive half-time in cell n reach the
target (0,V,σw) for the signed parameter w. -/
theorem oscillating_signed_chart_exists {V σ : ℝ} (w : ℝ) (target : V≠0)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) :
    ∃ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (τ p : ℝ),
      let J := core k hk.1 hk.2
      0≤τ ∧ τ<4*J.K ∧ 0<p ∧ |p-2*(n:ℝ)*J.K|<J.K ∧
      oscillatingChart J σ (τ-p) p=(0,V,σ*w) := by
  obtain ⟨k,⟨hk,rad⟩,_⟩ := oscillating_signed_unique_modulus w (abs_pos.mpr target) n cell
  let ρ := -arctan (w/sqrt (1-k^2))
  have offset : ρ ∈ Ioo (-(π/2)) (π/2) := ⟨by dsimp [ρ];linarith [arctan_lt_pi_div_two (w/sqrt (1-k^2))],
    by dsimp [ρ];linarith [neg_pi_div_two_lt_arctan (w/sqrt (1-k^2))]⟩
  let A := (n:ℝ)*π+ρ
  let J := core k hk.1 hk.2
  let p := firstIntegral k A
  let e := (-1:ℝ)^n
  have ee : e^2=1 := neg_one_pow_sq n
  let b := -σ*e*(V/|V|)
  have bv : b^2=1 := by dsimp [b]; rw [mul_pow,mul_pow,neg_sq,sign,ee,div_pow,sq_abs,div_self (pow_ne_zero 2 target)];ring
  obtain ⟨τ,⟨phase,hS,hC⟩,_⟩ := signed_phase hk (s:=k*b) (c:=0) (by rw [mul_pow,bv];ring)
  have midS : J.s τ=b := mul_left_cancel₀ hk.1.ne' hS
  have midC : J.c τ=0 := (mul_eq_zero.mp hC).resolve_left hk.1.ne'
  have midD : J.d τ=sqrt (1-k^2) := by
    apply (sq_eq_sq₀ (J.d_pos _).le (sqrt_nonneg _)).mp
    rw [sq_sqrt (by nlinarith [hk.1,hk.2])]
    have H := J.sd τ; rw [midS,bv,mul_one] at H;exact H
  have sp : J.s p=e*sin ρ := by
    change sin (amplitude k _ _ (firstIntegral k A))=_
    rw [amplitude_integral,show A=ρ+n*π by dsimp [A];ring,sin_add_nat_mul_pi]
  have cp : J.c p=e*cos ρ := by
    change cos (amplitude k _ _ (firstIntegral k A))=_
    rw [amplitude_integral,show A=ρ+n*π by dsimp [A];ring,cos_add_nat_mul_pi]
  have time : p=2*n*J.K+firstIntegral k ρ := by
    apply (amplitude_strictMono k hk.1 hk.2).injective
    rw [show 2*n*J.K+firstIntegral k ρ=firstIntegral k ρ+2*n*K k by change 2*n*K k+firstIntegral k ρ=_;ring,
      amplitude_half_turns hk,amplitude_integral]
    rw [amplitude_integral];dsimp [A];ring
  have ap : 0<A := by
    have one : (1:ℝ)≤n := by exact_mod_cast cell
    dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right one pi_pos.le,offset.1,pi_pos]
  have pp := firstIntegral_strictMono k hk.1 hk.2 ap
  rw [firstIntegral_zero] at pp
  have band : |p-2*(n:ℝ)*J.K|<J.K := by
    rw [time,add_sub_cancel_left,abs_lt]
    have negK := integral_half_shift hk (-(π/2))
    rw [show -(π/2)+π=π/2 by ring] at negK
    change K k=firstIntegral k (-(π/2))+2*K k at negK
    change -K k<firstIntegral k ρ ∧ firstIntegral k ρ<K k
    exact ⟨by linarith [firstIntegral_strictMono k hk.1 hk.2 offset.1],
      firstIntegral_strictMono k hk.1 hk.2 offset.2⟩
  refine ⟨k,hk,τ,p,phase.1,phase.2,pp,band,?_⟩
  have fact := oscillating_adverse_factor hk w n
  change (k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/(k*cos A)=e*adverseSeamLevel n w k at fact
  rw [rad] at fact
  have pe : J.eps p=secondIntegral k A := by change secondIntegral k (amplitude k _ _ (firstIntegral k A))=_;rw [amplitude_integral]
  have dA : J.d p=speed k A := by change speed k (amplitude k _ _ (firstIntegral k A))=_;rw [amplitude_integral]
  have cA : J.c p=cos A := by change cos (amplitude k _ _ (firstIntegral k A))=_;rw [amplitude_integral]
  have sA : J.s p=sin A := by change sin (amplitude k _ _ (firstIntegral k A))=_;rw [amplitude_integral]
  change oscillatingChart J σ (τ-p) p=(0,V,σ*w)
  unfold oscillatingChart
  simp only [sub_add_cancel,midC,midS,midD,mul_zero,zero_div,Prod.mk.injEq,true_and]
  constructor
  · rw [cA,sA,dA,pe]
    change -σ*(k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))*b/(k*cos A)=V
    calc
      _ = -σ*b*((k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/(k*cos A)) := by ring
      _ = V := by rw [fact];dsimp [b];field_simp [(abs_pos.mpr target).ne'];grind only
  · have nz : e≠0 := by intro z;rw [z] at ee;norm_num at ee
    have ch := cos_pos_of_mem_Ioo offset
    have sh : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
    have ratio : sin ρ/cos ρ= -(w/sqrt (1-k^2)) := by rw [←tan_eq_sin_div_cos,tan_neg,tan_arctan]
    rw [sp,cp,(div_eq_iff ch.ne').mp ratio]
    field_simp [nz,ch.ne',sh.ne']

/-- Recover the signed scalar level from any source in the open cell. -/
theorem oscillating_signed_recover {w V σ k τ p : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (sign : σ^2=1) (n : ℕ) (hp : 0<p) (band : |p-2*n*K k|<K k)
    (target : oscillatingChart (core k hk.1 hk.2) σ (τ-p) p=(0,V,σ*w)) :
    let A := n*π-arctan (w/sqrt (1-k^2))
    let J := core k hk.1 hk.2
    p=firstIntegral k A ∧ adverseSeamLevel n w k=|V| ∧ J.c τ=0 ∧
      -σ*((-1:ℝ)^n*|V|)*J.s τ=V := by
  intro A J
  let r := p-2*n*K k
  let a := amplitude k hk.1 hk.2 r
  let e := (-1:ℝ)^n
  have en : e≠0 := pow_ne_zero _ (by norm_num)
  have ea : |e|=1 := by simp [e,abs_pow]
  have F := integral_amplitude k hk.1 hk.2 r
  have negK := integral_half_shift hk (-(π/2))
  rw [show -(π/2)+π=π/2 by ring] at negK
  change K k=firstIntegral k (-(π/2))+2*K k at negK
  have ord := firstIntegral_strictMono k hk.1 hk.2
  obtain ⟨lo,hi⟩ := abs_lt.mp band
  have inside : a∈Ioo (-(π/2)) (π/2) := by
    constructor <;> apply ord.lt_iff_lt.mp
    · change firstIntegral k _ < firstIntegral k (amplitude k _ _ r);rw [F];dsimp [r];linarith
    · change firstIntegral k (amplitude k _ _ r)<K k;rw [F];exact hi
  have cospos := cos_pos_of_mem_Ioo inside
  have amp : amplitude k hk.1 hk.2 p=a+n*π := by
    convert amplitude_half_turns hk r n using 2; dsimp [r];ring
  have cp : J.c p=e*cos a := by change cos (amplitude k _ _ p)=_;rw [amp,cos_add_nat_mul_pi]
  have sp : J.s p=e*sin a := by change sin (amplitude k _ _ p)=_;rw [amp,sin_add_nat_mul_pi]
  have den := mul_ne_zero hk.1.ne' (cp ▸ mul_ne_zero en cospos.ne')
  change oscillatingChart J σ (τ-p) p=(0,V,σ*w) at target
  unfold oscillatingChart at target
  simp only [sub_add_cancel,Prod.mk.injEq] at target
  obtain ⟨x,y,z⟩ := target
  have cz : J.c τ=0 := by
    change (p-J.eps p)*J.c τ/(k*J.c p)=0 at x
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp x).resolve_right den)).resolve_left
      (J.toJacobiFull.toJacobiInit.q_pos hp).ne'
  let h := sqrt (1-k^2)
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hpos : 0<h := sqrt_pos.mpr delta
  have ss : J.s τ^2=1 := by have H := J.sc τ;rw [cz] at H;linarith
  have ds : J.d τ=h := by
    apply (sq_eq_sq₀ (J.d_pos _).le hpos.le).mp
    have H := J.sd τ;rw [ss,mul_one] at H
    exact H.trans (sq_sqrt delta.le).symm
  have sig : σ≠0 := by intro Z;rw [Z] at sign;norm_num at sign
  rw [sp,cp,ds] at z
  have tangent : tan a= -(w/h) := by
    rw [tan_eq_sin_div_cos]
    field_simp [cospos.ne',hpos.ne']
    have H := (div_eq_iff (mul_ne_zero en cospos.ne')).mp z
    apply mul_left_cancel₀ (mul_ne_zero sig en)
    linear_combination -H
  have angle : a= -arctan (w/h) := by rw [←arctan_tan inside.1 inside.2,tangent,arctan_neg]
  have ampA : amplitude k hk.1 hk.2 p=A := by rw [amp,angle];dsimp [A,h];ring
  have time : p=firstIntegral k A := by rw [←ampA,integral_amplitude]
  have fact := oscillating_adverse_factor hk w n
  change (k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/(k*cos A)=e*adverseSeamLevel n w k at fact
  change -σ*(k^2*cos (amplitude k _ _ p)*sin (amplitude k _ _ p)+speed k (amplitude k _ _ p)*
    (p-secondIntegral k (amplitude k _ _ p)))*J.s τ/(k*cos (amplitude k _ _ p))=V at y
  rw [ampA,time] at y
  have signed : -σ*(e*adverseSeamLevel n w k)*J.s τ=V := by rw [←fact];linear_combination y
  have pos : 0 < adverseSeamLevel n w k := by
    have e2 : e^2=1 := neg_one_pow_sq n
    have qpos := J.toJacobiFull.oscillating_f2_positive hp
    change 0<k^2*cos (amplitude k _ _ p)*sin (amplitude k _ _ p)+speed k (amplitude k _ _ p)*
      (p-secondIntegral k (amplitude k _ _ p)) at qpos
    rw [ampA,time] at qpos
    have cA : cos A=e*cos a := by rw [←ampA,amp,cos_add_nat_mul_pi]
    rw [cA] at fact
    have prod := (div_eq_iff (mul_ne_zero hk.1.ne' (mul_ne_zero en cospos.ne'))).mp fact
    rw [cA] at qpos
    have H : 0 < adverseSeamLevel n w k*(k*cos a) := by
      calc
        0 < _ := qpos
        _ = _ := prod
        _ = _ := by linear_combination k*cos a*adverseSeamLevel n w k*e2
    exact pos_of_mul_pos_left H (mul_pos hk.1 cospos).le
  have us : |J.s τ|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,ss];norm_num)
  have sg : |σ|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sign];norm_num)
  have level := congrArg abs signed
  simp only [abs_mul,abs_neg,sg,ea,us,one_mul,mul_one,abs_of_pos pos] at level
  exact ⟨time,level,cz,level ▸ signed⟩

/-- Exactly one normalized oscillating chart source reaches the signed
seam target for each positive cell and fixed rotation sign. -/
theorem oscillating_signed_unique_source {V σ : ℝ} (w : ℝ) (target : V≠0)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) :
    ∃! z : ℝ×ℝ×ℝ, ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ |z.2.2-2*n*J.K|<J.K ∧
      oscillatingChart J σ (z.2.1-z.2.2) z.2.2=(0,V,σ*w) := by
  obtain ⟨k,hk,τ,p,lo,hi,hp,band,hit⟩ := oscillating_signed_chart_exists w target sign n cell
  refine ⟨(k,τ,p),⟨hk,⟨lo,hi⟩,hp,band,hit⟩,?_⟩
  rintro ⟨j,v,t⟩ ⟨hj,phase',ht,band',hit'⟩
  have a := oscillating_signed_recover hk sign n hp band hit
  have b := oscillating_signed_recover hj sign n ht band' hit'
  have unique := oscillating_signed_unique_modulus w (abs_pos.mpr target) n cell
  have same := unique.unique ⟨hj,b.2.1⟩ ⟨hk,a.2.1⟩
  change j=k at same
  subst j
  have time : t=p := b.1.trans a.1.symm
  subst t
  let J := core k hk.1 hk.2
  have sig : σ≠0 := by intro Z; rw [Z] at sign; norm_num at sign
  have coeff : -σ*((-1:ℝ)^n*|V|)≠0 := mul_ne_zero (neg_ne_zero.mpr sig)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (abs_pos.mpr target).ne')
  have snEq : J.s v=J.s τ := mul_left_cancel₀ coeff (b.2.2.2.trans a.2.2.2.symm)
  have circ : (k*J.s τ)^2+(k*J.c τ)^2=k^2 := by rw [mul_pow,mul_pow,←mul_add];nlinarith [J.sc τ]
  have mid := (signed_phase hk circ).unique
    ⟨phase',congrArg (k*·) snEq,congrArg (k*·) (b.2.2.1.trans a.2.2.1.symm)⟩
    ⟨⟨lo,hi⟩,rfl,rfl⟩
  change v=τ at mid
  rw [mid]

/-- Each target (0,V,W) off the origin of the spatial chart has one
normalized source in every positive oscillating cell for each rotation sign. -/
theorem oscillating_uzero_unique_source {V σ : ℝ} (W : ℝ) (target : V≠0) (sign : σ^2=1)
    (n : ℕ) (cell : 0<n) :
    ∃! z : ℝ×ℝ×ℝ, ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ |z.2.2-2*n*J.K|<J.K ∧
      oscillatingChart J σ (z.2.1-z.2.2) z.2.2=(0,V,W) := by
  have H := oscillating_signed_unique_source (σ*W) target sign n cell
  rwa [show σ*(σ*W)=W by linear_combination W*sign] at H

end JacobiConcrete.Winding
