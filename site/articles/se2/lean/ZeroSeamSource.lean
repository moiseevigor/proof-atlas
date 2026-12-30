import SE2Conjugate.ZeroSeamModulus
import SE2Conjugate.OscillatingSignedSources

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

private theorem signed_zero_level (w k : ℝ) :
    adverseSeamLevel 0 w k=positiveSeamLevel 0 (-w) k := by
  simp [adverseSeamLevel,positiveSeamLevel,neg_div,arctan_neg,sub_eq_add_neg]

/-- Reconstruct the normalized midpoint and positive half-time from the
unique zero-cell modulus, with negative signed seam parameter. -/
theorem zero_seam_chart_exists {V σ w : ℝ} (hw : w<0) (target : V≠0) (sign : σ^2=1) :
    ∃ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (τ p : ℝ),
      let J := core k hk.1 hk.2
      0≤τ ∧ τ<4*J.K ∧ 0<p ∧ |p-2*(0:ℕ)*J.K|<J.K ∧
      oscillatingChart J σ (τ-p) p=(0,V,σ*w) := by
  let n : ℕ := 0
  obtain ⟨k,hk,eq,_,_⟩ := zero_seam_unique_modulus (neg_pos.mpr hw) (abs_pos.mpr target)
  have rad : adverseSeamLevel n w k=|V| := (signed_zero_level w k).trans eq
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
    simp only [A,n,Nat.cast_zero,zero_mul,zero_add,ρ,neg_pos]
    exact arctan_lt_zero.mpr (div_neg_of_neg_of_pos hw (sqrt_pos.mpr (by nlinarith [hk.1,hk.2])))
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

/-- Uniqueness among all normalized oscillating sources on the selected sign. -/
theorem zero_seam_unique_source {V σ w : ℝ} (hw : w<0) (target : V≠0)
    (sign : σ^2=1) :
    ∃! z : ℝ×ℝ×ℝ, ∃ hk : z.1∈Ioo (0:ℝ) 1,
      let J := core z.1 hk.1 hk.2
      z.2.1∈Ico 0 (4*J.K) ∧ 0<z.2.2 ∧ |z.2.2-2*(0:ℕ)*J.K|<J.K ∧
      oscillatingChart J σ (z.2.1-z.2.2) z.2.2=(0,V,σ*w) := by
  let n : ℕ := 0
  obtain ⟨k,hk,τ,p,lo,hi,hp,band,hit⟩ := zero_seam_chart_exists hw target sign
  refine ⟨(k,τ,p),⟨hk,⟨lo,hi⟩,hp,band,hit⟩,?_⟩
  rintro ⟨j,v,t⟩ ⟨hj,phase',ht,band',hit'⟩
  have a := oscillating_signed_recover hk sign n hp band hit
  have b := oscillating_signed_recover hj sign n ht band' hit'
  obtain ⟨_,_,_,_,unique⟩ := zero_seam_unique_modulus (neg_pos.mpr hw) (abs_pos.mpr target)
  have same := (unique j hj ((signed_zero_level w j).symm.trans b.2.1)).trans
    (unique k hk ((signed_zero_level w k).symm.trans a.2.1)).symm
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

end JacobiConcrete.Winding
