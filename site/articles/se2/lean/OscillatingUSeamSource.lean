import SE2Conjugate.OscillatingUSeamRange

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- On the adverse branch the signed coordinate factor is exactly the
scalar level, with the cell parity as its only sign. -/
theorem oscillating_adverse_factor {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (w : ℝ) (n : ℕ) :
    let A := n*π-arctan (w/sqrt (1-k^2))
    (k^2*cos A*sin A+speed k A*(firstIntegral k A-secondIntegral k A))/(k*cos A) =
      (-1:ℝ)^n*adverseSeamLevel n w k := by
  let h := sqrt (1-k^2)
  let L := sqrt (1-k^2+w^2)
  let C := sqrt (1+w^2)
  let b := arctan (w/h)
  let e := (-1:ℝ)^n
  intro A
  have delta : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have hp : 0<h := sqrt_pos.mpr delta
  have lp : 0<L := sqrt_pos.mpr (by nlinarith [sq_nonneg w])
  have cp : 0<C := sqrt_pos.mpr (by positivity)
  have hh : h^2=1-k^2 := sq_sqrt delta.le
  have ll : L^2=h^2+w^2 := by dsimp [L];rw [sq_sqrt (by nlinarith [sq_nonneg w]),hh]
  have cc : C^2=1+w^2 := sq_sqrt (by positivity)
  have ee : e^2=1 := neg_one_pow_sq n
  have en : e≠0 := by intro z;rw [z] at ee;norm_num at ee
  have norm : sqrt (1+(w/h)^2)=L/h := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),div_pow,div_pow];field_simp [hp.ne'];linarith only [ll]
  have cb : cos b=h/L := by rw [cos_arctan,norm];field_simp
  have sb : sin b=w/L := by rw [sin_arctan,norm];field_simp
  have angle : A= -b+n*π := by dsimp [A,b,h];ring
  have ca : cos A=e*(h/L) := by rw [angle,cos_add_nat_mul_pi,cos_neg,cb]
  have sa : sin A= -e*(w/L) := by rw [angle,sin_add_nat_mul_pi,sin_neg,sb];dsimp [e];ring
  have ds : speed k A=h*C/L := by
    apply (sq_eq_sq₀ (speed_pos k hk.1 hk.2 _).le (by positivity)).mp
    rw [speed_sq _ _ hk.1 hk.2,sa,mul_pow,neg_sq,ee,one_mul,div_pow,div_pow,mul_pow,cc]
    field_simp [lp.ne'];nlinarith only [ll,hh,congrArg (fun x => x*w^2) hh]
  change _=e*(C*((firstIntegral k A-secondIntegral k A)/k)-k*w/L)
  rw [ca,sa,ds]
  field_simp [hp.ne',lp.ne',hk.1.ne',en]
  grind only

/-- A normalized midpoint and positive half-time in cell n reach the
target (0,V,σw) on the adverse branch. -/
theorem oscillating_adverse_chart_exists {w V σ : ℝ} (hw : 0≤w) (target : V≠0)
    (sign : σ^2=1) (n : ℕ) (cell : 0<n) :
    ∃ (k : ℝ) (hk : k∈Ioo (0:ℝ) 1) (τ p : ℝ),
      let J := core k hk.1 hk.2
      0≤τ ∧ τ<4*J.K ∧ 0<p ∧ |p-2*(n:ℝ)*J.K|<J.K ∧
      oscillatingChart J σ (τ-p) p=(0,V,σ*w) := by
  obtain ⟨k,⟨hk,rad⟩,_⟩ := oscillating_adverse_unique_modulus hw (abs_pos.mpr target) n cell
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

end JacobiConcrete.Winding
