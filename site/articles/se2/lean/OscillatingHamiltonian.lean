import SE2Conjugate.NonoscillatingWinding

noncomputable section
namespace JacobiConcrete.Winding
open Real Set

/-- Oscillating trajectory in Cartesian coordinates and real lifted heading.
The two spatial primitives integrate sn·cn and sn², respectively. -/
def oscillatingFlow {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (σ ψ t : ℝ) : State :=
  let J := full k hk.1 hk.2
  let u := ψ+t
  let D := J.d ψ-J.d u
  let Q := t+J.eps ψ-J.eps u
  ![σ*(J.c ψ*D+J.s ψ*Q)/k,(J.s ψ*D-J.c ψ*Q)/k,
    σ*(amplitude k hk.1 hk.2 ψ-amplitude k hk.1 hk.2 u),
    σ*k*J.s u,-σ*J.d u,k*J.c u]

theorem oscillating_flow_solves {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1) (ψ t : ℝ) :
    HasDerivAt (oscillatingFlow hk σ ψ) (hamiltonianField (oscillatingFlow hk σ ψ t)) t := by
  let J := full k hk.1 hk.2
  let A := amplitude k hk.1 hk.2
  let u := ψ+t
  have du := (hasDerivAt_id' t).const_add ψ
  have dD := ((J.hd u).comp t du).const_sub (J.d ψ)
  have dQ := (((hasDerivAt_id' t).add_const (J.eps ψ)).sub ((J.heps u).comp t du))
  have da := ((hasDerivAt_amplitude k hk.1 hk.2 u).comp t du).const_sub (A ψ)
  have ca : cos (σ*(A ψ-A u))=J.c ψ*J.c u+J.s ψ*J.s u := by
    change cos (σ*(A ψ-A u))=cos (A ψ)*cos (A u)+sin (A ψ)*sin (A u)
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [cos_sub];ring
  have si : sin (σ*(A ψ-A u))=σ*(J.s ψ*J.c u-J.c ψ*J.s u) := by
    change sin (σ*(A ψ-A u))=σ*(sin (A ψ)*cos (A u)-cos (A ψ)*sin (A u))
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [sin_sub];ring
  have sd := J.sd u
  change J.d u^2=1-k^2*J.s u^2 at sd
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply ((((dD.const_mul (J.c ψ)).add (dQ.const_mul (J.s ψ))).const_mul σ).div_const k).congr_deriv
    change σ*(J.c ψ*(-(-(k^2*J.s u*J.c u)*1))+J.s ψ*(1-J.d u^2*1))/k=
      σ*k*J.s u*cos (σ*(A ψ-A u))
    rw [ca,sd];field_simp [hk.1.ne'];ring
  · apply (((dD.const_mul (J.s ψ)).sub (dQ.const_mul (J.c ψ))).div_const k).congr_deriv
    change (J.s ψ*(-(-(k^2*J.s u*J.c u)*1))-J.c ψ*(1-J.d u^2*1))/k=
      σ*k*J.s u*sin (σ*(A ψ-A u))
    rw [si,sd];field_simp [hk.1.ne'];grind only
  · apply (da.const_mul σ).congr_deriv
    change σ*(-(J.d u*1))= -σ*J.d u;ring
  · apply (((J.hs u).comp t du).const_mul (σ*k)).congr_deriv
    change σ*k*(J.c u*J.d u*1)= -(-σ*J.d u)*(k*J.c u);ring
  · apply (((J.hd u).comp t du).const_mul (-σ)).congr_deriv
    change -σ*(-(k^2*J.s u*J.c u)*1)=σ*k*J.s u*(k*J.c u);ring
  · apply (((J.hc u).comp t du).const_mul k).congr_deriv
    change k*(-(J.s u*J.d u)*1)=σ*k*J.s u*(-σ*J.d u);grind only

/-- Canonical initial phase, orientation and modulus for a unit oscillating
momentum. The phase interval includes its lower endpoint only. -/
def oscillatingParameters (a b c : ℝ) (q : ℝ×ℝ×ℝ) : Prop :=
  ∃ hk : q.1∈Ioo (0:ℝ) 1, q.2.1^2=1 ∧ q.2.2∈Ico 0 (4*K q.1) ∧
    q.2.1*q.1*sn q.1 hk.1 hk.2 q.2.2=a ∧
    -q.2.1*dn q.1 hk.1 hk.2 q.2.2=b ∧ q.1*cn q.1 hk.1 hk.2 q.2.2=c

theorem oscillating_parameters_unique {a b c : ℝ} (unit : a^2+b^2=1)
    (energy : 1+2*(c^2-b^2)∈Ioo (-1:ℝ) 1) : ∃! q, oscillatingParameters a b c q := by
  let k := sqrt (a^2+c^2)
  have ks : k^2=a^2+c^2 := sq_sqrt (by positivity)
  have kp : 0<k := sqrt_pos.2 (by linarith [energy.1])
  have hk : k∈Ioo (0:ℝ) 1 := ⟨kp,by nlinarith [energy.2]⟩
  let σ := -sign b
  have bn : b≠0 := by intro h;rw [h] at unit; nlinarith [energy.2,sq_nonneg c,show b^2=0 by rw [h];norm_num]
  have sg : σ^2=1 := by rcases lt_or_gt_of_ne bn with h|h <;> simp [σ,sign_of_neg,sign_of_pos,h]
  have pos : 0< -σ*b := by rcases lt_or_gt_of_ne bn with h|h <;> simp [σ,sign_of_neg,sign_of_pos,h]
  have norm : (σ*a)^2+c^2=k^2 := by rw [mul_pow,sg,one_mul,ks]
  obtain ⟨ψ,⟨range,sn',cn'⟩,phase⟩ := signed_phase hk norm
  have dg : dn k hk.1 hk.2 ψ= -σ*b := by
    have d := (full k hk.1 hk.2).sd ψ
    change (dn k _ _ ψ)^2=1-k^2*(sn k _ _ ψ)^2 at d
    apply (sq_eq_sq₀ (speed_pos k hk.1 hk.2 _).le pos.le).mp
    change (dn k _ _ ψ)^2=_
    rw [d,←mul_pow,sn'];simp only [mul_pow,neg_sq,sg,one_mul];linarith
  refine ⟨(k,σ,ψ),⟨hk,sg,range,?_,?_,cn'⟩,?_⟩
  · change σ*k*sn k _ _ ψ=a;rw [mul_assoc,sn'];linear_combination a*sg
  · change -σ*dn k _ _ ψ=b;rw [dg];linear_combination b*sg
  rintro ⟨j,s,v⟩ ⟨hj,ss,vr,e,f,g⟩
  change s^2=1 at ss
  change s*j*sn j _ _ v=a at e
  change -s*dn j _ _ v=b at f
  change j*cn j _ _ v=c at g
  have sj : j=k := by
    apply (sq_eq_sq₀ hj.1.le kp.le).mp
    have circ := (full j hj.1 hj.2).sc v
    change cn j _ _ v^2+sn j _ _ v^2=1 at circ
    rw [ks,←e,←g];simp only [mul_pow,ss,one_mul];linear_combination -j^2*circ
  subst j
  have dp : 0<dn k hj.1 hj.2 v := speed_pos k hj.1 hj.2 _
  have orient : s=σ := by
    rcases sq_eq_one_iff.mp ss with h|h <;> rw [h] at f ⊢ <;>
      rcases sq_eq_one_iff.mp sg with t|t <;> rw [t] at pos ⊢ <;> nlinarith
  subst s
  have eq := phase v ⟨vr,by linear_combination σ*e-k*sn k hj.1 hj.2 v*sg,g⟩
  rw [eq]

/-- Every solution in the strict oscillating energy interval agrees, on
its whole time interval, with the explicit six-component trajectory. -/
theorem oscillating_flow_representation {a b c T : ℝ} (unit : a^2+b^2=1)
    (energy : 1+2*(c^2-b^2)∈Ioo (-1:ℝ) 1) (f : ℝ → State)
    (cont : ContinuousOn f (Icc 0 T)) (ode : ∀ t∈Ico 0 T, HasDerivAt f (hamiltonianField (f t)) t)
    (init : f 0=![0,0,0,a,b,c]) :
    ∃ k, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ σ ψ : ℝ, σ^2=1 ∧ ψ∈Ico 0 (4*K k) ∧
      EqOn f (oscillatingFlow hk σ ψ) (Icc 0 T) := by
  obtain ⟨⟨k,σ,ψ⟩,⟨hk,sg,r,h₁,h₂,h₃⟩,_⟩ := oscillating_parameters_unique unit energy
  refine ⟨k,hk,σ,ψ,sg,r,hamiltonian_unique_on cont
    (fun t _ => (oscillating_flow_solves hk sg ψ t).continuousAt.continuousWithinAt)
    ode (fun t _ => oscillating_flow_solves hk sg ψ t) ?_⟩
  rw [init]
  ext i;fin_cases i <;> simp [oscillatingFlow] <;> first | exact h₁.symm | exact h₃.symm | rw [←neg_mul];exact h₂.symm

/-- Recover the half-angle tangent from the sine and cosine of a lift.
The nonzero denominator is also the finite-heading chart condition. -/
private theorem half_tan {θ : ℝ} (h : 1+cos θ≠0) : tan (θ/2)=sin θ/(1+cos θ) := by
  have C : 1+cos θ=2*cos (θ/2)^2 := by
    conv_lhs => rw [show θ=2*(θ/2) by ring,cos_two_mul]
    ring
  have S : sin θ=2*sin (θ/2)*cos (θ/2) := by
    conv_lhs => rw [show θ=2*(θ/2) by ring,sin_two_mul]
  have c : cos (θ/2)≠0 := by intro z;rw [C,z] at h;norm_num at h
  rw [tan_eq_sin_div_cos,C,S];field_simp [c]

private theorem frame_displacement (σ k c r a b C S D Q : ℝ) (sg : σ^2=1)
    (hk : k≠0) (hc : c≠0) (h₁ : C*c-S*r=a) (h₂ : S*c+C*r=b) :
    let X := σ*(C*D+S*Q)/k
    let Y := (S*D-C*Q)/k
    let W := -σ*r/c;
    -(Y-X*W)/2=(a*Q-b*D)/(2*k*c) ∧ -(X+Y*W)/2= -σ*(a*D+b*Q)/(2*k*c) := by
  subst a;subst b
  constructor <;> field_simp [hk,hc] <;> grind only

/-- At time 2p the Cartesian Hamiltonian endpoint, expressed in the
finite-heading target coordinates, is precisely the midpoint Jacobi chart. -/
theorem oscillating_flow_target {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1)
    (m p : ℝ) (cp : cn k hk.1 hk.2 p≠0) :
    let z := oscillatingFlow hk σ (m-p) (2*p)
    let W := tan (z 2/2)
    (-(z 1-z 0*W)/2,-(z 0+z 1*W)/2,W)=oscillatingChart (core k hk.1 hk.2) σ (m-p) p := by
  intro z W
  let J := core k hk.1 hk.2
  let N := 1-k^2*J.s m^2*J.s p^2
  have nn : N≠0 := (JacobiCore.Addition.delta_pos J m p).ne'
  let r := J.s p*J.d m
  let b := J.s m*J.d p
  let c := J.c p
  let a := J.c m
  have cnz : c≠0 := cp
  have n₁ : a^2+b^2=N := by
    dsimp [a,b,N];rw [mul_pow,J.sd];change J.c m^2+J.s m^2*(1-k^2*J.s p^2)=_
    linear_combination J.sc m
  have n₂ : c^2+r^2=N := by
    dsimp [c,r,N];rw [mul_pow,J.sd];change J.c p^2+J.s p^2*(1-k^2*J.s m^2)=_
    linear_combination J.sc p
  have jk : J.k=k := rfl
  have plus := JacobiCore.Addition.addition J m p
  have minus := JacobiCore.Addition.addition J m (-p)
  simp only [←sub_eq_add_neg,JacobiCore.Addition.addS,JacobiCore.Addition.addC,JacobiCore.Addition.addD,
    JacobiCore.Addition.numS,JacobiCore.Addition.numC,JacobiCore.Addition.numD,JacobiCore.Addition.delta,
    J.s_neg,(JacobiCore.Addition.even_cd J p).1,(JacobiCore.Addition.even_cd J p).2,neg_sq,jk] at plus minus
  have sm : J.s (m-p)=(b*c-a*r)/N := by rw [minus.1];dsimp [b,c,a,r,N];ring
  have sp : J.s (m+p)=(b*c+a*r)/N := by rw [plus.1];dsimp [b,c,a,r,N];ring
  have cm : J.c (m-p)=(a*c+b*r)/N := by rw [minus.2.1];dsimp [b,c,a,r,N];ring
  have cq : J.c (m+p)=(a*c-b*r)/N := by rw [plus.2.1];dsimp [b,c,a,r,N];ring
  let A := amplitude k hk.1 hk.2
  let θ := A (m-p)-A (m+p)
  have S : sin θ= -(2*c*r)/N := by
    change sin (A (m-p)-A (m+p))=_
    rw [sin_sub];change J.s (m-p)*J.c (m+p)-J.c (m-p)*J.s (m+p)=_
    rw [sm,cm,sp,cq];field_simp [nn];linear_combination -2*c*r*n₁
  have C : 1+cos θ=2*c^2/N := by
    change 1+cos (A (m-p)-A (m+p))=_
    rw [cos_sub];change 1+(J.c (m-p)*J.c (m+p)+J.s (m-p)*J.s (m+p))=_
    rw [sm,cm,sp,cq];field_simp [nn];grind only
  have Cn : 1+cos θ≠0 := C.trans_ne (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ cnz)) nn)
  have t : tan (θ/2)= -r/c := by rw [half_tan Cn,S,C];field_simp [nn,cnz]
  have last : m-p+2*p=m+p := by ring
  have head : z 2=σ*θ := by change σ*(A (m-p)-A (m-p+2*p))=_;rw [last]
  have w : W= -σ*r/c := by
    change tan (z 2/2)=_;rw [head,mul_div_assoc]
    rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> simp [t];ring
  let D := J.d (m-p)-J.d (m+p)
  let Q := 2*p+J.eps (m-p)-J.eps (m+p)
  let q := p-J.eps p
  have d : D=2*k^2*J.s m*J.s p*a*c/N := by
    dsimp only [D];rw [minus.2.2,plus.2.2];dsimp [N,a,c];ring
  have qv : Q=2*q+2*k^2*J.s m*J.s p*c*b/N := by
    have H := JacobiCore.Addition.epsilon_midpoint J m p
    dsimp only [Q,q,c,b,N]
    change J.eps (m+p)-J.eps (m-p)=2*J.eps p-2*k^2*J.s m^2*J.s p*J.c p*J.d p/(1-k^2*J.s m^2*J.s p^2) at H
    linear_combination -H
  have X : z 0=σ*(J.c (m-p)*D+J.s (m-p)*Q)/k := by
    change σ*(J.c (m-p)*(J.d (m-p)-J.d (m-p+2*p))+J.s (m-p)*(2*p+J.eps (m-p)-J.eps (m-p+2*p)))/k=_
    rw [last]
  have Y : z 1=(J.s (m-p)*D-J.c (m-p)*Q)/k := by
    change (J.s (m-p)*(J.d (m-p)-J.d (m-p+2*p))-J.c (m-p)*(2*p+J.eps (m-p)-J.eps (m-p+2*p)))/k=_
    rw [last]
  have rot₁ : J.c (m-p)*c-J.s (m-p)*r=a := by
    rw [cm,sm];field_simp [nn];linear_combination a*n₂
  have rot₂ : J.s (m-p)*c+J.c (m-p)*r=b := by
    rw [cm,sm];field_simp [nn];linear_combination b*n₂
  have U : a*Q-b*D=2*q*a := by rw [d,qv];ring
  have V : a*D+b*Q=2*(k^2*c*J.s p*J.s m+b*q) := by
    calc
      _ = (2*k^2*J.s m*J.s p*c)*(a^2+b^2)/N+2*b*q := by rw [d,qv];ring
      _ = _ := by rw [n₁];field_simp [nn]
  have frame := frame_displacement σ k c r a b (J.c (m-p)) (J.s (m-p)) D Q hs hk.1.ne' cnz rot₁ rot₂
  dsimp only at frame
  unfold oscillatingChart
  simp only [sub_add_cancel]
  apply Prod.ext
  · change -(z 1-z 0*W)/2=q*a/(k*c)
    rw [w,X,Y,frame.1,U];ring
  · apply Prod.ext
    · change -(z 0+z 1*W)/2= -σ*(k^2*c*J.s p+J.d p*q)*J.s m/(k*c)
      rw [w,X,Y,frame.2,V];dsimp only [b];ring
    · change W= -σ*J.s p*J.d m/c
      rw [w];dsimp [r];ring

/-- A zero half-time cosine is exactly the missing heading of the finite
chart: the physical lifted heading has cosine minus one. -/
theorem oscillating_flow_boundary {k σ : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hs : σ^2=1)
    (m p : ℝ) (cp : cn k hk.1 hk.2 p=0) :
    cos (oscillatingFlow hk σ (m-p) (2*p) 2)= -1 := by
  let J := core k hk.1 hk.2
  change J.c p=0 at cp
  have P := JacobiCore.Addition.addition J m p
  have M := JacobiCore.Addition.addition J m (-p)
  simp only [←sub_eq_add_neg,JacobiCore.Addition.addS,JacobiCore.Addition.addC,
    JacobiCore.Addition.numS,JacobiCore.Addition.numC,JacobiCore.Addition.delta,J.s_neg,
    (JacobiCore.Addition.even_cd J p).1,(JacobiCore.Addition.even_cd J p).2,neg_sq,cp,
    mul_zero,zero_mul,zero_add] at P M
  have ci : J.c (m-p)= -J.c (m+p) := by rw [M.2.1,P.2.1];ring
  have si : J.s (m-p)= -J.s (m+p) := by rw [M.1,P.1];ring
  let A := amplitude k hk.1 hk.2
  change cos (σ*(A (m-p)-A (m-p+2*p)))= -1
  rw [show m-p+2*p=m+p by ring]
  have C : cos (A (m-p)-A (m+p))= -1 := by
    rw [cos_sub]
    change J.c (m-p)*J.c (m+p)+J.s (m-p)*J.s (m+p)= -1
    rw [ci,si];nlinarith only [J.sc (m+p)]
  rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> simpa only [one_mul,neg_mul,cos_neg] using C

/-- At every principal target of a nonzero-winding trajectory, its actual
Cartesian endpoint gives the same three coordinates as the counted chart. -/
theorem winding_hamiltonian_target {a b c T θ x y : ℝ} (unit : a^2+b^2=1)
    (time : 0<T) (angle : θ∈Ioo (-π) π) (head : θ≠0) (space : x≠0 ∨ y≠0)
    {ℓ : ℤ} (w : ℓ≠0) (f : ℝ → State)
    (hf : ∀ t, HasDerivAt f (hamiltonianField (f t)) t) (init : f 0=![0,0,0,a,b,c])
    (hit : f T 0=x ∧ f T 1=y ∧ f T 2=θ+(ℓ:ℝ)*(2*π)) :
    ∃ k, ∃ hk : k∈Ioo (0:ℝ) 1, ∃ σ ψ : ℝ, σ^2=1 ∧ ψ∈Ico 0 (4*K k) ∧
      EqOn f (oscillatingFlow hk σ ψ) (Icc 0 T) ∧ cn k hk.1 hk.2 (T/2)≠0 ∧
      oscillatingChart (core k hk.1 hk.2) σ ψ (T/2)=
        (-(y-x*tan (θ/2))/2,-(x+y*tan (θ/2))/2,tan (θ/2)) := by
  have energy := winding_forces_oscillating_energy unit time angle head space w f hf init hit
  obtain ⟨k,hk,σ,ψ,sg,rng,flow⟩ := oscillating_flow_representation unit energy f
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t) init
  have term := flow (show T∈Icc 0 T from ⟨time.le,le_rfl⟩)
  let m := ψ+T/2
  have start : m-T/2=ψ := add_sub_cancel_right ..
  have duration : 2*(T/2)=T := by ring
  have cp : cn k hk.1 hk.2 (T/2)≠0 := by
    intro bad
    have H := oscillating_flow_boundary hk sg m (T/2) bad
    rw [start,duration,←term,hit.2.2,cos_add_int_mul_two_pi] at H
    have pos := cos_pos_of_mem_Ioo (x:=θ/2) ⟨by linarith [angle.1],by linarith [angle.2]⟩
    have eq : cos θ=2*cos (θ/2)^2-1 := by conv_lhs => rw [show θ=2*(θ/2) by ring,cos_two_mul]
    nlinarith
  refine ⟨k,hk,σ,ψ,sg,rng,flow,cp,?_⟩
  have eq := oscillating_flow_target hk sg m (T/2) cp
  dsimp only at eq
  rw [start,duration,←term,hit.1,hit.2.1,hit.2.2,show (θ+(ℓ:ℝ)*(2*π))/2=θ/2+(ℓ:ℝ)*π by ring,
    tan_add_int_mul_pi] at eq
  exact eq.symm

private theorem spatial_injective {X Y x y W : ℝ} (u : -(Y-X*W)/2= -(y-x*W)/2)
    (v : -(X+Y*W)/2= -(x+y*W)/2) : X=x ∧ Y=y := by
  have H : (X-x)*(1+W^2)=0 := by linear_combination 2*W*u-2*v
  have hx := (mul_eq_zero.mp H).resolve_right (by positivity)
  constructor <;> linarith [show X*W=x*W by rw [sub_eq_zero.mp hx]]

/-- Exact count at a Cartesian target in the oscillating Hamiltonian
parametrization. The counted data are the orientation, positive-time cell,
modulus, canonical midpoint phase and half-time. -/
theorem oscillating_hamiltonian_winding_count {x y θ : ℝ} (space : x≠0 ∨ y≠0)
    (angle : θ∈Ioo (-π) π) (head : θ≠0) {ℓ : ℤ} (w : ℓ≠0) :
    ∃! q : ℤ×ℕ×(ℝ×ℝ×ℝ),
      let σ := q.1
      let n := q.2.1
      let s := q.2.2
      (σ=1 ∨ σ= -1) ∧ ∃ hk : s.1∈Ioo (0:ℝ) 1,
        s.2.1∈Ico 0 (4*K s.1) ∧ 0<s.2.2 ∧ |s.2.2-2*n*K s.1|<K s.1 ∧
        let z := oscillatingFlow hk σ (s.2.1-s.2.2) (2*s.2.2)
        z 0=x ∧ z 1=y ∧ z 2=θ+(ℓ:ℝ)*(2*π) := by
  let W := tan (θ/2)
  let U := -(y-x*W)/2
  let V := -(x+y*W)/2
  have half {b : ℝ} (h : b∈Ioo (-π) π) : b/2∈Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have wn : W≠0 := by
    intro hz
    have H := injOn_tan (half angle) (show (0:ℝ)∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],pi_div_two_pos⟩)
      (hz.trans tan_zero.symm)
    exact head (by linarith)
  have displaced : U≠0 ∨ V≠0 := by
    by_contra! h
    obtain ⟨a,b⟩ := spatial_injective (X:=x) (Y:=y) (x:=0) (y:=0) (W:=W)
      (by simpa only [zero_mul,sub_zero,neg_zero,zero_div] using h.1)
      (by simpa only [zero_mul,add_zero,neg_zero,zero_div] using h.2)
    exact space.elim (· a) (· b)
  refine (existsUnique_congr ?_).mp (oscillating_nonzero_winding_count displaced wn w)
  rintro ⟨σ,n,k,m,p⟩
  dsimp only
  constructor
  · rintro ⟨sg,⟨hk,phase,hp,band,chart⟩,_,b,hb,lift⟩
    have sq : (σ:ℝ)^2=1 := by rcases sg with h|h <;> rw [h] <;> norm_num
    have cp : cn k hk.1 hk.2 p≠0 := by
      intro bad
      have H := congrArg (fun q : ℝ×ℝ×ℝ => q.2.2) chart
      change -(σ:ℝ)*sn k _ _ p*dn k _ _ (m-p+p)/cn k _ _ p=W at H
      exact wn (by simpa only [bad,div_zero] using H.symm)
    let z := oscillatingFlow hk (σ:ℝ) (m-p) (2*p)
    have hθ : z 2=b+(ℓ:ℝ)*(2*π) := by
      change (σ:ℝ)*(_-amplitude k _ _ (m-p+2*p))=_
      rwa [show m-p+2*p=m+p by ring]
    have T := (oscillating_flow_target hk sq m p cp).trans chart
    have hw := congrArg (fun q : ℝ×ℝ×ℝ => q.2.2) T
    change tan (z 2/2)=W at hw
    have hw' := hw
    rw [hθ,show (b+(ℓ:ℝ)*(2*π))/2=b/2+(ℓ:ℝ)*π by ring,tan_add_int_mul_pi] at hw'
    have same := injOn_tan (half hb) (half angle) hw'
    have xy := spatial_injective (X:=z 0) (Y:=z 1) (x:=x) (y:=y) (W:=W)
      (by rw [←hw];exact (congrArg Prod.fst T).trans (show U= -(y-x*tan (z 2/2))/2 by rw [hw]))
      (by rw [←hw];exact (congrArg (fun q : ℝ×ℝ×ℝ => q.2.1) T).trans (show V= -(x+y*tan (z 2/2))/2 by rw [hw]))
    exact ⟨sg,hk,phase,hp,band,xy.1,xy.2,by change z 2=_;rw [hθ];linarith⟩
  · rintro ⟨sg,hk,phase,hp,band,hx,hy,hθ⟩
    have sq : (σ:ℝ)^2=1 := by rcases sg with h|h <;> rw [h] <;> norm_num
    have cp : cn k hk.1 hk.2 p≠0 := by
      intro bad
      have C := oscillating_flow_boundary hk sq m p bad
      rw [hθ,cos_add_int_mul_two_pi] at C
      have ht := cos_pos_of_mem_Ioo (half angle)
      have eq : cos θ=2*cos (θ/2)^2-1 := by conv_lhs => rw [show θ=2*(θ/2) by ring,cos_two_mul]
      nlinarith
    have T := oscillating_flow_target hk sq m p cp
    dsimp only at T
    rw [hx,hy,hθ,show (θ+(ℓ:ℝ)*(2*π))/2=θ/2+(ℓ:ℝ)*π by ring,tan_add_int_mul_pi] at T
    refine ⟨sg,⟨hk,phase,hp,band,T.symm⟩,hk,θ,angle,?_⟩
    change (σ:ℝ)*(_-amplitude k _ _ (m-p+2*p))=_ at hθ
    rwa [show m-p+2*p=m+p by ring] at hθ

end JacobiConcrete.Winding
