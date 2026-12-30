import SE2Conjugate.ZeroHeadingLimits
import SE2Conjugate.HalfAngleAtlas
import SE2Conjugate.RawWindingFiber
import SE2Conjugate.WindingReconstruction

noncomputable section
namespace SE2Inverse.ZeroHeading
open JacobiConcrete Real Set

def complementaryTime (k A : ℝ) (n : ℕ) := firstIntegral k A+2*n*K k

private theorem epsilon_shift (J : JacobiCore) (p : ℝ) (n : ℕ) :
    J.eps (p+2*n*J.K)=J.eps p+2*n*J.E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show p+2*((n:ℝ)+1)*J.K=(p+2*n*J.K)+2*J.K by ring,J.eps_shift,ih];ring

theorem complementary_drift {k : ℝ} (hk : k∈Ioo 0 1) (A : ℝ) (n : ℕ) :
    let p := complementaryTime k A n
    p-epsilon k hk.1 hk.2 p = 2*n*(K k-Floquet.E k)+firstIntegral k A-secondIntegral k A := by
  intro p
  have E := epsilon_shift (core k hk.1 hk.2) (firstIntegral k A) n
  change epsilon k hk.1 hk.2 p=secondIntegral k (amplitude k hk.1 hk.2 (firstIntegral k A))+2*n*(full k hk.1 hk.2).E at E
  rw [amplitude_integral,full_E] at E
  rw [E];dsimp [p,complementaryTime];ring

/-- At the signed quarter-turn midpoint prescribed by the target, evaluate
the actual rotating endpoint at the reconstructed phase and travel time. -/
theorem complementary_endpoint {k σ ρ : ℝ} (hk : k∈Ioo 0 1) (hs : σ^2=1) (A : ℝ)
    (n : ℕ) (η : ℝ) (ce : cos η=0) (se : sin η= -σ*ρ*(-1)^n) :
    let J := core k hk.1 hk.2
    let p := complementaryTime k A n
    let ψ := firstIntegral k η-p
    let q := 2*n*(K k-Floquet.E k)+firstIntegral k A-secondIntegral k A
    J.halfAngleTarget σ ψ (2*k*p) =
      ((σ*(sqrt (1-k^2)*q/speed k A),ρ*(k*(sin A+q*cos A/speed k A))),0) := by
  intro J p ψ q
  have pS := J.s_shift_n n (firstIntegral k A)
  have pC := J.c_shift_n n (firstIntegral k A)
  have pD := J.d_shift_n n (firstIntegral k A)
  change J.s p=(-1)^n*sin (amplitude k hk.1 hk.2 (firstIntegral k A)) at pS
  change J.c p=(-1)^n*cos (amplitude k hk.1 hk.2 (firstIntegral k A)) at pC
  change J.d p=speed k (amplitude k hk.1 hk.2 (firstIntegral k A)) at pD
  rw [amplitude_integral] at pS pC pD
  let τ := firstIntegral k η
  have S : J.s τ=sin η := congrArg sin (amplitude_integral k hk.1 hk.2 η)
  have C : J.c τ=cos η := congrArg cos (amplitude_integral k hk.1 hk.2 η)
  have D : J.d τ=sqrt (1-k^2) := by
    change speed k (amplitude k hk.1 hk.2 (firstIntegral k η))=_
    rw [amplitude_integral];unfold speed
    have H := sin_sq_add_cos_sq η;rw [ce] at H
    rw [show sin η^2=1 by linarith,mul_one]
  change J.halfAngleTarget σ (τ-p) (2*J.k*p)=_
  rw [J.half_angle_atlas]
  have Q : J.toJacobiFull.q p=q := complementary_drift hk A n
  have F : J.toJacobiFull.f1 p= -(J.c p*q)-J.d p*J.s p := by
    change J.c p*(J.eps p-p)-J.d p*J.s p=_
    change p-J.eps p=q at Q;rw [←Q];ring
  rw [Q,F,S,C,D,pS,pC,pD,se,ce]
  have parity : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have d := (speed_pos k hk.1 hk.2 A).ne'
  rw [show J.k=k from rfl]
  congr 1
  · congr 1
    · ring
    · field_simp [d]
      linear_combination (ρ*k*(q*cos A+speed k A*sin A))*((( -1:ℝ)^n)^2*hs+parity)
  · ring

theorem complementary_time_positive {u v k A : ℝ} (hk : k∈Ioo 0 1) (hu : 0<u) (n : ℕ)
    (idx : (u*speed k A/sqrt (1-k^2)-firstIntegral k A+secondIntegral k A)/
      (2*(K k-Floquet.E k))=n) (angle : sin A+(u/sqrt (1-k^2))*cos A=v/k) :
    0<2*k*complementaryTime k A n := by
  let p := complementaryTime k A n
  let J := core k hk.1 hk.2
  obtain ⟨eqn,_⟩ := (complementary_index hk.1 hk.2 n).mpr ⟨idx,angle⟩
  rw [←complementary_drift hk A n] at eqn
  have hh : 0<sqrt (1-k^2) := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hd := speed_pos k hk.1 hk.2 A
  have qpos : 0<J.toJacobiFull.q p := by
    change 0<p-epsilon k hk.1 hk.2 p
    have pos := eqn ▸ hu
    exact (mul_pos_iff_of_pos_left hh).mp ((div_pos_iff_of_pos_right hd).mp pos)
  have pp : 0<p := by
    by_contra! h
    have le := J.toJacobiFull.q_monotone h
    have z : J.toJacobiFull.q 0=0 := by change 0-J.eps 0=0;rw [J.eps0,sub_self]
    linarith
  exact mul_pos (mul_pos (by norm_num) hk.1) pp

private theorem raw_at_zero (J : JacobiCore) (σ ψ t U V : ℝ) :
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

/-- At every admissible modulus and on either principal branch, an integer
index is equivalent to reaching the prescribed raw target in positive time,
with the reconstructed phase and signed midpoint. -/
theorem complementary_source_iff {u v k σ ρ : ℝ} (hu : 0<u) (hv : 0<v) (hk : k∈Ioo 0 1)
    (hs : σ^2=1) (hr : ρ^2=1) (n : ℕ) (left : Bool) :
    let z := 1+u^2+v^2
    let A := complementaryAngle left u v k
    let p := complementaryTime k A n
    let η := (-σ*ρ*(-1)^n)*(π/2)
    let ψ := firstIntegral k η-p
    let t := 2*k*p
    let F := full k hk.1 hk.2
    2*v^2/(z+sqrt (z^2-4*v^2)) ≤ k^2 →
      (complementaryIndex left u v k=n ↔
        0<t ∧ F.endpointX σ ψ t= -2*(ρ*v) ∧ F.endpointY σ ψ t= -2*(σ*u) ∧ F.endpointTheta ψ t=0) := by
  intro z A p η ψ t F ad
  have parity : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have sq : (-σ*ρ*(-1)^n)^2=1 := by rw [mul_pow,mul_pow,neg_sq,hs,hr,parity];norm_num
  have sign : -σ*ρ*(-1)^n=1 ∨ -σ*ρ*(-1)^n= -1 := by
    exact sq_eq_one_iff.mp sq
  have values : cos η=0 ∧ sin η= -σ*ρ*(-1)^n := by
    dsimp only [η];rcases sign with H|H <;> rw [H] <;> simp
  have chart := complementary_endpoint hk hs A n η values.1 values.2
  have raw := raw_at_zero (core k hk.1 hk.2) σ ψ t (σ*u) (ρ*v)
  have angle : sin A+u/sqrt (1-k^2)*cos A=v/k := by
    apply (complementary_angles hu hv hk.1 hk.2 ad A).mpr
    refine ⟨0,?_⟩
    cases left <;> simp [A,complementaryAngle]
  have sn : σ≠0 := by intro H;rw [H] at hs;norm_num at hs
  have rn : ρ≠0 := by intro H;rw [H] at hr;norm_num at hr
  constructor
  · intro idx
    refine ⟨complementary_time_positive hk hu n idx angle,raw.mp ?_⟩
    obtain ⟨U,V⟩ := (complementary_index hk.1 hk.2 n).mpr ⟨idx,angle⟩
    exact chart.trans (by rw [←U,←V])
  · rintro ⟨_,hit⟩
    have E := chart.symm.trans (raw.mpr hit)
    have U := congrArg (fun q : (ℝ×ℝ)×ℝ => q.1.1) E
    have V := congrArg (fun q : (ℝ×ℝ)×ℝ => q.1.2) E
    exact ((complementary_index hk.1 hk.2 n).mp ⟨(mul_left_cancel₀ sn U).symm,(mul_left_cancel₀ rn V).symm⟩).1

/-- For fixed target magnitudes and modulus the travel time distinguishes
integer labels and both principal representatives except for threshold gluing. -/
theorem complementary_time_identification {u v k : ℝ} (hu : 0<u) (hv : 0<v) (hk : k∈Ioo 0 1)
    (n m : ℕ) (i j : Bool) :
    let z := 1+u^2+v^2
    let threshold := 2*v^2/(z+sqrt (z^2-4*v^2))
    threshold≤k^2 →
      (2*k*complementaryTime k (complementaryAngle i u v k) n =
       2*k*complementaryTime k (complementaryAngle j u v k) m ↔
       n=m ∧ (i=j ∨ k^2=threshold)) := by
  intro z threshold ad
  let A := fun b => complementaryAngle b u v k
  let h := sqrt (1-k^2)
  let a := arcsin (v*h/(k*sqrt (u^2+h^2)))
  let φ := arctan (u/h)
  have hh : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have ap : 0<a := arcsin_pos.mpr (div_pos (mul_pos hv hh) (mul_pos hk.1 (sqrt_pos.mpr (by positivity))))
  have ah : a≤π/2 := arcsin_le_pi_div_two _
  have range (b : Bool) : -φ < A b ∧ A b < π-φ := by
    cases b
    · change -φ<π-a-φ ∧ π-a-φ<π-φ;constructor <;> linarith [pi_pos]
    · change -φ<a-φ ∧ a-φ<π-φ;constructor <;> linarith [pi_pos]
  have gl : A true=A false ↔ k^2=threshold := complementary_gluing hu hv hk.1 hk.2 ad
  have same : A i=A j ↔ i=j ∨ k^2=threshold := by
    cases i <;> cases j <;> simp [eq_comm (a:=A false) (b:=A true),gl]
  have lift (b : Bool) (l : ℕ) :
      amplitude k hk.1 hk.2 (complementaryTime k (A b) l)=A b+l*π := by
    rw [complementaryTime,Winding.amplitude_half_turns hk,amplitude_integral]
  constructor
  · intro times
    have equality := congrArg (amplitude k hk.1 hk.2) (mul_left_cancel₀ (show 2*k≠0 by have := hk.1;positivity) times)
    change amplitude k hk.1 hk.2 (complementaryTime k (A i) n)=amplitude k hk.1 hk.2 (complementaryTime k (A j) m) at equality
    rw [lift,lift] at equality
    have separate (b c : Bool) (r s : ℕ) (lt : r<s) : A b+r*π < A c+s*π := by
      have step : (r:ℝ)+1≤s := by exact_mod_cast lt
      nlinarith [(range b).2,(range c).1,mul_nonneg (sub_nonneg.mpr step) pi_pos.le]
    have labels : n=m := by
      rcases lt_trichotomy n m with lo|eq|hi
      · exact False.elim ((separate i j n m lo).ne equality)
      · exact eq
      · exact False.elim ((separate j i m n hi).ne equality.symm)
    refine ⟨labels,same.mp ?_⟩
    rw [labels] at equality;linarith
  · rintro ⟨rfl,S⟩
    change 2*k*complementaryTime k (A i) n=2*k*complementaryTime k (A j) n
    rw [same.mpr S]

/-- Normalize a positive Jacobi time directly from the absolute angular
equation. The label is the half-turn index of the shifted amplitude. -/
theorem complementary_normalization {u v k p : ℝ} (hu : 0<u) (hk : k∈Ioo 0 1) (hp : 0<p) :
    let h := sqrt (1-k^2)
    let B := amplitude k hk.1 hk.2 p
    |sin B+(u/h)*cos B|=v/k →
      ∃ (n : ℕ) (left : Bool), p=complementaryTime k (complementaryAngle left u v k) n := by
  intro h B raw
  let φ := arctan (u/h)
  let r := sqrt (u^2+h^2)
  have hh : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hr : 0<r := sqrt_pos.mpr (by positivity)
  have phi : 0<φ := arctan_pos.mpr (div_pos hu hh)
  have bpos : 0<B := by
    have H := (integralIso k hk.1 hk.2).symm.strictMono hp
    change amplitude k hk.1 hk.2 0<B at H
    simpa [amplitude_zero] using H
  let n := ⌊(B+φ)/π⌋₊
  let a := B+φ-n*π
  have lo : 0≤a := sub_nonneg.mpr ((le_div_iff₀ pi_pos).mp (Nat.floor_le (div_nonneg (add_pos bpos phi).le pi_pos.le)))
  have hi : a<π := by
    have H := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one ((B+φ)/π))
    change B+φ-(n:ℝ)*π<π
    change B+φ<((n:ℝ)+1)*π at H;linarith
  have norm : sqrt (1+(u/h)^2) = r/h := by
    have H : 1+(u/h)^2=(u^2+h^2)/h^2 := by field_simp;ring
    rw [H,sqrt_div (by positivity),sqrt_sq hh.le]
  have proj : sin (B+φ)=(sin B+(u/h)*cos B)*(h/r) := by
    dsimp only [φ];rw [sin_add,cos_arctan,sin_arctan,norm];field_simp
  have shift : B+φ=a+n*π := by dsimp [a];ring
  have val := congrArg abs proj
  rw [shift,sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi lo hi.le),abs_mul,raw,abs_of_pos (div_pos hh hr)] at val
  have sine : sin a=v*h/(k*r) := val.trans (by ring)
  have realize (left : Bool) (eq : complementaryAngle left u v k=a-φ) :
      p=complementaryTime k (complementaryAngle left u v k) n := by
    apply (integralIso k hk.1 hk.2).symm.injective
    change B=amplitude k hk.1 hk.2 (firstIntegral k _+2*n*K k)
    rw [Winding.amplitude_half_turns hk,amplitude_integral,eq]
    linarith
  by_cases mid : a≤π/2
  · refine ⟨n,true,realize true ?_⟩
    change arcsin (v*h/(k*r))-φ=_
    rw [←sine,arcsin_sin (by linarith [pi_pos]) mid]
  · refine ⟨n,false,realize false ?_⟩
    change π-arcsin (v*h/(k*r))-φ=_
    rw [←sine,←sin_pi_sub a,arcsin_sin (by linarith [pi_pos]) (by linarith)];ring

/-- Every positive-time complementary hit supplies a principal branch and a
nonnegative integer index, and its midpoint sine has the reconstructed sign. -/
theorem complementary_source_exhaustion {u v k σ σU ρ η p : ℝ} (hu : 0<u) (hv : 0<v)
    (hk : k∈Ioo 0 1) (hs : σ^2=1) (hU : σU^2=1) (hV : ρ^2=1) (hp : 0<p) (ce : cos η=0) :
    let J := core k hk.1 hk.2
    J.halfAngleTarget σ (firstIntegral k η-p) (2*k*p)=((σU*u,ρ*v),0) →
      ∃ (n : ℕ) (left : Bool), p=complementaryTime k (complementaryAngle left u v k) n ∧
        complementaryIndex left u v k=n ∧ σ=σU ∧ sin η= -σ*ρ*(-1)^n ∧
        (let z := 1+u^2+v^2; 2*v^2/(z+sqrt (z^2-4*v^2))≤k^2) := by
  intro J hit
  let τ := firstIntegral k η
  let B := amplitude k hk.1 hk.2 p
  let d := speed k B
  let h := sqrt (1-k^2)
  let q := p-epsilon k hk.1 hk.2 p
  have hh : 0<h := sqrt_pos.mpr (by nlinarith [hk.1,hk.2])
  have hd : 0<d := speed_pos k hk.1 hk.2 B
  have qp : 0<q := J.toJacobiFull.q_pos hp
  have onesq : sin η^2=1 := by have H := sin_sq_add_cos_sq η;rw [ce] at H;linarith
  have D : J.d τ=h := by
    change speed k (amplitude k hk.1 hk.2 (firstIntegral k η))=_
    rw [amplitude_integral];unfold speed;rw [onesq,mul_one]
  have S : J.s τ=sin η := congrArg sin (amplitude_integral k hk.1 hk.2 η)
  change J.halfAngleTarget σ (τ-p) (2*J.k*p)=_ at hit
  rw [J.half_angle_atlas,D,S] at hit
  obtain ⟨⟨U,V⟩,_⟩ := Prod.mk.inj hit |>.imp_left Prod.mk.inj
  change σ*(q*h/d)=σU*u at U
  have f1 : J.toJacobiFull.f1 p= -(cos B*q)-d*sin B := by
    change cos B*(epsilon k hk.1 hk.2 p-p)-d*sin B=_;dsimp [q];ring
  rw [f1] at V
  change σ*(k*(-(cos B*q)-d*sin B)*sin η/d)=ρ*v at V
  have unitabs {x : ℝ} (eq : x^2=1) : |x|=1 := by rcases sq_eq_one_iff.mp eq with a|a <;> rw [a] <;> norm_num
  have Uabs := congrArg abs U
  rw [abs_mul,abs_mul,unitabs hs,unitabs hU,abs_of_pos (div_pos (mul_pos qp hh) hd),abs_of_pos hu,one_mul,one_mul] at Uabs
  have same := mul_right_cancel₀ hu.ne' (Uabs ▸ U : σ*u=σU*u)
  have ratio : q/d=u/h := by field_simp at Uabs ⊢;linear_combination Uabs
  have productEq : (-σ*sin η)*k*(sin B+u/h*cos B)=ρ*v := by
    rw [←ratio];field_simp at V ⊢;linear_combination V
  have absEq := congrArg abs productEq
  simp only [abs_mul,abs_neg,unitabs hs,unitabs onesq,unitabs hV,one_mul,abs_of_pos hk.1,abs_of_pos hv] at absEq
  have angular : |sin B+u/h*cos B|=v/k := by apply (eq_div_iff hk.1.ne').mpr; linarith
  obtain ⟨n,left,time⟩ := complementary_normalization hu hk hp angular
  let A := complementaryAngle left u v k
  have lift : B=A+n*π := by
    change amplitude k hk.1 hk.2 p=_
    rw [time,complementaryTime,Winding.amplitude_half_turns hk,amplitude_integral]
  have shifted : sin B+u/h*cos B=(-1)^n*(sin A+u/h*cos A) := by
    rw [lift,sin_add_nat_mul_pi,cos_add_nat_mul_pi];ring
  have rr : |(-1:ℝ)^n|=1 := by simp
  have normang : |sin A+u/h*cos A|=v/k := by simpa only [shifted,abs_mul,rr,one_mul] using angular
  have feasible : ∃ a : ℝ, sin a+(u/h)*cos a=v/k := by
    rcases abs_choice (sin A+u/h*cos A) with plus|minus
    · exact ⟨A,plus ▸ normang⟩
    · refine ⟨A+π,?_⟩;rw [sin_add_pi,cos_add_pi];rw [minus] at normang;linarith
  have ad := (exact_threshold hu hv hk.1 hk.2).mp feasible
  have principal : sin A+u/h*cos A=v/k := by
    apply (complementary_angles hu hv hk.1 hk.2 ad A).mpr
    refine ⟨0,?_⟩;cases left <;> simp [A,complementaryAngle]
  have parity : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have dA : d=speed k A := by dsimp [d];rw [lift];simp [speed,sin_add_nat_mul_pi,mul_pow,parity]
  have qA := complementary_drift hk A n
  change complementaryTime k A n-epsilon k hk.1 hk.2 (complementaryTime k A n)=_ at qA
  have ueq : u=h*(2*n*(K k-Floquet.E k)+firstIntegral k A-secondIntegral k A)/speed k A := by
    rw [←qA,←time,←dA,←Uabs];dsimp [q];ring
  have veq : v=k*(sin A+(2*n*(K k-Floquet.E k)+firstIntegral k A-secondIntegral k A)*cos A/speed k A) := by
    rw [←qA,←time,←dA]
    rw [←ratio] at principal
    change v=k*(sin A+q*cos A/d)
    field_simp [hk.1.ne',hd.ne'] at principal ⊢
    linear_combination -principal
  refine ⟨n,left,time,((complementary_index hk.1 hk.2 n).mp ⟨ueq,veq⟩).1,same,?_,ad⟩
  rw [shifted,principal] at productEq
  field_simp [hk.1.ne'] at productEq
  have sign : -σ*sin η*(-1)^n=ρ := by
    linear_combination productEq
  linear_combination -σ*(-1:ℝ)^n*sign - sin η*(((-1:ℝ)^n)^2*hs+parity)

/-- Initial momenta and travel time of a rotating source, with midpoint
amplitude η and half-time p. -/
def complementarySource {k : ℝ} (hk : k∈Ioo 0 1) (σ η p : ℝ) : Fin 4 → ℝ :=
  let ψ := firstIntegral k η-p
  let J := core k hk.1 hk.2
  ![σ*J.s ψ,-J.c ψ,σ*J.d ψ/k,2*k*p]

/-- Changing the lift of the same midpoint direction preserves every raw
source coordinate, even after shifting to the initial phase. -/
theorem complementary_source_lift {k η ξ : ℝ} (hk : k∈Ioo 0 1) (σ p : ℝ)
    (s : sin η=sin ξ) (c : cos η=cos ξ) :
    complementarySource hk σ η p=complementarySource hk σ ξ p := by
  let J := core k hk.1 hk.2
  let τ := firstIntegral k η
  let υ := firstIntegral k ξ
  have S : J.s τ=J.s υ := by change sin (amplitude k _ _ _) = sin (amplitude k _ _ _);simp [τ,υ,amplitude_integral,s]
  have C : J.c τ=J.c υ := by change cos (amplitude k _ _ _) = cos (amplitude k _ _ _);simp [τ,υ,amplitude_integral,c]
  have D : J.d τ=J.d υ := by change speed k (amplitude k _ _ _) = speed k (amplitude k _ _ _);simp [τ,υ,amplitude_integral,speed,s]
  obtain ⟨S₁,C₁,D₁⟩ := JacobiCore.Addition.addition J τ (-p)
  obtain ⟨S₂,C₂,D₂⟩ := JacobiCore.Addition.addition J υ (-p)
  change ![σ*J.s (τ-p),-J.c (τ-p),σ*J.d (τ-p)/k,2*k*p]=
    ![σ*J.s (υ-p),-J.c (υ-p),σ*J.d (υ-p)/k,2*k*p]
  simp only [sub_eq_add_neg,S₁,S₂,C₁,C₂,D₁,D₂,JacobiCore.Addition.addS,JacobiCore.Addition.addC,
    JacobiCore.Addition.addD,JacobiCore.Addition.numS,JacobiCore.Addition.numC,JacobiCore.Addition.numD,
    JacobiCore.Addition.delta,S,C,D]

/-- Two raw complementary sources with identical momenta have the same
positive modulus, since k squared times the sum of the first and third
squared momenta is one. -/
theorem complementary_modulus_recovery {k : ℝ} (hk : k∈Ioo 0 1) {σ : ℝ} (hs : σ^2=1)
    (η p : ℝ) : let S := complementarySource hk σ η p
    k^2*(S 0^2+S 2^2)=1 := by
  intro S
  let J := core k hk.1 hk.2
  let ψ := firstIntegral k η-p
  change k^2*((σ*J.s ψ)^2+(σ*J.d ψ/k)^2)=1
  rw [div_pow,mul_pow,mul_pow,hs]
  field_simp [hk.1.ne']
  have eq := J.sd ψ
  change (J.d ψ)^2=1-k^2*(J.s ψ)^2 at eq
  linear_combination eq

def thresholdSquared (u v : ℝ) :=
  let z := 1+u^2+v^2
  2*v^2/(z+sqrt (z^2-4*v^2))

/-- Keep the left representative at the common endpoint. -/
structure ComplementaryLabel (u v : ℝ) where
  k : ℝ
  modulus : k∈Ioo 0 1
  n : ℕ
  left : Bool
  admissible : thresholdSquared u v≤k^2
  index_eq : complementaryIndex left u v k=n
  glued : k^2=thresholdSquared u v → left=true

def signedMidpoint (σ ρ : ℝ) (n : ℕ) := (-σ*ρ*(-1)^n)*(π/2)

private theorem midpoint_values {σ ρ : ℝ} (hs : σ^2=1) (hr : ρ^2=1) (n : ℕ) :
    cos (signedMidpoint σ ρ n)=0 ∧ sin (signedMidpoint σ ρ n)= -σ*ρ*(-1)^n := by
  have parity : ((-1:ℝ)^n)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have eq : (-σ*ρ*(-1)^n)^2=1 := by rw [mul_pow,mul_pow,neg_sq,hs,hr,parity];norm_num
  unfold signedMidpoint
  rcases sq_eq_one_iff.mp eq with H|H <;> rw [H] <;> simp

def ComplementaryLabel.source {u v : ℝ} (a : ComplementaryLabel u v) (σ ρ : ℝ) :=
  complementarySource a.modulus σ (signedMidpoint σ ρ a.n)
    (complementaryTime a.k (complementaryAngle a.left u v a.k) a.n)

/-- The target fiber in raw (initial momenta, travel time) coordinates.
Membership uses the rotating endpoint at a positive time on cos η = 0. -/
def ComplementaryFiber (U V : ℝ) : Set (Fin 4 → ℝ) :=
  {S | ∃ (k : ℝ) (hk : k∈Ioo 0 1) (σ η p : ℝ), σ^2=1 ∧ cos η=0 ∧ 0<p ∧
    (core k hk.1 hk.2).halfAngleTarget σ (firstIntegral k η-p) (2*k*p)=((U,V),0) ∧
    S=complementarySource hk σ η p}

/-- Integer index solutions, with the two threshold angles identified once,
parametrize exactly the complete positive-time complementary fiber. -/
theorem complementary_source_bijection {u v σ ρ : ℝ} (hu : 0<u) (hv : 0<v)
    (hs : σ^2=1) (hr : ρ^2=1) :
    Function.Injective (fun a : ComplementaryLabel u v => a.source σ ρ) ∧
    Set.range (fun a : ComplementaryLabel u v => a.source σ ρ)=ComplementaryFiber (σ*u) (ρ*v) := by
  constructor
  · intro a b equal
    obtain ⟨k,hk,n,i,ad,idx,g⟩ := a
    obtain ⟨l,hl,m,j,bd,jdx,f⟩ := b
    have H := complementary_modulus_recovery hk hs (signedMidpoint σ ρ n)
      (complementaryTime k (complementaryAngle i u v k) n)
    have G := complementary_modulus_recovery hl hs (signedMidpoint σ ρ m)
      (complementaryTime l (complementaryAngle j u v l) m)
    dsimp only [ComplementaryLabel.source] at equal
    dsimp only at H G
    rw [equal] at H
    have modEq : k=l := by
      have positive := hk.1
      have other := hl.1
      generalize complementarySource hl σ (signedMidpoint σ ρ m)
        (complementaryTime l (complementaryAngle j u v l) m)=S at H G
      have ne : S 0^2+S 2^2≠0 := by intro z;rw [z,mul_zero] at G;norm_num at G
      have sqeq := mul_right_cancel₀ ne (H.trans G.symm)
      nlinarith
    subst l
    have T := congrFun equal 3
    obtain ⟨rfl,S⟩ := (complementary_time_identification hu hv hk n m i j ad).mp T
    have sides : i=j := S.elim id fun edge => (g edge).trans (f edge).symm
    subst j;rfl
  · ext S
    constructor
    · rintro ⟨a,rfl⟩
      let p := complementaryTime a.k (complementaryAngle a.left u v a.k) a.n
      let η := signedMidpoint σ ρ a.n
      have H := (complementary_source_iff hu hv a.modulus hs hr a.n a.left a.admissible).mp a.index_eq
      have pp : 0<p := (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) a.modulus.1)).mp H.1
      exact ⟨a.k,a.modulus,σ,η,p,hs,(midpoint_values hs hr a.n).1,pp,
        (raw_at_zero _ _ _ _ _ _).mpr H.2,rfl⟩
    · rintro ⟨k,hk,s,η,p,sq,ce,hp,hit,rfl⟩
      obtain ⟨n,i,time,idx,rfl,se,feasible⟩ := complementary_source_exhaustion hu hv hk sq hs hr hp ce hit
      let A := complementaryAngle i u v k
      change thresholdSquared u v≤k^2 at feasible
      let j := if k^2=thresholdSquared u v then true else i
      have agree : complementaryAngle j u v k=A := by
        by_cases edge : k^2=thresholdSquared u v
        · simp only [j,if_pos edge]
          cases i
          · exact (complementary_gluing hu hv hk.1 hk.2 feasible).mpr edge
          · rfl
        · simp [j,edge,A]
      have idj : complementaryIndex j u v k=n := by
        simpa only [complementaryIndex,agree,A] using idx
      let label : ComplementaryLabel u v := ⟨k,hk,n,j,feasible,idj,fun edge => by simp [j,edge]⟩
      refine ⟨label,?_⟩
      change complementarySource hk s (signedMidpoint s ρ n) (complementaryTime k (complementaryAngle j u v k) n)=_
      rw [agree,←time]
      exact complementary_source_lift hk s p ((midpoint_values sq hr n).2.trans se.symm)
        ((midpoint_values sq hr n).1.trans ce.symm)

/-- Every reconstructed raw tuple is realized by a unit Hamiltonian
trajectory ending at the Cartesian target with real heading zero. -/
theorem complementary_hamiltonian_source {U V : ℝ} {S : Fin 4 → ℝ} (mem : S∈ComplementaryFiber U V) :
    Winding.physicalWindingSource (-2*V) (-2*U) 0 0 S := by
  obtain ⟨k,hk,σ,η,p,hs,_,hp,hit,rfl⟩ := mem
  let ψ := firstIntegral k η-p
  let J := core k hk.1 hk.2
  let F := full k hk.1 hk.2
  have H := (raw_at_zero J σ ψ (2*k*p) U V).mp hit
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

end SE2Inverse.ZeroHeading
