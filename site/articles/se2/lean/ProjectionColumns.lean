import SE2Conjugate.ProjectionSign

noncomputable section
namespace JacobiConcrete
open SE2Fold Real Set

def amplitudeU2 (k A : ℝ) :=
  squareU (k^2) (edgeFactorA k A) (edgeFactorB k A) (speed k A)
    (firstIntegral k A-secondIntegral k A)

def amplitudeH2 (k A : ℝ) :=
  squareH (k^2) (edgeFactorA k A) (edgeFactorB k A)

theorem projection_modulus_rates {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let m := k^2
    let s := sin A
    let c := cos A
    let d := speed k A
    let e := secondIntegral k A
    let q := firstIntegral k A-e
    let a := edgeFactorA k A
    let b := edgeFactorB k A
    let T := d^2*(a+c)*(b+c)
    let n := k*(1-m)*T
    let K := modulusColumn m a b c (s^2) (d^2)
    s≠0 → e≠0 → q≠0 → a≠0 → b≠0 → coordZ m a b≠0 →
    Relative (fun z => amplitudeU2 z A) k n (K.1/coordZ m a b) ∧
    Relative (fun z => amplitudeH2 z A) k n (K.2/(a*b)) := by
  intro m s c d e q a b T n K ns ne nq na nb nZ
  let ef := fun z => secondIntegral z A
  let qf := fun z => firstIntegral z A-ef z
  have Ex := hasDerivAt_secondIntegral_modulus k A hk.1 hk.2
  have Qx := (hasDerivAt_firstIntegral_modulus k A hk.1 hk.2).sub Ex
  have de : HasDerivAt ef (-q/k) k := Ex.congr_deriv (by dsimp [secondModulusPrimitive,q,e]; ring)
  have D : 0<1-m := by dsimp [m]; nlinarith [hk.1,hk.2]
  have nd : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have dq : HasDerivAt qf (k*(e-s*c/d)/(1-m)) k := by
    apply Qx.congr_deriv
    dsimp [firstModulusPrimitive,secondModulusPrimitive,boundaryTerm,e,s,c,d,m]
    field_simp [hk.1.ne',show 1-k^2≠0 from D.ne',show speed k A≠0 from nd]; ring
  have ac : a+c= -(d*s/q) := by dsimp [a,edgeFactorA,c,d,s,q,e]; ring
  have bc : b+c=d*s/e := by dsimp [b,edgeFactorB,c,d,s,e]; ring
  have nA : a+c≠0 := ac ▸ neg_ne_zero.mpr (div_ne_zero (mul_ne_zero nd ns) nq)
  have nB : b+c≠0 := bc ▸ div_ne_zero (mul_ne_zero nd ns) ne
  have nT : T≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ nd) nA) nB
  have nn : n≠0 := mul_ne_zero (mul_ne_zero hk.1.ne' D.ne') nT
  have nm : m≠0 := pow_ne_zero _ hk.1.ne'
  let dm := 2*m*(1-m)*T
  have M : HasDerivAt (fun z : ℝ => z^2) (dm/n) k := by
    apply ((hasDerivAt_id' k).pow 2).congr_deriv
    apply (eq_div_iff nn).2
    dsimp [dm,n,m]; ring
  have C : HasDerivAt (fun _ : ℝ => cos A) (0/n) k := by simpa using hasDerivAt_const k (cos A)
  have S : Relative (fun _ : ℝ => sin A) k n 0 := by
    unfold Relative; simpa using hasDerivAt_const k (sin A)
  have Dr : Relative (fun z => speed z A) k n (-m*(1-m)*s^2*(a+c)*(b+c)) := by
    apply (hasDerivAt_speed_modulus k A hk.1 hk.2).congr_deriv
    change -k*s^2/d=d*_/n
    apply (eq_div_iff nn).2
    dsimp only [n,T,m]; field_simp [nd]
  have Qr : Relative qf k n (m*(a+c)^2*((b+c)*c-d^2)) := by
    apply dq.congr_deriv
    change _ = q*_/n
    apply (eq_div_iff nn).2
    dsimp only [n,T]
    rw [ac,bc]
    field_simp [D.ne',nd,nq,ne]; dsimp [m]; ring
  have Er : Relative ef k n ((1-m)*(b+c)^2*d^2) := by
    apply de.congr_deriv
    change _=e*_/n
    apply (eq_div_iff nn).2
    dsimp only [n,T]; rw [ac,bc]; field_simp [hk.1.ne',nq,ne]
  have R := square_projection_rates (m := fun z => z^2) (c := fun _ => cos A) (s := fun _ => sin A) (d := fun z => speed z A) (q := qf) (e := ef) nn nm D.ne' nd nq ne M C S Dr Qr Er na nb nZ
  dsimp only at R
  change Relative _ k n ((projectionColumn m a b c dm (dm/(1-m)) (dm/(m*(1-m))) 0 _ _ _ _).1/_) ∧
    Relative _ k n ((projectionColumn m a b c dm (dm/(1-m)) (dm/(m*(1-m))) 0 _ _ _ _).2/_) at R
  have z1 : dm/(1-m)=2*m*T := by dsimp [dm]; field_simp [D.ne']
  have z2 : dm/(m*(1-m))=2*T := by dsimp [dm]; field_simp [nm,D.ne']
  rw [z1,z2] at R
  exact R

theorem projection_amplitude_rates {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let m := k^2
    let s := sin A
    let c := cos A
    let d := speed k A
    let e := secondIntegral k A
    let q := firstIntegral k A-e
    let a := edgeFactorA k A
    let b := edgeFactorB k A
    let n := d^2*s
    let K := amplitudeColumn m a b c (s^2) (d^2)
    s≠0 → e≠0 → q≠0 → a≠0 → b≠0 → coordZ m a b≠0 →
    Relative (fun z => amplitudeU2 k z) A n (K.1/coordZ m a b) ∧
    Relative (fun z => amplitudeH2 k z) A n (K.2/(a*b)) := by
  intro m s c d e q a b n K ns ne nq na nb nZ
  have nd : d≠0 := (speed_pos k hk.1 hk.2 A).ne'
  have nm : m≠0 := pow_ne_zero _ hk.1.ne'
  have δ : 1-m≠0 := by dsimp [m]; nlinarith [hk.1,hk.2]
  have nn : n≠0 := mul_ne_zero (pow_ne_zero _ nd) ns
  have ac : a+c= -(d*s/q) := by dsimp [a,edgeFactorA,c,d,s,q,e]; ring
  have bc : b+c=d*s/e := by dsimp [b,edgeFactorB,c,d,s,e]; ring
  have M : HasDerivAt (fun _ : ℝ => k^2) (0/n) A := by simpa using hasDerivAt_const A (k^2)
  have C : HasDerivAt cos (-d^2*s^2/n) A := by
    apply (Real.hasDerivAt_cos A).congr_deriv
    apply (eq_div_iff nn).2; dsimp [n,s]; ring
  have S : Relative sin A n (d^2*c) := by
    apply (Real.hasDerivAt_sin A).congr_deriv
    apply (eq_div_iff nn).2; dsimp [n,s,c]; ring
  have Dr : Relative (speed k) A n (-m*s^2*c) := by
    apply (hasDerivAt_speed_amplitude k A hk.1 hk.2).congr_deriv
    change -m*s*c/d=d*_/n; apply (eq_div_iff nn).2
    dsimp only [n]; field_simp [nd]
  have Qr : Relative (fun z => firstIntegral k z-secondIntegral k z) A n (-m*s^2*(a+c)) := by
    apply ((hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A)).congr_deriv
    change 1/d-d=q*(-m*s^2*(a+c))/n
    have ds : d^2=1-m*s^2 := speed_sq k A hk.1 hk.2
    have eq1 : 1/d-d=m*s^2/d := by field_simp [nd]; linarith only [ds]
    rw [eq1,ac]; apply (eq_div_iff nn).2
    dsimp only [n]; field_simp [nd,nq]
  have Er : Relative (secondIntegral k) A n (d^2*(b+c)) := by
    apply (hasDerivAt_secondIntegral k A).congr_deriv
    change d=e*_/n; apply (eq_div_iff nn).2; rw [bc]; dsimp [n]; field_simp [ne]
  have R := square_projection_rates (m := fun _ => k^2) (c := cos) (s := sin) (d := speed k) (q := fun z => firstIntegral k z-secondIntegral k z) (e := secondIntegral k) nn nm δ nd nq ne M C S Dr Qr Er na nb nZ
  simpa only [K,amplitudeColumn,amplitudeU2,amplitudeH2,edgeFactorA,edgeFactorB,coordA,coordB,zero_div,m,a,b,c] using R

end JacobiConcrete
