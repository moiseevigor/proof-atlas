import SE2Conjugate.EdgeSignIdentity

noncomputable section
namespace JacobiConcrete
open Real Set Filter
open scoped Topology

def edgeFactorA (k A : ℝ) :=
  -cos A-speed k A*sin A/(firstIntegral k A-secondIntegral k A)

def edgeFactorB (k A : ℝ) :=
  -cos A+speed k A*sin A/secondIntegral k A

theorem edge_factor_constraint (k A : ℝ) (he : secondIntegral k A ≠ 0)
    (hq : firstIntegral k A-secondIntegral k A ≠ 0) :
    (1-edgeFactorA k A*edgeFactorB k A)*
      (secondIntegral k A*(firstIntegral k A-secondIntegral k A))=upperEdgeX k A := by
  unfold edgeFactorA edgeFactorB upperEdgeX
  field_simp [he,hq]
  linear_combination -(secondIntegral k A*(firstIntegral k A-secondIntegral k A))*
    (Real.sin_sq_add_cos_sq A)

private theorem factor_rates {c s d q e : ℝ → ℝ} {x C S D Q E : ℝ}
    (hc : HasDerivAt c C x) (hs : HasDerivAt s S x) (hd : HasDerivAt d D x)
    (hq : HasDerivAt q Q x) (he : HasDerivAt e E x) (nq : q x≠0) (ne : e x≠0) :
    HasDerivAt (fun y => -c y-d y*s y/q y)
      (-C-(D*s x+d x*S)/q x+d x*s x*Q/(q x)^2) x ∧
    HasDerivAt (fun y => -c y+d y*s y/e y)
      (-C+(D*s x+d x*S)/e x-d x*s x*E/(e x)^2) x := by
  constructor
  · apply (hc.neg.sub ((hd.mul hs).div hq nq)).congr_deriv
    simp only [Pi.mul_apply]
    field_simp [nq]; ring
  · apply (hc.neg.add ((hd.mul hs).div he ne)).congr_deriv
    simp only [Pi.mul_apply]
    field_simp [ne]; ring

theorem edge_factors_amplitude {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (he : secondIntegral k A ≠ 0) (hq : firstIntegral k A-secondIntegral k A ≠ 0) :
    let s := sin A
    let c := cos A
    let d := speed k A
    let q := firstIntegral k A-secondIntegral k A
    let e := secondIntegral k A
    let D := -k^2*s*c/d
    HasDerivAt (fun x => edgeFactorA k x) (s-(D*s+d*c)/q+d*s*(k^2*s^2/d)/q^2) A ∧
    HasDerivAt (fun x => edgeFactorB k x) (s+(D*s+d*c)/e-d*s*d/e^2) A := by
  intro s c d q e D
  have H := (hasDerivAt_firstIntegral k hk.1 hk.2 A).sub (hasDerivAt_secondIntegral k A)
  have Q : HasDerivAt (fun a => firstIntegral k a-secondIntegral k a) (k^2*s^2/d) A := by
    apply H.congr_deriv
    dsimp [weight,d,s]
    field_simp [(speed_pos k hk.1 hk.2 A).ne']
    nlinarith [speed_sq k A hk.1 hk.2]
  simpa only [s,c,d,q,e,D,edgeFactorA,edgeFactorB,neg_neg] using factor_rates (Real.hasDerivAt_cos A) (Real.hasDerivAt_sin A)
    (hasDerivAt_speed_amplitude k A hk.1 hk.2) Q (hasDerivAt_secondIntegral k A) hq he

theorem edge_factors_modulus {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (he : secondIntegral k A ≠ 0) (hq : firstIntegral k A-secondIntegral k A ≠ 0) :
    let s := sin A
    let c := cos A
    let d := speed k A
    let q := firstIntegral k A-secondIntegral k A
    let e := secondIntegral k A
    let D := -k*s^2/d
    let Q := k*(e-s*c/d)/(1-k^2)
    HasDerivAt (fun x => edgeFactorA x A) (-D*s/q+d*s*Q/q^2) k ∧
    HasDerivAt (fun x => edgeFactorB x A) (D*s/e+d*s*(q/k)/e^2) k := by
  intro s c d q e D Q
  have E := hasDerivAt_secondIntegral_modulus k A hk.1 hk.2
  have H := (hasDerivAt_firstIntegral_modulus k A hk.1 hk.2).sub E
  have Qd : HasDerivAt (fun x => firstIntegral x A-secondIntegral x A) Q k := by
    apply H.congr_deriv
    have j : 0<1-k^2 := by nlinarith [hk.1,hk.2]
    dsimp [Q,e,s,c,d,firstModulusPrimitive,secondModulusPrimitive,boundaryTerm]
    field_simp [hk.1.ne',j.ne',(speed_pos k hk.1 hk.2 A).ne']; ring
  have Ed : HasDerivAt (fun x => secondIntegral x A) (-(q/k)) k := by
    apply E.congr_deriv
    dsimp [q,secondModulusPrimitive]; ring
  have Hs := factor_rates (hasDerivAt_const k (cos A)) (hasDerivAt_const k (sin A))
    (hasDerivAt_speed_modulus k A hk.1 hk.2) Qd Ed hq he
  constructor
  · exact Hs.1.congr_deriv (by dsimp [D,s,d,speedModulus]; ring)
  · exact Hs.2.congr_deriv (by dsimp [D,s,d,speedModulus]; ring)

/-- Normalize the four partial derivatives in the reflected endpoint variables.
The two inputs carrying geometric information are the edge ratio for q and
the identity d²=g²D, obtained from the two Jacobi identities. -/
theorem normalized_factor_rates {k r u g d : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hr : r∈Ioo (0:ℝ) 1) (hu : 0<u) (hg : 0<g) (hd : 0<d)
    (h : d^2=g^2*(1+(1-k^2)*r^2*u^2)) :
    let m := k^2
    let T := 1-r
    let B := 1+r^2*u^2
    let C := 1+r*u^2
    let D := 1+(1-m)*r^2*u^2
    let F := SE2UpperEdge.minusF m r u
    let N := F-r*B
    let s := r*u*g
    let c := -g
    let e := d/u
    let q := d*C/(u*T)
    let dA := -m*s*c/d
    let dk := -k*s^2/d
    let Q := k*(e-s*c/d)/(1-m)
    (s-(dA*s+d*c)/q+d*s*(m*s^2/d)/q^2)/g=u*B*F/(C^2*D) ∧
    (s+(dA*s+d*c)/e-d*s*d/e^2)/g= -u*N/D ∧
    k*(1-m)*(-dk*s/q+d*s*Q/q^2)/g=m*r*u^2*T*N/(C^2*D) ∧
    k*(1-m)*(dk*s/e+d*s*(q/k)/e^2)/g=r*u^2*(1-m)*F/(T*D) := by
  intro m T B C D F N s c e q dA dk Q
  have t : T≠0 := (sub_pos.mpr hr.2).ne'
  have j : 0<1-m := by dsimp [m]; nlinarith [hk.1,hk.2]
  have cp : C≠0 := by dsimp [C]; have := hr.1; positivity
  have dp : D≠0 := by dsimp [D]; positivity
  have h2 : d^2=g^2*D := h
  dsimp only [s,c,e,q,dA,dk,Q]
  refine ⟨?_,?_,?_,?_⟩ <;>
    field_simp [t,j.ne',cp,dp,hu.ne',hg.ne',hd.ne',hk.1.ne'] <;>
    ring_nf <;> simp only [h2] <;>
    dsimp only [N,F,B,C,D,T,m,SE2UpperEdge.minusF] <;> ring

/-- The four normalized rates evaluated on the constructed endpoint at k. -/
theorem actual_edge_factor_rates {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (crit : 2*secondIntegral k (π/2)<K k) :
    let A := edgeAmplitude k
    let g := -cos A
    let d := speed k A
    let e := secondIntegral k A
    let r := e*sin A/(g*d)
    let u := d/e
    let T := 1-r
    let B := 1+r^2*u^2
    let C := 1+r*u^2
    let D := 1+(1-k^2)*r^2*u^2
    let F := SE2UpperEdge.minusF (k^2) r u
    let N := F-r*B
    deriv (edgeFactorA k) A/g = u*B*F/(C^2*D) ∧
    deriv (edgeFactorB k) A/g = -u*N/D ∧
    k*(1-k^2)*deriv (fun x => edgeFactorA x A) k/g = k^2*r*u^2*T*N/(C^2*D) ∧
    k*(1-k^2)*deriv (fun x => edgeFactorB x A) k/g = r*u^2*(1-k^2)*F/(T*D) := by
  intro A g d e r u T B C D F N
  let J := full k hk.1 hk.2
  let p := J.p1
  let q := firstIntegral k A-e
  have ha : A=amplitude k hk.1 hk.2 p := by simp [A,edgeAmplitude,hk,J,p]
  have hp : firstIntegral k A=p := by rw [ha,integral_amplitude]
  have sc : 2*J.E<J.K := by dsimp [J]; rwa [full_E,full_K]
  have H := J.upper_edge_constraint sc
  obtain ⟨hs,hg,hq,he,H⟩ := H
  change 0<J.s p at hs
  change 0< -J.c p at hg
  change 0<J.toJacobiData.q p at hq
  change 0<J.eps p at he
  have S : J.s p=sin A := by rw [ha]; rfl
  have G : -J.c p=g := by dsimp [g]; rw [ha]; rfl
  have DD : J.d p=d := by dsimp [d]; rw [ha]; rfl
  have EE : J.eps p=e := by dsimp [e]; rw [ha]; rfl
  rw [S] at hs
  rw [G] at hg
  rw [EE] at he
  have qeq : J.toJacobiData.q p=q := by change p-J.eps p=_; rw [EE,← hp]
  rw [qeq] at hq
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have ud : 0<u := div_pos hd he
  have rd : 0<r := div_pos (mul_pos he hs) (mul_pos hg hd)
  change J.toJacobiData.q p*((-J.c p)*J.d p-J.eps p*J.s p)=J.d p*((-J.c p)*J.eps p+J.s p*J.d p) at H
  rw [qeq,S,G,DD,EE] at H
  have rt : r<1 := (div_lt_one (mul_pos hg hd)).2 (by
    have V := mul_pos hd (add_pos (mul_pos hg he) (mul_pos hs hd))
    rw [← H] at V
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hq).mp V))
  have sg : sin A=r*u*g := by dsimp [r,u]; field_simp [hg.ne',hd.ne',he.ne']
  have cg : cos A= -g := by simp [g]
  have de : d/u=e := by dsimp [u]; field_simp [hd.ne',he.ne']
  have qr := (J.upper_edge_ratios sc).2.1
  change J.toJacobiData.q p/J.eps p=(1+_)/(1-_) at qr
  rw [qeq,EE,S,G,DD] at qr
  change q/e=C/T at qr
  have tn : T≠0 := (sub_pos.mpr rt).ne'
  have dq : d*C/(u*T)=q := by
    have h := (div_eq_div_iff he.ne' tn).mp qr
    field_simp [ud.ne',tn]
    calc d*C = (e*C)*u := by dsimp [u]; field_simp [he.ne']
         _ = _ := by linear_combination -u*h
  have unit := Real.sin_sq_add_cos_sq A
  have d2 := speed_sq k A hk.1 hk.2
  rw [sg,cg] at unit
  rw [sg] at d2
  have rel : d^2=g^2*D := by
    dsimp [D]; linear_combination d2-unit
  have V := normalized_factor_rates hk ⟨rd,rt⟩ ud hg hd rel
  dsimp only at V
  change d*(1+r*u^2)/(u*(1-r))=q at dq
  rw [dq,de,← sg,← cg] at V
  have amp := edge_factors_amplitude hk he.ne' hq.ne'
  have mod := edge_factors_modulus hk he.ne' hq.ne'
  rw [amp.1.deriv,amp.2.deriv,mod.1.deriv,mod.2.deriv]
  exact V

/-- Chain rule along an amplitude graph, expressed through its two coordinate derivatives. -/
private theorem graph_deriv (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (k : ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (k,v k)) (hv : DifferentiableAt ℝ v k) :
    HasDerivAt (fun x => f x (v x))
      (deriv (fun x => f x (v k)) k + deriv (f k) (v k)*deriv v k) k := by
  let L := fderiv ℝ (Function.uncurry f) (k,v k)
  have x := hf.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k (v k)))
  have y := hf.hasFDerivAt.comp_hasDerivAt (v k) ((hasDerivAt_const (v k) k).prodMk (hasDerivAt_id' (v k)))
  have z := hf.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk hv.hasDerivAt)
  apply z.congr_deriv
  change L (1,deriv v k)=_
  rw [show deriv (fun x => f x (v k)) k=L (1,0) from x.deriv,
      show deriv (f k) (v k)=L (0,1) from y.deriv,
      show ((1,deriv v k):ℝ × ℝ)=(1,0)+deriv v k • ((0,1):ℝ × ℝ) by ext <;> simp,map_add,map_smul]
  simp [mul_comm]

private theorem factor_joint {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (he : secondIntegral k A≠0) (hq : firstIntegral k A-secondIntegral k A≠0) :
    DifferentiableAt ℝ (Function.uncurry edgeFactorA) (k,A) ∧
    DifferentiableAt ℝ (Function.uncurry edgeFactorB) (k,A) := by
  have P := (hasStrictFDerivAt_firstIntegral k A hk.1 hk.2).differentiableAt
  have E := (hasStrictFDerivAt_secondIntegral k A hk.1 hk.2).differentiableAt
  have D : DifferentiableAt ℝ (fun v : ℝ × ℝ => speed v.1 v.2) (k,A) := by
    unfold speed; fun_prop (disch := exact (radicand_pos k hk.1 hk.2 A).ne')
  have C := Real.differentiable_cos.differentiableAt.comp (x := (k,A)) differentiableAt_snd
  have S := Real.differentiable_sin.differentiableAt.comp (x := (k,A)) differentiableAt_snd
  have M := D.mul S
  have L := M.mul ((P.sub E).inv (by exact hq))
  have R := M.mul (E.inv (by exact he))
  constructor
  · apply (C.neg.sub L).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x => by
      change -cos x.2-speed x.1 x.2*sin x.2/(firstIntegral x.1 x.2-secondIntegral x.1 x.2)=_
      rw [div_eq_mul_inv]; rfl)
  · apply (C.neg.add R).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x => by
      change -cos x.2+speed x.1 x.2*sin x.2/secondIntegral x.1 x.2=_
      rw [div_eq_mul_inv]; rfl)

private theorem edge_data {k : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (crit : 2*secondIntegral k (π/2)<K k) :
    let A := edgeAmplitude k
    let s := sin A
    let g := -cos A
    let e := secondIntegral k A
    let q := firstIntegral k A-e
    let d := speed k A
    let r := e*s/(g*d)
    let u := d/e
    let C := 1+r*u^2
    let B := 1+r^2*u^2
    0<g ∧ 0<e ∧ 0<q ∧ 0<u ∧ r∈Ioo (0:ℝ) 1 ∧
      g^2*B=1 ∧ edgeFactorA k A=g*B/C ∧ edgeFactorB k A=g*C ∧
      edgeFactorA k A*edgeFactorB k A=1 := by
  intro A s g e q d r u C B
  let J := full k hk.1 hk.2
  let p := J.p1
  have ha : A=amplitude k hk.1 hk.2 p := by simp [A,edgeAmplitude,hk,J,p]
  have hp : firstIntegral k A=p := by rw [ha,integral_amplitude]
  have sc : 2*J.E<J.K := by dsimp [J]; rwa [full_E,full_K]
  have H := J.upper_edge_constraint sc
  have S : J.s p=s := by dsimp [s]; rw [ha]; rfl
  have G : -J.c p=g := by dsimp [g]; rw [ha]; rfl
  have DD : J.d p=d := by dsimp [d]; rw [ha]; rfl
  have EE : J.eps p=e := by dsimp [e]; rw [ha]; rfl
  have QQ : J.toJacobiData.q p=q := by change p-J.eps p=_; rw [EE,← hp]
  change 0<J.s p ∧ 0< -J.c p ∧ 0<J.toJacobiData.q p ∧ 0<J.eps p ∧
    J.toJacobiData.q p*((-J.c p)*J.d p-J.eps p*J.s p)=J.d p*((-J.c p)*J.eps p+J.s p*J.d p) at H
  rw [S,G,EE,DD,QQ] at H
  obtain ⟨hs,hg,hq,he,H⟩ := H
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have hu : 0<u := div_pos hd he
  have hr : 0<r := div_pos (mul_pos he hs) (mul_pos hg hd)
  have rt : r<1 := (div_lt_one (mul_pos hg hd)).2 (by
    have V := mul_pos hd (add_pos (mul_pos hg he) (mul_pos hs hd))
    rw [← H] at V; exact sub_pos.mp ((mul_pos_iff_of_pos_left hq).mp V))
  have sg : s=r*u*g := by dsimp [r,u]; field_simp [hg.ne',hd.ne',he.ne']
  have gb : g^2*B=1 := by
    have un := Real.sin_sq_add_cos_sq A
    change s^2+cos A^2=1 at un
    rw [sg,show cos A= -g by simp [g]] at un
    dsimp [B]; linear_combination un
  have b : edgeFactorB k A=g*C := by
    change g+d*s/e=_
    rw [sg]; change g+d*(r*u*g)/e=g*(1+r*u^2)
    calc _ = g+u*(r*u*g) := by dsimp [u]; ring
         _ = _ := by ring
  have ab : edgeFactorA k A*edgeFactorB k A=1 := by
    have F := edge_factor_constraint k A he.ne' hq.ne'
    have z := (upper_edge_transverse hk crit).1
    rw [← ha] at z
    rw [z] at F
    exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_right (mul_ne_zero he.ne' hq.ne')) |>.symm
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨hg,he,hq,hu,⟨hr,rt⟩,gb,?_,b,ab⟩
  apply (eq_div_iff cp.ne').2
  rw [b] at ab
  apply mul_left_cancel₀ hg.ne'
  linear_combination ab-gb

theorem upper_slope_deriv_pos {k κ : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hκ : κ∈Ioo (0:ℝ) 1) (hc : K κ=2*secondIntegral κ (π/2)) (lt : κ<k) :
    0<deriv upperPatchSlope k := by
  let A := edgeAmplitude k
  let g := -cos A
  let d := speed k A
  let e := secondIntegral k A
  let r := e*sin A/(g*d)
  let u := d/e
  let T := 1-r
  let B := 1+r^2*u^2
  let C := 1+r*u^2
  let D := 1+(1-k^2)*r^2*u^2
  let F := SE2UpperEdge.minusF (k^2) r u
  let N := F-r*B
  let j := sqrt (1-k^2)
  let a := edgeFactorA k A
  let b := edgeFactorB k A
  let aA := deriv (edgeFactorA k) A
  let bA := deriv (edgeFactorB k) A
  let ak := deriv (fun x => edgeFactorA x A) k
  let bk := deriv (fun x => edgeFactorB x A) k
  let w := k*(1-k^2)
  let v := deriv edgeAmplitude k
  have gap := gap_strictAnti hκ hk lt
  have zero : normalizedGap κ=0 := by simp [normalizedGap,← hc]
  rw [zero] at gap
  have crit : 2*secondIntegral k (π/2)<K k :=
    sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ hk.1).mp gap)
  obtain ⟨hg,he,hq,hu,hr,gb,ea,eb,_⟩ := edge_data hk crit
  change 0<g at hg
  change 0<u at hu
  change r∈Ioo (0:ℝ) 1 at hr
  change g^2*B=1 at gb
  change a=g*B/C at ea
  change b=g*C at eb
  have jm : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have jp : 0<j := sqrt_pos.mpr jm
  have jsq : j^2=1-k^2 := sq_sqrt jm.le
  have cp : 0<C := by dsimp [C]; have := hr.1; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  have tp : 0<T := sub_pos.mpr hr.2
  have ap : 0<a := ea ▸ div_pos (mul_pos hg bp) cp
  have hz := actual_edge_factor_rates hk crit
  obtain ⟨za,zb,zk,zl⟩ := hz
  change aA/g=u*B*F/(C^2*D) at za
  change bA/g= -u*N/D at zb
  change w*ak/g=k^2*r*u^2*T*N/(C^2*D) at zk
  change w*bk/g=r*u^2*(1-k^2)*F/(T*D) at zl
  have y : 0<aA*b+a*bA := by
    have eq : aA*b+a*bA = g^2*u*B*(r*B)/(C*D) := by
      rw [ea,eb,(div_eq_iff hg.ne').mp za,(div_eq_iff hg.ne').mp zb]
      dsimp [N]; field_simp [cp.ne',dp.ne']; ring
    rw [eq]; have := hr.1; positivity
  have L := SE2UpperEdge.normalized_edge_determinant (m := k^2) (u := u) hr.1 hr.2 (by linarith only [jm])
  change ((u*B*F/(C^2*D))*C+B/C*(-u*N/D)+(k^2*r*u^2*T*N/(C^2*D))*(-u*N/D)-
    (u*B*F/(C^2*D))*(r*u^2*(1-k^2)*F/(T*D)))/B = r*u*F*SE2UpperEdge.G (k^2) r u/(T*C^2*B*D) at L
  rw [← za,← zb,← zk,← zl] at L
  have sig := upper_edge_sign hk hκ hc lt
  have amp : A=amplitude k hk.1 hk.2 (full k hk.1 hk.2).p1 := by simp [A,edgeAmplitude,hk]
  have sg : 0<F*SE2UpperEdge.G (k^2) r u := by
    dsimp [F,r,u,d,e,g]; rw [amp]; exact sig
  have lp : 0<(aA/g*C+B/C*(bA/g)+(w*ak/g)*(bA/g)-(aA/g)*(w*bk/g))/B := by
    rw [L,mul_assoc (r*u)]; exact div_pos (mul_pos (mul_pos hr.1 hu) sg) (by positivity)
  have det : 0<aA*b+a*bA+w*(ak*bA-aA*bk) := by
    have z := mul_pos ((div_pos_iff_of_pos_right bp).1 lp) (sq_pos_of_pos hg)
    rw [ea,eb]
    apply lt_of_lt_of_eq z
    field_simp [hg.ne',cp.ne']; ring
  have near : ∀ᶠ x in 𝓝 k, x∈Ioo (0:ℝ) 1 ∧ 2*secondIntegral x (π/2)<K x :=
    Filter.Eventually.and (Ioo_mem_nhds hk.1 hk.2) (((hasDerivAt_completeSecond k hk.1 hk.2).continuousAt.const_mul 2).eventually_lt
      (hasDerivAt_K k hk.1 hk.2).continuousAt crit)
  have jd := factor_joint hk he.ne' hq.ne'
  have md := moving_edge_differentiable hk crit
  have da := graph_deriv edgeFactorA edgeAmplitude k jd.1 md
  have db := graph_deriv edgeFactorB edgeAmplitude k jd.2 md
  have one : (fun x => edgeFactorA x (edgeAmplitude x)*edgeFactorB x (edgeAmplitude x))
      =ᶠ[𝓝 k] (fun _ => (1:ℝ)) := near.mono fun _ h => (edge_data h.1 h.2).2.2.2.2.2.2.2.2
  have z := ((da.mul db).congr_of_eventuallyEq one.symm).deriv.symm.trans (deriv_const k 1)
  change (ak+aA*v)*b+a*(bk+bA*v)=0 at z
  have pos := mul_pos ap det
  rw [← SE2UpperEdge.eliminate_endpoint_velocity z] at pos
  have num := (mul_pos_iff_of_pos_right y).mp pos
  have dj := ((hasDerivAt_const k (1:ℝ)).sub ((hasDerivAt_id' k).pow 2)).sqrt jm.ne'
  have dj2 : HasDerivAt (fun x : ℝ => x/sqrt (1-x^2)) (1/j^3) k := by
    apply ((hasDerivAt_id' k).div dj jp.ne').congr_deriv
    change (1*j-k*((0-2*k^(2-1)*1)/(2*j)))/j^2=1/j^3
    field_simp [jp.ne']; norm_num; nlinarith only [jsq]
  have ag : (fun x => x/sqrt (1-x^2)*edgeFactorA x (edgeAmplitude x)) =ᶠ[𝓝 k] upperPatchSlope := by
    filter_upwards [near] with x hx
    rw [upper_slope_graph hx.1]
    unfold edgeHeight edgeFactorA
    have nx := (edge_data hx.1 hx.2).2.2.1.ne'
    congr 1; field_simp [nx]
  have actual := ((dj2.mul da).congr_of_eventuallyEq ag.symm).deriv
  rw [actual]
  change 0<1/j^3*a+k/j*(ak+aA*v)
  have idn : 1/j^3*a+k/j*(ak+aA*v)=(a+w*(ak+aA*v))/j^3 := by
    dsimp [w]; field_simp [jp.ne']; linear_combination k*(ak+aA*v)*jsq
  rw [idn]; exact div_pos num (pow_pos jp _)

/-- Strict increase on the full modulus interval, including comparisons
with the critical modulus as an endpoint on either side. -/
theorem upper_slope_strictMono : StrictMonoOn upperPatchSlope (Ioo (0:ℝ) 1) := by
  obtain ⟨κ,⟨hκ,hc⟩,_⟩ := unique_critical_modulus
  have left := upper_slope_subcritical hκ hc
  have right : StrictMonoOn upperPatchSlope (Ico κ 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico κ 1)
      (upper_slope_continuous.mono (fun k h => ⟨hκ.1.trans_le h.1,h.2⟩))
    intro k hk
    rw [interior_Ico] at hk
    exact upper_slope_deriv_pos ⟨hκ.1.trans hk.1,hk.2⟩ hκ hc hk.1
  intro x hx y hy xy
  by_cases yl : y≤κ
  · exact left ⟨hx.1,xy.le.trans yl⟩ ⟨hy.1,yl⟩ xy
  by_cases xr : κ≤x
  · exact right ⟨xr,hx.2⟩ ⟨xr.trans xy.le,hy.2⟩ xy
  have xl := lt_of_not_ge xr
  have yr := lt_of_not_ge yl
  exact (left ⟨hx.1,xl.le⟩ ⟨hκ.1,le_rfl⟩ xl).trans
    (right ⟨le_rfl,hκ.2⟩ ⟨yr.le,hy.2⟩ yr)

end JacobiConcrete
