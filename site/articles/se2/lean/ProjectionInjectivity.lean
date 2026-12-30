import SE2Conjugate.ProjectionColumns

noncomputable section
namespace JacobiConcrete
open SE2Fold Real Set Filter
open scoped Topology

private abbrev Z := ℝ × ℝ
def scaledSource (w : Z) := (w.1,firstIntegral w.1 w.2)

/-- The chart is pulled back by (k,A) ↦ (k,F(k,A)). -/
private theorem chart_factors {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    let J := full k hk.1 hk.2
    let p := firstIntegral k A
    p∈Ioo J.p0 J.p1 →
    edgeFactorA k A=J.toJacobiData.a p ∧ edgeFactorB k A=J.toJacobiData.b p ∧
      sin A=J.s p ∧ cos A=J.c p ∧ speed k A=J.d p ∧ secondIntegral k A=J.eps p := by
  intro J p hp
  have ampl : amplitude k hk.1 hk.2 p=A := amplitude_integral k hk.1 hk.2 A
  have s : sin A=J.s p := by change sin A=sin (amplitude k _ _ p); rw [ampl]
  have c : cos A=J.c p := by change cos A=cos (amplitude k _ _ p); rw [ampl]
  have d : speed k A=J.d p := by change _=speed k (amplitude k _ _ p); rw [ampl]
  have e : secondIntegral k A=J.eps p := by change _=secondIntegral k (amplitude k _ _ p); rw [ampl]
  have q := J.toJacobiInit.q_pos (J.p0_pos.trans hp.1)
  have ep := J.toJacobiInit.eps_pos (J.p0_pos.trans hp.1)
  refine ⟨?_,?_,s,c,d,e⟩
  · unfold edgeFactorA; rw [s,c,d,e]
    change -J.c p-J.d p*J.s p/(p-J.eps p)=(J.c p*(J.eps p-p)-J.d p*J.s p)/(p-J.eps p)
    field_simp [show p-J.eps p≠0 from q.ne']; ring
  · unfold edgeFactorB; rw [s,c,d,e]
    change -J.c p+J.d p*J.s p/J.eps p= -(J.c p*J.eps p-J.d p*J.s p)/J.eps p
    field_simp [ep.ne']; ring

theorem patch_squares_eq {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : firstIntegral k A∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    amplitudeU2 k A=patchU (scaledSource (k,A))^2 ∧
    amplitudeH2 k A=patchH (scaledSource (k,A))^2 := by
  let J := full k hk.1 hk.2
  let p := firstIntegral k A
  let B := J.leftBracket 0
  let z := J.toJacobiData.z p
  let D := J.toJacobiData.Dz p
  obtain ⟨a,b,_,_,d,e⟩ := chart_factors hk hp
  have rad : 0<1-k^2 := by nlinarith [hk.1,hk.2]
  have dz : 0<D := B.Dz_pos' hp
  have r : 1-k^2*B.r p=(1-k^2)/D := B.one_sub_k2_r hp
  have rz : 0≤z := (B.z_pos hp).le
  have denom : coordZ (k^2) (J.toJacobiData.a p) (J.toJacobiData.b p)=D := by
    change 1-k^2+k^2*_ * _=1-k^2+k^2*(_*_); ring
  unfold amplitudeU2 amplitudeH2 squareU; rw [a,b,d,e,denom]
  have eqU : patchU (scaledSource (k,A))=(patchUV J p).1 := dif_pos hk
  have eqH : patchH (scaledSource (k,A))=J.patchSlope p := dif_pos hk
  rw [eqU,eqH]
  constructor
  · change (J.toJacobiData.q p/J.d p)^2*((1-k^2)/D)=(J.toJacobiData.q p*sqrt (1-k^2*B.r p)/J.d p)^2
    simp only [r,div_pow,mul_pow,Real.sq_sqrt (div_nonneg rad.le dz.le)]; ring
  · change k^2/(1-k^2)*(J.toJacobiData.a p)^3*J.toJacobiData.b p=
      (k/sqrt (1-k^2)*J.toJacobiData.a p*sqrt z)^2
    rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt rad.le,Real.sq_sqrt rz]
    dsimp [z,JacobiData.z]; ring

/-- On the actual open patch the determinant in amplitude coordinates
is nonzero, computed using only the two squared target observables. -/
theorem amplitude_projection_positive {k A : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hp : firstIntegral k A∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1) :
    0 < deriv (fun z => amplitudeU2 z A) k * deriv (amplitudeH2 k) A -
      deriv (amplitudeU2 k) A * deriv (fun z => amplitudeH2 z A) k := by
  let J := full k hk.1 hk.2
  let p := firstIntegral k A
  let m := k^2
  let c := cos A
  let s := sin A
  let d := speed k A
  let q := firstIntegral k A-secondIntegral k A
  let a := edgeFactorA k A
  let b := edgeFactorB k A
  let Z := coordZ m a b
  let B := J.leftBracket 0
  obtain ⟨eqa,eqb,sin_eq,cos_eq,speed_eq,eps_eq⟩ := chart_factors hk hp
  have kp := (J.pL_mem 0).1; norm_num at kp; change J.K<J.p0 at kp
  have kl := kp.trans hp.1
  have ku : p<2*J.K := hp.2.trans_le J.p1_le
  have hs : 0<s := by
    change 0<sin A; rw [sin_eq]
    simpa using J.signed_s_pos 0 (p := p) (by constructor <;> norm_num <;> linarith)
  have he : 0<secondIntegral k A := eps_eq ▸ J.toJacobiInit.eps_pos (J.p0_pos.trans hp.1)
  have hq : 0<q := by dsimp [q]; rw [eps_eq]; exact J.toJacobiInit.q_pos (J.p0_pos.trans hp.1)
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have ha : 0<a := by change 0<edgeFactorA k A; rw [eqa]; simpa [B,JacobiFull.leftBracket] using B.σa_pos hp
  have hb : 0<b := by change 0<edgeFactorB k A; rw [eqb]; simpa [B,JacobiFull.leftBracket] using B.σb_pos hp
  have hZ : 0<Z := by change 0<coordZ (k^2) (edgeFactorA k A) (edgeFactorB k A); rw [eqa,eqb]; unfold coordZ; rw [mul_assoc (k^2)]; exact B.Dz_pos' hp
  have ac : a+c= -(d*s/q) := by dsimp [a,edgeFactorA,c,d,s,q]; ring
  have bc : b+c=d*s/secondIntegral k A := by dsimp [b,edgeFactorB,c,d,s]; ring
  have ag : a< -c := by linarith [div_pos (mul_pos hd hs) hq]
  have bg : -c<b := by linarith [div_pos (mul_pos hd hs) he]
  have gm : 0 < m := sq_pos_of_pos hk.1
  have jm : 0<1-m := by dsimp [m]; nlinarith [hk.1,hk.2]
  have hQ : 0<Q a b c s m := by
    dsimp only [a,b,c,s,m]; rw [eqa,eqb,sin_eq,cos_eq]
    exact (open_and_edge_Q_positive hk).1 _ hp
  let Kc := modulusColumn m a b c (s^2) (d^2)
  let Ac := amplitudeColumn m a b c (s^2) (d^2)
  have det : Kc.1*Ac.2-Ac.1*Kc.2 < 0 := by
    have unit : s^2=1-c^2 := by dsimp [s,c]; linarith [sin_sq_add_cos_sq A]
    have speed : d^2=1-m+m*c^2 := by
      have eq := speed_sq k A hk.1 hk.2; change d^2=1-m*s^2 at eq; rw [eq,unit]; ring
    rw [show Kc.1*Ac.2-Ac.1*Kc.2=_ from projection_factorization m a b c s d unit speed]
    have := projection_factor_pos (sub_pos.mp jm) ha ag bg hs
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) gm) (sq_pos_of_pos hd)) this) hQ
  let zK := k*(1-m)*(d^2*(a+c)*(b+c))
  let zA := d^2*s
  have cn : a+c≠0 := by linarith
  have bn : b+c≠0 := by linarith
  have nk : zK≠0 := by dsimp only [zK]; exact mul_ne_zero (mul_ne_zero hk.1.ne' jm.ne') (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd.ne') cn) bn)
  have nA : zA≠0 := (mul_pos (sq_pos_of_pos hd) hs).ne'
  obtain ⟨uK,hK⟩ := projection_modulus_rates hk hs.ne' he.ne' hq.ne' ha.ne' hb.ne' hZ.ne'
  obtain ⟨uA,hA⟩ := projection_amplitude_rates hk hs.ne' he.ne' hq.ne' ha.ne' hb.ne' hZ.ne'
  let X := amplitudeU2 k A
  let Y := amplitudeH2 k A
  have ux : 0<X := by change 0<(q/d)^2*((1-m)/Z); positivity
  have vy : 0<Y := by change 0 < m/(1-m)*a^3*b; positivity
  have v1 : deriv (fun z => amplitudeU2 z A) k=X*(Kc.1/Z)/zK := (uK : HasDerivAt _ _ _).deriv
  have v2 : deriv (fun z => amplitudeH2 z A) k=Y*(Kc.2/(a*b))/zK := (hK : HasDerivAt _ _ _).deriv
  have v3 : deriv (amplitudeU2 k) A=X*(Ac.1/Z)/zA := (uA : HasDerivAt _ _ _).deriv
  have v4 : deriv (amplitudeH2 k) A=Y*(Ac.2/(a*b))/zA := (hA : HasDerivAt _ _ _).deriv
  rw [v1,v2,v3,v4]
  have nkneg : zK < 0 := by
    have la : a+c<0 := by linarith
    have lb : 0<b+c := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos hk.1 jm) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hd) la) lb)
  have den : Z*(a*b)*zK*zA < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hZ (mul_pos ha hb)) nkneg) (mul_pos (sq_pos_of_pos hd) hs)
  calc 0 < X*Y*(Kc.1*Ac.2-Ac.1*Kc.2)/(Z*(a*b)*zK*zA) :=
         div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos ux vy) det) den
       _ = _ := by field_simp [nk,nA,hZ.ne',ha.ne',hb.ne']

private theorem scaledSource_diff (w : Z) (hk : w.1∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ scaledSource w :=
  differentiableAt_fst.prodMk (hasStrictFDerivAt_firstIntegral w.1 w.2 hk.1 hk.2).differentiableAt

private theorem det_basis (U H : Z →L[ℝ] ℝ) (v w : Z) :
    U v*H w-U w*H v =
      (U (1,0)*H (0,1)-U (0,1)*H (1,0))*(v.1*w.2-w.1*v.2) := by
  have split (L : Z →L[ℝ] ℝ) (x : Z) : L x=x.1*L (1,0)+x.2*L (0,1) := by
    conv_lhs => rw [show x=x.1 • ((1,0):Z)+x.2 • ((0,1):Z) by ext <;> simp,map_add,map_smul,map_smul]
    rfl
  rw [split U v,split H w,split U w,split H v]; ring

/-- The nonzero amplitude determinant transfers to the physical projection
by the chain rule. -/
theorem patch_projection_positive (v : patchSource) : 0<projectionDet v.val := by
  let k := v.val.1
  let p := v.val.2
  have hk := v.property.choose
  let A := amplitude k hk.1 hk.2 p
  let w : Z := (k,A)
  have sw : scaledSource w=v.val := Prod.ext rfl (integral_amplitude k hk.1 hk.2 p)
  have hp : firstIntegral k A∈Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1 := by
    rw [show firstIntegral k A=p from integral_amplitude k hk.1 hk.2 p]; exact v.property.choose_spec
  have positive := amplitude_projection_positive hk hp
  have S := scaledSource_diff w hk
  let U := fderiv ℝ patchU v.val
  let H := fderiv ℝ patchH v.val
  obtain ⟨ds,du⟩ := patch_joint_regular v
  have hs : HasFDerivAt patchH H (scaledSource w) := sw.symm ▸ ds.hasFDerivAt
  have us : HasFDerivAt patchU U (scaledSource w) := sw.symm ▸ du.hasFDerivAt
  have near := S.continuousAt.tendsto.eventually (sw.symm ▸ patchSource_isOpen.mem_nhds v.property)
  have eqU : Function.uncurry amplitudeU2 =ᶠ[𝓝 w] (fun y => patchU (scaledSource y)^2) :=
    near.mono fun y hy => (patch_squares_eq hy.choose hy.choose_spec).1
  have eqH : Function.uncurry amplitudeH2 =ᶠ[𝓝 w] (fun y => patchH (scaledSource y)^2) :=
    near.mono fun y hy => (patch_squares_eq hy.choose hy.choose_spec).2
  let T := fderiv ℝ scaledSource w
  have slice (f : ℝ → ℝ → ℝ) {L : Z →L[ℝ] ℝ} (D : HasFDerivAt (Function.uncurry f) L w) :
      deriv (fun z => f z A) k=L (1,0) ∧ deriv (f k) A=L (0,1) := by
    change HasFDerivAt (Function.uncurry f) L (k,A) at D
    have d1 := D.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k A))
    have d2 := D.comp_hasDerivAt A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
    exact ⟨d1.deriv,d2.deriv⟩
  have UC := (us.comp w S.hasFDerivAt)
  have HC := (hs.comp w S.hasFDerivAt)
  have u2 := (UC.mul UC).congr_of_eventuallyEq (eqU.mono fun y h => h.trans (pow_two _))
  have h2 := (HC.mul HC).congr_of_eventuallyEq (eqH.mono fun y h => h.trans (pow_two _))
  obtain ⟨uk,ua⟩ := slice amplitudeU2 u2
  obtain ⟨hk',ha⟩ := slice amplitudeH2 h2
  rw [uk,ua,hk',ha] at positive
  have V := du.hasFDerivAt.mul ds.hasFDerivAt
  have vder : fderiv ℝ patchV v.val=_ := V.fderiv
  have proj : projectionDet v.val=patchU v.val*(U (1,0)*H (0,1)-U (0,1)*H (1,0)) := by
    unfold projectionDet; rw [vder]
    simp only [add_apply,smul_apply,smul_eq_mul,U,H]; ring
  have hkpos : 0<patchH v.val := by
    let J := full k hk.1 hk.2
    have H0 : J.patchSlope J.p0=0 := by
      unfold JacobiFull.patchSlope JacobiData.a
      change _*(J.toJacobiData.f1 (J.pL 0)/_)*_=0
      simp [J.f1_pL]
    have mem : p∈Ioo J.p0 J.p1 := v.property.choose_spec
    have lt := J.patch_slope_range.1 (left_mem_Icc.mpr J.p0_lt_p1.le) (Ioo_subset_Icc_self mem) mem.1
    rw [H0] at lt; exact (show patchH v.val=J.patchSlope p from dif_pos hk) ▸ lt
  have s1 := S.hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_id' k).prodMk (hasDerivAt_const k A))
  have s2 := S.hasFDerivAt.comp_hasDerivAt A ((hasDerivAt_const A k).prodMk (hasDerivAt_id' A))
  have fst := hasFDerivAt_fst (𝕜 := ℝ) (p := scaledSource w)
  have snd := hasFDerivAt_snd (𝕜 := ℝ) (p := scaledSource w)
  have f1 := fst.comp_hasDerivAt k s1
  have f2 := fst.comp_hasDerivAt A s2
  have g2 := snd.comp_hasDerivAt A s2
  have kfst : (T (1,0)).1=1 := f1.deriv.symm.trans (hasDerivAt_id' k).deriv
  have afst : (T (0,1)).1=0 := f2.deriv.symm.trans (hasDerivAt_const A k).deriv
  have asnd : (T (0,1)).2=weight k A := g2.deriv.symm.trans (hasDerivAt_firstIntegral k hk.1 hk.2 A).deriv
  have dt := det_basis U H (T (1,0)) (T (0,1))
  rw [kfst,afst,asnd,one_mul,zero_mul,sub_zero] at dt
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,sw] at positive
  have idn : 0<4*patchH v.val*weight k A*projectionDet v.val := by
    rw [proj]
    convert positive using 1
    linear_combination -4*patchU v.val*patchH v.val*dt
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (by norm_num) hkpos) (weight_pos k hk.1 hk.2 A))).1 idn

theorem patch_projection_nonsingular (v : patchSource) : projectionDet v.val≠0 :=
  (patch_projection_positive v).ne'

theorem fundamental_patch_injective : Function.Injective patchProjection :=
  patch_injective_of_det_ne patch_projection_nonsingular

end JacobiConcrete
