import SE2Conjugate.PhysicalProjectionSquares
import SE2Conjugate.ProjectionCertificateScale

noncomputable section
namespace JacobiConcrete.ProjectionPhase
open Real Set SE2Fold SE2Caustic.Projection

private theorem isolate_certificate {S D J L delta X Y c g x W P : ℝ}
    (hs : S ≠ 0) (hd : D ≠ 0) (hj : J ≠ 0) (hl : L ≠ 0) (h1 : 1+L ≠ 0)
    (h : S*(delta/J)*L^4*(1+L)^2 = X*Y*(c*g^3*x^2*W*P)/D) :
    delta = (c*X*Y*J/(D*S*L^4*(1+L)^2))*g^3*x^2*W*P := by
  field_simp [hs,hd,hj,hl,h1] at h ⊢
  linear_combination h

/-- All factors in Π are physical chart quantities. The order of the ambient
columns is (A,B,k), and the Riccati variables are those of the first sheet. -/
theorem ambient_projection_certificate {k A B : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hp : firstIntegral k A ∈ Ioo (full k hk.1 hk.2).p0 (full k hk.1 hk.2).p1)
    (hb : B ∈ Ioo (0:ℝ) (π/2)) (hz : constraint k hk A B = 0) :
    let z : Chart := ((A,k),B)
    let m := k^2
    let L := (1-m)/m
    let g := -cos A
    let a := edgeFactorA k A
    let b := edgeFactorB k A
    let x := (g-a)/g
    let t := L*(b-g)/(g-a)
    let d := speed k A
    let Z := coordZ m a b
    let zK := k*(1-m)*(d^2*(a+cos A)*(b+cos A))
    let zA := d^2*sin A
    let j := fderiv ℝ chartJ z
    let prefactor := (-2*m*d^2) * amplitudeU2 k A * amplitudeH2 k A * j ((0,0),1) /
      (Z*(a*b)*zK*zA * (4*chartV z/chartU z) * L^4*(1+L)^2)
    0 < prefactor ∧ ambientDet (fderiv ℝ chartU z) (fderiv ℝ chartV z) j =
      prefactor*g^3*x^2*projectionBracket L x t (g^2)*P L x t (g^2) := by
  intro z m L g a b x t d Z zK zA j pref
  let J := full k hk.1 hk.2
  let p := firstIntegral k A
  let e := secondIntegral k A
  let q := p-e
  have ampl : amplitude k hk.1 hk.2 p=A := amplitude_integral k hk.1 hk.2 A
  have sJ : J.s p=sin A := congrArg sin ampl
  have cJ : J.c p=cos A := congrArg cos ampl
  have eJ : J.eps p=e := congrArg (secondIntegral k) ampl
  have kp := (J.pL_mem 0).1
  norm_num at kp
  change J.K<J.p0 at kp
  have kl := kp.trans hp.1
  have ku : p<2*J.K := hp.2.trans_le J.p1_le
  have hs : 0<sin A := by
    rw [← sJ]
    simpa using J.signed_s_pos 0 (p:=p) (by constructor <;> norm_num <;> linarith)
  have hg : 0<g := by
    change 0 < -cos A
    rw [← cJ]
    exact neg_pos.mpr ((core k hk.1 hk.2).c_neg_first p ⟨kl,show p<3*J.K by linarith only [ku,J.K_pos]⟩)
  have he : 0<e := eJ ▸ J.toJacobiInit.eps_pos (J.p0_pos.trans hp.1)
  have hq : 0<q := by dsimp only [q]; rw [← eJ]; exact J.toJacobiInit.q_pos (J.p0_pos.trans hp.1)
  have hd : 0<d := speed_pos k hk.1 hk.2 A
  have ag : g-a = d*sin A/q := by dsimp [g,a,d,edgeFactorA,q,e,p]; ring
  have bg : b-g = d*sin A/e := by dsimp [g,b,d,edgeFactorB,e]; ring
  have ga : 0<g-a := ag ▸ div_pos (mul_pos hd hs) hq
  have gb : 0<b-g := bg ▸ div_pos (mul_pos hd hs) he
  have bp : 0<b := by linarith
  have hm : 0<m := sq_pos_of_pos hk.1
  have dm : 0<1-m := by dsimp [m]; nlinarith [hk.1,hk.2]
  have lp : 0<L := div_pos dm hm
  obtain ⟨up,⟨xu,yv⟩,vp⟩ := physical_projection_squares hk hp hb hz
  have X : 0<amplitudeU2 k A := xu ▸ sq_pos_of_pos up
  have Y : 0<amplitudeH2 k A := yv ▸ sq_pos_of_pos (div_pos vp up)
  have ap : 0<a := by
    change 0 < m/(1-m)*a^3*b at Y
    have cube := (mul_pos_iff_of_pos_left (div_pos hm dm)).mp ((mul_pos_iff_of_pos_right bp).mp Y)
    by_contra! h
    exact cube.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h |> (by simpa [pow_succ] using ·))
  have zpos : 0<Z := by change 0 < 1-m+m*a*b; positivity
  have nk : zK<0 := by
    change k*(1-m)*(d^2*(a+cos A)*(b+cos A))<0
    rw [show a+cos A=a-g by dsimp [g]; ring,show b+cos A=b-g by dsimp [g]; ring]
    exact mul_neg_of_pos_of_neg (mul_pos hk.1 dm)
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hd) (by linarith : a-g<0)) gb)
  have nA : 0<zA := mul_pos (sq_pos_of_pos hd) hs
  have phase := (physical_restriction A B k hk hp hb hz).1
  have hscale : 0<4*chartV z/chartU z := div_pos (mul_pos (by norm_num) vp) up
  let D := Z*(a*b)*zK*zA
  have dn : D<0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos zpos (mul_pos ap bp)) nk) nA
  have h1 : 0<1+L := by positivity
  have ml : k^2=1/(1+L) := by change m=_; dsimp only [L]; field_simp [hm.ne']; ring
  have ax : a=g*(1-x) := by dsimp only [x]; field_simp [hg.ne']; ring
  have bx : b=g*(1+x*t/L) := by dsimp only [x,t]; field_simp [hg.ne',ga.ne',lp.ne']; ring
  have cert := square_projection_certificate hk lp ml (by dsimp only [g]; ring : cos A = -g)
    ax bx hs.ne' he.ne' hq.ne' ap.ne' bp.ne' zpos.ne'
  rw [ambient_to_squared_det hk hp hb hz] at cert
  change (4*chartV z/chartU z)*(ambientDet (fderiv ℝ chartU z) (fderiv ℝ chartV z) j /
    j ((0,0),1)) * L^4*(1+L)^2 = amplitudeU2 k A * amplitudeH2 k A *
    (-2*m*d^2*g^3*x^2*projectionBracket L x t (g^2)*P L x t (g^2)) / D at cert
  change 0 < (-2*m*d^2)*amplitudeU2 k A*amplitudeH2 k A*j ((0,0),1) /
    (D*(4*chartV z/chartU z)*L^4*(1+L)^2) ∧ _
  constructor
  · apply div_pos_of_neg_of_neg
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hm) (sq_pos_of_pos hd)) X) Y) phase
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos dn hscale)
        (pow_pos lp _)) (sq_pos_of_pos h1)
  · exact isolate_certificate hscale.ne' dn.ne phase.ne' lp.ne' h1.ne' cert
end JacobiConcrete.ProjectionPhase
