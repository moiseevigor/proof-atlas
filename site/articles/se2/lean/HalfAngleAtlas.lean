import SE2Conjugate.PatchEmbedding

noncomputable section
namespace JacobiCore
open Real
open Addition

/-- Half-angle rectification of the actual rotating endpoint. -/
def halfAngleTarget (J : JacobiCore) (σ ψ t : ℝ) : (ℝ × ℝ) × ℝ :=
  let F := J.toJacobiFull
  let W := tan (F.endpointTheta ψ t/2)
  let x := F.endpointX σ ψ t
  let y := F.endpointY σ ψ t
  ((-(y-x*W)/2,-(x+y*W)/2),W)

private theorem half_tan (a b : ℝ) (hd : cos a+cos b≠0) :
    tan ((a-b)/2)=(sin a-sin b)/(cos a+cos b) := by
  apply (eq_div_iff hd).2
  rw [tan_eq_sin_div_cos,cos_add_cos,sin_sub_sin]
  rw [cos_add_cos] at hd
  have ne : cos ((a-b)/2)≠0 := by intro h; rw [h,mul_zero] at hd; exact hd rfl
  field_simp [ne]

/-- The endpoint identity holds before imposing the conjugate-time condition. -/
theorem half_angle_atlas (J : JacobiCore) (σ τ p : ℝ) :
    let F := J.toJacobiFull
    halfAngleTarget J σ (τ-p) (2*J.k*p) =
      ((σ*(F.toJacobiData.q p*J.d τ/J.d p), σ*(J.k*F.toJacobiData.f1 p*J.s τ/J.d p)),
        -J.k*J.s p*J.c τ/J.d p) := by
  intro F
  let k := J.k
  let s := J.s p
  let c := J.c p
  let d := J.d p
  let S := J.s τ
  let C := J.c τ
  let D := J.d τ
  let T := 1-k^2*S^2*s^2
  let q := F.toJacobiData.q p
  let ψ := τ-p
  let u := τ+p
  let t := 2*k*p
  let W := -k*s*C/d
  have tn : T≠0 := (delta_pos J τ p).ne'
  have dn : d≠0 := (J.d_pos _).ne'
  have hn : D≠0 := (J.d_pos _).ne'
  have term : F.terminalPhase ψ t=u := by change τ-p+2*k*p/k=_; dsimp [u]; field_simp [show k≠0 from J.k_pos.ne']; ring
  obtain ⟨s1,c1,d1⟩ := addition J τ p
  obtain ⟨s0,c0,d0⟩ := addition J τ (-p)
  simp only [← sub_eq_add_neg,addS,addC,addD,numS,numC,numD,delta,
    J.s_neg,(even_cd J p).1,(even_cd J p).2,neg_sq] at s0 c0 d0 s1 c1 d1
  change J.s ψ=(S*c*d+ -s*C*D)/T at s0
  change J.d ψ=(D*d-k^2*S*C*(-s)*c)/T at d0
  change J.s u=(S*c*d+s*C*D)/T at s1
  change J.d u=(D*d-k^2*S*C*s*c)/T at d1
  have DC : J.c ψ-J.c u=2*S*s*D*d/T := by
    change J.c (τ-p)-J.c (τ+p)=_
    rw [c0,c1]; dsimp [T,k,s,d,S,D,C,c]; ring
  have dw : F.endpointW ψ t=2*q+2*k^2*S^2*s*c*d/T := by
    have e := epsilon_midpoint J τ p
    change J.eps u-J.eps ψ=2*J.eps p-2*k^2*S^2*s*c*d/T at e
    unfold JacobiFull.endpointW; rw [term]
    change 2*k*p/k+J.eps ψ-J.eps u=2*(p-J.eps p)+_
    rw [show 2*k*p/k=2*p by field_simp [show k≠0 from J.k_pos.ne']]; linarith
  have theta : tan (F.endpointTheta ψ t/2)=W := by
    unfold JacobiFull.endpointTheta; rw [term,half_tan, F.sin_rotationAngle,F.sin_rotationAngle,F.cos_rotationAngle,F.cos_rotationAngle]
    · change (k*J.s ψ-k*J.s u)/(J.d ψ+J.d u)=W
      apply (div_eq_iff (add_pos (J.d_pos ψ) (J.d_pos u)).ne').2
      rw [s0,s1,d0,d1]; dsimp [W]; field_simp [tn,dn]; ring
    · rw [F.cos_rotationAngle,F.cos_rotationAngle]; exact (add_pos (J.d_pos ψ) (J.d_pos u)).ne'
  have unit := J.sc τ
  change C^2+S^2=1 at unit
  have es := J.sd p
  change d^2=1-k^2*s^2 at es
  have base : d^2+k^2*s^2*C^2=T := by dsimp [T]; linear_combination es + k^2*s^2*unit
  have left : J.d ψ+k*J.s ψ*W=D/d := by
    rw [s0,d0]; dsimp [W]; field_simp [dn,tn]
    linear_combination D*base
  have right : k*J.s ψ-J.d ψ*W=k*S*c/d := by
    rw [s0,d0]; dsimp [W]; field_simp [dn,tn]
    linear_combination k*S*c*base
  let X := F.endpointX σ ψ t
  let Y := F.endpointY σ ψ t
  have xx : X=σ*(k*J.s ψ*F.endpointW ψ t+k*J.d ψ*(J.c ψ-J.c u)) := by
    dsimp [X,JacobiFull.endpointX]; rw [term]; change σ*k*(J.d ψ*(J.c ψ-J.c u)+J.s ψ*F.endpointW ψ t)=_; ring
  have yy : Y=σ*(-J.d ψ*F.endpointW ψ t+k^2*J.s ψ*(J.c ψ-J.c u)) := by
    dsimp [Y,JacobiFull.endpointY]; rw [term]; change σ*(k^2*J.s ψ*(J.c ψ-J.c u)-J.d ψ*F.endpointW ψ t)=_; ring
  have ueq : -(Y-X*W)=σ*((J.d ψ+k*J.s ψ*W)*F.endpointW ψ t-k*(k*J.s ψ-J.d ψ*W)*(J.c ψ-J.c u)) := by rw [xx,yy]; ring
  have veq : -(X+Y*W)= -σ*((k*J.s ψ-J.d ψ*W)*F.endpointW ψ t+k*(J.d ψ+k*J.s ψ*W)*(J.c ψ-J.c u)) := by rw [xx,yy]; ring
  change ((-(Y-X*tan (F.endpointTheta ψ t/2))/2,-(X+Y*tan (F.endpointTheta ψ t/2))/2),_) = _
  rw [theta,ueq,veq,left,right,dw,DC]
  have DS := J.sd τ
  change D^2=1-k^2*S^2 at DS
  have circ := J.sc p
  change c^2+s^2=1 at circ
  have buf : k^2*S^2*c^2+D^2=T := by dsimp [T]; linear_combination DS + k^2*S^2*circ
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · change _=σ*(q*D/d); field_simp [tn,dn]; ring
  · change _=σ*(k*(c*(J.eps p-p)-d*s)*S/d)
    rw [show J.eps p-p= -q by change J.eps p-p= -(p-J.eps p); ring]
    field_simp [tn,dn]
    linear_combination -σ*k*S*s*d*buf

end JacobiCore

namespace JacobiConcrete
open Set Real

def phaseSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem phaseSign_abs (x : ℝ) : phaseSign x * |x| = x := by
  by_cases h : x<0
  · simp [phaseSign,h,abs_of_neg h]
  · simp [phaseSign,h,abs_of_nonneg (le_of_not_gt h)]

/-- At every on-sheet phase over the open rectangle, the actual half-angle
endpoint is the signed parametric map with the signs of sn and cn. -/
theorem signed_endpoint_eq (z : OpenAtlas) (σ τ : ℝ) :
    let v := atlasSourcePoint z
    let k := v.val.1
    let p := v.val.2
    let J := core k v.property.choose.1 v.property.choose.2
    J.toJacobiFull.J2 τ p=0 →
    J.halfAngleTarget σ (τ-p) (2*k*p) =
      signedAtlas σ (σ*phaseSign (J.s τ)) (phaseSign (J.c τ)) z := by
  intro v k p J hz
  let F := J.toJacobiFull
  let B := F.leftBracket 0
  have hp : p∈Ioo F.p0 F.p1 := v.property.choose_spec
  have eqr := (B.J2_eq_zero_iff (Ioo_subset_Icc_self hp) τ).1 hz
  change J.s τ^2=B.r p at eqr
  have pair : patchProjection v=(F.toJacobiData.q p*J.d τ/J.d p,
      k*F.toJacobiData.f1 p*|J.s τ|/J.d p) := by
    by_cases h : 0≤J.s τ
    · rw [abs_of_nonneg h]; exact patchUV_eq hp hz h
    · have zm : F.J2 (-τ) p=0 := by
        apply (B.J2_eq_zero_iff (Ioo_subset_Icc_self hp) (-τ)).2
        change J.s (-τ)^2=B.r p
        rw [J.s_neg,neg_sq,eqr]
      have sm := J.s_neg τ
      have dm := (JacobiCore.Addition.even_cd J τ).2
      have sn : 0≤J.s (-τ) := by rw [sm]; linarith
      have ep := patchUV_eq hp zm sn
      change patchProjection v=(F.toJacobiData.q p*J.d (-τ)/J.d p,
        k*F.toJacobiData.f1 p*J.s (-τ)/J.d p) at ep
      rwa [sm,dm,← abs_of_neg (lt_of_not_ge h)] at ep
  have root : patchR v.val=B.r p := dif_pos v.property.choose
  have cw : Real.sqrt (1-patchR v.val)=|J.c τ| := by
    rw [root,← eqr,show 1-J.s τ^2=J.c τ^2 by linarith [J.sc τ],Real.sqrt_sq_eq_abs]
  have w : patchW v.val= -k*J.s p*|J.c τ|/J.d p := by
    unfold patchW; rw [dif_pos v.property.choose,cw]; rfl
  change J.halfAngleTarget σ (τ-p) (2*J.k*p) =
    ((σ*(patchProjection v).1,(σ*phaseSign (J.s τ))*(patchProjection v).2),
      phaseSign (J.c τ)*patchW v.val)
  rw [JacobiCore.half_angle_atlas,pair,w]
  dsimp only [Prod.fst,Prod.snd]
  change ((σ*(F.toJacobiData.q p*J.d τ/J.d p),σ*(k*F.toJacobiData.f1 p*J.s τ/J.d p)),
    -k*J.s p*J.c τ/J.d p)=_
  congr 1
  · congr 1
    linear_combination -(σ*k*F.toJacobiData.f1 p/J.d p)*phaseSign_abs (J.s τ)
  · linear_combination (k*J.s p/J.d p)*phaseSign_abs (J.c τ)

end JacobiConcrete
