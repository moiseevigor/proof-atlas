import SE2Conjugate.MaxwellRange
import SE2Conjugate.CovectorChart

noncomputable section
namespace JacobiCore
open Real Set Addition

/-- The transverse source component vanishes exactly when one of the two
Jacobi sine factors vanishes. -/
theorem midpoint_transverse (J : JacobiCore) (τ p : ℝ) :
    J.transverse (τ-p) (2*J.k*p)=2*J.k*J.s τ*J.s p*J.d τ*J.d p/delta J τ p := by
  let F := J.toJacobiFull
  have term : F.terminalPhase (τ-p) (2*J.k*p)=τ+p := by
    change τ-p+2*J.k*p/J.k=_; field_simp [J.k_pos.ne']; ring
  change J.k*(J.c (τ-p)-J.c (F.terminalPhase (τ-p) (2*J.k*p)))=_
  rw [term,sub_eq_add_neg τ p,(addition J τ (-p)).2.1,(addition J τ p).2.1]
  simp only [addC,numC,delta,J.s_neg,(even_cd J p).1,(even_cd J p).2,neg_sq]
  ring

theorem ray_components (J : JacobiCore) (σ τ p α : ℝ) (hα : α∈Ioo 0 (π/2))
    (hθ : J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α) :
    let F := J.toJacobiFull
    let X := F.endpointX σ (τ-p) (2*J.k*p)
    let Y := F.endpointY σ (τ-p) (2*J.k*p)
    X*sin α-Y*cos α=2*cos α*(σ*(F.toJacobiData.q p*J.d τ/J.d p)) ∧
    X*cos α+Y*sin α= -2*cos α*(σ*(J.k*F.toJacobiData.f1 p*J.s τ/J.d p)) := by
  intro F X Y
  have H := J.half_angle_atlas σ τ p
  have U := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.1) H
  have V := congrArg (fun z : (ℝ×ℝ)×ℝ => z.1.2) H
  change -(Y-X*tan (F.endpointTheta (τ-p) (2*J.k*p)/2))/2=_ at U
  change -(X+Y*tan (F.endpointTheta (τ-p) (2*J.k*p)/2))/2=_ at V
  change F.endpointTheta (τ-p) (2*J.k*p)=2*α at hθ
  rw [hθ,show 2*α/2=α by ring,tan_eq_sin_div_cos] at U V
  have hc := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hα.1,pi_pos],hα.2⟩)
  field_simp [hc.ne'] at U V
  constructor
  · linear_combination U
  · linear_combination -V

/-- Nonzero transverse sources reaching the ray must be positive-sign
Maxwell sources. Conversely the heading and norm determine the exact ray
coordinates on that branch. -/
theorem ray_target_iff (J : JacobiCore) (σ τ p α R : ℝ) (hs : σ^2=1)
    (hp : 0<p) (hα : α∈Ioo 0 (π/2)) (hr : 0<R)
    (heading : J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α)
    (transverse : J.transverse (τ-p) (2*J.k*p)≠0) :
    let F := J.toJacobiFull
    let X := F.endpointX σ (τ-p) (2*J.k*p)
    let Y := F.endpointY σ (τ-p) (2*J.k*p)
    (X=R*sin α ∧ Y= -(R*cos α)) ↔
      σ=1 ∧ F.toJacobiData.f1 p=0 ∧ J.radius σ (τ-p) (2*J.k*p)=R := by
  intro F X Y
  obtain ⟨u,v⟩ := J.ray_components σ τ p α hα heading
  change X*sin α-Y*cos α=_ at u
  change X*cos α+Y*sin α=_ at v
  have hc := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hα.1,pi_pos],hα.2⟩)
  have dn := J.d_pos p
  have positive : 0<2*cos α*(F.toJacobiData.q p*J.d τ/J.d p) := by
    have := F.q_pos hp; have := J.d_pos τ; positivity
  have sn : J.s τ≠0 := by
    intro eq; apply transverse
    rw [J.midpoint_transverse,eq]; ring
  have unit := sin_sq_add_cos_sq α
  have lensq : (J.radius σ (τ-p) (2*J.k*p))^2=X^2+Y^2 := sq_sqrt (by positivity)
  constructor
  · rintro ⟨x,y⟩
    rw [x,y] at u v lensq
    have us : R=σ*(2*cos α*(F.toJacobiData.q p*J.d τ/J.d p)) := by
      linear_combination u-R*unit
    have sign : σ=1 := by
      rcases (sq_eq_one_iff).mp hs with plus | minus
      · exact plus
      · rw [minus] at us; linarith
    have prod : -2*cos α*(σ*(J.k*F.toJacobiData.f1 p*J.s τ/J.d p))=0 := by rw [← v]; ring
    simp [sign,hc.ne',J.k_pos.ne',sn,dn.ne'] at prod
    refine ⟨sign,prod,(sq_eq_sq₀ (sqrt_nonneg _) hr.le).mp ?_⟩
    change (J.radius σ (τ-p) (2*J.k*p))^2=R^2
    linear_combination lensq+R^2*unit
  · rintro ⟨sign,root,rad⟩
    rw [root] at v; simp only [mul_zero,zero_mul,zero_div] at v
    rw [sign,one_mul] at u
    rw [rad] at lensq
    let P := X*sin α-Y*cos α
    have Ppos : 0<P := by change 0<X*sin α-Y*cos α; rw [u]; exact positive
    have peq : P=R := by
      apply (sq_eq_sq₀ Ppos.le hr.le).mp
      dsimp [P]
      linear_combination (X^2+Y^2)*unit - (X*cos α+Y*sin α)*v - lensq
    change X*sin α-Y*cos α=R at peq
    constructor
    · linear_combination sin α*peq + cos α*v - X*unit
    · linear_combination -cos α*peq + sin α*v - Y*unit

theorem maxwell_J2_positive (J : JacobiCore) {τ p : ℝ} (hp : 0<p)
    (root : J.toJacobiFull.toJacobiData.f1 p=0) (hn : J.s τ≠0) :
    let F := J.toJacobiFull
    F.J2 τ p=(1-J.k^2)*F.toJacobiData.q p*J.eps p*J.s τ^2 ∧ 0<F.J2 τ p := by
  intro F
  let B := F.toJacobiData
  have beta : B.β p=0 := by change B.f1 p*B.β1 p=0; rw [root,zero_mul]
  have ell := B.collapse_beta p
  rw [beta] at ell
  have X : B.X p=B.ell p := by linarith
  have eq : F.J2 τ p=(1-J.k^2)*B.q p*J.eps p*J.s τ^2 := by
    change B.α p*J.s τ^2+B.β p*J.c τ^2=_
    rw [beta,B.collapse_alpha,X]
    change (1-J.k^2)*(J.eps p*B.q p)*J.s τ^2+0*J.c τ^2=_; ring
  refine ⟨eq,eq ▸ ?_⟩
  have delta : 0<1-J.k^2 := by nlinarith [J.k_pos,J.k_lt_one]
  exact mul_pos (mul_pos (mul_pos delta (F.q_pos hp)) (F.eps_pos hp)) (sq_pos_of_ne_zero hn)

theorem transverse_iff_weight (J : JacobiCore) (τ p α : ℝ) (hα : α∈Ioo 0 (π/2))
    (heading : J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)=2*α) :
    J.transverse (τ-p) (2*J.k*p)≠0 ↔ sin α^2<J.k^2*J.s p^2 := by
  let w := J.k^2*J.s p^2
  have hc := cos_pos_of_mem_Ioo (show α∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hα.1,pi_pos],hα.2⟩)
  have dn := J.d_pos p
  have ang := congrArg Prod.snd (J.half_angle_atlas 1 τ p)
  change tan (J.toJacobiFull.endpointTheta (τ-p) (2*J.k*p)/2)=_ at ang
  rw [heading,show 2*α/2=α by ring,tan_eq_sin_div_cos] at ang
  change sin α/cos α= -J.k*J.s p*J.c τ/J.d p at ang
  field_simp [hc.ne',dn.ne'] at ang
  have square := congrArg (fun x : ℝ => x^2) ang
  have bal : w-sin α^2=w*cos α^2*J.s τ^2 := by
    dsimp [w]
    linear_combination -square + sin α^2*(J.sd p) - (J.k^2*J.s p^2*cos α^2)*(J.sc τ) - (J.k^2*J.s p^2)*(sin_sq_add_cos_sq α)
  rw [J.midpoint_transverse]
  have iff : 2*J.k*J.s τ*J.s p*J.d τ*J.d p/delta J τ p≠0 ↔ J.s τ≠0 ∧ J.s p≠0 := by
    simp [J.k_pos.ne',(J.d_pos τ).ne',dn.ne',(delta_pos J τ p).ne']
  rw [iff]
  change _ ↔ sin α^2<w
  constructor
  · rintro ⟨a,b⟩
    have wp : 0<w := mul_pos (sq_pos_of_pos J.k_pos) (sq_pos_of_ne_zero b)
    exact sub_pos.mp (bal ▸ mul_pos (mul_pos wp (sq_pos_of_pos hc)) (sq_pos_of_ne_zero a))
  · intro lt
    constructor
    · intro eq; rw [eq] at bal; nlinarith
    · intro eq; have zero : w=0 := by dsimp [w]; rw [eq]; ring
      rw [zero] at lt; exact (sq_nonneg _).not_gt lt

end JacobiCore

namespace JacobiConcrete.AmplitudeChart
open Real Set

/-- Lemma on regular nonzero-transverse sources, in the normalized source chart. -/
theorem ray_source_regular (σ : ℝ) (hs : σ^2=1) (y : V3)
    (hk : y 2∈Ioo (0:ℝ) 1) (ht : 0<y 0) (α R : ℝ) (ha : α∈Ioo 0 (π/2)) (hr : 0<R) :
    let k := y 2
    let ψ := y 1/k
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    F.endpointTheta ψ (y 0)=2*α → F.endpointX σ ψ (y 0)=R*sin α →
    F.endpointY σ ψ (y 0)= -(R*cos α) → J.transverse ψ (y 0)≠0 →
    ¬StationaryVariation σ y := by
  intro k ψ J F heading x yy nonzero
  let p := y 0/(2*k)
  let τ := ψ+p
  have hp : 0<p := div_pos ht (mul_pos (by norm_num) hk.1)
  have time : 2*k*p=y 0 := by dsimp [p]; field_simp [show k≠0 from hk.1.ne']
  have init : τ-p=ψ := add_sub_cancel_right ψ p
  have hθ : F.endpointTheta (τ-p) (2*k*p)=2*α := by rwa [init,time]
  have tr : J.transverse (τ-p) (2*k*p)≠0 := by rwa [init,time]
  have eq := J.ray_target_iff σ τ p α R hs hp ha hr hθ tr
  change (_ ∧ _) ↔ _ at eq
  rw [init,show 2*J.k*p=y 0 from time] at eq
  have root := (eq.mp ⟨x,yy⟩).2.1
  have sn : J.s τ≠0 := by intro z; apply tr; change J.transverse (τ-p) (2*J.k*p)=0; rw [J.midpoint_transverse,z]; ring
  exact fun H => (J.maxwell_J2_positive hp root sn).2.ne' ((stationaryVariation_iff_J2 σ hs y hk.1 hk.2).mp H)

end JacobiConcrete.AmplitudeChart
