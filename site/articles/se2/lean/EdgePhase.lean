import SE2Conjugate.MaxwellRay

noncomputable section
namespace JacobiCore
open Real Addition

private theorem edge_translate (J : JacobiCore) {τ : ℝ} (hz : J.s τ=0) (p : ℝ) :
    J.s (τ+p)=J.c τ*J.s p ∧ J.c (τ+p)=J.c τ*J.c p ∧ J.d (τ+p)=J.d p := by
  have one : J.d τ=1 := by
    have h := J.sd τ
    rw [hz] at h
    nlinarith [J.d_pos τ]
  obtain ⟨s,c,d⟩ := addition J τ p
  simpa [addS,addC,addD,numS,numC,numD,delta,hz,one,mul_comm] using And.intro s (And.intro c d)

/-- Physical derivatives in initial phase at fixed modulus and time on sn(τ)=0.
The two spatial components share the Maxwell factor; the heading is stationary. -/
theorem edge_phase_derivatives (J : JacobiCore) {τ : ℝ} (hz : J.s τ=0) (p σ : ℝ) :
    let F := J.toJacobiFull
    let ψ := τ-p
    let t := 2*J.k*p
    let f := F.toJacobiData.f1 p
    HasDerivAt (fun u => F.endpointX σ u t) (-2*σ*J.k*J.c τ*J.d p*f) ψ ∧
    HasDerivAt (fun u => F.endpointY σ u t) (2*σ*J.k^2*J.s p*f) ψ ∧
    HasDerivAt (fun u => F.endpointTheta u t) 0 ψ := by
  intro F ψ t f
  have clock : t/J.k=2*p := by dsimp [t]; field_simp [J.k_pos.ne']
  have shift : ψ+t/J.k=τ+p := by rw [clock]; dsimp [ψ]; ring
  obtain ⟨sp,cp,dp⟩ := edge_translate J hz p
  obtain ⟨sm,cm,dm⟩ := edge_translate J hz (-p)
  rw [←sub_eq_add_neg,J.s_neg] at sm
  rw [←sub_eq_add_neg,(even_cd J p).1] at cm
  rw [←sub_eq_add_neg,(even_cd J p).2] at dm
  have factor : f=J.c p*(J.eps p-p)-J.d p*J.s p := rfl
  have C : J.c τ^2=1 := by simpa [hz] using J.sc τ
  have eps := epsilon_midpoint J τ p
  simp [hz] at eps
  have W : F.endpointW ψ t=2*(p-J.eps p) := by
    change t/J.k+J.eps ψ-J.eps (ψ+t/J.k)=_
    rw [shift,clock]; dsimp [ψ]; linarith
  have D := (J.hc ψ).sub ((J.hc (ψ+t/J.k)).comp_add_const ψ (t/J.k))
  have E := ((J.heps ψ).const_add (t/J.k)).sub ((J.heps (ψ+t/J.k)).comp_add_const ψ (t/J.k))
  have X := (((J.hd ψ).mul D).add ((J.hs ψ).mul E)).const_mul (σ*J.k)
  have Y := ((((J.hs ψ).const_mul (J.k^2)).mul D).sub ((J.hd ψ).mul E)).const_mul σ
  have T := (F.hasDerivAt_rotationAngle ψ).sub ((F.hasDerivAt_rotationAngle (ψ+t/J.k)).comp_add_const ψ (t/J.k))
  constructor
  · apply X.congr_deriv
    change σ*J.k*((-(J.k^2*J.s ψ*J.c ψ))*(J.c ψ-J.c (ψ+t/J.k))+J.d ψ*(-(J.s ψ*J.d ψ)-(-(J.s (ψ+t/J.k)*J.d (ψ+t/J.k))))+
      (J.c ψ*J.d ψ*F.endpointW ψ t+J.s ψ*(J.d ψ^2-J.d (ψ+t/J.k)^2)))=_
    rw [shift,W,factor]; dsimp only [ψ]; rw [sm,cm,dm,sp,cp,dp]; ring
  constructor
  · apply Y.congr_deriv
    change σ*(J.k^2*(J.c ψ*J.d ψ)*(J.c ψ-J.c (ψ+t/J.k))+J.k^2*J.s ψ*(-(J.s ψ*J.d ψ)-(-(J.s (ψ+t/J.k)*J.d (ψ+t/J.k))))-
      ((-(J.k^2*J.s ψ*J.c ψ))*F.endpointW ψ t+J.d ψ*(J.d ψ^2-J.d (ψ+t/J.k)^2)))=_
    rw [shift,W,factor]; dsimp only [ψ]; rw [sm,cm,dm,sp,cp,dp]
    linear_combination -2*σ*J.k^2*J.s p*(J.s p*J.d p+J.c p*(p-J.eps p))*C
  · apply T.congr_deriv
    change J.k*J.c ψ-J.k*J.c (ψ+t/J.k)=0
    rw [shift,cm,cp]; ring

theorem maxwell_edge_stationary_phase (J : JacobiCore) {τ p : ℝ} (hz : J.s τ=0)
    (root : J.toJacobiFull.toJacobiData.f1 p=0) (σ : ℝ) :
    let F := J.toJacobiFull
    let t := 2*J.k*p
    HasDerivAt (fun u => F.endpointX σ u t) 0 (τ-p) ∧
    HasDerivAt (fun u => F.endpointY σ u t) 0 (τ-p) ∧
    HasDerivAt (fun u => F.endpointTheta u t) 0 (τ-p) := by
  simpa [root] using J.edge_phase_derivatives hz p σ

/-- The spatial return after one period retains its initial rotation angle;
the heading has returned for every initial phase. -/
theorem period_edge_endpoint (J : JacobiCore) (σ ψ : ℝ) :
    let F := J.toJacobiFull
    let t := 4*(J.k*J.K)
    let L := 4*(J.K-J.E)
    F.endpointX σ ψ t=σ*J.k*J.s ψ*L ∧
    F.endpointY σ ψ t= -σ*J.d ψ*L ∧ F.endpointTheta ψ t=0 := by
  intro F t L
  have clock : t/J.k=4*J.K := by dsimp [t]; field_simp [J.k_pos.ne']
  have term : F.terminalPhase ψ t=ψ+4*J.K := congrArg (ψ+·) clock
  have sc := J.s_shift_n 2 ψ
  have cc := J.c_shift_n 2 ψ
  have ep := J.epsilon_periods 2 ψ
  norm_num at sc cc ep
  have W : F.endpointW ψ t=L := by
    change t/J.k+J.eps ψ-J.eps (F.terminalPhase ψ t)=_
    rw [clock,term,ep]; dsimp [L]; ring
  change σ*J.k*(J.d ψ*(J.c ψ-J.c (F.terminalPhase ψ t))+J.s ψ*F.endpointW ψ t)=_ ∧
    σ*(J.k^2*J.s ψ*(J.c ψ-J.c (F.terminalPhase ψ t))-J.d ψ*F.endpointW ψ t)=_ ∧
    arcsin (J.k*J.s ψ)-arcsin (J.k*J.s (F.terminalPhase ψ t))=0
  simp [W,term,cc,sc,mul_assoc]

/-- At the half-period edge, the phase column vanishes. -/
theorem period_edge_stationary_phase (J : JacobiCore) (σ : ℝ) :
    let F := J.toJacobiFull
    let t := 4*(J.k*J.K)
    HasDerivAt (fun u => F.endpointX σ u t) 0 (-J.K) ∧
    HasDerivAt (fun u => F.endpointY σ u t) 0 (-J.K) ∧
    HasDerivAt (fun u => F.endpointTheta u t) 0 (-J.K) := by
  intro F t
  let L := 4*(J.K-J.E)
  have zero := ((even_cd J J.K).1).trans J.cK
  have X : (fun u => F.endpointX σ u t)=fun u => σ*J.k*J.s u*L :=
    funext fun u => (period_edge_endpoint J σ u).1
  have Y : (fun u => F.endpointY σ u t)=fun u => -σ*J.d u*L :=
    funext fun u => (period_edge_endpoint J σ u).2.1
  have T : (fun u => F.endpointTheta u t)=fun _ => 0 :=
    funext fun u => (period_edge_endpoint J σ u).2.2
  rw [X,Y,T]
  exact ⟨by simpa only [zero,zero_mul,mul_zero] using (((J.hs (-J.K)).const_mul (σ*J.k)).mul_const L),
    by simpa only [zero,mul_zero,neg_zero,zero_mul] using (((J.hd (-J.K)).const_mul (-σ)).mul_const L),
    hasDerivAt_const _ _⟩

end JacobiCore
