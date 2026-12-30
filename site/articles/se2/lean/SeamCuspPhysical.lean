import SE2Conjugate.SeamCuspTransverse
import SE2Conjugate.SeamCuspClock

noncomputable section
namespace JacobiConcrete.Seam
open Real Set Filter

/-- Positive-rotation phase and time for the long chart, including the
integer number of complete periods. -/
def longChartSource (n : ℕ) (α k u : ℝ) : ℝ×ℝ :=
  let p := quarterPhase (sin (α+u)) k
  let q := quarterPhase (sin (α-u)) k
  (p,k*(4*K k-p-q)+(n:ℝ)*(4*(k*K k)))

private theorem quarter_data {k a : ℝ} (hk : k∈Ioo (0:ℝ) 1) (ha : a∈Ioo 0 (π/2))
    (sk : sin a<k) :
    let J := core k hk.1 hk.2
    let p := quarterPhase (sin a) k
    p∈Ioc 0 J.K ∧ J.toJacobiFull.rotationAngle p=a ∧
      k*J.c p=sqrt (k^2-sin a^2) := by
  intro J p
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  obtain ⟨quart,ks,_⟩ := quarter_spec hk sp sk.le
  change k*J.s p=sin a at ks
  have cp : 0≤J.c p := by
    change 0≤cos (amplitude k _ _ (firstIntegral k (arcsin (sin a/k))))
    rw [amplitude_integral]; exact cos_arcsin_nonneg _
  refine ⟨quart,?_,?_⟩
  · change arcsin (k*J.s p)=a
    rw [ks,arcsin_sin (by linarith [ha.1,pi_pos]) ha.2.le]
  · have eq : (k*J.c p)^2=k^2-sin a^2 := by
      rw [←ks,mul_pow,mul_pow]; linear_combination k^2*J.sc p
    rw [←eq,sqrt_sq (mul_nonneg hk.1.le cp)]

/-- Evaluating the physical endpoint on the chart's phase and time gives
its longitudinal and transverse quadratures, heading, and actual period. -/
theorem long_chart_physical_components (n : ℕ) {α k u : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : α+u∈Ioo 0 (π/2)) (hb : α-u∈Ioo 0 (π/2))
    (sa : sin (α+u)<k) (sb : sin (α-u)<k) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    let (p,t) := longChartSource n α k u
    0<t ∧ J.periodCount t=n ∧ F.rotationAngle p=α+u ∧ F.endpointTheta p t=2*α ∧
      F.endpointW p t=longChartA n α (k^2) u ∧ J.transverse p t=longChartB α (k^2) u := by
  intro J F
  let a := α+u
  let b := α-u
  let p := quarterPhase (sin a) k
  let q := quarterPhase (sin b) k
  let t := k*(4*J.K-p-q)+(n:ℝ)*J.physicalPeriod
  change 0<t ∧ J.periodCount t=n ∧ F.rotationAngle p=a ∧ F.endpointTheta p t=2*α ∧
    F.endpointW p t=longChartA n α (k^2) u ∧ J.transverse p t=longChartB α (k^2) u
  obtain ⟨pq,pa,pc⟩ := quarter_data hk ha sa
  obtain ⟨qq,qb,qc⟩ := quarter_data hk hb sb
  change p∈Ioc 0 J.K at pq
  change q∈Ioc 0 J.K at qq
  let T := J.seamTime q n
  have clock := J.inverse_clock p (4*J.K-p-q) 0 n ⟨by linarith [pq.2,qq.2,J.K_pos],by linarith [pq.1,qq.1]⟩
  have diff : t=T+k*(q-p) := by
    change k*(4*J.K-p-q)+_=(k*(4*J.K-2*q)+_)+k*(q-p)
    ring
  have term : F.terminalPhase p t=F.terminalPhase q T := by
    change p+t/k=q+T/k; rw [diff]; field_simp [hk.1.ne']; ring
  obtain ⟨_,_,zero,head,W⟩ := J.seam_endpoint q ⟨qq.1,by linarith [qq.2,J.K_pos]⟩ n
  change k*(J.c q-J.c (F.terminalPhase q T))=0 at zero
  have cc := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hk.1.ne')
  change F.rotationAngle q-F.rotationAngle (F.terminalPhase q T)=2*F.rotationAngle q at head
  change F.rotationAngle q=b at qb
  rw [qb] at head
  have delta : F.endpointW p t=F.endpointW q T+(q-p)+(J.eps p-J.eps q) := by
    unfold JacobiFull.endpointW; rw [term]
    change t/k+J.eps p-J.eps (F.terminalPhase q T)=T/k+J.eps q-J.eps (F.terminalPhase q T)+(q-p)+(J.eps p-J.eps q)
    rw [diff]; field_simp [hk.1.ne']; ring
  have sp := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,pi_pos])
  have sq := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,pi_pos])
  have qp := short_eq_difference hk (show |sin a|<k by rwa [abs_of_pos sp])
  have qq' := short_eq_difference hk (show |sin b|<k by rwa [abs_of_pos sq])
  change shortIntegral (sin a) (k^2)=p-J.eps p at qp
  change shortIntegral (sin b) (k^2)=q-J.eps q at qq'
  have drift : cellDrift (k^2)=J.driftLength := by
    rw [cellDrift,sqrt_sq hk.1.le]
    change _=4*(K k-(full k hk.1 hk.2).E)
    rw [full_E]; rfl
  refine ⟨clock.1,clock.2.1,pa,?_,?_,?_⟩
  · change F.rotationAngle p-F.rotationAngle (F.terminalPhase p t)=2*α
    rw [term,pa]; dsimp [a,b] at *; linarith only [head]
  · change F.endpointW q T=(n+1:ℝ)*J.driftLength-2*(q-J.eps q) at W
    change _=((n:ℝ)+1)*cellDrift (k^2)-shortIntegral (sin a) (k^2)-shortIntegral (sin b) (k^2)
    rw [delta,W,qp,qq',drift]; ring
  · change k*(J.c p-J.c (F.terminalPhase p t))=_
    rw [term,←cc,mul_sub,pc,qc]; rfl

theorem long_chart_physical_endpoint (n : ℕ) {α k u : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : α+u∈Ioo 0 (π/2)) (hb : α-u∈Ioo 0 (π/2))
    (sa : sin (α+u)<k) (sb : sin (α-u)<k) :
    let J := core k hk.1 hk.2
    let F := J.toJacobiFull
    let (p,t) := longChartSource n α k u
    let U := longChartU n α (k^2) u
    let V := longChartV n α (k^2) u
    (F.endpointX 1 p t,F.endpointY 1 p t,F.endpointTheta p t)=
      (U*sin α+V*cos α,-U*cos α+V*sin α,2*α) := by
  intro J F
  let z := longChartSource n α k u
  obtain ⟨_,_,ang,head,W,B⟩ := long_chart_physical_components n hk ha hb sa sb
  obtain ⟨X,Y⟩ := J.endpoint_components 1 z.1 z.2
  change F.rotationAngle z.1=α+u at ang
  change F.endpointW z.1 z.2=_ at W
  change J.transverse z.1 z.2=_ at B
  rw [ang,W,B,sin_add,cos_add] at X Y
  exact Prod.ext (X.trans (by unfold longChartU longChartV; ring))
    (Prod.ext (Y.trans (by unfold longChartU longChartV; ring)) head)

/-- Half the physical heading recovers the central angle. Subtracting it
from the initial rotation recovers the signed chart displacement. -/
theorem long_chart_coordinate_recovery (n : ℕ) {α k u : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (ha : α+u∈Ioo 0 (π/2)) (hb : α-u∈Ioo 0 (π/2))
    (sa : sin (α+u)<k) (sb : sin (α-u)<k) :
    let F := (core k hk.1 hk.2).toJacobiFull
    let (p,t) := longChartSource n α k u
    (F.endpointTheta p t/2,F.rotationAngle p-F.endpointTheta p t/2)=(α,u) := by
  intro F
  obtain ⟨_,_,ang,head,_,_⟩ := long_chart_physical_components n hk ha hb sa sb
  let z := longChartSource n α k u
  change F.endpointTheta z.1 z.2=2*α at head
  change F.rotationAngle z.1=α+u at ang
  dsimp only
  rw [head,ang]
  apply Prod.ext <;> dsimp <;> ring

/-- Zero displacement at the transition gives the physical cusp time. -/
theorem cusp_threshold_source (n : ℕ) {α : ℝ} (ha : α∈Ioo 0 (π/2)) :
    let k := maxwellTransition n α
    longChartSource n α k 0=(quarterPhase (sin α) k,cuspClock n k) := by
  intro k
  rw [cusp_clock_at_long_source n ha]
  unfold longChartSource JacobiCore.seamTime
  simp only [add_zero,sub_zero]
  congr 1
  let p := quarterPhase (sin α) k
  change k*(4*K k-p-p)+(n:ℝ)*(4*(k*K k))=k*(4*K k-2*p)+(n:ℝ)*(4*(k*K k))
  ring

end JacobiConcrete.Seam
