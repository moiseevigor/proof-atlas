import SE2Conjugate.ShortArcQuadratic
import SE2Conjugate.AmplitudeResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace JacobiConcrete.FirstCaustic
open Real Set
open SE2Inverse.Trial.Chart

def bisectorOffset (k η : ℝ) := 2*tan η*speed k η
def bisectorResidual (k η : ℝ) := 2*(firstIntegral k η-secondIntegral k η)
def bisectorBeta (k : ℝ) := 4*Floquet.E k/Floquet.length k
def bisectorTarget (k η : ℝ) := bisectorResidual k η+
  (bisectorOffset k η-2*secondIntegral k η)/bisectorBeta k

/-- The undivided physical numerator has a boundary value even though the
coordinate used for the scalar inverse is singular there. -/
def bisectorNumerator (k η A : ℝ) :=
  let s := k*sin η
  let c := k*cos η
  let d := speed k η
  regularLevelNumerator (k^2) A (-s) c d s c d
    (2*secondIntegral k η+bisectorBeta k*(A-bisectorResidual k η))

theorem bisector_factor {k η : ℝ} (hk : k∈Ioo 0 1) (hc : cos η≠0) (A : ℝ) :
    bisectorNumerator k η A =
      (k*cos η)^2*(A+bisectorOffset k η)*(bisectorBeta k*(bisectorTarget k η-A)) := by
  let s := k*sin η
  let c := k*cos η
  let d := speed k η
  have circ : c^2+s^2=k^2 := by dsimp [c,s];linear_combination k^2*sin_sq_add_cos_sq η
  have rot : d^2+s^2=1 := by
    have H := sq_sqrt (radicand_pos k hk.1 hk.2 η).le
    change (speed k η)^2=1-k^2*sin η^2 at H
    dsimp [d,s];rw [H];ring
  have sq := SE2Inverse.Trial.Chart.short_arc_product_square circ rot
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have ep : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  have bn : bisectorBeta k≠0 := (div_pos (mul_pos (by norm_num) ep) (mul_pos (by norm_num) gap)).ne'
  have cn : c≠0 := mul_ne_zero hk.1.ne' hc
  have off : bisectorOffset k η=2*s*d/c := by
    dsimp [bisectorOffset,s,d,c];rw [tan_eq_sin_div_cos];field_simp [hk.1.ne',hc]
  let E := 2*secondIntegral k η
  let Q := bisectorResidual k η
  let β := bisectorBeta k
  change c*c*(4*k^2-2-c^2-c^2)+2*(k^2*(1-k^2)-(-s)*d*s*d)-
    A*(c*(-s)*d-c*s*d)-(c*c*A-(c*(-s)*d-c*s*d))*(E+β*(A-Q)) =
    c^2*(A+bisectorOffset k η)*(β*((Q+(bisectorOffset k η-E)/β)-A))
  rw [off];have non : β≠0 := bn
  field_simp [cn,non]
  linear_combination -2*sq

/-- On the acute half of the bisector the offset exceeds the incomplete
second integral by a strictly positive integral. Here m = k². -/
theorem bisector_positive_integral {k η : ℝ} (hk : k∈Ioo 0 1) (he : η∈Ioo 0 (π/2)) :
    bisectorOffset k η-2*secondIntegral k η =
      2*(1-k^2)*(∫ u in (0:ℝ)..η, tan u^2/speed k u) ∧
    0<bisectorOffset k η-2*secondIntegral k η := by
  let f := fun u => tan u^2/speed k u
  let G := fun u => bisectorOffset k u-2*secondIntegral k u
  have cpos (u) (hu : u∈Icc 0 η) : 0<cos u :=
    cos_pos_of_mem_Ioo ⟨by linarith [hu.1,pi_pos],lt_of_le_of_lt hu.2 he.2⟩
  have cont : ContinuousOn f (Icc 0 η) := by
    intro u hu
    exact (((hasDerivAt_tan (cpos u hu).ne').continuousAt.pow 2).div
      (speed_continuous k).continuousAt (speed_pos k hk.1 hk.2 u).ne').continuousWithinAt
  have der (u) (hu : u∈Icc 0 η) : HasDerivAt G (2*(1-k^2)*f u) u := by
    apply ((((hasDerivAt_tan (cpos u hu).ne').const_mul 2).mul
      (hasDerivAt_speed_amplitude k u hk.1 hk.2)).sub ((hasDerivAt_secondIntegral k u).const_mul 2)).congr_deriv
    have sq := sq_sqrt (radicand_pos k hk.1 hk.2 u).le
    change (speed k u)^2=1-k^2*sin u^2 at sq
    dsimp only [f];rw [tan_eq_sin_div_cos]
    field_simp [(cpos u hu).ne',(speed_pos k hk.1 hk.2 u).ne']
    ring_nf
    simp only [sq,cos_sq']
    ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=η)
    (fun u hu => der u (by simpa [uIcc_of_le he.1.le] using hu))
    ((continuousOn_const.mul cont).intervalIntegrable_of_Icc he.1.le)
  rw [intervalIntegral.integral_const_mul] at eqn
  have z : G 0=0 := by simp [G,bisectorOffset,secondIntegral_zero]
  rw [z,sub_zero] at eqn
  refine ⟨eqn.symm,?_⟩
  change 0<G η
  rw [←eqn]
  apply mul_pos (mul_pos (by norm_num) (by nlinarith [hk.1,hk.2] : 0<1-k^2))
  apply intervalIntegral.integral_pos he.1 cont
  · intro u _;exact div_nonneg (sq_nonneg _) (speed_pos k hk.1 hk.2 u).le
  · exact ⟨η,⟨he.1.le,le_rfl⟩,div_pos (sq_pos_of_pos (tan_pos_of_pos_of_lt_pi_div_two he.1 he.2)) (speed_pos k hk.1 hk.2 _)⟩

private theorem beta_pos {k : ℝ} (hk : k∈Ioo 0 1) : 0<bisectorBeta k := by
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have ep : 0<Floquet.E k := by simpa only [full_E] using (full k hk.1 hk.2).E_pos
  exact div_pos (mul_pos (by norm_num) ep) (mul_pos (by norm_num) gap)

private theorem acute_signs {k η : ℝ} (hk : k∈Ioo 0 1) (he : η∈Ioo 0 (π/2)) :
    0<bisectorOffset k η ∧ 0<bisectorResidual k η ∧ bisectorResidual k η<bisectorTarget k η := by
  have tp := tan_pos_of_pos_of_lt_pi_div_two he.1 he.2
  have sinp := sin_pos_of_pos_of_lt_pi he.1 (by linarith [he.2,pi_pos])
  have eqn := arc_density hk 0 η
  simp only [arcDisplacement,firstIntegral_zero,secondIntegral_zero,sub_zero] at eqn
  have C : Continuous (fun u => k^2*sin u^2/speed k u) :=
    Continuous.div (by fun_prop) (speed_continuous k) (fun u => (speed_pos k hk.1 hk.2 u).ne')
  have ip : 0<firstIntegral k η-secondIntegral k η := by
    rw [eqn];apply intervalIntegral.integral_pos he.1 C.continuousOn
    · intro u _;exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (speed_pos k hk.1 hk.2 _).le
    · exact ⟨η,⟨he.1.le,le_rfl⟩,div_pos (mul_pos (sq_pos_of_pos hk.1) (sq_pos_of_pos sinp)) (speed_pos k hk.1 hk.2 _)⟩
  exact ⟨mul_pos (mul_pos (by norm_num) tp) (speed_pos k hk.1 hk.2 η),
    mul_pos (by norm_num) ip,lt_add_of_pos_right _ (div_pos (bisector_positive_integral hk he).2 (beta_pos hk))⟩

private theorem reflected_integral (f : ℝ → ℝ) (hf : Continuous f) (sym : (fun x => f (π-x))=f) (η : ℝ) :
    (∫ x in (0:ℝ)..π-η, f x)=2*(∫ x in (0:ℝ)..π/2, f x)-(∫ x in (0:ℝ)..η, f x) := by
  have flip (z : ℝ) := intervalIntegral.integral_comp_sub_left (a:=0) (b:=z) f π
  simp only [sym,sub_zero] at flip
  have h := flip (π/2)
  rw [show π-π/2=π/2 by ring] at h
  have add (z : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (hf.intervalIntegrable 0 z) (hf.intervalIntegrable z π)
  linarith [add (π/2),add (π-η),flip η]

theorem bisector_reflection {k : ℝ} (hk : k∈Ioo 0 1) (η : ℝ) :
    bisectorOffset k (π-η)= -bisectorOffset k η ∧ bisectorTarget k (π-η)= -bisectorTarget k η := by
  have e : secondIntegral k (π-η)=2*Floquet.E k-secondIntegral k η :=
    reflected_integral (speed k) (speed_continuous k) (by funext u;simp [speed]) η
  have f : firstIntegral k (π-η)=2*K k-firstIntegral k η :=
    reflected_integral (weight k) (weight_continuous k hk.1 hk.2) (by funext u;simp [weight,speed]) η
  have off : bisectorOffset k (π-η)= -bisectorOffset k η := by simp [bisectorOffset,tan_eq_sin_div_cos,speed];ring
  refine ⟨off,?_⟩
  unfold bisectorTarget bisectorResidual
  rw [e,f,off]
  have hb := (beta_pos hk).ne'
  have gap : 0<K k-Floquet.E k := sub_pos.mpr (by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K)
  have prod : bisectorBeta k*(K k-Floquet.E k)=Floquet.E k := by
    unfold bisectorBeta Floquet.length;field_simp [gap.ne']
  field_simp [hb];linear_combination 4*prod

/-- At the boundary the two simple roots have opposite signs. The positive
one is the elliptic target on the short side and minus the offset on the long side. -/
theorem bisector_boundary_roots {k η : ℝ} (hk : k∈Ioo 0 1) (angle : η∈Ioo 0 π) (cut : η≠π/2) :
    let a := bisectorOffset k η
    let T := bisectorTarget k η
    (∀ A, bisectorNumerator k η A=0 ↔ A= -a ∨ A=T) ∧
    (η<π/2 → 0<a ∧ 0<T) ∧ (π/2<η → a<0 ∧ T<0) ∧
    (∀ A, bisectorNumerator k η A=0 → deriv (bisectorNumerator k η) A≠0) := by
  intro a T
  have short (h : η<π/2) : 0<a ∧ 0<T := by
    have H := acute_signs hk ⟨angle.1,h⟩;exact ⟨H.1,H.2.1.trans H.2.2⟩
  have long (h : π/2<η) : a<0 ∧ T<0 := by
    have range : π-η∈Ioo 0 (π/2) := ⟨by linarith [angle.2],by linarith⟩
    obtain ⟨pa,pq,pt⟩ := acute_signs hk range
    obtain ⟨ra,rt⟩ := bisector_reflection hk η
    rw [ra] at pa;have pos := pq.trans pt;rw [rt] at pos;exact ⟨neg_pos.mp pa,neg_pos.mp pos⟩
  have cs : cos η≠0 := by
    rcases lt_or_gt_of_ne cut with lo|hi
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [angle.1,pi_pos],lo⟩).ne'
    · have h : 0<cos (π-η) := cos_pos_of_mem_Ioo ⟨by linarith [angle.2,pi_pos],by linarith⟩
      simpa using (ne_of_gt h)
  let c := (k*cos η)^2*bisectorBeta k
  have cn : c≠0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero hk.1.ne' cs)) (beta_pos hk).ne'
  have eqn : bisectorNumerator k η=fun A => c*((A+a)*(T-A)) := by
    funext A;rw [bisector_factor hk cs];dsimp only [c,a,T];ring
  have roots (A) : bisectorNumerator k η A=0 ↔ A= -a ∨ A=T := by
    rw [eqn];change c*((A+a)*(T-A))=0 ↔ _
    simp only [mul_eq_zero,cn,false_or,add_eq_zero_iff_eq_neg,sub_eq_zero]
    exact or_congr_right eq_comm
  refine ⟨roots,short,long,?_⟩
  have apart : T+a≠0 := by
    rcases lt_or_gt_of_ne cut with lo|hi
    · exact (add_pos (short lo).2 (short lo).1).ne'
    · exact (add_neg (long hi).2 (long hi).1).ne
  intro A h
  have d := ((((hasDerivAt_id' A).add_const a).mul ((hasDerivAt_id' A).const_sub T)).const_mul c).deriv
  change deriv (fun u => c*((u+a)*(T-u))) A=c*(1*(T-A)+(A+a)*(-1)) at d
  rw [eqn,d]
  rcases (roots A).mp h with r|r <;> rw [r] <;> apply mul_ne_zero cn <;> simp only [one_mul,mul_neg_one,sub_neg_eq_add,neg_add_cancel,neg_zero,add_zero,sub_self,zero_add]
  · exact apart
  · exact neg_ne_zero.mpr apart

end JacobiConcrete.FirstCaustic
