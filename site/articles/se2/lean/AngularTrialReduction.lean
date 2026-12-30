import SE2Conjugate.AngularTrialFactors
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set

/-- Cancel the common factor C in the slope numerator and denominator. -/
theorem angular_trial_reduction {e w k S C d z D q : ℝ} (he : e∈Ioo (0:ℝ) 1)
    (de : 0<trialDen w e) (kp : 0<k) (sp : 0<S) (cp : 0<C) (dp : 0<d)
    (zp : 0<z) (Dp : 0<D) (kk : k^2=1-e^2) (ss : S^2=1-e) (cc : C^2=e)
    (ds : d^2=1-k^2*S^2) (zs : z^2=1-(w*d/(k*S))^2) (Ds : D^2=1-k^2*z^2) :
    D*q/(k*z*(C*q+d*S))=trialG w e*q/(q+trialOffset e) := by
  have du : d^2=e*trialU e := by rw [ds,kk,ss,trialU];ring
  have aa : (trialOffset e)^2=(1-e)*trialU e := sq_sqrt (by
    have H : 0<trialU e := pos_of_mul_pos_right (du ▸ sq_pos_of_pos dp) he.1.le
    exact mul_nonneg (sub_pos.mpr he.2).le H.le)
  have offset : C*trialOffset e=d*S :=
    (sq_eq_sq₀ (mul_nonneg cp.le (show 0≤trialOffset e from sqrt_nonneg _)) (mul_pos dp sp).le).mp (by rw [mul_pow,mul_pow,cc,aa,du,ss];ring)
  have zz : (k*z)^2*S^2=trialDen w e := by
    rw [mul_pow,zs,div_pow,mul_pow w,du,trialDen,trialX]
    rw [←kk,←ss]
    field_simp [kp.ne',sp.ne']
  have expr : D^2*S^2=e*trialNum w e := by
    rw [Ds,← mul_pow,sub_mul,one_mul,zz,ss,trialDen,trialNum,trialX,trialU];ring
  have np : 0<trialNum w e := pos_of_mul_pos_right (expr ▸ mul_pos (sq_pos_of_pos Dp) (sq_pos_of_pos sp)) he.1.le
  have Gsq : (trialG w e)^2*trialDen w e=trialNum w e := by
    rw [show (trialG w e)^2=_ from sq_sqrt (div_pos np de).le,div_mul_cancel₀ _ de.ne']
  have same : D=k*z*C*trialG w e := by
    apply (sq_eq_sq₀ Dp.le (mul_nonneg (mul_pos (mul_pos kp zp) cp).le (show 0≤trialG w e from sqrt_nonneg _))).mp
    apply mul_right_cancel₀ (sq_pos_of_pos sp).ne'
    rw [expr,mul_pow,mul_pow,cc]
    calc
      e*trialNum w e = e*((trialG w e)^2*((k*z)^2*S^2)) := by rw [zz,Gsq]
      _ = _ := by ring
  rw [←offset,←mul_add,same]
  field_simp [kp.ne',zp.ne',cp.ne']
  <;> ring
end JacobiConcrete.HalfTurn
