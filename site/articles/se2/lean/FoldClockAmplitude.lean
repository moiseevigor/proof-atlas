import SE2Conjugate.FoldClockDirection
import SE2Conjugate.FoldClockProjection
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter SE2Inverse.PairOrder
open scoped Topology

/-- At fixed heading and modulus, the amplitude derivative of the actual
elliptic clock equals the momentum applied to the two target derivatives.
The constant complete-period contribution can have any period index. -/
theorem fold_clock_amplitude (n : ℕ) {k a w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : sin a ≠ 0) (hz : 0<sliceZ k a w) :
    let d := speed k
    let z := fun x => sliceZ k x w
    let A := fun x => sqrt (1-k^2*z x^2)/d x
    let B := fun x => k*z x*cos x/d x
    let U := fun x => periodDrift n k x*A x
    let V := fun x => periodDrift n k x*B x+k*z x*sin x
    HasDerivAt (fun x => 2*k*(2*n*K k+firstIntegral k x))
      (2/(k*(1+w^2))*(A a*deriv U a+B a*deriv V a)) a := by
  intro d z A B U V
  let P := fun x => k*z x*sin x
  have hd : d a≠0 := (speed_pos k hk.1 hk.2 a).ne'
  have dd : DifferentiableAt ℝ d a := (hasDerivAt_speed_amplitude k a hk.1 hk.2).differentiableAt
  have dc (v : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => v) a := (hasDerivAt_const a v).differentiableAt
  have sinD := (hasDerivAt_sin a).differentiableAt
  have rad : 0<1-(w*d a/(k*sin a))^2 := sqrt_pos.mp hz
  have dz : DifferentiableAt ℝ z a :=
    ((dc _).sub ((((dc _).mul dd).div
      ((dc _).mul sinD) (mul_ne_zero hk.1.ne' hs)).pow 2)).sqrt rad.ne'
  have bound : z a^2≤1 := by rw [show z a^2=_ from sq_sqrt rad.le]; linarith [sq_nonneg (w*d a/(k*sin a))]
  have pos : 0<1-k^2*z a^2 := by
    have := mul_le_mul_of_nonneg_left bound (sq_nonneg k)
    nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have da : DifferentiableAt ℝ A a :=
    (((dc _).sub ((dc _).mul (dz.pow 2))).sqrt pos.ne').div dd hd
  have db : DifferentiableAt ℝ B a :=
    ((((dc _).mul dz).mul (hasDerivAt_cos a).differentiableAt).div dd hd)
  have dp : DifferentiableAt ℝ P a := ((dc _).mul dz).mul sinD
  have F := hasDerivAt_firstIntegral k hk.1 hk.2 a
  have dq : HasDerivAt (periodDrift n k) (1/d a-d a) a :=
    (F.sub (hasDerivAt_secondIntegral k a)).const_add _
  have both : ∀ᶠ x in 𝓝 a, A x^2+B x^2=1+w^2 ∧ P x^2=(1+w^2)*k^2*sin x^2-w^2 := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hs,dz.continuousAt (Ioi_mem_nhds hz)] with x sx zx
    exact fold_clock_direction hk sx zx
  have link : B a*(d a*sin a)=P a*cos a := by dsimp [B,P]; field_simp [hd]
  have proj := SE2Inverse.fold_clock_projection da db dp dq
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2) link hs hd
    (sq_sqrt (radicand_pos k hk.1 hk.2 a).le)
  change HasDerivAt _ (2/(k*(1+w^2))*(A a*deriv (fun x => periodDrift n k x*A x) a +
    B a*deriv (fun x => periodDrift n k x*B x+P x) a)) a
  rw [proj]
  apply ((F.const_add (2*n*K k)).const_mul (2*k)).congr_deriv
  unfold weight
  change 2*k*(1/d a)=_
  field_simp [hk.1.ne',show 1+w^2≠0 by positivity]
end JacobiConcrete.HalfTurn
