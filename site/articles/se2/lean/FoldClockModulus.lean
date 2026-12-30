import SE2Conjugate.FoldClockDirection
import SE2Conjugate.FoldClockModulusRates
import SE2Conjugate.FoldClockModulusProjection
noncomputable section
namespace JacobiConcrete.HalfTurn
open Real Set Filter SE2Inverse.PairOrder
open scoped Topology

/-- At fixed heading and amplitude, the physical clock derivative in
modulus is the rectified momentum applied to the target derivative. -/
theorem fold_clock_modulus (n : ℕ) {k a w : ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (hs : sin a ≠ 0) (hz : 0<sliceZ k a w) :
    let d := fun x => speed x a
    let z := fun x => sliceZ x a w
    let A := fun x => sqrt (1-x^2*z x^2)/d x
    let B := fun x => x*z x*cos a/d x
    let U := fun x => periodDrift n x a*A x
    let V := fun x => periodDrift n x a*B x+x*z x*sin a
    HasDerivAt (fun x => 2*x*(2*n*K x+firstIntegral x a))
      (2/(k*(1+w^2))*(A k*deriv U k+B k*deriv V k)) k := by
  intro d z A B U V
  let P := fun x => x*z x*sin a
  have hd : d k≠0 := (speed_pos k hk.1 hk.2 a).ne'
  have dd : DifferentiableAt ℝ d k := (hasDerivAt_speed_modulus k a hk.1 hk.2).differentiableAt
  have dc (v : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => v) k := (hasDerivAt_const k v).differentiableAt
  have di := (hasDerivAt_id' k).differentiableAt
  have rad : 0<1-(w*d k/(k*sin a))^2 := sqrt_pos.mp hz
  have dz : DifferentiableAt ℝ z k :=
    ((dc _).sub ((((dc _).mul dd).div (di.mul (dc _)) (mul_ne_zero hk.1.ne' hs)).pow 2)).sqrt rad.ne'
  have bound : z k^2≤1 := by rw [show z k^2=_ from sq_sqrt rad.le]; linarith [sq_nonneg (w*d k/(k*sin a))]
  have pos : 0<1-k^2*z k^2 := by
    have := mul_le_mul_of_nonneg_left bound (sq_nonneg k)
    nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (show 0<1+k by linarith [hk.1])]
  have da : DifferentiableAt ℝ A k :=
    (((dc _).sub ((di.pow 2).mul (dz.pow 2))).sqrt pos.ne').div dd hd
  have db : DifferentiableAt ℝ B k := (((di.mul dz).mul (dc _)).div dd hd)
  have dp : DifferentiableAt ℝ P k := (di.mul dz).mul (dc _)
  have both : ∀ᶠ x in 𝓝 k, A x^2+B x^2=1+w^2 ∧ P x^2=(1+w^2)*x^2*sin a^2-w^2 := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2,dz.continuousAt (Ioi_mem_nhds hz)] with x hx zx
    exact fold_clock_direction hx hs zx
  have link : B k*(d k*sin a)=P k*cos a := by dsimp [B,P]; field_simp [hd]
  obtain ⟨r,dq,clock⟩ := fold_clock_modulus_rates n hk a
  have proj := SE2Inverse.fold_clock_modulus_projection da db dp dq
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2) link hs hd
  apply clock.congr_deriv
  change _=2/(k*(1+w^2))*(A k*deriv (fun x => periodDrift n x a*A x) k +
    B k*deriv (fun x => periodDrift n x a*B x+P x) k)
  rw [proj]
  dsimp only [d]
  field_simp [hk.1.ne',show 1+w^2≠0 by positivity]
end JacobiConcrete.HalfTurn
