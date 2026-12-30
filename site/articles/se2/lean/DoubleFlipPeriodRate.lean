import SE2Conjugate.FloquetGeometry
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace DoubleFlip
open Real Set Filter JacobiConcrete
open scoped Topology

def reciprocalDrift (m : ℝ) := (Floquet.length (sqrt m))⁻¹

/-- Differentiate the reciprocal cell drift with respect to the squared modulus. -/
theorem reciprocal_drift_rate {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) :
    HasDerivAt reciprocalDrift (-2*Floquet.E k/((1-k^2)*Floquet.length k^2)) (k^2) := by
  have gap : Floquet.E k<K k := by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K
  have pos : 0<Floquet.length k := mul_pos (by norm_num) (sub_pos.mpr gap)
  have S := (hasDerivAt_id' (k^2)).sqrt (sq_pos_of_pos hk.1).ne'
  simp only [sqrt_sq hk.1.le] at S
  have D := (Floquet.length_derivative hk).1
  have M : HasDerivAt (fun m => Floquet.length (sqrt m))
      ((4*k*Floquet.E k/(1-k^2))*(1/(2*k))) (k^2) := by
    apply HasDerivAt.comp_of_eq _ D S
    exact (sqrt_sq hk.1.le).symm
  apply (M.inv (by simpa [sqrt_sq hk.1.le] using pos.ne')).congr_deriv
  simp only [sqrt_sq hk.1.le]
  field_simp [hk.1.ne']; ring

/-- Remove the singular a/t term before taking the limit. The level is
(A−Q)I, where I is the reciprocal period evaluated at m+t²M. -/
theorem regularized_level_limit {I Q M R : ℝ → ℝ} {a m d q μ : ℝ}
    (di : HasDerivAt I d m) (dq : HasDerivAt Q q 0)
    (hm : Tendsto M (𝓝 0) (𝓝 μ)) (hr : ContinuousAt R 0) :
    Tendsto (fun t => (((a/t+t^3*R t-Q t)*I (m+t^2*M t)-a/t*I m)+Q 0*I m)/t)
      (𝓝[≠] 0) (𝓝 (a*μ*d-q*I m)) := by
  let z := fun t => m+t^2*M t
  let H := fun t => M t*dslope I m (z t)
  have zlim : Tendsto z (𝓝 0) (𝓝 m) := by
    simpa [z] using (tendsto_const_nhds (x:=m)).add (((continuous_id.tendsto 0).pow 2).mul hm)
  have hlim : Tendsto H (𝓝 0) (𝓝 (μ*d)) := by
    have D := (continuousAt_dslope_same.mpr di.differentiableAt).tendsto.comp zlim
    simpa [H,dslope_same,di.deriv,Function.comp_def] using hm.mul D
  have diff (t : ℝ) : I (z t)-I m=t^2*H t := by
    have e := sub_smul_dslope I m (z t)
    simp only [smul_eq_mul] at e
    rw [←e];dsimp [H,z];ring
  have ilim := di.continuousAt.tendsto.comp zlim
  have qlim := (continuousAt_dslope_same.mpr dq.differentiableAt).tendsto
  have clean := (((tendsto_const_nhds (x:=a)).mul hlim).add
    ((((continuous_id.tendsto 0).pow 2).mul hr.tendsto).mul ilim)).sub
    ((qlim.mul ilim).add (((tendsto_const_nhds (x:=Q 0)).mul (continuous_id.tendsto 0)).mul hlim))
  apply (show Tendsto (fun t => a*H t+t^2*R t*I (z t)-
    (dslope Q 0 t*I (z t)+Q 0*t*H t)) (𝓝 0) (𝓝 (a*μ*d-q*I m)) by
    simpa [Function.comp_def,dslope_same,dq.deriv,mul_assoc] using clean).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have nz : t ≠ 0 := ht
  have eqQ := sub_smul_dslope Q 0 t
  simp only [sub_zero,smul_eq_mul] at eqQ
  change _=(((a/t+t^3*R t-Q t)*I (z t)-a/t*I m)+Q 0*I m)/t
  field_simp [nz]
  linear_combination (norm := ring) -(a-Q 0*t)*(diff t) - t*I (z t)*eqQ

theorem period_level_limit {k a u μ : ℝ} {M Q R : ℝ → ℝ} (hk : k∈Ioo (0:ℝ) 1)
    (center : Q 0=Floquet.length k/2)
    (rate : HasDerivAt Q (-k*u/sqrt (1-k^2)) 0)
    (modulus : Tendsto M (𝓝 0) (𝓝 μ)) (cr : ContinuousAt R 0) :
    let L := Floquet.length k
    let d := sqrt (1-k^2)
    Tendsto (fun t => ((a/t+t^3*R t-Q t)*reciprocalDrift (k^2+t^2*M t)-a/t/L+1/2)/t)
      (𝓝[≠] 0) (𝓝 ((k*u/d-a*(4*Floquet.E k/L)*μ/(2*d^2))/L)) := by
  intro L d
  have gap : Floquet.E k<K k := by simpa only [full_K,full_E] using (full k hk.1 hk.2).E_lt_K
  have hl : 0<L := mul_pos (by norm_num) (sub_pos.mpr gap)
  have sd : d^2=1-k^2 := sq_sqrt (by nlinarith [hk.1,hk.2,mul_pos (sub_pos.mpr hk.2) (by linarith [hk.1] : 0<1+k)])
  have inv : reciprocalDrift (k^2)=1/L := by simp [reciprocalDrift,L,sqrt_sq hk.1.le,one_div]
  have h := regularized_level_limit (a:=a) (reciprocal_drift_rate hk) rate modulus cr
  rw [inv,center] at h
  have c : Floquet.length k/2*(1/L)=1/2 := by change L/2*(1/L)=_;field_simp [hl.ne']
  rw [c] at h
  have val : (k*u/d-a*(4*Floquet.E k/L)*μ/(2*d^2))/L =
      a*μ*(-2*Floquet.E k/((1-k^2)*L^2))-(-k*u/d)*(1/L) := by
    rw [←sd]; field_simp [hl.ne']; ring
  rw [val]
  simpa only [div_eq_mul_inv,one_mul] using h

end DoubleFlip
